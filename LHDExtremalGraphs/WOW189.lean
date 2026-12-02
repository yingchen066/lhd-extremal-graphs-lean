/-
Copyright 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LHDExtremalGraphs.Defs
public import LHDExtremalGraphs.WOW133
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Pillar 2: Structural & Boundary Theory for Written on the Wall II — Conjecture 189

For a nontrivial finite connected simple graph `G` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture189.lean`),
WOWII Conjecture 189 asserts that if
$$\max_{v \in V(G)} \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$$
(where $\sigma(G) = d_2(G)$ is `secondSmallestDegree G`), then `G` has a Hamiltonian path.

In this module we prove five machine-checked results:
1. **Classical Ore Traceability (`ore_traceable`)**: Every nonempty finite graph satisfying
   $\deg(u) + \deg(v) \ge |V| - 1$ for all distinct non-adjacent $u \ne v$ admits a Hamiltonian path.
2. **Universal Resolution for Diameter $\le 2$ (`conjecture189_of_ediam_le_two`)**: When
   $\operatorname{ediam}(G) \le 2$, $\operatorname{dist}_{\mathrm{even}}(v) = |V| - \deg(v)$
   identically, reducing Conjecture 189 to Ore traceability.
3. **Universal Resolution for Connected Bipartite Graphs & Trees (`conjecture189_of_isBipartite`,
   `conjecture189_of_isTree`)**: On connected bipartite graphs, parity rigidity forces parts of
   sizes $(m+1, m)$ or $(m, m)$ with $\sigma(G) \ge |A| - 1$, yielding a Hamiltonian path via
   bipartite Pósa rotation.
4. **Infinite Tight Boundary Family $C_7[K_t]$ (`conjecture189_blowup_C7_obstruction`)**: The
   clique blow-ups $C_7[K_t]$ ($t \ge 1$) are connected, $(3t - 1)$-regular, and satisfy
   $\max_v \operatorname{dist}_{\mathrm{even}}(v) = 2t + 1 \le 3t = 1 + \sigma$, while exhibiting
   unbounded vertex excess $|V| - 2\sigma = t + 2 \to \infty$ over the Dirac/Ore threshold.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph Finset
open scoped BigOperators Classical

/-! ## Section 1: Degree-Sequence Order Statistics (`secondSmallestDegree`) -/

section SecondSmallest

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Helper: every `Fin 2`-valued expression is either `0` or `1`. -/
lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hv01 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Helper: in `Fin 2`, if `y ≠ x` and `z ≠ x`, then `y = z`. -/
lemma fin2_eq_of_ne_of_ne {x y z : Fin 2} (hy : y ≠ x) (hz : z ≠ x) : y = z := by
  rcases fin2_eq_zero_or_one x with rfl | rfl <;>
    rcases fin2_eq_zero_or_one y with rfl | rfl <;>
    rcases fin2_eq_zero_or_one z with rfl | rfl <;> simp_all

/-- At most one vertex of `G` can have degree strictly below `secondSmallestDegree G`. -/
lemma not_two_lt_secondSmallestDegree [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {u v : α} (hne : u ≠ v)
    (hu : G.degree u < secondSmallestDegree G)
    (hv : G.degree v < secondSmallestDegree G) : False := by
  let M : Multiset ℕ := Finset.univ.val.map fun w : α => G.degree w
  have hL_eq : (↑(M.sort (· ≤ ·)) : Multiset ℕ) = M := Multiset.sort_eq M (· ≤ ·)
  have hL_len : (M.sort (· ≤ ·)).length = Fintype.card α := by
    rw [Multiset.length_sort, Multiset.card_map]
    rfl
  have hcard2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have h_pair : (M.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort M (· ≤ ·)
  have hσ_def : secondSmallestDegree G = (M.sort (· ≤ ·)).getD 1 0 := rfl
  rcases hL_def : M.sort (· ≤ ·) with _ | ⟨d₀, _ | ⟨d₁, rest⟩⟩
  · rw [hL_def] at hL_len; simp at hL_len; omega
  · rw [hL_def] at hL_len; simp at hL_len; omega
  rw [hL_def] at hL_eq h_pair hσ_def
  have hσ : secondSmallestDegree G = d₁ := hσ_def
  have h_pair_tail : (d₁ :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp h_pair).2
  have h_rest_ge : ∀ x ∈ rest, d₁ ≤ x := (List.pairwise_cons.mp h_pair_tail).1
  have h_upper : (((d₀ :: d₁ :: rest : List ℕ) : Multiset ℕ).filter (fun x => x < d₁)).card ≤ 1 := by
    have hd1 : ¬ (d₁ < d₁) := lt_irrefl d₁
    have hrest_nil : ((rest : Multiset ℕ).filter (fun x => x < d₁)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx
      rw [Multiset.mem_coe] at hx
      exact not_lt.mpr (h_rest_ge x hx)
    change ((d₀ ::ₘ d₁ ::ₘ (rest : Multiset ℕ)).filter (fun x => x < d₁)).card ≤ 1
    by_cases hd0 : d₀ < d₁
    · simp only [Multiset.filter_cons, hd0, hd1, ↓reduceIte, hrest_nil,
        Multiset.card_add, Multiset.card_singleton, Multiset.card_zero]
      omega
    · simp only [Multiset.filter_cons, hd0, hd1, ↓reduceIte, hrest_nil,
        Multiset.card_add, Multiset.card_zero]
      omega
  have h_lower : 2 ≤ (M.filter (fun x => x < d₁)).card := by
    have hu_val : u ∈ (Finset.univ : Finset α).val := Finset.mem_univ u
    have hv_val : v ∈ (Finset.univ : Finset α).val.erase u :=
      (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr (Finset.mem_univ v)
    let rem : Multiset α := ((Finset.univ : Finset α).val.erase u).erase v
    have hval : (Finset.univ : Finset α).val = u ::ₘ v ::ₘ rem := by
      dsimp [rem]
      rw [Multiset.cons_erase hv_val, Multiset.cons_erase hu_val]
    have hM_split : M = G.degree u ::ₘ G.degree v ::ₘ (rem.map fun w => G.degree w) := by
      dsimp [M]
      rw [hval, Multiset.map_cons, Multiset.map_cons]
    have hu' : G.degree u < d₁ := hσ ▸ hu
    have hv' : G.degree v < d₁ := hσ ▸ hv
    rw [hM_split]
    simp only [Multiset.filter_cons, hu', hv', ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
    omega
  rw [hL_eq] at h_upper
  omega

/-- For any two distinct vertices `u ≠ v`, at least one has degree `≥ secondSmallestDegree G`. -/
lemma secondSmallestDegree_le_of_ne [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {u v : α} (hne : u ≠ v) :
    secondSmallestDegree G ≤ G.degree u ∨ secondSmallestDegree G ≤ G.degree v := by
  by_contra hnot
  push Not at hnot
  exact not_two_lt_secondSmallestDegree G hne hnot.1 hnot.2

end SecondSmallest

/-! ## Section 2: `Fin k` Path & Cycle Engine and Classical Ore Traceability -/

section FinPathEngine

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An injective `k`-vertex path in `G` indexed by `Fin k`. -/
def isFinPath (G : SimpleGraph α) (k : ℕ) (f : Fin k ↪ α) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)

omit [Fintype α] [DecidableEq α] in
/-- Convert an `isFinPath G k f` (`k ≥ 1`) into a concrete `G.Walk` with `Nodup` support of length `k`. -/
lemma walk_of_isFinPath {G : SimpleGraph α} :
    ∀ {k : ℕ} (hk : 1 ≤ k) (f : Fin k ↪ α), isFinPath G k f →
      ∃ p : G.Walk (f ⟨0, by omega⟩) (f ⟨k - 1, by omega⟩),
        p.length = k - 1 ∧ p.support.Nodup ∧ (∀ v, v ∈ p.support ↔ ∃ i : Fin k, f i = v) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
    intro _ f hf
    cases k' with
    | zero =>
      refine ⟨SimpleGraph.Walk.nil, rfl, by simp, ?_⟩
      intro v
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩
        have hi0 : i = 0 := by omega
        subst hi0; rfl
    | succ m =>
      let f' : Fin (m + 1) ↪ α :=
        ⟨fun j => f ⟨j.val + 1, by omega⟩,
         fun j₁ j₂ h => Fin.ext (Nat.succ.inj (Fin.mk.inj (f.injective h)))⟩
      have hf' : isFinPath G (m + 1) f' := by
        intro i hi
        exact hf (i + 1) (by omega)
      obtain ⟨p', hp'_len, hp'_nd, hp'_mem⟩ := ih (by omega) f' hf'
      have hadj0 : G.Adj (f ⟨0, by omega⟩) (f' ⟨0, by omega⟩) := hf 0 (by omega)
      refine ⟨SimpleGraph.Walk.cons hadj0 p', ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_cons, hp'_len]; omega
      · rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
        refine ⟨?_, hp'_nd⟩
        intro hmem
        rw [hp'_mem] at hmem
        rcases hmem with ⟨j, hj⟩
        have := Fin.mk.inj (f.injective hj)
        omega
      · intro v
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, hp'_mem]
        constructor
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨j.val + 1, by omega⟩, rfl⟩
        · rintro ⟨⟨i, hi⟩, rfl⟩
          cases i with
          | zero => exact Or.inl rfl
          | succ j => exact Or.inr ⟨⟨j, by omega⟩, rfl⟩

/-- An `n`-vertex `isFinPath` (`n = Fintype.card α ≥ 1`) yields a Hamiltonian path in `G`. -/
lemma hamiltonian_of_full_isFinPath {G : SimpleGraph α}
    (hk : 1 ≤ Fintype.card α) (f : Fin (Fintype.card α) ↪ α)
    (hf : isFinPath G (Fintype.card α) f) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨p, hp_len, hp_nd, _⟩ := walk_of_isFinPath hk f hf
  refine ⟨_, _, p, ?_⟩
  exact SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
    ⟨SimpleGraph.Walk.IsPath.mk' hp_nd, hp_len⟩

omit [Fintype α] [DecidableEq α] in
/-- Reversing a `Fin k` path preserves `isFinPath`. -/
lemma isFinPath_reverse {G : SimpleGraph α} {k : ℕ} (f : Fin k ↪ α) (hf : isFinPath G k f) :
    let f_rev : Fin k ↪ α :=
      ⟨fun i => f ⟨k - 1 - i.val, by omega⟩,
       fun i₁ i₂ h => by
         have := Fin.mk.inj (f.injective h)
         exact Fin.ext (by omega)⟩
    isFinPath G k f_rev := by
  intro f_rev i hi
  have hstep : k - 1 - i = (k - 1 - (i + 1)) + 1 := by omega
  have hadj := hf (k - 1 - (i + 1)) (by omega)
  have h1 : (⟨k - 1 - i, by omega⟩ : Fin k) = ⟨(k - 1 - (i + 1)) + 1, by omega⟩ := Fin.ext hstep
  change G.Adj (f ⟨k - 1 - i, by omega⟩) (f ⟨k - 1 - (i + 1), by omega⟩)
  rw [h1]
  exact hadj.symm

omit [Fintype α] in
/-- Appending an external vertex `w ∉ univ.image f` adjacent to `f (k - 1)` produces a `(k + 1)`-path. -/
lemma extend_isFinPath_right {G : SimpleGraph α} {k : ℕ} (hk : 1 ≤ k)
    (f : Fin k ↪ α) (hf : isFinPath G k f) {w : α}
    (hw_not : w ∉ Finset.univ.image f)
    (hadj : G.Adj (f ⟨k - 1, by omega⟩) w) :
    ∃ g : Fin (k + 1) ↪ α, isFinPath G (k + 1) g := by
  let gFun : Fin (k + 1) → α := fun i =>
    if h : i.val < k then f ⟨i.val, h⟩ else w
  have hg_inj : Function.Injective gFun := by
    intro i₁ i₂ heq
    dsimp [gFun] at heq
    split_ifs at heq with h1 h2 h2
    · have := Fin.mk.inj (f.injective heq)
      exact Fin.ext this
    · exfalso
      exact hw_not (Finset.mem_image.mpr ⟨⟨i₁.val, h1⟩, Finset.mem_univ _, heq⟩)
    · exfalso
      exact hw_not (Finset.mem_image.mpr ⟨⟨i₂.val, h2⟩, Finset.mem_univ _, heq.symm⟩)
    · exact Fin.ext (by omega)
  refine ⟨⟨gFun, hg_inj⟩, ?_⟩
  intro i hi
  change G.Adj (gFun ⟨i, by omega⟩) (gFun ⟨i + 1, hi⟩)
  by_cases hi_lt : i + 1 < k
  · have h1 : i < k := by omega
    simp only [gFun, h1, hi_lt, ↓reduceDIte]
    exact hf i hi_lt
  · have hi_eq : i = k - 1 := by omega
    subst hi_eq
    have h1 : k - 1 < k := by omega
    have h2 : ¬ ((k - 1) + 1 < k) := by omega
    simp only [gFun, h1, h2, ↓reduceDIte]
    exact hadj

omit [Fintype α] in
/-- Every walk starting inside a proper subset `U` and ending outside `U` crosses a boundary edge. -/
lemma exists_boundary_edge_of_walk {G : SimpleGraph α} (U : Finset α) :
    ∀ {x y : α}, G.Walk x y → x ∈ U → y ∉ U →
      ∃ u ∈ U, ∃ w ∉ U, G.Adj u w := by
  intro x y p
  induction p with
  | nil => intro hx hy; exact absurd hx hy
  | @cons a b c hadj rest ih =>
    intro ha hc
    by_cases hb : b ∈ U
    · exact ih hb hc
    · exact ⟨a, ha, b, hb, hadj⟩

/-- In a connected graph `G`, if `k < Fintype.card α`, no `k`-cycle (nor `k = 1` path) can be maximal:
any `k`-path `g` that either has `k = 1` or closes via `G.Adj (g (k - 1)) (g 0)` extends to `k + 1`. -/
lemma extend_of_cycle_lt_card {G : SimpleGraph α} (hconn : G.Connected)
    {k : ℕ} (hk : 1 ≤ k) (hk_lt : k < Fintype.card α)
    (g : Fin k ↪ α) (hg : isFinPath G k g)
    (h_close : k = 1 ∨ (2 ≤ k ∧ G.Adj (g ⟨k - 1, by omega⟩) (g ⟨0, by omega⟩))) :
    ∃ g' : Fin (k + 1) ↪ α, isFinPath G (k + 1) g' := by
  let U : Finset α := Finset.univ.image g
  have hU_card : U.card = k := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin]
  have hdiff_ne : (Finset.univ \ U).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hU_card]
    omega
  obtain ⟨y₀, hy₀⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at hy₀
  have hx₀ : g ⟨0, by omega⟩ ∈ U := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨p_xy⟩ := hconn (g ⟨0, by omega⟩) y₀
  obtain ⟨u, huU, w, hwU, hadj_uw⟩ := exists_boundary_edge_of_walk U p_xy hx₀ hy₀.2
  obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp huU
  rcases h_close with rfl | ⟨hk2, hadj_close⟩
  · have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hidx0
    exact extend_isFinPath_right (by omega) g hg hwU hadj_uw
  · -- Piecewise linear cyclic shift `rotIdx` (avoiding `% k` for instant `omega` closure):
    let rotIdx : Fin k → Fin k := fun j =>
      if h : idx.val + 1 + j.val < k then ⟨idx.val + 1 + j.val, h⟩
      else ⟨idx.val + 1 + j.val - k, by have := idx.isLt; have := j.isLt; omega⟩
    have hrot_inj : Function.Injective rotIdx := by
      intro j₁ j₂ heq
      dsimp [rotIdx] at heq
      have hi_lt := idx.isLt
      have hj1 := j₁.isLt
      have hj2 := j₂.isLt
      split_ifs at heq with h1 h2 h2
      · have := Fin.mk.inj heq; exact Fin.ext (by omega)
      · have := Fin.mk.inj heq; omega
      · have := Fin.mk.inj heq; omega
      · have := Fin.mk.inj heq; exact Fin.ext (by omega)
    let g_rot : Fin k ↪ α := ⟨fun j => g (rotIdx j), g.injective.comp hrot_inj⟩
    have hg_rot_path : isFinPath G k g_rot := by
      intro j hj
      have hi_lt := idx.isLt
      change G.Adj (g (rotIdx ⟨j, by omega⟩)) (g (rotIdx ⟨j + 1, hj⟩))
      dsimp [rotIdx]
      by_cases h1 : idx.val + 1 + j < k
      · by_cases h2 : idx.val + 1 + (j + 1) < k
        · simp only [h1, h2, ↓reduceDIte]
          have hfin : (⟨idx.val + 1 + (j + 1), h2⟩ : Fin k) = ⟨(idx.val + 1 + j) + 1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hfin]
          exact hg (idx.val + 1 + j) (by omega)
        · simp only [h1, h2, ↓reduceDIte]
          have hf1 : (⟨idx.val + 1 + j, h1⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          have hf2 : (⟨idx.val + 1 + (j + 1) - k, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hf1, hf2]
          exact hadj_close
      · have h2 : ¬ (idx.val + 1 + (j + 1) < k) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hlt_sub : (idx.val + 1 + j - k) + 1 < k := by omega
        have hfin : (⟨idx.val + 1 + (j + 1) - k, by omega⟩ : Fin k) =
            ⟨(idx.val + 1 + j - k) + 1, hlt_sub⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hfin]
        exact hg (idx.val + 1 + j - k) hlt_sub
    have h_last : g_rot ⟨k - 1, by omega⟩ = g idx := by
      have hi_lt := idx.isLt
      change g (rotIdx ⟨k - 1, by omega⟩) = g idx
      dsimp [rotIdx]
      have hnot : ¬ (idx.val + 1 + (k - 1) < k) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega
    have hw_not_rot : w ∉ Finset.univ.image g_rot := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, -, rfl⟩
      exact hwU (Finset.mem_image.mpr ⟨rotIdx j, Finset.mem_univ _, rfl⟩)
    exact extend_isFinPath_right hk g_rot hg_rot_path hw_not_rot (h_last.symm ▸ hadj_uw)

omit [Fintype α] in
/-- Pósa suffix-reversal: given `isFinPath G k f` (`2 ≤ k`) and index `m` (`m + 1 < k`) with
`G.Adj (f (k - 1)) (f m)`, reversing the suffix `[m + 1 .. k - 1]` produces a `k`-path on the same
vertex image whose endpoints are `f 0` and `f (m + 1)`. -/
lemma posa_reverse_suffix {G : SimpleGraph α} {k : ℕ} (hk2 : 2 ≤ k)
    (f : Fin k ↪ α) (hf : isFinPath G k f)
    {m : ℕ} (hm : m + 1 < k)
    (hadj_bm : G.Adj (f ⟨k - 1, by omega⟩) (f ⟨m, by omega⟩)) :
    ∃ g : Fin k ↪ α,
      isFinPath G k g ∧
      Finset.univ.image g = Finset.univ.image f ∧
      g ⟨0, by omega⟩ = f ⟨0, by omega⟩ ∧
      g ⟨k - 1, by omega⟩ = f ⟨m + 1, hm⟩ := by
  let revMap : Fin k → Fin k := fun j =>
    if h : j.val ≤ m then ⟨j.val, j.isLt⟩
    else ⟨k - 1 - (j.val - (m + 1)), by omega⟩
  have hrev_invol : ∀ j : Fin k, revMap (revMap j) = j := by
    intro j
    by_cases hj : j.val ≤ m
    · simp only [revMap, hj, ↓reduceDIte]
    · simp only [revMap, hj, ↓reduceDIte]
      have hgt : ¬ (k - 1 - (j.val - (m + 1)) ≤ m) := by have := j.isLt; omega
      simp only [hgt, ↓reduceDIte]
      apply Fin.ext
      dsimp
      have := j.isLt
      omega
  have hrev_inj : Function.Injective revMap :=
    Function.LeftInverse.injective hrev_invol
  let g : Fin k ↪ α := ⟨fun j => f (revMap j), f.injective.comp hrev_inj⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro j hj
    change G.Adj (f (revMap ⟨j, by omega⟩)) (f (revMap ⟨j + 1, hj⟩))
    by_cases h1 : j + 1 ≤ m
    · have h0 : j ≤ m := by omega
      simp only [revMap, h0, h1, ↓reduceDIte]
      exact hf j hj
    · by_cases h0 : j ≤ m
      · have hjeq : j = m := by omega
        subst j
        have hm0 : m ≤ m := le_rfl
        have hm1 : ¬ (m + 1 ≤ m) := by omega
        simp only [revMap, hm0, hm1, ↓reduceDIte]
        have hsub : k - 1 - (m + 1 - (m + 1)) = k - 1 := by omega
        have hfin : (⟨k - 1 - (m + 1 - (m + 1)), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
          Fin.ext hsub
        rw [hfin]
        exact hadj_bm.symm
      · have hstep : k - 1 - (j - (m + 1)) = (k - 1 - (j + 1 - (m + 1))) + 1 := by omega
        simp only [revMap, h0, h1, ↓reduceDIte]
        have hadj := hf (k - 1 - (j + 1 - (m + 1))) (by omega)
        have hfin : (⟨k - 1 - (j - (m + 1)), by omega⟩ : Fin k) =
            ⟨(k - 1 - (j + 1 - (m + 1))) + 1, by omega⟩ := Fin.ext hstep
        rw [hfin]
        exact hadj.symm
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨revMap j, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨revMap i, by change f (revMap (revMap i)) = f i; rw [hrev_invol]⟩
  · change f (revMap ⟨0, by omega⟩) = f ⟨0, by omega⟩
    simp [revMap]
  · change f (revMap ⟨k - 1, by omega⟩) = f ⟨m + 1, hm⟩
    have hnot : ¬ (k - 1 ≤ m) := by omega
    simp only [revMap, hnot, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp
    omega

/-- Ore's Hamiltonian-path condition implies `G.Connected`. -/
lemma connected_of_ore_path [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hore : ∀ u v : α, u ≠ v → ¬ G.Adj u v → Fintype.card α - 1 ≤ G.degree u + G.degree v) :
    G.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · by_contra hnr
    have hna : ¬ G.Adj u v := fun hadj => hnr hadj.reachable
    have hdeg_ge := hore u v huv hna
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hwu
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwv
      exact hnr (huw.reachable.trans hvw.symm.reachable)
    have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆
        ((Finset.univ : Finset α).erase u).erase v := by
      intro w hw
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, Finset.mem_univ w⟩
      · intro rfl
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact hna ((G.mem_neighborFinset u w).mp h1)
        · exact G.ne_of_adj ((G.mem_neighborFinset w w).mp h2) rfl
      · intro rfl
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact G.ne_of_adj ((G.mem_neighborFinset w w).mp h1) rfl
        · exact hna ((G.mem_neighborFinset v w).mp h2).symm
    have hcard_u := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree] at hcard_u
    have hv_in : v ∈ (Finset.univ : Finset α).erase u :=
      Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ] at hcard_u
    have hn2 : 2 ≤ Fintype.card α := by
      have : Nontrivial α := ⟨⟨u, v, huv⟩⟩
      exact Fintype.one_lt_card
    omega

/-- **Theorem 2.1 (`ore_traceable`)**: Classical Ore Traceability Theorem. Every nonempty finite
graph with $\deg(u) + \deg(v) \ge |V| - 1$ for all distinct non-adjacent $u \ne v$ has a
Hamiltonian path. -/
theorem ore_traceable [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hore : ∀ u v : α, u ≠ v → ¬ G.Adj u v → Fintype.card α - 1 ≤ G.degree u + G.degree v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hconn : G.Connected := connected_of_ore_path G hore
  have hn_pos : 1 ≤ Fintype.card α := Fintype.card_pos
  let S_len : Finset ℕ := (Finset.Icc 1 (Fintype.card α)).filter
    (fun k => ∃ f : Fin k ↪ α, isFinPath G k f)
  have h1_mem : 1 ∈ S_len := by
    obtain ⟨u₀⟩ := ‹Nonempty α›
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, hn_pos⟩, ⟨fun _ => u₀, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
    intro i hi; omega
  obtain ⟨k, hk_def⟩ : ∃ k, S_len.max' ⟨1, h1_mem⟩ = k := ⟨_, rfl⟩
  have hk_mem : k ∈ S_len := hk_def ▸ Finset.max'_mem S_len ⟨1, h1_mem⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at hk_mem
  rcases hk_mem with ⟨⟨hk1, hkn⟩, ⟨f, hf⟩⟩
  have h_no_ext : k < Fintype.card α → ¬ ∃ g : Fin (k + 1) ↪ α, isFinPath G (k + 1) g := by
    intro hlt hex
    have hmem : k + 1 ∈ S_len := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hex⟩
    have := Finset.le_max' S_len (k + 1) hmem
    omega
  by_cases hfull : k = Fintype.card α
  · subst hfull
    exact hamiltonian_of_full_isFinPath hn_pos f hf
  · exfalso
    have hk_lt : k < Fintype.card α := by omega
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk_eq1 : k = 1 := by omega
      exact h_no_ext hk_lt (extend_of_cycle_lt_card hconn hk1 hk_lt f hf (Or.inl hk_eq1))
    let a := f ⟨0, by omega⟩
    let b := f ⟨k - 1, by omega⟩
    have hab_ne : a ≠ b := fun h => by
      have := Fin.mk.inj (f.injective h)
      omega
    have h_not_adj_ab : ¬ G.Adj a b := fun hadj =>
      h_no_ext hk_lt (extend_of_cycle_lt_card hconn hk1 hk_lt f hf (Or.inr ⟨hk2, hadj.symm⟩))
    have hb_in : ∀ w, G.Adj b w → w ∈ Finset.univ.image f := by
      intro w hadj
      by_contra hnot
      exact h_no_ext hk_lt (extend_isFinPath_right hk1 f hf hnot hadj)
    have ha_in : ∀ w, G.Adj a w → w ∈ Finset.univ.image f := by
      intro w hadj
      by_contra hnot
      let f_rev : Fin k ↪ α :=
        ⟨fun i => f ⟨k - 1 - i.val, by omega⟩,
         fun i₁ i₂ h => Fin.ext (by have := Fin.mk.inj (f.injective h); omega)⟩
      have hf_rev : isFinPath G k f_rev := isFinPath_reverse f hf
      have hnot_rev : w ∉ Finset.univ.image f_rev := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨⟨k - 1 - i.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hadj_rev : G.Adj (f_rev ⟨k - 1, by omega⟩) w := by
        have h0 : k - 1 - (k - 1) = 0 := Nat.sub_self _
        change G.Adj (f ⟨k - 1 - (k - 1), _⟩) w
        have hfin : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext h0
        rw [hfin]
        exact hadj
      exact h_no_ext hk_lt (extend_isFinPath_right hk1 f_rev hf_rev hnot_rev hadj_rev)
    let A_idx : Finset (Fin (k - 1)) :=
      Finset.univ.filter (fun i => G.Adj a (f ⟨i.val + 1, by omega⟩))
    let B_idx : Finset (Fin (k - 1)) :=
      Finset.univ.filter (fun i => G.Adj b (f ⟨i.val, by omega⟩))
    have hdeg_a : G.degree a ≤ A_idx.card := by
      rw [← G.card_neighborFinset_eq_degree]
      let mapA : Fin (k - 1) ↪ α :=
        ⟨fun i => f ⟨i.val + 1, by omega⟩,
         fun i₁ i₂ h => Fin.ext (by have := Fin.mk.inj (f.injective h); omega)⟩
      have hsub : G.neighborFinset a ⊆ A_idx.map mapA := by
        intro w hw
        have hadj : G.Adj a w := (G.mem_neighborFinset a w).mp hw
        obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp (ha_in _ hadj)
        have hidx_lt := idx.isLt
        have hidx_ne0 : idx.val ≠ 0 := by
          intro h0
          have hf0 : idx = ⟨0, by omega⟩ := Fin.ext h0
          rw [hf0] at hadj
          exact G.ne_of_adj hadj rfl
        let i : Fin (k - 1) := ⟨idx.val - 1, by omega⟩
        have h_idx_eq : (⟨i.val + 1, by omega⟩ : Fin k) = idx := by
          apply Fin.ext; dsimp [i]; omega
        have hmap : mapA i = f idx := by
          change f ⟨i.val + 1, _⟩ = f idx
          rw [h_idx_eq]
        rw [← hmap]
        refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [h_idx_eq]
        exact hadj
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_map])
    have hdeg_b : G.degree b ≤ B_idx.card := by
      rw [← G.card_neighborFinset_eq_degree]
      let mapB : Fin (k - 1) ↪ α :=
        ⟨fun i => f ⟨i.val, by omega⟩,
         fun i₁ i₂ h => Fin.ext (Fin.mk.inj (f.injective h))⟩
      have hsub : G.neighborFinset b ⊆ B_idx.map mapB := by
        intro w hw
        have hadj : G.Adj b w := (G.mem_neighborFinset b w).mp hw
        obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp (hb_in _ hadj)
        have hidx_lt_k := idx.isLt
        have hidx_lt : idx.val < k - 1 := by
          by_contra hge
          have hfeq : idx = ⟨k - 1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hfeq] at hadj
          exact G.ne_of_adj hadj rfl
        let i : Fin (k - 1) := ⟨idx.val, hidx_lt⟩
        exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_map])
    have h_ore_ab : Fintype.card α - 1 ≤ G.degree a + G.degree b := hore a b hab_ne h_not_adj_ab
    have hinter_ne : (A_idx ∩ B_idx).Nonempty := by
      apply Finset.card_pos.mp
      have hu_le : (A_idx ∪ B_idx).card ≤ k - 1 := by
        calc
          (A_idx ∪ B_idx).card ≤ (Finset.univ : Finset (Fin (k - 1))).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = k - 1 := Finset.card_fin _
      have := Finset.card_union_add_card_inter A_idx B_idx
      omega
    obtain ⟨i₀, hi₀⟩ := hinter_ne
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi₀
    have hadj_ai : G.Adj a (f ⟨i₀.val + 1, by omega⟩) := hi₀.1.2
    have hadj_bi : G.Adj b (f ⟨i₀.val, by omega⟩) := hi₀.2.2
    obtain ⟨g, hg_path, -, hg0, hgk⟩ :=
      posa_reverse_suffix hk2 f hf (m := i₀.val) (by omega) hadj_bi
    have hadj_close : G.Adj (g ⟨k - 1, by omega⟩) (g ⟨0, by omega⟩) := by
      rw [hgk, hg0]
      exact hadj_ai.symm
    exact h_no_ext hk_lt (extend_of_cycle_lt_card hconn hk1 hk_lt g hg_path (Or.inr ⟨hk2, hadj_close⟩))

end FinPathEngine

/-! ## Section 3: Universal Resolution for Diameter $\le 2$ (`conjecture189_of_ediam_le_two`) -/

section DiamLeTwo

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Nontrivial α] in
/-- When `G` is connected and `G.ediam ≤ 2`, `distEven G v = Fintype.card α - G.degree v` identically. -/
lemma distEven_eq_card_sub_degree_of_ediam_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hdiam : G.ediam ≤ 2) (v : α) :
    distEven G v = Fintype.card α - G.degree v := by
  unfold distEven
  have hfilter : (Finset.univ.filter fun w => Even (G.dist v w)) =
      Finset.univ \ G.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset]
    constructor
    · intro heven hadj
      have hd1 : G.dist v w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rw [hd1] at heven
      rcases heven with ⟨r, hr⟩
      omega
    · intro hnot_adj
      by_cases hvw : v = w
      · subst hvw; exact ⟨0, by simp [SimpleGraph.dist_self]⟩
      · have hed : G.edist v w ≤ 2 := le_trans SimpleGraph.edist_le_ediam hdiam
        rw [← (h.preconnected v w).coe_dist_eq_edist] at hed
        have hd_le2 : G.dist v w ≤ 2 := by exact_mod_cast hed
        have hd_ne0 : G.dist v w ≠ 0 :=
          WrittenOnTheWallII.GraphConjecture133.dist_ne_zero_of_reachable_ne (h v w) hvw
        have hd_ne1 : G.dist v w ≠ 1 := by
          rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
          exact hnot_adj
        have hd2 : G.dist v w = 2 := by omega
        exact ⟨1, hd2⟩
  rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    G.card_neighborFinset_eq_degree]

/-- **Theorem 2.2 (`conjecture189.variants.ediam_le_two`)**: WOWII Conjecture 189 holds universally
for all nontrivial connected simple graphs of diameter at most $2$. -/
theorem conjecture189_of_ediam_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hdiam : G.ediam ≤ 2)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  apply ore_traceable G
  intro u v huv _hna
  have hu_even : distEven G u ≤ 1 + secondSmallestDegree G :=
    le_trans (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)) hσ
  have hv_even : distEven G v ≤ 1 + secondSmallestDegree G :=
    le_trans (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)) hσ
  rw [distEven_eq_card_sub_degree_of_ediam_le_two G h hdiam u] at hu_even
  rw [distEven_eq_card_sub_degree_of_ediam_le_two G h hdiam v] at hv_even
  have hu_lt : G.degree u < Fintype.card α := G.degree_lt_card_verts u
  have hv_lt : G.degree v < Fintype.card α := G.degree_lt_card_verts v
  rcases secondSmallestDegree_le_of_ne G huv with hσ_u | hσ_v
  · omega
  · omega

end DiamLeTwo

/-! ## Section 4: Universal Resolution for Connected Bipartite Graphs & Trees -/

section BipartiteAndTrees

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- Walk parity in a 2-colored graph: `Even w.length ↔ c u = c v`. -/
lemma walk_even_length_iff_color_eq {G : SimpleGraph α} {c : α → Fin 2}
    (hc : ∀ {x y : α}, G.Adj x y → c x ≠ c y) :
    ∀ {u v : α} (w : G.Walk u v), Even w.length ↔ c u = c v := by
  intro u v w
  induction w with
  | nil => simp
  | @cons x y z hadj rest ih =>
    have hxy : c x ≠ c y := hc hadj
    simp only [SimpleGraph.Walk.length_cons]
    have hpar : Even (rest.length + 1) ↔ ¬ Even rest.length := by
      constructor
      · rintro ⟨r, hr⟩ ⟨s, hs⟩; omega
      · intro hne
        rcases Nat.even_or_odd rest.length with he | ⟨r, hr⟩
        · exact absurd he hne
        · exact ⟨r + 1, by omega⟩
    rw [hpar, ih]
    rcases fin2_eq_zero_or_one (c x) with hx | hx <;>
      rcases fin2_eq_zero_or_one (c y) with hy | hy <;>
      rcases fin2_eq_zero_or_one (c z) with hz | hz <;> simp_all

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- Along a `Fin k` path in a 2-colored graph, vertex colors alternate by index parity. -/
lemma finPath_color_parity {G : SimpleGraph α} {c : α → Fin 2}
    (hc : ∀ {x y : α}, G.Adj x y → c x ≠ c y)
    {k : ℕ} (hk1 : 1 ≤ k) (f : Fin k ↪ α) (hf : isFinPath G k f) :
    ∀ j : Fin k, (c (f j) = c (f ⟨0, by omega⟩)) ↔ Even j.val := by
  intro ⟨j, hj⟩
  induction j with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < k := by omega
    have hadj : G.Adj (f ⟨i, hi_lt⟩) (f ⟨i + 1, hj⟩) := hf i hj
    have hne : c (f ⟨i, hi_lt⟩) ≠ c (f ⟨i + 1, hj⟩) := hc hadj
    have ih' : (c (f ⟨i, hi_lt⟩) = c (f ⟨0, by omega⟩)) ↔ Even i := ih hi_lt
    have hpar : Even (i + 1) ↔ ¬ Even i := by
      constructor
      · rintro ⟨r, hr⟩ ⟨s, hs⟩; omega
      · intro hn
        rcases Nat.even_or_odd i with he | ⟨r, hr⟩
        · exact absurd he hn
        · exact ⟨r + 1, by omega⟩
    change (c (f ⟨i + 1, hj⟩) = c (f ⟨0, by omega⟩)) ↔ Even (i + 1)
    rw [hpar, ← ih']
    rcases fin2_eq_zero_or_one (c (f ⟨i, hi_lt⟩)) with h1 | h1 <;>
      rcases fin2_eq_zero_or_one (c (f ⟨i + 1, hj⟩)) with h2 | h2 <;>
      rcases fin2_eq_zero_or_one (c (f ⟨0, by omega⟩)) with h0 | h0 <;> simp_all

/-- **Theorem 2.3 (`conjecture189.variants.isBipartite`)**: WOWII Conjecture 189 holds universally
for all nontrivial connected bipartite graphs. -/
theorem conjecture189_of_isBipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hbip : G.IsBipartite)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨c0, hc0⟩ := hbip
  have hex_norm : ∃ (c : α → Fin 2),
      (∀ {x y : α}, G.Adj x y → c x ≠ c y) ∧
      (Finset.univ.filter fun v => c v = 1).card ≤ (Finset.univ.filter fun v => c v = 0).card := by
    by_cases hle : (Finset.univ.filter fun v => c0 v = 1).card ≤
        (Finset.univ.filter fun v => c0 v = 0).card
    · exact ⟨c0, fun hadj => hc0 hadj, hle⟩
    · refine ⟨fun v => 1 - c0 v, ?_, ?_⟩
      · intro x y hadj heq
        have hne : c0 x ≠ c0 y := hc0 hadj
        rcases fin2_eq_zero_or_one (c0 x) with hx | hx <;>
          rcases fin2_eq_zero_or_one (c0 y) with hy | hy <;> simp_all
      · have h0 : (Finset.univ.filter fun v => (1 : Fin 2) - c0 v = 0) =
            Finset.univ.filter fun v => c0 v = 1 := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases fin2_eq_zero_or_one (c0 v) with hcv | hcv <;> simp [hcv]
        have h1 : (Finset.univ.filter fun v => (1 : Fin 2) - c0 v = 1) =
            Finset.univ.filter fun v => c0 v = 0 := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases fin2_eq_zero_or_one (c0 v) with hcv | hcv <;> simp [hcv]
        dsimp only
        rw [h0, h1]
        omega
  obtain ⟨c, hc, hBA⟩ := hex_norm
  let A : Finset α := Finset.univ.filter fun v => c v = 0
  let B : Finset α := Finset.univ.filter fun v => c v = 1
  change B.card ≤ A.card at hBA
  have hAB_part : A.card + B.card = Fintype.card α := by
    have hB_eq : B = Finset.univ.filter fun v => ¬ (c v = 0) := by
      ext v; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin2_eq_zero_or_one (c v) with hcv | hcv <;> simp [hcv]
    rw [hB_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne α
  have hex_edge : ∃ u v : α, G.Adj u v := by
    obtain ⟨w⟩ := h x₀ y₀
    cases w with
    | nil => exact absurd rfl hxy₀
    | @cons _ z _ hadj _ => exact ⟨x₀, z, hadj⟩
  obtain ⟨e₁, e₂, he_adj⟩ := hex_edge
  have hB_pos : 1 ≤ B.card := by
    show 0 < B.card
    apply Finset.card_pos.mpr
    have hne := hc he_adj
    rcases fin2_eq_zero_or_one (c e₁) with h1 | h1 <;>
      rcases fin2_eq_zero_or_one (c e₂) with h2 | h2
    · simp_all
    · exact ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · exact ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    · simp_all
  have hA_pos : 1 ≤ A.card := le_trans hB_pos hBA
  have h_distEven_A : ∀ u ∈ A, distEven G u = A.card := by
    intro u hu
    have hcu : c u = 0 := (Finset.mem_filter.mp hu).2
    unfold distEven
    congr 1
    ext w
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨p, hp⟩ := (h u w).exists_walk_length_eq_dist
    rw [← hp, walk_even_length_iff_color_eq hc p, hcu, eq_comm]
  obtain ⟨a_rep, ha_rep⟩ := Finset.card_pos.mp hA_pos
  have hA_le_σ : A.card ≤ 1 + secondSmallestDegree G := by
    rw [← h_distEven_A a_rep ha_rep]
    exact le_trans (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨a_rep, Finset.mem_univ _, rfl⟩)) hσ
  have hdeg_le_B : ∀ u ∈ A, G.degree u ≤ B.card := by
    intro u hu
    have hcu : c u = 0 := (Finset.mem_filter.mp hu).2
    rw [← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro w hw
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hne : c u ≠ c w := hc hadj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases fin2_eq_zero_or_one (c w) with hcw | hcw <;> simp_all
  by_cases hA1 : A.card = 1
  · have hB1 : B.card = 1 := by omega
    have hcard2 : Fintype.card α = 2 := by omega
    refine ⟨e₁, e₂, SimpleGraph.Walk.cons he_adj SimpleGraph.Walk.nil, ?_⟩
    refine SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨?_, by simp [hcard2]⟩
    refine SimpleGraph.Walk.IsPath.mk' ?_
    simp [he_adj.ne]
  have hA2 : 2 ≤ A.card := by omega
  have hσ_le_B : secondSmallestDegree G ≤ B.card := by
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    rcases secondSmallestDegree_le_of_ne G hu_ne with h1 | h2
    · exact le_trans h1 (hdeg_le_B u₁ hu₁)
    · exact le_trans h2 (hdeg_le_B u₂ hu₂)
  by_cases hunbal : A.card = B.card + 1
  · let m := B.card
    have hσ_eq_m : secondSmallestDegree G = m := by omega
    obtain ⟨a_star, ha_starA, ha_min⟩ := Finset.exists_min_image A (fun u => G.degree u) ⟨a_rep, ha_rep⟩
    have h_complete : ∀ a ∈ A.erase a_star, ∀ b ∈ B, G.Adj a b := by
      intro a ha b hb
      have haA : a ∈ A := Finset.mem_of_mem_erase ha
      have ha_ne : a ≠ a_star := Finset.ne_of_mem_erase ha
      have hdeg_ge : m ≤ G.degree a := by
        rcases secondSmallestDegree_le_of_ne G ha_ne with h1 | h2
        · omega
        · have := ha_min a haA; omega
      have hsub : G.neighborFinset a ⊆ B := by
        intro w hw
        have hadj := (G.mem_neighborFinset a w).mp hw
        have hne := hc hadj
        have hca := (Finset.mem_filter.mp haA).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases fin2_eq_zero_or_one (c w) with hcw | hcw <;> simp_all
      have heq_B : G.neighborFinset a = B :=
        Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; exact hdeg_ge)
      exact (G.mem_neighborFinset a b).mp (heq_B ▸ hb)
    obtain ⟨b_any, hb_any⟩ := Finset.card_pos.mp hB_pos
    have ha_b_ne : a_star ≠ b_any := by
      intro rfl
      have h0 := (Finset.mem_filter.mp ha_starA).2
      have h1 := (Finset.mem_filter.mp hb_any).2
      rw [h0] at h1; exact absurd h1 (by decide)
    obtain ⟨w_ab⟩ := h a_star b_any
    have hex_b0 : ∃ b₀ ∈ B, G.Adj a_star b₀ := by
      cases w_ab with
      | nil => exact absurd rfl ha_b_ne
      | @cons _ z _ hadj _ =>
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hadj⟩
        have hne := hc hadj
        have h0 := (Finset.mem_filter.mp ha_starA).2
        rcases fin2_eq_zero_or_one (c z) with hcz | hcz <;> simp_all
    obtain ⟨b₀, hb₀B, hadj_ab0⟩ := hex_b0
    have hcard_Ae : (A.erase a_star).card = m := by
      rw [Finset.card_erase_of_mem ha_starA, hunbal]; omega
    have hcard_Be : (B.erase b₀).card = m - 1 := by
      rw [Finset.card_erase_of_mem hb₀B]
    let eA : Fin m ≃ ↑(A.erase a_star) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_Ae])).symm
    let eB : Fin (m - 1) ≃ ↑(B.erase b₀) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_Be])).symm
    have hn_eq : Fintype.card α = 2 * m + 1 := by dsimp [m]; omega
    let pathFun : Fin (Fintype.card α) → α := fun idx =>
      if idx.val = 0 then a_star
      else if h1 : idx.val = 1 then b₀
      else if hpar : idx.val % 2 = 0 then (eA ⟨idx.val / 2 - 1, by have := idx.isLt; omega⟩).1
      else (eB ⟨idx.val / 2 - 1, by have := idx.isLt; omega⟩).1
    have h_disj_AB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h0 := (Finset.mem_filter.mp hvA).2
      have h1 := (Finset.mem_filter.mp hvB).2
      rw [h0] at h1; exact absurd h1 (by decide)
    have h_ne_AB : ∀ u ∈ A, ∀ v ∈ B, u ≠ v :=
      fun u hu v hv huv => Finset.disjoint_left.mp h_disj_AB hu (huv ▸ hv)
    have hpath_inj : Function.Injective pathFun := by
      intro i₁ i₂ heq
      have hi1_lt := i₁.isLt
      have hi2_lt := i₂.isLt
      dsimp [pathFun] at heq
      by_cases h10 : i₁.val = 0
      · simp only [h10, ↓reduceIte] at heq
        by_cases h20 : i₂.val = 0
        · exact Fin.ext (by omega)
        · simp only [h20, ↓reduceIte] at heq
          by_cases h21 : i₂.val = 1
          · simp only [h21, ↓reduceDIte] at heq
            exact absurd heq (h_ne_AB _ ha_starA _ hb₀B)
          · simp only [h21, ↓reduceDIte] at heq
            split_ifs at heq with hp2
            · exact absurd heq.symm (Finset.ne_of_mem_erase (Subtype.prop _))
            · exact absurd heq (h_ne_AB _ ha_starA _ (Finset.mem_of_mem_erase (Subtype.prop _)))
      · simp only [h10, ↓reduceIte] at heq
        by_cases h20 : i₂.val = 0
        · simp only [h20, ↓reduceIte] at heq
          by_cases h11 : i₁.val = 1
          · simp only [h11, ↓reduceDIte] at heq
            exact absurd heq.symm (h_ne_AB _ ha_starA _ hb₀B)
          · simp only [h11, ↓reduceDIte] at heq
            split_ifs at heq with hp1
            · exact absurd heq (Finset.ne_of_mem_erase (Subtype.prop _))
            · exact absurd heq.symm (h_ne_AB _ ha_starA _ (Finset.mem_of_mem_erase (Subtype.prop _)))
        · simp only [h20, ↓reduceIte] at heq
          by_cases h11 : i₁.val = 1
          · simp only [h11, ↓reduceDIte] at heq
            by_cases h21 : i₂.val = 1
            · exact Fin.ext (by omega)
            · simp only [h21, ↓reduceDIte] at heq
              split_ifs at heq with hp2
              · exact absurd heq.symm (h_ne_AB _ (Finset.mem_of_mem_erase (Subtype.prop _)) _ hb₀B)
              · exact absurd heq.symm (Finset.ne_of_mem_erase (Subtype.prop _))
          · simp only [h11, ↓reduceDIte] at heq
            by_cases h21 : i₂.val = 1
            · simp only [h21, ↓reduceDIte] at heq
              split_ifs at heq with hp1
              · exact absurd heq (h_ne_AB _ (Finset.mem_of_mem_erase (Subtype.prop _)) _ hb₀B)
              · exact absurd heq (Finset.ne_of_mem_erase (Subtype.prop _))
            · simp only [h21, ↓reduceDIte] at heq
              split_ifs at heq with hp1 hp2 hp2
              · have hinj := Fin.mk.inj (eA.injective (Subtype.ext heq))
                exact Fin.ext (by omega)
              · exact absurd heq (h_ne_AB _ (Finset.mem_of_mem_erase (Subtype.prop _)) _
                  (Finset.mem_of_mem_erase (Subtype.prop _)))
              · exact absurd heq.symm (h_ne_AB _ (Finset.mem_of_mem_erase (Subtype.prop _)) _
                  (Finset.mem_of_mem_erase (Subtype.prop _)))
              · have hinj := Fin.mk.inj (eB.injective (Subtype.ext heq))
                exact Fin.ext (by omega)
    have hpath_adj : isFinPath G (Fintype.card α) ⟨pathFun, hpath_inj⟩ := by
      intro i hi
      change G.Adj (pathFun ⟨i, by omega⟩) (pathFun ⟨i + 1, hi⟩)
      by_cases hi0 : i = 0
      · subst hi0; simp [pathFun, hadj_ab0]
      · by_cases hi1 : i = 1
        · subst hi1
          simp only [pathFun, ↓reduceDIte]
          exact (h_complete _ (eA ⟨0, by omega⟩).2 b₀ hb₀B).symm
        · have hi0' : i ≠ 0 := hi0
          have hi1' : i ≠ 1 := hi1
          have hi1_1 : i + 1 ≠ 1 := by omega
          dsimp [pathFun]
          simp only [hi0', hi1', hi1_1, ↓reduceIte, ↓reduceDIte]
          by_cases hpar : i % 2 = 0
          · have hpar1 : ¬ ((i + 1) % 2 = 0) := by omega
            simp only [hpar, hpar1, ↓reduceDIte]
            exact h_complete _ (eA _).2 _ (Finset.mem_of_mem_erase (eB _).2)
          · have hpar1 : (i + 1) % 2 = 0 := by omega
            simp only [hpar, hpar1, ↓reduceDIte]
            exact (h_complete _ (eA _).2 _ (Finset.mem_of_mem_erase (eB _).2)).symm
    exact hamiltonian_of_full_isFinPath Fintype.card_pos ⟨pathFun, hpath_inj⟩ hpath_adj
  · -- Balanced case: `A.card = B.card = m` (`m ≥ 2`), `m - 1 ≤ secondSmallestDegree G`!
    have hAB_eq : A.card = B.card := by omega
    let m := A.card
    have hm2 : 2 ≤ m := hA2
    have hσ_ge : m - 1 ≤ secondSmallestDegree G := by dsimp [m]; omega
    have hn_eq : Fintype.card α = 2 * m := by dsimp [m]; omega
    have hn_pos : 1 ≤ Fintype.card α := Fintype.card_pos
    let S_len : Finset ℕ := (Finset.Icc 1 (Fintype.card α)).filter
      (fun k => ∃ f : Fin k ↪ α, isFinPath G k f)
    have h1_mem : 1 ∈ S_len := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_rfl, hn_pos⟩, ⟨fun _ => a_rep, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
      intro i hi; omega
    obtain ⟨k, hk_def⟩ : ∃ k, S_len.max' ⟨1, h1_mem⟩ = k := ⟨_, rfl⟩
    have hk_mem : k ∈ S_len := hk_def ▸ Finset.max'_mem S_len ⟨1, h1_mem⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hk_mem
    rcases hk_mem with ⟨⟨hk1, hkn⟩, ⟨f, hf⟩⟩
    have h_no_ext : k < Fintype.card α → ¬ ∃ g : Fin (k + 1) ↪ α, isFinPath G (k + 1) g := by
      intro hlt hex
      have hmem : k + 1 ∈ S_len := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hex⟩
      have := Finset.le_max' S_len (k + 1) hmem
      omega
    by_cases hfull : k = Fintype.card α
    · subst hfull
      exact hamiltonian_of_full_isFinPath hn_pos f hf
    · exfalso
      have hk_lt : k < Fintype.card α := by omega
      have hk2 : 2 ≤ k := by
        by_contra hlt2
        have hk_eq1 : k = 1 := by omega
        exact h_no_ext hk_lt (extend_of_cycle_lt_card h hk1 hk_lt f hf (Or.inl hk_eq1))
      let a := f ⟨0, by omega⟩
      let b := f ⟨k - 1, by omega⟩
      have hab_ne : a ≠ b := fun heq => by
        have := Fin.mk.inj (f.injective heq); omega
      have h_not_adj_ab : ¬ G.Adj a b := fun hadj =>
        h_no_ext hk_lt (extend_of_cycle_lt_card h hk1 hk_lt f hf (Or.inr ⟨hk2, hadj.symm⟩))
      have hb_in : ∀ g' : Fin k ↪ α, isFinPath G k g' →
          ∀ w, G.Adj (g' ⟨k - 1, by omega⟩) w → w ∈ Finset.univ.image g' := by
        intro g' hg' w hadj
        by_contra hnot
        exact h_no_ext hk_lt (extend_isFinPath_right hk1 g' hg' hnot hadj)
      have ha_in : ∀ w, G.Adj a w → w ∈ Finset.univ.image f := by
        intro w hadj
        let f_rev : Fin k ↪ α :=
          ⟨fun i => f ⟨k - 1 - i.val, by omega⟩,
           fun i₁ i₂ heq => Fin.ext (by have := Fin.mk.inj (f.injective heq); omega)⟩
        have hadj_rev : G.Adj (f_rev ⟨k - 1, by omega⟩) w := by
          have hfin : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self _)
          change G.Adj (f ⟨k - 1 - (k - 1), _⟩) w
          rw [hfin]; exact hadj
        have hm := hb_in f_rev (isFinPath_reverse f hf) w hadj_rev
        rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨k - 1 - i.val, by omega⟩, Finset.mem_univ _, rfl⟩
      have hpar_col := finPath_color_parity hc hk1 f hf
      have ha_odd_idx : ∀ idx : Fin k, G.Adj a (f idx) → ¬ Even idx.val := by
        intro idx hadj hev
        exact hc hadj ((hpar_col idx).mpr hev).symm
      rcases Nat.even_or_odd k with ⟨r, hr_even⟩ | ⟨r, hr_odd⟩
      · -- Case `k = r + r` (`1 ≤ r ≤ m - 1`):
        have hr_bounds : 1 ≤ r ∧ r ≤ m - 1 := by omega
        have hb_not_even : ¬ Even (k - 1) := by
          intro ⟨s, hs⟩; omega
        have hdeg_a_le : G.degree a ≤ r - 1 := by
          rw [← G.card_neighborFinset_eq_degree]
          let oddMap : Fin (r - 1) ↪ α :=
            ⟨fun t => f ⟨2 * t.val + 1, by have := t.isLt; omega⟩,
             fun t₁ t₂ heq => Fin.ext (by have := Fin.mk.inj (f.injective heq); omega)⟩
          have hsub : G.neighborFinset a ⊆ Finset.univ.map oddMap := by
            intro w hw
            have hadj : G.Adj a w := (G.mem_neighborFinset a w).mp hw
            obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp (ha_in _ hadj)
            have hidx_lt := idx.isLt
            have hnot_ev := ha_odd_idx idx hadj
            rcases Nat.even_or_odd idx.val with he | ⟨t, ht⟩
            · exact absurd he hnot_ev
            · have ht_lt : t < r - 1 := by
                by_contra hge
                have hfeq : idx = ⟨k - 1, by omega⟩ := by
                  apply Fin.ext; dsimp; omega
                rw [hfeq] at hadj
                exact h_not_adj_ab hadj
              refine Finset.mem_map.mpr ⟨⟨t, ht_lt⟩, Finset.mem_univ _, ?_⟩
              change f _ = f idx
              congr 1
              apply Fin.ext; dsimp; omega
          exact le_trans (Finset.card_le_card hsub) (by simp)
        have hdeg_b_le : G.degree b ≤ r - 1 := by
          rw [← G.card_neighborFinset_eq_degree]
          let evenMap : Fin (r - 1) ↪ α :=
            ⟨fun t => f ⟨2 * (t.val + 1), by have := t.isLt; omega⟩,
             fun t₁ t₂ heq => Fin.ext (by have := Fin.mk.inj (f.injective heq); omega)⟩
          have hsub : G.neighborFinset b ⊆ Finset.univ.map evenMap := by
            intro w hw
            have hadj : G.Adj b w := (G.mem_neighborFinset b w).mp hw
            obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp (hb_in f hf _ hadj)
            have hidx_lt := idx.isLt
            have hcb : c b ≠ c a := fun heq => hb_not_even ((hpar_col ⟨k - 1, by omega⟩).mp heq)
            have hc_idx : c (f idx) = c a := fin2_eq_of_ne_of_ne (hc hadj).symm hcb.symm
            have hev : Even idx.val := (hpar_col idx).mp hc_idx
            rcases hev with ⟨t, ht⟩
            have ht_ne0 : t ≠ 0 := by
              intro h0
              have hfeq : idx = ⟨0, by omega⟩ := by
                apply Fin.ext; dsimp; omega
              rw [hfeq] at hadj
              exact h_not_adj_ab hadj.symm
            refine Finset.mem_map.mpr ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            change f _ = f idx
            congr 1
            apply Fin.ext; dsimp; omega
          exact le_trans (Finset.card_le_card hsub) (by simp)
        exact not_two_lt_secondSmallestDegree G hab_ne (by omega) (by omega)
      · -- Case `k = 2 * r + 1` (`1 ≤ r ≤ m - 1`):
        have hr_bounds : 1 ≤ r ∧ r ≤ m - 1 := by omega
        have hb_even : Even (k - 1) := ⟨r, by omega⟩
        have hcb_eq_ca : c b = c a := (hpar_col ⟨k - 1, by omega⟩).mpr hb_even
        let oddSlots : Fin r ↪ α :=
          ⟨fun t => f ⟨2 * t.val + 1, by have := t.isLt; omega⟩,
           fun t₁ t₂ heq => Fin.ext (by have := Fin.mk.inj (f.injective heq); omega)⟩
        have h_sub_odd : ∀ u : α, c u = c a → (∀ w, G.Adj u w → w ∈ Finset.univ.image f) →
            G.neighborFinset u ⊆ Finset.univ.map oddSlots := by
          intro u hcu hu_in w hw
          have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
          obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp (hu_in _ hadj)
          have hidx_lt := idx.isLt
          have hnot_ev : ¬ Even idx.val := by
            intro hev
            have hci := (hpar_col idx).mpr hev
            exact hc hadj (hcu.trans hci.symm)
          rcases Nat.even_or_odd idx.val with he | ⟨t, ht⟩
          · exact absurd he hnot_ev
          · refine Finset.mem_map.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, ?_⟩
            change f _ = f idx
            congr 1
            apply Fin.ext; dsimp; omega
        by_cases hr_lt : r ≤ m - 2
        · have hda : G.degree a ≤ r := by
            rw [← G.card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_card (h_sub_odd a rfl ha_in)) (by simp)
          have hdb : G.degree b ≤ r := by
            rw [← G.card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_card (h_sub_odd b hcb_eq_ca (hb_in f hf))) (by simp)
          exact not_two_lt_secondSmallestDegree G hab_ne (by omega) (by omega)
        · -- Final tight subcase `r = m - 1` (`k = 2 * m - 1`):
          have hr_eq : r = m - 1 := by omega
          have hdiff_ne : (Finset.univ \ Finset.univ.image f).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Finset.card_image_of_injective _ f.injective, Finset.card_fin]
            omega
          obtain ⟨w_miss, hw_miss_mem⟩ := hdiff_ne
          rw [Finset.mem_sdiff] at hw_miss_mem
          have hw_not_im : w_miss ∉ Finset.univ.image f := hw_miss_mem.2
          let evenSlots : Fin (r + 1) ↪ α :=
            ⟨fun t => f ⟨2 * t.val, by have := t.isLt; omega⟩,
             fun t₁ t₂ heq => Fin.ext (by have := Fin.mk.inj (f.injective heq); omega)⟩
          let Part_ca : Finset α := Finset.univ.filter fun v => c v = c a
          have hPart_card : Part_ca.card = m := by
            rcases fin2_eq_zero_or_one (c a) with hca | hca
            · simp only [Part_ca, hca]; exact rfl
            · simp only [Part_ca, hca]; exact hAB_eq.symm
          have h_even_eq_Part : Finset.univ.map evenSlots = Part_ca := by
            apply Finset.eq_of_subset_of_card_le
            · intro v hv
              rcases Finset.mem_map.mp hv with ⟨t, -, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hpar_col ⟨2 * t.val, by have := t.isLt; omega⟩).mpr ⟨t.val, by dsimp; omega⟩⟩
            · rw [hPart_card, Finset.card_map, Finset.card_fin]; omega
          have hw_ne_a : w_miss ≠ a := by
            intro hwa
            rw [hwa] at hw_not_im
            exact hw_not_im (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
          obtain ⟨p_wa⟩ := h w_miss a
          have hex_nb : ∃ u_nb, G.Adj w_miss u_nb := by
            cases p_wa with
            | nil => exact absurd rfl hw_ne_a
            | @cons _ z _ hadj _ => exact ⟨z, hadj⟩
          obtain ⟨u_nb, hadj_wu⟩ := hex_nb
          have hcw_ne : c w_miss ≠ c a := by
            intro heq
            have hw_in_P : w_miss ∈ Part_ca := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
            rw [← h_even_eq_Part] at hw_in_P
            rcases Finset.mem_map.mp hw_in_P with ⟨t, -, rfl⟩
            exact hw_not_im (Finset.mem_image.mpr ⟨⟨2 * t.val, by have := t.isLt; omega⟩, Finset.mem_univ _, rfl⟩)
          have hcu_eq : c u_nb = c a := fin2_eq_of_ne_of_ne (hc hadj_wu).symm hcw_ne.symm
          have hu_in_even : u_nb ∈ Finset.univ.map evenSlots := by
            rw [h_even_eq_Part]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu_eq⟩
          obtain ⟨t_star, -, rfl⟩ := Finset.mem_map.mp hu_in_even
          have ht_lt_r1 := t_star.isLt
          have ht_ne0 : t_star.val ≠ 0 := by
            intro h0
            have hfeq : (⟨2 * t_star.val, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            have hadj_aw : G.Adj a w_miss := by
              have hw_adj' : G.Adj w_miss (f ⟨2 * t_star.val, by omega⟩) := hadj_wu
              rw [hfeq] at hw_adj'
              exact hw_adj'.symm
            exact hw_not_im (ha_in w_miss hadj_aw)
          have ht_ner : t_star.val ≠ r := by
            intro hr0
            have hfeq : (⟨2 * t_star.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            have hadj_bw : G.Adj b w_miss := by
              have hw_adj' : G.Adj w_miss (f ⟨2 * t_star.val, by omega⟩) := hadj_wu
              rw [hfeq] at hw_adj'
              exact hw_adj'.symm
            exact hw_not_im (hb_in f hf w_miss hadj_bw)
          have ht_range : 1 ≤ t_star.val ∧ t_star.val ≤ r - 1 := by omega
          let slot_b : Fin r := ⟨t_star.val - 1, by omega⟩
          have h_not_b_slot : oddSlots slot_b ∉ G.neighborFinset b := by
            intro hmem
            have hadj_bs : G.Adj b (f ⟨2 * (t_star.val - 1) + 1, by omega⟩) :=
              (G.mem_neighborFinset b _).mp hmem
            obtain ⟨g, hg_path, hg_im, -, hgk⟩ :=
              posa_reverse_suffix hk2 f hf (m := 2 * (t_star.val - 1) + 1) (by omega) hadj_bs
            have hgk_eq : g ⟨k - 1, by omega⟩ = evenSlots t_star := by
              rw [hgk]; change f _ = f _; congr 1; apply Fin.ext; dsimp; omega
            have hw_not_g : w_miss ∉ Finset.univ.image g := hg_im.symm ▸ hw_not_im
            exact hw_not_g (hb_in g hg_path w_miss (hgk_eq ▸ hadj_wu.symm))
          let slot_a : Fin r := ⟨t_star.val, by omega⟩
          have h_not_a_slot : oddSlots slot_a ∉ G.neighborFinset a := by
            intro hmem
            have hadj_as : G.Adj a (f ⟨2 * t_star.val + 1, by omega⟩) :=
              (G.mem_neighborFinset a _).mp hmem
            let f_rev : Fin k ↪ α :=
              ⟨fun i => f ⟨k - 1 - i.val, by omega⟩,
               fun i₁ i₂ heq => Fin.ext (by have := Fin.mk.inj (f.injective heq); omega)⟩
            have hf_rev : isFinPath G k f_rev := isFinPath_reverse f hf
            have hm_rev : (k - 1 - (2 * t_star.val + 1)) + 1 < k := by omega
            have hadj_rev : G.Adj (f_rev ⟨k - 1, by omega⟩)
                (f_rev ⟨k - 1 - (2 * t_star.val + 1), by omega⟩) := by
              have hf1 : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self _)
              have hf2 : (⟨k - 1 - (k - 1 - (2 * t_star.val + 1)), by omega⟩ : Fin k) =
                  ⟨2 * t_star.val + 1, by omega⟩ := by
                apply Fin.ext; dsimp; omega
              change G.Adj (f ⟨k - 1 - (k - 1), _⟩) (f ⟨k - 1 - (k - 1 - (2 * t_star.val + 1)), _⟩)
              rw [hf1, hf2]
              exact hadj_as
            obtain ⟨g, hg_path, hg_im, -, hgk⟩ :=
              posa_reverse_suffix hk2 f_rev hf_rev hm_rev hadj_rev
            have hgk_eq : g ⟨k - 1, by omega⟩ = evenSlots t_star := by
              rw [hgk]; change f _ = f _; congr 1; apply Fin.ext; dsimp; omega
            have hw_not_g : w_miss ∉ Finset.univ.image g := by
              intro hmg
              rw [hg_im] at hmg
              rcases Finset.mem_image.mp hmg with ⟨i, -, rfl⟩
              exact hw_not_im (Finset.mem_image.mpr ⟨⟨k - 1 - i.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            exact hw_not_g (hb_in g hg_path w_miss (hgk_eq ▸ hadj_wu.symm))
          have hda_le : G.degree a ≤ r - 1 := by
            rw [← G.card_neighborFinset_eq_degree]
            have hsub : G.neighborFinset a ⊆ (Finset.univ.map oddSlots).erase (oddSlots slot_a) :=
              Finset.subset_erase.mpr ⟨h_sub_odd a rfl ha_in, h_not_a_slot⟩
            have hmem_s : oddSlots slot_a ∈ Finset.univ.map oddSlots :=
              Finset.mem_map.mpr ⟨slot_a, Finset.mem_univ _, rfl⟩
            calc
              (G.neighborFinset a).card ≤ ((Finset.univ.map oddSlots).erase (oddSlots slot_a)).card :=
                Finset.card_le_card hsub
              _ = r - 1 := by rw [Finset.card_erase_of_mem hmem_s, Finset.card_map, Finset.card_fin]
          have hdb_le : G.degree b ≤ r - 1 := by
            rw [← G.card_neighborFinset_eq_degree]
            have hsub : G.neighborFinset b ⊆ (Finset.univ.map oddSlots).erase (oddSlots slot_b) :=
              Finset.subset_erase.mpr ⟨h_sub_odd b hcb_eq_ca (hb_in f hf), h_not_b_slot⟩
            have hmem_s : oddSlots slot_b ∈ Finset.univ.map oddSlots :=
              Finset.mem_map.mpr ⟨slot_b, Finset.mem_univ _, rfl⟩
            calc
              (G.neighborFinset b).card ≤ ((Finset.univ.map oddSlots).erase (oddSlots slot_b)).card :=
                Finset.card_le_card hsub
              _ = r - 1 := by rw [Finset.card_erase_of_mem hmem_s, Finset.card_map, Finset.card_fin]
          exact not_two_lt_secondSmallestDegree G hab_ne (by omega) (by omega)

/-- **Corollary 2.4 (`conjecture189.variants.isTree`)**: WOWII Conjecture 189 holds universally
for all nontrivial finite trees. -/
theorem conjecture189_of_isTree (T : SimpleGraph α) [DecidableRel T.Adj]
    (hT : T.IsTree)
    (hσ : (Finset.univ.image (distEven T)).max' (by simp) ≤ 1 + secondSmallestDegree T) :
    ∃ a b : α, ∃ p : T.Walk a b, p.IsHamiltonian :=
  conjecture189_of_isBipartite T hT.connected hT.isBipartite hσ

end BipartiteAndTrees

/-! ## Section 5: Infinite Tight Boundary Family $C_7[K_t]$ (`conjecture189_blowup_C7_obstruction`) -/

section BlowupC7

/-- Cyclic distance on `Fin 7`. -/
def cycDist7 (a b : Fin 7) : ℕ := min (b - a).val (a - b).val

lemma cycDist7_self : ∀ a : Fin 7, cycDist7 a a = 0 := by decide

lemma cycDist7_le_three : ∀ a b : Fin 7, cycDist7 a b ≤ 3 := by decide

lemma cycDist7_triangle : ∀ a b c : Fin 7, cycDist7 a c ≤ cycDist7 a b + cycDist7 b c := by
  decide

lemma cycDist7_le_one_iff : ∀ a b : Fin 7,
    cycDist7 a b ≤ 1 ↔ (a = b ∨ a + 1 = b ∨ b + 1 = a) := by decide

lemma cycDist7_eq_two_step : ∀ a b : Fin 7,
    cycDist7 a b = 2 → (a + 2 = b ∨ b + 2 = a) := by decide

lemma cycDist7_eq_three_step : ∀ a b : Fin 7,
    cycDist7 a b = 3 → (a + 3 = b ∨ b + 3 = a) := by decide

lemma fin7_add_one_add_one : ∀ a : Fin 7, (a + 1) + 1 = a + 2 := by decide

lemma fin7_add_two_add_one : ∀ a : Fin 7, (a + 2) + 1 = a + 3 := by decide

lemma card_cycDist7_le_one : ∀ a : Fin 7,
    (Finset.univ.filter (fun b : Fin 7 => cycDist7 a b ≤ 1)).card = 3 := by decide

lemma card_cycDist7_eq_two : ∀ a : Fin 7,
    (Finset.univ.filter (fun b : Fin 7 => cycDist7 a b = 2)).card = 2 := by decide

/-- Clique blow-up $C_7[K_t]$ on vertex set `Fin 7 × Fin t`. -/
def blowupC7 (t : ℕ) : SimpleGraph (Fin 7 × Fin t) where
  Adj u v := u ≠ v ∧ cycDist7 u.1 v.1 ≤ 1
  symm := ⟨fun u v h => ⟨h.1.symm, by
    have := (cycDist7_le_one_iff u.1 v.1).mp h.2
    rw [cycDist7_le_one_iff]
    rcases this with h0 | h1 | h2
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance (t : ℕ) : DecidableRel (blowupC7 t).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ cycDist7 u.1 v.1 ≤ 1))

lemma blowupC7_walk_cycDist_le {t : ℕ} :
    ∀ {u v : Fin 7 × Fin t} (w : (blowupC7 t).Walk u v), cycDist7 u.1 v.1 ≤ w.length := by
  intro u v w
  induction w with
  | nil => simp [cycDist7_self]
  | @cons x y z hadj rest ih =>
    have hxy : cycDist7 x.1 y.1 ≤ 1 := hadj.2
    have htri := cycDist7_triangle x.1 y.1 z.1
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma blowupC7_adj_step {t : ℕ} (u v : Fin 7 × Fin t) (h : u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) :
    (blowupC7 t).Adj u v := by
  refine ⟨fun heq => ?_, (cycDist7_le_one_iff u.1 v.1).mpr (Or.inr h)⟩
  have h1 : u.1 = v.1 := congrArg Prod.fst heq
  rcases h with ha | hb
  · rw [← h1] at ha
    have hne : ∀ x : Fin 7, x + 1 ≠ x := by decide
    exact hne u.1 ha
  · rw [h1] at hb
    have hne : ∀ x : Fin 7, x + 1 ≠ x := by decide
    exact hne v.1 hb

lemma blowupC7_exists_walk_le_three {t : ℕ} (ht : 1 ≤ t) (u v : Fin 7 × Fin t) :
    ∃ w : (blowupC7 t).Walk u v, w.length ≤ cycDist7 u.1 v.1 + (if u = v then 0 else if u.1 = v.1 then 1 else 0) := by
  let z₀ : Fin t := ⟨0, ht⟩
  by_cases huv : u = v
  · subst huv; exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · by_cases h1_eq : u.1 = v.1
    · have hadj : (blowupC7 t).Adj u v :=
        ⟨huv, by rw [h1_eq, cycDist7_self]; exact Nat.zero_le 1⟩
      refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_⟩
      simp [huv, h1_eq, cycDist7_self]
    · simp only [huv, h1_eq, ↓reduceIte, Nat.add_zero]
      have hbound := cycDist7_le_three u.1 v.1
      have hne0 : cycDist7 u.1 v.1 ≠ 0 := by
        intro h0
        have hzero : ∀ a b : Fin 7, cycDist7 a b = 0 → a = b := by decide
        exact h1_eq (hzero u.1 v.1 h0)
      by_cases hc1 : cycDist7 u.1 v.1 = 1
      · have hadj : (blowupC7 t).Adj u v := ⟨huv, by omega⟩
        exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp [hc1]⟩
      · by_cases hc2 : cycDist7 u.1 v.1 = 2
        · rcases cycDist7_eq_two_step u.1 v.1 hc2 with hstep | hstep
          · let m₁ : Fin 7 × Fin t := (u.1 + 1, z₀)
            have he1 : (blowupC7 t).Adj u m₁ := blowupC7_adj_step u m₁ (Or.inl rfl)
            have hm_eq : m₁.1 + 1 = v.1 := by
              rw [← hstep]; exact fin7_add_one_add_one u.1
            have he2 : (blowupC7 t).Adj m₁ v := blowupC7_adj_step m₁ v (Or.inl hm_eq)
            exact ⟨SimpleGraph.Walk.cons he1 (SimpleGraph.Walk.cons he2 SimpleGraph.Walk.nil), by simp [hc2]⟩
          · let m₁ : Fin 7 × Fin t := (v.1 + 1, z₀)
            have hm_eq : m₁.1 + 1 = u.1 := by
              rw [← hstep]; exact fin7_add_one_add_one v.1
            have he1 : (blowupC7 t).Adj u m₁ := blowupC7_adj_step u m₁ (Or.inr hm_eq)
            have he2 : (blowupC7 t).Adj m₁ v := blowupC7_adj_step m₁ v (Or.inr rfl)
            exact ⟨SimpleGraph.Walk.cons he1 (SimpleGraph.Walk.cons he2 SimpleGraph.Walk.nil), by simp [hc2]⟩
        · have hc3 : cycDist7 u.1 v.1 = 3 := by omega
          rcases cycDist7_eq_three_step u.1 v.1 hc3 with hstep | hstep
          · let m₁ : Fin 7 × Fin t := (u.1 + 1, z₀)
            let m₂ : Fin 7 × Fin t := (u.1 + 2, z₀)
            have he1 : (blowupC7 t).Adj u m₁ := blowupC7_adj_step u m₁ (Or.inl rfl)
            have h12 : m₁.1 + 1 = m₂.1 := fin7_add_one_add_one u.1
            have h2v : m₂.1 + 1 = v.1 := by
              rw [← hstep]; exact fin7_add_two_add_one u.1
            have he2 : (blowupC7 t).Adj m₁ m₂ := blowupC7_adj_step m₁ m₂ (Or.inl h12)
            have he3 : (blowupC7 t).Adj m₂ v := blowupC7_adj_step m₂ v (Or.inl h2v)
            exact ⟨SimpleGraph.Walk.cons he1 (SimpleGraph.Walk.cons he2 (SimpleGraph.Walk.cons he3 SimpleGraph.Walk.nil)), by simp [hc3]⟩
          · let m₁ : Fin 7 × Fin t := (v.1 + 2, z₀)
            let m₂ : Fin 7 × Fin t := (v.1 + 1, z₀)
            have h1u : m₁.1 + 1 = u.1 := by
              rw [← hstep]; exact fin7_add_two_add_one v.1
            have h21 : m₂.1 + 1 = m₁.1 := fin7_add_one_add_one v.1
            have he1 : (blowupC7 t).Adj u m₁ := blowupC7_adj_step u m₁ (Or.inr h1u)
            have he2 : (blowupC7 t).Adj m₁ m₂ := blowupC7_adj_step m₁ m₂ (Or.inr h21)
            have he3 : (blowupC7 t).Adj m₂ v := blowupC7_adj_step m₂ v (Or.inr rfl)
            exact ⟨SimpleGraph.Walk.cons he1 (SimpleGraph.Walk.cons he2 (SimpleGraph.Walk.cons he3 SimpleGraph.Walk.nil)), by simp [hc3]⟩

/-- **Theorem 2.5 (`conjecture189_blowup_C7_obstruction`)**: Infinite Tight Boundary Family $C_7[K_t]$.
For every $t \ge 1$, the clique blow-up `blowupC7 t` on `Fin 7 × Fin t` is nontrivial, connected,
$(3t - 1)$-regular, and satisfies $\max_v \operatorname{dist}_{\mathrm{even}}(v) = 2t + 1 \le 3t = 1 + \sigma$,
while exhibiting unbounded vertex excess $|V| - 2\sigma = t + 2 \to \infty$ over the Dirac/Ore threshold. -/
theorem conjecture189_blowup_C7_obstruction (t : ℕ) (ht : 1 ≤ t) :
    (blowupC7 t).Connected ∧
    (∀ u : Fin 7 × Fin t, (blowupC7 t).degree u = 3 * t - 1) ∧
    secondSmallestDegree (blowupC7 t) = 3 * t - 1 ∧
    (∀ u : Fin 7 × Fin t, distEven (blowupC7 t) u = 2 * t + 1) ∧
    (Finset.univ.image (distEven (blowupC7 t))).max'
      (Finset.Nonempty.image ⟨((0 : Fin 7), ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤
      1 + secondSmallestDegree (blowupC7 t) ∧
    Fintype.card (Fin 7 × Fin t) = 2 * secondSmallestDegree (blowupC7 t) + (t + 2) := by
  have hconn : (blowupC7 t).Connected := @SimpleGraph.Connected.mk _ _ (fun u v => by
    obtain ⟨w, -⟩ := blowupC7_exists_walk_le_three ht u v
    exact w.reachable) ⟨((0 : Fin 7), ⟨0, ht⟩)⟩
  have hdeg : ∀ u : Fin 7 × Fin t, (blowupC7 t).degree u = 3 * t - 1 := by
    intro u
    rw [← (blowupC7 t).card_neighborFinset_eq_degree]
    let S7 : Finset (Fin 7) := Finset.univ.filter (fun x : Fin 7 => cycDist7 u.1 x ≤ 1)
    have hnb_eq : (blowupC7 t).neighborFinset u = (S7 ×ˢ (Finset.univ : Finset (Fin t))).erase u := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      change (u ≠ v ∧ cycDist7 u.1 v.1 ≤ 1) ↔ v ∈ (S7 ×ˢ (Finset.univ : Finset (Fin t))).erase u
      simp only [Finset.mem_erase, Finset.mem_product, S7, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true, ne_comm]
    have hu_mem : u ∈ S7 ×ˢ (Finset.univ : Finset (Fin t)) := by
      simp [S7, cycDist7_self]
    rw [hnb_eq, Finset.card_erase_of_mem hu_mem, Finset.card_product, card_cycDist7_le_one u.1,
      Finset.card_fin]
  have hσ_eq : secondSmallestDegree (blowupC7 t) = 3 * t - 1 := by
    let M : Multiset ℕ := Finset.univ.val.map fun w : Fin 7 × Fin t => (blowupC7 t).degree w
    have hL_len : (M.sort (· ≤ ·)).length = 7 * t := by
      rw [Multiset.length_sort, Multiset.card_map]
      change Fintype.card (Fin 7 × Fin t) = 7 * t
      simp [Fintype.card_prod]
    have hσ_def : secondSmallestDegree (blowupC7 t) = (M.sort (· ≤ ·)).getD 1 0 := rfl
    have h_mem_iff : ∀ x, x ∈ M.sort (· ≤ ·) ↔ x ∈ M := fun x => Multiset.mem_sort (· ≤ ·)
    rcases hL_def : M.sort (· ≤ ·) with _ | ⟨d₀, _ | ⟨d₁, rest⟩⟩
    · rw [hL_def] at hL_len; simp at hL_len; omega
    · rw [hL_def] at hL_len; simp at hL_len; omega
    rw [hL_def] at hσ_def
    have hd1_in : d₁ ∈ M := by
      apply (h_mem_iff d₁).mp
      rw [hL_def]; simp
    rcases Multiset.mem_map.mp hd1_in with ⟨w, -, hw⟩
    simpa [hσ_def, ← hw] using hdeg w
  have hdist_even : ∀ u : Fin 7 × Fin t, distEven (blowupC7 t) u = 2 * t + 1 := by
    intro u
    unfold distEven
    let T7 : Finset (Fin 7) := Finset.univ.filter (fun x : Fin 7 => cycDist7 u.1 x = 2)
    have hset_eq : (Finset.univ.filter fun v : Fin 7 × Fin t => Even ((blowupC7 t).dist u v)) =
        insert u (T7 ×ˢ (Finset.univ : Finset (Fin t))) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_product, T7, and_true]
      by_cases huv : v = u
      · subst huv; simp [SimpleGraph.dist_self]
      · simp only [huv, false_or]
        obtain ⟨w_up, hw_up⟩ := blowupC7_exists_walk_le_three ht u v
        obtain ⟨w_lo, hw_lo⟩ := (hconn u v).exists_walk_length_eq_dist
        have h_lo : cycDist7 u.1 v.1 ≤ (blowupC7 t).dist u v := hw_lo ▸ blowupC7_walk_cycDist_le w_lo
        have h_up : (blowupC7 t).dist u v ≤ w_up.length := (blowupC7 t).dist_le w_up
        by_cases h1 : u.1 = v.1
        · have hd1 : (blowupC7 t).dist u v = 1 := by
            simp only [Ne.symm huv, h1, ↓reduceIte, cycDist7_self] at hw_up
            have hd_ne0 := WrittenOnTheWallII.GraphConjecture133.dist_ne_zero_of_reachable_ne (hconn u v) (Ne.symm huv)
            omega
          rw [hd1, h1, cycDist7_self]
          constructor
          · rintro ⟨r, hr⟩; omega
          · intro h0; omega
        · simp only [Ne.symm huv, h1, ↓reduceIte, Nat.add_zero] at hw_up
          have hd_eq : (blowupC7 t).dist u v = cycDist7 u.1 v.1 := by omega
          rw [hd_eq]
          have hc_le3 := cycDist7_le_three u.1 v.1
          have hc_ne0 : cycDist7 u.1 v.1 ≠ 0 := by
            intro h0
            have hzero : ∀ a b : Fin 7, cycDist7 a b = 0 → a = b := by decide
            exact h1 (hzero u.1 v.1 h0)
          constructor
          · rintro ⟨r, hr⟩; omega
          · intro hc2; rw [hc2]; exact ⟨1, rfl⟩
    have hu_not_mem : u ∉ T7 ×ˢ (Finset.univ : Finset (Fin t)) := by
      simp [T7, cycDist7_self]
    rw [hset_eq, Finset.card_insert_of_notMem hu_not_mem, Finset.card_product,
      card_cycDist7_eq_two u.1, Finset.card_fin]
  have hmax_le : (Finset.univ.image (distEven (blowupC7 t))).max'
      (Finset.Nonempty.image ⟨((0 : Fin 7), ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤
      1 + secondSmallestDegree (blowupC7 t) := by
    apply Finset.max'_le
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, -, rfl⟩
    rw [hdist_even u, hσ_eq]
    omega
  have hexcess : Fintype.card (Fin 7 × Fin t) = 2 * secondSmallestDegree (blowupC7 t) + (t + 2) := by
    have hcard : Fintype.card (Fin 7 × Fin t) = 7 * t := by simp [Fintype.card_prod]
    rw [hcard, hσ_eq]
    omega
  exact ⟨hconn, hdeg, hσ_eq, hdist_even, hmax_le, hexcess⟩

end BlowupC7

end WrittenOnTheWallII.GraphConjecture189
