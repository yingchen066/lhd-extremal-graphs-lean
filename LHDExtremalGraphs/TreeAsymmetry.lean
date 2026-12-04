/-
Copyright 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LHDExtremalGraphs.LHDMetaTheory
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Pillar 5: Variational Gini Peeling & Tree Hitting-Time Asymmetry (`arXiv:2610.05663`)

Tamura, Palacios, and Petojević (`arXiv:2610.05663`, Oct 2026, Section 6) introduced the random-walk
hitting-time asymmetry functional of a finite connected graph `G`:
$$\mathcal{A}(G) := \frac{1}{2} \sum_{\{u, v\} \subseteq V(G)} |E_u T_v - E_v T_u|,$$
and asked whether every finite tree $T$ on $n \ge 2$ vertices satisfies $\mathcal{A}(T) \le \mathcal{A}(P_n)$
with equality if and only if $T \cong P_n$.

Using the internal variational rearrangement helper `LHDMetaTheory.variational_gini_diff_le` and
first-principles Markov harmonic equations, this module establishes:
1. **`hittingTimeAsymmetry_tree_eq_transmissionGini` (Lemma 1)**: Direct first-principles proof
   from `IsMarkovHittingTime` (without external probability axioms) that on every finite tree `T`,
   $E_u T_v = (|V| - 1) d_T(u, v) + \pi_T(v) - \pi_T(u)$ and $\mathcal{A}(T) = G(\pi_T)$.
2. **`hittingTimeAsymmetry_pathGraph_add_two`, `_even`, `_odd` (Lemma 2)**: Exact two-leaf peeling
   recurrence $\mathcal{A}(P_{n+2}) - \mathcal{A}(P_n) = \frac{n(n+1)(n+2)}{3}$ ($n \ge 1$) and
   exact quartic closed forms $\mathcal{A}(P_{2m}) = \frac{(2m)^2((2m)^2 - 4)}{24}$ ($m \ge 1$) and
   $\mathcal{A}(P_{2m+1}) = \frac{((2m+1)^2 - 1)((2m+1)^2 - 3)}{24}$.
3. **`variational_two_leaf_peeling_le` (`VD2` Variational Peeling Bound, Lemma 3)**: Isometric
   two-leaf deletion $T' = T - \{u_0, v_0\}$ and exact coupling to `LHDMetaTheory.variational_gini_diff_le`,
   eliminating potential rank inversions between $\pi_T$ and $\pi_{T'}$ and reducing the off-path
   drift to $2 \ell(y) = d_T(y, u_0) + d_T(y, v_0) - d_T(u_0, v_0)$.
4. **`hittingTimeAsymmetry_eq_pathGraph_of_card_le_three` &
   `hittingTimeAsymmetry_starGraph_lt_pathGraph`**: Unconditional resolution on all trees of order
   $n \le 3$ ($\mathcal{A}(T) = \mathcal{A}(P_n)$) and strict inequality $\mathcal{A}(S_n) < \mathcal{A}(P_n)$
   for all non-path star trees ($n \ge 4$).
-/

@[expose] public section

namespace TreeAsymmetry

open SimpleGraph Finset
open scoped BigOperators Classical

/-! ## Section 1: First-Principles Markov Hitting Times & Asymmetry Functional -/

section MarkovHittingTime

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- First-step Markov harmonic characterization of expected hitting times `H u v = E_u T_v` for the
simple random walk on `G`: `E_v T_v = 0`, and for `u ≠ v`,
`deg(u) * E_u T_v = deg(u) + ∑_{w ~ u} E_w T_v`. -/
structure IsMarkovHittingTime (H : V → V → ℝ) : Prop where
  diag : ∀ v : V, H v v = 0
  step : ∀ u v : V, u ≠ v →
    (G.degree u : ℝ) * H u v = (G.degree u : ℝ) + ∑ w ∈ G.neighborFinset u, H w v

/-- Vertex transmission (distance sum) `π_G(u) = ∑_{x ∈ V} d_G(u, x)`. -/
noncomputable def transmission (G : SimpleGraph V) (u : V) : ℕ :=
  ∑ x : V, G.dist u x

/-- Transmission Gini functional `G(π_G) = 1/2 * ∑_{u, v} |π_G(u) - π_G(v)|`, aligned directly
with `LHDMetaTheory.pairwiseGini`. -/
noncomputable def transmissionGini (G : SimpleGraph V) : ℝ :=
  LHDMetaTheory.pairwiseGini (fun u : V => (transmission G u : ℝ))

/-- Canonical expected hitting time `E_u T_v` on `G`, chosen from `IsMarkovHittingTime` when a
solution exists (which is unique on every finite connected graph). -/
noncomputable def hittingTime : V → V → ℝ :=
  if h : ∃ H : V → V → ℝ, IsMarkovHittingTime G H then Classical.choose h else fun _ _ => 0

/-- Hitting-time asymmetry functional (`arXiv:2610.05663`, Tamura–Palacios–Petojević):
`𝒜(G) = 1/2 * ∑_{{u, v} ⊆ V, u ≠ v} |E_u T_v - E_v T_u|`. -/
noncomputable def hittingTimeAsymmetry : ℝ :=
  (1 / 2 : ℝ) *
    ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag),
      Sym2.lift ⟨fun u v => |hittingTime G u v - hittingTime G v u|,
        fun _ _ => abs_sub_comm _ _⟩ s

end MarkovHittingTime

section MaximumPrincipleAndSym2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma IsMarkovHittingTime.sub_nonpos_of_connected {H₁ H₂ : V → V → ℝ}
    (hconn : G.Connected) (h₁ : IsMarkovHittingTime G H₁) (h₂ : IsMarkovHittingTime G H₂)
    (v : V) : ∀ u : V, H₁ u v - H₂ u v ≤ 0 := by
  let δ : V → ℝ := fun u => H₁ u v - H₂ u v
  have huniv : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hconn.nonempty
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ δ huniv
  have hmax_nonpos : δ u₀ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hstep_eq : ∀ x : V, δ x = δ u₀ → ∀ w ∈ G.neighborFinset x, δ w = δ u₀ := by
      intro x hx w hw
      have hxv : x ≠ v := by
        intro hEq
        subst hEq
        have hzero : δ x = 0 := by simp [δ, h₁.diag, h₂.diag]
        linarith
      have hdiff : (G.degree x : ℝ) * δ x = ∑ z ∈ G.neighborFinset x, δ z := by
        have s1 := h₁.step x v hxv
        have s2 := h₂.step x v hxv
        calc
          (G.degree x : ℝ) * (H₁ x v - H₂ x v)
              = (G.degree x : ℝ) * H₁ x v - (G.degree x : ℝ) * H₂ x v := mul_sub _ _ _
          _ = ((G.degree x : ℝ) + ∑ z ∈ G.neighborFinset x, H₁ z v) -
                ((G.degree x : ℝ) + ∑ z ∈ G.neighborFinset x, H₂ z v) := by rw [s1, s2]
          _ = ∑ z ∈ G.neighborFinset x, H₁ z v - ∑ z ∈ G.neighborFinset x, H₂ z v := by ring
          _ = ∑ z ∈ G.neighborFinset x, δ z := (Finset.sum_sub_distrib _ _).symm
      have hsum_zero : ∑ z ∈ G.neighborFinset x, (δ u₀ - δ z) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((G.neighborFinset x).card : ℝ) = (G.degree x : ℝ) := rfl
        rw [hcard, ← hx, hdiff, sub_self]
      have hnonneg : ∀ z ∈ G.neighborFinset x, 0 ≤ δ u₀ - δ z := by
        intro z _
        linarith [hu₀ z (Finset.mem_univ z)]
      have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero w hw
      linarith
    have hwalk : ∀ {a b : V} (p : G.Walk a b), δ a = δ u₀ → δ b = δ u₀ := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a c b hadj q ih =>
        intro ha
        exact ih (hstep_eq a ha c ((G.mem_neighborFinset a c).mpr hadj))
    obtain ⟨p⟩ := hconn u₀ v
    have hv_eq : δ v = δ u₀ := hwalk p rfl
    have hv_zero : δ v = 0 := by simp [δ, h₁.diag, h₂.diag]
    linarith
  intro u
  exact (hu₀ u (Finset.mem_univ u)).trans hmax_nonpos

omit [DecidableEq V] in
/-- **Maximum-Principle Uniqueness**: On any finite connected graph, the Markov hitting-time
equations admit at most one solution. -/
theorem IsMarkovHittingTime.unique {H₁ H₂ : V → V → ℝ}
    (hconn : G.Connected) (h₁ : IsMarkovHittingTime G H₁) (h₂ : IsMarkovHittingTime G H₂) :
    H₁ = H₂ := by
  ext u v
  have hle1 := h₁.sub_nonpos_of_connected hconn h₂ v u
  have hle2 := h₂.sub_nonpos_of_connected hconn h₁ v u
  linarith

omit [DecidableEq V] in
theorem hittingTime_eq_of_isMarkovHittingTime {H : V → V → ℝ}
    (hconn : G.Connected) (hH : IsMarkovHittingTime G H) :
    hittingTime G = H := by
  have hex : ∃ H' : V → V → ℝ, IsMarkovHittingTime G H' := ⟨H, hH⟩
  have hchoose : hittingTime G = Classical.choose hex := by simp [hittingTime, hex]
  rw [hchoose]
  exact (Classical.choose_spec hex).unique hconn hH

/-- Symmetric off-diagonal double sums over `V × V` equal twice the sum over unordered pairs
`{u, v} ∈ Sym2 V` with `u ≠ v`, whenever the diagonal vanishes. -/
theorem sum_sym2_offDiag_eq_half_double_sum {f : V → V → ℝ}
    (hcomm : ∀ u v, f u v = f v u) (hdiag : ∀ v, f v v = 0) :
    ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag),
        Sym2.lift ⟨f, hcomm⟩ s =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, f u v := by
  let off : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)
  have hdouble : ∑ u : V, ∑ v : V, f u v = ∑ p ∈ off, f p.1 p.2 := by
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p _ hpnot
    have heq : p.1 = p.2 := by
      by_contra hne
      exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
    rw [heq, hdiag]
  rw [hdouble]
  let S : Finset (Sym2 V) := (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag)
  have hmap : ∀ p ∈ off, s(p.1, p.2) ∈ S := by
    intro p hp
    simp only [off, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [S, Sym2.mk_isDiag_iff, hp]
  have hfiber : ∑ p ∈ off, f p.1 p.2 =
      ∑ s ∈ S, ∑ p ∈ off.filter (fun p => s(p.1, p.2) = s), f p.1 p.2 :=
    (Finset.sum_fiberwise_of_maps_to hmap _).symm
  have hpair : ∀ s ∈ S,
      ∑ p ∈ off.filter (fun p => s(p.1, p.2) = s), f p.1 p.2 = 2 * Sym2.lift ⟨f, hcomm⟩ s := by
    intro s hs
    rcases s with ⟨u, v⟩
    have huv : u ≠ v := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hs
      exact hs
    have hset : off.filter (fun p : V × V => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [off, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.sum_pair]
    · simp only [Sym2.lift_mk]
      rw [hcomm v u]
      ring
    · intro heq
      exact huv (Prod.mk.inj heq).1
  rw [hfiber, Finset.sum_congr rfl hpair, ← Finset.mul_sum]
  ring

/-- Ordered double-sum representation of hitting-time asymmetry:
`𝒜(G) = 1/4 * ∑_{u, v ∈ V} |E_u T_v - E_v T_u|`. -/
theorem hittingTimeAsymmetry_eq_quarter_double_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    hittingTimeAsymmetry G =
      (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, |hittingTime G u v - hittingTime G v u| := by
  unfold hittingTimeAsymmetry
  rw [sum_sym2_offDiag_eq_half_double_sum (fun _ _ => abs_sub_comm _ _) (fun _ => by simp)]
  ring

end MaximumPrincipleAndSym2

/-! ## Section 2: Exact Tree Reduction `𝒜(T) = G(π_T)` & Isomorphism Invariance -/

section TreeAsymmetryReduction

/-- On a tree, the distance between two vertices equals the length of any simple path between them. -/
theorem dist_eq_length_of_isPath {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} {p : T.Walk x y} (hp : p.IsPath) :
    T.dist x y = p.length := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist x y
  rw [← hlen, (hT.existsUnique_path x y).unique hq hp]

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- Unique first-step lemma on trees: for `u ≠ v`, `u` has a unique neighbor `w₀` closer to `v`,
and every other neighbor `w ≠ w₀` of `u` satisfies `d_T(w, v) = d_T(u, v) + 1`. -/
theorem exists_neighbor_dist_sub_one_and_others_add_one (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    ∃ w₀ ∈ T.neighborFinset u,
      T.dist w₀ v + 1 = T.dist u v ∧
      ∀ w ∈ T.neighborFinset u, w ≠ w₀ → T.dist w v = T.dist u v + 1 := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist u v
  have hnotnil : ¬p.Nil := Walk.not_nil_of_ne huv
  let w₀ := p.snd
  have hadj₀ : T.Adj u w₀ := p.adj_snd hnotnil
  have hw₀_mem : w₀ ∈ T.neighborFinset u := (T.mem_neighborFinset u w₀).mpr hadj₀
  have hw₀_dist : T.dist w₀ v + 1 = T.dist u v := by
    have htail_dist : T.dist w₀ v = p.tail.length := dist_eq_length_of_isPath hT hp.tail
    rw [htail_dist, p.length_tail_add_one hnotnil, hlen]
  refine ⟨w₀, hw₀_mem, hw₀_dist, ?_⟩
  intro w hw hw_ne
  have hadj : T.Adj u w := (T.mem_neighborFinset u w).mp hw
  have hstep := hT.dist_eq_dist_add_one_of_adj v hadj
  rw [T.dist_comm (u := v) (v := u), T.dist_comm (u := v) (v := w)] at hstep
  rcases hstep with hsub | hadd
  · exfalso
    obtain ⟨q, hq, _⟩ := hT.connected.exists_path_of_dist w v
    have hu_not_mem : u ∉ q.support := by
      intro hu_mem
      have happ := Walk.take_spec q hu_mem
      have hlen_app := congrArg Walk.length happ
      rw [Walk.length_append] at hlen_app
      have hle : T.dist u v ≤ (q.dropUntil u hu_mem).length := T.dist_le _
      omega
    have hcons_path : (Walk.cons hadj q).IsPath := (Walk.cons_isPath_iff hadj q).mpr ⟨hq, hu_not_mem⟩
    have heq : Walk.cons hadj q = p := (hT.existsUnique_path u v).unique hcons_path hp
    have hsnd : w = w₀ := by simpa [w₀] using congrArg Walk.snd heq
    exact hw_ne hsnd
  · exact hadd

theorem sum_neighbor_dist_sub_of_ne (hT : T.IsTree) {u x : V} (hux : u ≠ x) :
    ∑ w ∈ T.neighborFinset u, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) =
      (T.degree u : ℝ) - 2 := by
  obtain ⟨w₀, hw₀_mem, hw₀_dist, hothers⟩ := exists_neighbor_dist_sub_one_and_others_add_one hT hux
  rw [← Finset.add_sum_erase _ _ hw₀_mem]
  have hw₀_val : (T.dist w₀ x : ℝ) - (T.dist u x : ℝ) = -1 := by
    have hcast : (T.dist w₀ x : ℝ) + 1 = (T.dist u x : ℝ) := by exact_mod_cast hw₀_dist
    linarith
  have hrest : ∀ w ∈ (T.neighborFinset u).erase w₀,
      (T.dist w x : ℝ) - (T.dist u x : ℝ) = 1 := by
    intro w hw
    have hw_ne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
    have hw_mem : w ∈ T.neighborFinset u := (Finset.mem_erase.mp hw).2
    have hcast : (T.dist w x : ℝ) = (T.dist u x : ℝ) + 1 := by
      exact_mod_cast hothers w hw_mem hw_ne
    linarith
  rw [hw₀_val, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdeg_pos : 1 ≤ T.degree u := Finset.one_le_card.mpr ⟨w₀, hw₀_mem⟩
  have hcard_erase : (((T.neighborFinset u).erase w₀).card : ℝ) = (T.degree u : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hw₀_mem]
    change ((T.degree u - 1 : ℕ) : ℝ) = (T.degree u : ℝ) - 1
    rw [Nat.cast_sub hdeg_pos, Nat.cast_one]
  rw [hcard_erase]
  ring

/-- Closed-form hitting-time formula on a finite tree:
`E_u T_v = (|V| - 1) * d_T(u, v) + π_T(v) - π_T(u)`. -/
noncomputable def treeHittingFormula (T : SimpleGraph V) (u v : V) : ℝ :=
  ((Fintype.card V : ℝ) - 1) * (T.dist u v : ℝ) + (transmission T v : ℝ) - (transmission T u : ℝ)

theorem isMarkovHittingTime_treeHittingFormula (hT : T.IsTree) :
    IsMarkovHittingTime T (treeHittingFormula T) where
  diag v := by simp [treeHittingFormula]
  step u v huv := by
    suffices hdiff : ∑ w ∈ T.neighborFinset u, (treeHittingFormula T w v - treeHittingFormula T u v) =
        -(T.degree u : ℝ) by
      have hsum : ∑ w ∈ T.neighborFinset u, treeHittingFormula T w v -
          (T.degree u : ℝ) * treeHittingFormula T u v = -(T.degree u : ℝ) := by
        simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using hdiff
      linarith
    have hterm : ∀ w : V, treeHittingFormula T w v - treeHittingFormula T u v =
        ((Fintype.card V : ℝ) - 1) * ((T.dist w v : ℝ) - (T.dist u v : ℝ)) -
          ∑ x : V, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) := by
      intro w
      simp only [treeHittingFormula, transmission, Nat.cast_sum]
      rw [Finset.sum_sub_distrib]
      ring
    rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_neighbor_dist_sub_of_ne hT huv, Finset.sum_comm]
    have hsplit : ∑ x : V, ∑ w ∈ T.neighborFinset u, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) =
        (∑ w ∈ T.neighborFinset u, ((T.dist w u : ℝ) - (T.dist u u : ℝ))) +
          ∑ x ∈ (Finset.univ : Finset V).erase u,
            ∑ w ∈ T.neighborFinset u, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    rw [hsplit]
    have hself : ∑ w ∈ T.neighborFinset u, ((T.dist w u : ℝ) - (T.dist u u : ℝ)) =
        (T.degree u : ℝ) := by
      have h1 : ∀ w ∈ T.neighborFinset u, (T.dist w u : ℝ) - (T.dist u u : ℝ) = 1 := by
        intro w hw
        have hadj : T.Adj w u := ((T.mem_neighborFinset u w).mp hw).symm
        rw [T.dist_eq_one_iff_adj.mpr hadj, T.dist_self]
        norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    have hother : ∀ x ∈ (Finset.univ : Finset V).erase u,
        ∑ w ∈ T.neighborFinset u, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) = (T.degree u : ℝ) - 2 := by
      intro x hx
      exact sum_neighbor_dist_sub_of_ne hT (Finset.ne_of_mem_erase hx).symm
    rw [hself, Finset.sum_congr rfl hother, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    have hcard_erase : (((Finset.univ : Finset V).erase u).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Nat.cast_sub hcard_pos, Nat.cast_one]
    rw [hcard_erase]
    ring

/-- On any finite tree `T`, `hittingTime T u v = (|V| - 1) * d_T(u, v) + π_T(v) - π_T(u)`. -/
theorem hittingTime_tree_eq (hT : T.IsTree) (u v : V) :
    hittingTime T u v =
      ((Fintype.card V : ℝ) - 1) * (T.dist u v : ℝ) + (transmission T v : ℝ) -
        (transmission T u : ℝ) := by
  rw [hittingTime_eq_of_isMarkovHittingTime hT.connected (isMarkovHittingTime_treeHittingFormula hT)]
  rfl

/-- Pairwise hitting-time difference on a tree cancels the symmetric Wiener distance term:
`|E_u T_v - E_v T_u| = 2 * |π_T(u) - π_T(v)|`. -/
theorem abs_hittingTime_sub_tree_eq (hT : T.IsTree) (u v : V) :
    |hittingTime T u v - hittingTime T v u| =
      2 * |(transmission T u : ℝ) - (transmission T v : ℝ)| := by
  rw [hittingTime_tree_eq hT u v, hittingTime_tree_eq hT v u, T.dist_comm (u := v) (v := u)]
  have hsub :
      (((Fintype.card V : ℝ) - 1) * (T.dist u v : ℝ) + (transmission T v : ℝ) -
          (transmission T u : ℝ)) -
        (((Fintype.card V : ℝ) - 1) * (T.dist u v : ℝ) + (transmission T u : ℝ) -
          (transmission T v : ℝ)) =
      -(2 * ((transmission T u : ℝ) - (transmission T v : ℝ))) := by
    ring
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Lemma 1 (`hittingTimeAsymmetry_tree_eq_transmissionGini`)**:
On every finite tree `T`, the random-walk hitting-time asymmetry `𝒜(T)` equals the transmission
Gini functional `G(π_T)`. -/
theorem hittingTimeAsymmetry_tree_eq_transmissionGini (hT : T.IsTree) :
    hittingTimeAsymmetry T = transmissionGini T := by
  rw [hittingTimeAsymmetry_eq_quarter_double_sum]
  unfold transmissionGini LHDMetaTheory.pairwiseGini
  simp_rw [abs_hittingTime_sub_tree_eq hT, ← Finset.mul_sum]
  ring

end TreeAsymmetryReduction

section IsoInvariance

theorem iso_dist_eq {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (u v : V) : G'.dist (e u) (e v) = G.dist u v := by
  by_cases hr : G.Reachable u v
  · have hr' : G'.Reachable (e u) (e v) := by
      obtain ⟨p⟩ := hr
      exact ⟨p.map e.toHom⟩
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := hr'.exists_walk_length_eq_dist
    apply le_antisymm
    · calc
        G'.dist (e u) (e v) ≤ (p.map e.toHom).length := G'.dist_le _
        _ = p.length := Walk.length_map _ _
        _ = G.dist u v := hp
    · calc
        G.dist u v ≤
            ((q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)).length :=
          G.dist_le _
        _ = q.length := by rw [Walk.length_copy, Walk.length_map]
        _ = G'.dist (e u) (e v) := hq
  · have hr' : ¬G'.Reachable (e u) (e v) := by
      intro ⟨q⟩
      exact hr ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
    rw [G.dist_eq_zero_of_not_reachable hr, G'.dist_eq_zero_of_not_reachable hr']

theorem iso_transmission_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (u : V) :
    transmission G' (e u) = transmission G u := by
  unfold transmission
  rw [← e.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun x _ => iso_dist_eq e u x

theorem iso_transmissionGini_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    transmissionGini G' = transmissionGini G := by
  unfold transmissionGini LHDMetaTheory.pairwiseGini
  congr 1
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hu := iso_transmission_eq e u
  have hv := iso_transmission_eq e v
  change |(transmission G' (e u) : ℝ) - (transmission G' (e v) : ℝ)| =
    |(transmission G u : ℝ) - (transmission G v : ℝ)|
  rw [hu, hv]

/-- Graph isomorphisms preserve hitting-time asymmetry `𝒜(T)` on finite trees. -/
theorem iso_hittingTimeAsymmetry_tree_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] (e : G ≃g G') (hG : G.IsTree) :
    hittingTimeAsymmetry G' = hittingTimeAsymmetry G := by
  have hG' : G'.IsTree := e.isTree_iff.mp hG
  rw [hittingTimeAsymmetry_tree_eq_transmissionGini hG,
    hittingTimeAsymmetry_tree_eq_transmissionGini hG', iso_transmissionGini_eq e]

end IsoInvariance

/-! ## Section 3: Path Graph Structure, Endpoint-Peeling Recurrence, & Quartic Closed Forms -/

section PathGraphClosedForms

instance instDecidableRelPathGraphAdj (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b => decidable_of_iff (a.val + 1 = b.val ∨ b.val + 1 = a.val) pathGraph_adj.symm

/-- `SimpleGraph.pathGraph n` is a tree for every `n ≥ 1`. -/
theorem isTree_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).IsTree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_pathGraph_add_one m, ?_⟩
  rw [Nat.card_eq_fintype_card, ← (pathGraph (m + 1)).edgeFinset_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  let f : Fin m → Sym2 (Fin (m + 1)) := fun i =>
    s(⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  have hf_inj : Function.Injective f := by
    intro i j hij
    simp only [f, Sym2.eq_iff, Fin.ext_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext h1
    · omega
  have hf_img : Finset.univ.image f = (pathGraph (m + 1)).edgeFinset := by
    ext e
    rcases e with ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_edgeFinset, mem_edgeSet,
      pathGraph_adj, f, Sym2.eq_iff, Fin.ext_iff]
    constructor
    · rintro ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;> omega
    · rintro (hab | hba)
      · exact ⟨⟨a.val, by omega⟩, Or.inl ⟨rfl, hab⟩⟩
      · exact ⟨⟨b.val, by omega⟩, Or.inr ⟨rfl, hba⟩⟩
  rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma exists_boundary_adj_of_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List V) {a b : V} (q : G.Walk a b) (ha : a ∈ L) (hb : b ∉ L) :
    ∃ x y : V, x ∈ L ∧ y ∉ L ∧ G.Adj x y := by
  induction q with
  | nil => exact (hb ha).elim
  | @cons a c b hadj r ih =>
    by_cases hc : c ∈ L
    · exact ih hc hb
    · exact ⟨a, c, ha, hc, hadj⟩

/-- Every finite tree `T` with `∀ u, T.degree u ≤ 2` is isomorphic to `pathGraph |V|`. -/
theorem nonempty_iso_pathGraph_of_forall_degree_le_two
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : ∀ u : V, T.degree u ≤ 2) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rcases eq_or_lt_of_le hn1 with hcard1 | h2
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro a b
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
    obtain ⟨u₀, hu₀_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u_end, _, hu_max⟩ :=
      Finset.exists_max_image Finset.univ (fun w => T.dist u₀ w) ⟨u₀, Finset.mem_univ u₀⟩
    have hu_ne : u₀ ≠ u_end := by
      obtain ⟨v₁, hv₁⟩ := exists_ne u₀
      have hpos : 0 < T.dist u₀ v₁ := hT.connected.pos_dist_of_ne hv₁.symm
      have hle := hu_max v₁ (Finset.mem_univ v₁)
      intro heq
      rw [← heq, T.dist_self] at hle
      omega
    obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist u₀ u_end
    have hall_mem : ∀ z : V, z ∈ p.support := by
      intro z
      by_contra hz_not
      obtain ⟨q⟩ := hT.connected u₀ z
      obtain ⟨x, y, hx_in, hy_not, hadj_xy⟩ :=
        exists_boundary_adj_of_walk p.support q p.start_mem_support hz_not
      by_cases hxu₀ : x = u₀
      · subst hxu₀
        have hnotnil : ¬p.Nil := Walk.not_nil_of_ne hu_ne
        have hadj_snd : T.Adj x p.snd := p.adj_snd hnotnil
        have hsnd_mem : p.snd ∈ p.support := p.getVert_mem_support 1
        have hy_ne_snd : y ≠ p.snd := fun heq => hy_not (heq ▸ hsnd_mem)
        have hsub : ({p.snd, y} : Finset V) ⊆ T.neighborFinset x := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwy
          · exact (T.mem_neighborFinset x p.snd).mpr hadj_snd
          · rw [Finset.mem_singleton.mp hwy]
            exact (T.mem_neighborFinset x y).mpr hadj_xy
        have hcard2 : 2 ≤ T.degree x := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hy_ne_snd.symm] at hc
          exact hc
        omega
      · by_cases hxe : x = u_end
        · subst hxe
          have hcat_path : (p.concat hadj_xy).IsPath := hp.concat hy_not hadj_xy
          have hdist_y : T.dist u₀ y = p.length + 1 := by
            rw [dist_eq_length_of_isPath hT hcat_path, Walk.length_concat]
          have hle := hu_max y (Finset.mem_univ y)
          omega
        · let p₁ := p.takeUntil x hx_in
          let p₂ := p.dropUntil x hx_in
          have happ : p₁.append p₂ = p := Walk.take_spec p hx_in
          have hnotnil₁ : ¬p₁.reverse.Nil := Walk.not_nil_of_ne hxu₀
          have hnotnil₂ : ¬p₂.Nil := Walk.not_nil_of_ne hxe
          let w₁ := p₁.reverse.snd
          let w₂ := p₂.snd
          have hadj₁ : T.Adj x w₁ := p₁.reverse.adj_snd hnotnil₁
          have hadj₂ : T.Adj x w₂ := p₂.adj_snd hnotnil₂
          have hw₁_p₁ : w₁ ∈ p₁.support := by
            have hm : w₁ ∈ p₁.reverse.support := p₁.reverse.getVert_mem_support 1
            rwa [Walk.support_reverse, List.mem_reverse] at hm
          have hw₂_tail : w₂ ∈ p₂.support.tail := p₂.snd_mem_tail_support hnotnil₂
          have hnodup : (p₁.append p₂).support.Nodup :=
            Eq.mp (congrArg (fun w => w.support.Nodup) happ.symm) hp.support_nodup
          rw [Walk.support_append, List.nodup_append] at hnodup
          have hw₁_ne_w₂ : w₁ ≠ w₂ := fun heq => hnodup.2.2 w₁ hw₁_p₁ w₂ hw₂_tail heq
          have hw₁_in_p : w₁ ∈ p.support := by
            rw [← happ, Walk.support_append, List.mem_append]; exact Or.inl hw₁_p₁
          have hw₂_in_p : w₂ ∈ p.support := by
            rw [← happ, Walk.support_append, List.mem_append]; exact Or.inr hw₂_tail
          have hw₁_ne_y : w₁ ≠ y := fun heq => hy_not (heq ▸ hw₁_in_p)
          have hw₂_ne_y : w₂ ≠ y := fun heq => hy_not (heq ▸ hw₂_in_p)
          have hsub3 : ({w₁, w₂, y} : Finset V) ⊆ T.neighborFinset x := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw | hw <;> rw [hw]
            · exact (T.mem_neighborFinset x w₁).mpr hadj₁
            · exact (T.mem_neighborFinset x w₂).mpr hadj₂
            · exact (T.mem_neighborFinset x y).mpr hadj_xy
          have hcard3 : 3 ≤ T.degree x := by
            have hc := Finset.card_le_card hsub3
            rw [← SimpleGraph.degree] at hc
            have h3 : ({w₁, w₂, y} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hw₂_ne_y]
              simp [hw₁_ne_w₂, hw₁_ne_y]
            omega
          have hdx := hdeg x
          omega
    have hplen_card : p.length + 1 = Fintype.card V := by
      have htoFin : p.support.toFinset = Finset.univ := by
        ext z; simp [hall_mem z]
      have hc := congrArg Finset.card htoFin
      rw [List.card_toFinset, List.dedup_eq_self.mpr hp.support_nodup, Walk.length_support,
        Finset.card_univ] at hc
      exact hc
    let hom := p.pathGraphHom
    have hhom_inj : Function.Injective hom := by
      intro i j hij
      have hiso := hp.pathGraphIsoToSubgraph.injective
      apply hiso
      ext
      exact hij
    have hbij : Function.Bijective hom := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hhom_inj, by rw [Fintype.card_fin, hplen_card]⟩
    let e := Equiv.ofBijective hom hbij
    let emap : Sym2 (Fin (p.length + 1)) → Sym2 V := Sym2.map e
    have hemap_inj : Function.Injective emap := Sym2.map.injective e.injective
    have hemap_sub : (pathGraph (p.length + 1)).edgeFinset.image emap ⊆ T.edgeFinset := by
      intro ed hed
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hed
      rcases s with ⟨i, j⟩
      rw [mem_edgeFinset] at hs ⊢
      exact hom.map_rel hs
    have hP_tree : (pathGraph (p.length + 1)).IsTree := isTree_pathGraph (by omega)
    have hcard_edges_eq : ((pathGraph (p.length + 1)).edgeFinset.image emap).card =
        T.edgeFinset.card := by
      rw [Finset.card_image_of_injective _ hemap_inj]
      have h1 := hP_tree.card_edgeFinset
      have h2' := hT.card_edgeFinset
      rw [Fintype.card_fin] at h1
      omega
    have hemap_eq : (pathGraph (p.length + 1)).edgeFinset.image emap = T.edgeFinset :=
      Finset.eq_of_subset_of_card_le hemap_sub hcard_edges_eq.ge
    have iso_len : pathGraph (p.length + 1) ≃g T :=
      { toEquiv := e
        map_rel_iff' := by
          intro i j
          constructor
          · intro hadjT
            have hmemT : emap s(i, j) ∈ T.edgeFinset := T.mem_edgeFinset.mpr hadjT
            rw [← hemap_eq, Finset.mem_image] at hmemT
            obtain ⟨s', hs', hs'_eq⟩ := hmemT
            have hs_eq : s' = s(i, j) := hemap_inj hs'_eq
            subst hs_eq
            exact (pathGraph (p.length + 1)).mem_edgeFinset.mp hs'
          · exact fun hadjP => hom.map_rel hadjP }
    have iso_card : pathGraph (p.length + 1) ≃g pathGraph (Fintype.card V) :=
      hplen_card ▸ SimpleGraph.Iso.refl
    exact ⟨iso_len.symm.trans iso_card⟩

private lemma walk_length_ge_natAbs_pathGraph {n : ℕ} {a b : Fin n}
    (p : (pathGraph n).Walk a b) :
    Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a c b hadj q ih =>
    rw [pathGraph_adj] at hadj
    rw [Walk.length_cons]
    omega

private lemma dist_pathGraph_le_of_add {n : ℕ} :
    ∀ (d : ℕ) (i j : Fin n), i.val + d = j.val → (pathGraph n).dist i j ≤ d
  | 0, i, j, h => by
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp
  | d + 1, i, j, h => by
    rcases n with _ | m
    · exact i.elim0
    · let mid : Fin (m + 1) := ⟨i.val + 1, by omega⟩
      have hadj : (pathGraph (m + 1)).Adj i mid := pathGraph_adj.mpr (Or.inl rfl)
      have htri : (pathGraph (m + 1)).dist i j ≤
          (pathGraph (m + 1)).dist i mid + (pathGraph (m + 1)).dist mid j :=
        (connected_pathGraph_add_one m).dist_triangle
      have h1 : (pathGraph (m + 1)).dist i mid = 1 :=
        (pathGraph (m + 1)).dist_eq_one_iff_adj.mpr hadj
      have h2 : (pathGraph (m + 1)).dist mid j ≤ d :=
        dist_pathGraph_le_of_add d mid j (by dsimp [mid]; omega)
      omega

theorem dist_pathGraph_eq_natAbs (n : ℕ) (i j : Fin n) :
    (pathGraph n).dist i j = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  rcases n with _ | m
  · exact i.elim0
  · apply le_antisymm
    · rcases le_total i.val j.val with h | h
      · have hd := dist_pathGraph_le_of_add (j.val - i.val) i j (by omega)
        omega
      · have hd := dist_pathGraph_le_of_add (i.val - j.val) j i (by omega)
        rw [(pathGraph (m + 1)).dist_comm (u := i) (v := j)]
        omega
    · obtain ⟨p, hp⟩ := (connected_pathGraph_add_one m i j).exists_walk_length_eq_dist
      rw [← hp]
      exact walk_length_ge_natAbs_pathGraph p

theorem dist_pathGraph_cast_real (n : ℕ) (i j : Fin n) :
    ((pathGraph n).dist i j : ℝ) = |(i.val : ℝ) - (j.val : ℝ)| := by
  rw [dist_pathGraph_eq_natAbs]
  rcases le_total i.val j.val with h | h
  · have hnat : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = j.val - i.val := by omega
    have hR : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h
    rw [hnat, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have hnat : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = i.val - j.val := by omega
    have hR : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast h
    rw [hnat, Nat.cast_sub h, abs_of_nonneg (by linarith)]

private lemma sum_range_cast_id (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_cast_sq (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_abs_sub (n : ℕ) :
    ∀ {k : ℕ}, k < n →
      (∑ j ∈ Finset.range n, |(k : ℝ) - (j : ℝ)|) =
        (k : ℝ) ^ 2 - ((n : ℝ) - 1) * (k : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    rw [Finset.sum_range_succ]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt.le
      rw [ih hlt, abs_of_nonpos (by linarith)]
      push_cast
      ring
    · have hterm : ∀ j ∈ Finset.range k, |(k : ℝ) - (j : ℝ)| = (k : ℝ) - (j : ℝ) := by
        intro j hj
        have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact abs_of_nonneg (by linarith)
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, sum_range_cast_id, sub_self, abs_zero]
      push_cast
      ring

theorem transmission_pathGraph_cast_real (n : ℕ) (i : Fin n) :
    (transmission (pathGraph n) i : ℝ) =
      (i.val : ℝ) ^ 2 - ((n : ℝ) - 1) * (i.val : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  unfold transmission
  rw [Nat.cast_sum]
  simp_rw [dist_pathGraph_cast_real]
  rw [Fin.sum_univ_eq_sum_range (fun j => |(i.val : ℝ) - (j : ℝ)|) n]
  exact sum_range_abs_sub n i.isLt

private noncomputable def pathTransPoly (n k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 - ((n : ℝ) - 1) * (k : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2

private lemma transmissionGini_pathGraph_eq_range_sum (n : ℕ) :
    transmissionGini (pathGraph n) =
      (1 / 2 : ℝ) * ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        |pathTransPoly n a - pathTransPoly n b| := by
  unfold transmissionGini LHDMetaTheory.pairwiseGini pathTransPoly
  congr 1
  simp_rw [transmission_pathGraph_cast_real]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin n,
    |((a : ℝ) ^ 2 - ((n : ℝ) - 1) * (a : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2) -
     ((b.val : ℝ) ^ 2 - ((n : ℝ) - 1) * (b.val : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2)|) n]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fin.sum_univ_eq_sum_range
    (fun b =>
      |((a : ℝ) ^ 2 - ((n : ℝ) - 1) * (a : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2) -
       ((b : ℝ) ^ 2 - ((n : ℝ) - 1) * (b : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2)|) n

/-- **Endpoint-Peeling Recurrence for `G(π_{P_n})`**:
`G(π_{P_{n+2}}) - G(π_{P_n}) = n(n + 1)(n + 2) / 3`. -/
theorem transmissionGini_pathGraph_add_two (n : ℕ) :
    transmissionGini (pathGraph (n + 2)) - transmissionGini (pathGraph n) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 3 := by
  rw [transmissionGini_pathGraph_eq_range_sum (n + 2),
    transmissionGini_pathGraph_eq_range_sum n]
  let f := fun a b : ℕ => |pathTransPoly (n + 2) a - pathTransPoly (n + 2) b|
  have hshift : ∀ i j : ℕ,
      f (i + 1) (j + 1) = |pathTransPoly n i - pathTransPoly n j| := by
    intro i j
    dsimp [f, pathTransPoly]
    congr 1
    push_cast
    ring
  have hend0 : ∀ j ∈ Finset.range n,
      f 0 (j + 1) = ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) ∧
      f (j + 1) 0 = ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) ∧
      f (n + 1) (j + 1) = ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) ∧
      f (j + 1) (n + 1) = ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by
    intro j hj
    have hjR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hnonneg : 0 ≤ ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) :=
      mul_nonneg (by positivity) (by linarith)
    have h0j : pathTransPoly (n + 2) 0 - pathTransPoly (n + 2) (j + 1) =
        ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by
      unfold pathTransPoly; push_cast; ring
    have hj0 : pathTransPoly (n + 2) (j + 1) - pathTransPoly (n + 2) 0 =
        -(((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) := by linarith
    have hnj : pathTransPoly (n + 2) (n + 1) - pathTransPoly (n + 2) (j + 1) =
        ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by
      unfold pathTransPoly; push_cast; ring
    have hjn : pathTransPoly (n + 2) (j + 1) - pathTransPoly (n + 2) (n + 1) =
        -(((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [f]; rw [h0j, abs_of_nonneg hnonneg]
    · dsimp [f]; rw [hj0, abs_neg, abs_of_nonneg hnonneg]
    · dsimp [f]; rw [hnj, abs_of_nonneg hnonneg]
    · dsimp [f]; rw [hjn, abs_neg, abs_of_nonneg hnonneg]
  have hcorners : f 0 0 = 0 ∧ f (n + 1) (n + 1) = 0 ∧ f 0 (n + 1) = 0 ∧ f (n + 1) 0 = 0 := by
    refine ⟨by simp [f], by simp [f], ?_, ?_⟩
    · dsimp [f]
      have : pathTransPoly (n + 2) 0 - pathTransPoly (n + 2) (n + 1) = 0 := by
        unfold pathTransPoly; push_cast; ring
      rw [this, abs_zero]
    · dsimp [f]
      have : pathTransPoly (n + 2) (n + 1) - pathTransPoly (n + 2) 0 = 0 := by
        unfold pathTransPoly; push_cast; ring
      rw [this, abs_zero]
  have hpeel1D : ∀ g : ℕ → ℝ,
      (∑ x ∈ Finset.range (n + 2), g x) =
        g 0 + (∑ j ∈ Finset.range n, g (j + 1)) + g (n + 1) := by
    intro g
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  change (1 / 2 : ℝ) * (∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 2), f a b) -
      (1 / 2 : ℝ) * (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        |pathTransPoly n a - pathTransPoly n b|) = _
  rw [hpeel1D (fun a => ∑ b ∈ Finset.range (n + 2), f a b),
    hpeel1D (fun b => f 0 b), hpeel1D (fun b => f (n + 1) b)]
  have hmid : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n + 2), f (a + 1) b) =
      (∑ a ∈ Finset.range n, f (a + 1) 0) +
        (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |pathTransPoly n a - pathTransPoly n b|) +
        (∑ a ∈ Finset.range n, f (a + 1) (n + 1)) := by
    have hinner : ∀ a ∈ Finset.range n,
        (∑ b ∈ Finset.range (n + 2), f (a + 1) b) =
          f (a + 1) 0 + (∑ b ∈ Finset.range n, |pathTransPoly n a - pathTransPoly n b|) +
            f (a + 1) (n + 1) := by
      intro a _
      rw [hpeel1D]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun b _ => hshift a b
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hmid, hcorners.1, hcorners.2.1, hcorners.2.2.1, hcorners.2.2.2,
    Finset.sum_congr rfl (fun j hj => (hend0 j hj).1),
    Finset.sum_congr rfl (fun j hj => (hend0 j hj).2.1),
    Finset.sum_congr rfl (fun j hj => (hend0 j hj).2.2.1),
    Finset.sum_congr rfl (fun j hj => (hend0 j hj).2.2.2)]
  have hquad_sum : (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
    have hexp : ∀ j : ℕ, ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) =
        -(j : ℝ) ^ 2 + ((n : ℝ) - 1) * (j : ℝ) + (n : ℝ) := fun j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_cast_sq, sum_range_cast_id]
    ring
  rw [hquad_sum]
  ring

theorem transmissionGini_pathGraph_even (m : ℕ) :
    transmissionGini (pathGraph (2 * m)) =
      ((2 * (m : ℝ)) ^ 2 * ((2 * (m : ℝ)) ^ 2 - 4)) / 24 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, transmissionGini_pathGraph_eq_range_sum 0]
    norm_num
  | succ k ih =>
    have hstep := transmissionGini_pathGraph_add_two (2 * k)
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2]
    push_cast at hstep ⊢
    linarith

theorem transmissionGini_pathGraph_odd (m : ℕ) :
    transmissionGini (pathGraph (2 * m + 1)) =
      (((2 * (m : ℝ) + 1) ^ 2 - 1) * ((2 * (m : ℝ) + 1) ^ 2 - 3)) / 24 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, transmissionGini_pathGraph_eq_range_sum 1]
    simp [pathTransPoly]
  | succ k ih =>
    have hstep := transmissionGini_pathGraph_add_two (2 * k + 1)
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h2]
    push_cast at hstep ⊢
    linarith

/-- **Lemma 2(a) (`hittingTimeAsymmetry_pathGraph_add_two`)**:
Exact two-leaf peeling step on `P_{n+2}` (`n ≥ 1`):
`𝒜(P_{n+2}) - 𝒜(P_n) = n(n + 1)(n + 2) / 3`. -/
theorem hittingTimeAsymmetry_pathGraph_add_two {n : ℕ} (hn : 1 ≤ n) :
    hittingTimeAsymmetry (pathGraph (n + 2)) - hittingTimeAsymmetry (pathGraph n) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 3 := by
  rw [hittingTimeAsymmetry_tree_eq_transmissionGini (isTree_pathGraph (by omega)),
    hittingTimeAsymmetry_tree_eq_transmissionGini (isTree_pathGraph hn)]
  exact transmissionGini_pathGraph_add_two n

/-- **Lemma 2(b) (`hittingTimeAsymmetry_pathGraph_even`)**:
For every `m ≥ 1`, `𝒜(P_{2m}) = (2m)^2 ((2m)^2 - 4) / 24`. -/
theorem hittingTimeAsymmetry_pathGraph_even {m : ℕ} (hm : 1 ≤ m) :
    hittingTimeAsymmetry (pathGraph (2 * m)) =
      ((2 * (m : ℝ)) ^ 2 * ((2 * (m : ℝ)) ^ 2 - 4)) / 24 := by
  rw [hittingTimeAsymmetry_tree_eq_transmissionGini (isTree_pathGraph (by omega))]
  exact transmissionGini_pathGraph_even m

/-- **Lemma 2(c) (`hittingTimeAsymmetry_pathGraph_odd`)**:
For every `m : ℕ`, `𝒜(P_{2m+1}) = ((2m + 1)^2 - 1)((2m + 1)^2 - 3) / 24`. -/
theorem hittingTimeAsymmetry_pathGraph_odd (m : ℕ) :
    hittingTimeAsymmetry (pathGraph (2 * m + 1)) =
      (((2 * (m : ℝ) + 1) ^ 2 - 1) * ((2 * (m : ℝ) + 1) ^ 2 - 3)) / 24 := by
  rw [hittingTimeAsymmetry_tree_eq_transmissionGini (isTree_pathGraph (by omega))]
  exact transmissionGini_pathGraph_odd m

end PathGraphClosedForms

/-! ## Section 4: Isometric Two-Leaf Deletion & `VD2` Variational Peeling Bound -/

section VariationalTwoLeafPeeling

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- A degree-1 vertex `w` cannot appear internally along a simple path `p : a ↝ b` when
`a ≠ w` and `b ≠ w`. -/
lemma not_mem_support_of_isPath_of_degree_eq_one {w a b : V} (hw : T.degree w = 1)
    (ha : a ≠ w) (hb : b ≠ w) {p : T.Walk a b} (hp : p.IsPath) :
    w ∉ p.support := by
  intro hw_in
  let p₁ := p.takeUntil w hw_in
  let p₂ := p.dropUntil w hw_in
  have happ : p₁.append p₂ = p := Walk.take_spec p hw_in
  have hnotnil₁ : ¬p₁.reverse.Nil := Walk.not_nil_of_ne ha.symm
  have hnotnil₂ : ¬p₂.Nil := Walk.not_nil_of_ne hb.symm
  let w₁ := p₁.reverse.snd
  let w₂ := p₂.snd
  have hadj₁ : T.Adj w w₁ := p₁.reverse.adj_snd hnotnil₁
  have hadj₂ : T.Adj w w₂ := p₂.adj_snd hnotnil₂
  have hw₁_p₁ : w₁ ∈ p₁.support := by
    have hm : w₁ ∈ p₁.reverse.support := p₁.reverse.getVert_mem_support 1
    rwa [Walk.support_reverse, List.mem_reverse] at hm
  have hw₂_tail : w₂ ∈ p₂.support.tail := p₂.snd_mem_tail_support hnotnil₂
  have hnodup : (p₁.append p₂).support.Nodup :=
    Eq.mp (congrArg (fun q => q.support.Nodup) happ.symm) hp.support_nodup
  rw [Walk.support_append, List.nodup_append] at hnodup
  have hw₁_ne_w₂ : w₁ ≠ w₂ := fun heq => hnodup.2.2 w₁ hw₁_p₁ w₂ hw₂_tail heq
  have hsub : ({w₁, w₂} : Finset V) ⊆ T.neighborFinset w := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (T.mem_neighborFinset w w₁).mpr hadj₁
    · rw [Finset.mem_singleton.mp hz]
      exact (T.mem_neighborFinset w w₂).mpr hadj₂
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hw₁_ne_w₂] at hc
  change 2 ≤ T.degree w at hc
  omega

/-- Deleting two distinct leaves `u₀, v₀` from a tree `T` on `|V| ≥ 3` vertices produces a tree
`T.induce {x | x ≠ u₀ ∧ x ≠ v₀}`. -/
theorem isTree_induce_compl_two_leaves (hT : T.IsTree) {u₀ v₀ : V} (huv : u₀ ≠ v₀)
    (hu₀ : T.degree u₀ = 1) (hv₀ : T.degree v₀ = 1) (h3 : 3 ≤ Fintype.card V) :
    (T.induce {x : V | x ≠ u₀ ∧ x ≠ v₀}).IsTree := by
  let S : Set V := {x : V | x ≠ u₀ ∧ x ≠ v₀}
  have hnonempty : Nonempty ↑S := by
    have hcard_rem : 0 < ((Finset.univ.erase u₀).erase v₀).card := by
      have hv_mem : v₀ ∈ (Finset.univ : Finset V).erase u₀ :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v₀⟩
      rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u₀),
        Finset.card_univ]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_rem
    have hzv : z ≠ v₀ := (Finset.mem_erase.mp hz).1
    have hzu : z ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    exact ⟨⟨z, hzu, hzv⟩⟩
  refine ⟨⟨fun x y => ?_⟩, hT.isAcyclic.induce S⟩
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist x.1 y.1
  have hu_not : u₀ ∉ p.support :=
    not_mem_support_of_isPath_of_degree_eq_one hu₀ x.2.1 y.2.1 hp
  have hv_not : v₀ ∉ p.support :=
    not_mem_support_of_isPath_of_degree_eq_one hv₀ x.2.2 y.2.2 hp
  have hzS : ∀ z ∈ p.support, z ∈ S := fun z hz =>
    ⟨fun h => hu_not (h ▸ hz), fun h => hv_not (h ▸ hz)⟩
  exact ⟨p.induce S hzS⟩

/-- Isometric property of two-leaf deletion: distances in `T.induce {x | x ≠ u₀ ∧ x ≠ v₀}` equal
those in `T`. -/
theorem dist_induce_compl_two_leaves (hT : T.IsTree) {u₀ v₀ : V}
    (hu₀ : T.degree u₀ = 1) (hv₀ : T.degree v₀ = 1)
    (x y : {x : V | x ≠ u₀ ∧ x ≠ v₀}) :
    (T.induce {z : V | z ≠ u₀ ∧ z ≠ v₀}).dist x y = T.dist x.1 y.1 := by
  let S : Set V := {z : V | z ≠ u₀ ∧ z ≠ v₀}
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist x.1 y.1
  have hu_not : u₀ ∉ p.support :=
    not_mem_support_of_isPath_of_degree_eq_one hu₀ x.2.1 y.2.1 hp
  have hv_not : v₀ ∉ p.support :=
    not_mem_support_of_isPath_of_degree_eq_one hv₀ x.2.2 y.2.2 hp
  have hzS : ∀ z ∈ p.support, z ∈ S := fun z hz =>
    ⟨fun h => hu_not (h ▸ hz), fun h => hv_not (h ▸ hz)⟩
  have hreach' : (T.induce S).Reachable x y := ⟨p.induce S hzS⟩
  obtain ⟨q, hqlen⟩ := hreach'.exists_walk_length_eq_dist
  apply le_antisymm
  · calc
      (T.induce S).dist x y ≤ (p.induce S hzS).length := (T.induce S).dist_le _
      _ = p.length := Walk.length_induce _
      _ = T.dist x.1 y.1 := hplen
  · calc
      T.dist x.1 y.1 ≤ (q.map (SimpleGraph.Embedding.induce S).toHom).length := T.dist_le _
      _ = q.length := Walk.length_map _ _
      _ = (T.induce S).dist x y := hqlen

/-- Exact vertex transmission shift under isometric two-leaf deletion:
`π_T(x) = π_{T - {u₀, v₀}}(x) + d_T(x, u₀) + d_T(x, v₀)`. -/
theorem transmission_eq_induce_compl_two_leaves (hT : T.IsTree) {u₀ v₀ : V} (huv : u₀ ≠ v₀)
    (hu₀ : T.degree u₀ = 1) (hv₀ : T.degree v₀ = 1)
    (x : {z : V | z ≠ u₀ ∧ z ≠ v₀}) :
    transmission T x.1 =
      transmission (T.induce {z : V | z ≠ u₀ ∧ z ≠ v₀}) x + T.dist x.1 u₀ + T.dist x.1 v₀ := by
  let S : Set V := {z : V | z ≠ u₀ ∧ z ≠ v₀}
  unfold transmission
  have hv_mem : v₀ ∈ (Finset.univ : Finset V).erase u₀ :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v₀⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
    ← Finset.add_sum_erase _ _ hv_mem]
  let rem : Finset V := ((Finset.univ : Finset V).erase u₀).erase v₀
  have hrem_eq : ∑ z ∈ rem, T.dist x.1 z = ∑ y : ↑S, (T.induce S).dist x y := by
    have hbij : ∑ y : ↑S, T.dist x.1 y.1 = ∑ z ∈ rem, T.dist x.1 z := by
      refine Finset.sum_bij (fun (y : ↑S) _ => y.1) ?_ ?_ ?_ ?_
      · intro y _
        exact Finset.mem_erase.mpr ⟨y.2.2, Finset.mem_erase.mpr ⟨y.2.1, Finset.mem_univ y.1⟩⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro z hz
        have hzv : z ≠ v₀ := (Finset.mem_erase.mp hz).1
        have hzu : z ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        exact ⟨⟨z, hzu, hzv⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    rw [← hbij]
    exact Finset.sum_congr rfl fun y _ => (dist_induce_compl_two_leaves hT hu₀ hv₀ x y).symm
  dsimp only [S] at hrem_eq
  rw [hrem_eq]
  omega

omit [DecidableRel T.Adj] in
/-- Exact decomposition of `G(π_T)` isolating any two distinct vertices `u₀ ≠ v₀`. -/
lemma transmissionGini_split_two {u₀ v₀ : V} (huv : u₀ ≠ v₀) :
    let S : Set V := {z : V | z ≠ u₀ ∧ z ≠ v₀}
    transmissionGini T =
      |(transmission T u₀ : ℝ) - (transmission T v₀ : ℝ)| +
        (∑ y : ↑S, |(transmission T u₀ : ℝ) - (transmission T y.1 : ℝ)|) +
        (∑ y : ↑S, |(transmission T v₀ : ℝ) - (transmission T y.1 : ℝ)|) +
        LHDMetaTheory.pairwiseGini (fun y : ↑S => (transmission T y.1 : ℝ)) := by
  dsimp only
  let S : Set V := {z : V | z ≠ u₀ ∧ z ≠ v₀}
  let π : V → ℝ := fun z => (transmission T z : ℝ)
  let f : V → V → ℝ := fun a b => |π a - π b|
  have hv_mem : v₀ ∈ (Finset.univ : Finset V).erase u₀ :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v₀⟩
  let rem : Finset V := ((Finset.univ : Finset V).erase u₀).erase v₀
  have hpeel : ∀ g : V → ℝ,
      (∑ z : V, g z) = g u₀ + g v₀ + ∑ y : ↑S, g y.1 := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
      ← Finset.add_sum_erase _ _ hv_mem]
    have hbij : ∑ y : ↑S, g y.1 = ∑ z ∈ rem, g z := by
      refine Finset.sum_bij (fun (y : ↑S) _ => y.1) ?_ ?_ ?_ ?_
      · intro y _
        exact Finset.mem_erase.mpr ⟨y.2.2, Finset.mem_erase.mpr ⟨y.2.1, Finset.mem_univ y.1⟩⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro z hz
        have hzv : z ≠ v₀ := (Finset.mem_erase.mp hz).1
        have hzu : z ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        exact ⟨⟨z, hzu, hzv⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    rw [hbij]
    ring
  unfold transmissionGini LHDMetaTheory.pairwiseGini
  change (1 / 2 : ℝ) * (∑ a : V, ∑ b : V, f a b) =
    f u₀ v₀ + (∑ y : ↑S, f u₀ y.1) + (∑ y : ↑S, f v₀ y.1) +
      (1 / 2 : ℝ) * ∑ x : ↑S, ∑ y : ↑S, f x.1 y.1
  rw [hpeel (fun a => ∑ b : V, f a b), hpeel (fun b => f u₀ b), hpeel (fun b => f v₀ b)]
  have hS_rows : (∑ x : ↑S, ∑ b : V, f x.1 b) =
      (∑ x : ↑S, f u₀ x.1) + (∑ x : ↑S, f v₀ x.1) + ∑ x : ↑S, ∑ y : ↑S, f x.1 y.1 := by
    have hrow : ∀ x : ↑S,
        (∑ b : V, f x.1 b) = f u₀ x.1 + f v₀ x.1 + ∑ y : ↑S, f x.1 y.1 := by
      intro x
      rw [hpeel (fun b => f x.1 b)]
      have hxu : f x.1 u₀ = f u₀ x.1 := abs_sub_comm _ _
      have hxv : f x.1 v₀ = f v₀ x.1 := abs_sub_comm _ _
      rw [hxu, hxv]
    simp_rw [hrow, Finset.sum_add_distrib]
  rw [hS_rows]
  have huu : f u₀ u₀ = 0 := by simp [f]
  have hvv : f v₀ v₀ = 0 := by simp [f]
  have hvu : f v₀ u₀ = f u₀ v₀ := abs_sub_comm _ _
  rw [huu, hvv, hvu]
  ring

/-- **Lemma 3(4) (`variational_two_leaf_peeling_le`, Universal `VD2` Bound)**:
For any finite tree `T` on `|V| ≥ 3` vertices, any two distinct leaves `u₀ ≠ v₀`, and any
`π_T`-monotone sorting equivalence `e₀` of `S = {z | z ≠ u₀ ∧ z ≠ v₀}`, the asymmetry step
`𝒜(T) - 𝒜(T.induce S)` is bounded above by the order-preserving variational functional `VD2`
derived from `LHDMetaTheory.variational_gini_diff_le`. -/
theorem variational_two_leaf_peeling_le (hT : T.IsTree) {u₀ v₀ : V} (huv : u₀ ≠ v₀)
    (hu₀ : T.degree u₀ = 1) (hv₀ : T.degree v₀ = 1) (h3 : 3 ≤ Fintype.card V)
    (e₀ : Fin (Fintype.card {z : V | z ≠ u₀ ∧ z ≠ v₀}) ≃ {z : V | z ≠ u₀ ∧ z ≠ v₀})
    (he₀ : Monotone (fun j => (transmission T (e₀ j).1 : ℝ))) :
    let S : Set V := {z : V | z ≠ u₀ ∧ z ≠ v₀}
    hittingTimeAsymmetry T - hittingTimeAsymmetry (T.induce S) ≤
      |(transmission T u₀ : ℝ) - (transmission T v₀ : ℝ)| +
        (∑ y : ↑S, |(transmission T u₀ : ℝ) - (transmission T y.1 : ℝ)|) +
        (∑ y : ↑S, |(transmission T v₀ : ℝ) - (transmission T y.1 : ℝ)|) +
        ∑ j : Fin (Fintype.card ↑S),
          LHDMetaTheory.giniWeight (Fintype.card ↑S) j *
            ((T.dist (e₀ j).1 u₀ : ℝ) + (T.dist (e₀ j).1 v₀ : ℝ)) := by
  dsimp only
  let S : Set V := {z : V | z ≠ u₀ ∧ z ≠ v₀}
  have hT'_tree : (T.induce S).IsTree := isTree_induce_compl_two_leaves hT huv hu₀ hv₀ h3
  rw [hittingTimeAsymmetry_tree_eq_transmissionGini hT,
    hittingTimeAsymmetry_tree_eq_transmissionGini hT'_tree,
    transmissionGini_split_two huv]
  unfold transmissionGini
  have hvar := LHDMetaTheory.variational_gini_diff_le
    (fun y : ↑S => (transmission T y.1 : ℝ))
    (fun y : ↑S => (transmission (T.induce S) y : ℝ)) e₀ he₀
  have hshift : ∀ j : Fin (Fintype.card ↑S),
      (transmission T (e₀ j).1 : ℝ) - (transmission (T.induce S) (e₀ j) : ℝ) =
        (T.dist (e₀ j).1 u₀ : ℝ) + (T.dist (e₀ j).1 v₀ : ℝ) := by
    intro j
    have hnat := transmission_eq_induce_compl_two_leaves hT huv hu₀ hv₀ (e₀ j)
    have hcast : (transmission T (e₀ j).1 : ℝ) =
        (transmission (T.induce S) (e₀ j) : ℝ) + (T.dist (e₀ j).1 u₀ : ℝ) +
          (T.dist (e₀ j).1 v₀ : ℝ) := by
      exact_mod_cast hnat
    linarith
  simp_rw [hshift] at hvar
  linarith

end VariationalTwoLeafPeeling

/-! ## Section 5: Unconditional Resolution on Low-Order Trees (`|V| ≤ 3`) & All Star Trees -/

section StarsAndLowOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite tree `T` on `|V| ≤ 3` vertices has all vertex degrees at most `2`, hence is
isomorphic to `pathGraph |V|` and satisfies `𝒜(T) = 𝒜(P_{|V|})`. -/
theorem hittingTimeAsymmetry_eq_pathGraph_of_card_le_three
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hle : Fintype.card V ≤ 3) :
    hittingTimeAsymmetry T = hittingTimeAsymmetry (pathGraph (Fintype.card V)) := by
  have hdeg : ∀ u : V, T.degree u ≤ 2 := by
    intro u
    have hsub : T.neighborFinset u ⊆ (Finset.univ : Finset V).erase u := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨((T.mem_neighborFinset u x).mp hx).ne', Finset.mem_univ x⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hc
    change T.degree u ≤ Fintype.card V - 1 at hc
    omega
  obtain ⟨iso⟩ := nonempty_iso_pathGraph_of_forall_degree_le_two hT hdeg
  exact (iso_hittingTimeAsymmetry_tree_eq iso hT).symm

theorem dist_starGraph_of_ne_center {W : Type*} {r x y : W}
    (hx : x ≠ r) (hy : y ≠ r) (hxy : x ≠ y) :
    (starGraph r).dist x y = 2 := by
  have hadj₁ : (starGraph r).Adj x r := starGraph_center_adj' hx.symm
  have hadj₂ : (starGraph r).Adj r y := starGraph_center_adj hy.symm
  let p : (starGraph r).Walk x y := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simp [hy.symm]⟩
    · simp [hx, hxy]
  exact dist_eq_length_of_isPath (isTree_starGraph r) hp

theorem transmission_starGraph_center (r : V) :
    transmission (starGraph r) r = Fintype.card V - 1 := by
  unfold transmission
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), dist_self, zero_add]
  have h1 : ∀ x ∈ (Finset.univ : Finset V).erase r, (starGraph r).dist r x = 1 := by
    intro x hx
    exact (starGraph r).dist_eq_one_iff_adj.mpr
      (starGraph_center_adj (Finset.ne_of_mem_erase hx).symm)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

theorem transmission_starGraph_of_ne_center {r x : V} (hx : x ≠ r) :
    transmission (starGraph r) x = 2 * Fintype.card V - 3 := by
  unfold transmission
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hxr : (starGraph r).dist x r = 1 :=
    (starGraph r).dist_eq_one_iff_adj.mpr (starGraph_center_adj' hx.symm)
  have hx_mem : x ∈ (Finset.univ : Finset V).erase r :=
    Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
  rw [← Finset.add_sum_erase _ _ hx_mem, dist_self, zero_add]
  have h2 : ∀ y ∈ ((Finset.univ : Finset V).erase r).erase x, (starGraph r).dist x y = 2 := by
    intro y hy
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyr : y ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    exact dist_starGraph_of_ne_center hx hyr hyx.symm
  rw [hxr, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hx_mem, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ]
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, r, hx⟩
  omega

/-- Closed-form hitting-time asymmetry of `starGraph r` (`|V| ≥ 2`):
`𝒜(S_n) = (n - 1)(n - 2)`. -/
theorem hittingTimeAsymmetry_starGraph (r : V) [DecidableRel (starGraph r).Adj]
    (h2 : 2 ≤ Fintype.card V) :
    hittingTimeAsymmetry (starGraph r) =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
  rw [hittingTimeAsymmetry_tree_eq_transmissionGini (isTree_starGraph r)]
  unfold transmissionGini LHDMetaTheory.pairwiseGini
  have hleaf_diff : ∀ x : V, x ≠ r →
      |(transmission (starGraph r) x : ℝ) - (transmission (starGraph r) r : ℝ)| =
        (Fintype.card V : ℝ) - 2 := by
    intro x hx
    rw [transmission_starGraph_of_ne_center hx, transmission_starGraph_center]
    have h3 : 3 ≤ 2 * Fintype.card V := by omega
    have h1 : 1 ≤ Fintype.card V := by omega
    rw [Nat.cast_sub h3, Nat.cast_sub h1, Nat.cast_mul]
    norm_num
    have hge : 0 ≤ (2 : ℝ) * (Fintype.card V : ℝ) - 3 - ((Fintype.card V : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
      linarith
    rw [abs_of_nonneg hge]
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hcenter_row : ∑ v : V,
      |(transmission (starGraph r) r : ℝ) - (transmission (starGraph r) v : ℝ)| =
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), sub_self, abs_zero, zero_add]
    have hterm : ∀ v ∈ (Finset.univ : Finset V).erase r,
        |(transmission (starGraph r) r : ℝ) - (transmission (starGraph r) v : ℝ)| =
          (Fintype.card V : ℝ) - 2 := by
      intro v hv
      rw [abs_sub_comm]
      exact hleaf_diff v (Finset.ne_of_mem_erase hv)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have hleaf_rows : ∀ u ∈ (Finset.univ : Finset V).erase r,
      ∑ v : V, |(transmission (starGraph r) u : ℝ) - (transmission (starGraph r) v : ℝ)| =
        (Fintype.card V : ℝ) - 2 := by
    intro u hu
    have hur : u ≠ r := Finset.ne_of_mem_erase hu
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hleaf_diff u hur]
    have hzero : ∀ v ∈ (Finset.univ : Finset V).erase r,
        |(transmission (starGraph r) u : ℝ) - (transmission (starGraph r) v : ℝ)| = 0 := by
      intro v hv
      rw [transmission_starGraph_of_ne_center hur,
        transmission_starGraph_of_ne_center (Finset.ne_of_mem_erase hv), sub_self, abs_zero]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, add_zero]
  rw [hcenter_row, Finset.sum_congr rfl hleaf_rows, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  ring

/-- **Strict Inequality for All Non-Path Star Trees (`|V| ≥ 4`)**:
For every finite type `V` with `|V| ≥ 4` and every center `r : V`,
`𝒜(starGraph r) < 𝒜(pathGraph |V|)`. -/
theorem hittingTimeAsymmetry_starGraph_lt_pathGraph (r : V) [DecidableRel (starGraph r).Adj]
    (h4 : 4 ≤ Fintype.card V) :
    hittingTimeAsymmetry (starGraph r) < hittingTimeAsymmetry (pathGraph (Fintype.card V)) := by
  rw [hittingTimeAsymmetry_starGraph r (by omega)]
  rcases Nat.even_or_odd' (Fintype.card V) with ⟨m, hm | hm⟩
  · have hm2 : 2 ≤ m := by omega
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    rw [hm, hittingTimeAsymmetry_pathGraph_even (by omega)]
    push_cast
    nlinarith [sq_nonneg ((m : ℝ) - 2)]
  · have hm2 : 2 ≤ m := by omega
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    rw [hm, hittingTimeAsymmetry_pathGraph_odd m]
    push_cast
    nlinarith [sq_nonneg ((m : ℝ) - 2)]

/-- **Universal Star vs. Path Extremal Bound**:
For every finite type `V` and every center `r : V`, `𝒜(starGraph r) ≤ 𝒜(pathGraph |V|)`, with
equality if and only if `|V| ≤ 3` (when `starGraph r ≃g pathGraph |V|`). -/
theorem hittingTimeAsymmetry_starGraph_le_pathGraph_iff (r : V) [DecidableRel (starGraph r).Adj] :
    hittingTimeAsymmetry (starGraph r) ≤ hittingTimeAsymmetry (pathGraph (Fintype.card V)) ∧
      (hittingTimeAsymmetry (starGraph r) = hittingTimeAsymmetry (pathGraph (Fintype.card V)) ↔
        Fintype.card V ≤ 3) := by
  by_cases hle3 : Fintype.card V ≤ 3
  · have heq := hittingTimeAsymmetry_eq_pathGraph_of_card_le_three (isTree_starGraph r) hle3
    exact ⟨heq.le, ⟨fun _ => hle3, fun _ => heq⟩⟩
  · have h4 : 4 ≤ Fintype.card V := by omega
    have hlt := hittingTimeAsymmetry_starGraph_lt_pathGraph r h4
    exact ⟨hlt.le, ⟨fun heq => by linarith, fun h => by omega⟩⟩

end StarsAndLowOrder

end TreeAsymmetry
