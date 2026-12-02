/-
Copyright 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LHDExtremalGraphs.Defs

/-!
# Pillar 1: LHD Dual SOS & Geodesic Theory for Written on the Wall II — Conjecture 133

For a nontrivial finite connected simple graph `G` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean`),
WOWII Conjecture 133 asserts:
$$\operatorname{rad}(G) + l(G)^{c_{C_4}(G)} \le \operatorname{path}(G).$$

Using the Lax-Homomorphic Duality (`LHD`) Primal-Dual pipeline:
1. **Geodesic Induced-Path Lift (`conjecture133_hasC4`)**: Every shortest walk has zero chords,
   universally resolving the `hasC4` ($c_{C_4} = 0$) branch for all connected graphs.
2. **Exact Rank-1 `LDL^T` SOS Certificate (`c4Free_averageIndepNeighbors_sos_bound`)**: In every
   $C_4$-free graph on $n$ vertices with $m$ edges, neighborhood non-edges inject into global
   non-edges, and the Cauchy–Lagrange rank-1 SOS identity $\sum_v (n s_v - S)^2 \ge 0$ certifies
   $$n \, l(G)(l(G) - 1) \le n(n - 1) - 2m.$$
3. **Universal Resolution for Radius-1 Graphs (`conjecture133_of_radius_le_one`)** and
   **Universal Resolution for All Trees (`conjecture133_of_isTree`)**.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture133

open SimpleGraph Finset
open scoped BigOperators Classical

section WalkLemmas

variable {α : Type*}

/-- Prefix walk of length at most `k` from `u` to `p.getVert k`. -/
lemma walk_exists_prefix {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) : ∀ k : ℕ, ∃ w : G.Walk u (p.getVert k), w.length ≤ k := by
  induction p with
  | nil =>
    intro _
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | @cons u x v hadj rest ih =>
    intro k
    cases k with
    | zero => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    | succ k' =>
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      rcases ih k' with ⟨w', hw'⟩
      refine ⟨SimpleGraph.Walk.cons hadj w', ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Suffix walk of length at most `p.length - k` from `p.getVert k` to `v`. -/
lemma walk_exists_suffix {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) : ∀ k : ℕ, k ≤ p.length →
      ∃ w : G.Walk (p.getVert k) v, w.length ≤ p.length - k := by
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | @cons u x v hadj rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.sub_zero]
      exact ⟨SimpleGraph.Walk.cons hadj rest, le_rfl⟩
    | succ k' =>
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons,
        Nat.succ_sub_succ_eq_sub]
      exact ih k' (Nat.le_of_succ_le_succ hk)

/-- Shortest walks have no chords (`i + 2 ≤ j ≤ p.length → ¬ G.Adj (p.getVert i) (p.getVert j)`). -/
theorem shortest_walk_no_chord {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (h_short : p.length = G.dist u v)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ p.length) :
    ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  rcases walk_exists_prefix p i with ⟨w_pre, hw_pre⟩
  rcases walk_exists_suffix p j hj with ⟨w_suf, hw_suf⟩
  let shortcut : G.Walk u v :=
    w_pre.append ((SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).append w_suf)
  have h_len : shortcut.length = w_pre.length + (1 + w_suf.length) := by
    simp [shortcut, SimpleGraph.Walk.length_append]
    omega
  have h_dist : G.dist u v ≤ shortcut.length := G.dist_le shortcut
  omega

/-- Consecutive vertices along any walk are adjacent. -/
lemma walk_adj_getVert_succ {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) {i : ℕ} (hi : i < p.length) :
    G.Adj (p.getVert i) (p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons u x v hadj rest ih =>
    cases i with
    | zero => simpa using hadj
    | succ i' =>
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hi)

/-- Support of a shortest walk is nodup. -/
lemma shortest_walk_support_nodup {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (h_short : p.length = G.dist u v) :
    p.support.Nodup := by
  have h_pair : ∀ i j : ℕ, i < j → j ≤ p.length → p.getVert i ≠ p.getVert j := by
    intro i j hlt hj heq
    rcases walk_exists_prefix p i with ⟨w_pre, hw_pre⟩
    rcases walk_exists_suffix p j hj with ⟨w_suf, hw_suf⟩
    let w_pre' : G.Walk u (p.getVert j) := w_pre.copy rfl heq
    have hw_pre'_len : w_pre'.length = w_pre.length := SimpleGraph.Walk.length_copy _ _ _
    let shortcut := w_pre'.append w_suf
    have h_dist : G.dist u v ≤ shortcut.length := G.dist_le shortcut
    have h_len : shortcut.length = w_pre.length + w_suf.length := by
      simp [shortcut, SimpleGraph.Walk.length_append, hw_pre'_len]
    omega
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hi' : i ≤ p.length := by have := p.length_support; omega
  have hj' : j ≤ p.length := by have := p.length_support; omega
  have hget_i : p.support.get ⟨i, hi⟩ = p.getVert i :=
    (SimpleGraph.Walk.getVert_eq_support_getElem p hi').symm
  have hget_j : p.support.get ⟨j, hj⟩ = p.getVert j :=
    (SimpleGraph.Walk.getVert_eq_support_getElem p hj').symm
  rw [hget_i, hget_j] at heq
  by_contra hne
  have hij_ne : i ≠ j := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact h_pair i j hlt hj' heq
  · exact h_pair j i hgt hi' heq.symm

/-- Reachable distinct vertices have positive distance. -/
lemma dist_ne_zero_of_reachable_ne {G : SimpleGraph α} {u v : α}
    (hr : G.Reachable u v) (hne : u ≠ v) : G.dist u v ≠ 0 := by
  intro hd0
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [hd0] at hp
  exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hp)

end WalkLemmas

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every shortest walk `p : G.Walk u v` (`p.length = G.dist u v`) yields an induced path `p.support`,
proving `G.dist u v + 1 ≤ path G`. -/
theorem dist_add_one_le_path_of_reachable (G : SimpleGraph α) {u v : α}
    (hr : G.Reachable u v) : G.dist u v + 1 ≤ path G := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have h_ind : G.isInducedPath p.support := by
    refine ⟨shortest_walk_support_nodup p hp, ?_⟩
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i ≤ p.length := by have := p.length_support; omega
    have hj' : j ≤ p.length := by have := p.length_support; omega
    have hgi : p.support.get ⟨i, hi⟩ = p.getVert i :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p hi').symm
    have hgj : p.support.get ⟨j, hj⟩ = p.getVert j :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p hj').symm
    rw [hgi, hgj]
    simp only
    constructor
    · intro hadj
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hne1, hne2⟩
      have hij_ne : i ≠ j := by
        intro heq
        subst heq
        exact G.ne_of_adj hadj rfl
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · have hij2 : i + 2 ≤ j := by omega
        exact shortest_walk_no_chord p hp hij2 hj' hadj
      · have hji2 : j + 2 ≤ i := by omega
        exact shortest_walk_no_chord p hp hji2 hi' hadj.symm
    · rintro (h_eq | h_eq)
      · rw [← h_eq]
        exact walk_adj_getVert_succ p (by omega)
      · rw [← h_eq]
        exact (walk_adj_getVert_succ p (by omega)).symm
  have hlen : p.support.length = G.dist u v + 1 := by simp [hp]
  rw [← hlen]
  exact length_le_path_of_isInducedPath G p.support h_ind

/-- In any nontrivial connected graph `G`, `G.radius.toNat + 1 ≤ path G`. -/
theorem rad_add_one_le_path [Nontrivial α] (G : SimpleGraph α) (h : G.Connected) :
    G.radius.toNat + 1 ≤ path G := by
  obtain ⟨u⟩ := h.nonempty
  obtain ⟨v, -, hv_max⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α)
    Finset.univ_nonempty (fun w => G.dist u w)
  have hecc_le : G.eccent u ≤ (G.dist u v : ℕ∞) := by
    rw [SimpleGraph.eccent]
    apply iSup_le
    intro w
    rw [← (h.preconnected u w).coe_dist_eq_edist]
    exact_mod_cast (hv_max ▸ Finset.le_sup (f := fun z => G.dist u z) (Finset.mem_univ w))
  have hrad_le : G.radius ≤ (G.dist u v : ℕ∞) :=
    le_trans (iInf_le _ u) hecc_le
  have hrad_nat : G.radius.toNat ≤ G.dist u v := by
    have := ENat.toNat_le_toNat hrad_le (by simp)
    simpa using this
  have hpath := dist_add_one_le_path_of_reachable G (h u v)
  omega

/-- **Theorem 1.1 (`conjecture133.variants.hasC4`)**: WOWII Conjecture 133 holds universally
for all nontrivial connected graphs containing a 4-cycle. -/
theorem conjecture133_hasC4 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hC4 : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  dsimp only
  simp only [hC4, ↓reduceIte, pow_zero]
  exact_mod_cast rad_add_one_le_path G h

omit [DecidableEq α] in
/-- Upper bound `indepNeighborsCard G v ≤ G.degree v` for every vertex `v`. -/
lemma indepNeighborsCard_le_degree (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    indepNeighborsCard G v ≤ G.degree v := by
  unfold indepNeighborsCard
  obtain ⟨I, hI⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  calc
    (G.induce (G.neighborSet v)).indepNum = I.card := hI.2.symm
    _ ≤ Fintype.card (G.neighborSet v) := I.card_le_univ
    _ = G.degree v := G.card_neighborSet_eq_degree v

omit [DecidableEq α] in
/-- Existence of an explicit independent `Finset` inside `G.neighborFinset v` of size `indepNeighborsCard G v`. -/
lemma exists_indep_finset_in_neighborFinset (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    ∃ S : Finset α, S ⊆ G.neighborFinset v ∧ S.card = indepNeighborsCard G v ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y := by
  obtain ⟨I, hI⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  let S : Finset α := I.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨⟨y, hy⟩, -, rfl⟩
    exact (G.mem_neighborFinset v y).mpr hy
  · rw [Finset.card_map]
    exact hI.2
  · intro x hx y hy hne hadj
    rw [Finset.mem_map] at hx hy
    rcases hx with ⟨x', hx'I, rfl⟩
    rcases hy with ⟨y', hy'I, rfl⟩
    have hne' : x' ≠ y' := fun h => hne (congrArg Subtype.val h)
    exact hI.1 hx'I hy'I hne' hadj

/-- **Theorem 1.2 (`c4Free_averageIndepNeighbors_sos_bound`)**: Exact LHD Rank-1 `LDL^T`
Sum-of-Squares Bound on `l G` for $C_4$-free graphs:
$$n \, l(G)(l(G) - 1) \le n(n - 1) - 2 |E(G)|.$$ -/
theorem c4Free_averageIndepNeighbors_sos_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_noC4 : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    let n : ℝ := Fintype.card α
    n * l G * (l G - 1) ≤ n * (n - 1) - 2 * (G.edgeFinset.card : ℝ) := by
  intro n
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hn0 | hn_pos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hn0
    have hn_z : n = 0 := by dsimp [n]; rw [hn0]; simp
    have hm_z : G.edgeFinset.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    simp [hn_z, hm_z]
  choose S hS_sub hS_card hS_indep using exists_indep_finset_in_neighborFinset G
  let P_v : α → Finset (α × α) := fun v => (S v).offDiag
  let NonEdges : Finset (α × α) :=
    (Finset.univ : Finset α).offDiag.filter (fun p => ¬ G.Adj p.1 p.2)
  have hPv_sub : ∀ v : α, P_v v ⊆ NonEdges := by
    intro v p hp
    rw [Finset.mem_offDiag] at hp
    rcases hp with ⟨hx, hy, hne⟩
    rw [Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, hS_indep v p.1 hx p.2 hy hne⟩
  have hPv_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α)) P_v := by
    intro v₁ _ v₂ _ hv_ne
    change Disjoint (P_v v₁) (P_v v₂)
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    rw [Finset.mem_offDiag] at h1 h2
    rcases h1 with ⟨hx1, hy1, hxy_ne⟩
    rcases h2 with ⟨hx2, hy2, _⟩
    have hv1x : G.Adj v₁ x := (G.mem_neighborFinset v₁ x).mp (hS_sub v₁ hx1)
    have hv1y : G.Adj v₁ y := (G.mem_neighborFinset v₁ y).mp (hS_sub v₁ hy1)
    have hv2x : G.Adj v₂ x := (G.mem_neighborFinset v₂ x).mp (hS_sub v₂ hx2)
    have hv2y : G.Adj v₂ y := (G.mem_neighborFinset v₂ y).mp (hS_sub v₂ hy2)
    apply h_noC4
    refine ⟨v₁, x, v₂, y, hv1x.ne, hv_ne, hv1y.ne, hv2x.ne.symm, hxy_ne, hv2y.ne,
      hv1x, hv2x.symm, hv2y, hv1y.symm⟩
  have h_sum_nat :
      ∑ v : α, indepNeighborsCard G v * (indepNeighborsCard G v - 1) ≤ NonEdges.card := by
    have h_card_Pv : ∀ v : α, (P_v v).card = indepNeighborsCard G v * (indepNeighborsCard G v - 1) := by
      intro v
      dsimp [P_v]
      rw [Finset.offDiag_card, hS_card v]
      cases indepNeighborsCard G v with
      | zero => simp
      | succ k => simp [Nat.succ_mul]; ring
    simp_rw [← h_card_Pv]
    rw [← Finset.card_biUnion hPv_disj]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨v, _, hv⟩
    exact hPv_sub v hv
  let EdgesOrd : Finset (α × α) :=
    (Finset.univ : Finset α).offDiag.filter (fun p => G.Adj p.1 p.2)
  let pairEmb (u : α) : α ↪ α × α := ⟨fun v => (u, v), fun a b h => (Prod.mk.inj h).2⟩
  have h_edges_card : EdgesOrd.card = 2 * G.edgeFinset.card := by
    have h1 : EdgesOrd.card = ∑ u : α, G.degree u := by
      have hbij : EdgesOrd = Finset.univ.biUnion (fun u : α =>
          (G.neighborFinset u).map (pairEmb u)) := by
        ext ⟨u, v⟩
        simp only [EdgesOrd, pairEmb, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
          true_and, Finset.mem_biUnion, Finset.mem_map, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨_, hadj⟩; exact ⟨u, v, hadj, rfl⟩
        · rintro ⟨u', v', hadj, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨hadj.ne, hadj⟩
      rw [hbij, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_map, G.card_neighborFinset_eq_degree]
      · intro u₁ _ u₂ _ hne
        change Disjoint ((G.neighborFinset u₁).map (pairEmb u₁))
          ((G.neighborFinset u₂).map (pairEmb u₂))
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_map] at hp1 hp2
        rcases hp1 with ⟨v₁, _, rfl⟩
        rcases hp2 with ⟨v₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [h1, G.sum_degrees_eq_twice_card_edges]
  have h_tot_off : NonEdges.card + EdgesOrd.card = Fintype.card α * (Fintype.card α - 1) := by
    dsimp [NonEdges, EdgesOrd]
    rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.offDiag_card, Finset.card_univ]
    cases Fintype.card α with
    | zero => simp
    | succ k => simp [Nat.succ_mul, Nat.mul_succ]
  let s : α → ℝ := fun v => indepNeighbors G v
  have hs_real : ∀ v : α, s v * (s v - 1) =
      ((indepNeighborsCard G v * (indepNeighborsCard G v - 1) : ℕ) : ℝ) := by
    intro v
    dsimp [s, indepNeighbors]
    cases h : indepNeighborsCard G v with
    | zero => simp
    | succ k => push_cast; ring
  have h_real_ineq : ∑ v : α, s v * (s v - 1) ≤ n * (n - 1) - 2 * (G.edgeFinset.card : ℝ) := by
    simp_rw [hs_real]
    rw [← Nat.cast_sum]
    have h_nat2 : ∑ v : α, indepNeighborsCard G v * (indepNeighborsCard G v - 1) +
        2 * G.edgeFinset.card ≤ Fintype.card α * (Fintype.card α - 1) := by
      omega
    have h_cast : ((∑ v : α, indepNeighborsCard G v * (indepNeighborsCard G v - 1) +
        2 * G.edgeFinset.card : ℕ) : ℝ) ≤ ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr h_nat2
    have h_rhs : ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ) = n * (n - 1) := by
      dsimp [n]
      cases hcard : Fintype.card α with
      | zero => omega
      | succ k => push_cast; ring
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h_rhs] at h_cast
    linarith
  let S : ℝ := ∑ v : α, s v
  have hl_eq : n * l G = S := by
    dsimp [l, averageIndepNeighbors, S, s, n]
    have hn_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)
    exact mul_div_cancel₀ _ hn_ne
  have h_sos : 0 ≤ ∑ v : α, (n * s v - S) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_expand : ∑ v : α, (n * s v - S) ^ 2 = n * ((n * ∑ v : α, s v ^ 2) - S ^ 2) := by
    have h1 : ∀ v : α, (n * s v - S) ^ 2 = n ^ 2 * s v ^ 2 - 2 * n * S * s v + S ^ 2 := fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change n ^ 2 * (∑ x : α, s x ^ 2) - 2 * n * S * S + n * S ^ 2 =
      n * (n * (∑ v : α, s v ^ 2) - S ^ 2)
    ring
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h_cs : S ^ 2 ≤ n * ∑ v : α, s v ^ 2 := by nlinarith
  have h_split : ∑ v : α, s v * (s v - 1) = (∑ v : α, s v ^ 2) - S := by
    have : ∀ v : α, s v * (s v - 1) = s v ^ 2 - s v := fun _ => by ring
    simp_rw [this, Finset.sum_sub_distrib]
    rfl
  have hS_bound : S * (S - n) ≤ n * (n * (n - 1) - 2 * (G.edgeFinset.card : ℝ)) := by nlinarith
  have h_lhs : S * (S - n) = n * (n * l G * (l G - 1)) := by
    rw [← hl_eq]
    ring
  rw [h_lhs] at hS_bound
  exact le_of_mul_le_mul_left hS_bound hn_rpos

/-- **Theorem 1.3 (`conjecture133.variants.radius_le_one`)**: WOWII Conjecture 133 holds universally
for every nontrivial connected graph `G` with `G.radius.toNat ≤ 1` (in particular, all radius-1 graphs). -/
theorem conjecture133_of_radius_le_one [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hrad : G.radius.toNat ≤ 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  by_cases hC4 : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
  · exact conjecture133_hasC4 G h hC4
  · dsimp only
    simp only [hC4, ↓reduceIte, pow_one]
    by_cases hcomp : ∀ u v : α, u ≠ v → G.Adj u v
    · obtain ⟨x, y, hxy⟩ := exists_pair_ne α
      have hpath2 : 2 ≤ path G := by
        have := dist_add_one_le_path_of_reachable G (h x y)
        have hd1 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hcomp x y hxy)
        omega
      have hl_le1 : l G ≤ 1 := by
        unfold l averageIndepNeighbors indepNeighbors
        have h_each : ∀ v : α, indepNeighborsCard G v ≤ 1 := by
          intro v
          obtain ⟨S, _hS_sub, hS_card, hS_ind⟩ := exists_indep_finset_in_neighborFinset G v
          rw [← hS_card]
          by_contra hgt
          have h2 : 1 < S.card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
          exact hS_ind a ha b hb hab (hcomp a b hab)
        have hsum : ∑ v : α, (indepNeighborsCard G v : ℝ) ≤ (Fintype.card α : ℝ) := by
          calc
            ∑ v : α, (indepNeighborsCard G v : ℝ) ≤ ∑ _v : α, (1 : ℝ) :=
              Finset.sum_le_sum fun v _ => by exact_mod_cast h_each v
            _ = (Fintype.card α : ℝ) := by simp
        have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
        exact (div_le_one hpos).mpr hsum
      have hrad_r : (G.radius.toNat : ℝ) ≤ 1 := by exact_mod_cast hrad
      have hpath_r : (2 : ℝ) ≤ (path G : ℝ) := by exact_mod_cast hpath2
      linarith
    · push Not at hcomp
      rcases hcomp with ⟨x₀, y₀, hxy₀, hnot_adj⟩
      have hdist_ge2 : 2 ≤ G.dist x₀ y₀ := by
        have hd_ne0 : G.dist x₀ y₀ ≠ 0 := dist_ne_zero_of_reachable_ne (h x₀ y₀) hxy₀
        have hd_ne1 : G.dist x₀ y₀ ≠ 1 := by
          rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
          exact hnot_adj
        omega
      have hpath3 : 3 ≤ path G := by
        have := dist_add_one_le_path_of_reachable G (h x₀ y₀)
        omega
      have hex_u0 : ∃ u₀ : α, ∀ v : α, v ≠ u₀ → G.Adj u₀ v := by
        obtain ⟨u₀, hu₀⟩ := exists_min_image (Finset.univ : Finset α) (fun u => G.eccent u) Finset.univ_nonempty
        have hrad_eq : G.radius = G.eccent u₀ := by
          unfold SimpleGraph.radius
          apply le_antisymm
          · exact iInf_le _ u₀
          · exact le_iInf fun u => hu₀.2 u (Finset.mem_univ u)
        obtain ⟨v_max, -, hv_max⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α)
          Finset.univ_nonempty (fun w => G.dist u₀ w)
        have hecc_fin : G.eccent u₀ ≤ (G.dist u₀ v_max : ℕ∞) := by
          rw [SimpleGraph.eccent]
          apply iSup_le
          intro w
          rw [← (h.preconnected u₀ w).coe_dist_eq_edist]
          exact_mod_cast (hv_max ▸ Finset.le_sup (f := fun z => G.dist u₀ z) (Finset.mem_univ w))
        have hecc_ne_top : G.eccent u₀ ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt hecc_fin (ENat.natCast_lt_top _))
        have hecc_le1 : G.eccent u₀ ≤ 1 := by
          rw [← hrad_eq] at hecc_ne_top ⊢
          cases hr : G.radius with
          | top => exact absurd hr hecc_ne_top
          | coe k =>
            have hk : k ≤ 1 := by simpa [hr] using hrad
            exact_mod_cast hk
        refine ⟨u₀, fun v hv => ?_⟩
        have hed : G.edist u₀ v ≤ 1 := le_trans (le_iSup (fun w => G.edist u₀ w) v) hecc_le1
        rw [← (h.preconnected u₀ v).coe_dist_eq_edist] at hed
        have hd_le1 : G.dist u₀ v ≤ 1 := by exact_mod_cast hed
        have hd_ne0 : G.dist u₀ v ≠ 0 := dist_ne_zero_of_reachable_ne (h u₀ v) hv.symm
        have hd1 : G.dist u₀ v = 1 := by omega
        exact SimpleGraph.dist_eq_one_iff_adj.mp hd1
      obtain ⟨u₀, hu₀⟩ := hex_u0
      have h_other_le1 : ∀ v : α, v ≠ u₀ → indepNeighborsCard G v ≤ 1 := by
        intro v hv
        obtain ⟨S, hS_sub, hS_card, hS_ind⟩ := exists_indep_finset_in_neighborFinset G v
        rw [← hS_card]
        by_contra hgt
        have h2 : 1 < S.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
        by_cases hau : a = u₀
        · subst hau
          have hbu : b ≠ a := hab.symm
          exact hS_ind a ha b hb hab (hu₀ b hbu)
        · by_cases hbu : b = u₀
          · subst hbu
            exact hS_ind a ha b hb hab (hu₀ a hau).symm
          · have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (hS_sub ha)
            have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (hS_sub hb)
            have hua : G.Adj u₀ a := hu₀ a hau
            have hub : G.Adj u₀ b := hu₀ b hbu
            exact hC4 ⟨u₀, a, v, b, hua.ne, hv.symm, hub.ne, hva.ne.symm, hab, hvb.ne,
              hua, hva.symm, hvb, hub.symm⟩
      have hu0_lt : indepNeighborsCard G u₀ < Fintype.card α :=
        lt_of_le_of_lt (indepNeighborsCard_le_degree G u₀) (G.degree_lt_card_verts u₀)
      have hsum_nat : ∑ v : α, indepNeighborsCard G v ≤ 2 * Fintype.card α - 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
        have herase : ∑ v ∈ Finset.univ.erase u₀, indepNeighborsCard G v ≤ Fintype.card α - 1 := by
          calc
            ∑ v ∈ Finset.univ.erase u₀, indepNeighborsCard G v
              ≤ ∑ _v ∈ Finset.univ.erase u₀, 1 :=
                Finset.sum_le_sum fun v hv => h_other_le1 v (Finset.ne_of_mem_erase hv)
            _ = (Finset.univ.erase u₀).card := by simp
            _ = Fintype.card α - 1 := by simp [Finset.card_erase_of_mem]
        have hcard_ge2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
        omega
      have hl_lt2 : l G ≤ 2 := by
        unfold l averageIndepNeighbors indepNeighbors
        have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
        rw [div_le_iff₀ hpos, ← Nat.cast_sum]
        have hcard_ge2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
        have hnat_le : ∑ v : α, indepNeighborsCard G v ≤ 2 * Fintype.card α := by omega
        exact_mod_cast hnat_le
      have hrad_r : (G.radius.toNat : ℝ) ≤ 1 := by exact_mod_cast hrad
      have hpath_r : (3 : ℝ) ≤ (path G : ℝ) := by exact_mod_cast hpath3
      linarith

/-- On any tree `T`, `2 * T.radius.toNat ≤ T.ediam.toNat + 1` via the midpoint of a diametral path. -/
lemma tree_radius_le_half_diam_add_one [Nontrivial α] (T : SimpleGraph α)
    (hT : T.IsTree) : 2 * T.radius.toNat ≤ T.ediam.toNat + 1 := by
  obtain ⟨p_max, -, hp_max⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (α × α))
    Finset.univ_nonempty (fun p => T.dist p.1 p.2)
  let x₀ := p_max.1
  let y₀ := p_max.2
  let D := T.dist x₀ y₀
  have hD_max : ∀ u v : α, T.dist u v ≤ D := by
    intro u v
    have := Finset.le_sup (f := fun p : α × α => T.dist p.1 p.2) (Finset.mem_univ (u, v))
    simpa [D, x₀, y₀, ← hp_max] using this
  have hediam_eq : T.ediam = (D : ℕ∞) := by
    apply le_antisymm
    · rw [SimpleGraph.ediam_le_iff]
      intro u v
      rw [← (hT.connected.preconnected u v).coe_dist_eq_edist]
      exact_mod_cast hD_max u v
    · dsimp only [D]
      rw [(hT.connected.preconnected x₀ y₀).coe_dist_eq_edist]
      exact SimpleGraph.edist_le_ediam
  have hediam_nat : T.ediam.toNat = D := by simp [hediam_eq]
  obtain ⟨P, hP_len⟩ := (hT.connected x₀ y₀).exists_walk_length_eq_dist
  let m := D / 2
  have hm_le : m ≤ P.length := by rw [hP_len]; exact Nat.div_le_self D 2
  let c := P.getVert m
  have hc_mem : c ∈ P.support := SimpleGraph.Walk.getVert_mem_support P m
  have hz_bound : ∀ z : α, 2 * T.dist c z ≤ D + 1 := by
    intro z
    have hP_path : P.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact shortest_walk_support_nodup P hP_len
    let P_left : T.Walk x₀ c := P.takeUntil c hc_mem
    let P_right : T.Walk c y₀ := P.dropUntil c hc_mem
    have hP_split : P_left.append P_right = P := SimpleGraph.Walk.take_spec P hc_mem
    have h_inter : ∀ v, v ∈ P_left.support → v ∈ P_right.support → v = c := by
      intro v hv1 hv2
      have hsup := congrArg SimpleGraph.Walk.support hP_split
      rw [SimpleGraph.Walk.support_append] at hsup
      have hnd : (P_left.support ++ P_right.support.tail).Nodup := hsup ▸ hP_path.support_nodup
      have h_cons : P_right.support = c :: P_right.support.tail :=
        (SimpleGraph.Walk.cons_tail_support P_right).symm
      rw [h_cons, List.mem_cons] at hv2
      rcases hv2 with rfl | hv_tail
      · rfl
      · rw [List.nodup_append] at hnd
        exact absurd rfl (hnd.2.2 v hv1 v hv_tail)
    obtain ⟨Qz, hQz_len⟩ := (hT.connected c z).exists_walk_length_eq_dist
    have hQz_path : Qz.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact shortest_walk_support_nodup Qz hQz_len
    by_cases h_disj_left : ∀ v ∈ Qz.support, v ∈ P_left.support → v = c
    · have h_cat_nd : (P_left.append Qz).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
        refine ⟨(hP_path.takeUntil _).support_nodup, hQz_path.support_nodup.tail, ?_⟩
        intro a ha b hb heq
        subst heq
        have hac : a = c := h_disj_left a (List.mem_of_mem_tail hb) ha
        subst hac
        have h_cons_q := (SimpleGraph.Walk.cons_tail_support Qz).symm
        have hnd_q := hQz_path.support_nodup
        rw [h_cons_q, List.nodup_cons] at hnd_q
        exact hnd_q.1 hb
      have h_eq_dist : T.dist x₀ z = (P_left.append Qz).length := by
        obtain ⟨R, hR_len⟩ := (hT.connected x₀ z).exists_walk_length_eq_dist
        have hR_path : R.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]; exact shortest_walk_support_nodup R hR_len
        have h_uniq := (hT.isAcyclic.subsingleton_path _ _).elim ⟨P_left.append Qz, h_cat_nd⟩ ⟨R, hR_path⟩
        have h_w : P_left.append Qz = R := congrArg Subtype.val h_uniq
        rw [← hR_len, h_w]
      have hPl_len : P_left.length ≤ m := by
        rcases walk_exists_prefix P m with ⟨w_m, hw_m⟩
        have h_u := (hT.isAcyclic.subsingleton_path _ _).elim ⟨P_left, hP_path.takeUntil _⟩ w_m.toPath
        have h_eqw : P_left = w_m.bypass := congrArg Subtype.val h_u
        calc
          P_left.length = w_m.bypass.length := by rw [h_eqw]
          _ ≤ w_m.length := SimpleGraph.Walk.length_bypass_le_length w_m
          _ ≤ m := hw_m
      have hPl_ge : m ≤ P_left.length := by
        rcases walk_exists_suffix P m hm_le with ⟨w_s, hw_s⟩
        have h_u := (hT.isAcyclic.subsingleton_path _ _).elim ⟨P_right, hP_path.dropUntil _⟩ w_s.toPath
        have h_eqw : P_right = w_s.bypass := congrArg Subtype.val h_u
        have hPr_le : P_right.length ≤ D - m := by
          calc
            P_right.length = w_s.bypass.length := by rw [h_eqw]
            _ ≤ w_s.length := SimpleGraph.Walk.length_bypass_le_length w_s
            _ ≤ P.length - m := hw_s
            _ = D - m := by rw [hP_len]
        have hsum_len : P_left.length + P_right.length = D := by
          have := congrArg SimpleGraph.Walk.length hP_split
          rw [SimpleGraph.Walk.length_append, hP_len] at this
          exact this
        omega
      have hPl_eq : P_left.length = m := le_antisymm hPl_len hPl_ge
      have h_leD : m + T.dist c z ≤ D := by
        have := hD_max x₀ z
        rw [h_eq_dist, SimpleGraph.Walk.length_append, hPl_eq, hQz_len] at this
        exact this
      omega
    · push Not at h_disj_left
      rcases h_disj_left with ⟨v₁, hv₁_Q, hv₁_L, hv₁_ne⟩
      have h_disj_right : ∀ v ∈ Qz.support, v ∈ P_right.support → v = c := by
        intro v₂ hv₂_Q hv₂_R
        by_contra hv₂_ne
        have hQ1 : Qz.takeUntil v₁ hv₁_Q = (P_left.reverse.takeUntil v₁ (by simpa using hv₁_L)) := by
          have hp1 : (Qz.takeUntil v₁ hv₁_Q).IsPath := hQz_path.takeUntil hv₁_Q
          have hp2 : (P_left.reverse.takeUntil v₁ (by simpa using hv₁_L)).IsPath :=
            ((hP_path.takeUntil _).reverse).takeUntil _
          exact congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
        have hQ2 : Qz.takeUntil v₂ hv₂_Q = (P_right.takeUntil v₂ hv₂_R) := by
          have hp1 : (Qz.takeUntil v₂ hv₂_Q).IsPath := hQz_path.takeUntil hv₂_Q
          have hp2 : (P_right.takeUntil v₂ hv₂_R).IsPath := (hP_path.dropUntil _).takeUntil _
          exact congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
        cases Qz with
        | nil =>
          simp [SimpleGraph.Walk.support_nil] at hv₁_Q
          exact hv₁_ne hv₁_Q
        | @cons _ w₁ _ hadj_q rest_q =>
          have hcv1 : ¬ c = v₁ := fun h => hv₁_ne h.symm
          have hcv2 : ¬ c = v₂ := fun h => hv₂_ne h.symm
          have hw1_in_1 : w₁ ∈ (SimpleGraph.Walk.cons hadj_q rest_q |>.takeUntil v₁ hv₁_Q).support := by
            simp [SimpleGraph.Walk.takeUntil, hcv1]
          have hw1_in_2 : w₁ ∈ (SimpleGraph.Walk.cons hadj_q rest_q |>.takeUntil v₂ hv₂_Q).support := by
            simp [SimpleGraph.Walk.takeUntil, hcv2]
          rw [hQ1] at hw1_in_1
          rw [hQ2] at hw1_in_2
          have hw1_L : w₁ ∈ P_left.support := by
            have := SimpleGraph.Walk.support_takeUntil_subset_support P_left.reverse (by simpa using hv₁_L) hw1_in_1
            simpa using this
          have hw1_R : w₁ ∈ P_right.support :=
            SimpleGraph.Walk.support_takeUntil_subset_support P_right hv₂_R hw1_in_2
          have hwc : w₁ = c := h_inter w₁ hw1_L hw1_R
          exact hadj_q.ne hwc.symm
      have h_cat_nd : (P_right.reverse.append Qz).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
        refine ⟨((hP_path.dropUntil _).reverse).support_nodup, hQz_path.support_nodup.tail, ?_⟩
        intro a ha b hb heq
        subst heq
        have hac : a = c := h_disj_right a (List.mem_of_mem_tail hb) (by simpa using ha)
        subst hac
        have h_cons_q := (SimpleGraph.Walk.cons_tail_support Qz).symm
        have hnd_q := hQz_path.support_nodup
        rw [h_cons_q, List.nodup_cons] at hnd_q
        exact hnd_q.1 hb
      have h_eq_dist : T.dist y₀ z = (P_right.reverse.append Qz).length := by
        obtain ⟨R, hR_len⟩ := (hT.connected y₀ z).exists_walk_length_eq_dist
        have hR_path : R.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]; exact shortest_walk_support_nodup R hR_len
        have h_uniq := (hT.isAcyclic.subsingleton_path _ _).elim ⟨P_right.reverse.append Qz, h_cat_nd⟩ ⟨R, hR_path⟩
        have h_w : P_right.reverse.append Qz = R := congrArg Subtype.val h_uniq
        rw [← hR_len, h_w]
      have hPr_ge : D - m ≤ P_right.length := by
        rcases walk_exists_prefix P m with ⟨w_m, hw_m⟩
        have h_u := (hT.isAcyclic.subsingleton_path _ _).elim ⟨P_left, hP_path.takeUntil _⟩ w_m.toPath
        have h_eqw : P_left = w_m.bypass := congrArg Subtype.val h_u
        have hPl_le : P_left.length ≤ m := by
          calc
            P_left.length = w_m.bypass.length := by rw [h_eqw]
            _ ≤ w_m.length := SimpleGraph.Walk.length_bypass_le_length w_m
            _ ≤ m := hw_m
        have hsum_len : P_left.length + P_right.length = D := by
          have := congrArg SimpleGraph.Walk.length hP_split
          rw [SimpleGraph.Walk.length_append, hP_len] at this
          exact this
        omega
      have h_leD : P_right.length + T.dist c z ≤ D := by
        have := hD_max y₀ z
        rw [h_eq_dist, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hQz_len] at this
        exact this
      omega
  obtain ⟨z_max, -, hz_max⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α)
    Finset.univ_nonempty (fun z => T.dist c z)
  have hecc_c : T.eccent c ≤ (T.dist c z_max : ℕ∞) := by
    rw [SimpleGraph.eccent]
    apply iSup_le
    intro z
    rw [← (hT.connected.preconnected c z).coe_dist_eq_edist]
    exact_mod_cast (hz_max ▸ Finset.le_sup (f := fun w => T.dist c w) (Finset.mem_univ z))
  have hrad_le : T.radius ≤ (T.dist c z_max : ℕ∞) := le_trans (iInf_le _ c) hecc_c
  have hrad_nat : T.radius.toNat ≤ T.dist c z_max := by
    have := ENat.toNat_le_toNat hrad_le (by simp)
    simpa using this
  have hcz := hz_bound z_max
  omega

/-- **Theorem 1.4 (`conjecture133.variants.isTree`)**: WOWII Conjecture 133 holds universally for
every nontrivial finite tree `T`. -/
theorem conjecture133_of_isTree [Nontrivial α] (T : SimpleGraph α) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    let rad := T.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      T.Adj a b ∧ T.Adj b c ∧ T.Adj c d ∧ T.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l T ^ cC4 ≤ (path T : ℝ) := by
  by_cases hrad1 : T.radius.toNat ≤ 1
  · exact conjecture133_of_radius_le_one T hT.connected hrad1
  · by_cases hC4 : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        T.Adj a b ∧ T.Adj b c ∧ T.Adj c d ∧ T.Adj d a
    · exact conjecture133_hasC4 T hT.connected hC4
    · dsimp only
      simp only [hC4, ↓reduceIte, pow_one]
      have hl_le2 : l T ≤ 2 := by
        unfold l averageIndepNeighbors indepNeighbors
        have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
        rw [div_le_iff₀ hpos, ← Nat.cast_sum]
        have hsum_deg : ∑ v : α, indepNeighborsCard T v ≤ 2 * Fintype.card α := by
          calc
            ∑ v : α, indepNeighborsCard T v ≤ ∑ v : α, T.degree v :=
              Finset.sum_le_sum fun v _ => indepNeighborsCard_le_degree T v
            _ = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
            _ ≤ 2 * Fintype.card α := by
              have h_card_e := hT.card_edgeFinset
              omega
        exact_mod_cast hsum_deg
      have h_rad_diam := tree_radius_le_half_diam_add_one T hT
      obtain ⟨p_max, -, hp_max⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (α × α))
        Finset.univ_nonempty (fun p => T.dist p.1 p.2)
      have hediam_le : T.ediam ≤ (T.dist p_max.1 p_max.2 : ℕ∞) := by
        rw [SimpleGraph.ediam_le_iff]
        intro u v
        rw [← (hT.connected.preconnected u v).coe_dist_eq_edist]
        exact_mod_cast (hp_max ▸ Finset.le_sup (f := fun p : α × α => T.dist p.1 p.2) (Finset.mem_univ (u, v)))
      have hediam_nat : T.ediam.toNat ≤ T.dist p_max.1 p_max.2 := by
        have := ENat.toNat_le_toNat hediam_le (by simp)
        simpa using this
      have hpath_diam : T.dist p_max.1 p_max.2 + 1 ≤ path T :=
        dist_add_one_le_path_of_reachable T (hT.connected p_max.1 p_max.2)
      have h_nat : T.radius.toNat + 2 ≤ path T := by omega
      have h_real : (T.radius.toNat : ℝ) + 2 ≤ (path T : ℝ) := by exact_mod_cast h_nat
      linarith

end WrittenOnTheWallII.GraphConjecture133
