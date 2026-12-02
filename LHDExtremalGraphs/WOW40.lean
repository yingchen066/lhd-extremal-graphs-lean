/-
Copyright 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2025-2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith

/-!
# Written on the Wall II — Graph Conjecture 40 (Verified General Graph Classes)

Standalone kernel-verified formalization of Part 2 (`WrittenOnTheWallII.GraphConjecture40`):
1. Exact repository definitions from `PathCover.lean` and `Induced.lean`.
2. Universal star-forest lemma (`isAcyclic_induce_insert_of_indep`) and universal bound
   `b_add_two_le_two_mul_largestInducedForestSize` (`b(G) + 2 ≤ 2 f(G)` for all nontrivial
   connected graphs).
3. Leaf-peeling reduction (`nat_conjecture40_of_degree_eq_one`) for all finite graphs.
4. Unconditional proofs of WOWII Conjecture 40 for:
   - `conjecture40.variants.pathCoverNumber_le_one` (all traceable graphs `p(G) ≤ 1`,
     plus Hamiltonian, complete, and cycle graph corollaries),
   - `conjecture40.variants.isTree` (all nontrivial finite trees),
   - `conjecture40.variants.unicyclic` (all nontrivial connected graphs with `|E(G)| ≤ |V(G)|`,
     covering all trees and all connected unicyclic graphs),
   - `conjecture40.variants.of_indep_bound` and
     `conjecture40.variants.bipartite_of_pathCover_le_diff` (all nontrivial connected bipartite
     graphs with `p(G) ≤ |B| - |A| + 1`, plus all complete bipartite graphs $K_{m,n}$).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

omit [Fintype α] in
/-- An induced subgraph is bipartite exactly when its vertices admit a two-coloring. -/
theorem induce_isBipartite_iff_exists_coloring (G : SimpleGraph α) (s : Finset α) :
    (G.induce s).IsBipartite ↔
      ∃ c : α → Fin 2, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => if hv : v ∈ s then c ⟨v, hv⟩ else 0, ?_⟩
    intro u hu v hv huv
    simp only [hu, hv, ↓reduceDIte]
    exact c.valid huv
  · rintro ⟨c, hc⟩
    exact ⟨Coloring.mk (fun v => c v) fun {u v} huv => hc u u.prop v v.prop huv⟩

/-- Computable largest induced bipartite subgraph size via powerset enumeration. -/
def computableLargestInducedBipartiteSubgraphSize (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter fun s : Finset α =>
    ∃ c : α → Fin 2, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v).sup Finset.card

/-- The computable largest induced bipartite subgraph size agrees with the `sSup` definition. -/
theorem largestInducedBipartiteSubgraphSize_eq_computable
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.largestInducedBipartiteSubgraphSize = G.computableLargestInducedBipartiteSubgraphSize := by
  unfold largestInducedBipartiteSubgraphSize computableLargestInducedBipartiteSubgraphSize
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      rw [induce_isBipartite_iff_exists_coloring]
      exact ⟨fun _ => 0, by simp⟩
    · rintro n ⟨s, hs, rfl⟩
      apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ s),
        (induce_isBipartite_iff_exists_coloring G s).mp hs⟩
  · apply Finset.sup_le
    intro s hs
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
    · exact ⟨s, (induce_isBipartite_iff_exists_coloring G s).mpr
        (Finset.mem_filter.mp hs).2, rfl⟩

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture40

open SimpleGraph

section General

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)

/-! ### Pure `ℕ` Ceiling Reduction and `sInf` / `sSup` Interface -/

omit [Fintype α] [DecidableEq α] in
lemma ceil_le_of_nat_bound {p b_nat f : ℕ} (h : p + b_nat + 1 ≤ 2 * f) :
    ⌈(((p : ℝ) + (b_nat : ℝ) + 1) / 2)⌉ ≤ (f : ℤ) := by
  rw [Int.ceil_le, Int.cast_natCast]
  have hR : (p : ℝ) + (b_nat : ℝ) + 1 ≤ 2 * (f : ℝ) := by exact_mod_cast h
  linarith

lemma conjecture40_of_nat_bound
    (h : pathCoverNumber G + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * G.largestInducedForestSize) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize :=
  ceil_le_of_nat_bound h

lemma isPathCover_singletons :
    IsPathCover G (Finset.univ.image fun u : α ↦ ({u} : Finset α)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_image.mp hs₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨u₂, _, rfl⟩
    exact Finset.disjoint_singleton.mpr fun h ↦ hne (h ▸ rfl)
  · intro u hu
    exact Finset.mem_biUnion.mpr
      ⟨{u}, Finset.mem_image.mpr ⟨u, hu, rfl⟩, Finset.mem_singleton_self u⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨u, _, rfl⟩
    exact ⟨u, u, Walk.nil, Walk.IsPath.nil, by simp⟩

lemma pathCoverNumber_le_of_isPathCover {P : Finset (Finset α)} (hP : IsPathCover G P) :
    pathCoverNumber G ≤ P.card :=
  Nat.sInf_le ⟨P, rfl, hP⟩

lemma exists_isPathCover_card_eq :
    ∃ P : Finset (Finset α), IsPathCover G P ∧ P.card = pathCoverNumber G := by
  have hne : { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }.Nonempty :=
    ⟨_, _, rfl, isPathCover_singletons G⟩
  obtain ⟨P, hcard, hP⟩ := Nat.sInf_mem hne
  exact ⟨P, hP, hcard⟩

lemma pathCoverNumber_le_one_of_isHamiltonian {u v : α} {p : G.Walk u v}
    (hp : p.IsHamiltonian) : pathCoverNumber G ≤ 1 := by
  have hcov : IsPathCover G {Finset.univ} := by
    refine ⟨?_, ?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hne
      rw [Finset.mem_singleton.mp hs₁, Finset.mem_singleton.mp hs₂] at hne
      exact (hne rfl).elim
    · intro x hx
      simp
    · intro s hs
      rw [Finset.mem_singleton.mp hs]
      exact ⟨u, v, p, hp.isPath, hp.toFinset_support.symm⟩
  simpa using pathCoverNumber_le_of_isPathCover G hcov

omit [DecidableEq α] in
lemma bddAbove_forestSet :
    BddAbove { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n } :=
  ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.card_le_univ⟩

omit [DecidableEq α] in
lemma card_le_largestInducedForestSize {s : Finset α} (hs : (G.induce s).IsAcyclic) :
    s.card ≤ G.largestInducedForestSize :=
  le_csSup (bddAbove_forestSet G) ⟨s, hs, rfl⟩

omit [DecidableEq α] in
lemma exists_isAcyclic_card_eq :
    ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = G.largestInducedForestSize := by
  have hne : { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }.Nonempty :=
    ⟨0, ∅, fun w _ _ ↦ (Finset.notMem_empty w.1 w.2).elim, rfl⟩
  obtain ⟨s, hs, hcard⟩ := Nat.sSup_mem hne (bddAbove_forestSet G)
  exact ⟨s, hs, hcard⟩

omit [DecidableEq α] in
lemma bddAbove_bipartiteSet :
    BddAbove { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n } :=
  ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.card_le_univ⟩

omit [DecidableEq α] in
lemma card_le_largestInducedBipartiteSubgraphSize {s : Finset α}
    (hs : (G.induce s).IsBipartite) :
    s.card ≤ G.largestInducedBipartiteSubgraphSize :=
  le_csSup (bddAbove_bipartiteSet G) ⟨s, hs, rfl⟩

lemma exists_isBipartite_card_eq :
    ∃ s : Finset α, (G.induce s).IsBipartite ∧
      s.card = G.largestInducedBipartiteSubgraphSize := by
  have hne : { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }.Nonempty :=
    ⟨0, ∅, (induce_isBipartite_iff_exists_coloring G ∅).mpr ⟨fun _ ↦ 0, by simp⟩, rfl⟩
  obtain ⟨s, hs, hcard⟩ := Nat.sSup_mem hne (bddAbove_bipartiteSet G)
  exact ⟨s, hs, hcard⟩

lemma largestInducedBipartiteSubgraphSize_le_card :
    G.largestInducedBipartiteSubgraphSize ≤ Fintype.card α := by
  obtain ⟨s, _, hcard⟩ := exists_isBipartite_card_eq G
  exact hcard ▸ s.card_le_univ

omit [DecidableEq α] in
lemma exists_adj_of_connected_nontrivial
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α) :
    ∃ u v : α, G.Adj u v := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp h_nontrivial
  obtain ⟨p⟩ := h_conn u v
  exact ⟨u, p.snd, p.adj_snd (Walk.not_nil_of_ne huv)⟩

/-! ### Building Block 1: Star-Forest Lemma and Universal `b(G) + 2 ≤ 2 f(G)` -/

omit [Fintype α] in
/-- Adding any single vertex `a₀` to an independent set `I` induces a star forest (hence acyclic). -/
lemma isAcyclic_induce_insert_of_indep {I : Finset α} (a₀ : α)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (G.induce (insert a₀ I : Finset α)).IsAcyclic := by
  let F : Finset α := insert a₀ I
  have hadj_a₀ : ∀ {x y : F}, (G.induce F).Adj x y → x.1 = a₀ ∨ y.1 = a₀ := by
    intro x y hxy
    by_contra! hne
    have hxI : x.1 ∈ I := (Finset.mem_insert.mp x.2).resolve_left hne.1
    have hyI : y.1 ∈ I := (Finset.mem_insert.mp y.2).resolve_left hne.2
    exact hI x.1 hxI y.1 hyI hxy
  intro w q hq
  have hlen : 3 ≤ q.length := hq.three_le_length
  have h01 : (G.induce F).Adj (q.getVert 0) (q.getVert 1) := q.adj_getVert_succ (by omega)
  have h12 : (G.induce F).Adj (q.getVert 1) (q.getVert 2) := q.adj_getVert_succ (by omega)
  have h23 : (G.induce F).Adj (q.getVert 2) (q.getVert 3) := q.adj_getVert_succ (by omega)
  by_cases h1 : (q.getVert 1).1 = a₀
  · have h2 : (q.getVert 2).1 ≠ a₀ := fun h2 ↦ h12.ne (Subtype.ext (h1.trans h2.symm))
    have h3 : (q.getVert 3).1 = a₀ := (hadj_a₀ h23).resolve_left h2
    have h13 : q.getVert 1 = q.getVert 3 := Subtype.ext (h1.trans h3.symm)
    have := hq.getVert_injOn ⟨le_rfl, by omega⟩ ⟨by omega, hlen⟩ h13
    omega
  · have h0 : (q.getVert 0).1 = a₀ := (hadj_a₀ h01).resolve_right h1
    have h2 : (q.getVert 2).1 = a₀ := (hadj_a₀ h12).resolve_left h1
    have h02 : q.getVert 0 = q.getVert 2 := Subtype.ext (h0.trans h2.symm)
    have := hq.getVert_injOn' (show 0 ≤ q.length - 1 by omega) (show 2 ≤ q.length - 1 by omega) h02
    omega

omit [Fintype α] [DecidableEq α] in
lemma isAcyclic_induce_of_indep {I : Finset α} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (G.induce (I : Set α)).IsAcyclic := by
  intro w q hq
  exact hI w.1 w.2 q.snd.1 q.snd.2 (q.adj_snd hq.not_nil)

/-- Universal star-forest inequality: for every nontrivial connected finite graph `G`,
`b(G) + 2 ≤ 2 f(G)`. -/
lemma b_add_two_le_two_mul_largestInducedForestSize
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α) :
    G.largestInducedBipartiteSubgraphSize + 2 ≤ 2 * G.largestInducedForestSize := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected_nontrivial G h_conn h_nontrivial
  have h2_le_b : 2 ≤ G.largestInducedBipartiteSubgraphSize := by
    have hpair_acyc : (G.induce (insert u ({v} : Finset α) : Finset α)).IsAcyclic :=
      isAcyclic_induce_insert_of_indep G u (by simp)
    have hpair_card : (insert u ({v} : Finset α)).card = 2 := by simp [huv.ne]
    exact hpair_card ▸ card_le_largestInducedBipartiteSubgraphSize G hpair_acyc.isBipartite
  obtain ⟨s, hs_bip, hs_card⟩ := exists_isBipartite_card_eq G
  have hs2 : 2 ≤ s.card := hs_card ▸ h2_le_b
  obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G s).mp hs_bip
  let s₀ : Finset α := s.filter fun x ↦ c x = 0
  let s₁ : Finset α := s.filter fun x ↦ c x = 1
  have hdisj : Disjoint s₀ s₁ :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp [h0] at h1
  have hunion : s₀ ∪ s₁ = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, s₀, s₁]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    rcases hcx : c x with ⟨_ | _ | k, hk⟩
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr ⟨hx, rfl⟩
    · omega
  have hsum : s₀.card + s₁.card = s.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hs₀_indep : ∀ x ∈ s₀, ∀ y ∈ s₀, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hs₁_indep : ∀ x ∈ s₁, ∀ y ∈ s₁, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have half_step : ∀ {X Y : Finset α}, Disjoint X Y → X.card + Y.card = s.card →
      X.card ≤ Y.card → (∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) →
      s.card + 2 ≤ 2 * G.largestInducedForestSize := by
    intro X Y hd hXY hle hY
    rcases X.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp only [Finset.card_empty, zero_add] at hXY
      have hf : Y.card ≤ G.largestInducedForestSize :=
        card_le_largestInducedForestSize G (isAcyclic_induce_of_indep G hY)
      omega
    · have ha₀Y : a₀ ∉ Y := Finset.disjoint_left.mp hd ha₀
      have hf : Y.card + 1 ≤ G.largestInducedForestSize := by
        have hcard : (insert a₀ Y).card = Y.card + 1 := Finset.card_insert_of_notMem ha₀Y
        exact hcard ▸ card_le_largestInducedForestSize G (isAcyclic_induce_insert_of_indep G a₀ hY)
      omega
  rw [← hs_card]
  by_cases hle : s₀.card ≤ s₁.card
  · exact half_step hdisj hsum hle hs₁_indep
  · exact half_step hdisj.symm (by omega) (by omega) hs₀_indep

/-! ### Building Block 2: Leaf-Peeling Reduction (`nat_conjecture40_of_degree_eq_one`) -/

/-- Leaf-peeling reduction: if `v` has degree `1` in `G` and the `ℕ` form of Conjecture 40 holds
on `G.induce {v}ᶜ`, then it holds on `G`. -/
lemma nat_conjecture40_of_degree_eq_one [DecidableRel G.Adj]
    {v : α} [Fintype ↑({v}ᶜ : Set α)] (hv : G.degree v = 1)
    (ih : pathCoverNumber (G.induce ({v}ᶜ : Set α)) +
          (G.induce ({v}ᶜ : Set α)).largestInducedBipartiteSubgraphSize + 1 ≤
          2 * (G.induce ({v}ᶜ : Set α)).largestInducedForestSize) :
    pathCoverNumber G + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * G.largestInducedForestSize := by
  let S : Set α := {v}ᶜ
  let G' : SimpleGraph ↑S := G.induce S
  let emb : ↑S ↪ α := Function.Embedding.subtype _
  -- Step 1: `pathCoverNumber G ≤ pathCoverNumber G' + 1`
  have hp_le : pathCoverNumber G ≤ pathCoverNumber G' + 1 := by
    obtain ⟨P', hP'_cov, hP'_card⟩ := exists_isPathCover_card_eq G'
    let P_img : Finset (Finset α) := P'.image fun s' ↦ s'.map emb
    let P : Finset (Finset α) := insert ({v} : Finset α) P_img
    have hv_not_mem : ∀ s' ∈ P', v ∉ s'.map emb := by
      intro s' _ hmem
      rcases Finset.mem_map.mp hmem with ⟨x, _, hxv⟩
      exact x.2 hxv
    have hP_cov : IsPathCover G P := by
      refine ⟨?_, ?_, ?_⟩
      · intro s₁ hs₁ s₂ hs₂ hne
        rcases Finset.mem_insert.mp hs₁ with rfl | hs₁
        · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂
          · exact (hne rfl).elim
          · rcases Finset.mem_image.mp hs₂ with ⟨s₂', hs₂', rfl⟩
            exact Finset.disjoint_singleton_left.mpr (hv_not_mem s₂' hs₂')
        · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂
          · rcases Finset.mem_image.mp hs₁ with ⟨s₁', hs₁', rfl⟩
            exact Finset.disjoint_singleton_right.mpr (hv_not_mem s₁' hs₁')
          · rcases Finset.mem_image.mp hs₁ with ⟨s₁', hs₁', rfl⟩
            rcases Finset.mem_image.mp hs₂ with ⟨s₂', hs₂', rfl⟩
            have hs_ne : s₁' ≠ s₂' := fun h ↦ hne (h ▸ rfl)
            exact Finset.disjoint_map emb |>.mpr (hP'_cov.1 s₁' hs₁' s₂' hs₂' hs_ne)
      · intro x _
        by_cases hxv : x = v
        · subst hxv
          exact Finset.mem_biUnion.mpr
            ⟨{x}, Finset.mem_insert_self _ _, Finset.mem_singleton_self x⟩
        · have hx' : (⟨x, hxv⟩ : ↑S) ∈ P'.biUnion id := hP'_cov.2.1 (Finset.mem_univ _)
          rcases Finset.mem_biUnion.mp hx' with ⟨s', hs', hxs'⟩
          refine Finset.mem_biUnion.mpr ⟨s'.map emb, ?_, ?_⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s', hs', rfl⟩)
          · exact Finset.mem_map.mpr ⟨⟨x, hxv⟩, hxs', rfl⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
        · rcases Finset.mem_image.mp hs with ⟨s', hs', rfl⟩
          obtain ⟨u', w', p', hp', rfl⟩ := hP'_cov.2.2 s' hs'
          let p : G.Walk u'.1 w'.1 := p'.map (Embedding.induce S).toHom
          refine ⟨u'.1, w'.1, p, hp'.map Subtype.val_injective, ?_⟩
          have hsupp : p.support = p'.support.map Subtype.val := Walk.support_map _ p'
          ext y
          simp only [emb, Finset.mem_map, List.mem_toFinset, hsupp, List.mem_map,
            Function.Embedding.coe_subtype]
    have hcardP : P.card ≤ P'.card + 1 := by
      calc P.card ≤ P_img.card + 1 := Finset.card_insert_le _ _
        _ ≤ P'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    exact (pathCoverNumber_le_of_isPathCover G hP_cov).trans (hP'_card ▸ hcardP)
  -- Step 2: `b_nat G ≤ b_nat G' + 1`
  have hb_le : G.largestInducedBipartiteSubgraphSize ≤
      G'.largestInducedBipartiteSubgraphSize + 1 := by
    obtain ⟨s, hs_bip, hs_card⟩ := exists_isBipartite_card_eq G
    obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G s).mp hs_bip
    let s' : Finset ↑S := Finset.univ.filter fun x ↦ x.1 ∈ s
    have hs'_bip : (G'.induce s').IsBipartite := by
      rw [induce_isBipartite_iff_exists_coloring]
      refine ⟨fun x ↦ c x.1, ?_⟩
      intro x hx y hy hxy
      exact hc x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2 hxy
    have hs'_map : s'.map emb = s.erase v := by
      ext y
      simp [s', emb, S, Finset.mem_erase, and_comm]
    have hs_le : s.card ≤ s'.card + 1 := by
      have hcard_eq : s'.card = (s.erase v).card := by
        rw [← Finset.card_map emb, hs'_map]
      rw [hcard_eq]
      by_cases hvs : v ∈ s
      · exact (Finset.card_erase_add_one hvs).symm.le
      · rw [Finset.erase_eq_of_notMem hvs]
        omega
    exact hs_card ▸ hs_le.trans
      (Nat.add_le_add_right (card_le_largestInducedBipartiteSubgraphSize G' hs'_bip) 1)
  -- Step 3: `f G' + 1 ≤ f G`
  have hf_ge : G'.largestInducedForestSize + 1 ≤ G.largestInducedForestSize := by
    obtain ⟨t', ht'_acyc, ht'_card⟩ := exists_isAcyclic_card_eq G'
    let t₀ : Finset α := t'.map emb
    have hvt₀ : v ∉ t₀ := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨x, _, hxv⟩
      exact x.2 hxv
    let t : Finset α := insert v t₀
    have ht_card : t.card = G'.largestInducedForestSize + 1 := by
      rw [Finset.card_insert_of_notMem hvt₀, Finset.card_map, ht'_card]
    obtain ⟨u₀, _, hu₀_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv
    have ht_acyc : (G.induce (t : Set α)).IsAcyclic := by
      intro w q hq
      let v_t : t := ⟨v, Finset.mem_insert_self v t₀⟩
      by_cases hvt : v_t ∈ q.support
      · let q' := q.rotate v_t hvt
        have hq' : q'.IsCycle := hq.rotate hvt
        have hsnd : q'.snd.1 = u₀ := hu₀_uniq q'.snd.1 (q'.adj_snd hq'.not_nil)
        have hpen : q'.penultimate.1 = u₀ :=
          hu₀_uniq q'.penultimate.1 (q'.adj_penultimate hq'.not_nil).symm
        exact hq'.snd_ne_penultimate (Subtype.ext (hsnd.trans hpen.symm))
      · let qG : G.Walk w.1 w.1 := q.map (Embedding.induce (t : Set α)).toHom
        have hqG_supp : qG.support = q.support.map Subtype.val := Walk.support_map _ q
        have hqG : qG.IsCycle := hq.map Subtype.val_injective
        have hzS : ∀ z ∈ qG.support, z ∈ S := by
          intro z hz hzv
          rw [hqG_supp, List.mem_map] at hz
          rcases hz with ⟨x, hx, hxz⟩
          have hxv : x = v_t := Subtype.ext (hxz.trans hzv)
          exact hvt (hxv ▸ hx)
        let qG' := qG.induce S hzS
        have hqG' : qG'.IsCycle := Walk.isCycle_induce.mpr hqG
        have hyt' : ∀ y ∈ qG'.support, y ∈ (t' : Set ↑S) := by
          intro y hy
          have hyG : y.1 ∈ qG.support := by simpa [qG', Walk.support_induce] using hy
          rw [hqG_supp, List.mem_map] at hyG
          rcases hyG with ⟨x, _, hxy⟩
          have hxt : y.1 ∈ t := hxy ▸ x.2
          have hyt₀ : y.1 ∈ t₀ := (Finset.mem_insert.mp hxt).resolve_left y.2
          rcases Finset.mem_map.mp hyt₀ with ⟨y', hy', hyy'⟩
          have heq : y' = y := Subtype.ext hyy'
          exact heq ▸ hy'
        exact ht'_acyc (qG'.induce (t' : Set ↑S) hyt') (Walk.isCycle_induce.mpr hqG')
    exact ht_card ▸ card_le_largestInducedForestSize G ht_acyc
  change pathCoverNumber G' + G'.largestInducedBipartiteSubgraphSize + 1 ≤
    2 * G'.largestInducedForestSize at ih
  omega

/-! ### Solved General Graph Classes for WOWII Conjecture 40 -/

/--
**Theorem 2.1 (`pathCoverNumber_le_one`)**:
WOWII Conjecture 40 holds unconditionally for every nontrivial connected graph with path cover
number at most `1` (i.e., every traceable graph admitting a Hamiltonian path).
-/
theorem conjecture40.variants.pathCoverNumber_le_one
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α)
    (hp : pathCoverNumber G ≤ 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  have hb := b_add_two_le_two_mul_largestInducedForestSize G h_conn h_nontrivial
  apply conjecture40_of_nat_bound G
  omega

/-- WOWII Conjecture 40 holds for every nontrivial Hamiltonian graph. -/
theorem conjecture40.variants.isHamiltonian
    (h_ham : G.IsHamiltonian) (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp h_nontrivial
  obtain ⟨v₀⟩ := h_ham.nonempty
  obtain ⟨c, hc⟩ := h_ham.exists_isHamiltonianCycle v₀
  exact conjecture40.variants.pathCoverNumber_le_one G h_ham.connected h_nontrivial
    (pathCoverNumber_le_one_of_isHamiltonian G hc.isHamiltonian_tail)

/-- WOWII Conjecture 40 holds unconditionally for all complete graphs $K_n$ ($n \ge 2$). -/
theorem conjecture40.variants.completeGraph (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber (⊤ : SimpleGraph α) : ℝ) + b (⊤ : SimpleGraph α) + 1) / 2)⌉ ≤
      (⊤ : SimpleGraph α).largestInducedForestSize := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp h_nontrivial
  by_cases h2 : Fintype.card α = 2
  · obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp h_nontrivial
    have hadj : (⊤ : SimpleGraph α).Adj u v := huv
    let p : (⊤ : SimpleGraph α).Walk u v := Walk.cons hadj Walk.nil
    have hp_path : p.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [huv])
    have hp_ham : p.IsHamiltonian := by
      rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
      exact ⟨hp_path, by simp [p, h2]⟩
    exact conjecture40.variants.pathCoverNumber_le_one (⊤ : SimpleGraph α) connected_top
      h_nontrivial (pathCoverNumber_le_one_of_isHamiltonian (⊤ : SimpleGraph α) hp_ham)
  · have h3 : 3 ≤ Fintype.card α := by omega
    exact conjecture40.variants.isHamiltonian (⊤ : SimpleGraph α) (isHamiltonian_top h3)
      h_nontrivial

/--
**Theorem 2.2 (`isTree`)**:
WOWII Conjecture 40 holds unconditionally for all nontrivial finite trees.
-/
theorem conjecture40.variants.isTree
    (hT : G.IsTree) (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  -- 1. `n ≤ f(G)` since the entire tree is acyclic
  have hf : Fintype.card α ≤ G.largestInducedForestSize := by
    simpa using card_le_largestInducedForestSize G (hT.isAcyclic.induce (Finset.univ : Finset α))
  -- 2. `b_nat G ≤ n`
  have hb : G.largestInducedBipartiteSubgraphSize ≤ Fintype.card α :=
    largestInducedBipartiteSubgraphSize_le_card G
  -- 3. `pathCoverNumber G ≤ n - 1` by pairing one adjacent edge `{u, v}` with `n - 2` singletons
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected_nontrivial G hT.connected h_nontrivial
  let pair : Finset α := {u, v}
  let rest : Finset (Finset α) := (Finset.univ \ pair).image fun x ↦ ({x} : Finset α)
  let P : Finset (Finset α) := insert pair rest
  have hP_cov : IsPathCover G P := by
    refine ⟨?_, ?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hne
      rcases Finset.mem_insert.mp hs₁ with rfl | hs₁
      · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂
        · exact (hne rfl).elim
        · rcases Finset.mem_image.mp hs₂ with ⟨x, hx, rfl⟩
          exact Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hx).2
      · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂
        · rcases Finset.mem_image.mp hs₁ with ⟨x, hx, rfl⟩
          exact Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hx).2
        · rcases Finset.mem_image.mp hs₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hs₂ with ⟨x₂, _, rfl⟩
          exact Finset.disjoint_singleton.mpr fun h ↦ hne (h ▸ rfl)
    · intro x hx
      by_cases hxp : x ∈ pair
      · exact Finset.mem_biUnion.mpr ⟨pair, Finset.mem_insert_self _ _, hxp⟩
      · refine Finset.mem_biUnion.mpr ⟨{x}, ?_, Finset.mem_singleton_self x⟩
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxp⟩, rfl⟩)
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨u, v, Walk.cons huv Walk.nil,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]), by simp [pair]⟩
      · rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
        exact ⟨x, x, Walk.nil, Walk.IsPath.nil, by simp⟩
  have hpair_card : pair.card = 2 := Finset.card_pair huv.ne
  have hP_card : P.card ≤ Fintype.card α - 1 := by
    have hrest : rest.card ≤ (Finset.univ \ pair).card := Finset.card_image_le
    have hsdiff : (Finset.univ \ pair).card = Fintype.card α - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ pair), Finset.card_univ, hpair_card]
    have hins : P.card ≤ rest.card + 1 := Finset.card_insert_le _ _
    omega
  have hp : pathCoverNumber G ≤ Fintype.card α - 1 :=
    (pathCoverNumber_le_of_isPathCover G hP_cov).trans hP_card
  apply conjecture40_of_nat_bound G
  omega

/-- Every connected 2-regular finite graph on at least 3 vertices admits a Hamiltonian path,
hence has `pathCoverNumber G ≤ 1`. -/
lemma pathCoverNumber_le_one_of_connected_two_regular [DecidableRel G.Adj]
    (h_conn : G.Connected) (h3 : 3 ≤ Fintype.card α) (hreg : ∀ v : α, G.degree v = 2) :
    pathCoverNumber G ≤ 1 := by
  have : Nonempty α := h_conn.nonempty
  obtain ⟨u, w, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  -- `p` has positive length since `G` has an edge
  have hp_pos : 1 ≤ p.length := by
    obtain ⟨x, y, hxy⟩ := exists_adj_of_connected_nontrivial G h_conn (by omega)
    simpa using hmax x y (Walk.cons hxy Walk.nil)
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]))
  have hp_not_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  -- Every neighbor of `u` lies in `p.support` by maximality of `p`
  have hnb_mem : ∀ z : α, G.Adj u z → z ∈ p.support := by
    intro z huz
    by_contra hz
    have hlt := hmax z w (Walk.cons huz.symm p) (hp.cons hz)
    simp only [Walk.length_cons] at hlt
    omega
  -- `u` has degree 2, so pick the neighbor `z ≠ p.snd` of `u`
  have hsnd_nb : p.snd ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u p.snd).mpr (p.adj_snd hp_not_nil)
  have herase_pos : 0 < ((G.neighborFinset u).erase p.snd).card := by
    rw [Finset.card_erase_of_mem hsnd_nb, G.card_neighborFinset_eq_degree, hreg u]
    omega
  obtain ⟨z, hz_erase⟩ := Finset.card_pos.mp herase_pos
  have hz_ne_snd : z ≠ p.snd := (Finset.mem_erase.mp hz_erase).1
  have huz : G.Adj u z := (G.mem_neighborFinset u z).mp (Finset.mem_erase.mp hz_erase).2
  have hz_supp : z ∈ p.support := hnb_mem z huz
  -- Take initial prefix `p₀ := p.takeUntil z` and close it with `z - u` into a cycle `c`
  let p₀ : G.Walk u z := p.takeUntil z hz_supp
  have hp₀ : p₀.IsPath := hp.takeUntil hz_supp
  have hp₀_not_nil : ¬ p₀.Nil := Walk.not_nil_of_ne huz.ne
  have hp₀_snd : p₀.snd = p.snd :=
    p.getVert_takeUntil hz_supp (Walk.not_nil_iff_lt_length.mp hp₀_not_nil)
  have hp₀_len_ne_one : p₀.length ≠ 1 := by
    intro hlen1
    have hzend : z = p₀.snd := by
      have hgv := p₀.getVert_length
      rw [hlen1] at hgv
      exact hgv.symm
    exact hz_ne_snd (hzend.trans hp₀_snd)
  have hc : (Walk.cons huz.symm p₀).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp₀, fun he ↦ hp₀_len_ne_one ?_⟩
    rw [Sym2.eq_swap] at he
    exact hp₀.length_eq_one_of_mem_edges he
  -- In a 2-regular graph, the support `C` of cycle `c` is closed under adjacency
  let c : G.Walk z z := Walk.cons huz.symm p₀
  let C : Finset α := c.support.toFinset
  have hC_closed : ∀ x ∈ C, ∀ y : α, G.Adj x y → y ∈ C := by
    intro x hxC y hxy
    have hxc : x ∈ c.support := List.mem_toFinset.mp hxC
    let cx : G.Walk x x := c.rotate x hxc
    have hcx : cx.IsCycle := hc.rotate hxc
    let pair_x : Finset α := {cx.snd, cx.penultimate}
    have hpair_sub_nb : pair_x ⊆ G.neighborFinset x := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (G.mem_neighborFinset x cx.snd).mpr (cx.adj_snd hcx.not_nil)
      · rw [Finset.mem_singleton.mp hw]
        exact (G.mem_neighborFinset x cx.penultimate).mpr (cx.adj_penultimate hcx.not_nil).symm
    have hpair_eq_nb : pair_x = G.neighborFinset x := by
      apply Finset.eq_of_subset_of_card_le hpair_sub_nb
      rw [G.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hcx.snd_ne_penultimate]
    have hy_pair : y ∈ pair_x := hpair_eq_nb ▸ (G.mem_neighborFinset x y).mpr hxy
    have hw_in_C : ∀ w ∈ pair_x, w ∈ C := by
      intro w hw
      have hwc : w ∈ cx.support := by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact cx.getVert_mem_support 1
        · rw [Finset.mem_singleton.mp hw]
          exact cx.getVert_mem_support (cx.length - 1)
      exact List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c x hxc).mp hwc)
    exact hw_in_C y hy_pair
  -- By connectedness, `C` contains every vertex, so `p₀` is Hamiltonian
  have hzC : z ∈ C := List.mem_toFinset.mpr c.start_mem_support
  have hreach : ∀ {a b : α}, G.Walk a b → a ∈ C → b ∈ C := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hC_closed _ ha _ hadj)
  have hall_C : ∀ y : α, y ∈ C := fun y ↦ hreach (h_conn z y).some hzC
  have hp₀_ham : p₀.IsHamiltonian := by
    refine hp₀.isHamiltonian_of_mem fun y ↦ ?_
    have hyc : y ∈ c.support := List.mem_toFinset.mp (hall_C y)
    rcases List.mem_cons.mp hyc with rfl | hyp₀
    · exact p₀.end_mem_support
    · exact hyp₀
  exact pathCoverNumber_le_one_of_isHamiltonian G hp₀_ham

end General

/-! ### Theorem 2.3: All Trees and Unicyclic Graphs (`|E(G)| ≤ |V(G)|`) -/

private lemma nat_conjecture40_of_edgeFinset_le_card_aux :
    ∀ n : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      Fintype.card α = n → G.Connected → 1 < n → G.edgeFinset.card ≤ n →
      pathCoverNumber G + G.largestInducedBipartiteSubgraphSize + 1 ≤
        2 * G.largestInducedForestSize := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α _ _ G _ hcard h_conn h_nontrivial hm
    by_cases hn2 : n = 2
    · -- Base `n = 2`: single edge is a Hamiltonian path
      obtain ⟨u, v, huv⟩ := exists_adj_of_connected_nontrivial G h_conn (hcard ▸ h_nontrivial)
      let p : G.Walk u v := Walk.cons huv Walk.nil
      have hp_path : p.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])
      have hp_ham : p.IsHamiltonian := by
        rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
        exact ⟨hp_path, by simp [p, hcard, hn2]⟩
      have hp1 : pathCoverNumber G ≤ 1 := pathCoverNumber_le_one_of_isHamiltonian G hp_ham
      have hb := b_add_two_le_two_mul_largestInducedForestSize G h_conn (hcard ▸ h_nontrivial)
      omega
    · have hn3 : 3 ≤ n := by omega
      by_cases hleaf : ∃ v : α, G.degree v = 1
      · -- Branch A: peel a leaf `v` of degree 1
        rcases hleaf with ⟨v, hv⟩
        classical
        let S : Set α := {v}ᶜ
        let G' : SimpleGraph ↑S := G.induce S
        have hS_card : Fintype.card ↑S = n - 1 := by
          rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp [S]),
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hG'_conn : G'.Connected := h_conn.induce_compl_singleton_of_degree_eq_one hv
        -- `G'` loses at least the incident edge of `v`, so `G'.edgeFinset.card ≤ n - 1`
        obtain ⟨u₀, hvu₀, _⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv
        have hm' : G'.edgeFinset.card ≤ n - 1 := by
          let φ : Sym2 ↑S → Sym2 α := Sym2.map Subtype.val
          have hφ_inj : Function.Injective φ := Sym2.map.injective Subtype.val_injective
          let E_img : Finset (Sym2 α) := G'.edgeFinset.image φ
          have hv_not_mem : s(v, u₀) ∉ E_img := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨e', _, he'⟩
            induction e' using Sym2.ind with
            | _ x y =>
              have hv_in : v ∈ (φ s(x, y) : Sym2 α) := by simp [he']
              rcases Sym2.mem_iff.mp hv_in with hvx | hvy
              · exact x.2 hvx.symm
              · exact y.2 hvy.symm
          have hsub : insert s(v, u₀) E_img ⊆ G.edgeFinset := by
            intro e he
            rcases Finset.mem_insert.mp he with rfl | he
            · exact G.mem_edgeFinset.mpr hvu₀
            · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
              induction e' using Sym2.ind with
              | _ x y =>
                have hadj' : G'.Adj x y := G'.mem_edgeFinset.mp he'
                exact G.mem_edgeFinset.mpr hadj'
          have hcard_ins : G'.edgeFinset.card + 1 ≤ G.edgeFinset.card := by
            have hle_sub := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hv_not_mem,
              Finset.card_image_of_injective _ hφ_inj] at hle_sub
            exact hle_sub
          omega
        have h_ih := ih (n - 1) (by omega) G' hS_card hG'_conn (by omega) hm'
        exact nat_conjecture40_of_degree_eq_one G hv h_ih
      · -- Branch B: minimum degree ≥ 2, so `|E| ≤ n` forces `G` to be 2-regular (a single cycle)
        push Not at hleaf
        have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (hcard ▸ h_nontrivial)
        have hdeg_ge2 : ∀ v : α, 2 ≤ G.degree v := by
          intro v
          obtain ⟨u, huv⟩ := exists_ne v
          obtain ⟨p⟩ := h_conn v u
          have hadj : G.Adj v p.snd := p.adj_snd (Walk.not_nil_of_ne huv.symm)
          have hpos : 1 ≤ G.degree v := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨p.snd, (G.mem_neighborFinset v p.snd).mpr hadj⟩
          have hne1 := hleaf v
          omega
        have hsum_le : ∑ v : α, G.degree v ≤ ∑ _v : α, 2 := by
          have hshake := G.sum_degrees_eq_twice_card_edges
          have hconst : (∑ _v : α, 2) = 2 * n := by
            simp [Finset.sum_const, hcard, mul_comm]
          omega
        have hsum_ge : ∑ _v : α, 2 ≤ ∑ v : α, G.degree v :=
          Finset.sum_le_sum fun v _ ↦ hdeg_ge2 v
        have hreg : ∀ v : α, G.degree v = 2 := by
          intro v
          exact ((Finset.sum_eq_sum_iff_of_le fun x _ ↦ hdeg_ge2 x).mp
            (le_antisymm hsum_ge hsum_le) v (Finset.mem_univ v)).symm
        have hp1 : pathCoverNumber G ≤ 1 :=
          pathCoverNumber_le_one_of_connected_two_regular G h_conn (hcard ▸ hn3) hreg
        have hb := b_add_two_le_two_mul_largestInducedForestSize G h_conn (hcard ▸ h_nontrivial)
        omega

section Variants

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)

/--
**Theorem 2.3 (`unicyclic`)**:
WOWII Conjecture 40 holds unconditionally for every nontrivial connected graph with at most
`|V(G)|` edges (covering all trees and all connected unicyclic graphs).
-/
theorem conjecture40.variants.unicyclic [DecidableRel G.Adj]
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α)
    (hm : G.edgeFinset.card ≤ Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize :=
  conjecture40_of_nat_bound G
    (nat_conjecture40_of_edgeFinset_le_card_aux (Fintype.card α) G rfl h_conn h_nontrivial hm)

/-- WOWII Conjecture 40 holds unconditionally for all cycle graphs $C_n$ ($n \ge 2$). -/
theorem conjecture40.variants.cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    ⌈(((pathCoverNumber (SimpleGraph.cycleGraph n) : ℝ) + b (SimpleGraph.cycleGraph n) + 1) / 2)⌉ ≤
      (SimpleGraph.cycleGraph n).largestInducedForestSize := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [cycleGraph_two_eq_top]
    exact conjecture40.variants.completeGraph (by simp)
  · have hn3 : 3 ≤ n := by omega
    exact conjecture40.variants.isHamiltonian (SimpleGraph.cycleGraph n)
      (isHamiltonian_cycleGraph hn3) (by simp; omega)

/-! ### Theorem 2.4: Independent-Set Regime, Bounded-Path-Cover Bipartite Graphs, & $K_{m, n}$ -/

/--
**Theorem 2.4A (`of_indep_bound`)**:
For any nontrivial connected graph `G` and any independent set `I` of `G`, if
`pathCoverNumber G + b_nat G ≤ 2 * |I| + 1`, then WOWII Conjecture 40 holds unconditionally.
-/
theorem conjecture40.variants.of_indep_bound
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α)
    (I : Finset α) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hbound : pathCoverNumber G + G.largestInducedBipartiteSubgraphSize ≤ 2 * I.card + 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected_nontrivial G h_conn h_nontrivial
  have hex_out : ∃ a₀ : α, a₀ ∉ I := by
    by_cases hu : u ∈ I
    · exact ⟨v, fun hv ↦ hI u hu v hv huv⟩
    · exact ⟨u, hu⟩
  rcases hex_out with ⟨a₀, ha₀⟩
  have hf : I.card + 1 ≤ G.largestInducedForestSize := by
    have hcard : (insert a₀ I).card = I.card + 1 := Finset.card_insert_of_notMem ha₀
    exact hcard ▸ card_le_largestInducedForestSize G (isAcyclic_induce_insert_of_indep G a₀ hI)
  apply conjecture40_of_nat_bound G
  omega

/--
**Theorem 2.4B (`bipartite_of_pathCover_le_diff`)**:
For any nontrivial connected bipartite graph with bipartition `A ∪ B = univ`, `Disjoint A B`,
`|A| ≤ |B|`, and `pathCoverNumber G ≤ |B| - |A| + 1`, WOWII Conjecture 40 holds unconditionally.
-/
theorem conjecture40.variants.bipartite_of_pathCover_le_diff
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α)
    (A B : Finset α) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hbip : G.IsBipartiteWith (A : Set α) (B : Set α))
    (hle : A.card ≤ B.card) (hp : pathCoverNumber G ≤ B.card - A.card + 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  have hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv huv
    rcases hbip.mem_of_adj huv with ⟨huA, _⟩ | ⟨_, hvA⟩
    · exact Finset.disjoint_left.mp hdisj huA hu
    · exact Finset.disjoint_left.mp hdisj hvA hv
  have hb_le : G.largestInducedBipartiteSubgraphSize ≤ A.card + B.card := by
    have hcard_univ : Fintype.card α = A.card + B.card := by
      rw [← Finset.card_univ, ← hcov, Finset.card_union_of_disjoint hdisj]
    exact hcard_univ ▸ largestInducedBipartiteSubgraphSize_le_card G
  exact conjecture40.variants.of_indep_bound G h_conn h_nontrivial B hB_indep (by omega)

omit [Fintype α] in
/-- In any graph with disjoint `A, B` (`1 ≤ |A| ≤ |B|`) and all cross-edges between `A` and `B`,
there is a simple path ending in `B` that covers `A ∪ B₀` for some `B₀ ⊆ B` with `|B₀| = |A|`. -/
lemma exists_alternating_path_of_completeBetween :
    ∀ m : ℕ, 1 ≤ m → ∀ (A B : Finset α),
      A.card = m → Disjoint A B → A.card ≤ B.card → (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) →
      ∃ (u v : α) (B₀ : Finset α) (p : G.Walk u v),
        p.IsPath ∧ v ∈ B ∧ B₀ ⊆ B ∧ B₀.card = A.card ∧ p.support.toFinset = A ∪ B₀ := by
  intro m hm
  induction m with
  | zero => omega
  | succ m₀ ih =>
    intro A B hAm hdisj hle hadj
    by_cases hm₀ : m₀ = 0
    · subst hm₀
      obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hAm
      have hB_pos : 0 < B.card := by simp only [Finset.card_singleton] at hle; omega
      obtain ⟨b₀, hb₀B⟩ := Finset.card_pos.mp hB_pos
      have hab : G.Adj a₀ b₀ := hadj a₀ (Finset.mem_singleton_self a₀) b₀ hb₀B
      refine ⟨a₀, b₀, {b₀}, Walk.cons hab Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), hb₀B,
        Finset.singleton_subset_iff.mpr hb₀B, by simp, ?_⟩
      ext x
      simp
    · have hm₀_ge1 : 1 ≤ m₀ := by omega
      have hA_pos : 0 < A.card := by omega
      obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.mp hA_pos
      let A' : Finset α := A.erase a₀
      have hA'_sub : A' ⊆ A := Finset.erase_subset a₀ A
      have hA'_card : A'.card = m₀ := by
        rw [Finset.card_erase_of_mem ha₀A, hAm]
        rfl
      have hdisj' : Disjoint A' B := Disjoint.mono_left hA'_sub hdisj
      have hadj' : ∀ a ∈ A', ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ hadj a (hA'_sub ha) b hb
      obtain ⟨u, v, B₀', p, hp, hvB, hB₀'_sub, hB₀'_card, hsupp⟩ :=
        ih hm₀_ge1 A' B hA'_card hdisj' (by omega) hadj'
      have hdiff_pos : 0 < (B \ B₀').card := by
        rw [Finset.card_sdiff_of_subset hB₀'_sub]
        omega
      obtain ⟨b₀, hb₀_diff⟩ := Finset.card_pos.mp hdiff_pos
      have hb₀B : b₀ ∈ B := (Finset.mem_sdiff.mp hb₀_diff).1
      have hb₀_not_B₀' : b₀ ∉ B₀' := (Finset.mem_sdiff.mp hb₀_diff).2
      have ha₀_not_supp : a₀ ∉ p.support := by
        intro hmem
        have hmem' : a₀ ∈ A' ∪ B₀' := hsupp ▸ List.mem_toFinset.mpr hmem
        rcases Finset.mem_union.mp hmem' with ha₀A' | ha₀B₀'
        · exact Finset.notMem_erase a₀ A ha₀A'
        · exact Finset.disjoint_left.mp hdisj ha₀A (hB₀'_sub ha₀B₀')
      have hva₀ : G.Adj v a₀ := (hadj a₀ ha₀A v hvB).symm
      have hp₁ : (p.concat hva₀).IsPath := hp.concat ha₀_not_supp hva₀
      have hb₀_not_supp₁ : b₀ ∉ (p.concat hva₀).support := by
        intro hmem
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | hba
        · have hmem' : b₀ ∈ A' ∪ B₀' := hsupp ▸ List.mem_toFinset.mpr hmem
          rcases Finset.mem_union.mp hmem' with hb₀A' | hb₀B₀'
          · exact Finset.disjoint_left.mp hdisj' hb₀A' hb₀B
          · exact hb₀_not_B₀' hb₀B₀'
        · exact Finset.disjoint_left.mp hdisj (hba ▸ ha₀A) hb₀B
      have ha₀b₀ : G.Adj a₀ b₀ := hadj a₀ ha₀A b₀ hb₀B
      have hp₂ : ((p.concat hva₀).concat ha₀b₀).IsPath := hp₁.concat hb₀_not_supp₁ ha₀b₀
      refine ⟨u, b₀, insert b₀ B₀', (p.concat hva₀).concat ha₀b₀, hp₂, hb₀B,
        Finset.insert_subset_iff.mpr ⟨hb₀B, hB₀'_sub⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hb₀_not_B₀', hB₀'_card, hA'_card, hAm]
      · have hA_eq : insert a₀ A' = A := Finset.insert_erase ha₀A
        ext x
        simp only [Walk.support_concat, List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, hsupp, ← hA_eq, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        tauto

/-- Any graph on bipartition `A ∪ B = univ` (`Disjoint A B`, `1 ≤ |A| ≤ |B|`) containing all
cross-edges between `A` and `B` has `pathCoverNumber G ≤ |B| - |A| + 1`. -/
lemma pathCoverNumber_le_diff_of_completeBetween
    (A B : Finset α) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hA_pos : 1 ≤ A.card) (hle : A.card ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    pathCoverNumber G ≤ B.card - A.card + 1 := by
  obtain ⟨u, v, B₀, p, hp, _, hB₀_sub, hB₀_card, hsupp⟩ :=
    exists_alternating_path_of_completeBetween G A.card hA_pos A B rfl hdisj hle hadj
  let S₀ : Finset α := A ∪ B₀
  let rem : Finset α := B \ B₀
  let P : Finset (Finset α) := insert S₀ (rem.image fun x ↦ ({x} : Finset α))
  have hdisj_S₀_rem : Disjoint S₀ rem := by
    refine Finset.disjoint_left.mpr fun x hxS hxrem ↦ ?_
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hxrem).1
    have hxnotB₀ : x ∉ B₀ := (Finset.mem_sdiff.mp hxrem).2
    rcases Finset.mem_union.mp hxS with hxA | hxB₀
    · exact Finset.disjoint_left.mp hdisj hxA hxB
    · exact hxnotB₀ hxB₀
  have hP_cov : IsPathCover G P := by
    refine ⟨?_, ?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hne
      rcases Finset.mem_insert.mp hs₁ with rfl | hs₁
      · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂
        · exact (hne rfl).elim
        · rcases Finset.mem_image.mp hs₂ with ⟨x, hx, rfl⟩
          exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj_S₀_rem hx)
      · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂
        · rcases Finset.mem_image.mp hs₁ with ⟨x, hx, rfl⟩
          exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisj_S₀_rem hx)
        · rcases Finset.mem_image.mp hs₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hs₂ with ⟨x₂, _, rfl⟩
          exact Finset.disjoint_singleton.mpr fun h ↦ hne (h ▸ rfl)
    · intro x hx
      have hxAB : x ∈ A ∪ B := hcov.symm ▸ hx
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact Finset.mem_biUnion.mpr
          ⟨S₀, Finset.mem_insert_self _ _, Finset.mem_union_left _ hxA⟩
      · by_cases hxB₀ : x ∈ B₀
        · exact Finset.mem_biUnion.mpr
            ⟨S₀, Finset.mem_insert_self _ _, Finset.mem_union_right _ hxB₀⟩
        · refine Finset.mem_biUnion.mpr ⟨{x}, ?_, Finset.mem_singleton_self x⟩
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxB₀⟩, rfl⟩)
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨u, v, p, hp, hsupp.symm⟩
      · rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
        exact ⟨x, x, Walk.nil, Walk.IsPath.nil, by simp⟩
  have hP_card : P.card ≤ B.card - A.card + 1 := by
    have hrem_card : rem.card = B.card - A.card := by
      rw [Finset.card_sdiff_of_subset hB₀_sub, hB₀_card]
    have himg : (rem.image fun x ↦ ({x} : Finset α)).card ≤ rem.card := Finset.card_image_le
    have hins : P.card ≤ (rem.image fun x ↦ ({x} : Finset α)).card + 1 := Finset.card_insert_le _ _
    omega
  exact (pathCoverNumber_le_of_isPathCover G hP_cov).trans hP_card

/--
**Corollary 2.4C (`completeBipartite`)**:
WOWII Conjecture 40 holds unconditionally for ALL complete bipartite graphs $K_{m, n}$
(`completeBipartiteGraph W₁ W₂` for any nonempty finite types `W₁, W₂`).
-/
theorem conjecture40.variants.completeBipartite
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    [Nonempty W₁] [Nonempty W₂] :
    ⌈(((pathCoverNumber (completeBipartiteGraph W₁ W₂) : ℝ) +
        b (completeBipartiteGraph W₁ W₂) + 1) / 2)⌉ ≤
      (completeBipartiteGraph W₁ W₂).largestInducedForestSize := by
  let K := completeBipartiteGraph W₁ W₂
  obtain ⟨w₁⟩ := ‹Nonempty W₁›
  obtain ⟨w₂⟩ := ‹Nonempty W₂›
  have h_nontrivial : 1 < Fintype.card (W₁ ⊕ W₂) := by
    have h1 : 1 ≤ Fintype.card W₁ := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card W₂ := Fintype.card_pos
    rw [Fintype.card_sum]
    omega
  have h_conn : K.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hreach_inl : ∀ z : W₁ ⊕ W₂, K.Reachable (Sum.inl w₁) z := by
      rintro (a | b)
      · have h1 : K.Adj (Sum.inl w₁) (Sum.inr w₂) := Or.inl ⟨rfl, rfl⟩
        have h2 : K.Adj (Sum.inr w₂) (Sum.inl a) := Or.inr ⟨rfl, rfl⟩
        exact h1.reachable.trans h2.reachable
      · have h1 : K.Adj (Sum.inl w₁) (Sum.inr b) := Or.inl ⟨rfl, rfl⟩
        exact h1.reachable
    exact (hreach_inl x).symm.trans (hreach_inl y)
  let L : Finset (W₁ ⊕ W₂) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let R : Finset (W₁ ⊕ W₂) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun x hxL hxR ↦ ?_
    rcases Finset.mem_map.mp hxL with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hxR with ⟨b, _, h⟩
    exact Sum.inr_ne_inl h
  have hcov : L ∪ R = Finset.univ := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, iff_true]
    rcases x with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hL_card : L.card = Fintype.card W₁ := by simp [L]
  have hR_card : R.card = Fintype.card W₂ := by simp [R]
  have hbip : K.IsBipartiteWith (L : Set (W₁ ⊕ W₂)) (R : Set (W₁ ⊕ W₂)) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj, fun u v huv ↦ ?_⟩
    rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
    · simp [K] at huv
    · exact Or.inl ⟨Finset.mem_map.mpr ⟨a₁, Finset.mem_univ _, rfl⟩,
        Finset.mem_map.mpr ⟨b₂, Finset.mem_univ _, rfl⟩⟩
    · exact Or.inr ⟨Finset.mem_map.mpr ⟨b₁, Finset.mem_univ _, rfl⟩,
        Finset.mem_map.mpr ⟨a₂, Finset.mem_univ _, rfl⟩⟩
    · simp [K] at huv
  have hadj_LR : ∀ u ∈ L, ∀ v ∈ R, K.Adj u v := by
    intro u hu v hv
    rcases Finset.mem_map.mp hu with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨b, _, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
  by_cases hle : L.card ≤ R.card
  · have hL_pos : 1 ≤ L.card := hL_card ▸ Fintype.card_pos
    have hp := pathCoverNumber_le_diff_of_completeBetween K L R hdisj hcov hL_pos hle hadj_LR
    exact conjecture40.variants.bipartite_of_pathCover_le_diff K h_conn h_nontrivial L R
      hdisj hcov hbip hle hp
  · have hle' : R.card ≤ L.card := by omega
    have hR_pos : 1 ≤ R.card := hR_card ▸ Fintype.card_pos
    have hcov' : R ∪ L = Finset.univ := Finset.union_comm L R ▸ hcov
    have hadj_RL : ∀ u ∈ R, ∀ v ∈ L, K.Adj u v := fun u hu v hv ↦ (hadj_LR v hv u hu).symm
    have hp := pathCoverNumber_le_diff_of_completeBetween K R L hdisj.symm hcov' hR_pos hle' hadj_RL
    exact conjecture40.variants.bipartite_of_pathCover_le_diff K h_conn h_nontrivial R L
      hdisj.symm hcov' hbip.symm hle' hp

end Variants

end WrittenOnTheWallII.GraphConjecture40
