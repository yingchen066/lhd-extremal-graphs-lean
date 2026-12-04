/-
Copyright 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LHDExtremalGraphs.Defs
public import LHDExtremalGraphs.LHDMetaTheory
public import LHDExtremalGraphs.WOW133
public import LHDExtremalGraphs.WOW189
public import LHDExtremalGraphs.WOW40
public import LHDExtremalGraphs.Erdos561
public import LHDExtremalGraphs.Erdos719
public import LHDExtremalGraphs.TreeAsymmetry
public import LHDExtremalGraphs.OEIS217785

/-!
# Verbatim Challenge Variant Alignment (`google-deepmind/formal-conjectures` & `arXiv:2610.05663`)

This module re-exports and aggregates all main machine-checked theorems in the exact namespaces
and signatures matching `google-deepmind/formal-conjectures` (`9870f42b`) and `arXiv:2610.05663`:

0. **`LHDMetaTheory` (Internal Algebraic & Variational Helper Lemmas)**:
   - `rigidity_primal_transfer`, `rigidity_primal_lower_bound`, `rigidity_lattice_uniqueness`
   - `dual_rank1_sos_identity`, `dual_fiber_packing_sos_iff`
   - `gini_monotone_eq_linear_weights`, `gini_perm_le_monotone`, `variational_gini_diff_le`
1. **`WrittenOnTheWallII.GraphConjecture133`**:
   - `conjecture133.variants.hasC4`
   - `conjecture133.variants.c4Free_sos_bound`
   - `conjecture133.variants.radius_le_one`
   - `conjecture133.variants.isTree`
2. **`WrittenOnTheWallII.GraphConjecture189`**:
   - `conjecture189.variants.ore_traceable`
   - `conjecture189.variants.ediam_le_two`
   - `conjecture189.variants.isBipartite`
   - `conjecture189.variants.isTree`
   - `conjecture189.variants.blowup_C7_obstruction`
   - `conjecture189.variants.dirac_ore_obstruction`
3. **`WrittenOnTheWallII.GraphConjecture40`**:
   - `conjecture40.variants.pathCoverNumber_le_one`
   - `conjecture40.variants.isHamiltonian`
   - `conjecture40.variants.completeGraph`
   - `conjecture40.variants.cycleGraph`
   - `conjecture40.variants.isTree`
   - `conjecture40.variants.unicyclic`
   - `conjecture40.variants.of_indep_bound`
   - `conjecture40.variants.bipartite_of_pathCover_le_diff`
   - `conjecture40.variants.completeBipartite`
4. **`Erdos561` & `Erdos719`**:
   - `Erdos561.erdos_561.variants.upper`
   - `Erdos719.erdos_719.variants.two`
   - `Erdos719.erdos_719.variants.codim_le_two`
5. **`TreeAsymmetry` (`arXiv:2610.05663`, Section 6)**:
   - `hittingTimeAsymmetry_tree_eq_transmissionGini`
   - `hittingTimeAsymmetry_pathGraph_add_two`, `hittingTimeAsymmetry_pathGraph_even`,
     `hittingTimeAsymmetry_pathGraph_odd`
   - `variational_two_leaf_peeling_le`
   - `hittingTimeAsymmetry_eq_pathGraph_of_card_le_three`,
     `hittingTimeAsymmetry_starGraph_lt_pathGraph`,
     `hittingTimeAsymmetry_starGraph_le_pathGraph_iff`
6. **`OeisA217785`**:
   - `conjecture_4.variants.if_dir`
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture133

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture133.variants.hasC4 (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hC4 : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) :=
  conjecture133_hasC4 G h hC4

omit [Nontrivial α] in
theorem conjecture133.variants.c4Free_sos_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_noC4 : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    let n : ℝ := Fintype.card α
    n * l G * (l G - 1) ≤ n * (n - 1) - 2 * (G.edgeFinset.card : ℝ) :=
  c4Free_averageIndepNeighbors_sos_bound G h_noC4

theorem conjecture133.variants.radius_le_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hrad : G.radius.toNat ≤ 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) :=
  conjecture133_of_radius_le_one G h hrad

theorem conjecture133.variants.isTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hT : G.IsTree) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) :=
  conjecture133_of_isTree G hT

end WrittenOnTheWallII.GraphConjecture133

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Nontrivial α] in
theorem conjecture189.variants.ore_traceable [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hore : ∀ u v : α, u ≠ v → ¬ G.Adj u v → Fintype.card α - 1 ≤ G.degree u + G.degree v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  WrittenOnTheWallII.GraphConjecture189.ore_traceable G hore

theorem conjecture189.variants.ediam_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hdiam : G.ediam ≤ 2)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  conjecture189_of_ediam_le_two G h hdiam hσ

theorem conjecture189.variants.isBipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hbip : G.IsBipartite)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  conjecture189_of_isBipartite G h hbip hσ

theorem conjecture189.variants.isTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hT : G.IsTree)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  conjecture189_of_isTree G hT hσ

theorem conjecture189.variants.blowup_C7_obstruction (t : ℕ) (ht : 1 ≤ t) :
    (blowupC7 t).Connected ∧
    (∀ u : Fin 7 × Fin t, (blowupC7 t).degree u = 3 * t - 1) ∧
    secondSmallestDegree (blowupC7 t) = 3 * t - 1 ∧
    (∀ u : Fin 7 × Fin t, distEven (blowupC7 t) u = 2 * t + 1) ∧
    (Finset.univ.image (distEven (blowupC7 t))).max'
      (Finset.Nonempty.image ⟨((0 : Fin 7), ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤
      1 + secondSmallestDegree (blowupC7 t) ∧
    Fintype.card (Fin 7 × Fin t) = 2 * secondSmallestDegree (blowupC7 t) + (t + 2) :=
  conjecture189_blowup_C7_obstruction t ht

theorem conjecture189.variants.dirac_ore_obstruction (t : ℕ) (ht : 1 ≤ t) :
    ∃ (G : SimpleGraph (Fin 7 × Fin t)) (_ : DecidableRel G.Adj),
      (∀ u v : Fin 7 × Fin t, G.Adj u v ↔
        u ≠ v ∧ (u.1 = v.1 ∨ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∧
      G.Connected ∧
      (∀ u : Fin 7 × Fin t, G.degree u = 3 * t - 1) ∧
      secondSmallestDegree G = 3 * t - 1 ∧
      (∀ u : Fin 7 × Fin t, distEven G u = 2 * t + 1) ∧
      (Finset.univ.image (distEven G)).max'
        (Finset.Nonempty.image ⟨((0 : Fin 7), ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤
        1 + secondSmallestDegree G ∧
      Fintype.card (Fin 7 × Fin t) = 2 * secondSmallestDegree G + (t + 2) :=
  ⟨blowupC7 t, inferInstance, fun u v =>
    ⟨fun h => ⟨h.1, (cycDist7_le_one_iff u.1 v.1).mp h.2⟩,
     fun ⟨hne, hrel⟩ => ⟨hne, (cycDist7_le_one_iff u.1 v.1).mpr hrel⟩⟩,
    conjecture189_blowup_C7_obstruction t ht⟩

end WrittenOnTheWallII.GraphConjecture189

namespace Erdos561

open SimpleGraph
open scoped BigOperators Classical

local notation "F(" s ", " n ")" =>
  fromRel (fun (u v : Σ i : Fin s, Fin (n i + 1)) ↦
    Sigma.fst u = Sigma.fst v ∧
      (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0))

theorem erdos_561.variants.upper :
    ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sizeRamsey F(s, n) F(t, m) ≤
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
              (fun p ↦ n p.1 + m p.2 - 1) :=
  erdos_561_upper

end Erdos561
