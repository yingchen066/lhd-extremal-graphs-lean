/-
Copyright 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LHDExtremalGraphs
public import Solution

/-!
# Axiom Audit for `LHDExtremalGraphs` and `Solution` (`v2.0.0`)

Verifies that every exported theorem across all 7 pillars (`26` Challenge/Solution theorems +
library variants) depends solely on standard Lean 4 logical axioms
(`[propext, Classical.choice, Quot.sound]`):
- `0 sorryAx`
- `0 Lean.ofReduceBool` / `0 Lean.trustCompiler` (`0 native_decide`)
- `0` custom axioms
-/

@[expose] public section

-- Pillar 0: LHD Meta-Theorems
#print axioms LHDMetaTheory.rigidity_primal_transfer
#print axioms LHDMetaTheory.rigidity_lattice_uniqueness
#print axioms LHDMetaTheory.dual_rank1_sos_identity
#print axioms LHDMetaTheory.dual_fiber_packing_sos_iff
#print axioms LHDMetaTheory.gini_monotone_eq_linear_weights
#print axioms LHDMetaTheory.variational_gini_diff_le

-- Pillar 1: WOWII 133
#print axioms WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.hasC4
#print axioms WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.c4Free_sos_bound
#print axioms WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.radius_le_one
#print axioms WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.isTree

-- Pillar 2: WOWII 189
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.ore_traceable
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.ediam_le_two
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.isBipartite
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.isTree
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.blowup_C7_obstruction
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.dirac_ore_obstruction

-- Pillar 3: WOWII 40
#print axioms WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.pathCoverNumber_le_one
#print axioms WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.isHamiltonian
#print axioms WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.completeGraph
#print axioms WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.cycleGraph
#print axioms WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.isTree
#print axioms WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.unicyclic
#print axioms WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.of_indep_bound
#print axioms WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.bipartite_of_pathCover_le_diff
#print axioms WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.completeBipartite

-- Pillar 4: Erdos 561 & Erdos 719
#print axioms Erdos561.erdos_561.variants.upper
#print axioms Erdos719.quarter_sq_le_cliqueExtremalNumber_two_three
#print axioms Erdos719.erdos_719.variants.two
#print axioms Erdos719.erdos_719.variants.codim_le_two

-- Pillar 5: Tree Hitting-Time Asymmetry (arXiv:2610.05663)
#print axioms TreeAsymmetry.hittingTimeAsymmetry_tree_eq_transmissionGini
#print axioms TreeAsymmetry.hittingTimeAsymmetry_pathGraph_add_two
#print axioms TreeAsymmetry.hittingTimeAsymmetry_pathGraph_even
#print axioms TreeAsymmetry.hittingTimeAsymmetry_pathGraph_odd
#print axioms TreeAsymmetry.variational_two_leaf_peeling_le
#print axioms TreeAsymmetry.hittingTimeAsymmetry_eq_pathGraph_of_card_le_three
#print axioms TreeAsymmetry.hittingTimeAsymmetry_starGraph_lt_pathGraph
#print axioms TreeAsymmetry.hittingTimeAsymmetry_starGraph_le_pathGraph_iff

-- Pillar 6: OEIS A217785 (conjecture_4)
#print axioms OeisA217785.conjecture_4.variants.if_dir

-- All 26 Root Solution Declarations
#print axioms LHDExtremalChallenge.lhd_meta_primal_transfer
#print axioms LHDExtremalChallenge.lhd_meta_dual_fiber_packing_sos_iff
#print axioms LHDExtremalChallenge.lhd_meta_variational_gini_peeling
#print axioms LHDExtremalChallenge.conjecture133_hasC4
#print axioms LHDExtremalChallenge.c4Free_averageIndepNeighbors_sos_bound
#print axioms LHDExtremalChallenge.conjecture133_of_radius_le_one
#print axioms LHDExtremalChallenge.conjecture133_of_isTree
#print axioms LHDExtremalChallenge.ore_traceable
#print axioms LHDExtremalChallenge.conjecture189_of_ediam_le_two
#print axioms LHDExtremalChallenge.conjecture189_of_isBipartite
#print axioms LHDExtremalChallenge.conjecture189_of_isTree
#print axioms LHDExtremalChallenge.conjecture189_dirac_ore_obstruction
#print axioms LHDExtremalChallenge.erdos_561_upper
#print axioms LHDExtremalChallenge.conjecture40_of_pathCoverNumber_le_one
#print axioms LHDExtremalChallenge.conjecture40_of_isHamiltonian
#print axioms LHDExtremalChallenge.conjecture40_of_isTree
#print axioms LHDExtremalChallenge.conjecture40_of_unicyclic
#print axioms LHDExtremalChallenge.conjecture40_of_bipartite_pathCover_le_diff
#print axioms LHDExtremalChallenge.conjecture40_completeBipartite
#print axioms LHDExtremalChallenge.erdos_719_two
#print axioms LHDExtremalChallenge.erdos_719_codim_le_two
#print axioms LHDExtremalChallenge.tree_hittingTimeAsymmetry_eq_transmissionGini
#print axioms LHDExtremalChallenge.pathGraph_hittingTimeAsymmetry_closed_forms
#print axioms LHDExtremalChallenge.tree_variational_two_leaf_peeling_le
#print axioms LHDExtremalChallenge.starGraph_hittingTimeAsymmetry_le_pathGraph_iff
#print axioms LHDExtremalChallenge.oeis_a217785_conjecture_4_if_dir
