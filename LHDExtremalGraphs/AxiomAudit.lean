/-
Copyright 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LHDExtremalGraphs

/-!
# Axiom Audit for `LHDExtremalGraphs`

Verifies that every exported theorem depends solely on standard Lean 4 logical axioms
(`[propext, Classical.choice, Quot.sound]`):
- `0 sorryAx`
- `0 Lean.ofReduceBool` / `0 Lean.trustCompiler` (`0 native_decide`)
- `0` custom axioms
-/

#print axioms WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.hasC4
#print axioms WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.c4Free_sos_bound
#print axioms WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.radius_le_one
#print axioms WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.isTree

#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.ore_traceable
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.ediam_le_two
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.isBipartite
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.isTree
#print axioms WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.blowup_C7_obstruction

#print axioms Erdos561.erdos_561.variants.upper
