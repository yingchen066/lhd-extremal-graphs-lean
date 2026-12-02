/-
Copyright 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2025-2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exact Definitions Aligned with `google-deepmind/formal-conjectures`

This module reproduces the exact graph-invariant definitions from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/` (`VertexDistance.lean`,
`Independence.lean`, `Degrees.lean`, `SizeRamsey.lean`) so that every theorem in
`LHDExtremalGraphs` is definitionally and structurally aligned with
`google-deepmind/formal-conjectures`.
-/

@[expose] public section

namespace SimpleGraph

open scoped Classical BigOperators
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: the number of vertices of a largest induced path of `G`. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- An explicit induced path witnesses a lower bound for `path`. -/
theorem length_le_path_of_isInducedPath (G : SimpleGraph α) (l : List α)
    (hl : G.isInducedPath l) : l.length ≤ path G := by
  unfold path
  let inducedPaths := Finset.univ.filter (fun s : Finset α ↦
    ∃ vertices : List α, vertices.toFinset = s ∧ G.isInducedPath vertices)
  have hmem : l.toFinset ∈ inducedPaths := by
    simp [inducedPaths]
    exact ⟨l, rfl, hl⟩
  have hcard : l.toFinset.card ∈ inducedPaths.image Finset.card :=
    Finset.mem_image.mpr ⟨l.toFinset, hmem, rfl⟩
  change l.length ≤ (inducedPaths.image Finset.card).max.getD 0
  rw [← List.toFinset_card_of_nodup hl.1]
  have hle := Finset.le_max hcard
  cases hmaximum : (inducedPaths.image Finset.card).max with
  | bot => simp [hmaximum] at hle
  | coe maximum =>
      rw [hmaximum] at hle
      have hleNat : l.toFinset.card ≤ maximum := WithBot.coe_le_coe.mp hle
      simpa [hmaximum, Option.getD] using hleNat

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The same quantity as a real number. -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average of `indepNeighbors` over all vertices. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation for the average independence number of the neighborhoods (`l G`). -/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

/-- `distEven G v` counts the vertices at even distance from `v` in `G`. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- The second-smallest degree of `G`'s degree sequence (`σ(G)` in WOWII). -/
noncomputable def secondSmallestDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

/-- The size Ramsey number `r̂(G, H)`: minimum number of edges in a host graph `F` such that
every 2-edge-coloring `R ≤ F` contains a copy of `G` in `R` or a copy of `H` in `F \ R`. -/
noncomputable def sizeRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { m | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    F.edgeSet.ncard = m ∧
    ∀ (R : SimpleGraph (Fin n)), R ≤ F →
      G.IsContained R ∨ H.IsContained (F \ R) }

end SimpleGraph
