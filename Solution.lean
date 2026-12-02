/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2025-2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import LHDExtremalGraphs

/-!
# Verified Solution for `Challenge.lean`

Discharges all ten headline theorems in `Challenge.lean` from `LHDExtremalGraphs` using
exclusively Lean 4's three foundational axioms `[propext, Quot.sound, Classical.choice]`.
-/

@[expose] public section

namespace LHDExtremalChallenge

open Finset
open scoped Classical BigOperators

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Check if a list of vertices forms an induced path in `G`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`). -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length,
    G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: the number of vertices of a largest induced path of `G`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`). -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- Independence number of the neighbourhood of `v`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`). -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- Real-valued neighbourhood independence number
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`). -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average of `indepNeighbors` over all vertices
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`). -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation for the average independence number of vertex neighbourhoods
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`). -/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

/-- Number of vertices at even graph distance from `v` in `G`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`). -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

/-- Sorted nondecreasing degree sequence of `G`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`). -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- Second-smallest degree $\sigma(G)$ of `G`'s degree sequence
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`). -/
noncomputable def secondSmallestDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

/-- Two-color size Ramsey number $\hat{r}(G, H)$
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SizeRamsey`). -/
noncomputable def sizeRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { m | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    F.edgeSet.ncard = m ∧
    ∀ (R : SimpleGraph (Fin n)), R ≤ F →
      G.IsContained R ∨ H.IsContained (F \ R) }

end Definitions

section Bridge

private lemma path_eq {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    path G = SimpleGraph.path G := rfl

private lemma l_eq {α : Type*} [Fintype α] (G : SimpleGraph α) :
    l G = SimpleGraph.l G := rfl

private lemma distEven_eq {α : Type*} [Fintype α] (G : SimpleGraph α) :
    distEven G = SimpleGraph.distEven G := rfl

private lemma secondSmallestDegree_eq {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    secondSmallestDegree G = SimpleGraph.secondSmallestDegree G := rfl

private lemma sizeRamsey_eq {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    sizeRamsey G H = SimpleGraph.sizeRamsey G H := rfl

end Bridge

section MainTheorems

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture133_hasC4 (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hC4 : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  rw [l_eq G, path_eq G]
  exact WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.hasC4 G h hC4

omit [Nontrivial α] in
theorem c4Free_averageIndepNeighbors_sos_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_noC4 : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    let n : ℝ := Fintype.card α
    n * l G * (l G - 1) ≤ n * (n - 1) - 2 * (G.edgeFinset.card : ℝ) := by
  rw [l_eq G]
  exact WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.c4Free_sos_bound G h_noC4

theorem conjecture133_of_radius_le_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hrad : G.radius.toNat ≤ 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  rw [l_eq G, path_eq G]
  exact WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.radius_le_one G h hrad

theorem conjecture133_of_isTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hT : G.IsTree) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  rw [l_eq G, path_eq G]
  exact WrittenOnTheWallII.GraphConjecture133.conjecture133.variants.isTree G hT

omit [Nontrivial α] in
theorem ore_traceable [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hore : ∀ u v : α, u ≠ v → ¬ G.Adj u v → Fintype.card α - 1 ≤ G.degree u + G.degree v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.ore_traceable G hore

theorem conjecture189_of_ediam_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hdiam : G.ediam ≤ 2)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hσ' : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
      1 + SimpleGraph.secondSmallestDegree G := by
    simpa only [distEven_eq G, secondSmallestDegree_eq G] using hσ
  exact WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.ediam_le_two G h hdiam hσ'

theorem conjecture189_of_isBipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hbip : G.IsBipartite)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hσ' : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
      1 + SimpleGraph.secondSmallestDegree G := by
    simpa only [distEven_eq G, secondSmallestDegree_eq G] using hσ
  exact WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.isBipartite G h hbip hσ'

theorem conjecture189_of_isTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hT : G.IsTree)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hσ' : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
      1 + SimpleGraph.secondSmallestDegree G := by
    simpa only [distEven_eq G, secondSmallestDegree_eq G] using hσ
  exact WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.isTree G hT hσ'

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
theorem conjecture189_dirac_ore_obstruction (t : ℕ) (ht : 1 ≤ t) :
    ∃ (G : SimpleGraph (Fin 7 × Fin t)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ u : Fin 7 × Fin t, G.degree u = 3 * t - 1) ∧
      secondSmallestDegree G = 3 * t - 1 ∧
      (∀ u : Fin 7 × Fin t, distEven G u = 2 * t + 1) ∧
      (Finset.univ.image (distEven G)).max'
        (Finset.Nonempty.image ⟨((0 : Fin 7), ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤
        1 + secondSmallestDegree G ∧
      Fintype.card (Fin 7 × Fin t) = 2 * secondSmallestDegree G + (t + 2) := by
  obtain ⟨G, hDec, hConn, hDeg, hSec, hDist, hMax, hCard⟩ :=
    WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.dirac_ore_obstruction t ht
  let _ : DecidableRel G.Adj := hDec
  refine ⟨G, hDec, hConn, hDeg, ?_, ?_, ?_, ?_⟩
  · simpa only [secondSmallestDegree_eq G] using hSec
  · intro u
    simpa only [distEven_eq G] using hDist u
  · simpa only [distEven_eq G, secondSmallestDegree_eq G] using hMax
  · simpa only [secondSmallestDegree_eq G] using hCard

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
theorem erdos_561_upper :
    ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sizeRamsey
        (SimpleGraph.fromRel (fun (u v : Σ i : Fin s, Fin (n i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧
            (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0)))
        (SimpleGraph.fromRel (fun (u v : Σ i : Fin t, Fin (m i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧
            (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0))) ≤
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
              (fun p ↦ n p.1 + m p.2 - 1) := by
  intro s t hs ht n m hn hm hn1 hm1
  rw [sizeRamsey_eq]
  exact Erdos561.erdos_561.variants.upper s t hs ht n m hn hm hn1 hm1

end MainTheorems

end LHDExtremalChallenge
