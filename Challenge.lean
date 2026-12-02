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

/-!
# Challenge Surface: Lax-Homomorphic Duality for Extremal Graph Conjectures

Self-contained `Challenge` specification (importing **only** Mathlib4 modules) for ten
machine-checked extremal, structural, and constructive graph-theory theorems aligned with three
open conjecture families in `google-deepmind/formal-conjectures`:

1. **Written on the Wall II — Conjecture 133** (`GraphConjecture133.lean`):
   - `conjecture133_hasC4`: universal geodesic induced-path resolution of the $C_4$-containing
     ($c_{C_4} = 0$) branch $\operatorname{rad}(G) + 1 \le \operatorname{path}(G)$ for all
     connected graphs.
   - `c4Free_averageIndepNeighbors_sos_bound`: sharp rank-1 Cauchy–Lagrange `LDL^T` Sum-of-Squares
     bound $n \, l(G)(l(G) - 1) \le n(n - 1) - 2|E(G)|$ for all $C_4$-free graphs.
   - `conjecture133_of_radius_le_one`: universal resolution of Conjecture 133 for all connected
     graphs of radius at most $1$.
   - `conjecture133_of_isTree`: universal resolution of Conjecture 133 for all finite trees.

2. **Written on the Wall II — Conjecture 189** (`GraphConjecture189.lean`):
   - `ore_traceable`: Ore's traceability theorem ($\deg(u) + \deg(v) \ge |V| - 1$ for distinct
     non-adjacent vertices implies existence of a Hamiltonian path).
   - `conjecture189_of_ediam_le_two`: universal resolution of Conjecture 189 for all connected
     graphs of extended diameter at most $2$.
   - `conjecture189_of_isBipartite`: universal resolution of Conjecture 189 for all connected
     bipartite graphs via even-distance parity collapse and bipartite Pósa rotation.
   - `conjecture189_of_isTree`: universal resolution of Conjecture 189 for all finite trees.
   - `conjecture189_dirac_ore_obstruction`: infinite regular family on $7t$ vertices ($t \ge 1$)
     satisfying Conjecture 189's hypothesis $\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$
     while violating the classical Dirac/Ore degree threshold by unbounded vertex excess
     $|V| - 2\sigma(G) = t + 2 \to \infty$.

3. **Erdős Problem 561** (`ErdosProblems/561.lean`, Burr–Erdős–Faudree–Rousseau–Schelp 1978):
   - `erdos_561_upper`: universal constructive anti-diagonal upper bound
     $$\hat{r}(F_1, F_2) \le \sum_{k=2}^{s+t} \max_{(i+1)+(j+1)=k} (n_i + m_j - 1)$$
     for size Ramsey numbers of arbitrary pairs of star forests.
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
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := sorry

omit [Nontrivial α] in
theorem c4Free_averageIndepNeighbors_sos_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_noC4 : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    let n : ℝ := Fintype.card α
    n * l G * (l G - 1) ≤ n * (n - 1) - 2 * (G.edgeFinset.card : ℝ) := sorry

theorem conjecture133_of_radius_le_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hrad : G.radius.toNat ≤ 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := sorry

theorem conjecture133_of_isTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hT : G.IsTree) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := sorry

omit [Nontrivial α] in
theorem ore_traceable [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hore : ∀ u v : α, u ≠ v → ¬ G.Adj u v → Fintype.card α - 1 ≤ G.degree u + G.degree v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := sorry

theorem conjecture189_of_ediam_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hdiam : G.ediam ≤ 2)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := sorry

theorem conjecture189_of_isBipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hbip : G.IsBipartite)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := sorry

theorem conjecture189_of_isTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hT : G.IsTree)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := sorry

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
      Fintype.card (Fin 7 × Fin t) = 2 * secondSmallestDegree G + (t + 2) := sorry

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
              (fun p ↦ n p.1 + m p.2 - 1) := sorry

end MainTheorems

end LHDExtremalChallenge
