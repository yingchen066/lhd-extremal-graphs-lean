/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2025-2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Lattice.Nat
public import LHDExtremalGraphs

/-!
# Verified Solution for `Challenge.lean` (`v2.0.0`)

Discharges all **26** headline theorems in `Challenge.lean` from `LHDExtremalGraphs` using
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

/-- Centered linear Gini weights `w_m(j) = 2j - (m - 1)` on `Fin m`. -/
def giniWeight (m : ℕ) (j : Fin m) : ℝ :=
  2 * (j.val : ℝ) - ((m : ℝ) - 1)

/-- Pairwise Gini / asymmetry functional `1/2 * ∑ u, ∑ v, |π u - π v|`. -/
noncomputable def pairwiseGini {V : Type*} [Fintype V] (π : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |π u - π v|

/-- A family of vertex-disjoint simple paths covering `G`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover`). -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover`). -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

/-- Maximum cardinality of an induced forest of `G`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced`). -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- Maximum cardinality of an induced bipartite subgraph of `G`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced`). -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- Real-valued largest induced bipartite subgraph size `b(G)`
(`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced`). -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- Every hyperedge has cardinality `r`
(`FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite`). -/
def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

/-- Containment of the complete `r`-uniform hypergraph on `k` vertices
(`FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite`). -/
def ContainsCompleteHypergraph {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (r k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H

/-- Partition into edge-disjoint complete `r`-hypergraphs on `r` or `r + 1` vertices
(`FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite`). -/
def IsCompleteHypergraphDecomposition {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (r : ℕ) (D : Finset (Finset V)) : Prop :=
  (∀ S ∈ D, S.card = r ∨ S.card = r + 1) ∧
    H = D.biUnion (fun S ↦ S.powersetCard r) ∧
    (D : Set (Finset V)).Pairwise fun S T ↦ Disjoint (S.powersetCard r) (T.powersetCard r)

/-- Maximum number of `r`-edges on `n` labeled vertices satisfying `P`
(`FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite`). -/
noncomputable def hypergraphExtremalNumber (n r : ℕ)
    (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  open scoped Classical in
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- Turán extremal number `ex_r(n; K_k^r)` forbidding `K_k^r`
(`FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite`). -/
noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  hypergraphExtremalNumber n r fun H ↦ ¬ ContainsCompleteHypergraph H r k

/-- First-step Markov harmonic equations for simple-random-walk hitting times on `G`. -/
structure IsMarkovHittingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : V → V → ℝ) : Prop where
  diag : ∀ v : V, H v v = 0
  step : ∀ u v : V, u ≠ v →
    (G.degree u : ℝ) * H u v = (G.degree u : ℝ) + ∑ w ∈ G.neighborFinset u, H w v

/-- Vertex transmission (sum of shortest-path distances) `π_G(u)`. -/
noncomputable def transmission {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  ∑ x : V, G.dist u x

/-- Transmission Gini functional `G(π_G)`. -/
noncomputable def transmissionGini {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  pairwiseGini (fun u : V => (transmission G u : ℝ))

/-- Canonical Markov hitting time `E_u T_v` on `G`. -/
noncomputable def hittingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : V → V → ℝ :=
  open scoped Classical in
  if h : ∃ H : V → V → ℝ, IsMarkovHittingTime G H then Classical.choose h else fun _ _ => 0

/-- Random-walk hitting-time asymmetry `𝒜(G)` (`arXiv:2610.05663`, Tamura–Palacios–Petojević). -/
noncomputable def hittingTimeAsymmetry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (1 / 2 : ℝ) *
    ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag),
      Sym2.lift ⟨fun u v => |hittingTime G u v - hittingTime G v u|,
        fun _ _ => abs_sub_comm _ _⟩ s

/-- Polynomial `s_n(X) = ∑_{k=0}^n (k + 1) X^k` over `ℤ[X]` (`FormalConjectures.OEIS.217785`). -/
noncomputable def polyS (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (k + 1 : ℤ) * Polynomial.X ^ k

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

private lemma giniWeight_eq : giniWeight = LHDMetaTheory.giniWeight := rfl

private lemma pairwiseGini_eq {V : Type*} [Fintype V] (π : V → ℝ) :
    pairwiseGini π = LHDMetaTheory.pairwiseGini π := rfl

private lemma pathCoverNumber_eq {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    pathCoverNumber G = SimpleGraph.pathCoverNumber G := rfl

private lemma largestInducedForestSize_eq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) :
    largestInducedForestSize G = SimpleGraph.largestInducedForestSize G := rfl

private lemma b_eq {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    b G = SimpleGraph.b G := rfl

private lemma isUniform_eq {V : Type*} (H : Finset (Finset V)) (r : ℕ) :
    IsUniform H r = Finset.IsUniform H r := rfl

private lemma isCompleteHypergraphDecomposition_eq {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (r : ℕ) (D : Finset (Finset V)) :
    IsCompleteHypergraphDecomposition H r D =
      Finset.IsCompleteHypergraphDecomposition H r D := rfl

private lemma cliqueExtremalNumber_eq (n r k : ℕ) :
    cliqueExtremalNumber n r k = Hypergraph.cliqueExtremalNumber n r k := rfl

private lemma transmission_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    transmission G u = TreeAsymmetry.transmission G u := rfl

private lemma transmissionGini_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    transmissionGini G = TreeAsymmetry.transmissionGini G := rfl

private lemma polyS_eq (n : ℕ) : polyS n = OeisA217785.polyS n := rfl

private lemma isMarkovHittingTime_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : V → V → ℝ) :
    IsMarkovHittingTime G H ↔ TreeAsymmetry.IsMarkovHittingTime G H :=
  ⟨fun h => ⟨h.diag, h.step⟩, fun h => ⟨h.diag, h.step⟩⟩

private lemma hittingTimeAsymmetry_congr_decidable {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (inst₁ inst₂ : DecidableRel T.Adj) :
    @hittingTimeAsymmetry V _ _ T inst₁ = @hittingTimeAsymmetry V _ _ T inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim inst₁ inst₂
  rfl

private lemma hittingTimeAsymmetry_eq_tree_same_inst {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    hittingTimeAsymmetry T = TreeAsymmetry.hittingTimeAsymmetry T := by
  have h₀ : TreeAsymmetry.IsMarkovHittingTime T (TreeAsymmetry.treeHittingFormula T) :=
    TreeAsymmetry.isMarkovHittingTime_treeHittingFormula hT
  have hex : ∃ H : V → V → ℝ, IsMarkovHittingTime T H :=
    ⟨_, (isMarkovHittingTime_iff T _).mpr h₀⟩
  have hdef : hittingTime T = Classical.choose hex := by simp [hittingTime, hex]
  have hch : TreeAsymmetry.IsMarkovHittingTime T (hittingTime T) := by
    rw [hdef]
    exact (isMarkovHittingTime_iff T _).mp (Classical.choose_spec hex)
  have h_ht : hittingTime T = TreeAsymmetry.hittingTime T :=
    (hch.unique hT.connected h₀).trans
      (TreeAsymmetry.hittingTime_eq_of_isMarkovHittingTime hT.connected h₀).symm
  unfold hittingTimeAsymmetry TreeAsymmetry.hittingTimeAsymmetry
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases s with ⟨u, v⟩
  simp only [Sym2.lift_mk, h_ht]

private lemma hittingTimeAsymmetry_eq_tree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (inst₁ inst₂ : DecidableRel T.Adj) (hT : T.IsTree) :
    @hittingTimeAsymmetry V _ _ T inst₁ =
      (let _ : DecidableRel T.Adj := inst₂; TreeAsymmetry.hittingTimeAsymmetry T) := by
  rw [hittingTimeAsymmetry_congr_decidable T inst₁ inst₂]
  let _ : DecidableRel T.Adj := inst₂
  exact hittingTimeAsymmetry_eq_tree_same_inst T hT

end Bridge

section MainTheorems

/-! ### Pillar 0: Domain-Independent LHD Meta-Theorems I–III -/

theorem lhd_meta_primal_transfer {Θ M : Type*} (Q : Θ → M) (I : M → ℝ) (Φ : Θ → ℝ)
    (θ : Θ) (ε : ℝ) (h_defect : |Φ θ - I (Q θ)| ≤ ε) (h_margin : ε < Φ θ) :
    0 < I (Q θ) :=
  LHDMetaTheory.rigidity_primal_transfer Q I Φ θ ε h_defect h_margin

theorem lhd_meta_dual_fiber_packing_sos_iff {V β : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableEq β] (Ω : Finset β) (P : V → Finset β) (s : V → ℝ)
    (h_sub : ∀ v : V, P v ⊆ Ω)
    (h_disj : (Set.univ : Set V).PairwiseDisjoint P)
    (h_quad : ∀ v : V, ((P v).card : ℝ) = s v * (s v - 1)) :
    let n : ℝ := Fintype.card V
    let sBar : ℝ := (∑ v : V, s v) / n
    (n * sBar * (sBar - 1) ≤ (Ω.card : ℝ)) ∧
      (n * sBar * (sBar - 1) = (Ω.card : ℝ) ↔
        (∀ v : V, s v = sBar) ∧ Finset.univ.biUnion P = Ω) :=
  LHDMetaTheory.dual_fiber_packing_sos_iff Ω P s h_sub h_disj h_quad

theorem lhd_meta_variational_gini_peeling {V : Type*} [Fintype V] (π π' : V → ℝ)
    (e₀ : Fin (Fintype.card V) ≃ V) (he₀ : Monotone (fun i => π (e₀ i))) :
    pairwiseGini π - pairwiseGini π' ≤
      ∑ j : Fin (Fintype.card V), giniWeight (Fintype.card V) j * (π (e₀ j) - π' (e₀ j)) := by
  simp only [pairwiseGini_eq, giniWeight_eq]
  exact LHDMetaTheory.variational_gini_diff_le π π' e₀ he₀

/-! ### Pillars 1 & 2: WOWII Conjectures 133 & 189 and Erdős 561 -/

section Wave1GraphTheorems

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
      (∀ u v : Fin 7 × Fin t, G.Adj u v ↔
        u ≠ v ∧ (u.1 = v.1 ∨ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∧
      G.Connected ∧
      (∀ u : Fin 7 × Fin t, G.degree u = 3 * t - 1) ∧
      secondSmallestDegree G = 3 * t - 1 ∧
      (∀ u : Fin 7 × Fin t, distEven G u = 2 * t + 1) ∧
      (Finset.univ.image (distEven G)).max'
        (Finset.Nonempty.image ⟨((0 : Fin 7), ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤
        1 + secondSmallestDegree G ∧
      Fintype.card (Fin 7 × Fin t) = 2 * secondSmallestDegree G + (t + 2) := by
  obtain ⟨G, hDec, hAdj, hConn, hDeg, hSec, hDist, hMax, hCard⟩ :=
    WrittenOnTheWallII.GraphConjecture189.conjecture189.variants.dirac_ore_obstruction t ht
  let _ : DecidableRel G.Adj := hDec
  refine ⟨G, hDec, hAdj, hConn, hDeg, ?_, ?_, ?_, ?_⟩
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

end Wave1GraphTheorems

/-! ### Pillar 3: Written on the Wall II — Conjecture 40 -/

section WOW40Theorems

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)

theorem conjecture40_of_pathCoverNumber_le_one
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α) (hp : pathCoverNumber G ≤ 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  rw [pathCoverNumber_eq G, b_eq G, largestInducedForestSize_eq G]
  rw [pathCoverNumber_eq G] at hp
  exact WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.pathCoverNumber_le_one
    G h_conn h_nontrivial hp

theorem conjecture40_of_isHamiltonian
    (h_ham : G.IsHamiltonian) (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  rw [pathCoverNumber_eq G, b_eq G, largestInducedForestSize_eq G]
  exact WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.isHamiltonian
    G h_ham h_nontrivial

theorem conjecture40_of_isTree
    (hT : G.IsTree) (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  rw [pathCoverNumber_eq G, b_eq G, largestInducedForestSize_eq G]
  exact WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.isTree G hT h_nontrivial

theorem conjecture40_of_unicyclic [DecidableRel G.Adj]
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α)
    (hm : G.edgeFinset.card ≤ Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  rw [pathCoverNumber_eq G, b_eq G, largestInducedForestSize_eq G]
  exact WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.unicyclic
    G h_conn h_nontrivial hm

theorem conjecture40_of_bipartite_pathCover_le_diff
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α)
    (A B : Finset α) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hbip : G.IsBipartiteWith (A : Set α) (B : Set α))
    (hle : A.card ≤ B.card) (hp : pathCoverNumber G ≤ B.card - A.card + 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  rw [pathCoverNumber_eq G, b_eq G, largestInducedForestSize_eq G]
  rw [pathCoverNumber_eq G] at hp
  exact WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.bipartite_of_pathCover_le_diff
    G h_conn h_nontrivial A B hdisj hcov hbip hle hp

end WOW40Theorems

theorem conjecture40_completeBipartite
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    [Nonempty W₁] [Nonempty W₂] :
    ⌈(((pathCoverNumber (completeBipartiteGraph W₁ W₂) : ℝ) +
        b (completeBipartiteGraph W₁ W₂) + 1) / 2)⌉ ≤
      largestInducedForestSize (completeBipartiteGraph W₁ W₂) := by
  rw [pathCoverNumber_eq, b_eq, largestInducedForestSize_eq]
  exact WrittenOnTheWallII.GraphConjecture40.conjecture40.variants.completeBipartite

/-! ### Pillar 4: Erdős Problem 719 (Hypergraph Clique Decompositions) -/

theorem erdos_719_two (n : ℕ) (H : Finset (Finset (Fin n))) (hH : IsUniform H 2) :
    ∃ D : Finset (Finset (Fin n)),
      IsCompleteHypergraphDecomposition H 2 D ∧
        D.card ≤ cliqueExtremalNumber n 2 3 := by
  rw [isUniform_eq] at hH
  simp only [isCompleteHypergraphDecomposition_eq, cliqueExtremalNumber_eq]
  exact Erdos719.erdos_719.variants.two n H hH

theorem erdos_719_codim_le_two (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : n ≤ r + 2)
    (H : Finset (Finset (Fin n))) (hH : IsUniform H r) :
    ∃ D : Finset (Finset (Fin n)),
      IsCompleteHypergraphDecomposition H r D ∧
        D.card ≤ cliqueExtremalNumber n r (r + 1) := by
  rw [isUniform_eq] at hH
  simp only [isCompleteHypergraphDecomposition_eq, cliqueExtremalNumber_eq]
  exact Erdos719.erdos_719.variants.codim_le_two r hr n hn H hH

/-! ### Pillar 5: Tree Hitting-Time Asymmetry (`arXiv:2610.05663`) -/

theorem tree_hittingTimeAsymmetry_eq_transmissionGini
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    hittingTimeAsymmetry T = transmissionGini T := by
  rw [hittingTimeAsymmetry_eq_tree T inferInstance inferInstance hT, transmissionGini_eq]
  exact TreeAsymmetry.hittingTimeAsymmetry_tree_eq_transmissionGini hT

theorem pathGraph_hittingTimeAsymmetry_closed_forms :
    (∀ n : ℕ, 1 ≤ n →
      let _ : DecidableRel (SimpleGraph.pathGraph (n + 2)).Adj := Classical.decRel _
      let _ : DecidableRel (SimpleGraph.pathGraph n).Adj := Classical.decRel _
      hittingTimeAsymmetry (SimpleGraph.pathGraph (n + 2)) -
        hittingTimeAsymmetry (SimpleGraph.pathGraph n) =
        (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 3) ∧
    (∀ m : ℕ, 1 ≤ m →
      let _ : DecidableRel (SimpleGraph.pathGraph (2 * m)).Adj := Classical.decRel _
      hittingTimeAsymmetry (SimpleGraph.pathGraph (2 * m)) =
        ((2 * (m : ℝ)) ^ 2 * ((2 * (m : ℝ)) ^ 2 - 4)) / 24) ∧
    (∀ m : ℕ,
      let _ : DecidableRel (SimpleGraph.pathGraph (2 * m + 1)).Adj := Classical.decRel _
      hittingTimeAsymmetry (SimpleGraph.pathGraph (2 * m + 1)) =
        (((2 * (m : ℝ) + 1) ^ 2 - 1) * ((2 * (m : ℝ) + 1) ^ 2 - 3)) / 24) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    dsimp only
    rw [hittingTimeAsymmetry_eq_tree (SimpleGraph.pathGraph (n + 2)) _
          (TreeAsymmetry.instDecidableRelPathGraphAdj (n + 2))
          (TreeAsymmetry.isTree_pathGraph (by omega)),
        hittingTimeAsymmetry_eq_tree (SimpleGraph.pathGraph n) _
          (TreeAsymmetry.instDecidableRelPathGraphAdj n)
          (TreeAsymmetry.isTree_pathGraph hn)]
    exact TreeAsymmetry.hittingTimeAsymmetry_pathGraph_add_two hn
  · intro m hm
    dsimp only
    rw [hittingTimeAsymmetry_eq_tree (SimpleGraph.pathGraph (2 * m)) _
          (TreeAsymmetry.instDecidableRelPathGraphAdj (2 * m))
          (TreeAsymmetry.isTree_pathGraph (by omega))]
    exact TreeAsymmetry.hittingTimeAsymmetry_pathGraph_even hm
  · intro m
    dsimp only
    rw [hittingTimeAsymmetry_eq_tree (SimpleGraph.pathGraph (2 * m + 1)) _
          (TreeAsymmetry.instDecidableRelPathGraphAdj (2 * m + 1))
          (TreeAsymmetry.isTree_pathGraph (by omega))]
    exact TreeAsymmetry.hittingTimeAsymmetry_pathGraph_odd m

theorem tree_variational_two_leaf_peeling_le
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) {u₀ v₀ : V} (huv : u₀ ≠ v₀)
    (hu₀ : T.degree u₀ = 1) (hv₀ : T.degree v₀ = 1) (h3 : 3 ≤ Fintype.card V)
    (e₀ : Fin (Fintype.card {z : V | z ≠ u₀ ∧ z ≠ v₀}) ≃ {z : V | z ≠ u₀ ∧ z ≠ v₀})
    (he₀ : Monotone (fun j => (transmission T (e₀ j).1 : ℝ))) :
    let S : Set V := {z : V | z ≠ u₀ ∧ z ≠ v₀}
    hittingTimeAsymmetry T - hittingTimeAsymmetry (T.induce S) ≤
      |(transmission T u₀ : ℝ) - (transmission T v₀ : ℝ)| +
        (∑ y : ↑S, |(transmission T u₀ : ℝ) - (transmission T y.1 : ℝ)|) +
        (∑ y : ↑S, |(transmission T v₀ : ℝ) - (transmission T y.1 : ℝ)|) +
        ∑ j : Fin (Fintype.card ↑S),
          giniWeight (Fintype.card ↑S) j *
            ((T.dist (e₀ j).1 u₀ : ℝ) + (T.dist (e₀ j).1 v₀ : ℝ)) := by
  dsimp only
  let S : Set V := {z : V | z ≠ u₀ ∧ z ≠ v₀}
  have hT'_tree := TreeAsymmetry.isTree_induce_compl_two_leaves hT huv hu₀ hv₀ h3
  rw [hittingTimeAsymmetry_eq_tree T inferInstance inferInstance hT,
    hittingTimeAsymmetry_eq_tree (T.induce S) inferInstance inferInstance hT'_tree]
  simp only [transmission_eq, giniWeight_eq] at he₀ ⊢
  exact TreeAsymmetry.variational_two_leaf_peeling_le hT huv hu₀ hv₀ h3 e₀ he₀

theorem starGraph_hittingTimeAsymmetry_le_pathGraph_iff
    {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    [DecidableRel (SimpleGraph.starGraph r).Adj] :
    let _ : DecidableRel (SimpleGraph.pathGraph (Fintype.card V)).Adj := Classical.decRel _
    hittingTimeAsymmetry (SimpleGraph.starGraph r) ≤
        hittingTimeAsymmetry (SimpleGraph.pathGraph (Fintype.card V)) ∧
      (hittingTimeAsymmetry (SimpleGraph.starGraph r) =
          hittingTimeAsymmetry (SimpleGraph.pathGraph (Fintype.card V)) ↔
        Fintype.card V ≤ 3) := by
  dsimp only
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [hittingTimeAsymmetry_eq_tree (SimpleGraph.starGraph r) inferInstance inferInstance
        (SimpleGraph.isTree_starGraph r),
      hittingTimeAsymmetry_eq_tree (SimpleGraph.pathGraph (Fintype.card V)) _
        (TreeAsymmetry.instDecidableRelPathGraphAdj (Fintype.card V))
        (TreeAsymmetry.isTree_pathGraph hcard_pos)]
  exact TreeAsymmetry.hittingTimeAsymmetry_starGraph_le_pathGraph_iff r

/-! ### Pillar 6: OEIS A217785 Arithmetic Reducibility (`OEIS/217785.lean`, `conjecture_4`) -/

theorem oeis_a217785_conjecture_4_if_dir (n : ℕ) (hn : 1 ≤ n) :
    (∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) →
      ∀ p : ℕ, p.Prime →
        ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod p)) (polyS n)) := by
  rw [polyS_eq n]
  exact OeisA217785.conjecture_4.variants.if_dir n hn

end MainTheorems

end LHDExtremalChallenge
