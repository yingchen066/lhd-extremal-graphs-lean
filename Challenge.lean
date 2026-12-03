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

/-!
# Unified Challenge Surface: Lax-Homomorphic Duality (`LHD`, 26 Theorems Across 7 Pillars)
Self-contained Mathlib-only specification formalizing/independently proving classical theorems
(Ore 1961, BEFRS 1978 upper bound, EGP 1966 / Bollobás 1976, and TPP 2026 path formulas) alongside
original LHD Meta-Theorems I–III (equal-fiber partition criterion), WOWII 133/189/40 resolutions,
explicit `C_7[K_t]` obstruction, `n ≤ r+2` Erdős 719, `VD2` peeling, and OEIS A217785 Conjecture 4.
-/

@[expose] public section

namespace LHDExtremalChallenge

open Finset
open scoped Classical BigOperators

section Definitions
variable {α : Type*} [Fintype α] [DecidableEq α]
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length,
    G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)
noncomputable def secondSmallestDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0
noncomputable def sizeRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { m | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    F.edgeSet.ncard = m ∧
    ∀ (R : SimpleGraph (Fin n)), R ≤ F → G.IsContained R ∨ H.IsContained (F \ R) }
def giniWeight (m : ℕ) (j : Fin m) : ℝ := 2 * (j.val : ℝ) - ((m : ℝ) - 1)
noncomputable def pairwiseGini {V : Type*} [Fintype V] (π : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |π u - π v|
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }
noncomputable def b (G : SimpleGraph α) : ℝ := (largestInducedBipartiteSubgraphSize G : ℝ)
def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r
def ContainsCompleteHypergraph {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (r k : ℕ) : Prop := ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H
def IsCompleteHypergraphDecomposition {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (r : ℕ) (D : Finset (Finset V)) : Prop :=
  (∀ S ∈ D, S.card = r ∨ S.card = r + 1) ∧
    H = D.biUnion (fun S ↦ S.powersetCard r) ∧
    (D : Set (Finset V)).Pairwise fun S T ↦ Disjoint (S.powersetCard r) (T.powersetCard r)
noncomputable def hypergraphExtremalNumber (n r : ℕ)
    (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  open scoped Classical in
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card
noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  hypergraphExtremalNumber n r fun H ↦ ¬ ContainsCompleteHypergraph H r k
structure IsMarkovHittingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : V → V → ℝ) : Prop where
  diag : ∀ v : V, H v v = 0
  step : ∀ u v : V, u ≠ v →
    (G.degree u : ℝ) * H u v = (G.degree u : ℝ) + ∑ w ∈ G.neighborFinset u, H w v
noncomputable def transmission {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  ∑ x : V, G.dist u x
noncomputable def transmissionGini {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  pairwiseGini (fun u : V => (transmission G u : ℝ))
noncomputable def hittingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : V → V → ℝ :=
  open scoped Classical in
  if h : ∃ H : V → V → ℝ, IsMarkovHittingTime G H then Classical.choose h else fun _ _ => 0
noncomputable def hittingTimeAsymmetry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (1 / 2 : ℝ) *
    ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag),
      Sym2.lift ⟨fun u v => |hittingTime G u v - hittingTime G v u|,
        fun _ _ => abs_sub_comm _ _⟩ s
noncomputable def polyS (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (k + 1 : ℤ) * Polynomial.X ^ k

end Definitions

section MainTheorems
theorem lhd_meta_primal_transfer {Θ M : Type*} (Q : Θ → M) (I : M → ℝ) (Φ : Θ → ℝ)
    (θ : Θ) (ε : ℝ) (h_defect : |Φ θ - I (Q θ)| ≤ ε) (h_margin : ε < Φ θ) :
    0 < I (Q θ) := sorry
theorem lhd_meta_dual_fiber_packing_sos_iff {V β : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableEq β] (Ω : Finset β) (P : V → Finset β) (s : V → ℝ)
    (h_sub : ∀ v : V, P v ⊆ Ω) (h_disj : (Set.univ : Set V).PairwiseDisjoint P)
    (h_quad : ∀ v : V, ((P v).card : ℝ) = s v * (s v - 1)) :
    let n : ℝ := Fintype.card V
    let sBar : ℝ := (∑ v : V, s v) / n
    (n * sBar * (sBar - 1) ≤ (Ω.card : ℝ)) ∧
      (n * sBar * (sBar - 1) = (Ω.card : ℝ) ↔
        (∀ v : V, s v = sBar) ∧ Finset.univ.biUnion P = Ω) := sorry
theorem lhd_meta_variational_gini_peeling {V : Type*} [Fintype V] (π π' : V → ℝ)
    (e₀ : Fin (Fintype.card V) ≃ V) (he₀ : Monotone (fun i => π (e₀ i))) :
    pairwiseGini π - pairwiseGini π' ≤
      ∑ j : Fin (Fintype.card V), giniWeight (Fintype.card V) j * (π (e₀ j) - π' (e₀ j)) := sorry

section Wave1GraphTheorems
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
theorem conjecture133_hasC4 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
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
theorem conjecture133_of_isTree (G : SimpleGraph α) [DecidableRel G.Adj] (hT : G.IsTree) :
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
theorem conjecture189_of_isTree (G : SimpleGraph α) [DecidableRel G.Adj] (hT : G.IsTree)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := sorry
omit [Fintype α] [DecidableEq α] [Nontrivial α] in
theorem conjecture189_dirac_ore_obstruction (t : ℕ) (ht : 1 ≤ t) :
    ∃ (G : SimpleGraph (Fin 7 × Fin t)) (_ : DecidableRel G.Adj),
      (∀ u v : Fin 7 × Fin t, G.Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∧
      G.Connected ∧ (∀ u : Fin 7 × Fin t, G.degree u = 3 * t - 1) ∧
      secondSmallestDegree G = 3 * t - 1 ∧ (∀ u : Fin 7 × Fin t, distEven G u = 2 * t + 1) ∧
      (Finset.univ.image (distEven G)).max'
        (Finset.Nonempty.image ⟨((0 : Fin 7), ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤
        1 + secondSmallestDegree G ∧
      Fintype.card (Fin 7 × Fin t) = 2 * secondSmallestDegree G + (t + 2) := sorry
omit [Fintype α] [DecidableEq α] [Nontrivial α] in
theorem erdos_561_upper :
    ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t → ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sizeRamsey
        (SimpleGraph.fromRel (fun (u v : Σ i : Fin s, Fin (n i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧ (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0)))
        (SimpleGraph.fromRel (fun (u v : Σ i : Fin t, Fin (m i + 1)) ↦
          Sigma.fst u = Sigma.fst v ∧ (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0))) ≤
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup (fun p ↦ n p.1 + m p.2 - 1) := sorry

end Wave1GraphTheorems

section WOW40Theorems
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
theorem conjecture40_of_pathCoverNumber_le_one
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α) (hp : pathCoverNumber G ≤ 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := sorry
theorem conjecture40_of_isHamiltonian
    (h_ham : G.IsHamiltonian) (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := sorry
theorem conjecture40_of_isTree (hT : G.IsTree) (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := sorry
theorem conjecture40_of_unicyclic [DecidableRel G.Adj]
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α)
    (hm : G.edgeFinset.card ≤ Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := sorry
theorem conjecture40_of_bipartite_pathCover_le_diff
    (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α)
    (A B : Finset α) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hbip : G.IsBipartiteWith (A : Set α) (B : Set α))
    (hle : A.card ≤ B.card) (hp : pathCoverNumber G ≤ B.card - A.card + 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := sorry

end WOW40Theorems

theorem conjecture40_completeBipartite
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    [Nonempty W₁] [Nonempty W₂] :
    ⌈(((pathCoverNumber (completeBipartiteGraph W₁ W₂) : ℝ) +
        b (completeBipartiteGraph W₁ W₂) + 1) / 2)⌉ ≤
      largestInducedForestSize (completeBipartiteGraph W₁ W₂) := sorry
theorem erdos_719_two (n : ℕ) (H : Finset (Finset (Fin n))) (hH : IsUniform H 2) :
    ∃ D : Finset (Finset (Fin n)),
      IsCompleteHypergraphDecomposition H 2 D ∧ D.card ≤ cliqueExtremalNumber n 2 3 := sorry
theorem erdos_719_codim_le_two (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : n ≤ r + 2)
    (H : Finset (Finset (Fin n))) (hH : IsUniform H r) :
    ∃ D : Finset (Finset (Fin n)),
      IsCompleteHypergraphDecomposition H r D ∧ D.card ≤ cliqueExtremalNumber n r (r + 1) := sorry
theorem tree_hittingTimeAsymmetry_eq_transmissionGini
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) : hittingTimeAsymmetry T = transmissionGini T := sorry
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
        (((2 * (m : ℝ) + 1) ^ 2 - 1) * ((2 * (m : ℝ) + 1) ^ 2 - 3)) / 24) := sorry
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
            ((T.dist (e₀ j).1 u₀ : ℝ) + (T.dist (e₀ j).1 v₀ : ℝ)) := sorry
theorem starGraph_hittingTimeAsymmetry_le_pathGraph_iff
    {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    [DecidableRel (SimpleGraph.starGraph r).Adj] :
    let _ : DecidableRel (SimpleGraph.pathGraph (Fintype.card V)).Adj := Classical.decRel _
    hittingTimeAsymmetry (SimpleGraph.starGraph r) ≤
        hittingTimeAsymmetry (SimpleGraph.pathGraph (Fintype.card V)) ∧
      (hittingTimeAsymmetry (SimpleGraph.starGraph r) =
          hittingTimeAsymmetry (SimpleGraph.pathGraph (Fintype.card V)) ↔
        Fintype.card V ≤ 3) := sorry
theorem oeis_a217785_conjecture_4_if_dir (n : ℕ) (hn : 1 ≤ n) :
    (∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) →
      ∀ p : ℕ, p.Prime →
        ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod p)) (polyS n)) := sorry

end MainTheorems

end LHDExtremalChallenge
