/-
Copyright 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LHDExtremalGraphs.Defs
public import LHDExtremalGraphs.WOW133
public import LHDExtremalGraphs.WOW189
public import LHDExtremalGraphs.Erdos561

/-!
# Verbatim Challenge Variant Alignment (`google-deepmind/formal-conjectures`)

This module re-exports all main machine-checked theorems in the exact namespaces and
signatures matching `google-deepmind/formal-conjectures` (`9870f42b`):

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
3. **`Erdos561`**:
   - `erdos_561.variants.upper`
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
      G.Connected ∧
      (∀ u : Fin 7 × Fin t, G.degree u = 3 * t - 1) ∧
      secondSmallestDegree G = 3 * t - 1 ∧
      (∀ u : Fin 7 × Fin t, distEven G u = 2 * t + 1) ∧
      (Finset.univ.image (distEven G)).max'
        (Finset.Nonempty.image ⟨((0 : Fin 7), ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤
        1 + secondSmallestDegree G ∧
      Fintype.card (Fin 7 × Fin t) = 2 * secondSmallestDegree G + (t + 2) :=
  ⟨blowupC7 t, inferInstance, conjecture189_blowup_C7_obstruction t ht⟩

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
