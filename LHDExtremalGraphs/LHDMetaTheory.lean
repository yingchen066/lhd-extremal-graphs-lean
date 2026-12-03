/-
Copyright 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# General Meta-Theorems of Lax-Homomorphic Duality (`LHD`) for Discrete Extremal Problems

This module formalizes the three domain-independent structural principles of
**Lax-Homomorphic Duality (`LHD`)** that unify primal witness discovery, dual Sum-of-Squares
(`SOS`) certification, and variational order-statistic peeling across extremal graph theory,
hypergraph decomposition, Markov hitting-time asymmetry, and arithmetic polynomial reducibility:

1. **Meta-Theorem I — Primal Quotient Crystallization & Rigidity Uniqueness**:
   - `rigidity_primal_transfer`: if a continuous lax lift `Φ : Θ → ℝ` approximates a discrete
     objective `I : M → ℝ` along projection `Q : Θ → M` within lax defect
     `|Φ θ - I (Q θ)| ≤ ε`, then strict primal margin `ε < Φ θ` certifies `0 < I (Q θ)`.
   - `rigidity_lattice_uniqueness`: in any discrete space `(M, d)` of minimum lattice separation
     `Δ > 0`, two discrete candidates within `ε₁, ε₂` of a common continuous point with
     `ε₁ + ε₂ < Δ` (in particular when the rigidity ratio `R = 2ε / Δ < 1`) coincide uniquely.

2. **Meta-Theorem II — Dual Fiber-Packing Rank-1 `LDL^T` SOS & Equal-Fiber Partition Criterion**:
   - `dual_rank1_sos_identity`: exact Cauchy–Lagrange rank-1 `LDL^T` identity over any
     commutative ring `R`.
   - `dual_fiber_packing_sos_iff`: whenever pairwise-disjoint local configuration fibers
     `P : V → Finset β` pack inside an ambient finite capacity set `Ω` with quadratic local cost
     `((P v).card : ℝ) = s v * (s v - 1)`, the global average `s̄ = (∑ v, s v) / |V|` satisfies
     `|V| * s̄ * (s̄ - 1) ≤ |Ω|`, with **equality if and only if** `s v = s̄` is constant across
     all `v ∈ V` and `Finset.univ.biUnion P = Ω` (exact equal-fiber partition of `Ω`).

3. **Meta-Theorem III — Variational Order-Statistic Duality & `Max`-Free Gini Peeling**:
   - `gini_monotone_eq_linear_weights`: for any monotone tuple `x : Fin m → ℝ`, the pairwise
     asymmetry (Gini) functional `1/2 * ∑ i, ∑ j, |x i - x j|` equals the linear pairing
     `∑ j : Fin m, (2 * j - (m - 1)) * x j`.
   - `gini_perm_le_monotone`: for any monotone `x : Fin m → ℝ` and permutation `σ : Perm (Fin m)`,
     `∑ j, (2 * j - (m - 1)) * x (σ j) ≤ ∑ j, (2 * j - (m - 1)) * x j`.
   - `variational_gini_diff_le`: universal `max`-free variational peeling inequality bounding
     `G(π) - G(π')` by evaluating the inner dual at any `π`-sorted bijection `e₀ : Fin m ≃ V`,
     bypassing potential rank inversions between `π` and `π'`.
-/

@[expose] public section

namespace LHDMetaTheory

open Finset
open scoped BigOperators Classical

/-! ## Meta-Theorem I: Primal Quotient Crystallization & Rigidity Uniqueness -/

section PrimalRigidity

/-- **Primal Quotient Transfer**: If a continuous surrogate `Φ θ` approximates the discrete
invariant `I (Q θ)` within lax defect `ε` (`|Φ θ - I (Q θ)| ≤ ε`) and exceeds `ε`, then the
projected discrete structure `Q θ` strictly satisfies `0 < I (Q θ)`. -/
theorem rigidity_primal_transfer {Θ M : Type*} (Q : Θ → M) (I : M → ℝ) (Φ : Θ → ℝ)
    (θ : Θ) (ε : ℝ) (h_defect : |Φ θ - I (Q θ)| ≤ ε) (h_margin : ε < Φ θ) :
    0 < I (Q θ) := by
  have h1 : Φ θ - I (Q θ) ≤ ε := (abs_le.mp h_defect).2
  linarith

/-- **Quantitative Primal Margin Transfer**: Under `|Φ θ - I (Q θ)| ≤ ε`, the discrete value
`I (Q θ)` is bounded below by the certified gap `Φ θ - ε`. -/
theorem rigidity_primal_lower_bound {Θ M : Type*} (Q : Θ → M) (I : M → ℝ) (Φ : Θ → ℝ)
    (θ : Θ) (ε : ℝ) (h_defect : |Φ θ - I (Q θ)| ≤ ε) :
    Φ θ - ε ≤ I (Q θ) := by
  have h1 : Φ θ - I (Q θ) ≤ ε := (abs_le.mp h_defect).2
  linarith

/-- **Quotient Lattice Uniqueness (`R = 2ε / Δ < 1`)**: If distinct elements of `M` are separated
by at least `Δ` under a symmetric triangle-inequality distance `d`, then at most one discrete
point can lie within radius `< Δ / 2` of any continuous state. -/
theorem rigidity_lattice_uniqueness {M : Type*} (d : M → M → ℝ) (Δ : ℝ)
    (h_sep : ∀ x y : M, x ≠ y → Δ ≤ d x y)
    {x y : M} {ε₁ ε₂ : ℝ}
    (h_tri : d x y ≤ ε₁ + ε₂) (h_rig : ε₁ + ε₂ < Δ) :
    x = y := by
  by_contra hne
  have hΔ := h_sep x y hne
  linarith

end PrimalRigidity

/-! ## Meta-Theorem II: Dual Rank-1 `LDL^T` Packing-SOS & Equal-Fiber Partition Criterion -/

section DualPackingSOS

/-- **Rank-1 Cauchy–Lagrange `LDL^T` SOS Identity** over an arbitrary commutative ring `R`. -/
theorem dual_rank1_sos_identity {ι R : Type*} [CommRing R] (s : Finset ι) (x : ι → R) :
    ∑ v ∈ s, ((s.card : R) * x v - ∑ w ∈ s, x w) ^ 2 =
      (s.card : R) * ((s.card : R) * ∑ v ∈ s, (x v) ^ 2 - (∑ v ∈ s, x v) ^ 2) := by
  have hterm : ∀ v ∈ s,
      ((s.card : R) * x v - ∑ w ∈ s, x w) ^ 2 =
        (s.card : R) ^ 2 * (x v) ^ 2 -
          2 * (s.card : R) * (∑ w ∈ s, x w) * x v + (∑ w ∈ s, x w) ^ 2 := by
    intro v _
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Characterization of vanishing of a sum of squares over `ℝ` on a finite set. -/
lemma sum_sq_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ v ∈ s, (f v) ^ 2 = 0) ↔ ∀ v ∈ s, f v = 0 := by
  constructor
  · intro h0 v hv
    have hnonneg : ∀ w ∈ s, 0 ≤ (f w) ^ 2 := fun w _ => sq_nonneg (f w)
    have hv0 : (f v) ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 v hv
    exact sq_eq_zero_iff.mp hv0
  · intro hall
    exact Finset.sum_eq_zero fun v hv => by simp [hall v hv]

/-- **Universal Dual Fiber-Packing SOS Meta-Theorem with Equal-Fiber Partition Criterion**:
Let `P : V → Finset β` be pairwise-disjoint subsets of an ambient capacity Finset `Ω` with
quadratic local cardinalities `((P v).card : ℝ) = s v * (s v - 1)` on a nonempty finite index
type `V`. Writing `s̄ = (∑ v, s v) / |V|`, we have:
1. `|V| * s̄ * (s̄ - 1) ≤ |Ω|`, and
2. Equality holds **if and only if** `s v = s̄` for every `v : V` **and**
   `Finset.univ.biUnion P = Ω` (an equal-fiber partition of `Ω`). -/
theorem dual_fiber_packing_sos_iff {V β : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableEq β] (Ω : Finset β) (P : V → Finset β) (s : V → ℝ)
    (h_sub : ∀ v : V, P v ⊆ Ω)
    (h_disj : (Set.univ : Set V).PairwiseDisjoint P)
    (h_quad : ∀ v : V, ((P v).card : ℝ) = s v * (s v - 1)) :
    let n : ℝ := Fintype.card V
    let sBar : ℝ := (∑ v : V, s v) / n
    (n * sBar * (sBar - 1) ≤ (Ω.card : ℝ)) ∧
      (n * sBar * (sBar - 1) = (Ω.card : ℝ) ↔
        (∀ v : V, s v = sBar) ∧ Finset.univ.biUnion P = Ω) := by
  classical
  dsimp only
  set nNat : ℕ := Fintype.card V
  have hn_pos_nat : 0 < nNat := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (nNat : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_ne : (nNat : ℝ) ≠ 0 := ne_of_gt hn_pos
  set S : ℝ := ∑ v : V, s v
  set sBar : ℝ := S / (nNat : ℝ)
  set U : Finset β := Finset.univ.biUnion P
  have hU_sub : U ⊆ Ω := Finset.biUnion_subset.mpr fun v _ => h_sub v
  have hU_card_nat : U.card = ∑ v : V, (P v).card :=
    Finset.card_biUnion fun u _ v _ huv => h_disj (Set.mem_univ u) (Set.mem_univ v) huv
  have hU_le_nat : U.card ≤ Ω.card := Finset.card_le_card hU_sub
  have hU_le : (U.card : ℝ) ≤ (Ω.card : ℝ) := Nat.cast_le.mpr hU_le_nat
  have h_sum_quad : (U.card : ℝ) = ∑ v : V, (s v) ^ 2 - S := by
    have hcast : (U.card : ℝ) = ∑ v : V, ((P v).card : ℝ) := by exact_mod_cast hU_card_nat
    rw [hcast]
    have hq : ∑ v : V, ((P v).card : ℝ) = ∑ v : V, ((s v) ^ 2 - s v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [h_quad v]
      ring
    rw [hq, Finset.sum_sub_distrib]
  have hsos := dual_rank1_sos_identity (Finset.univ : Finset V) s
  simp only [Finset.card_univ] at hsos
  have hsos_nonneg : 0 ≤ ∑ v : V, ((nNat : ℝ) * s v - S) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_nsBar : (nNat : ℝ) * sBar = S := mul_div_cancel₀ S hn_ne
  have h_lhs_id :
      (nNat : ℝ) ^ 2 * ((nNat : ℝ) * sBar * (sBar - 1)) =
        (nNat : ℝ) * (S ^ 2 - (nNat : ℝ) * S) := by
    calc
      (nNat : ℝ) ^ 2 * ((nNat : ℝ) * sBar * (sBar - 1))
        = (nNat : ℝ) * ((nNat : ℝ) * sBar) * ((nNat : ℝ) * sBar - (nNat : ℝ)) := by ring
      _ = (nNat : ℝ) * S * (S - (nNat : ℝ)) := by rw [h_nsBar]
      _ = (nNat : ℝ) * (S ^ 2 - (nNat : ℝ) * S) := by ring
  have h_gap_id :
      (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (nNat : ℝ) * sBar * (sBar - 1)) =
        (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (U.card : ℝ)) +
          ∑ v : V, ((nNat : ℝ) * s v - S) ^ 2 := by
    calc
      (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (nNat : ℝ) * sBar * (sBar - 1))
        = (nNat : ℝ) ^ 2 * (Ω.card : ℝ) -
            (nNat : ℝ) ^ 2 * ((nNat : ℝ) * sBar * (sBar - 1)) := by ring
      _ = (nNat : ℝ) ^ 2 * (Ω.card : ℝ) - (nNat : ℝ) * (S ^ 2 - (nNat : ℝ) * S) := by
            rw [h_lhs_id]
      _ = (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (∑ v : V, (s v) ^ 2 - S)) +
            (nNat : ℝ) * ((nNat : ℝ) * ∑ v : V, (s v) ^ 2 - S ^ 2) := by ring
      _ = (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (U.card : ℝ)) +
            ∑ v : V, ((nNat : ℝ) * s v - S) ^ 2 := by
            rw [← h_sum_quad, ← hsos]
  have hn2_pos : 0 < (nNat : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have h_ineq : (nNat : ℝ) * sBar * (sBar - 1) ≤ (Ω.card : ℝ) := by
    have hprod_nonneg :
        0 ≤ (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (nNat : ℝ) * sBar * (sBar - 1)) := by
      rw [h_gap_id]
      exact add_nonneg (mul_nonneg (le_of_lt hn2_pos) (sub_nonneg.mpr hU_le)) hsos_nonneg
    have hsub := nonneg_of_mul_nonneg_right hprod_nonneg hn2_pos
    linarith
  refine ⟨h_ineq, ?_⟩
  constructor
  · intro heq
    have hzero :
        (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (U.card : ℝ)) +
          ∑ v : V, ((nNat : ℝ) * s v - S) ^ 2 = 0 := by
      rw [← h_gap_id, heq, sub_self, mul_zero]
    have h1_nonneg : 0 ≤ (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (U.card : ℝ)) :=
      mul_nonneg (le_of_lt hn2_pos) (sub_nonneg.mpr hU_le)
    have h_card_zero : (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (U.card : ℝ)) = 0 := by
      linarith
    have h_sos_zero : ∑ v : V, ((nNat : ℝ) * s v - S) ^ 2 = 0 := by
      linarith
    have h_const : ∀ v : V, s v = sBar := by
      intro v
      have hv0 := (sum_sq_eq_zero_iff Finset.univ _).mp h_sos_zero v (Finset.mem_univ v)
      dsimp [sBar]
      rw [eq_div_iff hn_ne]
      linarith
    have h_diff_zero : (Ω.card : ℝ) - (U.card : ℝ) = 0 :=
      (mul_eq_zero.mp h_card_zero).resolve_left (ne_of_gt hn2_pos)
    have h_card_eq_real : (U.card : ℝ) = (Ω.card : ℝ) := by linarith
    have h_card_eq : U.card = Ω.card := Nat.cast_injective h_card_eq_real
    exact ⟨h_const, Finset.eq_of_subset_of_card_le hU_sub (le_of_eq h_card_eq.symm)⟩
  · rintro ⟨h_const, hU_eq⟩
    have h_sos_zero : ∑ v : V, ((nNat : ℝ) * s v - S) ^ 2 = 0 := by
      apply (sum_sq_eq_zero_iff Finset.univ _).mpr
      intro v _
      have hv := h_const v
      dsimp [sBar] at hv
      have hv' : s v * (nNat : ℝ) = S := (eq_div_iff hn_ne).mp hv
      linarith
    have hU_card_eq : (U.card : ℝ) = (Ω.card : ℝ) := by rw [hU_eq]
    have hprod_zero :
        (nNat : ℝ) ^ 2 * ((Ω.card : ℝ) - (nNat : ℝ) * sBar * (sBar - 1)) = 0 := by
      rw [h_gap_id, hU_card_eq, sub_self, mul_zero, zero_add, h_sos_zero]
    have hsub_zero : (Ω.card : ℝ) - (nNat : ℝ) * sBar * (sBar - 1) = 0 :=
      (mul_eq_zero.mp hprod_zero).resolve_left (ne_of_gt hn2_pos)
    linarith

end DualPackingSOS

/-! ## Meta-Theorem III: Variational Order-Statistic Duality & `Max`-Free Gini Peeling -/

section VariationalGiniPeeling

/-- Centered linear Gini weights `w_m(j) = 2j - (m - 1)` on `Fin m`. -/
def giniWeight (m : ℕ) (j : Fin m) : ℝ :=
  2 * (j.val : ℝ) - ((m : ℝ) - 1)

lemma monotone_giniWeight (m : ℕ) : Monotone (giniWeight m) := by
  intro i j hij
  unfold giniWeight
  have hcast : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
  linarith

/-- **Variational Rearrangement Upper Bound for Gini Weights**: For any monotone tuple
`x : Fin m → ℝ` and permutation `σ : Equiv.Perm (Fin m)`, evaluating against `giniWeight m`
is maximized at the identity (sorted) ordering. -/
theorem gini_perm_le_monotone {m : ℕ} {x : Fin m → ℝ} (hx : Monotone x)
    (σ : Equiv.Perm (Fin m)) :
    ∑ j : Fin m, giniWeight m j * x (σ j) ≤ ∑ j : Fin m, giniWeight m j * x j := by
  have hmv : Monovary (giniWeight m) x := (monotone_giniWeight m).monovary hx
  simpa [smul_eq_mul] using hmv.sum_smul_comp_perm_le_sum_smul (σ := σ)

/-- **Exact Order-Statistic Identity for the Pairwise Gini Functional**:
For any monotone sequence `x : Fin m → ℝ`,
`1/2 * ∑ i : Fin m, ∑ j : Fin m, |x i - x j| = ∑ j : Fin m, (2j - (m - 1)) * x j`. -/
theorem gini_monotone_eq_linear_weights :
    ∀ {m : ℕ} {x : Fin m → ℝ}, Monotone x →
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, |x i - x j| =
        ∑ j : Fin m, giniWeight m j * x j
  | 0, x, _ => by simp
  | m + 1, x, hx => by
    have hx_init : Monotone (fun i : Fin m => x i.castSucc) :=
      fun i j hij => hx (Fin.castSucc_le_castSucc_iff.mpr hij)
    have ih := gini_monotone_eq_linear_weights hx_init
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc]
    rw [Finset.sum_add_distrib]
    have hdiag : |x (Fin.last m) - x (Fin.last m)| = 0 := by simp
    have h_last_ge : ∀ i : Fin m, x i.castSucc ≤ x (Fin.last m) :=
      fun i => hx (Fin.le_last i.castSucc)
    have h_abs_right : ∀ i : Fin m,
        |x i.castSucc - x (Fin.last m)| = x (Fin.last m) - x i.castSucc := by
      intro i
      rw [abs_of_nonpos (sub_nonpos.mpr (h_last_ge i))]
      ring
    have h_abs_left : ∀ j : Fin m,
        |x (Fin.last m) - x j.castSucc| = x (Fin.last m) - x j.castSucc := by
      intro j
      exact abs_of_nonneg (sub_nonneg.mpr (h_last_ge j))
    simp_rw [hdiag, add_zero, h_abs_right, h_abs_left]
    have h_sum_sub :
        ∑ i : Fin m, (x (Fin.last m) - x i.castSucc) =
          (m : ℝ) * x (Fin.last m) - ∑ i : Fin m, x i.castSucc := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h_sum_sub]
    have hw_cast : ∀ j : Fin m,
        giniWeight (m + 1) j.castSucc * x j.castSucc =
          giniWeight m j * x j.castSucc - x j.castSucc := by
      intro j
      unfold giniWeight
      rw [Fin.val_castSucc]
      push_cast
      ring
    have hw_last :
        giniWeight (m + 1) (Fin.last m) * x (Fin.last m) = (m : ℝ) * x (Fin.last m) := by
      unfold giniWeight
      rw [Fin.val_last]
      push_cast
      ring
    simp_rw [hw_cast, Finset.sum_sub_distrib, hw_last]
    linarith

/-- Pairwise Gini / asymmetry functional on an arbitrary finite type `V`. -/
noncomputable def pairwiseGini {V : Type*} [Fintype V] (π : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |π u - π v|

/-- Every potential `π : V → ℝ` on a finite type `V` admits a sorting equivalence
`e : Fin (Fintype.card V) ≃ V` with `Monotone (fun i => π (e i))`. -/
lemma exists_monotone_equiv {V : Type*} [Fintype V] (π : V → ℝ) :
    ∃ e : Fin (Fintype.card V) ≃ V, Monotone (fun i => π (e i)) := by
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let p : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (fun i => π (e₀ i))
  exact ⟨p.trans e₀, Tuple.monotone_sort (fun i => π (e₀ i))⟩

/-- **Universal `Max`-Free Variational Gini Peeling Meta-Theorem**:
For any two potentials `π, π' : V → ℝ` on a finite type `V` and any sorting equivalence
`e₀ : Fin |V| ≃ V` with `Monotone (fun i => π (e₀ i))`,
`pairwiseGini π - pairwiseGini π' ≤ ∑ j, giniWeight |V| j * (π (e₀ j) - π' (e₀ j))`. -/
theorem variational_gini_diff_le {V : Type*} [Fintype V] (π π' : V → ℝ)
    (e₀ : Fin (Fintype.card V) ≃ V) (he₀ : Monotone (fun i => π (e₀ i))) :
    pairwiseGini π - pairwiseGini π' ≤
      ∑ j : Fin (Fintype.card V), giniWeight (Fintype.card V) j * (π (e₀ j) - π' (e₀ j)) := by
  have hπ : pairwiseGini π =
      ∑ j : Fin (Fintype.card V), giniWeight (Fintype.card V) j * π (e₀ j) := by
    unfold pairwiseGini
    have hsum : (∑ u : V, ∑ v : V, |π u - π v|) =
        ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), |π (e₀ i) - π (e₀ j)| := by
      rw [← e₀.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e₀.sum_comp]
    rw [hsum]
    exact gini_monotone_eq_linear_weights he₀
  obtain ⟨e₁, he₁⟩ := exists_monotone_equiv π'
  have hπ' : pairwiseGini π' =
      ∑ j : Fin (Fintype.card V), giniWeight (Fintype.card V) j * π' (e₁ j) := by
    unfold pairwiseGini
    have hsum : (∑ u : V, ∑ v : V, |π' u - π' v|) =
        ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), |π' (e₁ i) - π' (e₁ j)| := by
      rw [← e₁.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e₁.sum_comp]
    rw [hsum]
    exact gini_monotone_eq_linear_weights he₁
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e₀.trans e₁.symm
  have h_rearr := gini_perm_le_monotone he₁ σ
  have hσ_eval : ∀ j : Fin (Fintype.card V), π' (e₁ (σ j)) = π' (e₀ j) := fun j => by
    change π' (e₁ (e₁.symm (e₀ j))) = π' (e₀ j)
    rw [Equiv.apply_symm_apply]
  simp_rw [hσ_eval] at h_rearr
  have hdiff_sum :
      ∑ j : Fin (Fintype.card V), giniWeight (Fintype.card V) j * (π (e₀ j) - π' (e₀ j)) =
        (∑ j : Fin (Fintype.card V), giniWeight (Fintype.card V) j * π (e₀ j)) -
          ∑ j : Fin (Fintype.card V), giniWeight (Fintype.card V) j * π' (e₀ j) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
  linarith

end VariationalGiniPeeling

end LHDMetaTheory
