/-
Copyright 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Pillar 6: Arithmetic Frobenius–Stickelberger Reducibility for OEIS A217785 (`conjecture_4`)

Proves unconditionally across all primes `p` that for every `k ≥ 1` and `n = 8 * k * (k + 1)`,
the polynomial `polyS n = ∑_{j=0}^n (j + 1) X^j` is reducible modulo `p`
(`FormalConjectures/OEIS/217785.lean`, `conjecture_4` `⟸` direction).
-/

@[expose] public section

open scoped BigOperators
open Polynomial

namespace OeisA217785

/-- The polynomial $s_n(x) = \sum_{k=0}^n (k+1) x^k$ over $\mathbb{Z}[x]$
(matching `FormalConjectures/OEIS/217785.lean` verbatim). -/
noncomputable def polyS (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (k + 1 : ℤ) * Polynomial.X ^ k

/-- Generic version of $s_n(x)$ over any commutative ring $R$. -/
noncomputable def polySMod (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), ((k : R[X]) + 1) * X ^ k

theorem map_polyS (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.map (Int.castRingHom R) (polyS n) = polySMod R n := by
  simp [polyS, polySMod, Polynomial.map_sum]

theorem map_polySMod {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polySMod R n).map φ = polySMod S n := by
  simp [polySMod, Polynomial.map_sum]

theorem polySMod_succ (R : Type*) [CommRing R] (m : ℕ) :
    polySMod R (m + 1) = polySMod R m + C ((↑(m + 1) : R) + 1) * X ^ (m + 1) := by
  unfold polySMod
  rw [Finset.sum_range_succ]
  congr 1
  simp [map_add]

/-- Telescoping trinomial annihilator:
$(X - 1)^2 \cdot s_n(X) = (n + 1) X^{n+2} - (n + 2) X^{n+1} + 1$. -/
theorem polySMod_mul_X_sub_one_sq (R : Type*) [CommRing R] (n : ℕ) :
    (X - 1 : R[X]) ^ 2 * polySMod R n =
      ((n : R[X]) + 1) * X ^ (n + 2) - ((n : R[X]) + 2) * X ^ (n + 1) + 1 := by
  induction n with
  | zero =>
    simp [polySMod]
    ring
  | succ m ih =>
    have hsucc : polySMod R (m + 1) = polySMod R m + ((↑(m + 1) : R[X]) + 1) * X ^ (m + 1) := by
      unfold polySMod
      rw [Finset.sum_range_succ]
    rw [hsucc, mul_add, ih]
    push_cast
    ring

theorem coeff_polySMod (R : Type*) [CommRing R] (n j : ℕ) :
    (polySMod R n).coeff j = if j < n + 1 then ((j : R) + 1) else 0 := by
  induction n with
  | zero =>
    rw [polySMod, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, coeff_one]
    split_ifs with h1 h2
    · subst h1; simp
    · omega
    · omega
    · rfl
  | succ m ih =>
    rw [polySMod_succ, coeff_add, ih, coeff_C_mul, coeff_X_pow]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · ring
    · omega
    · have hj : j = m + 1 := by omega
      subst hj; ring
    · omega
    · omega
    · ring

theorem natDegree_polySMod_le (R : Type*) [CommRing R] (n : ℕ) :
    (polySMod R n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_polySMod]
  split_ifs with h
  · omega
  · rfl

theorem eval_zero_polySMod (R : Type*) [CommRing R] (n : ℕ) :
    (polySMod R n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_polySMod]
  split_ifs with h
  · simp
  · omega

theorem two_mul_eval_one_polySMod (R : Type*) [CommRing R] (n : ℕ) :
    2 * (polySMod R n).eval 1 = ((n : R) + 1) * ((n : R) + 2) := by
  induction n with
  | zero =>
    simp [polySMod]
  | succ m ih =>
    rw [polySMod_succ, eval_add, mul_add, ih]
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    push_cast
    ring

theorem map_eval_polySMod {R : Type*} [CommRing R] (φ : R →+* R) (n : ℕ) (x : R) :
    φ ((polySMod R n).eval x) = (polySMod R n).eval (φ x) := by
  induction n with
  | zero =>
    simp [polySMod]
  | succ m ih =>
    rw [polySMod_succ, eval_add, map_add, ih]
    simp [eval_mul, eval_pow, eval_X]

/-- Polynomial derivative identity:
$2 s_n(X) + (X - 1) s_n'(X) = (n + 1)(n + 2) X^n$. -/
theorem deriv_ident_polySMod (R : Type*) [CommRing R] (n : ℕ) :
    2 * polySMod R n + (X - 1) * (polySMod R n).derivative =
      (((n : R[X]) + 1) * ((n : R[X]) + 2)) * X ^ n := by
  induction n with
  | zero =>
    simp [polySMod]
  | succ m ih =>
    rw [polySMod_succ, derivative_add, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
    simp only [map_add, map_one, C_eq_natCast]
    have hlin :
        2 * (polySMod R m + ((↑(m + 1) : R[X]) + 1) * X ^ (m + 1)) +
          (X - 1) * ((polySMod R m).derivative +
            ((↑(m + 1) : R[X]) + 1) * ((↑(m + 1) : R[X]) * X ^ m)) =
        (2 * polySMod R m + (X - 1) * (polySMod R m).derivative) +
          (2 * ((↑(m + 1) : R[X]) + 1) * X ^ (m + 1) +
            (X - 1) * (((↑(m + 1) : R[X]) + 1) * ((↑(m + 1) : R[X]) * X ^ m))) := by
      ring
    rw [hlin, ih]
    push_cast
    ring

/-! ### Case 1: $p = 2$ -/

theorem add_sq_of_two_eq_zero {A : Type*} [CommRing A] (h2 : (2 : A) = 0) (a b : A) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + 0 * (a * b) + b ^ 2 := by rw [h2]
    _ = a ^ 2 + b ^ 2 := by ring

theorem zmod2_poly_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [← C_ofNat]
  have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [h, map_zero]

theorem zmod2_poly_cast_two_mul (m : ℕ) : ((2 * m : ℕ) : (ZMod 2)[X]) = 0 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, zmod2_poly_two_eq_zero, zero_mul]

theorem polySMod_zmod2_even (m : ℕ) :
    polySMod (ZMod 2) (2 * m) = (∑ i ∈ Finset.range (m + 1), (X : (ZMod 2)[X]) ^ i) ^ 2 := by
  induction m with
  | zero =>
    simp [polySMod]
  | succ r ih =>
    have hlen : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
    have hlhs : polySMod (ZMod 2) (2 * (r + 1)) =
        polySMod (ZMod 2) (2 * r) +
          ((↑(2 * r + 1) : (ZMod 2)[X]) + 1) * X ^ (2 * r + 1) +
          ((↑(2 * r + 2) : (ZMod 2)[X]) + 1) * X ^ (2 * r + 2) := by
      unfold polySMod
      rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ]
    have hc1 : ((↑(2 * r + 1) : (ZMod 2)[X]) + 1) = 0 := by
      have : (↑(2 * r + 1) : (ZMod 2)[X]) + 1 = ((2 * (r + 1) : ℕ) : (ZMod 2)[X]) := by
        push_cast; ring
      rw [this, zmod2_poly_cast_two_mul]
    have hc2 : ((↑(2 * r + 2) : (ZMod 2)[X]) + 1) = 1 := by
      have : (↑(2 * r + 2) : (ZMod 2)[X]) = ((2 * (r + 1) : ℕ) : (ZMod 2)[X]) := rfl
      rw [this, zmod2_poly_cast_two_mul, zero_add]
    rw [hlhs, hc1, hc2, zero_mul, add_zero, one_mul, ih]
    have hrhs : (∑ i ∈ Finset.range (r + 1 + 1), (X : (ZMod 2)[X]) ^ i) ^ 2 =
        (∑ i ∈ Finset.range (r + 1), (X : (ZMod 2)[X]) ^ i) ^ 2 + X ^ (2 * r + 2) := by
      rw [Finset.sum_range_succ, add_sq_of_two_eq_zero zmod2_poly_two_eq_zero, ← pow_mul]
      have hexp : (r + 1) * 2 = 2 * r + 2 := by omega
      rw [hexp]
    exact hrhs.symm

theorem coeff_sum_X_pow (R : Type*) [CommRing R] (d j : ℕ) :
    (∑ i ∈ Finset.range (d + 1), (X : R[X]) ^ i).coeff j = if j < d + 1 then 1 else 0 := by
  induction d with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, pow_zero, coeff_one]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  | succ r ih =>
    rw [Finset.sum_range_succ, coeff_add, ih, coeff_X_pow]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · exact add_zero 1
    · omega
    · exact zero_add 1
    · omega
    · omega
    · exact add_zero 0

theorem not_irreducible_polySMod_two {n d : ℕ} (hd : 1 ≤ d) (hn : n = 2 * d) :
    ¬ Irreducible (polySMod (ZMod 2) n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hn, polySMod_zmod2_even]
  let Q : (ZMod 2)[X] := ∑ i ∈ Finset.range (d + 1), X ^ i
  have hcoeff : Q.coeff d = 1 := by
    dsimp [Q]
    rw [coeff_sum_X_pow]
    split_ifs with h
    · rfl
    · omega
  have hdeg : 1 ≤ Q.natDegree := by
    have hne : Q.coeff d ≠ 0 := by rw [hcoeff]; exact one_ne_zero
    exact le_trans hd (le_natDegree_of_ne_zero hne)
  have hnu : ¬ IsUnit Q := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  intro hirr
  change Irreducible (Q ^ 2) at hirr
  rw [sq] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu <;> exact hnu hu

/-! ### Cases 2 & 3: Odd prime $p$ with $p \mid (n + 1)$ or $p \mid (n + 2)$ -/

theorem not_irreducible_of_eval_one_zero {F : Type*} [Field F] {f : F[X]}
    (hdeg : 2 ≤ f.natDegree) (h1 : f.eval 1 = 0) :
    ¬ Irreducible f := by
  have hroot : f.IsRoot 1 := h1
  rcases dvd_iff_isRoot.mpr hroot with ⟨q, hfq⟩
  have hf_ne : f ≠ 0 := by
    intro hf0
    rw [hf0, natDegree_zero] at hdeg
    omega
  have hx1_ne : (X - C (1 : F)) ≠ 0 := X_sub_C_ne_zero 1
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hfq
    exact hf_ne hfq
  have hdeg_sum : f.natDegree = 1 + q.natDegree := by
    rw [hfq, natDegree_mul hx1_ne hq_ne, natDegree_X_sub_C]
  have hnu_x1 : ¬ IsUnit (X - C (1 : F)) := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at this
    omega
  have hnu_q : ¬ IsUnit q := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  intro hirr
  rcases hirr.isUnit_or_isUnit hfq with hu | hu
  · exact hnu_x1 hu
  · exact hnu_q hu

theorem two_le_natDegree_polySMod (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ (polySMod (ZMod p) n).natDegree := by
  by_cases hc : ((n : ZMod p) + 1) = 0
  · have hc_prev : (polySMod (ZMod p) n).coeff (n - 1) ≠ 0 := by
      rw [coeff_polySMod]
      split_ifs with h
      · have hcast : ((↑(n - 1) : ZMod p) + 1) = (n : ZMod p) := by
          have : (n - 1) + 1 = n := by omega
          calc
            ((↑(n - 1) : ZMod p) + 1) = (↑((n - 1) + 1) : ZMod p) := by push_cast; rfl
            _ = (n : ZMod p) := by rw [this]
        rw [hcast]
        intro hn0
        rw [hn0, zero_add] at hc
        exact one_ne_zero hc
      · omega
    have hle := le_natDegree_of_ne_zero hc_prev
    omega
  · have hc_top : (polySMod (ZMod p) n).coeff n ≠ 0 := by
      rw [coeff_polySMod]
      split_ifs with h
      · exact hc
      · omega
    have hle := le_natDegree_of_ne_zero hc_top
    omega

theorem zmod_two_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hge : 2 ≤ p := hp.two_le
  omega

theorem not_irreducible_of_n_add_one_or_two_eq_zero {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 3 ≤ n) (hzero : ((n : ZMod p) + 1) = 0 ∨ ((n : ZMod p) + 2) = 0) :
    ¬ Irreducible (polySMod (ZMod p) n) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp hp2
  have hprod : ((n : ZMod p) + 1) * ((n : ZMod p) + 2) = 0 := by
    rcases hzero with h1 | h2
    · rw [h1, zero_mul]
    · rw [h2, mul_zero]
  have heval2 := two_mul_eval_one_polySMod (ZMod p) n
  rw [hprod] at heval2
  have heval1 : (polySMod (ZMod p) n).eval 1 = 0 :=
    (mul_eq_zero.mp heval2).resolve_left h2_ne
  exact not_irreducible_of_eval_one_zero (two_le_natDegree_polySMod p hn) heval1

/-! ### Vandermonde, Cyclic Shift Sign, and Nodal Derivative Product -/

def vandermondeRange {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) : R :=
  ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j, (b i - b j)

theorem map_vandermondeRange {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) (b : ℕ → R) :
    φ (vandermondeRange m b) = vandermondeRange m (fun t => φ (b t)) := by
  simp [vandermondeRange, map_prod, map_sub]

theorem vandermondeRange_succ_sq {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    (vandermondeRange (m + 1) b) ^ 2 =
      (vandermondeRange m b) ^ 2 * (∏ i ∈ Finset.range m, (b i - b m)) ^ 2 := by
  unfold vandermondeRange
  rw [Finset.prod_range_succ, mul_pow]

theorem vandermondeRange_shift {R : Type*} [CommRing R] {m : ℕ} (b : ℕ → R)
    (hcyc : b (m + 1) = b 0) :
    vandermondeRange (m + 1) (fun t => b (t + 1)) = (-1 : R) ^ m * vandermondeRange (m + 1) b := by
  have hlhs : vandermondeRange (m + 1) (fun t => b (t + 1)) =
      (∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j, (b (i + 1) - b (j + 1))) *
        ((-1 : R) ^ m * ∏ i ∈ Finset.range m, (b 0 - b (i + 1))) := by
    unfold vandermondeRange
    rw [Finset.prod_range_succ]
    congr 1
    have hflip : ∀ i : ℕ, b (i + 1) - b (m + 1) = (-1 : R) * (b 0 - b (i + 1)) := by
      intro i
      rw [hcyc]
      ring
    simp_rw [hflip, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hrhs : vandermondeRange (m + 1) b =
      (∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j, (b (i + 1) - b (j + 1))) *
        (∏ j ∈ Finset.range m, (b 0 - b (j + 1))) := by
    unfold vandermondeRange
    rw [Finset.prod_range_succ', Finset.prod_range_zero, mul_one]
    have dinner : ∀ j : ℕ, ∏ i ∈ Finset.range (j + 1), (b i - b (j + 1)) =
        (∏ i ∈ Finset.range j, (b (i + 1) - b (j + 1))) * (b 0 - b (j + 1)) := by
      intro j
      exact Finset.prod_range_succ' (fun i => b i - b (j + 1)) j
    simp_rw [dinner, Finset.prod_mul_distrib]
  rw [hlhs, hrhs]
  ring

noncomputable def nodalPoly {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) : R[X] :=
  ∏ t ∈ Finset.range m, (X - C (b t))

theorem eval_nodalPoly {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) (x : R) :
    (nodalPoly m b).eval x = ∏ t ∈ Finset.range m, (x - b t) := by
  induction m with
  | zero =>
    simp [nodalPoly]
  | succ r ih =>
    unfold nodalPoly at ih ⊢
    rw [Finset.prod_range_succ, eval_mul, ih, eval_sub, eval_X, eval_C, Finset.prod_range_succ]

theorem eval_nodalPoly_eq_zero {R : Type*} [CommRing R] {m i : ℕ} (hi : i < m) (b : ℕ → R) :
    (nodalPoly m b).eval (b i) = 0 := by
  rw [eval_nodalPoly]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_self _)

theorem monic_nodalPoly {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    (nodalPoly m b).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem natDegree_nodalPoly {R : Type*} [CommRing R] [Nontrivial R] (m : ℕ) (b : ℕ → R) :
    (nodalPoly m b).natDegree = m := by
  unfold nodalPoly
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

noncomputable def nodalDerivProd {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) : R :=
  ∏ i ∈ Finset.range m, (nodalPoly m b).derivative.eval (b i)

theorem nodalDerivProd_succ {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    nodalDerivProd (m + 1) b =
      (-1 : R) ^ m * nodalDerivProd m b * (∏ i ∈ Finset.range m, (b i - b m)) ^ 2 := by
  have hpoly : nodalPoly (m + 1) b = nodalPoly m b * (X - C (b m)) := by
    unfold nodalPoly
    exact Finset.prod_range_succ _ m
  have hderiv : (nodalPoly (m + 1) b).derivative =
      (nodalPoly m b).derivative * (X - C (b m)) + nodalPoly m b := by
    rw [hpoly, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  unfold nodalDerivProd
  rw [Finset.prod_range_succ, hderiv]
  have hpre : ∏ i ∈ Finset.range m,
      ((nodalPoly m b).derivative * (X - C (b m)) + nodalPoly m b).eval (b i) =
      (∏ i ∈ Finset.range m, (nodalPoly m b).derivative.eval (b i)) *
        (∏ i ∈ Finset.range m, (b i - b m)) := by
    have hterm : ∀ i ∈ Finset.range m,
        ((nodalPoly m b).derivative * (X - C (b m)) + nodalPoly m b).eval (b i) =
          (nodalPoly m b).derivative.eval (b i) * (b i - b m) := by
      intro i hi
      rw [eval_add, eval_mul, eval_sub, eval_X, eval_C,
        eval_nodalPoly_eq_zero (Finset.mem_range.mp hi) b, add_zero]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  have hlast : ((nodalPoly m b).derivative * (X - C (b m)) + nodalPoly m b).eval (b m) =
      (-1 : R) ^ m * (∏ i ∈ Finset.range m, (b i - b m)) := by
    rw [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add, eval_nodalPoly]
    have hflip : ∀ t : ℕ, b m - b t = (-1 : R) * (b t - b m) := fun t => by ring
    simp_rw [hflip, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hpre, hlast]
  ring

theorem nodalDerivProd_four_mul {R : Type*} [CommRing R] (r : ℕ) (b : ℕ → R) :
    nodalDerivProd (4 * r) b = (vandermondeRange (4 * r) b) ^ 2 := by
  induction r with
  | zero =>
    simp [nodalDerivProd, vandermondeRange]
  | succ s ih =>
    have h4 : 4 * (s + 1) = 4 * s + 1 + 1 + 1 + 1 := by omega
    rw [h4, nodalDerivProd_succ, nodalDerivProd_succ, nodalDerivProd_succ, nodalDerivProd_succ,
      vandermondeRange_succ_sq, vandermondeRange_succ_sq, vandermondeRange_succ_sq,
      vandermondeRange_succ_sq, ih]
    have hsign : (-1 : R) ^ (4 * s + 1 + 1 + 1) * (-1 : R) ^ (4 * s + 1 + 1) *
        (-1 : R) ^ (4 * s + 1) * (-1 : R) ^ (4 * s) = 1 := by
      calc
        (-1 : R) ^ (4 * s + 1 + 1 + 1) * (-1 : R) ^ (4 * s + 1 + 1) *
            (-1 : R) ^ (4 * s + 1) * (-1 : R) ^ (4 * s)
          = (-1 : R) ^ ((4 * s + 1 + 1 + 1) + (4 * s + 1 + 1) + (4 * s + 1) + 4 * s) := by
              simp only [← pow_add, add_assoc]
        _ = ((-1 : R) ^ 2) ^ (8 * s + 3) := by
              rw [← pow_mul]
              congr 1
              omega
        _ = 1 := by norm_num
    calc
      (-1 : R) ^ (4 * s + 1 + 1 + 1) *
          ((-1 : R) ^ (4 * s + 1 + 1) *
            ((-1 : R) ^ (4 * s + 1) *
              ((-1 : R) ^ (4 * s) * vandermondeRange (4 * s) b ^ 2 *
                (∏ i ∈ Finset.range (4 * s), (b i - b (4 * s))) ^ 2) *
              (∏ i ∈ Finset.range (4 * s + 1), (b i - b (4 * s + 1))) ^ 2) *
            (∏ i ∈ Finset.range (4 * s + 1 + 1), (b i - b (4 * s + 1 + 1))) ^ 2) *
          (∏ i ∈ Finset.range (4 * s + 1 + 1 + 1), (b i - b (4 * s + 1 + 1 + 1))) ^ 2
        = ((-1 : R) ^ (4 * s + 1 + 1 + 1) * (-1 : R) ^ (4 * s + 1 + 1) *
            (-1 : R) ^ (4 * s + 1) * (-1 : R) ^ (4 * s)) *
          (vandermondeRange (4 * s) b ^ 2 *
            (∏ i ∈ Finset.range (4 * s), (b i - b (4 * s))) ^ 2 *
            (∏ i ∈ Finset.range (4 * s + 1), (b i - b (4 * s + 1))) ^ 2 *
            (∏ i ∈ Finset.range (4 * s + 1 + 1), (b i - b (4 * s + 1 + 1))) ^ 2 *
            (∏ i ∈ Finset.range (4 * s + 1 + 1 + 1), (b i - b (4 * s + 1 + 1 + 1))) ^ 2) := by
              ring
      _ = _ := by rw [hsign, one_mul]

/-! ### Unique Factorization from Distinct Roots over a Field -/

theorem eq_C_mul_nodalPoly_of_roots {L : Type*} [Field L] {fL : L[X]} {n : ℕ} {c : L} {b : ℕ → L}
    (hdeg : fL.natDegree ≤ n) (hcoeff : fL.coeff n = c)
    (hroots : ∀ i < n, fL.eval (b i) = 0)
    (hdist : ∀ i j, i < j → j < n → b i ≠ b j) :
    fL = C c * nodalPoly n b := by
  classical
  let g : L[X] := C c * nodalPoly n b
  suffices hsub : fL - g = 0 from sub_eq_zero.mp hsub
  by_contra h_ne
  have hg_deg : g.natDegree ≤ n := by
    calc
      g.natDegree ≤ (nodalPoly n b).natDegree := natDegree_C_mul_le c (nodalPoly n b)
      _ = n := natDegree_nodalPoly n b
  have hh_le : (fL - g).natDegree ≤ n := by
    calc
      (fL - g).natDegree ≤ max fL.natDegree g.natDegree := natDegree_sub_le fL g
      _ ≤ n := max_le hdeg hg_deg
  have hg_coeff : g.coeff n = c := by
    dsimp [g]
    rw [coeff_C_mul]
    have hmon := monic_nodalPoly n b
    have hnd := natDegree_nodalPoly n b
    have hlc : (nodalPoly n b).coeff n = 1 := by
      calc
        (nodalPoly n b).coeff n = (nodalPoly n b).coeff (nodalPoly n b).natDegree := by
          congr 1
          exact hnd.symm
        _ = (nodalPoly n b).leadingCoeff := rfl
        _ = 1 := hmon.leadingCoeff
    rw [hlc, mul_one]
  have hh_coeff : (fL - g).coeff n = 0 := by
    rw [coeff_sub, hcoeff, hg_coeff, sub_self]
  have hh_lt : (fL - g).natDegree < n := by
    apply lt_of_le_of_ne hh_le
    intro heq
    have hlc_ne : (fL - g).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h_ne
    rw [← coeff_natDegree, heq] at hlc_ne
    exact hlc_ne hh_coeff
  have hinj : Set.InjOn b (Finset.range n) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hdist i j hlt hj)
    · rfl
    · exact absurd hij.symm (hdist j i hgt hi)
  let S : Finset L := (Finset.range n).image b
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hS_sub : S.val ⊆ (fL - g).roots := by
    intro x hx
    rw [← Finset.mem_def] at hx
    dsimp [S] at hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [mem_roots h_ne, IsRoot.def, eval_sub, hroots i hi_lt]
    dsimp [g]
    rw [eval_mul, eval_C, eval_nodalPoly_eq_zero hi_lt b, mul_zero, sub_zero]
  have hcard_le := card_le_degree_of_subset_roots hS_sub
  omega

/-! ### Iterated Frobenius and `AdjoinRoot` Root Distinctness -/

def iterFrob (L : Type*) [CommRing L] (p : ℕ) [ExpChar L p] : ℕ → (L →+* L)
  | 0 => RingHom.id L
  | r + 1 => (frobenius L p).comp (iterFrob L p r)

theorem iterFrob_apply {L : Type*} [CommRing L] (p : ℕ) [ExpChar L p] (r : ℕ) (x : L) :
    iterFrob L p r x = x ^ (p ^ r) := by
  induction r with
  | zero =>
    simp [iterFrob]
  | succ m ih =>
    rw [iterFrob, RingHom.comp_apply, ih, frobenius_def, ← pow_mul, ← pow_succ]

theorem pow_p_pow_inj {L : Type*} [Field L] (p : ℕ) [ExpChar L p] :
    ∀ t : ℕ, Function.Injective (fun x : L => x ^ (p ^ t))
  | 0 => by
    intro x y hxy
    simpa using hxy
  | r + 1 => by
    intro x y hxy
    dsimp only at hxy
    rw [pow_succ, pow_mul, pow_mul] at hxy
    have hstep : x ^ (p ^ r) = y ^ (p ^ r) := frobenius_inj L p hxy
    exact pow_p_pow_inj p r hstep

theorem adjoinRoot_fintype_card (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hf0 : f ≠ 0) :
    ∃ inst : Fintype (AdjoinRoot f), @Fintype.card (AdjoinRoot f) inst = p ^ f.natDegree := by
  let pb := AdjoinRoot.powerBasis hf0
  let e : AdjoinRoot f ≃ (Fin pb.dim → ZMod p) := pb.basis.equivFun.toEquiv
  let inst : Fintype (AdjoinRoot f) := Fintype.ofEquiv (Fin pb.dim → ZMod p) e.symm
  refine ⟨inst, ?_⟩
  have hcard : @Fintype.card (AdjoinRoot f) inst = Fintype.card (Fin pb.dim → ZMod p) :=
    Fintype.card_congr e
  rw [hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin, AdjoinRoot.powerBasis_dim]

theorem adjoinRoot_frobenius_roots_distinct {p n : ℕ} (hp : p.Prime) [Fact p.Prime]
    {f : (ZMod p)[X]} [Fact (Irreducible f)] (hf0 : f ≠ 0) (hdeg : f.natDegree = n) :
    let L := AdjoinRoot f
    let α : L := AdjoinRoot.root f
    ∀ i j : ℕ, i < j → j < n → α ^ (p ^ i) ≠ α ^ (p ^ j) := by
  intro L α i j hij hjn heq
  have hchar : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have : ExpChar L p := ExpChar.prime hp
  let m : ℕ := j - i
  have hm_pos : 0 < m := by omega
  have hm_lt : m < n := by omega
  have hj_eq : j = m + i := by omega
  have hpow_eq : (α ^ (p ^ m)) ^ (p ^ i) = α ^ (p ^ i) := by
    rw [← pow_mul, ← pow_add, ← hj_eq]
    exact heq.symm
  have hα_fix : α ^ (p ^ m) = α := pow_p_pow_inj p i hpow_eq
  let ψ : L →+* L := iterFrob L p m
  have hψ_α : ψ α = α := by
    dsimp [ψ]
    rw [iterFrob_apply]
    exact hα_fix
  have hψ_all : ∀ x : L, ψ x = x := by
    intro x
    refine AdjoinRoot.induction_on f x ?_
    intro q
    refine Polynomial.induction_on q ?_ ?_ ?_
    · intro a
      rw [← ZMod.natCast_zmod_val a, C_eq_natCast, map_natCast, map_natCast]
    · intro q₁ q₂ h₁ h₂
      rw [map_add, map_add, h₁, h₂]
    · intro r a ih
      have hsplit : C a * (X : (ZMod p)[X]) ^ (r + 1) = (C a * X ^ r) * X := by
        rw [pow_succ, ← mul_assoc]
      rw [hsplit, map_mul, map_mul, ih]
      have hmkX : AdjoinRoot.mk f X = α := rfl
      rw [hmkX, hψ_α]
  rcases adjoinRoot_fintype_card p f hf0 with ⟨inst, hcard⟩
  let M : ℕ := p ^ m
  have hM_gt1 : 1 < M := one_lt_pow₀ hp.one_lt (by omega)
  let g : L[X] := X ^ M - X
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hc1 : g.coeff 1 = -1 := by
      change (X ^ M - X : L[X]).coeff 1 = -1
      rw [coeff_sub, coeff_X_pow, coeff_X_one]
      split_ifs with h1M
      · omega
      · simp
    rw [hg0, coeff_zero] at hc1
    exact neg_ne_zero.mpr one_ne_zero hc1.symm
  have hg_deg : g.natDegree ≤ M := by
    dsimp [g]
    calc
      (X ^ M - X : L[X]).natDegree ≤ max (X ^ M : L[X]).natDegree (X : L[X]).natDegree :=
        natDegree_sub_le _ _
      _ ≤ M := by
        rw [natDegree_X_pow, natDegree_X]
        omega
  let U : Finset L := @Finset.univ L inst
  have hU_sub : U.val ⊆ g.roots := by
    intro x _
    rw [mem_roots hg_ne, IsRoot.def]
    dsimp [g]
    rw [eval_sub, eval_pow, eval_X]
    have hx_pow : x ^ M = x := by
      rw [← iterFrob_apply p m x]
      exact hψ_all x
    rw [hx_pow, sub_self]
  have hcard_le : U.card ≤ g.natDegree := card_le_degree_of_subset_roots hU_sub
  have hU_card : U.card = p ^ n := by
    have hu : U.card = @Fintype.card (AdjoinRoot f) inst := @Finset.card_univ (AdjoinRoot f) inst
    rw [hu, hcard, hdeg]
  have hpow_lt : M < p ^ n := Nat.pow_lt_pow_right hp.one_lt hm_lt
  omega

/-! ### Case 4: Odd prime $p$ with $p \nmid (n + 1)$ and $p \nmid (n + 2)$ -/

theorem prod_range_even_neg {R : Type*} [CommRing R] (d : ℕ) (u : ℕ → R) :
    (∏ i ∈ Finset.range (2 * d), (- u i)) = ∏ i ∈ Finset.range (2 * d), u i := by
  have hneg : ∀ i : ℕ, - u i = (-1 : R) * u i := fun i => by ring
  simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have h1 : (-1 : R) ^ (2 * d) = 1 := by
    rw [pow_mul]
    norm_num
  rw [h1, one_mul]

theorem nat_square_relation {k n d : ℕ} (hk : 0 < k) (hn : n = 8 * k * (k + 1))
    (hd : d = 4 * k * (k + 1)) :
    (n + 2) * (2 * (2 * k + 1) * (n + 2) ^ (d - 1)) ^ 2 = 2 * (n + 2) ^ n := by
  have hd_ge : 1 ≤ d := by
    rw [hd]
    nlinarith
  have hn_2d : n = 2 * d := by
    rw [hn, hd]
    ring
  have hn2 : 2 * (2 * k + 1) ^ 2 = n + 2 := by
    rw [hn]
    ring
  have hexp : 1 + 1 + 2 * (d - 1) = n := by omega
  calc
    (n + 2) * (2 * (2 * k + 1) * (n + 2) ^ (d - 1)) ^ 2
      = 2 * (n + 2) * (2 * (2 * k + 1) ^ 2) * ((n + 2) ^ (d - 1)) ^ 2 := by ring
    _ = 2 * (n + 2) * (n + 2) * (n + 2) ^ ((d - 1) * 2) := by rw [hn2, ← pow_mul]
    _ = 2 * ((n + 2) ^ 1 * (n + 2) ^ 1 * (n + 2) ^ (2 * (d - 1))) := by
          rw [pow_one, Nat.mul_comm (d - 1) 2]
          ring
    _ = 2 * (n + 2) ^ (1 + 1 + 2 * (d - 1)) := by
          simp only [← pow_add, add_assoc]
    _ = 2 * (n + 2) ^ n := by rw [hexp]

theorem cast_square_relation (R : Type*) [CommRing R] {k n d : ℕ} (hk : 0 < k)
    (hn : n = 8 * k * (k + 1)) (hd : d = 4 * k * (k + 1)) :
    ((n : R) + 2) * (((2 * (2 * k + 1) * (n + 2) ^ (d - 1) : ℕ) : R)) ^ 2 =
      2 * ((n : R) + 2) ^ n := by
  let M : ℕ := 2 * (2 * k + 1) * (n + 2) ^ (d - 1)
  calc
    ((n : R) + 2) * (M : R) ^ 2 = (((n + 2) * M ^ 2 : ℕ) : R) := by push_cast; rfl
    _ = ((2 * (n + 2) ^ n : ℕ) : R) := by rw [nat_square_relation hk hn hd]
    _ = 2 * ((n : R) + 2) ^ n := by push_cast; rfl

theorem not_irreducible_case4 {k n p : ℕ} (hk : 0 < k) (hn : n = 8 * k * (k + 1))
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hn1 : ((n : ZMod p) + 1) ≠ 0) (hn2 : ((n : ZMod p) + 2) ≠ 0) :
    ¬ Irreducible (polySMod (ZMod p) n) := by
  have : Fact p.Prime := ⟨hp⟩
  let F := ZMod p
  let f : F[X] := polySMod F n
  intro hf
  have : Fact (Irreducible f) := ⟨hf⟩
  have hf_coeff_n : f.coeff n = ((n : F) + 1) := by
    dsimp [f]
    rw [coeff_polySMod]
    split_ifs with h
    · rfl
    · omega
  have hf_deg : f.natDegree = n :=
    le_antisymm (natDegree_polySMod_le F n) (le_natDegree_of_ne_zero (by rw [hf_coeff_n]; exact hn1))
  let L := AdjoinRoot f
  have hchar : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have : ExpChar L p := ExpChar.prime hp
  let α : L := AdjoinRoot.root f
  let b : ℕ → L := fun t => α ^ (p ^ t)
  let fL : L[X] := polySMod L n
  have hfL_map : f.map (algebraMap F L) = fL := map_polySMod (algebraMap F L) n
  have hα_root : fL.eval α = 0 := by
    rw [← hfL_map, eval_map]
    exact AdjoinRoot.eval₂_root f
  have hb_pow : ∀ t : ℕ, (b t) ^ p = b (t + 1) := by
    intro t
    dsimp [b]
    rw [← pow_mul, ← pow_succ]
  have hb_roots : ∀ t : ℕ, fL.eval (b t) = 0 := by
    intro t
    induction t with
    | zero =>
      simpa [b] using hα_root
    | succ r ih =>
      rw [← hb_pow r]
      change fL.eval (frobenius L p (b r)) = 0
      rw [← map_eval_polySMod (frobenius L p) n (b r), ih, map_zero]
  rcases adjoinRoot_fintype_card p f hf.ne_zero with ⟨instL, hcardL⟩
  have hb_cyc : b n = b 0 := by
    dsimp [b]
    rw [pow_one, ← hf_deg, ← hcardL]
    exact @FiniteField.pow_card L _ instL α
  have hb_dist : ∀ i j : ℕ, i < j → j < n → b i ≠ b j :=
    adjoinRoot_frobenius_roots_distinct hp hf.ne_zero hf_deg
  have hfL_coeff_n : fL.coeff n = ((n : L) + 1) := by
    dsimp [fL]
    rw [coeff_polySMod]
    split_ifs with h
    · rfl
    · omega
  have hfL_fac : fL = C ((n : L) + 1) * nodalPoly n b :=
    eq_C_mul_nodalPoly_of_roots (natDegree_polySMod_le L n) hfL_coeff_n
      (fun i _ => hb_roots i) hb_dist
  let d : ℕ := 4 * k * (k + 1)
  have hd_pos : 1 ≤ d := by dsimp [d]; nlinarith
  have hn_2d : n = 2 * d := by rw [hn]; dsimp [d]; ring
  have hn_4 : n = 4 * (2 * k * (k + 1)) := by rw [hn]; ring
  let Δ : L := vandermondeRange n b
  have hderiv_prod : (∏ i ∈ Finset.range n, fL.derivative.eval (b i)) =
      ((n : L) + 1) ^ n * Δ ^ 2 := by
    have h1 : fL.derivative = C ((n : L) + 1) * (nodalPoly n b).derivative := by
      rw [hfL_fac, derivative_C_mul]
    have h2 : ∀ i : ℕ, fL.derivative.eval (b i) =
        ((n : L) + 1) * (nodalPoly n b).derivative.eval (b i) := by
      intro i
      rw [h1, eval_mul, eval_C]
    simp_rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    change nodalDerivProd n b = (vandermondeRange n b) ^ 2
    rw [hn_4]
    exact nodalDerivProd_four_mul (2 * k * (k + 1)) b
  have hroot_deriv : ∀ i < n,
      (b i - 1) * fL.derivative.eval (b i) = (((n : L) + 1) * ((n : L) + 2)) * (b i) ^ n := by
    intro i _
    have hid := congrArg (Polynomial.eval (b i)) (deriv_ident_polySMod L n)
    have hroot_i : (polySMod L n).eval (b i) = 0 := hb_roots i
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_pow, eval_natCast, eval_ofNat,
      hroot_i, mul_zero, zero_add] at hid
    exact hid
  have hprod_rel :
      (∏ i ∈ Finset.range n, (b i - 1)) * (∏ i ∈ Finset.range n, fL.derivative.eval (b i)) =
        (((n : L) + 1) * ((n : L) + 2)) ^ n * (∏ i ∈ Finset.range n, b i) ^ n := by
    rw [← Finset.prod_mul_distrib]
    have hcongr : ∏ i ∈ Finset.range n, ((b i - 1) * fL.derivative.eval (b i)) =
        ∏ i ∈ Finset.range n, ((((n : L) + 1) * ((n : L) + 2)) * (b i) ^ n) :=
      Finset.prod_congr rfl (fun i hi => hroot_deriv i (Finset.mem_range.mp hi))
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow]
  have hn1_L : ((n : L) + 1) ≠ 0 := by
    have hmap : algebraMap F L ((n : F) + 1) = (n : L) + 1 := by
      rw [map_add, map_natCast, map_one]
    rw [← hmap]
    exact (map_ne_zero (algebraMap F L)).mpr hn1
  have hn2_L : ((n : L) + 2) ≠ 0 := by
    have hmap : algebraMap F L ((n : F) + 2) = (n : L) + 2 := by
      rw [map_add, map_natCast, map_ofNat]
    rw [← hmap]
    exact (map_ne_zero (algebraMap F L)).mpr hn2
  have h2_L : (2 : L) ≠ 0 := by
    have hmap : algebraMap F L (2 : F) = (2 : L) := map_ofNat (algebraMap F L) 2
    rw [← hmap]
    exact (map_ne_zero (algebraMap F L)).mpr (zmod_two_ne_zero hp hp2)
  have hprod_sub_one : 2 * (∏ i ∈ Finset.range n, (b i - 1)) = (n : L) + 2 := by
    have he1 := two_mul_eval_one_polySMod L n
    change 2 * fL.eval 1 = ((n : L) + 1) * ((n : L) + 2) at he1
    rw [hfL_fac, eval_mul, eval_C, eval_nodalPoly] at he1
    have hflip : (∏ t ∈ Finset.range n, (1 - b t)) = ∏ t ∈ Finset.range n, (b t - 1) := by
      have : (∏ t ∈ Finset.range n, (1 - b t)) = ∏ t ∈ Finset.range n, (- (b t - 1)) :=
        Finset.prod_congr rfl (fun t _ => by ring)
      rw [this, hn_2d]
      exact prod_range_even_neg d (fun t => b t - 1)
    rw [hflip] at he1
    apply mul_left_cancel₀ hn1_L
    linear_combination he1
  have hprod_zero_pow : ((n : L) + 1) ^ n * (∏ i ∈ Finset.range n, b i) ^ n = 1 := by
    have he0 := eval_zero_polySMod L n
    change fL.eval 0 = 1 at he0
    rw [hfL_fac, eval_mul, eval_C, eval_nodalPoly] at he0
    have hflip : (∏ t ∈ Finset.range n, (0 - b t)) = ∏ t ∈ Finset.range n, b t := by
      have : (∏ t ∈ Finset.range n, (0 - b t)) = ∏ t ∈ Finset.range n, (- b t) :=
        Finset.prod_congr rfl (fun t _ => by ring)
      rw [this, hn_2d]
      exact prod_range_even_neg d b
    rw [hflip] at he0
    calc
      ((n : L) + 1) ^ n * (∏ i ∈ Finset.range n, b i) ^ n
        = (((n : L) + 1) * ∏ i ∈ Finset.range n, b i) ^ n := (mul_pow _ _ _).symm
      _ = 1 ^ n := by rw [he0]
      _ = 1 := one_pow n
  let A : L := ((n : L) + 1) ^ d * Δ
  let M : ℕ := 2 * (2 * k + 1) * (n + 2) ^ (d - 1)
  let B : L := (M : L)
  have hM_rel_L : ((n : L) + 2) * B ^ 2 = 2 * ((n : L) + 2) ^ n :=
    cast_square_relation L hk hn rfl
  have hAB_sq : A ^ 2 = B ^ 2 := by
    have hfactor_ne : ((n : L) + 2) * ((n : L) + 1) ^ n ≠ 0 :=
      mul_ne_zero hn2_L (pow_ne_zero n hn1_L)
    apply mul_left_cancel₀ hfactor_ne
    have hlhs : ((n : L) + 2) * ((n : L) + 1) ^ n * A ^ 2 =
        2 * ((n : L) + 1) ^ n * ((n : L) + 2) ^ n := by
      have hd2 : d * 2 = n := by omega
      calc
        ((n : L) + 2) * ((n : L) + 1) ^ n * A ^ 2
          = (2 * ∏ i ∈ Finset.range n, (b i - 1)) * ((n : L) + 1) ^ n *
              ((((n : L) + 1) ^ d) ^ 2 * Δ ^ 2) := by
                dsimp [A]
                rw [← hprod_sub_one, mul_pow]
        _ = 2 * ((n : L) + 1) ^ n *
              ((∏ i ∈ Finset.range n, (b i - 1)) * (((n : L) + 1) ^ n * Δ ^ 2)) := by
                rw [← pow_mul, hd2]
                ring
        _ = 2 * ((n : L) + 1) ^ n *
              ((∏ i ∈ Finset.range n, (b i - 1)) *
                (∏ i ∈ Finset.range n, fL.derivative.eval (b i))) := by
                rw [hderiv_prod]
        _ = 2 * ((n : L) + 1) ^ n *
              ((((n : L) + 1) * ((n : L) + 2)) ^ n * (∏ i ∈ Finset.range n, b i) ^ n) := by
                rw [hprod_rel]
        _ = 2 * ((n : L) + 1) ^ n * ((n : L) + 2) ^ n *
              (((n : L) + 1) ^ n * (∏ i ∈ Finset.range n, b i) ^ n) := by
                rw [mul_pow]
                ring
        _ = 2 * ((n : L) + 1) ^ n * ((n : L) + 2) ^ n := by
                rw [hprod_zero_pow, mul_one]
    have hrhs : ((n : L) + 2) * ((n : L) + 1) ^ n * B ^ 2 =
        2 * ((n : L) + 1) ^ n * ((n : L) + 2) ^ n := by
      calc
        ((n : L) + 2) * ((n : L) + 1) ^ n * B ^ 2
          = ((n : L) + 1) ^ n * (((n : L) + 2) * B ^ 2) := by ring
        _ = ((n : L) + 1) ^ n * (2 * ((n : L) + 2) ^ n) := by rw [hM_rel_L]
        _ = 2 * ((n : L) + 1) ^ n * ((n : L) + 2) ^ n := by ring
    exact hlhs.trans hrhs.symm
  have hnat_pow_p : ∀ N : ℕ, (N : L) ^ p = (N : L) := by
    intro N
    have hmap : algebraMap F L (N : F) = (N : L) := map_natCast _ N
    rw [← hmap, ← map_pow, ZMod.pow_card]
  have hB_pow : B ^ p = B := hnat_pow_p M
  have hΔ_pow : Δ ^ p = -Δ := by
    have hmap := map_vandermondeRange (frobenius L p) n b
    simp only [frobenius_def, hb_pow] at hmap
    dsimp [Δ]
    rw [hmap]
    have hm1 : (n - 1) + 1 = n := by omega
    have hcyc' : b ((n - 1) + 1) = b 0 := by rw [hm1]; exact hb_cyc
    rw [← hm1, vandermondeRange_shift b hcyc']
    have hodd : (-1 : L) ^ (n - 1) = -1 := by
      have hn_odd : n - 1 = 2 * (d - 1) + 1 := by omega
      rw [hn_odd, pow_add, pow_mul]
      norm_num
    rw [hodd, neg_one_mul]
  have hA_pow : A ^ p = -A := by
    dsimp [A]
    rw [mul_pow]
    have hc_nat : ((n : L) + 1) ^ d = (((n + 1) ^ d : ℕ) : L) := by push_cast; rfl
    rw [hc_nat, hnat_pow_p, ← hc_nat, hΔ_pow, mul_neg]
  have h2B_zero : (2 : L) * B = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hAB_sq with hEq | hNeg
    · have h1 : -B = B := by
        calc
          -B = -A := by rw [hEq]
          _ = A ^ p := hA_pow.symm
          _ = B ^ p := by rw [hEq]
          _ = B := hB_pow
      linear_combination -h1
    · have hsum : A + B = 0 := by linear_combination hNeg
      have hfrob : (A + B) ^ p = 0 := by rw [hsum, zero_pow hp.ne_zero]
      have hfrob_add : (A + B) ^ p = A ^ p + B ^ p := by
        change frobenius L p (A + B) = frobenius L p A + frobenius L p B
        exact map_add _ A B
      rw [hfrob_add, hA_pow, hB_pow, hNeg] at hfrob
      linear_combination hfrob
  have hB_ne : B ≠ 0 := by
    intro hB0
    rw [hB0, sq, mul_zero, mul_zero] at hM_rel_L
    exact mul_ne_zero h2_L (pow_ne_zero n hn2_L) hM_rel_L.symm
  exact mul_ne_zero h2_L hB_ne h2B_zero

/-! ### Main Theorem (`conjecture_4` `⟸` Direction) -/

/-- For every positive integer $k$ and $n = 8 k (k + 1)$, the polynomial
$s_n(x) = \sum_{j=0}^n (j+1) x^j$ is reducible modulo every prime $p$. -/
theorem conjecture_4_mpr (n : ℕ) (_hn : 1 ≤ n) :
    (∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) →
      ∀ p : ℕ, p.Prime → ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod p)) (polyS n)) := by
  rintro ⟨k, hk, hnk⟩ p hp
  rw [map_polyS]
  by_cases hp2 : p = 2
  · subst hp2
    have hd : 1 ≤ 4 * k * (k + 1) := by nlinarith
    have hn_even : n = 2 * (4 * k * (k + 1)) := by rw [hnk]; ring
    exact not_irreducible_polySMod_two hd hn_even
  · have hn_ge3 : 3 ≤ n := by nlinarith
    by_cases hn1 : ((n : ZMod p) + 1) = 0
    · exact not_irreducible_of_n_add_one_or_two_eq_zero hp hp2 hn_ge3 (Or.inl hn1)
    · by_cases hn2 : ((n : ZMod p) + 2) = 0
      · exact not_irreducible_of_n_add_one_or_two_eq_zero hp hp2 hn_ge3 (Or.inr hn2)
      · exact not_irreducible_case4 hk hnk hp hp2 hn1 hn2

/-- Alias matching the `FormalConjectures` `.variants.if_dir` naming convention. -/
theorem conjecture_4.variants.if_dir (n : ℕ) (hn : 1 ≤ n) :
    (∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) →
      ∀ p : ℕ, p.Prime → ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod p)) (polyS n)) :=
  conjecture_4_mpr n hn

end OeisA217785
