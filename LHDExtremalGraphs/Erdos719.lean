/-
Copyright 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2025-2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Erdős Problem 719 — Verified Variants ($r = 2$ and $n \le r + 2$)

Standalone kernel-verified formalization of Part 1 (`Erdos719`) reproducing the exact definitions
from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean` verbatim:
- `Erdos719.quarter_sq_le_cliqueExtremalNumber_two_three`
- `Erdos719.erdos_719.variants.two` (Erdős–Goodman–Pósa 1966 / Bollobás 1976)
- `Erdos719.erdos_719.variants.codim_le_two` ($\forall r \ge 2, \forall n \le r + 2$)
-/

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- A copy of the complete `r`-uniform hypergraph on `k` vertices. -/
def ContainsCompleteHypergraph (H : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H

/-- Partition into complete `r`-graphs with either `r` or `r+1` vertices. -/
def IsCompleteHypergraphDecomposition (H : Finset (Finset V)) (r : ℕ)
    (D : Finset (Finset V)) : Prop :=
  (∀ S ∈ D, S.card = r ∨ S.card = r + 1) ∧
    H = D.biUnion (fun S ↦ S.powersetCard r) ∧
    (D : Set (Finset V)).Pairwise fun S T ↦ Disjoint (S.powersetCard r) (T.powersetCard r)

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding a complete uniform hypergraph. -/
noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsCompleteHypergraph r k

end Hypergraph

namespace Erdos719

open scoped BigOperators

/-! ### General Helper Lemmas -/

open scoped Classical in
private lemma le_extremalNumber_of_witness {n r : ℕ}
    {P : Finset (Finset (Fin n)) → Prop}
    {H₀ : Finset (Finset (Fin n))}
    (h_sub : H₀ ⊆ (Finset.univ : Finset (Fin n)).powersetCard r)
    (hP : P H₀) :
    H₀.card ≤ Hypergraph.extremalNumber n r P := by
  unfold Hypergraph.extremalNumber
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h_sub, hP⟩)

private lemma le_cliqueExtremalNumber_of_witness {n r k : ℕ}
    {H₀ : Finset (Finset (Fin n))}
    (h_sub : H₀ ⊆ (Finset.univ : Finset (Fin n)).powersetCard r)
    (h_free : ¬ H₀.ContainsCompleteHypergraph r k) :
    H₀.card ≤ Hypergraph.cliqueExtremalNumber n r k :=
  le_extremalNumber_of_witness h_sub h_free

private lemma powersetCard_eq_singleton_of_card {V : Type*}
    {S : Finset V} {r : ℕ} (hS : S.card = r) :
    S.powersetCard r = {S} := by
  ext T
  simp only [Finset.mem_powersetCard, Finset.mem_singleton]
  constructor
  · rintro ⟨hTS, hT⟩
    exact Finset.eq_of_subset_of_card_le hTS (by omega)
  · rintro rfl
    exact ⟨Finset.Subset.refl T, hS⟩

private lemma decomp_self_of_isUniform {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {r : ℕ} (hH : H.IsUniform r) :
    H.IsCompleteHypergraphDecomposition r H := by
  refine ⟨fun S hS ↦ Or.inl (hH S hS), ?_, ?_⟩
  · ext e
    simp only [Finset.mem_biUnion]
    constructor
    · intro he
      exact ⟨e, he, by rw [powersetCard_eq_singleton_of_card (hH e he)]; simp⟩
    · rintro ⟨S, hS, heS⟩
      rw [powersetCard_eq_singleton_of_card (hH S hS), Finset.mem_singleton] at heS
      rwa [heS]
  · intro S hS T hT hST
    rw [powersetCard_eq_singleton_of_card (hH S hS), powersetCard_eq_singleton_of_card (hH T hT)]
    exact Finset.disjoint_singleton.mpr hST

private lemma subset_univ_powersetCard_of_isUniform {n r : ℕ}
    {H : Finset (Finset (Fin n))} (hH : H.IsUniform r) :
    H ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
  intro e he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hH e he⟩

private lemma eq_pair_of_card_two_of_mem {V : Type*} [DecidableEq V]
    {f : Finset V} (hf : f.card = 2) {v : V} (hv : v ∈ f) :
    ∃ w, w ≠ v ∧ f = {v, w} := by
  rcases Finset.card_eq_two.mp hf with ⟨a, b, hab, rfl⟩
  rcases Finset.mem_insert.mp hv with h | hvb
  · subst h
    exact ⟨b, hab.symm, rfl⟩
  · rw [Finset.mem_singleton.mp hvb]
    exact ⟨a, hab, Finset.pair_comm a b⟩

private lemma card_inter_pair {V : Type*} [DecidableEq V]
    (Z : Finset V) {a b : V} (hab : a ≠ b) :
    (Z ∩ {a, b}).card = (if a ∈ Z then 1 else 0) + (if b ∈ Z then 1 else 0) := by
  by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
  · have h_eq : Z ∩ {a, b} = {a, b} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl | rfl) <;> exact ⟨by assumption, by simp⟩
    rw [h_eq, Finset.card_pair hab]
    simp [ha, hb]
  · have h_eq : Z ∩ {a, b} = {a} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxZ, rfl | rfl⟩
        · rfl
        · exact False.elim (hb hxZ)
      · rintro rfl
        exact ⟨ha, Or.inl rfl⟩
    rw [h_eq, Finset.card_singleton]
    simp [ha, hb]
  · have h_eq : Z ∩ {a, b} = {b} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxZ, rfl | rfl⟩
        · exact False.elim (ha hxZ)
        · rfl
      · rintro rfl
        exact ⟨hb, Or.inr rfl⟩
    rw [h_eq, Finset.card_singleton]
    simp [ha, hb]
  · have h_eq : Z ∩ {a, b} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false]
      rintro ⟨hxZ, rfl | rfl⟩
      · exact ha hxZ
      · exact hb hxZ
    rw [h_eq, Finset.card_empty]
    simp [ha, hb]

/-! ### Balanced Bipartite Lower Bound for $r = 2, k = 3$ -/

/-- Explicit balanced complete bipartite witness showing $\lfloor n^2 / 4 \rfloor \le \mathrm{ex}_2(n; K_3)$. -/
theorem quarter_sq_le_cliqueExtremalNumber_two_three (n : ℕ) :
    n ^ 2 / 4 ≤ Hypergraph.cliqueExtremalNumber n 2 3 := by
  let A : Finset (Fin n) :=
    (Finset.univ : Finset (Fin (n / 2))).map
      ⟨Fin.castLE (Nat.div_le_self n 2), Fin.castLE_injective _⟩
  let B : Finset (Fin n) := Finset.univ \ A
  have hA_card : A.card = n / 2 := by
    simp [A]
  have hB_card : B.card = n - n / 2 := by
    have h_add : B.card + A.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have huniv : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    omega
  let pairFn : Fin n × Fin n → Finset (Fin n) := fun p ↦ {p.1, p.2}
  let H_bip : Finset (Finset (Fin n)) := (A ×ˢ B).image pairFn
  have h_inj : Set.InjOn pairFn ((A ×ˢ B : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    intro p₁ hp₁ p₂ hp₂ h_eq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨ha₂, hb₂⟩
    have hb₁_notA : p₁.2 ∉ A := (Finset.mem_sdiff.mp hb₁).2
    have hb₂_notA : p₂.2 ∉ A := (Finset.mem_sdiff.mp hb₂).2
    have hp₁1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by
      change p₁.1 ∈ pairFn p₂
      rw [← h_eq]
      simp [pairFn]
    have h1 : p₁.1 = p₂.1 := by
      rcases Finset.mem_insert.mp hp₁1 with h | h
      · exact h
      · rw [Finset.mem_singleton] at h
        exact False.elim (hb₂_notA (h ▸ ha₁))
    have hp₁2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by
      change p₁.2 ∈ pairFn p₂
      rw [← h_eq]
      simp [pairFn]
    have h2 : p₁.2 = p₂.2 := by
      rcases Finset.mem_insert.mp hp₁2 with h | h
      · exact False.elim (hb₁_notA (h ▸ ha₂))
      · exact Finset.mem_singleton.mp h
    exact Prod.ext h1 h2
  have hH_card : H_bip.card = n ^ 2 / 4 := by
    rw [Finset.card_image_of_injOn h_inj, Finset.card_product, hA_card, hB_card]
    let k := n / 2
    let rem := n % 2
    have hn_div : n = 2 * k + rem := by omega
    have hrem : rem = 0 ∨ rem = 1 := by omega
    rcases hrem with hrem | hrem
    · have hn2 : n = 2 * k := by omega
      have h1 : n / 2 = k := by omega
      have h2 : n - n / 2 = k := by omega
      have hsq : n ^ 2 = 4 * (k * k) := by rw [hn2]; ring
      rw [h1, h2, hsq]
      omega
    · have hn2 : n = 2 * k + 1 := by omega
      have h1 : n / 2 = k := by omega
      have h2 : n - n / 2 = k + 1 := by omega
      have hsq : n ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hn2]; ring
      rw [h1, h2, hsq]
      omega
  have hH_sub : H_bip ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have hb_notA : b ∉ A := (Finset.mem_sdiff.mp hb).2
    have hab_ne : a ≠ b := fun h ↦ hb_notA (h ▸ ha)
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab_ne⟩
  have hH_free : ¬ H_bip.ContainsCompleteHypergraph 2 3 := by
    rintro ⟨S, hScard, hSsub⟩
    have h_part := Finset.card_inter_add_card_sdiff S A
    have h_pigeon : 1 < (S ∩ A).card ∨ 1 < (S \ A).card := by omega
    rcases h_pigeon with h1 | h2
    · rcases Finset.one_lt_card.mp h1 with ⟨x, hx, y, hy, hxy⟩
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxA⟩
      rcases Finset.mem_inter.mp hy with ⟨hyS, hyA⟩
      have hxy_sub : ({x, y} : Finset (Fin n)) ⊆ S := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxS
        · rw [Finset.mem_singleton.mp hz']
          exact hyS
      have hxy_mem : ({x, y} : Finset (Fin n)) ∈ H_bip :=
        hSsub (Finset.mem_powersetCard.mpr ⟨hxy_sub, Finset.card_pair hxy⟩)
      rcases Finset.mem_image.mp hxy_mem with ⟨⟨a, b⟩, hab, hab_eq⟩
      have hb_notA : b ∉ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp hab).2).2
      have hb_xy : b ∈ ({x, y} : Finset (Fin n)) := by
        rw [← hab_eq]
        simp [pairFn]
      rcases Finset.mem_insert.mp hb_xy with rfl | hb_y
      · exact hb_notA hxA
      · rw [Finset.mem_singleton.mp hb_y] at hb_notA
        exact hb_notA hyA
    · rcases Finset.one_lt_card.mp h2 with ⟨x, hx, y, hy, hxy⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hx_notA⟩
      rcases Finset.mem_sdiff.mp hy with ⟨hyS, hy_notA⟩
      have hxy_sub : ({x, y} : Finset (Fin n)) ⊆ S := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxS
        · rw [Finset.mem_singleton.mp hz']
          exact hyS
      have hxy_mem : ({x, y} : Finset (Fin n)) ∈ H_bip :=
        hSsub (Finset.mem_powersetCard.mpr ⟨hxy_sub, Finset.card_pair hxy⟩)
      rcases Finset.mem_image.mp hxy_mem with ⟨⟨a, b⟩, hab, hab_eq⟩
      have haA : a ∈ A := (Finset.mem_product.mp hab).1
      have ha_xy : a ∈ ({x, y} : Finset (Fin n)) := by
        rw [← hab_eq]
        simp [pairFn]
      rcases Finset.mem_insert.mp ha_xy with rfl | ha_y
      · exact hx_notA haA
      · rw [Finset.mem_singleton.mp ha_y] at haA
        exact hy_notA haA
  rw [← hH_card]
  exact le_cliqueExtremalNumber_of_witness hH_sub hH_free

/-! ### Neighborhood Matching Bound and Inductive $r = 2$ Decomposition -/

private lemma exists_min_deg_neighborhood_matching {V : Type*} [DecidableEq V]
    {S : Finset V} (hS : S.Nonempty) {H : Finset (Finset V)}
    (hU : H.IsUniform 2) :
    ∃ (v : V) (M : Finset (Finset V)),
      let Nv := S.filter (fun y ↦ ({v, y} : Finset V) ∈ H)
      v ∈ S ∧
      v ∉ Nv ∧
      Nv ⊆ S.erase v ∧
      M ⊆ H.filter (· ⊆ Nv) ∧
      (M : Set (Finset V)).Pairwise Disjoint ∧
      2 * M.card ≤ Nv.card ∧
      (Nv \ M.biUnion id).card = Nv.card - 2 * M.card ∧
      Nv.card - M.card ≤ S.card / 2 := by
  classical
  let N : V → Finset V := fun x ↦ S.filter (fun y ↦ ({x, y} : Finset V) ∈ H)
  have h_not_self : ∀ x, x ∉ N x := by
    intro x hx
    have hcard := hU {x, x} (Finset.mem_filter.mp hx).2
    simp at hcard
  have hN_sub_erase : ∀ x, N x ⊆ S.erase x := by
    intro x y hy
    exact Finset.mem_erase.mpr ⟨fun hyx ↦ h_not_self x (hyx ▸ hy), (Finset.mem_filter.mp hy).1⟩
  obtain ⟨v, hvS, hv_min⟩ := Finset.exists_min_image S (fun x ↦ (N x).card) hS
  let Nv := N v
  let H_N := H.filter (· ⊆ Nv)
  let matchings : Finset (Finset (Finset V)) :=
    H_N.powerset.filter (fun M ↦ (M : Set (Finset V)).Pairwise Disjoint)
  have hempty_mem : (∅ : Finset (Finset V)) ∈ matchings := by
    simp [matchings]
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image matchings Finset.card ⟨∅, hempty_mem⟩
  have hM_sub : M ⊆ H_N := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
  have hM_disj : (M : Set (Finset V)).Pairwise Disjoint := (Finset.mem_filter.mp hM_mem).2
  let V_M := M.biUnion id
  let U := Nv \ V_M
  have hVM_sub : V_M ⊆ Nv := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, heM, hxe⟩
    exact (Finset.mem_filter.mp (hM_sub heM)).2 hxe
  have hVM_card : V_M.card = 2 * M.card := by
    have h_bi : V_M.card = ∑ e ∈ M, e.card :=
      Finset.card_biUnion (fun e he f hf hef ↦ hM_disj he hf hef)
    have h_sum : ∑ e ∈ M, e.card = ∑ _e ∈ M, 2 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      exact hU e (Finset.mem_filter.mp (hM_sub he)).1
    rw [h_bi, h_sum]
    simp [Finset.sum_const, mul_comm]
  have hU_add : U.card + V_M.card = Nv.card := Finset.card_sdiff_add_card_eq_card hVM_sub
  have h2m_le : 2 * M.card ≤ Nv.card := by omega
  have hU_card : U.card = Nv.card - 2 * M.card := by omega
  have h_bound : Nv.card - M.card ≤ S.card / 2 := by
    by_contra h_contra
    have hS_pos : 1 ≤ S.card := hS.card_pos
    have hNv_le : Nv.card ≤ S.card - 1 := by
      have h1 : Nv.card ≤ (S.erase v).card := Finset.card_le_card (hN_sub_erase v)
      have h2 : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
      omega
    have hU_ge2 : 1 < U.card := by omega
    rcases Finset.one_lt_card.mp hU_ge2 with ⟨u₁, hu₁U, u₂, hu₂U, hu₁₂⟩
    have hU_indep : ∀ u ∈ U, N u ∩ Nv ⊆ N u ∩ V_M := by
      intro u hu y hy
      rcases Finset.mem_inter.mp hy with ⟨hyNu, hyNv⟩
      refine Finset.mem_inter.mpr ⟨hyNu, ?_⟩
      by_contra hy_not_VM
      have huNv : u ∈ Nv := (Finset.mem_sdiff.mp hu).1
      have hu_not_VM : u ∉ V_M := (Finset.mem_sdiff.mp hu).2
      have huy_H : ({u, y} : Finset V) ∈ H := (Finset.mem_filter.mp hyNu).2
      have huy_sub : ({u, y} : Finset V) ⊆ Nv := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact huNv
        · rw [Finset.mem_singleton.mp hz']
          exact hyNv
      have huy_HN : ({u, y} : Finset V) ∈ H_N := Finset.mem_filter.mpr ⟨huy_H, huy_sub⟩
      have huy_disj : ∀ f ∈ M, Disjoint ({u, y} : Finset V) f := by
        intro f hf
        refine Finset.disjoint_left.mpr fun z hz_uy hzf ↦ ?_
        have hz_VM : z ∈ V_M := Finset.mem_biUnion.mpr ⟨f, hf, hzf⟩
        rcases Finset.mem_insert.mp hz_uy with rfl | hz'
        · exact hu_not_VM hz_VM
        · rw [Finset.mem_singleton.mp hz'] at hz_VM
          exact hy_not_VM hz_VM
      have huy_notM : ({u, y} : Finset V) ∉ M := by
        intro h_in
        exact hu_not_VM (Finset.mem_biUnion.mpr ⟨{u, y}, h_in, by simp⟩)
      have hins_sub : insert ({u, y} : Finset V) M ⊆ H_N :=
        Finset.insert_subset_iff.mpr ⟨huy_HN, hM_sub⟩
      have hins_disj : ((insert ({u, y} : Finset V) M : Finset (Finset V)) : Set (Finset V)).Pairwise Disjoint := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | haM <;> rcases hb with rfl | hbM
        · exact False.elim (hab rfl)
        · exact huy_disj b hbM
        · exact (huy_disj a haM).symm
        · exact hM_disj haM hbM hab
      have hins_mem : insert ({u, y} : Finset V) M ∈ matchings :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hins_disj⟩
      have h_le := hM_max (insert ({u, y} : Finset V) M) hins_mem
      rw [Finset.card_insert_of_notMem huy_notM] at h_le
      omega
    have h_deg_lb : ∀ u ∈ U, 2 * Nv.card ≤ (N u ∩ V_M).card + S.card := by
      intro u hu
      have huS : u ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
      have h_min_u : Nv.card ≤ (N u).card := hv_min u huS
      have h_part := Finset.card_inter_add_card_sdiff (N u) Nv
      have h_inter_le : (N u ∩ Nv).card ≤ (N u ∩ V_M).card :=
        Finset.card_le_card (hU_indep u hu)
      have hNu_sub_S : N u ⊆ S := Finset.filter_subset _ S
      have hNv_sub_S : Nv ⊆ S := Finset.filter_subset _ S
      have h_sdiff_le : (N u \ Nv).card ≤ (S \ Nv).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff hNu_sub_S (Finset.Subset.refl Nv))
      have hS_sdiff := Finset.card_sdiff_add_card_eq_card hNv_sub_S
      omega
    have h_no_swap : ∀ e ∈ M, ∀ x y : V, ({x, y} : Finset V) = e →
        ¬ (x ∈ N u₁ ∧ y ∈ N u₂) := by
      rintro e heM x y hxy_eq ⟨hx1, hy2⟩
      have he_HN := hM_sub heM
      have he_H : e ∈ H := (Finset.mem_filter.mp he_HN).1
      have he_sub : e ⊆ Nv := (Finset.mem_filter.mp he_HN).2
      have hxy_ne : x ≠ y := by
        intro h_eq
        subst h_eq
        have hc := hU e he_H
        rw [← hxy_eq] at hc
        simp at hc
      have hx_e : x ∈ e := by rw [← hxy_eq]; simp
      have hy_e : y ∈ e := by rw [← hxy_eq]; simp
      have hx_Nv : x ∈ Nv := he_sub hx_e
      have hy_Nv : y ∈ Nv := he_sub hy_e
      have hx_VM : x ∈ V_M := Finset.mem_biUnion.mpr ⟨e, heM, hx_e⟩
      have hy_VM : y ∈ V_M := Finset.mem_biUnion.mpr ⟨e, heM, hy_e⟩
      have hu₁_Nv : u₁ ∈ Nv := (Finset.mem_sdiff.mp hu₁U).1
      have hu₁_not_VM : u₁ ∉ V_M := (Finset.mem_sdiff.mp hu₁U).2
      have hu₂_Nv : u₂ ∈ Nv := (Finset.mem_sdiff.mp hu₂U).1
      have hu₂_not_VM : u₂ ∉ V_M := (Finset.mem_sdiff.mp hu₂U).2
      let e₁ : Finset V := {u₁, x}
      let e₂ : Finset V := {u₂, y}
      have he₁_HN : e₁ ∈ H_N := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx1).2, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu₁_Nv
        · rw [Finset.mem_singleton.mp hz']
          exact hx_Nv
      have he₂_HN : e₂ ∈ H_N := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy2).2, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu₂_Nv
        · rw [Finset.mem_singleton.mp hz']
          exact hy_Nv
      have h_disj_12 : Disjoint e₁ e₂ := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        rcases Finset.mem_insert.mp hz1 with h1 | hx_z <;>
          rcases Finset.mem_insert.mp hz2 with h2 | hy_z
        · exact hu₁₂ (h1.symm.trans h2)
        · rw [Finset.mem_singleton] at hy_z
          exact hu₁_not_VM (h1 ▸ hy_z ▸ hy_VM)
        · rw [Finset.mem_singleton] at hx_z
          exact hu₂_not_VM (h2 ▸ hx_z ▸ hx_VM)
        · rw [Finset.mem_singleton] at hx_z hy_z
          exact hxy_ne (hx_z.symm.trans hy_z)
      have he₁₂_ne : e₁ ≠ e₂ := by
        intro h_eq
        have hu₁_in : u₁ ∈ e₁ := by simp [e₁]
        exact Finset.disjoint_left.mp h_disj_12 hu₁_in (h_eq ▸ hu₁_in)
      have h_disj_rest : ∀ f ∈ M.erase e, Disjoint e₁ f ∧ Disjoint e₂ f := by
        intro f hf_er
        have hfM : f ∈ M := Finset.mem_of_mem_erase hf_er
        have hfe : f ≠ e := Finset.ne_of_mem_erase hf_er
        have hef_disj : Disjoint e f := hM_disj heM hfM hfe.symm
        refine ⟨Finset.disjoint_left.mpr fun z hz1 hzf ↦ ?_,
                Finset.disjoint_left.mpr fun z hz2 hzf ↦ ?_⟩
        · have hz_VM : z ∈ V_M := Finset.mem_biUnion.mpr ⟨f, hfM, hzf⟩
          rcases Finset.mem_insert.mp hz1 with rfl | hx_z
          · exact hu₁_not_VM hz_VM
          · rw [Finset.mem_singleton.mp hx_z] at hzf
            exact Finset.disjoint_left.mp hef_disj hx_e hzf
        · have hz_VM : z ∈ V_M := Finset.mem_biUnion.mpr ⟨f, hfM, hzf⟩
          rcases Finset.mem_insert.mp hz2 with rfl | hy_z
          · exact hu₂_not_VM hz_VM
          · rw [Finset.mem_singleton.mp hy_z] at hzf
            exact Finset.disjoint_left.mp hef_disj hy_e hzf
      let M' : Finset (Finset V) := insert e₁ (insert e₂ (M.erase e))
      have hM'_sub : M' ⊆ H_N :=
        Finset.insert_subset_iff.mpr
          ⟨he₁_HN, Finset.insert_subset_iff.mpr ⟨he₂_HN, (Finset.erase_subset e M).trans hM_sub⟩⟩
      have hM'_disj : (M' : Set (Finset V)).Pairwise Disjoint := by
        intro a ha b hb hab
        simp only [M', Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | rfl | ha_er <;> rcases hb with rfl | rfl | hb_er
        · exact False.elim (hab rfl)
        · exact h_disj_12
        · exact (h_disj_rest b hb_er).1
        · exact h_disj_12.symm
        · exact False.elim (hab rfl)
        · exact (h_disj_rest b hb_er).2
        · exact (h_disj_rest a ha_er).1.symm
        · exact (h_disj_rest a ha_er).2.symm
        · exact hM_disj (Finset.mem_of_mem_erase ha_er) (Finset.mem_of_mem_erase hb_er) hab
      have he₂_not_er : e₂ ∉ M.erase e := by
        intro h_in
        exact hu₂_not_VM (Finset.mem_biUnion.mpr ⟨e₂, Finset.mem_of_mem_erase h_in, by simp [e₂]⟩)
      have he₁_not_ins : e₁ ∉ insert e₂ (M.erase e) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨he₁₂_ne, fun h_in ↦ ?_⟩
        exact hu₁_not_VM (Finset.mem_biUnion.mpr ⟨e₁, Finset.mem_of_mem_erase h_in, by simp [e₁]⟩)
      have hM'_mem : M' ∈ matchings :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'_sub, hM'_disj⟩
      have h_le := hM_max M' hM'_mem
      have h_er_card := Finset.card_erase_add_one heM
      rw [Finset.card_insert_of_notMem he₁_not_ins, Finset.card_insert_of_notMem he₂_not_er] at h_le
      omega
    have h_edge_le2 : ∀ e ∈ M, (N u₁ ∩ e).card + (N u₂ ∩ e).card ≤ 2 := by
      intro e heM
      have he_card : e.card = 2 := hU e (Finset.mem_filter.mp (hM_sub heM)).1
      rcases Finset.card_eq_two.mp he_card with ⟨a, b, hab, rfl⟩
      have hns1 := h_no_swap {a, b} heM a b rfl
      have hns2 := h_no_swap {a, b} heM b a (Finset.pair_comm b a)
      rw [card_inter_pair (N u₁) hab, card_inter_pair (N u₂) hab]
      by_cases ha1 : a ∈ N u₁ <;> by_cases hb2 : b ∈ N u₂ <;>
        by_cases hb1 : b ∈ N u₁ <;> by_cases ha2 : a ∈ N u₂ <;> simp_all
    have h_sum_VM : ∀ u, (N u ∩ V_M).card = ∑ e ∈ M, (N u ∩ e).card := by
      intro u
      have h_eq : N u ∩ V_M = M.biUnion (fun e ↦ N u ∩ e) := Finset.inter_biUnion (N u) M id
      rw [h_eq]
      refine Finset.card_biUnion fun e₁ he₁ e₂ he₂ h12 ↦ ?_
      exact (hM_disj he₁ he₂ h12).mono Finset.inter_subset_right Finset.inter_subset_right
    have h_tot : (N u₁ ∩ V_M).card + (N u₂ ∩ V_M).card ≤ 2 * M.card := by
      rw [h_sum_VM u₁, h_sum_VM u₂, ← Finset.sum_add_distrib]
      calc
        ∑ e ∈ M, ((N u₁ ∩ e).card + (N u₂ ∩ e).card) ≤ ∑ _e ∈ M, 2 :=
          Finset.sum_le_sum fun e he ↦ h_edge_le2 e he
        _ = 2 * M.card := by simp [Finset.sum_const, mul_comm]
    have hlb1 := h_deg_lb u₁ hu₁U
    have hlb2 := h_deg_lb u₂ hu₂U
    omega
  exact ⟨v, M, hvS, h_not_self v, hN_sub_erase v, hM_sub, hM_disj, h2m_le, hU_card, h_bound⟩

private lemma exists_completeHypergraphDecomposition_two_le_quarter_sq
    {V : Type*} [DecidableEq V] :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∀ H : Finset (Finset V), H.IsUniform 2 → (∀ e ∈ H, e ⊆ S) →
        ∃ D : Finset (Finset V), H.IsCompleteHypergraphDecomposition 2 D ∧
          D.card ≤ n ^ 2 / 4 := by
  intro n
  induction n with
  | zero =>
    intro S hScard H hU hsub
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hScard
    have hH_empty : H = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have he_sub : e ⊆ ∅ := hS_empty ▸ hsub e he
      have he_emp : e = ∅ := Finset.subset_empty.mp he_sub
      have hc := hU e he
      simp [he_emp] at hc
    refine ⟨∅, ?_, by simp⟩
    subst hH_empty
    simp [Finset.IsCompleteHypergraphDecomposition]
  | succ k ih =>
    intro S hScard H hU hsub
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, M, hvS, hv_not_Nv, hNv_sub_erase, hM_sub, hM_disj, h2m_le, hU_card, h_bound⟩ :=
      exists_min_deg_neighborhood_matching hS_ne hU
    let Nv := S.filter (fun y ↦ ({v, y} : Finset V) ∈ H)
    let V_M := M.biUnion id
    let U := Nv \ V_M
    let S' := S.erase v
    have hS'_card : S'.card = k := by
      have h_er : S'.card = S.card - 1 := Finset.card_erase_of_mem hvS
      omega
    let H' := (H.filter (· ⊆ S')) \ M
    have hH'_unif : H'.IsUniform 2 := fun e he ↦
      hU e (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
    have hH'_sub : ∀ e ∈ H', e ⊆ S' := fun e he ↦
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    obtain ⟨D', hD', hD'_card⟩ := ih S' hS'_card H' hH'_unif hH'_sub
    have hv_not_mem_D' : ∀ S₀ ∈ D', v ∉ S₀ := by
      intro S₀ hS₀ hv0
      have hS₀_card := hD'.1 S₀ hS₀
      have h_er_pos : 0 < (S₀.erase v).card := by
        have := Finset.card_erase_add_one hv0
        omega
      rcases Finset.card_pos.mp h_er_pos with ⟨w, hw_er⟩
      have hwv : w ≠ v := Finset.ne_of_mem_erase hw_er
      have hw0 : w ∈ S₀ := Finset.mem_of_mem_erase hw_er
      have hvw_sub : ({v, w} : Finset V) ⊆ S₀ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hv0
        · rw [Finset.mem_singleton.mp hz']
          exact hw0
      have hvw_mem_bi : ({v, w} : Finset V) ∈ D'.biUnion (fun T ↦ T.powersetCard 2) :=
        Finset.mem_biUnion.mpr
          ⟨S₀, hS₀, Finset.mem_powersetCard.mpr ⟨hvw_sub, Finset.card_pair hwv.symm⟩⟩
      rw [← hD'.2.1] at hvw_mem_bi
      have hvw_S' : ({v, w} : Finset V) ⊆ S' := hH'_sub {v, w} hvw_mem_bi
      have hv_S' : v ∈ S' := hvw_S' (by simp)
      exact Finset.notMem_erase v S hv_S'
    let D_tri := M.image (insert v)
    let D_edge := U.image (fun z ↦ ({v, z} : Finset V))
    let D := D' ∪ D_tri ∪ D_edge
    have h_sizes : ∀ T ∈ D, T.card = 2 ∨ T.card = 3 := by
      intro T hT
      simp only [D, Finset.mem_union] at hT
      rcases hT with (hT' | hT_tri) | hT_edge
      · exact hD'.1 T hT'
      · rcases Finset.mem_image.mp hT_tri with ⟨e, heM, rfl⟩
        have he_H : e ∈ H := (Finset.mem_filter.mp (hM_sub heM)).1
        have he_Nv : e ⊆ Nv := (Finset.mem_filter.mp (hM_sub heM)).2
        have hv_not_e : v ∉ e := fun hve ↦ hv_not_Nv (he_Nv hve)
        right
        rw [Finset.card_insert_of_notMem hv_not_e, hU e he_H]
      · rcases Finset.mem_image.mp hT_edge with ⟨z, hzU, rfl⟩
        have hzNv : z ∈ Nv := (Finset.mem_sdiff.mp hzU).1
        have hvz : v ≠ z := by
          intro h
          subst z
          exact hv_not_Nv hzNv
        left
        exact Finset.card_pair hvz
    have h_union : H = D.biUnion (fun T ↦ T.powersetCard 2) := by
      ext f
      simp only [Finset.mem_biUnion]
      constructor
      · intro hfH
        have hf_card : f.card = 2 := hU f hfH
        have hf_sub : f ⊆ S := hsub f hfH
        by_cases hvf : v ∈ f
        · rcases eq_pair_of_card_two_of_mem hf_card hvf with ⟨w, hwv, rfl⟩
          have hwS : w ∈ S := hf_sub (by simp)
          have hwNv : w ∈ Nv := Finset.mem_filter.mpr ⟨hwS, hfH⟩
          by_cases hwVM : w ∈ V_M
          · rcases Finset.mem_biUnion.mp hwVM with ⟨e, heM, hwe⟩
            refine ⟨insert v e, ?_, ?_⟩
            · simp only [D, Finset.mem_union]
              exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨e, heM, rfl⟩))
            · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hwv.symm⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with hzv | hz'
              · rw [hzv]
                exact Finset.mem_insert_self v e
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_insert_of_mem hwe
          · have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨hwNv, hwVM⟩
            refine ⟨{v, w}, ?_, ?_⟩
            · simp only [D, Finset.mem_union]
              exact Or.inr (Finset.mem_image.mpr ⟨w, hwU, rfl⟩)
            · exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, Finset.card_pair hwv.symm⟩
        · have hf_S' : f ⊆ S' := fun x hx ↦
            Finset.mem_erase.mpr ⟨fun hxv ↦ hvf (hxv ▸ hx), hf_sub hx⟩
          by_cases hfM : f ∈ M
          · refine ⟨insert v f, ?_, ?_⟩
            · simp only [D, Finset.mem_union]
              exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨f, hfM, rfl⟩))
            · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_insert v f, hf_card⟩
          · have hfH' : f ∈ H' := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hfH, hf_S'⟩, hfM⟩
            rw [hD'.2.1] at hfH'
            rcases Finset.mem_biUnion.mp hfH' with ⟨T, hTD', hfT⟩
            refine ⟨T, ?_, hfT⟩
            simp only [D, Finset.mem_union]
            exact Or.inl (Or.inl hTD')
      · rintro ⟨T, hTD, hfT⟩
        rcases Finset.mem_powersetCard.mp hfT with ⟨hf_sub, hf_card⟩
        simp only [D, Finset.mem_union] at hTD
        rcases hTD with (hT' | hT_tri) | hT_edge
        · have hfH' : f ∈ H' := by
            rw [hD'.2.1]
            exact Finset.mem_biUnion.mpr ⟨T, hT', hfT⟩
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hfH').1).1
        · rcases Finset.mem_image.mp hT_tri with ⟨e, heM, rfl⟩
          have he_H : e ∈ H := (Finset.mem_filter.mp (hM_sub heM)).1
          have he_Nv : e ⊆ Nv := (Finset.mem_filter.mp (hM_sub heM)).2
          by_cases hvf : v ∈ f
          · rcases eq_pair_of_card_two_of_mem hf_card hvf with ⟨w, hwv, rfl⟩
            have hw_ins : w ∈ insert v e := hf_sub (by simp)
            have hwe : w ∈ e := by
              rcases Finset.mem_insert.mp hw_ins with rfl | hwe
              · exact False.elim (hwv rfl)
              · exact hwe
            exact (Finset.mem_filter.mp (he_Nv hwe)).2
          · have hf_sub_e : f ⊆ e := by
              intro x hxf
              rcases Finset.mem_insert.mp (hf_sub hxf) with rfl | hxe
              · exact False.elim (hvf hxf)
              · exact hxe
            have he_card : e.card = 2 := hU e he_H
            have hfe : f = e := Finset.eq_of_subset_of_card_le hf_sub_e (by omega)
            rwa [hfe]
        · rcases Finset.mem_image.mp hT_edge with ⟨z, hzU, rfl⟩
          have hzNv : z ∈ Nv := (Finset.mem_sdiff.mp hzU).1
          have hvz : v ≠ z := by
            intro h
            subst z
            exact hv_not_Nv hzNv
          have h_vz_card : ({v, z} : Finset V).card = 2 := Finset.card_pair hvz
          have hfe : f = {v, z} := Finset.eq_of_subset_of_card_le hf_sub (by omega)
          rw [hfe]
          exact (Finset.mem_filter.mp hzNv).2
    have h_disj :
        (D : Set (Finset V)).Pairwise fun S₁ S₂ ↦
          Disjoint (S₁.powersetCard 2) (S₂.powersetCard 2) := by
      intro S₁ hS₁ S₂ hS₂ h12
      refine Finset.disjoint_left.mpr fun f hf1 hf2 ↦ ?_
      rcases Finset.mem_powersetCard.mp hf1 with ⟨hf1_sub, hf_card⟩
      rcases Finset.mem_powersetCard.mp hf2 with ⟨hf2_sub, _⟩
      by_cases hvf : v ∈ f
      · rcases eq_pair_of_card_two_of_mem hf_card hvf with ⟨w, hwv, rfl⟩
        have h_owner_v :
            ∀ T ∈ D, ({v, w} : Finset V) ⊆ T →
              (∃ e ∈ M, w ∈ e ∧ T = insert v e) ∨ (w ∈ U ∧ T = {v, w}) := by
          intro T hTD hvw_sub
          have hw_vw : w ∈ ({v, w} : Finset V) := by simp
          have hv_vw : v ∈ ({v, w} : Finset V) := by simp
          simp only [D, Finset.mem_union] at hTD
          rcases hTD with (hT' | hT_tri) | hT_edge
          · exact False.elim (hv_not_mem_D' T hT' (hvw_sub hv_vw))
          · rcases Finset.mem_image.mp hT_tri with ⟨e, heM, rfl⟩
            have hwe : w ∈ e := by
              rcases Finset.mem_insert.mp (hvw_sub hw_vw) with hw_eq | hwe
              · exact False.elim (hwv hw_eq)
              · exact hwe
            exact Or.inl ⟨e, heM, hwe, rfl⟩
          · rcases Finset.mem_image.mp hT_edge with ⟨z, hzU, rfl⟩
            have hwz : w = z := by
              rcases Finset.mem_insert.mp (hvw_sub hw_vw) with hw_eq | hwz
              · exact False.elim (hwv hw_eq)
              · exact Finset.mem_singleton.mp hwz
            subst hwz
            exact Or.inr ⟨hzU, rfl⟩
        rcases h_owner_v S₁ hS₁ hf1_sub with ⟨e₁, he₁M, hwe₁, rfl⟩ | ⟨hwU, rfl⟩ <;>
          rcases h_owner_v S₂ hS₂ hf2_sub with ⟨e₂, he₂M, hwe₂, rfl⟩ | ⟨hwU', rfl⟩
        · have he12 : e₁ = e₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hM_disj he₁M he₂M hne) hwe₁ hwe₂
          exact h12 (he12 ▸ rfl)
        · exact (Finset.mem_sdiff.mp hwU').2 (Finset.mem_biUnion.mpr ⟨e₁, he₁M, hwe₁⟩)
        · exact (Finset.mem_sdiff.mp hwU).2 (Finset.mem_biUnion.mpr ⟨e₂, he₂M, hwe₂⟩)
        · exact h12 rfl
      · have h_owner_nv :
            ∀ T ∈ D, f ⊆ T → (T ∈ D' ∧ f ∉ M) ∨ (T = insert v f ∧ f ∈ M) := by
          intro T hTD hf_sub
          simp only [D, Finset.mem_union] at hTD
          rcases hTD with (hT' | hT_tri) | hT_edge
          · have hfH' : f ∈ H' := by
              rw [hD'.2.1]
              exact Finset.mem_biUnion.mpr ⟨T, hT', Finset.mem_powersetCard.mpr ⟨hf_sub, hf_card⟩⟩
            exact Or.inl ⟨hT', (Finset.mem_sdiff.mp hfH').2⟩
          · rcases Finset.mem_image.mp hT_tri with ⟨e, heM, rfl⟩
            have hf_sub_e : f ⊆ e := by
              intro x hxf
              rcases Finset.mem_insert.mp (hf_sub hxf) with rfl | hxe
              · exact False.elim (hvf hxf)
              · exact hxe
            have he_card : e.card = 2 := hU e (Finset.mem_filter.mp (hM_sub heM)).1
            have hfe : f = e := Finset.eq_of_subset_of_card_le hf_sub_e (by omega)
            subst hfe
            exact Or.inr ⟨rfl, heM⟩
          · rcases Finset.mem_image.mp hT_edge with ⟨z, hzU, rfl⟩
            have hzNv : z ∈ Nv := (Finset.mem_sdiff.mp hzU).1
            have hvz : v ≠ z := by
              intro h
              subst z
              exact hv_not_Nv hzNv
            have h_vz_card : ({v, z} : Finset V).card = 2 := Finset.card_pair hvz
            have hfe : f = {v, z} := Finset.eq_of_subset_of_card_le hf_sub (by omega)
            exact False.elim (hvf (hfe ▸ by simp))
        rcases h_owner_nv S₁ hS₁ hf1_sub with ⟨hS₁', hf_notM⟩ | ⟨rfl, hfM⟩ <;>
          rcases h_owner_nv S₂ hS₂ hf2_sub with ⟨hS₂', hf_notM'⟩ | ⟨rfl, hfM'⟩
        · exact Finset.disjoint_left.mp (hD'.2.2 hS₁' hS₂' h12) hf1 hf2
        · exact hf_notM hfM'
        · exact hf_notM' hfM
        · exact h12 rfl
    have hD_card : D.card ≤ (k + 1) ^ 2 / 4 := by
      have hc1 : D.card ≤ (D' ∪ D_tri).card + D_edge.card := Finset.card_union_le _ _
      have hc2 : (D' ∪ D_tri).card ≤ D'.card + D_tri.card := Finset.card_union_le _ _
      have hc3 : D_tri.card ≤ M.card := Finset.card_image_le
      have hc4 : D_edge.card ≤ U.card := Finset.card_image_le
      have hU_eq : U.card = Nv.card - 2 * M.card := hU_card
      have hNv_bound : Nv.card - M.card ≤ (k + 1) / 2 := hScard ▸ h_bound
      have hNv_ge : 2 * M.card ≤ Nv.card := h2m_le
      have h_step : D.card ≤ k ^ 2 / 4 + (k + 1) / 2 := by omega
      have h_id : k ^ 2 / 4 + (k + 1) / 2 = (k + 1) ^ 2 / 4 := by
        let q := k / 2
        have h_par : k = 2 * q ∨ k = 2 * q + 1 := by omega
        rcases h_par with hk2 | hk2
        · have hsq1 : k ^ 2 = 4 * (q * q) := by rw [hk2]; ring
          have hsq2 : (k + 1) ^ 2 = 4 * (q * q + q) + 1 := by rw [hk2]; ring
          have h_half : (k + 1) / 2 = q := by omega
          rw [hsq1, hsq2, h_half]
          omega
        · have hsq1 : k ^ 2 = 4 * (q * q + q) + 1 := by rw [hk2]; ring
          have hsq2 : (k + 1) ^ 2 = 4 * (q * q + 2 * q + 1) := by rw [hk2]; ring
          have h_half : (k + 1) / 2 = q + 1 := by omega
          rw [hsq1, hsq2, h_half]
          omega
      omega
    exact ⟨D, ⟨h_sizes, h_union, h_disj⟩, hD_card⟩

/--
For $r = 2$, every $2$-uniform hypergraph (simple graph) on $n$ vertices is the edge-disjoint union
of at most $\mathrm{ex}_2(n; K_3) = \lfloor n^2 / 4 \rfloor$ edges ($K_2$) and triangles ($K_3$)
(Erdős, Goodman, and Pósa 1966 / Bollobás 1976).
-/
theorem erdos_719.variants.two :
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 2 → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 2 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 2 3 := by
  intro n H hH
  obtain ⟨D, hD, hD_card⟩ :=
    exists_completeHypergraphDecomposition_two_le_quarter_sq
      n Finset.univ (Finset.card_fin n) H hH (fun e _ ↦ Finset.subset_univ e)
  exact ⟨D, hD, hD_card.trans (quarter_sq_le_cliqueExtremalNumber_two_three n)⟩

/-! ### Unconditional Low-Codimension Variant ($r \ge 2$, $n \le r + 2$) -/

/-- Erdős Problem 719 holds unconditionally for all $r \ge 2$ and all $n \le r + 2$. -/
theorem erdos_719.variants.codim_le_two :
    ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, n ≤ r + 2 → ∀ H : Finset (Finset (Fin n)),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn H hH
  have hcases : n < r ∨ n = r ∨ n = r + 1 ∨ n = r + 2 := by omega
  rcases hcases with hlt | hnr | hnr1 | hnr2
  · -- Case 1: `n < r`
    have hH_empty : H = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have hc1 := hH e he
      have hc2 := e.card_le_univ
      simp only [Fintype.card_fin] at hc2
      omega
    refine ⟨∅, ?_, Nat.zero_le _⟩
    subst hH_empty
    simp [Finset.IsCompleteHypergraphDecomposition]
  · -- Case 2: `n = r`
    subst n
    let U_all : Finset (Finset (Fin r)) := (Finset.univ : Finset (Fin r)).powersetCard r
    have hU_card : U_all.card = 1 := by
      simp [U_all, Finset.card_powersetCard, Nat.choose_self]
    have hU_free : ¬ U_all.ContainsCompleteHypergraph r (r + 1) := by
      rintro ⟨S, hScard, -⟩
      have hc := S.card_le_univ
      simp only [Fintype.card_fin] at hc
      omega
    have h_ex : 1 ≤ Hypergraph.cliqueExtremalNumber r r (r + 1) := by
      calc
        1 = U_all.card := hU_card.symm
        _ ≤ Hypergraph.cliqueExtremalNumber r r (r + 1) :=
          le_cliqueExtremalNumber_of_witness (Finset.Subset.refl U_all) hU_free
    have hH_le : H.card ≤ 1 := by
      calc
        H.card ≤ U_all.card := Finset.card_le_card (subset_univ_powersetCard_of_isUniform hH)
        _ = 1 := hU_card
    exact ⟨H, decomp_self_of_isUniform hH, hH_le.trans h_ex⟩
  · -- Case 3: `n = r + 1`
    subst n
    let U_all : Finset (Finset (Fin (r + 1))) :=
      (Finset.univ : Finset (Fin (r + 1))).powersetCard r
    have hU_card : U_all.card = r + 1 := by
      simp [U_all, Finset.card_powersetCard, Nat.choose_succ_self_right]
    let v₀ : Fin (r + 1) := ⟨0, by omega⟩
    let e₀ : Finset (Fin (r + 1)) := Finset.univ.erase v₀
    have he₀_card : e₀.card = r := by
      simp [e₀]
    have he₀_mem : e₀ ∈ U_all :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e₀, he₀_card⟩
    let H₀ : Finset (Finset (Fin (r + 1))) := U_all.erase e₀
    have hH₀_card : H₀.card = r := by
      have h_er : H₀.card = U_all.card - 1 := Finset.card_erase_of_mem he₀_mem
      omega
    have hH₀_free : ¬ H₀.ContainsCompleteHypergraph r (r + 1) := by
      rintro ⟨S, hScard, hSsub⟩
      have hS_eq : S = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp [hScard])
      subst hS_eq
      exact Finset.notMem_erase e₀ U_all (hSsub he₀_mem)
    have h_ex : r ≤ Hypergraph.cliqueExtremalNumber (r + 1) r (r + 1) := by
      calc
        r = H₀.card := hH₀_card.symm
        _ ≤ Hypergraph.cliqueExtremalNumber (r + 1) r (r + 1) :=
          le_cliqueExtremalNumber_of_witness (Finset.erase_subset e₀ U_all) hH₀_free
    by_cases hH_le : H.card ≤ r
    · exact ⟨H, decomp_self_of_isUniform hH, hH_le.trans h_ex⟩
    · have hH_sub : H ⊆ U_all := subset_univ_powersetCard_of_isUniform hH
      have hH_eq : H = U_all := Finset.eq_of_subset_of_card_le hH_sub (by omega)
      refine ⟨{Finset.univ}, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro S hS
          rw [Finset.mem_singleton.mp hS]
          right
          exact Finset.card_fin (r + 1)
        · simp [hH_eq, U_all]
        · simp [Set.pairwise_singleton]
      · rw [Finset.card_singleton]
        omega
  · -- Case 4: `n = r + 2`
    subst n
    let U_all : Finset (Finset (Fin (r + 2))) :=
      (Finset.univ : Finset (Fin (r + 2))).powersetCard r
    let a : ℕ → Fin (r + 2) := fun k ↦ ⟨min (2 * k) r, by omega⟩
    let b : ℕ → Fin (r + 2) := fun k ↦ ⟨min (2 * k + 1) (r + 1), by omega⟩
    let B : Finset (Finset (Fin (r + 2))) :=
      (Finset.range ((r + 3) / 2)).image (fun k ↦ Finset.univ \ {a k, b k})
    let H₀ : Finset (Finset (Fin (r + 2))) := U_all \ B
    have hB_card : B.card ≤ (r + 3) / 2 := by
      calc
        B.card ≤ (Finset.range ((r + 3) / 2)).card := Finset.card_image_le
        _ = (r + 3) / 2 := Finset.card_range _
    have hH₀_lb : U_all.card - (r + 3) / 2 ≤ H₀.card := by
      have h_part : (U_all ∩ B).card + H₀.card = U_all.card :=
        Finset.card_inter_add_card_sdiff U_all B
      have h_inter_le : (U_all ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hH₀_free : ¬ H₀.ContainsCompleteHypergraph r (r + 1) := by
      rintro ⟨S, hScard, hSsub⟩
      have h_comp_card : (Finset.univ \ S).card = 1 := by
        have h_add := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        have huniv : (Finset.univ : Finset (Fin (r + 2))).card = r + 2 := Finset.card_fin (r + 2)
        omega
      rcases Finset.card_eq_one.mp h_comp_card with ⟨i, hi_eq⟩
      have hi_char : ∀ x : Fin (r + 2), x ∈ S ↔ x ≠ i := by
        intro x
        constructor
        · intro hxS hxi
          subst hxi
          have hx_sdiff : x ∈ Finset.univ \ S := by rw [hi_eq]; simp
          exact (Finset.mem_sdiff.mp hx_sdiff).2 hxS
        · intro hxi
          by_contra hx_notS
          have hx_sdiff : x ∈ Finset.univ \ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_notS⟩
          rw [hi_eq, Finset.mem_singleton] at hx_sdiff
          exact hxi hx_sdiff
      let k : ℕ := if i.val < r + 1 then i.val / 2 else (r + 1) / 2
      have hk_lt : k < (r + 3) / 2 := by
        dsimp [k]
        split_ifs <;> omega
      have hab_ne : a k ≠ b k := by
        intro h_eq
        have hv := congrArg Fin.val h_eq
        dsimp [a, b, k] at hv
        split_ifs at hv <;> omega
      have hi_ab : i = a k ∨ i = b k := by
        have hv : i.val = (a k).val ∨ i.val = (b k).val := by
          have hi_lt := i.isLt
          dsimp [a, b, k]
          split_ifs <;> omega
        rcases hv with hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Fin.ext hv)
      let e_k : Finset (Fin (r + 2)) := Finset.univ \ {a k, b k}
      have he_k_card : e_k.card = r := by
        have h_add : e_k.card + ({a k, b k} : Finset (Fin (r + 2))).card =
            (Finset.univ : Finset (Fin (r + 2))).card :=
          Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a k, b k}))
        have huniv : (Finset.univ : Finset (Fin (r + 2))).card = r + 2 := Finset.card_fin (r + 2)
        have h_pair : ({a k, b k} : Finset (Fin (r + 2))).card = 2 := Finset.card_pair hab_ne
        omega
      have he_k_sub_S : e_k ⊆ S := by
        intro x hx
        have hx_not_ab : x ∉ ({a k, b k} : Finset (Fin (r + 2))) := (Finset.mem_sdiff.mp hx).2
        refine (hi_char x).mpr fun hxi ↦ hx_not_ab ?_
        subst hxi
        rcases hi_ab with h1 | h2
        · simp [h1]
        · simp [h2]
      have he_k_H₀ : e_k ∈ H₀ :=
        hSsub (Finset.mem_powersetCard.mpr ⟨he_k_sub_S, he_k_card⟩)
      have he_k_B : e_k ∈ B :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩
      exact (Finset.mem_sdiff.mp he_k_H₀).2 he_k_B
    have h_ex : U_all.card - (r + 3) / 2 ≤ Hypergraph.cliqueExtremalNumber (r + 2) r (r + 1) :=
      hH₀_lb.trans (le_cliqueExtremalNumber_of_witness Finset.sdiff_subset hH₀_free)
    by_cases hH_le : H.card ≤ U_all.card - (r + 3) / 2
    · exact ⟨H, decomp_self_of_isUniform hH, hH_le.trans h_ex⟩
    · have hH_sub : H ⊆ U_all := subset_univ_powersetCard_of_isUniform hH
      have hU_lb : r + 1 ≤ U_all.card := by
        let S₀ : Finset (Fin (r + 2)) := Finset.univ.erase ⟨0, by omega⟩
        have hS₀_card : S₀.card = r + 1 := by simp [S₀]
        have hS₀_sub : S₀.powersetCard r ⊆ U_all :=
          Finset.powersetCard_mono (Finset.subset_univ S₀)
        have hS₀_pcard : (S₀.powersetCard r).card = r + 1 := by
          rw [Finset.card_powersetCard, hS₀_card, Nat.choose_succ_self_right]
        rw [← hS₀_pcard]
        exact Finset.card_le_card hS₀_sub
      let M_miss := U_all \ H
      have hM_add : M_miss.card + H.card = U_all.card :=
        Finset.card_sdiff_add_card_eq_card hH_sub
      let Covered : Finset (Fin (r + 2)) := M_miss.biUnion (fun e ↦ Finset.univ \ e)
      have hCov_le : Covered.card ≤ 2 * M_miss.card := by
        calc
          Covered.card ≤ ∑ e ∈ M_miss, (Finset.univ \ e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ M_miss, 2 := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            have he_U : e ∈ U_all := (Finset.mem_sdiff.mp he).1
            have he_card : e.card = r := (Finset.mem_powersetCard.mp he_U).2
            have h_add := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ e)
            have huniv : (Finset.univ : Finset (Fin (r + 2))).card = r + 2 :=
              Finset.card_fin (r + 2)
            omega
          _ = 2 * M_miss.card := by simp [Finset.sum_const, mul_comm]
      have h_uncov_pos : 0 < (Finset.univ \ Covered).card := by
        have h_add := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Covered)
        have huniv : (Finset.univ : Finset (Fin (r + 2))).card = r + 2 := Finset.card_fin (r + 2)
        omega
      rcases Finset.card_pos.mp h_uncov_pos with ⟨v, hv_sdiff⟩
      have hv_not_cov : v ∉ Covered := (Finset.mem_sdiff.mp hv_sdiff).2
      let S : Finset (Fin (r + 2)) := Finset.univ.erase v
      have hS_card : S.card = r + 1 := by simp [S]
      have hS_sub_H : S.powersetCard r ⊆ H := by
        intro e he
        rcases Finset.mem_powersetCard.mp he with ⟨he_sub, he_card⟩
        have he_U : e ∈ U_all :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he_card⟩
        by_contra he_not_H
        have hv_not_e : v ∉ e := fun hve ↦ Finset.notMem_erase v Finset.univ (he_sub hve)
        have hv_cov : v ∈ Covered :=
          Finset.mem_biUnion.mpr
            ⟨e, Finset.mem_sdiff.mpr ⟨he_U, he_not_H⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_e⟩⟩
        exact hv_not_cov hv_cov
      let H_rem := H \ S.powersetCard r
      let D := insert S H_rem
      have h_sizes : ∀ T ∈ D, T.card = r ∨ T.card = r + 1 := by
        intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hT_rem
        · exact Or.inr hS_card
        · exact Or.inl (hH T (Finset.mem_sdiff.mp hT_rem).1)
      have hH_rem_bi : H_rem.biUnion (fun T ↦ T.powersetCard r) = H_rem := by
        ext e
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨T, hT_rem, heT⟩
          have hT_card : T.card = r := hH T (Finset.mem_sdiff.mp hT_rem).1
          rw [powersetCard_eq_singleton_of_card hT_card, Finset.mem_singleton] at heT
          rwa [heT]
        · intro he_rem
          have he_card : e.card = r := hH e (Finset.mem_sdiff.mp he_rem).1
          exact ⟨e, he_rem, by rw [powersetCard_eq_singleton_of_card he_card]; simp⟩
      have h_union : H = D.biUnion (fun T ↦ T.powersetCard r) := by
        rw [Finset.biUnion_insert, hH_rem_bi, Finset.union_sdiff_of_subset hS_sub_H]
      have h_disj :
          (D : Set (Finset (Fin (r + 2)))).Pairwise fun T₁ T₂ ↦
            Disjoint (T₁.powersetCard r) (T₂.powersetCard r) := by
        intro T₁ hT₁ T₂ hT₂ h12
        simp only [D, Finset.mem_coe, Finset.mem_insert] at hT₁ hT₂
        rcases hT₁ with rfl | h1_rem <;> rcases hT₂ with rfl | h2_rem
        · exact False.elim (h12 rfl)
        · rw [powersetCard_eq_singleton_of_card (hH T₂ (Finset.mem_sdiff.mp h2_rem).1)]
          exact Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp h2_rem).2
        · rw [powersetCard_eq_singleton_of_card (hH T₁ (Finset.mem_sdiff.mp h1_rem).1)]
          exact Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp h1_rem).2
        · rw [powersetCard_eq_singleton_of_card (hH T₁ (Finset.mem_sdiff.mp h1_rem).1),
              powersetCard_eq_singleton_of_card (hH T₂ (Finset.mem_sdiff.mp h2_rem).1)]
          exact Finset.disjoint_singleton.mpr h12
      have hD_card_le : D.card ≤ U_all.card - (r + 3) / 2 := by
        have h_ins_le : D.card ≤ H_rem.card + 1 := Finset.card_insert_le S H_rem
        have hS_pcard : (S.powersetCard r).card = r + 1 := by
          rw [Finset.card_powersetCard, hS_card, Nat.choose_succ_self_right]
        have h_rem_add : H_rem.card + (S.powersetCard r).card = H.card :=
          Finset.card_sdiff_add_card_eq_card hS_sub_H
        have hH_le_U : H.card ≤ U_all.card := Finset.card_le_card hH_sub
        omega
      exact ⟨D, ⟨h_sizes, h_union, h_disj⟩, hD_card_le.trans h_ex⟩

end Erdos719
