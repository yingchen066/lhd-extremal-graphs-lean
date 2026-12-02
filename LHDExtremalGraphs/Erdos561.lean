/-
Copyright 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LHDExtremalGraphs.Defs

/-!
# Pillar 3: Constructive Primal Witness Upper Bound for Erdős Problem 561

This module proves the constructive upper-bound half of `Erdos561.erdos_561`
(`FormalConjectures/ErdosProblems/561.lean`, Burr–Erdős–Faudree–Rousseau–Schelp 1978):
for vertex-disjoint star forests $F_1 = \bigsqcup_{i < s} K_{1, n_i}$ and
$F_2 = \bigsqcup_{j < t} K_{1, m_j}$ with antitone positive leaf counts,
$$\hat{r}(F_1, F_2) \le \sum_{k=2}^{s+t} \max_{(i+1)+(j+1)=k} (n_i + m_j - 1).$$
-/

@[expose] public section

namespace Erdos561

open SimpleGraph Finset
open scoped BigOperators Classical

/-- `F(s, n)` is the disjoint union of the stars $K_{1, n_i}$, matching
`FormalConjectures/ErdosProblems/561.lean` verbatim. -/
local notation "F(" s ", " n ")" =>
  fromRel (fun (u v : Σ i : Fin s, Fin (n i + 1)) ↦
    Sigma.fst u = Sigma.fst v ∧
      (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0))

/-- Local index value `l_k = sup_{(i+1)+(j+1)=k} (n i + m j - 1)` for `k = r + 2` (`r : Fin (s + t - 1)`). -/
def hostLeaves {s t : ℕ} (n : Fin s → ℕ) (m : Fin t → ℕ) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin s × Fin t)).filter
    (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
      (fun p ↦ n p.1 + m p.2 - 1)

lemma le_hostLeaves {s t : ℕ} (n : Fin s → ℕ) (m : Fin t → ℕ)
    (i : Fin s) (j : Fin t) :
    n i + m j - 1 ≤ hostLeaves n m ((i.val + 1) + (j.val + 1)) := by
  unfold hostLeaves
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin s × Fin t)).filter
      (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = (i.val + 1) + (j.val + 1)) := by
    simp
  exact Finset.le_sup (f := fun p : Fin s × Fin t ↦ n p.1 + m p.2 - 1) hmem

/-- Number of edges of the star forest `F(q, L)` equals `∑ r : Fin q, L r`. -/
lemma starForest_edgeSet_ncard {q : ℕ} (L : Fin q → ℕ) :
    (F(q, L)).edgeSet.ncard = ∑ r : Fin q, L r := by
  let V := Σ r : Fin q, Fin (L r + 1)
  let G : SimpleGraph V := F(q, L)
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  rw [hncard]
  let f : (Σ r : Fin q, Fin (L r)) → Sym2 V :=
    fun ⟨r, x⟩ => s(⟨r, 0⟩, ⟨r, x.succ⟩)
  have hf_mem : ∀ p, f p ∈ G.edgeFinset := by
    rintro ⟨r, x⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    rw [SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    intro heq
    have := (Sigma.mk.inj_iff.mp heq).2
    exact Fin.succ_ne_zero x (eq_of_heq this).symm
  have hf_inj : Function.Injective f := by
    rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hr, _⟩ := Sigma.mk.inj_iff.mp h1
      subst hr
      obtain ⟨_, hx⟩ := Sigma.mk.inj_iff.mp h2
      have hx' : x₁.succ = x₂.succ := eq_of_heq hx
      exact Sigma.ext rfl (heq_of_eq (Fin.succ_inj.mp hx'))
    · obtain ⟨hr, h0⟩ := Sigma.mk.inj_iff.mp h1
      subst hr
      exact absurd (eq_of_heq h0) (Fin.succ_ne_zero x₂).symm
  have hf_surj : ∀ e ∈ G.edgeFinset, ∃ p, f p = e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      change G.Adj u v at he
      rw [SimpleGraph.fromRel_adj] at he
      rcases he with ⟨hne, ⟨h_fst, h_zero⟩ | ⟨h_fst, h_zero⟩⟩
      · rcases u with ⟨ru, xu⟩; rcases v with ⟨rv, xv⟩
        dsimp at h_fst h_zero
        subst h_fst
        rcases h_zero with hu0 | hv0
        · have hxu : xu = 0 := Fin.ext hu0
          subst hxu
          have hxv0 : xv ≠ 0 := fun h => hne (by subst h; rfl)
          obtain ⟨y, rfl⟩ := Fin.eq_succ_of_ne_zero hxv0
          exact ⟨⟨ru, y⟩, rfl⟩
        · have hxv : xv = 0 := Fin.ext hv0
          subst hxv
          have hxu0 : xu ≠ 0 := fun h => hne (by subst h; rfl)
          obtain ⟨y, rfl⟩ := Fin.eq_succ_of_ne_zero hxu0
          refine ⟨⟨ru, y⟩, ?_⟩
          simp [f, Sym2.eq_swap]
      · rcases u with ⟨ru, xu⟩; rcases v with ⟨rv, xv⟩
        dsimp at h_fst h_zero
        subst h_fst
        rcases h_zero with hv0 | hu0
        · have hxv : xv = 0 := Fin.ext hv0
          subst hxv
          have hxu0 : xu ≠ 0 := fun h => hne (by subst h; rfl)
          obtain ⟨y, rfl⟩ := Fin.eq_succ_of_ne_zero hxu0
          refine ⟨⟨rv, y⟩, ?_⟩
          simp [f, Sym2.eq_swap]
        · have hxu : xu = 0 := Fin.ext hu0
          subst hxu
          have hxv0 : xv ≠ 0 := fun h => hne (by subst h; rfl)
          obtain ⟨y, rfl⟩ := Fin.eq_succ_of_ne_zero hxv0
          exact ⟨⟨rv, y⟩, rfl⟩
  have hcard_eq : G.edgeFinset.card = Fintype.card (Σ r : Fin q, Fin (L r)) := by
    symm
    apply Finset.card_bij (fun p _ => f p)
    · intro p _; exact hf_mem p
    · intro p₁ _ p₂ _ h; exact hf_inj h
    · intro e he; obtain ⟨p, rfl⟩ := hf_surj e he; exact ⟨p, Finset.mem_univ _, rfl⟩
  rw [hcard_eq, Fintype.card_sigma]
  simp

/-- Transport `sizeRamsey` upper bound from an arbitrary finite vertex type `W` via `Fintype.equivFin`. -/
lemma sizeRamsey_le_of_host {α β W : Type*} [Fintype α] [Fintype β] [Fintype W]
    (G : SimpleGraph α) (H : SimpleGraph β) (K : SimpleGraph W)
    (h_ramsey : ∀ R : SimpleGraph W, R ≤ K → G.IsContained R ∨ H.IsContained (K \ R)) :
    sizeRamsey G H ≤ K.edgeSet.ncard := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let iso : K ≃g K.map e.toEmbedding := SimpleGraph.Iso.map e K
  let K' : SimpleGraph (Fin (Fintype.card W)) := K.map e.toEmbedding
  unfold sizeRamsey
  apply Nat.sInf_le
  refine ⟨Fintype.card W, K', ?_, ?_⟩
  · have h_bij : Set.BijOn (Sym2.map e) K.edgeSet K'.edgeSet := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        induction x using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at hx
          change K'.Adj (e u) (e v)
          exact iso.map_adj_iff.mpr hx
      · intro x₁ _ x₂ _ h
        exact Sym2.map.injective e.injective h
      · intro y hy
        induction y using Sym2.ind with
        | _ u' v' =>
          refine ⟨s(e.symm u', e.symm v'), ?_, by simp⟩
          simp only [ SimpleGraph.mem_edgeSet ] at hy ⊢
          have hadj : K'.Adj (e (e.symm u')) (e (e.symm v')) := by simpa using hy
          exact iso.map_adj_iff.mp hadj
    exact (Set.BijOn.ncard_eq h_bij).symm
  · intro R' hR'
    let R : SimpleGraph W := R'.comap e
    have hRK : R ≤ K := by
      intro u v huv
      have h1 : R'.Adj (e u) (e v) := huv
      have h2 : K'.Adj (e u) (e v) := hR' h1
      exact iso.map_adj_iff.mp h2
    rcases h_ramsey R hRK with hL | hR
    · obtain ⟨embG⟩ := hL
      left
      refine ⟨{
        toHom := ⟨fun a => e (embG a), fun hadj => embG.toHom.map_rel hadj⟩
        injective' := e.injective.comp embG.injective
      }⟩
    · obtain ⟨embH⟩ := hR
      right
      refine ⟨{
        toHom := ⟨fun b => e (embH b), ?_⟩
        injective' := e.injective.comp embH.injective
      }⟩
      intro b₁ b₂ hadj
      have h1 := embH.toHom.map_rel hadj
      rw [SimpleGraph.sdiff_adj] at h1 ⊢
      exact ⟨iso.map_adj_iff.mpr h1.1, h1.2⟩

/-- Order-preserving matching lemma (Hall/pigeonhole for star degrees): if for every `i : Fin s`,
at least `i.val + 1` elements of `Fin q` satisfy `n i ≤ d r` (with `Antitone n`), then there exists
an injection `φ : Fin s ↪ Fin q` with `∀ i, n i ≤ d (φ i)`. -/
lemma exists_inj_star_match {s q : ℕ} (n : Fin s → ℕ) (d : Fin q → ℕ)
    (hn : Antitone n)
    (h_count : ∀ i : Fin s, i.val + 1 ≤ (Finset.univ.filter (fun r : Fin q ↦ n i ≤ d r)).card) :
    ∃ φ : Fin s ↪ Fin q, ∀ i : Fin s, n i ≤ d (φ i) := by
  induction s with
  | zero =>
    refine ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun i => Fin.elim0 i⟩
  | succ s' ih =>
    let n' : Fin s' → ℕ := fun i => n i.castSucc
    have hn' : Antitone n' := fun i j hij => hn (Fin.castSucc_le_castSucc_iff.mpr hij)
    have h_count' : ∀ i : Fin s', i.val + 1 ≤ (Finset.univ.filter (fun r : Fin q ↦ n' i ≤ d r)).card :=
      fun i => h_count i.castSucc
    obtain ⟨φ', hφ'⟩ := ih n' hn' h_count'
    let S_last := Finset.univ.filter (fun r : Fin q ↦ n (Fin.last s') ≤ d r)
    have hcard_last : s' + 1 ≤ S_last.card := h_count (Fin.last s')
    let used : Finset (Fin q) := Finset.univ.image φ'
    have hcard_used : used.card = s' := by
      rw [Finset.card_image_of_injective _ φ'.injective, Finset.card_fin]
    have hdiff_nonempty : (S_last \ used).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_inter S_last used
      have hinter : (S_last ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨r_new, hr_mem⟩ := hdiff_nonempty
    rw [Finset.mem_sdiff, Finset.mem_filter] at hr_mem
    rcases hr_mem with ⟨⟨_, hr_deg⟩, hr_not_used⟩
    refine ⟨⟨Fin.lastCases r_new φ', ?_⟩, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun i => ?_) a
      · refine Fin.lastCases (fun _ => rfl) (fun j hab => ?_) b
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exfalso
        apply hr_not_used
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hab.symm⟩
      · refine Fin.lastCases (fun hab => ?_) (fun j hab => ?_) b
        · simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hab
          exfalso
          apply hr_not_used
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hab⟩
        · simp only [Fin.lastCases_castSucc] at hab
          exact congrArg Fin.castSucc (φ'.injective hab)
    · intro a
      refine Fin.lastCases ?_ (fun i => ?_) a
      · change n (Fin.last s') ≤ d (Fin.lastCases r_new φ' (Fin.last s'))
        simpa [Fin.lastCases_last] using hr_deg
      · change n i.castSucc ≤ d (Fin.lastCases r_new φ' i.castSucc)
        simpa [Fin.lastCases_castSucc, n'] using hφ' i

/-- Embedding a star forest `F(s, n)` into a subgraph `R ≤ F(q, L)` once `s` distinct host stars
have at least `n i` edges in `R`. -/
lemma starForest_isContained_of_leaf_sets {s q : ℕ} (n : Fin s → ℕ) (L : Fin q → ℕ)
    (R : SimpleGraph (Σ r : Fin q, Fin (L r + 1)))
    (φ : Fin s ↪ Fin q)
    (h_leaves : ∀ i : Fin s,
      n i ≤ (Finset.univ.filter (fun x : Fin (L (φ i)) ↦ R.Adj ⟨φ i, 0⟩ ⟨φ i, x.succ⟩)).card) :
    (F(s, n)).IsContained R := by
  have hex : ∀ i : Fin s, ∃ ψ : Fin (n i) ↪ Fin (L (φ i)),
      ∀ x : Fin (n i), R.Adj ⟨φ i, 0⟩ ⟨φ i, (ψ x).succ⟩ := by
    intro i
    let good := Finset.univ.filter (fun x : Fin (L (φ i)) ↦ R.Adj ⟨φ i, 0⟩ ⟨φ i, x.succ⟩)
    have hle : Fintype.card (Fin (n i)) ≤ Fintype.card good := by
      simpa [Fintype.card_coe] using h_leaves i
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨⟨fun x => (emb x).1, fun x y h => emb.injective (Subtype.ext h)⟩, ?_⟩
    intro x
    exact (Finset.mem_filter.mp (emb x).2).2
  choose ψ hψ using hex
  let stepLeaf : ∀ (i : Fin s), Fin (n i + 1) → Fin (L (φ i) + 1) :=
    fun i y => Fin.cases 0 (fun x => (ψ i x).succ) y
  let mapV : (Σ i : Fin s, Fin (n i + 1)) → (Σ r : Fin q, Fin (L r + 1)) :=
    fun p => ⟨φ p.1, stepLeaf p.1 p.2⟩
  have h_inj : Function.Injective mapV := by
    rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ heq
    obtain ⟨hi, hy⟩ := Sigma.mk.inj_iff.mp heq
    have hi' : i₁ = i₂ := φ.injective hi
    subst hi'
    have hy' : stepLeaf i₁ y₁ = stepLeaf i₁ y₂ := eq_of_heq hy
    refine Sigma.ext rfl (heq_of_eq ?_)
    revert hy'
    refine Fin.cases ?_ (fun x₁ => ?_) y₁
    · refine Fin.cases (fun _ => rfl) (fun x₂ hy' => ?_) y₂
      simp only [stepLeaf, Fin.cases_zero, Fin.cases_succ] at hy'
      exact absurd hy'.symm (Fin.succ_ne_zero _)
    · refine Fin.cases (fun hy' => ?_) (fun x₂ hy' => ?_) y₂
      · simp only [stepLeaf, Fin.cases_succ, Fin.cases_zero] at hy'
        exact absurd hy' (Fin.succ_ne_zero _)
      · simp only [stepLeaf, Fin.cases_succ] at hy'
        exact congrArg Fin.succ ((ψ i₁).injective (Fin.succ_inj.mp hy'))
  refine ⟨{ toHom := ⟨mapV, ?_⟩, injective' := h_inj }⟩
  rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ hadj
  rw [SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, ⟨hi, hz⟩ | ⟨hi, hz⟩⟩
  · dsimp at hi hz; subst hi
    rcases hz with hy1 | hy2
    · have hy1' : y₁ = 0 := Fin.ext hy1
      subst hy1'
      have hy2_ne : y₂ ≠ 0 := fun h => hne (by subst h; rfl)
      obtain ⟨x₂, rfl⟩ := Fin.eq_succ_of_ne_zero hy2_ne
      simpa [mapV, stepLeaf] using hψ i₁ x₂
    · have hy2' : y₂ = 0 := Fin.ext hy2
      subst hy2'
      have hy1_ne : y₁ ≠ 0 := fun h => hne (by subst h; rfl)
      obtain ⟨x₁, rfl⟩ := Fin.eq_succ_of_ne_zero hy1_ne
      simpa [mapV, stepLeaf] using (hψ i₁ x₁).symm
  · dsimp at hi hz; subst hi
    rcases hz with hy2 | hy1
    · have hy2' : y₂ = 0 := Fin.ext hy2
      subst hy2'
      have hy1_ne : y₁ ≠ 0 := fun h => hne (by subst h; rfl)
      obtain ⟨x₁, rfl⟩ := Fin.eq_succ_of_ne_zero hy1_ne
      simpa [mapV, stepLeaf] using (hψ i₂ x₁).symm
    · have hy1' : y₁ = 0 := Fin.ext hy1
      subst hy1'
      have hy2_ne : y₂ ≠ 0 := fun h => hne (by subst h; rfl)
      obtain ⟨x₂, rfl⟩ := Fin.eq_succ_of_ne_zero hy2_ne
      simpa [mapV, stepLeaf] using hψ i₂ x₂

/-- **Theorem (`erdos_561.variants.upper`)**: Constructive Primal Witness Upper Bound for
Erdős Problem 561. The disjoint star-forest host graph
$H = \bigsqcup_{k=2}^{s+t} K_{1, l_k}$ forces a monochromatic copy of $F(s, n)$ or $F(t, m)$
under every 2-edge-coloring. -/
theorem erdos_561_upper :
    ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sizeRamsey F(s, n) F(t, m) ≤
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
              (fun p ↦ n p.1 + m p.2 - 1) := by
  intro s t hs ht n m hn hm _hn1 _hm1
  let q := s + t - 1
  let L : Fin q → ℕ := fun r => hostLeaves n m (r.val + 2)
  let K := F(q, L)
  have h_sum_eq :
      ∑ r : Fin q, L r =
        ∑ k ∈ Finset.Icc 2 (s + t), hostLeaves n m k := by
    rw [Fin.sum_univ_eq_sum_range (fun r => hostLeaves n m (r + 2))]
    apply Finset.sum_bij (fun r _ => r + 2)
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      omega
    · intro r₁ _ r₂ _ h; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 2, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro r _; rfl
  calc
    sizeRamsey F(s, n) F(t, m) ≤ K.edgeSet.ncard := by
      apply sizeRamsey_le_of_host F(s, n) F(t, m) K
      intro R _hRK
      let rDeg : Fin q → ℕ := fun r =>
        (Finset.univ.filter (fun x : Fin (L r) ↦ R.Adj ⟨r, 0⟩ ⟨r, x.succ⟩)).card
      let bDeg : Fin q → ℕ := fun r =>
        (Finset.univ.filter (fun x : Fin (L r) ↦ (K \ R).Adj ⟨r, 0⟩ ⟨r, x.succ⟩)).card
      have h_part : ∀ r : Fin q, rDeg r + bDeg r = L r := by
        intro r
        have hK_adj : ∀ x : Fin (L r), K.Adj ⟨r, 0⟩ ⟨r, x.succ⟩ := by
          intro x
          rw [SimpleGraph.fromRel_adj]
          refine ⟨?_, Or.inl ⟨rfl, Or.inl rfl⟩⟩
          intro heq
          have := (Sigma.mk.inj_iff.mp heq).2
          exact Fin.succ_ne_zero x (eq_of_heq this).symm
        have hb_eq : Finset.univ.filter (fun x : Fin (L r) ↦ (K \ R).Adj ⟨r, 0⟩ ⟨r, x.succ⟩) =
            Finset.univ.filter (fun x : Fin (L r) ↦ ¬ R.Adj ⟨r, 0⟩ ⟨r, x.succ⟩) := by
          ext x
          simp [SimpleGraph.sdiff_adj, hK_adj x]
        dsimp only [rDeg, bDeg]
        rw [hb_eq, Finset.card_filter_add_card_filter_not, Finset.card_fin]
      by_cases hR_good : ∀ i : Fin s, i.val + 1 ≤ (Finset.univ.filter (fun r : Fin q ↦ n i ≤ rDeg r)).card
      · left
        obtain ⟨φ, hφ⟩ := exists_inj_star_match n rDeg hn hR_good
        exact starForest_isContained_of_leaf_sets n L R φ (fun i => by simpa [rDeg] using hφ i)
      · by_cases hB_good : ∀ j : Fin t, j.val + 1 ≤ (Finset.univ.filter (fun r : Fin q ↦ m j ≤ bDeg r)).card
        · right
          obtain ⟨ψ, hψ⟩ := exists_inj_star_match m bDeg hm hB_good
          exact starForest_isContained_of_leaf_sets m L (K \ R) ψ (fun j => by simpa [bDeg] using hψ j)
        · exfalso
          push Not at hR_good hB_good
          rcases hR_good with ⟨i, hi⟩
          rcases hB_good with ⟨j, hj⟩
          let m_pref := i.val + j.val + 1
          have hm_le_q : m_pref ≤ q := by omega
          let P : Finset (Fin q) := Finset.univ.filter (fun r : Fin q ↦ r.val < m_pref)
          have hP_card : P.card = i.val + j.val + 1 := by
            have hbij : P = (Finset.range m_pref).attach.map
                ⟨fun x => ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) hm_le_q⟩,
                 fun x y h => Subtype.ext (Fin.mk.inj h)⟩ := by
              ext r
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach]
              constructor
              · intro hr; exact ⟨⟨r.val, Finset.mem_range.mpr hr⟩, rfl⟩
              · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
            rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
          let R_set := Finset.univ.filter (fun r : Fin q ↦ n i ≤ rDeg r)
          let B_set := Finset.univ.filter (fun r : Fin q ↦ m j ≤ bDeg r)
          change R_set.card < i.val + 1 at hi
          change B_set.card < j.val + 1 at hj
          have h_union_lt : (R_set ∪ B_set).card < P.card := by
            have := Finset.card_union_le R_set B_set
            omega
          have h_diff_nonempty : (P \ (R_set ∪ B_set)).Nonempty := by
            apply Finset.card_pos.mp
            have hsub : (P ∩ (R_set ∪ B_set)).card ≤ (R_set ∪ B_set).card :=
              Finset.card_le_card Finset.inter_subset_right
            have := Finset.card_sdiff_add_card_inter P (R_set ∪ B_set)
            omega
          obtain ⟨r₀, hr₀⟩ := h_diff_nonempty
          rw [Finset.mem_sdiff, Finset.mem_union] at hr₀
          rcases hr₀ with ⟨hr₀_P, hr₀_not⟩
          have hr_lt : rDeg r₀ < n i := by
            by_contra hge
            exact hr₀_not (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩))
          have hb_lt : bDeg r₀ < m j := by
            by_contra hge
            exact hr₀_not (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩))
          have hr₀_val : r₀.val < i.val + j.val + 1 := (Finset.mem_filter.mp hr₀_P).2
          let i' : Fin s := ⟨min i.val r₀.val, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) i.isLt⟩
          let j' : Fin t := ⟨r₀.val - min i.val r₀.val, by omega⟩
          have hi'_le : i' ≤ i := Fin.le_iff_val_le_val.mpr (Nat.min_le_left _ _)
          have hj'_le : j' ≤ j := by
            rw [Fin.le_iff_val_le_val]
            dsimp [j']
            omega
          have hk_eq : (i'.val + 1) + (j'.val + 1) = r₀.val + 2 := by
            dsimp [i', j']
            omega
          have h_ni : n i ≤ n i' := hn hi'_le
          have h_mj : m j ≤ m j' := hm hj'_le
          have h_L : n i' + m j' - 1 ≤ L r₀ := by
            dsimp [L]
            rw [← hk_eq]
            exact le_hostLeaves n m i' j'
          have h_tot := h_part r₀
          omega
    _ = ∑ r : Fin q, L r := starForest_edgeSet_ncard L
    _ = ∑ k ∈ Finset.Icc 2 (s + t), hostLeaves n m k := h_sum_eq

end Erdos561
