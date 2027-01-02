import Mathlib

namespace V4UMPA
noncomputable section
open MvPolynomial

/-- Exponent map reducing `t_j * s_j ↦ 1` on `Fin r ⊕ Fin r ⊕ α`. -/
def normMon {r : ℕ} {α : Type} (μ : (Fin r ⊕ Fin r ⊕ α) →₀ ℕ) :
    (Fin r ⊕ Fin r ⊕ α) →₀ ℕ :=
  Finsupp.onFinset μ.support (fun x =>
    match x with
    | Sum.inl j => μ (Sum.inl j) - min (μ (Sum.inl j)) (μ (Sum.inr (Sum.inl j)))
    | Sum.inr (Sum.inl j) => μ (Sum.inr (Sum.inl j)) - min (μ (Sum.inl j)) (μ (Sum.inr (Sum.inl j)))
    | Sum.inr (Sum.inr a) => μ (Sum.inr (Sum.inr a)))
    (fun x hx => by
      rw [Finsupp.mem_support_iff]
      cases x with
      | inl j => intro h0; exact hx (by simp [h0])
      | inr y => cases y with
        | inl j => intro h0; exact hx (by simp [h0])
        | inr a => exact hx)

lemma normMon_inl {r : ℕ} {α : Type} (μ : (Fin r ⊕ Fin r ⊕ α) →₀ ℕ) (j : Fin r) :
    normMon μ (Sum.inl j) = μ (Sum.inl j) - min (μ (Sum.inl j)) (μ (Sum.inr (Sum.inl j))) := rfl

lemma normMon_inr_inl {r : ℕ} {α : Type} (μ : (Fin r ⊕ Fin r ⊕ α) →₀ ℕ) (j : Fin r) :
    normMon μ (Sum.inr (Sum.inl j)) =
      μ (Sum.inr (Sum.inl j)) - min (μ (Sum.inl j)) (μ (Sum.inr (Sum.inl j))) := rfl

lemma normMon_inr_inr {r : ℕ} {α : Type} (μ : (Fin r ⊕ Fin r ⊕ α) →₀ ℕ) (a : α) :
    normMon μ (Sum.inr (Sum.inr a)) = μ (Sum.inr (Sum.inr a)) := rfl

/-- `R`-linear normal-form operator reducing `t_j * s_j ↦ 1` in `R[t_1..t_r, s_1..s_r, a_α]`. -/
def normTS {r : ℕ} {α R : Type} [CommRing R]
    (p : MvPolynomial (Fin r ⊕ Fin r ⊕ α) R) :
    MvPolynomial (Fin r ⊕ Fin r ⊕ α) R :=
  ∑ μ ∈ p.support, monomial (normMon μ) (p.coeff μ)

lemma normTS_zero {r : ℕ} {α R : Type} [CommRing R] :
    normTS (0 : MvPolynomial (Fin r ⊕ Fin r ⊕ α) R) = 0 := by
  simp [normTS]

lemma normTS_add {r : ℕ} {α R : Type} [CommRing R]
    (p q : MvPolynomial (Fin r ⊕ Fin r ⊕ α) R) :
    normTS (p + q) = normTS p + normTS q := by
  classical
  unfold normTS
  have hs : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
  have h1 : ∑ μ ∈ (p + q).support, monomial (normMon μ) ((p + q).coeff μ) =
      ∑ μ ∈ p.support ∪ q.support, monomial (normMon μ) ((p + q).coeff μ) :=
    Finset.sum_subset hs fun μ _ hμ => by rw [notMem_support_iff.mp hμ, map_zero]
  have h2 : ∑ μ ∈ p.support, monomial (normMon μ) (p.coeff μ) =
      ∑ μ ∈ p.support ∪ q.support, monomial (normMon μ) (p.coeff μ) :=
    Finset.sum_subset Finset.subset_union_left fun μ _ hμ => by rw [notMem_support_iff.mp hμ, map_zero]
  have h3 : ∑ μ ∈ q.support, monomial (normMon μ) (q.coeff μ) =
      ∑ μ ∈ p.support ∪ q.support, monomial (normMon μ) (q.coeff μ) :=
    Finset.sum_subset Finset.subset_union_right fun μ _ hμ => by rw [notMem_support_iff.mp hμ, map_zero]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => by
    change monomial (normMon μ) (p.coeff μ + q.coeff μ) = _
    rw [map_add]

lemma normTS_C_mul {r : ℕ} {α R : Type} [CommRing R]
    (c : R) (p : MvPolynomial (Fin r ⊕ Fin r ⊕ α) R) :
    normTS (C c * p) = C c * normTS p := by
  classical
  unfold normTS
  rw [Finset.mul_sum]
  have hs : (C c * p).support ⊆ p.support := fun μ hμ => by
    rw [mem_support_iff, coeff_C_mul] at hμ
    exact mem_support_iff.mpr fun h0 => hμ (by rw [h0, mul_zero])
  rw [Finset.sum_subset hs fun μ _ hμ => by rw [notMem_support_iff.mp hμ, map_zero]]
  exact Finset.sum_congr rfl fun μ _ => by rw [coeff_C_mul, C_mul_monomial]

lemma map_normTS {r : ℕ} {α R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : MvPolynomial (Fin r ⊕ Fin r ⊕ α) R) :
    MvPolynomial.map φ (normTS p) = normTS (MvPolynomial.map φ p) := by
  classical
  unfold normTS
  rw [map_sum]
  have hs : (MvPolynomial.map φ p).support ⊆ p.support := fun μ hμ => by
    rw [mem_support_iff, coeff_map] at hμ
    exact mem_support_iff.mpr fun h0 => hμ (by rw [h0, map_zero])
  rw [Finset.sum_subset hs fun μ _ hμ => by rw [notMem_support_iff.mp hμ, map_zero]]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_monomial, coeff_map]

/-- Evaluation point `(t_1..t_r, t_1⁻¹..t_r⁻¹, a_α)` for `normTS`. -/
def laurentPt {r : ℕ} {α K : Type} [Field K]
    (t : Fin r → Kˣ) (a : α → K) : Fin r ⊕ Fin r ⊕ α → K :=
  Sum.elim (fun j => (t j).val) (Sum.elim (fun j => ((t j)⁻¹).val) a)

private lemma prod_laurentPt_split {r : ℕ} {α K : Type} [Field K]
    (t : Fin r → Kˣ) (a : α → K) (ν : (Fin r ⊕ Fin r ⊕ α) →₀ ℕ) :
    ν.prod (fun x e => laurentPt t a x ^ e) =
      (∏ j : Fin r, (t j).val ^ ν (Sum.inl j) * ((t j)⁻¹).val ^ ν (Sum.inr (Sum.inl j))) *
        (ν.comapDomain (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective).injOn).prod
          (fun x e => a x ^ e) := by
  classical
  let f1 : Fin r → Fin r ⊕ Fin r ⊕ α := Sum.inl
  let f2 : Fin r → Fin r ⊕ Fin r ⊕ α := fun j => Sum.inr (Sum.inl j)
  let f3 : α → Fin r ⊕ Fin r ⊕ α := fun c => Sum.inr (Sum.inr c)
  let S_a : Finset α := (ν.comapDomain f3 (Sum.inr_injective.comp Sum.inr_injective).injOn).support
  let S_all : Finset (Fin r ⊕ Fin r ⊕ α) :=
    (Finset.univ.image f1) ∪ (Finset.univ.image f2) ∪ (S_a.image f3)
  have hsub : ν.support ⊆ S_all := fun x hx => by
    cases x with
    | inl j => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f1 (Finset.mem_univ j)))
    | inr y => cases y with
      | inl j => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f2 (Finset.mem_univ j)))
      | inr c =>
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem f3
          (Finsupp.mem_support_iff.mpr (by simpa [Finsupp.comapDomain_apply, f3] using Finsupp.mem_support_iff.mp hx)))
  rw [Finsupp.prod_of_support_subset ν hsub (fun x e => laurentPt t a x ^ e) (fun _ _ => pow_zero _)]
  have hd1 : Disjoint (Finset.univ.image f1) (Finset.univ.image f2) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  have hd2 : Disjoint ((Finset.univ.image f1) ∪ (Finset.univ.image f2)) (S_a.image f3) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1'; cases h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1'; cases h
  rw [Finset.prod_union hd2, Finset.prod_union hd1,
    Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h),
    Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective (Sum.inr_injective h)),
    Finset.prod_image (fun _ _ _ _ h => Sum.inr_injective (Sum.inr_injective h)),
    ← Finset.prod_mul_distrib]
  simp only [laurentPt, f3, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Finsupp.prod, Finsupp.comapDomain_apply, S_a]; rfl

lemma eval_laurentPt_normTS {r : ℕ} {α K : Type} [Field K]
    (t : Fin r → Kˣ) (a : α → K)
    (p : MvPolynomial (Fin r ⊕ Fin r ⊕ α) K) :
    eval (laurentPt t a) (normTS p) = eval (laurentPt t a) p := by
  classical
  unfold normTS
  rw [map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  rw [prod_laurentPt_split t a (normMon μ), prod_laurentPt_split t a μ]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    let u := μ (Sum.inl j)
    let v := μ (Sum.inr (Sum.inl j))
    let d := min u v
    rw [normMon_inl, normMon_inr_inl]
    have hmul1 : (t j).val * ((t j)⁻¹).val = 1 := (t j).mul_inv
    have hcanc : (t j).val ^ d * ((t j)⁻¹).val ^ d = 1 := by
      rw [← mul_pow, hmul1, one_pow]
    calc (t j).val ^ (u - d) * ((t j)⁻¹).val ^ (v - d)
        = (t j).val ^ (u - d) * ((t j)⁻¹).val ^ (v - d) * ((t j).val ^ d * ((t j)⁻¹).val ^ d) := by
          rw [hcanc, mul_one]
      _ = ((t j).val ^ (u - d) * (t j).val ^ d) * (((t j)⁻¹).val ^ (v - d) * ((t j)⁻¹).val ^ d) := by ring
      _ = (t j).val ^ u * ((t j)⁻¹).val ^ v := by
          rw [← pow_add, ← pow_add, Nat.sub_add_cancel (Nat.min_le_left u v),
            Nat.sub_add_cancel (Nat.min_le_right u v)]
  · congr 1
    exact Finsupp.ext fun c => by simp [Finsupp.comapDomain_apply, normMon_inr_inr]

/-- A multivariate polynomial over an infinite field vanishing whenever every variable in `S_nz`
is nonzero is identically zero. -/
lemma mvpoly_eq_zero_of_eval_ne_zero
    {σ K : Type} [Field K] [Infinite K]
    (S_nz : σ → Prop)
    (p : MvPolynomial σ K)
    (h : ∀ x : σ → K, (∀ i, S_nz i → x i ≠ 0) → eval x p = 0) :
    p = 0 := by
  classical
  have haux : ∀ (s : Finset σ) (q : MvPolynomial σ K),
      (∀ i, (∃ μ ∈ q.support, i ∈ μ.support) → i ∈ s) →
      (∀ x : σ → K, (∀ i, S_nz i → x i ≠ 0) → eval x q = 0) → q = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro q hvars hq
      have hq_C : q = C (q.coeff 0) := by
        ext μ
        by_cases hμ : μ = 0
        · subst hμ; simp
        · rw [coeff_C, ite_eq_right (Ne.symm hμ)]
          by_contra hc
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hμ
          exact (Finset.notMem_empty i) (hvars i ⟨μ, mem_support_iff.mpr hc, hi⟩)
      rw [hq_C]
      have h0 := hq (fun _ => 1) (fun _ _ => one_ne_zero)
      rw [hq_C, eval_C] at h0
      rw [h0, map_zero]
    | @insert i s hi ih =>
      intro q hvars hq
      let q_poly : Polynomial (MvPolynomial σ K) :=
        ∑ μ ∈ q.support, Polynomial.monomial (μ i) (monomial (μ.erase i) (q.coeff μ))
      have heval_poly : ∀ (x : σ → K) (t : K),
          Polynomial.eval₂ (eval₂Hom (RingHom.id K) x) t q_poly =
            eval (Function.update x i t) q := fun x t => by
        dsimp only [q_poly]
        change Polynomial.eval₂RingHom (eval₂Hom (RingHom.id K) x) t _ = _
        rw [map_sum]
        conv_rhs => rw [q.as_sum, map_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        change Polynomial.eval₂ (eval₂Hom (RingHom.id K) x) t _ = _
        rw [Polynomial.eval₂_monomial, eval_monomial, coe_eval₂Hom, eval₂_id, eval_monomial]
        have hp : μ.prod (fun j e => Function.update x i t j ^ e) =
            (μ.erase i).prod (fun j e => x j ^ e) * t ^ μ i := by
          have hs : (μ.erase i).support ⊆ μ.support := by
            intro j hj; simp only [Finsupp.mem_support_iff, Finsupp.erase_apply] at hj ⊢
            split_ifs at hj
            · exact (hj rfl).elim
            · exact hj
          rw [Finsupp.prod_of_support_subset (μ.erase i) hs _ (fun _ _ => pow_zero _), Finsupp.prod]
          by_cases hmi : i ∈ μ.support
          · conv_lhs => rw [← Finset.mul_prod_erase μ.support _ hmi]
            conv_rhs => rw [← Finset.mul_prod_erase μ.support (fun j => x j ^ (μ.erase i) j) hmi]
            rw [Function.update_self, mul_comm (t ^ μ i), Finsupp.erase_same, pow_zero, one_mul]
            congr 1
            exact Finset.prod_congr rfl fun j hj => by
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              rw [Finsupp.erase_ne hji, Function.update_of_ne hji]
          · rw [Finsupp.notMem_support_iff.mp hmi, pow_zero, mul_one]
            exact Finset.prod_congr rfl fun j hj => by
              have hji : j ≠ i := fun he => hmi (he ▸ hj)
              rw [Finsupp.erase_ne hji, Function.update_of_ne hji]
        rw [hp, mul_assoc]
      have hsum_coeff : ∀ (T : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → Polynomial (MvPolynomial σ K)) (d : ℕ),
          (∑ μ ∈ T, f μ).coeff d = ∑ μ ∈ T, (f μ).coeff d := fun T f d =>
        map_sum (Polynomial.lcoeff (MvPolynomial σ K) d) f T
      have hcoeff_0 : ∀ d : ℕ, q_poly.coeff d = 0 := fun d => by
        refine ih (q_poly.coeff d) ?_ ?_
        · rintro j ⟨μ, hμ, hjμ⟩
          dsimp only [q_poly] at hμ
          rw [mem_support_iff, hsum_coeff, coeff_sum] at hμ
          have hex : ∃ ν ∈ q.support,
              ((Polynomial.monomial (ν i) (monomial (ν.erase i) (q.coeff ν))).coeff d).coeff μ ≠ 0 := by
            by_contra hall; push Not at hall
            exact hμ (Finset.sum_eq_zero fun ν hν => hall ν hν)
          obtain ⟨ν, hν, hν0⟩ := hex
          by_cases hd : ν i = d
          · rw [hd, Polynomial.coeff_monomial_same, coeff_monomial] at hν0
            by_cases hμe : ν.erase i = μ
            · subst hμe
              have hj_ne : j ≠ i := fun he => by
                have := Finsupp.mem_support_iff.mp hjμ
                rw [he, Finsupp.erase_same] at this; exact this rfl
              have hjν : j ∈ ν.support := Finsupp.mem_support_iff.mpr (by
                simpa [Finsupp.erase_ne hj_ne] using Finsupp.mem_support_iff.mp hjμ)
              have hmem := hvars j ⟨ν, hν, hjν⟩
              exact (Finset.mem_insert.mp hmem).resolve_left hj_ne
            · rw [ite_eq_right hμe] at hν0; exact (hν0 rfl).elim
          · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hd)] at hν0; exact (hν0 rfl).elim
        · intro x hx
          have hp0 : Polynomial.map (eval₂Hom (RingHom.id K) x) q_poly = 0 := by
            apply Polynomial.eq_zero_of_infinite_isRoot
            have hinf : (Set.univ \ ({0} : Set K)).Infinite :=
              (Set.infinite_univ (α := K)).sdiff (Set.finite_singleton (0 : K))
            refine hinf.mono fun t ht => ?_
            change Polynomial.eval t (Polynomial.map (eval₂Hom (RingHom.id K) x) q_poly) = 0
            rw [Polynomial.eval_map, heval_poly]
            exact hq (Function.update x i t) fun j hj => by
              by_cases hji : j = i
              · subst hji; simpa using ht.2
              · rw [Function.update_of_ne hji]; exact hx j hj
          have := congrArg (fun r : Polynomial K => r.coeff d) hp0
          simpa [Polynomial.coeff_map, eval₂_id] using this
      have hq_eq : q = ∑ d ∈ q_poly.support, X i ^ d * q_poly.coeff d := by
        dsimp only [q_poly]
        conv_lhs => rw [q.as_sum]
        have hsub : (∑ μ ∈ q.support, Polynomial.monomial (μ i) (monomial (μ.erase i) (q.coeff μ))).support ⊆
            q.support.image (fun μ => μ i) := fun d hd => by
          rw [Polynomial.mem_support_iff, hsum_coeff] at hd
          by_contra hnot
          apply hd; refine Finset.sum_eq_zero fun μ hμ => ?_
          rw [Polynomial.coeff_monomial_of_ne _ (fun he => hnot (Finset.mem_image.mpr ⟨μ, hμ, he.symm⟩))]
        rw [Finset.sum_subset hsub fun d _ hd => by rw [Polynomial.notMem_support_iff.mp hd, mul_zero]]
        simp_rw [hsum_coeff, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        symm
        rw [Finset.sum_eq_single (μ i)
          (fun d _ hne => by rw [Polynomial.coeff_monomial_of_ne _ hne, mul_zero])
          (fun h => (h (Finset.mem_image.mpr ⟨μ, hμ, rfl⟩)).elim)]
        rw [Polynomial.coeff_monomial_same, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
          Finsupp.single_add_erase]
      rw [hq_eq]
      exact Finset.sum_eq_zero fun d _ => by rw [hcoeff_0 d, mul_zero]
  exact haux (p.support.biUnion Finsupp.support) p (fun i ⟨μ, hμ, hi⟩ =>
    Finset.mem_biUnion.mpr ⟨μ, hμ, hi⟩) h

/-- Over any infinite field `K`, `normTS p = 0` iff `p` vanishes at `(t, t⁻¹, a)` for all
`t : Fin r → Kˣ` and `a : α → K`. -/
lemma normTS_eq_zero_iff_eval {r : ℕ} {α K : Type} [Field K] [Infinite K]
    (p : MvPolynomial (Fin r ⊕ Fin r ⊕ α) K) :
    normTS p = 0 ↔ ∀ (t : Fin r → Kˣ) (a : α → K), eval (laurentPt t a) p = 0 := by
  classical
  constructor
  · intro h0 t a
    rw [← eval_laurentPt_normTS, h0, map_zero]
  · intro hev
    let np := normTS p
    let D : Fin r → ℕ := fun j => np.support.sup fun μ => μ (Sum.inr (Sum.inl j))
    let f3 : α → Fin r ⊕ Fin r ⊕ α := fun c => Sum.inr (Sum.inr c)
    let shift : ((Fin r ⊕ Fin r ⊕ α) →₀ ℕ) → ((Fin r ⊕ α) →₀ ℕ) := fun μ =>
      Finsupp.onFinset (Finset.univ.image Sum.inl ∪
          (μ.comapDomain f3 (Sum.inr_injective.comp Sum.inr_injective).injOn).support.image Sum.inr)
        (fun x => match x with
          | Sum.inl j => D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j))
          | Sum.inr a => μ (Sum.inr (Sum.inr a)))
        (fun x hx => by
          cases x with
          | inl j => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          | inr a =>
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finsupp.mem_support_iff.mpr (by simpa [Finsupp.comapDomain_apply, f3] using hx))))
    have hnorm_prop : ∀ μ ∈ np.support, ∀ j : Fin r,
        min (μ (Sum.inl j)) (μ (Sum.inr (Sum.inl j))) = 0 := fun μ hμ j => by
      have hex : ∃ ν ∈ p.support, normMon ν = μ := by
        by_contra hall; push Not at hall
        apply mem_support_iff.mp hμ
        change (∑ ν ∈ p.support, monomial (normMon ν) (p.coeff ν)).coeff μ = 0
        rw [coeff_sum]
        exact Finset.sum_eq_zero fun ν hν => by simp [coeff_monomial, hall ν hν]
      obtain ⟨ν, -, rfl⟩ := hex
      rw [normMon_inl, normMon_inr_inl]; omega
    have hshift_inj : Set.InjOn shift (np.support : Set _) := fun μ₁ hμ₁ μ₂ hμ₂ heq => by
      ext x; cases x with
      | inl j =>
        have h1 := hnorm_prop μ₁ hμ₁ j
        have h2 := hnorm_prop μ₂ hμ₂ j
        have hd1 : μ₁ (Sum.inr (Sum.inl j)) ≤ D j := Finset.le_sup (f := fun ν => ν (Sum.inr (Sum.inl j))) hμ₁
        have hd2 : μ₂ (Sum.inr (Sum.inl j)) ≤ D j := Finset.le_sup (f := fun ν => ν (Sum.inr (Sum.inl j))) hμ₂
        have hj := congrArg (fun f : (Fin r ⊕ α) →₀ ℕ => f (Sum.inl j)) heq
        change D j + μ₁ (Sum.inl j) - μ₁ (Sum.inr (Sum.inl j)) =
          D j + μ₂ (Sum.inl j) - μ₂ (Sum.inr (Sum.inl j)) at hj
        omega
      | inr y => cases y with
        | inl j =>
          have h1 := hnorm_prop μ₁ hμ₁ j
          have h2 := hnorm_prop μ₂ hμ₂ j
          have hd1 : μ₁ (Sum.inr (Sum.inl j)) ≤ D j := Finset.le_sup (f := fun ν => ν (Sum.inr (Sum.inl j))) hμ₁
          have hd2 : μ₂ (Sum.inr (Sum.inl j)) ≤ D j := Finset.le_sup (f := fun ν => ν (Sum.inr (Sum.inl j))) hμ₂
          have hj := congrArg (fun f : (Fin r ⊕ α) →₀ ℕ => f (Sum.inl j)) heq
          change D j + μ₁ (Sum.inl j) - μ₁ (Sum.inr (Sum.inl j)) =
            D j + μ₂ (Sum.inl j) - μ₂ (Sum.inr (Sum.inl j)) at hj
          omega
        | inr a =>
          exact congrArg (fun f : (Fin r ⊕ α) →₀ ℕ => f (Sum.inr a)) heq
    let q : MvPolynomial (Fin r ⊕ α) K := ∑ μ ∈ np.support, monomial (shift μ) (np.coeff μ)
    have hq_0 : q = 0 := by
      refine mvpoly_eq_zero_of_eval_ne_zero (fun x => x.isLeft) q fun x hx => ?_
      let t : Fin r → Kˣ := fun j => Units.mk0 (x (Sum.inl j)) (hx (Sum.inl j) rfl)
      let a : α → K := fun c => x (Sum.inr c)
      have h0 : (∏ j : Fin r, (t j).val ^ D j) * eval (laurentPt t a) np = 0 := by
        rw [eval_laurentPt_normTS, hev t a, mul_zero]
      refine Eq.trans ?_ h0
      dsimp only [q]; rw [map_sum]
      conv_rhs => rw [np.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [eval_monomial, eval_monomial, mul_left_comm]
      congr 1
      have hL : (shift μ).prod (fun y e => x y ^ e) =
          (∏ j : Fin r, (t j).val ^ (D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j)))) *
            (μ.comapDomain f3 (Sum.inr_injective.comp Sum.inr_injective).injOn).prod
              (fun c e => a c ^ e) := by
        let S_a := (μ.comapDomain f3 (Sum.inr_injective.comp Sum.inr_injective).injOn).support
        let S_all : Finset (Fin r ⊕ α) := (Finset.univ.image Sum.inl) ∪ (S_a.image Sum.inr)
        have hsub : (shift μ).support ⊆ S_all := fun y hy => by
          rw [Finsupp.mem_support_iff] at hy
          cases y with
          | inl j => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          | inr c =>
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finsupp.mem_support_iff.mpr (by simpa [shift, Finsupp.comapDomain_apply, f3] using hy)))
        rw [Finsupp.prod_of_support_subset (shift μ) hsub _ (fun _ _ => pow_zero _)]
        have hd : Disjoint (Finset.univ.image (Sum.inl : Fin r → Fin r ⊕ α)) (S_a.image Sum.inr) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
        rw [Finset.prod_union hd,
          Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h),
          Finset.prod_image (fun _ _ _ _ h => Sum.inr_injective h)]
        simp only [shift, t, a, f3, Finsupp.prod, Finsupp.comapDomain_apply, S_a,
          Finsupp.onFinset_apply, Units.val_mk0]
      rw [hL, prod_laurentPt_split t a μ, ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun j _ => ?_
      have hd : μ (Sum.inr (Sum.inl j)) ≤ D j := Finset.le_sup (f := fun ν => ν (Sum.inr (Sum.inl j))) hμ
      have hmul_c : (t j).val ^ (D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j))) *
          (t j).val ^ μ (Sum.inr (Sum.inl j)) =
          (t j).val ^ D j * (t j).val ^ μ (Sum.inl j) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hinv_c : (t j).val ^ μ (Sum.inr (Sum.inl j)) * ((t j)⁻¹).val ^ μ (Sum.inr (Sum.inl j)) = 1 := by
        rw [← mul_pow, show (t j).val * ((t j)⁻¹).val = 1 from (t j).mul_inv, one_pow]
      calc (t j).val ^ (D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j)))
          = (t j).val ^ (D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j))) *
              ((t j).val ^ μ (Sum.inr (Sum.inl j)) * ((t j)⁻¹).val ^ μ (Sum.inr (Sum.inl j))) := by
            rw [hinv_c, mul_one]
        _ = ((t j).val ^ (D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j))) *
              (t j).val ^ μ (Sum.inr (Sum.inl j))) * ((t j)⁻¹).val ^ μ (Sum.inr (Sum.inl j)) := by ring
        _ = (t j).val ^ D j * ((t j).val ^ μ (Sum.inl j) * ((t j)⁻¹).val ^ μ (Sum.inr (Sum.inl j))) := by
            rw [hmul_c, mul_assoc]
    ext μ
    by_cases hμ : μ ∈ np.support
    · have h0 := congrArg (fun r : MvPolynomial (Fin r ⊕ α) K => r.coeff (shift μ)) hq_0
      dsimp only [q] at h0
      rw [coeff_sum, Finset.sum_eq_single μ
        (fun ν hν hne => by simp [coeff_monomial, show shift ν ≠ shift μ from fun h => hne (hshift_inj hν hμ h)])
        (fun h => (h hμ).elim), coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at h0
      exact h0
    · exact notMem_support_iff.mp hμ

end
end V4UMPA
