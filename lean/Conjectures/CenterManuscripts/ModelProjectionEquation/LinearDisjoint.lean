import Mathlib
import Conjectures.CenterManuscripts.ModelBirationalGenus

/- SPDX-License-Identifier: Apache-2.0 -/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionEquation

open MvPolynomial

lemma exists_linearMap_apply_eq_one {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {x : E₂} (hx : x ≠ 0) : ∃ π : E₂ →ₗ[E₁] E₁, π x = 1 := by
  let f : E₁ →ₗ[E₁] E₂ := LinearMap.toSpanSingleton E₁ E₂ x
  have hker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    change c • x = 0 at hc
    rw [Algebra.smul_def] at hc
    have h0 : algebraMap E₁ E₂ c = 0 := (mul_eq_zero.mp hc).resolve_right hx
    exact (algebraMap E₁ E₂).injective (h0.trans (map_zero _).symm)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨π, ?_⟩
  have h1 := LinearMap.congr_fun hπ 1
  simpa [f] using h1

private def mapLinFun {σ E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (π : E₂ →ₗ[E₁] E₁) (p : MvPolynomial σ E₂) : MvPolynomial σ E₁ :=
  ∑ d ∈ p.support, monomial d (π (p.coeff d))

private lemma coeff_mapLinFun {σ E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (π : E₂ →ₗ[E₁] E₁) (p : MvPolynomial σ E₂) (d : σ →₀ ℕ) :
    (mapLinFun π p).coeff d = π (p.coeff d) := by
  classical
  unfold mapLinFun
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

def mapLin {σ E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (π : E₂ →ₗ[E₁] E₁) : MvPolynomial σ E₂ →ₗ[E₁] MvPolynomial σ E₁ where
  toFun := mapLinFun π
  map_add' p q := by
    ext d
    rw [coeff_mapLinFun, MvPolynomial.coeff_add, MvPolynomial.coeff_add, map_add,
      coeff_mapLinFun, coeff_mapLinFun]
  map_smul' c p := by
    ext d
    rw [RingHom.id_apply, coeff_mapLinFun, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
      map_smul, coeff_mapLinFun]

lemma coeff_mapLin {σ E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (π : E₂ →ₗ[E₁] E₁) (p : MvPolynomial σ E₂) (d : σ →₀ ℕ) :
    (mapLin π p).coeff d = π (p.coeff d) :=
  coeff_mapLinFun π p d

lemma mapLin_C {σ E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (π : E₂ →ₗ[E₁] E₁) (a : E₂) : mapLin π (C a : MvPolynomial σ E₂) = C (π a) := by
  classical
  ext d
  rw [coeff_mapLin, coeff_C, coeff_C]
  split_ifs
  · rfl
  · exact map_zero π

lemma mapLin_one {σ E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (π : E₂ →ₗ[E₁] E₁) (h1 : π 1 = 1) : mapLin π (1 : MvPolynomial σ E₂) = 1 := by
  rw [← map_one C, mapLin_C, h1, map_one]

lemma mapLin_mul_X {σ E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (π : E₂ →ₗ[E₁] E₁) (p : MvPolynomial σ E₂) (i : σ) :
    mapLin π (p * X i) = mapLin π p * X i := by
  classical
  ext d
  rw [coeff_mapLin, coeff_mul_X', coeff_mul_X']
  split_ifs
  · rw [coeff_mapLin]
  · exact map_zero π

lemma mapLin_mul_map {σ E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (π : E₂ →ₗ[E₁] E₁) (p : MvPolynomial σ E₂) (q : MvPolynomial σ E₁) :
    mapLin π (p * MvPolynomial.map (algebraMap E₁ E₂) q) = mapLin π p * q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [map_C]
    have h1 : p * C (algebraMap E₁ E₂ a) = a • p := by
      ext d
      rw [mul_comm, coeff_C_mul, MvPolynomial.coeff_smul, Algebra.smul_def]
    have h2 : mapLin π p * C a = a • mapLin π p := by
      ext d
      rw [mul_comm, coeff_C_mul, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [h1, h2, map_smul]
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add (MvPolynomial.map (algebraMap E₁ E₂)), mul_add, map_add, h₁, h₂, mul_add]
  | mul_X q i hq =>
    rw [map_mul (MvPolynomial.map (algebraMap E₁ E₂)), map_X, ← mul_assoc, mapLin_mul_X, hq, mul_assoc]

lemma mapLin_C_mul_map {σ E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (π : E₂ →ₗ[E₁] E₁) (c : E₂) (q : MvPolynomial σ E₁) :
    mapLin π (C c * MvPolynomial.map (algebraMap E₁ E₂) q) = C (π c) * q := by
  rw [mapLin_mul_map, mapLin_C]

lemma isUnit_mvPoly_iff_totalDegree_zero {σ K : Type*} [Field K] {p : MvPolynomial σ K} :
    IsUnit p ↔ p ≠ 0 ∧ p.totalDegree = 0 := by
  constructor
  · intro hu
    obtain ⟨c, hc, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    exact ⟨by simp [hc.ne_zero], totalDegree_C c⟩
  · rintro ⟨hp, hd⟩
    have heq := totalDegree_eq_zero_iff_eq_C.mp hd
    have hc : p.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at heq
      exact hp heq
    rw [heq]
    exact (isUnit_iff_ne_zero.mpr hc).map C

theorem irreducible_map_of_isAlgClosed {K L : Type} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] {p : MvPolynomial (Fin 2) K} (hp : Irreducible p) :
    Irreducible (MvPolynomial.map (algebraMap K L) p) := by
  classical
  let ι := algebraMap K L
  have hinj : Function.Injective ι := ι.injective
  have hdeg_map (q : MvPolynomial (Fin 2) K) : (MvPolynomial.map ι q).totalDegree = q.totalDegree := by
    simp only [totalDegree, support_map_of_injective q hinj]
  have hnotu : ¬ IsUnit (MvPolynomial.map ι p) := by
    intro hu
    obtain ⟨_, hdz⟩ := isUnit_mvPoly_iff_totalDegree_zero.mp hu
    rw [hdeg_map] at hdz
    exact hp.not_isUnit (isUnit_mvPoly_iff_totalDegree_zero.mpr ⟨hp.ne_zero, hdz⟩)
  refine ⟨hnotu, ?_⟩
  intro a b hab
  by_contra hboth
  push Not at hboth
  obtain ⟨hna, hnb⟩ := hboth
  have hmp_ne : MvPolynomial.map ι p ≠ 0 := by
    intro h0
    exact hp.ne_zero (MvPolynomial.map_injective ι hinj (h0.trans (map_zero _).symm))
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hmp_ne)
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hmp_ne)
  have hex_nz (r : MvPolynomial (Fin 2) L) (hr0 : r ≠ 0) (hrnu : ¬ IsUnit r) :
      ∃ α ∈ r.support, α ≠ 0 := by
    by_contra! hall
    apply hrnu
    refine isUnit_mvPoly_iff_totalDegree_zero.mpr ⟨hr0, ?_⟩
    apply Nat.eq_zero_of_le_zero
    rw [totalDegree]
    apply Finset.sup_le
    intro α hα
    rw [hall α hα]
    simp
  obtain ⟨α, hα_mem, hα_ne⟩ := hex_nz a ha_ne hna
  obtain ⟨β, hβ_mem, hβ_ne⟩ := hex_nz b hb_ne hnb
  have hca_ne : a.coeff α ≠ 0 := mem_support_iff.mp hα_mem
  have hcb_ne : b.coeff β ≠ 0 := mem_support_iff.mp hβ_mem
  let S : Finset L :=
    a.support.image a.coeff ∪ b.support.image b.coeff ∪ {(a.coeff α)⁻¹, (b.coeff β)⁻¹}
  let A := Algebra.adjoin K (S : Set L)
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  have hexφ : ∃ φ : A →ₐ[K] K, True := by
    by_contra! hnone
    have h10 : (1 : A) = 0 := GenericCharts.detected (K := K) (1 : A) fun f => (hnone f).elim
    exact one_ne_zero h10
  obtain ⟨φ, _⟩ := hexφ
  have hmem_a (d : Fin 2 →₀ ℕ) (hd : d ∈ a.support) : a.coeff d ∈ A :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd))))
  have hmem_b (d : Fin 2 →₀ ℕ) (hd : d ∈ b.support) : b.coeff d ∈ A :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd))))
  have hmem_ainv : (a.coeff α)⁻¹ ∈ A :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp)))
  have hmem_binv : (b.coeff β)⁻¹ ∈ A :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp)))
  let a' : MvPolynomial (Fin 2) A :=
    ∑ d ∈ a.support.attach, monomial d.1 (⟨a.coeff d.1, hmem_a d.1 d.2⟩ : A)
  let b' : MvPolynomial (Fin 2) A :=
    ∑ d ∈ b.support.attach, monomial d.1 (⟨b.coeff d.1, hmem_b d.1 d.2⟩ : A)
  have hmap_a' : MvPolynomial.map A.val.toRingHom a' = a := by
    ext d
    simp only [a', map_sum, map_monomial, coeff_sum, coeff_monomial]
    change (∑ x ∈ a.support.attach, if x.1 = d then a.coeff x.1 else 0) = a.coeff d
    rw [Finset.sum_attach (f := fun e => if e = d then a.coeff e else 0), Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hd).symm
  have hmap_b' : MvPolynomial.map A.val.toRingHom b' = b := by
    ext d
    simp only [b', map_sum, map_monomial, coeff_sum, coeff_monomial]
    change (∑ x ∈ b.support.attach, if x.1 = d then b.coeff x.1 else 0) = b.coeff d
    rw [Finset.sum_attach (f := fun e => if e = d then b.coeff e else 0), Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hd).symm
  have hfacA : MvPolynomial.map (algebraMap K A) p = a' * b' := by
    apply MvPolynomial.map_injective A.val.toRingHom Subtype.val_injective
    rw [MvPolynomial.map_map, map_mul, hmap_a', hmap_b']
    have hcomp : A.val.toRingHom.comp (algebraMap K A) = ι := by
      ext k
      exact A.val.commutes k
    rw [hcomp, hab]
  have hfacK : p = MvPolynomial.map φ.toRingHom a' * MvPolynomial.map φ.toRingHom b' := by
    have h1 := congrArg (MvPolynomial.map φ.toRingHom) hfacA
    rw [MvPolynomial.map_map, map_mul] at h1
    have hcomp : φ.toRingHom.comp (algebraMap K A) = RingHom.id K := by
      ext k
      exact φ.commutes k
    rw [hcomp, MvPolynomial.map_id] at h1
    exact h1
  have hcoeff_a' : a'.coeff α = ⟨a.coeff α, hmem_a α hα_mem⟩ := by
    apply Subtype.ext
    have h := congrArg (fun q : MvPolynomial (Fin 2) L => q.coeff α) hmap_a'
    simpa [coeff_map] using h
  have hcoeff_b' : b'.coeff β = ⟨b.coeff β, hmem_b β hβ_mem⟩ := by
    apply Subtype.ext
    have h := congrArg (fun q : MvPolynomial (Fin 2) L => q.coeff β) hmap_b'
    simpa [coeff_map] using h
  have haK_nz : (MvPolynomial.map φ.toRingHom a').coeff α ≠ 0 := by
    rw [coeff_map, hcoeff_a']
    intro h0
    have hprod : (⟨a.coeff α, hmem_a α hα_mem⟩ : A) * ⟨(a.coeff α)⁻¹, hmem_ainv⟩ = 1 := by
      apply Subtype.ext
      exact mul_inv_cancel₀ hca_ne
    have h2 := congrArg φ hprod
    rw [map_mul, map_one] at h2
    change φ ⟨a.coeff α, hmem_a α hα_mem⟩ = 0 at h0
    rw [h0, zero_mul] at h2
    exact zero_ne_one h2
  have hbK_nz : (MvPolynomial.map φ.toRingHom b').coeff β ≠ 0 := by
    rw [coeff_map, hcoeff_b']
    intro h0
    have hprod : (⟨b.coeff β, hmem_b β hβ_mem⟩ : A) * ⟨(b.coeff β)⁻¹, hmem_binv⟩ = 1 := by
      apply Subtype.ext
      exact mul_inv_cancel₀ hcb_ne
    have h2 := congrArg φ hprod
    rw [map_mul, map_one] at h2
    change φ ⟨b.coeff β, hmem_b β hβ_mem⟩ = 0 at h0
    rw [h0, zero_mul] at h2
    exact zero_ne_one h2
  have hnotu_of_nz {q : MvPolynomial (Fin 2) K} {γ : Fin 2 →₀ ℕ}
      (hγ : γ ≠ 0) (hq : q.coeff γ ≠ 0) : ¬ IsUnit q := by
    intro hu
    obtain ⟨c, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    rw [coeff_C, ite_eq_right (fun h => (hγ h.symm).elim)] at hq
    exact hq rfl
  rcases hp.isUnit_or_isUnit hfacK with hu | hu
  · exact hnotu_of_nz hα_ne haK_nz hu
  · exact hnotu_of_nz hβ_ne hbK_nz hu

lemma irreducible_of_map_field {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p : MvPolynomial (Fin 2) E₁} (hp : Irreducible (MvPolynomial.map (algebraMap E₁ E₂) p)) :
    Irreducible p := by
  let ι := algebraMap E₁ E₂
  have hinj : Function.Injective ι := ι.injective
  have hdeg (q : MvPolynomial (Fin 2) E₁) : (MvPolynomial.map ι q).totalDegree = q.totalDegree := by
    simp only [totalDegree, support_map_of_injective q hinj]
  have hrefl (q : MvPolynomial (Fin 2) E₁) (hu : IsUnit (MvPolynomial.map ι q)) : IsUnit q := by
    obtain ⟨hne, hd⟩ := isUnit_mvPoly_iff_totalDegree_zero.mp hu
    rw [hdeg] at hd
    refine isUnit_mvPoly_iff_totalDegree_zero.mpr ⟨?_, hd⟩
    intro h0
    exact hne (by rw [h0, map_zero])
  refine ⟨fun hu => hp.not_isUnit (hu.map _), ?_⟩
  intro a b hab
  exact (hp.isUnit_or_isUnit (by rw [hab, map_mul])).imp (hrefl a) (hrefl b)

abbrev PlaneCoord (E : Type*) [Field E] (p : MvPolynomial (Fin 2) E) :=
  MvPolynomial (Fin 2) E ⧸ Ideal.span ({p} : Set (MvPolynomial (Fin 2) E))

abbrev PlaneFunc (E : Type*) [Field E] (p : MvPolynomial (Fin 2) E) :=
  FractionRing (PlaneCoord E p)

lemma planeCoord_isPrime {E : Type*} [Field E] {p : MvPolynomial (Fin 2) E} (hp : Irreducible p) :
    (Ideal.span ({p} : Set (MvPolynomial (Fin 2) E))).IsPrime :=
  (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime

def planeCoordMap {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (p : MvPolynomial (Fin 2) E₁) :
    PlaneCoord E₁ p →ₐ[E₁] PlaneCoord E₂ (MvPolynomial.map (algebraMap E₁ E₂) p) :=
  Ideal.Quotient.liftₐ (Ideal.span {p})
    ((Ideal.Quotient.mkₐ E₂ (Ideal.span {MvPolynomial.map (algebraMap E₁ E₂) p})).restrictScalars E₁
      |>.comp (MvPolynomial.mapAlgHom (Algebra.ofId E₁ E₂)))
    (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨q, rfl⟩ := ha
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', map_mul]
      change Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap E₁ E₂) p *
        MvPolynomial.map (algebraMap E₁ E₂) q) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _)

lemma planeCoordMap_mk {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (p : MvPolynomial (Fin 2) E₁) (q : MvPolynomial (Fin 2) E₁) :
    planeCoordMap (E₂ := E₂) p (Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap E₁ E₂) q) := rfl

lemma linearDisjoint_quot {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (p : MvPolynomial (Fin 2) E₁) {ι : Type*} (s : Finset ι)
    (a : ι → PlaneCoord E₁ p) (c : ι → E₂)
    (hsum : ∑ i ∈ s, c i • planeCoordMap (E₂ := E₂) p (a i) = 0)
    (π : E₂ →ₗ[E₁] E₁) :
    ∑ i ∈ s, π (c i) • a i = 0 := by
  classical
  choose q hq using fun i => Ideal.Quotient.mk_surjective (a i)
  let I₂ : Ideal (MvPolynomial (Fin 2) E₂) := Ideal.span {MvPolynomial.map (algebraMap E₁ E₂) p}
  have hmem : ∑ i ∈ s, C (c i) * MvPolynomial.map (algebraMap E₁ E₂) (q i) ∈ I₂ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmk : Ideal.Quotient.mk I₂ (∑ i ∈ s, C (c i) * MvPolynomial.map (algebraMap E₁ E₂) (q i)) =
        ∑ i ∈ s, c i • planeCoordMap (E₂ := E₂) p (a i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hq i, planeCoordMap_mk, map_mul]
      change (algebraMap E₂ (PlaneCoord E₂ _) (c i)) * Ideal.Quotient.mk I₂ _ = _
      exact (Algebra.smul_def (c i) _).symm
    rw [hmk, hsum]
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hlin := congrArg (mapLin π) hr
  rw [map_sum, mul_comm (MvPolynomial.map (algebraMap E₁ E₂) p) r, mapLin_mul_map, mul_comm] at hlin
  have hsum_eq :
      ∑ i ∈ s, mapLin π (C (c i) * MvPolynomial.map (algebraMap E₁ E₂) (q i)) =
        ∑ i ∈ s, C (π (c i)) * q i := by
    refine Finset.sum_congr rfl fun i _ => mapLin_C_mul_map π (c i) (q i)
  rw [hsum_eq] at hlin
  have hmem₁ : ∑ i ∈ s, C (π (c i)) * q i ∈ Ideal.span ({p} : Set (MvPolynomial (Fin 2) E₁)) := by
    rw [Ideal.mem_span_singleton]
    exact ⟨mapLin π r, hlin⟩
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hmem₁
  rw [map_sum] at hz
  have hterm : ∑ i ∈ s, Ideal.Quotient.mk (Ideal.span {p}) (C (π (c i)) * q i) =
      ∑ i ∈ s, π (c i) • a i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hq i, map_mul]
    change algebraMap E₁ (PlaneCoord E₁ p) (π (c i)) * Ideal.Quotient.mk _ (q i) = _
    exact (Algebra.smul_def (π (c i)) _).symm
  rw [← hterm]
  exact hz

lemma planeCoordMap_injective {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (p : MvPolynomial (Fin 2) E₁) :
    Function.Injective (planeCoordMap (E₂ := E₂) p) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨π, hπ⟩ := exists_linearMap_apply_eq_one (E₁ := E₁) (E₂ := E₂) (one_ne_zero)
  have h := linearDisjoint_quot p ({()} : Finset Unit) (fun _ => a) (fun _ => (1 : E₂))
    (by simpa using ha) π
  simpa [hπ] using h

private lemma ringHom_map_sum {A B ι : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (s : Finset ι) (g : ι → A) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  map_sum f g s

def planeFuncMap {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p : MvPolynomial (Fin 2) E₁} (hp₁ : Irreducible p)
    (hp₂ : Irreducible (MvPolynomial.map (algebraMap E₁ E₂) p)) :
    letI := planeCoord_isPrime hp₁
    letI := planeCoord_isPrime hp₂
    PlaneFunc E₁ p →ₐ[E₁] PlaneFunc E₂ (MvPolynomial.map (algebraMap E₁ E₂) p) := by
  haveI := planeCoord_isPrime hp₁
  haveI := planeCoord_isPrime hp₂
  let p₂ := MvPolynomial.map (algebraMap E₁ E₂) p
  let g : PlaneCoord E₁ p →+* PlaneFunc E₂ p₂ :=
    (algebraMap (PlaneCoord E₂ p₂) (PlaneFunc E₂ p₂)).comp (planeCoordMap (E₂ := E₂) p).toRingHom
  have hginj : Function.Injective g :=
    (IsFractionRing.injective (PlaneCoord E₂ p₂) (PlaneFunc E₂ p₂)).comp
      (planeCoordMap_injective (E₂ := E₂) p)
  refine { toRingHom := IsFractionRing.lift hginj, commutes' := ?_ }
  intro c
  rw [IsScalarTower.algebraMap_apply E₁ (PlaneCoord E₁ p) (PlaneFunc E₁ p)]
  change IsFractionRing.lift hginj (algebraMap (PlaneCoord E₁ p) (PlaneFunc E₁ p)
      (algebraMap E₁ (PlaneCoord E₁ p) c)) = algebraMap E₁ (PlaneFunc E₂ p₂) c
  rw [IsFractionRing.lift_algebraMap]
  change algebraMap (PlaneCoord E₂ p₂) (PlaneFunc E₂ p₂)
      (planeCoordMap (E₂ := E₂) p (algebraMap E₁ (PlaneCoord E₁ p) c)) =
    algebraMap E₁ (PlaneFunc E₂ p₂) c
  rw [(planeCoordMap (E₂ := E₂) p).commutes c,
    ← IsScalarTower.algebraMap_apply E₁ (PlaneCoord E₂ p₂) (PlaneFunc E₂ p₂)]

lemma planeFuncMap_algebraMap {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p : MvPolynomial (Fin 2) E₁} (hp₁ : Irreducible p)
    (hp₂ : Irreducible (MvPolynomial.map (algebraMap E₁ E₂) p))
    (a : PlaneCoord E₁ p) :
    letI := planeCoord_isPrime hp₁
    letI := planeCoord_isPrime hp₂
    planeFuncMap hp₁ hp₂ (algebraMap (PlaneCoord E₁ p) (PlaneFunc E₁ p) a) =
      algebraMap (PlaneCoord E₂ (MvPolynomial.map (algebraMap E₁ E₂) p))
        (PlaneFunc E₂ (MvPolynomial.map (algebraMap E₁ E₂) p))
        (planeCoordMap (E₂ := E₂) p a) := by
  have := planeCoord_isPrime hp₁
  have := planeCoord_isPrime hp₂
  let p₂ := MvPolynomial.map (algebraMap E₁ E₂) p
  let g : PlaneCoord E₁ p →+* PlaneFunc E₂ p₂ :=
    (algebraMap (PlaneCoord E₂ p₂) (PlaneFunc E₂ p₂)).comp (planeCoordMap (E₂ := E₂) p).toRingHom
  have hginj : Function.Injective g :=
    (IsFractionRing.injective (PlaneCoord E₂ p₂) (PlaneFunc E₂ p₂)).comp
      (planeCoordMap_injective (E₂ := E₂) p)
  exact IsFractionRing.lift_algebraMap hginj a

lemma linearDisjoint_frac {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p : MvPolynomial (Fin 2) E₁} (hp₁ : Irreducible p)
    (hp₂ : Irreducible (MvPolynomial.map (algebraMap E₁ E₂) p))
    {ι : Type*} (s : Finset ι)
    (a : ι → PlaneFunc E₁ p) (c : ι → E₂)
    (hsum : letI := planeCoord_isPrime hp₁; letI := planeCoord_isPrime hp₂;
      ∑ i ∈ s, c i • planeFuncMap hp₁ hp₂ (a i) = 0)
    (π : E₂ →ₗ[E₁] E₁) :
    letI := planeCoord_isPrime hp₁
    ∑ i ∈ s, π (c i) • a i = 0 := by
  classical
  have := planeCoord_isPrime hp₁
  have := planeCoord_isPrime hp₂
  let p₂ := MvPolynomial.map (algebraMap E₁ E₂) p
  let j₁ : PlaneCoord E₁ p →+* PlaneFunc E₁ p := algebraMap _ _
  let j₂ : PlaneCoord E₂ p₂ →+* PlaneFunc E₂ p₂ := algebraMap _ _
  have hclear : ∃ (d : PlaneCoord E₁ p), d ≠ 0 ∧ ∀ i ∈ s, ∃ b : PlaneCoord E₁ p,
      j₁ d * a i = j₁ b := by
    have h1 (i : ι) : ∃ b : PlaneCoord E₁ p, ∃ d : PlaneCoord E₁ p, d ≠ 0 ∧ j₁ d * a i = j₁ b := by
      obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj (nonZeroDivisors (PlaneCoord E₁ p)) (a i)
      refine ⟨b, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
      simpa [j₁, mul_comm] using hbd
    choose b d hd hbd using h1
    refine ⟨∏ i ∈ s, d i, Finset.prod_ne_zero_iff.mpr (fun i _ => hd i), fun i hi => ?_⟩
    refine ⟨(∏ j ∈ s.erase i, d j) * b i, ?_⟩
    rw [j₁.map_mul, ← hbd i, ← mul_assoc, ← j₁.map_mul, Finset.prod_erase_mul s d hi]
  obtain ⟨d, hd0, hda⟩ := hclear
  choose b hb using fun i : s => hda i.1 i.2
  let b' : ι → PlaneCoord E₁ p := fun i => if h : i ∈ s then b ⟨i, h⟩ else 0
  have hb' (i : ι) (hi : i ∈ s) : j₁ d * a i = j₁ (b' i) := by
    simp only [b', dite_eq_left hi]
    exact hb ⟨i, hi⟩
  have hsumA₂ : ∑ i ∈ s, c i • planeCoordMap (E₂ := E₂) p (b' i) = 0 := by
    apply IsFractionRing.injective (PlaneCoord E₂ p₂) (PlaneFunc E₂ p₂)
    change j₂ (∑ i ∈ s, c i • planeCoordMap (E₂ := E₂) p (b' i)) = j₂ 0
    rw [j₂.map_zero, ringHom_map_sum j₂]
    have heq : ∑ i ∈ s, j₂ (c i • planeCoordMap (E₂ := E₂) p (b' i)) =
        j₂ (planeCoordMap (E₂ := E₂) p d) * ∑ i ∈ s, c i • planeFuncMap hp₁ hp₂ (a i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Algebra.smul_def (c i) (planeCoordMap (E₂ := E₂) p (b' i)), j₂.map_mul,
        Algebra.smul_def (c i) (planeFuncMap hp₁ hp₂ (a i))]
      have hcomm : j₂ (algebraMap E₂ (PlaneCoord E₂ p₂) (c i)) =
          algebraMap E₂ (PlaneFunc E₂ p₂) (c i) := rfl
      rw [hcomm]
      have hbi : j₂ (planeCoordMap (E₂ := E₂) p (b' i)) = planeFuncMap hp₁ hp₂ (j₁ (b' i)) :=
        (planeFuncMap_algebraMap hp₁ hp₂ (b' i)).symm
      have hdi : j₂ (planeCoordMap (E₂ := E₂) p d) = planeFuncMap hp₁ hp₂ (j₁ d) :=
        (planeFuncMap_algebraMap hp₁ hp₂ d).symm
      rw [hbi, ← hb' i hi, map_mul, ← hdi]
      ring
    rw [heq, hsum, mul_zero]
  have hsumA₁ : ∑ i ∈ s, π (c i) • b' i = 0 :=
    linearDisjoint_quot p s b' c hsumA₂ π
  have hmul : j₁ d * ∑ i ∈ s, π (c i) • a i = 0 := by
    rw [Finset.mul_sum]
    have heq : ∑ i ∈ s, j₁ d * (π (c i) • a i) = j₁ (∑ i ∈ s, π (c i) • b' i) := by
      rw [ringHom_map_sum j₁]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Algebra.smul_def (π (c i)) (a i), Algebra.smul_def (π (c i)) (b' i), j₁.map_mul]
      have hcomm : j₁ (algebraMap E₁ (PlaneCoord E₁ p) (π (c i))) =
          algebraMap E₁ (PlaneFunc E₁ p) (π (c i)) := rfl
      rw [hcomm, ← hb' i hi]
      ring
    rw [heq, hsumA₁, j₁.map_zero]
  have hdF : j₁ d ≠ 0 := by
    intro h0
    exact hd0 (IsFractionRing.injective (PlaneCoord E₁ p) (PlaneFunc E₁ p) (h0.trans (j₁.map_zero).symm))
  exact (mul_eq_zero.mp hmul).resolve_left hdF

lemma finrank_span_map {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p : MvPolynomial (Fin 2) E₁} (hp₁ : Irreducible p)
    (hp₂ : Irreducible (MvPolynomial.map (algebraMap E₁ E₂) p))
    {ι : Type*} [Fintype ι] (a : ι → PlaneFunc E₁ p) :
    letI := planeCoord_isPrime hp₁
    letI := planeCoord_isPrime hp₂
    Module.finrank E₂ (Submodule.span E₂ (Set.range (fun i => planeFuncMap hp₁ hp₂ (a i)))) =
      Module.finrank E₁ (Submodule.span E₁ (Set.range a)) := by
  classical
  have := planeCoord_isPrime hp₁
  have := planeCoord_isPrime hp₂
  let W₁ : Submodule E₁ (PlaneFunc E₁ p) := Submodule.span E₁ (Set.range a)
  let W₂ : Submodule E₂ (PlaneFunc E₂ (MvPolynomial.map (algebraMap E₁ E₂) p)) :=
    Submodule.span E₂ (Set.range (fun i => planeFuncMap hp₁ hp₂ (a i)))
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent E₁ (Set.range a)
  have hs_fin : s.Finite := (Set.finite_range a).subset hs_sub
  let t : Finset (PlaneFunc E₁ p) := hs_fin.toFinset
  have ht_coe : (t : Set (PlaneFunc E₁ p)) = s := hs_fin.coe_toFinset
  have ht_li : LinearIndependent E₁ (fun x : t => (x : PlaneFunc E₁ p)) := by
    rw [← ht_coe] at hs_li
    exact hs_li
  have ht_span : Submodule.span E₁ (Set.range (fun x : t => (x : PlaneFunc E₁ p))) = W₁ := by
    rw [Subtype.range_coe_subtype]
    change Submodule.span E₁ (t : Set (PlaneFunc E₁ p)) = W₁
    rw [ht_coe]
    exact hs_span
  have hcard₁ : Module.finrank E₁ W₁ = t.card := by
    have hb : Module.Basis t E₁ W₁ :=
      Module.Basis.span ht_li |>.map (LinearEquiv.ofEq _ _ ht_span)
    rw [Module.finrank_eq_card_basis hb, Fintype.card_coe]
  let b₂ : t → PlaneFunc E₂ (MvPolynomial.map (algebraMap E₁ E₂) p) :=
    fun x => planeFuncMap hp₁ hp₂ x.1
  have hb₂_li : LinearIndependent E₂ b₂ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    by_contra hx
    obtain ⟨π, hπ⟩ := exists_linearMap_apply_eq_one (E₁ := E₁) (E₂ := E₂) hx
    have hlin := linearDisjoint_frac hp₁ hp₂ Finset.univ (fun y : t => y.1) g hg π
    have h0 := (Fintype.linearIndependent_iff.mp ht_li) (fun y => π (g y)) hlin x
    rw [hπ] at h0
    exact one_ne_zero h0
  have hb₂_span : Submodule.span E₂ (Set.range b₂) = W₂ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have hx : x.1 ∈ Set.range a := hs_sub (ht_coe ▸ x.2)
      obtain ⟨i, hi⟩ := hx
      apply Submodule.subset_span
      exact ⟨i, by simp [b₂, hi]⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hmem : a i ∈ Submodule.span E₁ (t : Set (PlaneFunc E₁ p)) := by
        rw [ht_coe, hs_span]
        exact Submodule.subset_span ⟨i, rfl⟩
      rw [Submodule.mem_span_finset] at hmem
      obtain ⟨f, _, hf_eq⟩ := hmem
      have hmap : planeFuncMap hp₁ hp₂ (a i) =
          ∑ x ∈ t.attach, (algebraMap E₁ E₂ (f x.1)) • b₂ x := by
        rw [← hf_eq, map_sum]
        rw [← Finset.sum_attach t (fun y => planeFuncMap hp₁ hp₂ (f y • y))]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [AlgHom.map_smul_of_tower]
        exact (algebraMap_smul E₂ (f x.1) (b₂ x)).symm
      rw [hmap]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  have hcard₂ : Module.finrank E₂ W₂ = t.card := by
    have hb : Module.Basis t E₂ W₂ :=
      Module.Basis.span hb₂_li |>.map (LinearEquiv.ofEq _ _ hb₂_span)
    rw [Module.finrank_eq_card_basis hb, Fintype.card_coe]
  rw [hcard₁, hcard₂]

def planeCoordMapEq {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p₁ : MvPolynomial (Fin 2) E₁} {p₂ : MvPolynomial (Fin 2) E₂}
    (heq : MvPolynomial.map (algebraMap E₁ E₂) p₁ = p₂) :
    PlaneCoord E₁ p₁ →ₐ[E₁] PlaneCoord E₂ p₂ := by
  subst heq
  exact planeCoordMap (E₂ := E₂) p₁

lemma planeCoordMapEq_mk {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p₁ : MvPolynomial (Fin 2) E₁} {p₂ : MvPolynomial (Fin 2) E₂}
    (heq : MvPolynomial.map (algebraMap E₁ E₂) p₁ = p₂) (q : MvPolynomial (Fin 2) E₁) :
    planeCoordMapEq heq (Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap E₁ E₂) q) := by
  subst heq
  rfl

def planeFuncMapEq {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p₁ : MvPolynomial (Fin 2) E₁} {p₂ : MvPolynomial (Fin 2) E₂}
    (hp₁ : Irreducible p₁) (hp₂ : Irreducible p₂)
    (heq : MvPolynomial.map (algebraMap E₁ E₂) p₁ = p₂) :
    letI := planeCoord_isPrime hp₁
    letI := planeCoord_isPrime hp₂
    PlaneFunc E₁ p₁ →ₐ[E₁] PlaneFunc E₂ p₂ := by
  subst heq
  exact planeFuncMap hp₁ hp₂

lemma planeFuncMapEq_algebraMap {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p₁ : MvPolynomial (Fin 2) E₁} {p₂ : MvPolynomial (Fin 2) E₂}
    (hp₁ : Irreducible p₁) (hp₂ : Irreducible p₂)
    (heq : MvPolynomial.map (algebraMap E₁ E₂) p₁ = p₂) (a : PlaneCoord E₁ p₁) :
    letI := planeCoord_isPrime hp₁
    letI := planeCoord_isPrime hp₂
    planeFuncMapEq hp₁ hp₂ heq (algebraMap (PlaneCoord E₁ p₁) (PlaneFunc E₁ p₁) a) =
      algebraMap (PlaneCoord E₂ p₂) (PlaneFunc E₂ p₂) (planeCoordMapEq heq a) := by
  subst heq
  exact planeFuncMap_algebraMap hp₁ hp₂ a

lemma linearDisjoint_frac_eq {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p₁ : MvPolynomial (Fin 2) E₁} {p₂ : MvPolynomial (Fin 2) E₂}
    (hp₁ : Irreducible p₁) (hp₂ : Irreducible p₂)
    (heq : MvPolynomial.map (algebraMap E₁ E₂) p₁ = p₂)
    {ι : Type*} (s : Finset ι)
    (a : ι → PlaneFunc E₁ p₁) (c : ι → E₂)
    (hsum : letI := planeCoord_isPrime hp₁; letI := planeCoord_isPrime hp₂;
      ∑ i ∈ s, c i • planeFuncMapEq hp₁ hp₂ heq (a i) = 0)
    (π : E₂ →ₗ[E₁] E₁) :
    letI := planeCoord_isPrime hp₁
    ∑ i ∈ s, π (c i) • a i = 0 := by
  subst heq
  exact linearDisjoint_frac hp₁ hp₂ s a c hsum π

lemma finrank_span_map_eq {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    {p₁ : MvPolynomial (Fin 2) E₁} {p₂ : MvPolynomial (Fin 2) E₂}
    (hp₁ : Irreducible p₁) (hp₂ : Irreducible p₂)
    (heq : MvPolynomial.map (algebraMap E₁ E₂) p₁ = p₂)
    {ι : Type*} [Fintype ι] (a : ι → PlaneFunc E₁ p₁) :
    letI := planeCoord_isPrime hp₁
    letI := planeCoord_isPrime hp₂
    Module.finrank E₂ (Submodule.span E₂ (Set.range (fun i => planeFuncMapEq hp₁ hp₂ heq (a i)))) =
      Module.finrank E₁ (Submodule.span E₁ (Set.range a)) := by
  subst heq
  exact finrank_span_map hp₁ hp₂ a

lemma univariate_degreeOf_eq_zero {E : Type*} [Field E] (i j : Fin 2) (hij : j ≠ i)
    (p : Polynomial E) :
    (Polynomial.aeval (X i : MvPolynomial (Fin 2) E) p).degreeOf j = 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [ha, hb]))
  | monomial k a =>
    rw [Polynomial.aeval_monomial]
    exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_pow_of_ne k hij).le)

theorem exists_shear_degreeOf_eq_totalDegree {E : Type*} [Field E] [CharZero E]
    (p : MvPolynomial (Fin 2) E) (hp : p ≠ 0) :
    ∃ c : ℚ,
      let G : MvPolynomial (Fin 2) E :=
        aeval ![X 0 - C (algebraMap ℚ E c) * X 1, X 1] p
      G.degreeOf 1 = p.totalDegree ∧ G.totalDegree = p.totalDegree := by
  classical
  let d := p.totalDegree
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := Finset.exists_mem_eq_sup p.support hsupp (fun s => s.sum fun _ e => e)
  have hα₀_sum : α₀ 0 + α₀ 1 = d := by
    have h1 : α₀.sum (fun _ e => e) = d := hα₀_eq.symm
    have h2 : α₀.sum (fun _ e => e) = α₀ 0 + α₀ 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact h2.symm.trans h1
  let topSet : Finset (Fin 2 →₀ ℕ) := p.support.filter (fun α => α 0 + α 1 = d)
  let q : Polynomial E :=
    ∑ α ∈ topSet, Polynomial.monomial (α 0) ((-1 : E) ^ (α 0) * p.coeff α)
  have hq_coeff : q.coeff (α₀ 0) = (-1 : E) ^ (α₀ 0) * p.coeff α₀ := by
    unfold q
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    have hmem : α₀ ∈ topSet := Finset.mem_filter.mpr ⟨hα₀_mem, hα₀_sum⟩
    rw [Finset.sum_eq_single α₀]
    · simp
    · intro α hα hne
      have hα_sum : α 0 + α 1 = d := (Finset.mem_filter.mp hα).2
      have hne0 : α 0 ≠ α₀ 0 := by
        intro heq
        apply hne
        ext i
        fin_cases i
        · exact heq
        · change α 1 = α₀ 1
          omega
      exact Finsupp.single_eq_of_ne hne0.symm
    · intro hna
      exact (hna hmem).elim
  have hq_ne : q ≠ 0 := by
    intro h0
    have hc0 : q.coeff (α₀ 0) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hq_coeff] at hc0
    have hp0 : p.coeff α₀ ≠ 0 := mem_support_iff.mp hα₀_mem
    have hpow : (-1 : E) ^ (α₀ 0) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_ne_zero hpow hp0) hc0
  have hnat_root : ∃ k : ℕ, q.eval (k : E) ≠ 0 := by
    have hfin : (q.roots.toFinset : Set E).Finite := Finset.finite_toSet _
    have hinf : (Set.range (fun k : ℕ => (k : E))).Infinite :=
      Set.infinite_range_of_injective Nat.cast_injective
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨k, fun hroot => hk ?_⟩
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hroot))
  obtain ⟨k, hk⟩ := hnat_root
  refine ⟨(k : ℚ), ?_⟩
  let cE : E := algebraMap ℚ E (k : ℚ)
  have hcE : cE = (k : E) := by simp [cE]
  let G : MvPolynomial (Fin 2) E := aeval ![X 0 - C cE * X 1, X 1] p
  have hG_le : G.totalDegree ≤ d := by
    have hlin0 : (X 0 - C cE * X 1 : MvPolynomial (Fin 2) E).totalDegree ≤ 1 := by
      refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_mul _ _).trans ?_
      simp
    conv_lhs => unfold G; rw [p.as_sum, map_sum]
    apply totalDegree_finsetSum_le
    intro α hα
    rw [aeval_monomial]
    refine (totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
    have hprod : (α.prod fun i e => (![X 0 - C cE * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) E) i ^ e) =
        (X 0 - C cE * X 1) ^ (α 0) * (X 1) ^ (α 1) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      rfl
    rw [hprod]
    refine (totalDegree_mul _ _).trans ?_
    have hp0 : ((X 0 - C cE * X 1 : MvPolynomial (Fin 2) E) ^ α 0).totalDegree ≤ α 0 := by
      simpa using (totalDegree_pow _ (α 0)).trans (Nat.mul_le_mul_left _ hlin0)
    have hp1 : ((X 1 : MvPolynomial (Fin 2) E) ^ α 1).totalDegree ≤ α 1 := by
      simpa using (totalDegree_pow _ (α 1)).trans (Nat.mul_le_mul_left _ (by simp : (X 1 : MvPolynomial (Fin 2) E).totalDegree ≤ 1))
    have hsum_le : α 0 + α 1 ≤ d := by
      have h1 := le_totalDegree hα
      have h2 : α.sum (fun _ e => e) = α 0 + α 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    omega
  let φ : MvPolynomial (Fin 2) E →ₐ[E] Polynomial E := aeval ![0, Polynomial.X]
  have hφG_eq : φ G = aeval ![Polynomial.C (-cE) * Polynomial.X, Polynomial.X] p := by
    have hcomp : φ.comp (aeval ![X 0 - C cE * X 1, X 1] : MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 2) E) =
        aeval ![Polynomial.C (-cE) * Polynomial.X, Polynomial.X] := by
      ext i
      fin_cases i <;> simp [φ]
    exact AlgHom.congr_fun hcomp p
  have hcoeff_lhs : (φ G).coeff d = G.coeff (Finsupp.single 1 d) := by
    conv_lhs => rw [G.as_sum, map_sum]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm (β : Fin 2 →₀ ℕ) :
        (φ (monomial β (G.coeff β))).coeff d =
          if β = Finsupp.single 1 d then G.coeff β else 0 := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      by_cases h0 : β 0 = 0
      · rw [h0, pow_zero, one_mul]
        change (Polynomial.C (G.coeff β) * Polynomial.X ^ β 1).coeff d = _
        rw [Polynomial.coeff_C_mul_X_pow]
        have heq : β 1 = d ↔ β = Finsupp.single 1 d := by
          constructor
          · intro h1
            ext i; fin_cases i
            · simpa using h0
            · simpa using h1
          · rintro rfl
            simp
        by_cases h1 : β 1 = d
        · rw [if_pos h1.symm, if_pos (heq.mp h1)]
        · rw [ite_eq_right (fun h => (h1 h.symm).elim), ite_eq_right (fun h => (h1 (heq.mpr h)).elim)]
      · rw [zero_pow h0, zero_mul, mul_zero, Polynomial.coeff_zero]
        have hne : β ≠ Finsupp.single 1 d := by
          intro heq
          apply h0
          rw [heq]
          simp
        exact (ite_eq_right (fun h => (hne h).elim)).symm
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  have hcoeff_rhs : (φ G).coeff d = q.eval cE := by
    rw [hφG_eq]
    conv_lhs => rw [p.as_sum, map_sum]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm (α : Fin 2 →₀ ℕ) :
        ((aeval ![Polynomial.C (-cE) * Polynomial.X, Polynomial.X]) (monomial α (p.coeff α))).coeff d =
          if α 0 + α 1 = d then p.coeff α * (-cE) ^ (α 0) else 0 := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow,
        ← Polynomial.C_pow]
      have hmul : Polynomial.C (p.coeff α) * (Polynomial.C ((-cE) ^ α 0) * Polynomial.X ^ α 0 * Polynomial.X ^ α 1) =
          Polynomial.C (p.coeff α * (-cE) ^ α 0) * Polynomial.X ^ (α 0 + α 1) := by
        rw [map_mul, pow_add]; ring
      change (Polynomial.C (p.coeff α) * (Polynomial.C ((-cE) ^ α 0) * Polynomial.X ^ α 0 * Polynomial.X ^ α 1)).coeff d = _
      rw [hmul, Polynomial.coeff_C_mul_X_pow]
      by_cases h : α 0 + α 1 = d
      · rw [if_pos h.symm, if_pos h]
      · rw [ite_eq_right (fun heq => (h heq.symm).elim), ite_eq_right (fun heq => (h heq).elim)]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    change ∑ α ∈ topSet, p.coeff α * (-cE) ^ α 0 = q.eval cE
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show -cE = (-1 : E) * cE by ring, mul_pow]
    ring
  have hG_coeff_ne : G.coeff (Finsupp.single 1 d) ≠ 0 := by
    rw [← hcoeff_lhs, hcoeff_rhs, hcE]
    exact hk
  have hsingle_mem : Finsupp.single 1 d ∈ G.support := mem_support_iff.mpr hG_coeff_ne
  have hdeg1_ge : d ≤ G.degreeOf 1 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hsingle_mem
    simpa using hle
  have hdeg1_le : G.degreeOf 1 ≤ G.totalDegree := MvPolynomial.degreeOf_le_totalDegree G 1
  change G.degreeOf 1 = d ∧ G.totalDegree = d
  exact ⟨by omega, by omega⟩

end Conjectures.CenterManuscripts.ModelProjectionEquation
