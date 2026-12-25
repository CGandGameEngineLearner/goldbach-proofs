import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful
import Conjectures.Bsd.PatchShaAvToNumberField.M03EllipticProj

/-!
Field-valued points `ptEquiv`, geometric extensionality `ext_over_field` /
`eq_zero_of_eval_algClosure`, identity section `ellOne`, and inversion morphism
`ellInv` on the projective closure `ellOver K a b`.
-/

noncomputable section

namespace Conjectures.Bsd.PatchShaAvToNumberFieldProof

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open Conjectures.Bsd.PatchShaFaithful
open scoped Classical MonObj

section PointExt

variable (K : Type) [Field K] (a b : K)

/-! ### Explicit Algebra Homomorphisms from Charts `AZ` and `AY` -/

lemma ptHomZ_rel {R : Type} [CommRing R] [Algebra K R] (x y : R)
    (heq : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) x) y (shortCurve K a b).polynomial = 0 := by
  have hpoly : (shortCurve K a b).polynomial =
      Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    simp [WeierstrassCurve.Affine.polynomial, shortCurve]
  rw [hpoly]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
  linear_combination heq

def ptHomZ {R : Type} [CommRing R] [Algebra K R] (x y : R)
    (heq : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    AZ K a b →ₐ[K] R :=
  { AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap K R) x) y (ptHomZ_rel K a b x y heq) with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ (ptHomZ_rel K a b x y heq) (AdjoinRoot.of _ (Polynomial.C c)) = _
      rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] }

lemma ptHomZ_xZ {R : Type} [CommRing R] [Algebra K R] (x y : R)
    (heq : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    ptHomZ K a b x y heq (xZ K a b) = x := by
  change AdjoinRoot.lift _ _ (ptHomZ_rel K a b x y heq) (AdjoinRoot.of _ Polynomial.X) = _
  rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

lemma ptHomZ_yZ {R : Type} [CommRing R] [Algebra K R] (x y : R)
    (heq : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    ptHomZ K a b x y heq (yZ K a b) = y :=
  AdjoinRoot.lift_root (ptHomZ_rel K a b x y heq)

lemma ptHomZ_ext {R : Type} [CommRing R] [Algebra K R] (f g : AZ K a b →ₐ[K] R)
    (hx : f (xZ K a b) = g (xZ K a b)) (hy : f (yZ K a b) = g (yZ K a b)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change f (algebraMap K (AZ K a b) c) = g (algebraMap K (AZ K a b) c)
      rw [AlgHom.commutes, AlgHom.commutes]
    · exact hx
  · exact hy

lemma ptHomY_rel {R : Type} [CommRing R] [Algebra K R] (t z : R)
    (heq : z = t ^ 3 + algebraMap K R a * t * z ^ 2 + algebraMap K R b * z ^ 3) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) z) t (polyY K a b) = 0 := by
  conv_lhs => rw [show polyY K a b =
    Polynomial.X ^ 3 + Polynomial.C (Polynomial.C a * Polynomial.X ^ 2) * Polynomial.X +
      Polynomial.C (Polynomial.C b * Polynomial.X ^ 3 - Polynomial.X) from rfl]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
  linear_combination -heq

def ptHomY {R : Type} [CommRing R] [Algebra K R] (t z : R)
    (heq : z = t ^ 3 + algebraMap K R a * t * z ^ 2 + algebraMap K R b * z ^ 3) :
    AY K a b →ₐ[K] R :=
  { AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap K R) z) t (ptHomY_rel K a b t z heq) with
    commutes' := fun c => by
      change AdjoinRoot.lift _ _ (ptHomY_rel K a b t z heq) (AdjoinRoot.of _ (Polynomial.C c)) = _
      rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] }

lemma ptHomY_zY {R : Type} [CommRing R] [Algebra K R] (t z : R)
    (heq : z = t ^ 3 + algebraMap K R a * t * z ^ 2 + algebraMap K R b * z ^ 3) :
    ptHomY K a b t z heq (zY K a b) = z := by
  change AdjoinRoot.lift _ _ (ptHomY_rel K a b t z heq) (AdjoinRoot.of _ Polynomial.X) = _
  rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

lemma ptHomY_tY {R : Type} [CommRing R] [Algebra K R] (t z : R)
    (heq : z = t ^ 3 + algebraMap K R a * t * z ^ 2 + algebraMap K R b * z ^ 3) :
    ptHomY K a b t z heq (tY K a b) = t :=
  AdjoinRoot.lift_root (ptHomY_rel K a b t z heq)

lemma ptHomY_ext {R : Type} [CommRing R] [Algebra K R] (f g : AY K a b →ₐ[K] R)
    (hz : f (zY K a b) = g (zY K a b)) (ht : f (tY K a b) = g (tY K a b)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change f (algebraMap K (AY K a b) c) = g (algebraMap K (AY K a b) c)
      rw [AlgHom.commutes, AlgHom.commutes]
    · exact hz
  · exact ht

def zeroHomY (R : Type) [CommRing R] [Algebra K R] : AY K a b →ₐ[K] R :=
  ptHomY K a b 0 0 (by ring)

lemma zeroHomY_zY (R : Type) [CommRing R] [Algebra K R] :
    zeroHomY K a b R (zY K a b) = 0 := ptHomY_zY K a b 0 0 _

lemma zeroHomY_tY (R : Type) [CommRing R] [Algebra K R] :
    zeroHomY K a b R (tY K a b) = 0 := ptHomY_tY K a b 0 0 _

def ptZero (L : Type) [Field L] [Algebra K L] : SAV.spec K L ⟶ ellOver K a b :=
  SAV.specMap (zeroHomY K a b L) ≫ chartImmY K a b

def ptSome {L : Type} [Field L] [Algebra K L] (x y : L)
    (heq : y ^ 2 = x ^ 3 + algebraMap K L a * x + algebraMap K L b) :
    SAV.spec K L ⟶ ellOver K a b :=
  SAV.specMap (ptHomZ K a b x y heq) ≫ chartImmZ K a b

lemma specMap_comp {R S T : Type} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (f : S →ₐ[K] T) (g : R →ₐ[K] S) :
    SAV.specMap (f.comp g) = SAV.specMap f ≫ SAV.specMap g := by
  ext1
  exact Spec.map_comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom f.toRingHom)

lemma algHom_of_spec_hom {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (f : SAV.spec K S ⟶ SAV.spec K R) :
    ∃ φ : R →ₐ[K] S, f = SAV.specMap φ := by
  let r : R →+* S := (Spec.preimage f.left).hom
  have hr : Spec.map (CommRingCat.ofHom r) = f.left := Spec.map_preimage f.left
  have hcomm : r.comp (algebraMap K R) = algebraMap K S := by
    have hw : f.left ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
        Spec.map (CommRingCat.ofHom (algebraMap K S)) := f.w
    rw [← hr, ← Spec.map_comp] at hw
    have hinj := Spec.map_injective hw
    exact congrArg CommRingCat.Hom.hom hinj
  refine ⟨{ r with commutes' := fun c => RingHom.congr_fun hcomm c }, ?_⟩
  ext1
  exact hr.symm

lemma ptZero_not_mem_chartZ (L : Type) [Field L] [Algebra K L] :
    (ptZero K a b L).left (IsLocalRing.closedPoint L) ∉ (chartImmZ K a b).left.opensRange := by
  intro hmem
  let qL : Spec (.of L) := IsLocalRing.closedPoint L
  have hmemY : (ptZero K a b L).left qL ∈ (chartImmY K a b).left.opensRange :=
    ⟨Spec.map (CommRingCat.ofHom (zeroHomY K a b L).toRingHom) qL, rfl⟩
  rw [opensRange_chartImmZ] at hmem
  rw [opensRange_chartImmY] at hmemY
  have hzy_mem : zS K a b * yS K a b ∈ grading K a b 2 :=
    SetLike.mul_mem_graded (zS_mem K a b) (yS_mem K a b)
  have : IsOpenImmersion (Proj.awayι (grading K a b) (zS K a b * yS K a b) hzy_mem Nat.zero_lt_two) := by
    change IsOpenImmersion
      ((Proj.basicOpenIsoSpec (grading K a b) (zS K a b * yS K a b) hzy_mem Nat.zero_lt_two).inv ≫
        (Proj.basicOpen (grading K a b) (zS K a b * yS K a b)).ι)
    exact IsOpenImmersion.comp _ _
  have : IsOpenImmersion (Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one) := by
    change IsOpenImmersion
      ((Proj.basicOpenIsoSpec (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one).inv ≫
        (Proj.basicOpen (grading K a b) (yS K a b)).ι)
    exact IsOpenImmersion.comp _ _
  have hsub : Set.range (ptZero K a b L).left ⊆
      Set.range (Proj.awayι (grading K a b) (zS K a b * yS K a b) hzy_mem Nat.zero_lt_two) := by
    rintro _ ⟨x, rfl⟩
    have hx : x = qL := Subsingleton.elim (α := PrimeSpectrum L) x qL
    subst hx
    change (ptZero K a b L).left qL ∈
      (Proj.awayι (grading K a b) (zS K a b * yS K a b) hzy_mem Nat.zero_lt_two).opensRange
    rw [Proj.opensRange_awayι, Proj.basicOpen_mul]
    exact ⟨hmem, hmemY⟩
  let liftZY : Spec (.of L) ⟶ Spec (.of (HomogeneousLocalization.Away (grading K a b) (zS K a b * yS K a b))) :=
    IsOpenImmersion.lift (Proj.awayι (grading K a b) (zS K a b * yS K a b) hzy_mem Nat.zero_lt_two)
      (ptZero K a b L).left hsub
  have hfac : liftZY ≫ Proj.awayι (grading K a b) (zS K a b * yS K a b) hzy_mem Nat.zero_lt_two =
      (ptZero K a b L).left :=
    IsOpenImmersion.lift_fac (Proj.awayι (grading K a b) (zS K a b * yS K a b) hzy_mem Nat.zero_lt_two)
      (ptZero K a b L).left hsub
  have haway : Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _))) ≫
      Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one =
      Proj.awayι (grading K a b) (zS K a b * yS K a b) hzy_mem Nat.zero_lt_two :=
    Proj.SpecMap_awayMap_awayι (grading K a b) (yS_mem K a b) zero_lt_one (zS_mem K a b) (mul_comm _ _)
  have heq_y : (liftZY ≫ Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _)))) ≫
      Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one =
      (Spec.map (CommRingCat.ofHom (zeroHomY K a b L).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (isoY K a b).toRingHom)) ≫
      Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one := by
    rw [Category.assoc, haway, hfac]
    change (Spec.map (CommRingCat.ofHom (zeroHomY K a b L).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (isoY K a b).toRingHom) ≫
        Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one)) = _
    rw [Category.assoc]
  have hspec := (cancel_mono (Proj.awayι (grading K a b) (yS K a b) (yS_mem K a b) zero_lt_one)).mp heq_y
  let r : HomogeneousLocalization.Away (grading K a b) (zS K a b * yS K a b) →+* L :=
    (Spec.preimage liftZY).hom
  have hr : Spec.map (CommRingCat.ofHom r) = liftZY := Spec.map_preimage liftZY
  rw [← hr, ← Spec.map_comp, ← Spec.map_comp] at hspec
  have hring : r.comp (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _)) =
      (zeroHomY K a b L).toRingHom.comp (isoY K a b).toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hy1 : yS K a b ^ 1 ∈ grading K a b 1 := by rw [pow_one]; exact yS_mem K a b
  have hmem_y1 : yS K a b ^ 1 ∈ Submonoid.powers (yS K a b) := ⟨1, rfl⟩
  let vZ : HomogeneousLocalization.Away (grading K a b) (yS K a b) :=
    HomogeneousLocalization.mk ⟨1, ⟨zS K a b, zS_mem K a b⟩, ⟨yS K a b ^ 1, hy1⟩, hmem_y1⟩
  have hvZ_zero : ((zeroHomY K a b L).toRingHom.comp (isoY K a b).toRingHom) vZ = 0 := by
    have hmk : vZ = HomogeneousLocalization.mk ⟨1, ⟨zS K a b, zS_mem K a b⟩, ⟨yS K a b, yS_mem K a b⟩,
        Submonoid.mem_powers _⟩ :=
      HomogeneousLocalization.val_injective _ (by simp [vZ, HomogeneousLocalization.val_mk])
    change zeroHomY K a b L (isoY K a b vZ) = 0
    rw [hmk, isoY_vZ, zeroHomY_zY]
  have hvZ_unit : IsUnit (HomogeneousLocalization.awayMap (grading K a b) (zS_mem K a b) (mul_comm _ _) vZ) := by
    have hy2 : yS K a b ^ 2 ∈ grading K a b 2 := by
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded 2 (yS_mem K a b)
    let invVZ : HomogeneousLocalization.Away (grading K a b) (zS K a b * yS K a b) :=
      HomogeneousLocalization.mk ⟨2, ⟨yS K a b ^ 2, hy2⟩, ⟨zS K a b * yS K a b, hzy_mem⟩,
        Submonoid.mem_powers _⟩
    refine IsUnit.of_mul_eq_one invVZ ?_
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      HomogeneousLocalization.val_awayMap_mk]
    have hmem_zy1 : (zS K a b * yS K a b) ^ 1 ∈ Submonoid.powers (zS K a b * yS K a b) :=
      Submonoid.pow_mem _ (Submonoid.mem_powers _) 1
    change Localization.mk (zS K a b * zS K a b ^ 1) ⟨(zS K a b * yS K a b) ^ 1, hmem_zy1⟩ *
        Localization.mk (yS K a b ^ 2) ⟨zS K a b * yS K a b, Submonoid.mem_powers _⟩ = 1
    rw [Localization.mk_mul,
      ← RingHom.map_one (algebraMap (CoordRing K a b) (Localization.Away (zS K a b * yS K a b))),
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, mul_one, pow_one]
    ring
  have h0unit : IsUnit (0 : L) := by
    rw [← hvZ_zero, ← hring, RingHom.comp_apply]
    exact hvZ_unit.map r
  exact not_isUnit_zero h0unit

/-! ### Bijection Between `L`-Points of `ellOver K a b` and `(shortCurve.baseChange L).Point` -/

lemma shortCurve_baseChange_isElliptic [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] :
    ((shortCurve K a b).baseChange L).IsElliptic := by
  have : (shortCurve K a b).IsElliptic := shortCurve_isElliptic K a b hΔ
  change (WeierstrassCurve.map (shortCurve K a b) (algebraMap K L)).IsElliptic
  infer_instance

lemma shortCurve_baseChange_equation_iff {L : Type} [Field L] [Algebra K L] (x y : L) :
    ((shortCurve K a b).baseChange L).Equation x y ↔
      y ^ 2 = x ^ 3 + algebraMap K L a * x + algebraMap K L b := by
  rw [WeierstrassCurve.Affine.equation_iff']
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, shortCurve, map_zero, zero_mul, add_zero,
    sub_eq_zero]

lemma shortCurve_baseChange_nonsingular [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] {x y : L}
    (heq : y ^ 2 = x ^ 3 + algebraMap K L a * x + algebraMap K L b) :
    ((shortCurve K a b).baseChange L).Nonsingular x y := by
  have : ((shortCurve K a b).baseChange L).IsElliptic :=
    shortCurve_baseChange_isElliptic K a b hΔ L
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    ((shortCurve_baseChange_equation_iff K a b x y).mpr heq)

def ptEquiv [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] :
    (SAV.spec K L ⟶ ellOver K a b) ≃ ((shortCurve K a b).baseChange L).Point := by
  let qL : Spec (.of L) := IsLocalRing.closedPoint L
  let toFun : (SAV.spec K L ⟶ ellOver K a b) → ((shortCurve K a b).baseChange L).Point := fun p =>
    if hZ : p.left qL ∈ (chartImmZ K a b).left.opensRange then
      have hsub : Set.range p.left ⊆ Set.range (chartImmZ K a b).left := by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim (α := PrimeSpectrum L) x qL]
        exact hZ
      let pZ : SAV.spec K L ⟶ SAV.spec K (AZ K a b) :=
        Over.homMk (IsOpenImmersion.lift (chartImmZ K a b).left p.left hsub) (by
          have hfac := IsOpenImmersion.lift_fac (chartImmZ K a b).left p.left hsub
          have hw := (chartImmZ K a b).w
          rw [← hw, ← Category.assoc, hfac, p.w])
      let φZ : AZ K a b →ₐ[K] L := (algHom_of_spec_hom K pZ).choose
      have heq : φZ (yZ K a b) ^ 2 =
          φZ (xZ K a b) ^ 3 + algebraMap K L a * φZ (xZ K a b) + algebraMap K L b := by
        have h := congrArg φZ (yZ_sq K a b)
        simpa only [map_add, map_mul, map_pow, AlgHom.commutes] using h
      .some (φZ (xZ K a b)) (φZ (yZ K a b))
        (shortCurve_baseChange_nonsingular K a b hΔ L heq)
    else .zero
  let invFun : ((shortCurve K a b).baseChange L).Point → (SAV.spec K L ⟶ ellOver K a b) := fun P =>
    match P with
    | .zero => ptZero K a b L
    | .some x y h => ptSome K a b x y ((shortCurve_baseChange_equation_iff K a b x y).mp h.1)
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro p
    by_cases hZ : p.left qL ∈ (chartImmZ K a b).left.opensRange
    · simp only [toFun, invFun, hZ, ↓reduceDIte]
      have hsub : Set.range p.left ⊆ Set.range (chartImmZ K a b).left := by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim (α := PrimeSpectrum L) x qL]
        exact hZ
      let pZ : SAV.spec K L ⟶ SAV.spec K (AZ K a b) :=
        Over.homMk (IsOpenImmersion.lift (chartImmZ K a b).left p.left hsub) (by
          have hfac := IsOpenImmersion.lift_fac (chartImmZ K a b).left p.left hsub
          have hw := (chartImmZ K a b).w
          rw [← hw, ← Category.assoc, hfac, p.w])
      let φZ : AZ K a b →ₐ[K] L := (algHom_of_spec_hom K pZ).choose
      have hφZ : pZ = SAV.specMap φZ := (algHom_of_spec_hom K pZ).choose_spec
      have heq : φZ (yZ K a b) ^ 2 =
          φZ (xZ K a b) ^ 3 + algebraMap K L a * φZ (xZ K a b) + algebraMap K L b := by
        have h := congrArg φZ (yZ_sq K a b)
        simpa only [map_add, map_mul, map_pow, AlgHom.commutes] using h
      have hφ_eq : ptHomZ K a b (φZ (xZ K a b)) (φZ (yZ K a b)) heq = φZ :=
        ptHomZ_ext K a b _ _ (ptHomZ_xZ K a b _ _ heq) (ptHomZ_yZ K a b _ _ heq)
      change ptSome K a b (φZ (xZ K a b)) (φZ (yZ K a b)) heq = p
      unfold ptSome
      rw [hφ_eq, ← hφZ]
      ext1
      exact IsOpenImmersion.lift_fac (chartImmZ K a b).left p.left hsub
    · simp only [toFun, invFun, hZ, ↓reduceDIte]
      have hY : p.left qL ∈ (chartImmY K a b).left.opensRange := by
        have htop : p.left qL ∈ Proj.basicOpen (grading K a b) (zS K a b) ⊔
            Proj.basicOpen (grading K a b) (yS K a b) := by
          rw [basicOpen_zS_sup_yS]; trivial
        rw [opensRange_chartImmZ] at hZ
        rw [opensRange_chartImmY]
        exact htop.resolve_left hZ
      have hsub : Set.range p.left ⊆ Set.range (chartImmY K a b).left := by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim (α := PrimeSpectrum L) x qL]
        exact hY
      let pY : SAV.spec K L ⟶ SAV.spec K (AY K a b) :=
        Over.homMk (IsOpenImmersion.lift (chartImmY K a b).left p.left hsub) (by
          have hfac := IsOpenImmersion.lift_fac (chartImmY K a b).left p.left hsub
          have hw := (chartImmY K a b).w
          rw [← hw, ← Category.assoc, hfac, p.w])
      let φY : AY K a b →ₐ[K] L := (algHom_of_spec_hom K pY).choose
      have hφY : pY = SAV.specMap φY := (algHom_of_spec_hom K pY).choose_spec
      have hp_eq : SAV.specMap φY ≫ chartImmY K a b = p := by
        rw [← hφY]
        ext1
        exact IsOpenImmersion.lift_fac (chartImmY K a b).left p.left hsub
      have hrelY : φY (zY K a b) = φY (tY K a b) ^ 3 +
          algebraMap K L a * φY (tY K a b) * φY (zY K a b) ^ 2 +
          algebraMap K L b * φY (zY K a b) ^ 3 := by
        have h := congrArg φY (zY_eq K a b)
        simpa only [map_add, map_mul, map_pow, AlgHom.commutes] using h
      have hz0 : φY (zY K a b) = 0 := by
        by_contra hne
        let u : L := (φY (zY K a b))⁻¹
        let x : L := φY (tY K a b) * u
        have heq : u ^ 2 = x ^ 3 + algebraMap K L a * x + algebraMap K L b := by
          have hmul : φY (zY K a b) ^ 3 * (u ^ 2 - (x ^ 3 + algebraMap K L a * x + algebraMap K L b)) = 0 := by
            have hu : φY (zY K a b) * u = 1 := mul_inv_cancel₀ hne
            have hx : φY (zY K a b) * x = φY (tY K a b) := by
              change φY (zY K a b) * (φY (tY K a b) * u) = _
              rw [mul_left_comm, hu, mul_one]
            linear_combination hrelY + (φY (zY K a b) * u + 1) * φY (zY K a b) * hu -
              ((φY (zY K a b) * x) ^ 2 + (φY (zY K a b) * x) * φY (tY K a b) + φY (tY K a b) ^ 2 +
                algebraMap K L a * φY (zY K a b) ^ 2) * hx
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hne))
        let φZ := ptHomZ K a b x u heq
        have hzy : φY (zY K a b) * φZ (yZ K a b) = 1 := by
          rw [ptHomZ_yZ]; exact mul_inv_cancel₀ hne
        have htx : φY (tY K a b) * φZ (yZ K a b) = φZ (xZ K a b) := by
          rw [ptHomZ_yZ, ptHomZ_xZ]
        have htr := chartImmZ_eq_chartImmY K a b φZ φY hzy htx
        rw [hp_eq] at htr
        apply hZ
        rw [← htr]
        exact ⟨Spec.map (CommRingCat.ofHom φZ.toRingHom) qL, rfl⟩
      have ht0 : φY (tY K a b) = 0 := by
        rw [hz0] at hrelY
        have h3 : φY (tY K a b) ^ 3 = 0 := by linear_combination -hrelY
        exact eq_zero_of_pow_eq_zero h3
      have hφ_zero : zeroHomY K a b L = φY :=
        ptHomY_ext K a b _ _ (by rw [zeroHomY_zY, hz0]) (by rw [zeroHomY_tY, ht0])
      change SAV.specMap (zeroHomY K a b L) ≫ chartImmY K a b = p
      rw [hφ_zero, hp_eq]
  · intro P
    cases P with
    | zero =>
      change toFun (ptZero K a b L) = .zero
      have hnot : (ptZero K a b L).left qL ∉ (chartImmZ K a b).left.opensRange :=
        ptZero_not_mem_chartZ K a b L
      simp only [toFun, hnot, ↓reduceDIte]
    | some x y h =>
      have heq : y ^ 2 = x ^ 3 + algebraMap K L a * x + algebraMap K L b :=
        (shortCurve_baseChange_equation_iff K a b x y).mp h.1
      have hZ : (ptSome K a b x y heq).left qL ∈ (chartImmZ K a b).left.opensRange :=
        ⟨Spec.map (CommRingCat.ofHom (ptHomZ K a b x y heq).toRingHom) qL, rfl⟩
      change toFun (ptSome K a b x y heq) = .some x y h
      simp only [toFun, hZ, ↓reduceDIte]
      have hsub : Set.range (ptSome K a b x y heq).left ⊆ Set.range (chartImmZ K a b).left := by
        rintro _ ⟨w, rfl⟩
        rw [Subsingleton.elim (α := PrimeSpectrum L) w qL]
        exact hZ
      let pZ : SAV.spec K L ⟶ SAV.spec K (AZ K a b) :=
        Over.homMk (IsOpenImmersion.lift (chartImmZ K a b).left (ptSome K a b x y heq).left hsub) (by
          have hfac := IsOpenImmersion.lift_fac (chartImmZ K a b).left (ptSome K a b x y heq).left hsub
          have hw := (chartImmZ K a b).w
          rw [← hw, ← Category.assoc, hfac, (ptSome K a b x y heq).w])
      let φZ : AZ K a b →ₐ[K] L := (algHom_of_spec_hom K pZ).choose
      have hφZ : pZ = SAV.specMap φZ := (algHom_of_spec_hom K pZ).choose_spec
      have huniq : pZ = SAV.specMap (ptHomZ K a b x y heq) := by
        ext1
        exact (cancel_mono (chartImmZ K a b).left).mp (IsOpenImmersion.lift_fac _ _ hsub)
      have hφ_eq : φZ = ptHomZ K a b x y heq := by
        have hspec : Spec.map (CommRingCat.ofHom φZ.toRingHom) =
            Spec.map (CommRingCat.ofHom (ptHomZ K a b x y heq).toRingHom) :=
          congrArg Over.Hom.left (hφZ.symm.trans huniq)
        exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective hspec))
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨(congrArg (fun f : AZ K a b →ₐ[K] L => f (xZ K a b)) hφ_eq).trans (ptHomZ_xZ K a b x y heq),
        (congrArg (fun f : AZ K a b →ₐ[K] L => f (yZ K a b)) hφ_eq).trans (ptHomZ_yZ K a b x y heq)⟩

lemma ptEquiv_symm_zero [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] :
    (ptEquiv K a b hΔ L).symm .zero = ptZero K a b L := rfl

lemma ptEquiv_symm_some [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (x y : L)
    (h : ((shortCurve K a b).baseChange L).Nonsingular x y) :
    (ptEquiv K a b hΔ L).symm (.some x y h) =
      ptSome K a b x y ((shortCurve_baseChange_equation_iff K a b x y).mp h.1) := rfl

lemma ptEquiv_ptZero [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] :
    ptEquiv K a b hΔ L (ptZero K a b L) = .zero :=
  (ptEquiv K a b hΔ L).apply_symm_apply .zero

lemma ptEquiv_ptSome [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (x y : L)
    (heq : y ^ 2 = x ^ 3 + algebraMap K L a * x + algebraMap K L b) :
    ptEquiv K a b hΔ L (ptSome K a b x y heq) =
      .some x y (shortCurve_baseChange_nonsingular K a b hΔ L heq) :=
  (ptEquiv K a b hΔ L).apply_symm_apply (.some x y (shortCurve_baseChange_nonsingular K a b hΔ L heq))

lemma ptEquiv_chartY_of_eq_zero [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (fY : AY K a b →ₐ[K] L) (hz : fY (zY K a b) = 0) :
    ptEquiv K a b hΔ L (SAV.specMap fY ≫ chartImmY K a b) = .zero := by
  have hrel := congrArg fY (zY_eq K a b)
  simp only [map_add, map_mul, map_pow, AlgHom.commutes, hz] at hrel
  have ht : fY (tY K a b) = 0 := eq_zero_of_pow_eq_zero (by linear_combination -hrel : fY (tY K a b) ^ 3 = 0)
  have hf : fY = zeroHomY K a b L :=
    ptHomY_ext K a b _ _ (by rw [hz, zeroHomY_zY]) (by rw [ht, zeroHomY_tY])
  rw [hf]
  exact ptEquiv_ptZero K a b hΔ L

lemma ptEquiv_chartY_of_ne_zero [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (fY : AY K a b →ₐ[K] L) (hz : fY (zY K a b) ≠ 0) :
    ∃ h : ((shortCurve K a b).baseChange L).Nonsingular (fY (tY K a b) / fY (zY K a b)) (1 / fY (zY K a b)),
      ptEquiv K a b hΔ L (SAV.specMap fY ≫ chartImmY K a b) =
        .some (fY (tY K a b) / fY (zY K a b)) (1 / fY (zY K a b)) h := by
  have hrel := congrArg fY (zY_eq K a b)
  simp only [map_add, map_mul, map_pow, AlgHom.commutes] at hrel
  have heq : (1 / fY (zY K a b)) ^ 2 =
      (fY (tY K a b) / fY (zY K a b)) ^ 3 +
        algebraMap K L a * (fY (tY K a b) / fY (zY K a b)) + algebraMap K L b := by
    have hmul : fY (zY K a b) ^ 3 *
        ((1 / fY (zY K a b)) ^ 2 - ((fY (tY K a b) / fY (zY K a b)) ^ 3 +
          algebraMap K L a * (fY (tY K a b) / fY (zY K a b)) + algebraMap K L b)) = 0 := by
      have h1 : fY (zY K a b) * (1 / fY (zY K a b)) = 1 := mul_one_div_cancel hz
      have h2 : fY (zY K a b) * (fY (tY K a b) / fY (zY K a b)) = fY (tY K a b) := mul_div_cancel₀ _ hz
      linear_combination hrel + (fY (zY K a b) * (1 / fY (zY K a b)) + 1) * fY (zY K a b) * h1 -
        ((fY (zY K a b) * (fY (tY K a b) / fY (zY K a b))) ^ 2 +
          (fY (zY K a b) * (fY (tY K a b) / fY (zY K a b))) * fY (tY K a b) + fY (tY K a b) ^ 2 +
          algebraMap K L a * fY (zY K a b) ^ 2) * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hz))
  let fZ := ptHomZ K a b (fY (tY K a b) / fY (zY K a b)) (1 / fY (zY K a b)) heq
  have htr : SAV.specMap fZ ≫ chartImmZ K a b = SAV.specMap fY ≫ chartImmY K a b :=
    chartImmZ_eq_chartImmY K a b fZ fY
      (by rw [ptHomZ_yZ]; exact mul_one_div_cancel hz)
      (by rw [ptHomZ_yZ, ptHomZ_xZ]; ring)
  refine ⟨shortCurve_baseChange_nonsingular K a b hΔ L heq, ?_⟩
  rw [← htr]
  exact ptEquiv_ptSome K a b hΔ L _ _ heq

lemma ptEquiv_natural [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {L L' : Type} [Field L] [Algebra K L] [Field L'] [Algebra K L']
    (f : L →ₐ[K] L') (p : SAV.spec K L ⟶ ellOver K a b) :
    ptEquiv K a b hΔ L' (SAV.specMap f ≫ p) =
      WeierstrassCurve.Affine.Point.map f (ptEquiv K a b hΔ L p) := by
  obtain ⟨P, rfl⟩ := (ptEquiv K a b hΔ L).symm.surjective p
  rw [(ptEquiv K a b hΔ L).apply_symm_apply]
  cases P with
  | zero =>
    rw [ptEquiv_symm_zero]
    have hcomp : SAV.specMap f ≫ ptZero K a b L = ptZero K a b L' := by
      unfold ptZero
      rw [← Category.assoc, ← specMap_comp]
      congr 2
      exact ptHomY_ext K a b _ _ (by simp [zeroHomY_zY]) (by simp [zeroHomY_tY])
    rw [hcomp, ptEquiv_ptZero]
    rfl
  | some x y h =>
    rw [ptEquiv_symm_some]
    have heq : y ^ 2 = x ^ 3 + algebraMap K L a * x + algebraMap K L b :=
      (shortCurve_baseChange_equation_iff K a b x y).mp h.1
    have heq' : f y ^ 2 = f x ^ 3 + algebraMap K L' a * f x + algebraMap K L' b := by
      have := congrArg f heq
      simpa only [map_add, map_mul, map_pow, AlgHom.commutes] using this
    have hcomp : SAV.specMap f ≫ ptSome K a b x y heq = ptSome K a b (f x) (f y) heq' := by
      unfold ptSome
      rw [← Category.assoc, ← specMap_comp]
      congr 2
      exact ptHomZ_ext K a b _ _ (by simp [ptHomZ_xZ]) (by simp [ptHomZ_yZ])
    rw [hcomp, ptEquiv_ptSome]
    rfl

/-! ### Geometric Extensionality Over a Field -/

lemma ext_over_field {Y Z : Over (Spec (.of K))}
    [LocallyOfFiniteType Y.hom] [GeometricallyReduced Y.hom]
    [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    {f g : Y ⟶ Z}
    (h : ∀ y : SAV.spec K (AlgebraicClosure K) ⟶ Y, y ≫ f = y ≫ g) :
    f = g := by
  let s : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have : Surjective s := ⟨fun x => ⟨IsLocalRing.closedPoint (AlgebraicClosure K), Subsingleton.elim _ _⟩⟩
  have : Flat s := inferInstance
  have : QuasiCompact s := inferInstance
  apply (Over.pullback s).map_injective
  ext1
  let f' : pullback Y.hom s ⟶ pullback Z.hom s := ((Over.pullback s).map f).left
  let g' : pullback Y.hom s ⟶ pullback Z.hom s := ((Over.pullback s).map g).left
  have : IsReduced ((Over.pullback s).obj Y).left :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (IsPullback.of_hasPullback Y.hom s)
  have hf'_snd : f' ≫ pullback.snd Z.hom s = pullback.snd Y.hom s := pullback.lift_snd _ _ _
  have hg'_snd : g' ≫ pullback.snd Z.hom s = pullback.snd Y.hom s := pullback.lift_snd _ _ _
  have : LocallyOfFiniteType (f' ≫ pullback.snd Z.hom s) := by
    rw [hf'_snd]; infer_instance
  refine AlgebraicGeometry.ext_of_apply_eq (pullback.snd Z.hom s) Set.univ
    isOpen_univ.isLocallyClosed dense_univ ?_ (hf'_snd.trans hg'_snd.symm)
  intro x _ hx
  let p_bar : Spec (.of (AlgebraicClosure K)) ⟶ pullback Y.hom s :=
    AlgebraicGeometry.pointOfClosedPoint (pullback.snd Y.hom s) x hx
  have hp_snd : p_bar ≫ pullback.snd Y.hom s = 𝟙 _ :=
    AlgebraicGeometry.pointOfClosedPoint_comp (pullback.snd Y.hom s) x hx
  let y : SAV.spec K (AlgebraicClosure K) ⟶ Y :=
    Over.homMk (p_bar ≫ pullback.fst Y.hom s) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hp_snd]
      exact Category.id_comp s)
  have hyfg : y.left ≫ f.left = y.left ≫ g.left := congrArg Over.Hom.left (h y)
  have hp_eq : p_bar ≫ f' = p_bar ≫ g' := by
    apply pullback.hom_ext
    · simp only [f', g', Over.pullback_map_left, Category.assoc, pullback.lift_fst]
      simpa only [y, Over.homMk_left, Category.assoc] using hyfg
    · rw [Category.assoc, Category.assoc, hf'_snd, hg'_snd]
  have hx_eq : p_bar (IsLocalRing.closedPoint (AlgebraicClosure K)) = x :=
    AlgebraicGeometry.pointOfClosedPoint_apply (pullback.snd Y.hom s) x hx _
  have happ := congrArg (fun m : Spec (.of (AlgebraicClosure K)) ⟶ pullback Z.hom s =>
    m (IsLocalRing.closedPoint (AlgebraicClosure K))) hp_eq
  change f' x = g' x
  rw [← hx_eq]
  exact happ

lemma eq_zero_of_eval_algClosure {B : Type} [CommRing B] [Algebra K B]
    [LocallyOfFiniteType (SAV.spec K B).hom] [GeometricallyReduced (SAV.spec K B).hom]
    (r : B) (h : ∀ φ : B →ₐ[K] AlgebraicClosure K, φ r = 0) : r = 0 := by
  let p1 : Polynomial K →ₐ[K] B := Polynomial.aeval r
  let p2 : Polynomial K →ₐ[K] B := Polynomial.aeval (0 : B)
  let f1 : SAV.spec K B ⟶ SAV.spec K (Polynomial K) := SAV.specMap p1
  let f2 : SAV.spec K B ⟶ SAV.spec K (Polynomial K) := SAV.specMap p2
  have : Algebra.FiniteType K (Polynomial K) := inferInstance
  have : LocallyOfFiniteType (SAV.spec K (Polynomial K)).hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : IsSeparated (SAV.spec K (Polynomial K)).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))))
  have heq : f1 = f2 := by
    apply ext_over_field K
    intro y
    obtain ⟨φ, rfl⟩ := algHom_of_spec_hom K y
    change SAV.specMap φ ≫ SAV.specMap p1 = SAV.specMap φ ≫ SAV.specMap p2
    rw [← specMap_comp, ← specMap_comp]
    congr 1
    apply Polynomial.algHom_ext
    simp [p1, p2, h φ]
  have hspec : Spec.map (CommRingCat.ofHom p1.toRingHom) =
      Spec.map (CommRingCat.ofHom p2.toRingHom) :=
    congrArg Over.Hom.left heq
  have hring := congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hx := RingHom.congr_fun hring Polynomial.X
  simpa [p1, p2] using hx

/-! ### Identity Section `ellOne` and Inversion Morphism `ellInv` -/

def ellOne : 𝟙_ (Over (Spec (.of K))) ⟶ ellOver K a b :=
  Over.homMk ((SAV.specMap (zeroHomY K a b K)).left ≫ (chartImmY K a b).left) (by
    rw [Category.assoc, (chartImmY K a b).w]
    have h1 := (SAV.specMap (zeroHomY K a b K)).w
    change (SAV.specMap (zeroHomY K a b K)).left ≫ (SAV.spec K (AY K a b)).hom = 𝟙 (Spec (.of K))
    rw [h1]
    exact Spec.map_id (CommRingCat.of K))

lemma ptEquiv_ellOne [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] :
    ptEquiv K a b hΔ L (toUnit (SAV.spec K L) ≫ ellOne K a b) = .zero := by
  have hcomp : toUnit (SAV.spec K L) ≫ ellOne K a b = ptZero K a b L := by
    ext1
    change Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        (Spec.map (CommRingCat.ofHom (zeroHomY K a b K).toRingHom) ≫ (chartImmY K a b).left) =
      Spec.map (CommRingCat.ofHom (zeroHomY K a b L).toRingHom) ≫ (chartImmY K a b).left
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    have h1 : (Algebra.ofId K L).comp (zeroHomY K a b K) = zeroHomY K a b L :=
      ptHomY_ext K a b _ _ (by simp [zeroHomY_zY]) (by simp [zeroHomY_tY])
    exact congrArg AlgHom.toRingHom h1
  rw [hcomp, ptEquiv_ptZero]

def invAZ : AZ K a b →ₐ[K] AZ K a b :=
  ptHomZ K a b (xZ K a b) (-(yZ K a b)) (by linear_combination yZ_sq K a b)

def invAY : AY K a b →ₐ[K] AY K a b :=
  ptHomY K a b (-(tY K a b)) (-(zY K a b)) (by linear_combination -(zY_eq K a b))

lemma geometricallyReduced_of_isOpenImmersion {U X S : Scheme.{0}}
    (g : U ⟶ X) [IsOpenImmersion g] (f : X ⟶ S) [GeometricallyReduced f] :
    GeometricallyReduced (g ≫ f) := by
  refine ⟨?_⟩
  intro L _ y W fstW sndW hpbW
  have hpb_f : IsPullback (pullback.fst f y) (pullback.snd f y) f y := IsPullback.of_hasPullback f y
  let m : W ⟶ pullback f y := pullback.lift (fstW ≫ g) sndW (by rw [Category.assoc, hpbW.w])
  have hm_fst : m ≫ pullback.fst f y = fstW ≫ g := pullback.lift_fst _ _ _
  have hm_snd : m ≫ pullback.snd f y = sndW := pullback.lift_snd _ _ _
  have hpb_top : IsPullback fstW m g (pullback.fst f y) :=
    IsPullback.of_bot (by rwa [hm_snd]) hm_fst.symm hpb_f
  have : IsOpenImmersion m := MorphismProperty.of_isPullback hpb_top inferInstance
  have : IsReduced (pullback f y) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ hpb_f
  exact isReduced_of_isOpenImmersion m

abbrev ellCover : (ellOver K a b).left.OpenCover.{0} where
  I₀ := Bool
  X := Bool.rec (Spec (.of (AZ K a b))) (Spec (.of (AY K a b)))
  f := Bool.rec (chartImmZ K a b).left (chartImmY K a b).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => by
      cases i
      · exact isOpenImmersion_chartImmZ K a b
      · exact isOpenImmersion_chartImmY K a b⟩
    have hx : x ∈ Proj.basicOpen (grading K a b) (zS K a b) ⊔
        Proj.basicOpen (grading K a b) (yS K a b) := by
      rw [basicOpen_zS_sup_yS]; trivial
    rw [← opensRange_chartImmZ, ← opensRange_chartImmY] at hx
    rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨false, u, rfl⟩
    · exact ⟨true, u, rfl⟩

lemma locallyOfFiniteType_ellOver : LocallyOfFiniteType (ellOver K a b).hom := by
  have : IsProper (ellOver K a b).hom := ellOver_isProper K a b
  infer_instance

lemma isSeparated_ellOver : IsSeparated (ellOver K a b).hom := by
  have : IsProper (ellOver K a b).hom := ellOver_isProper K a b
  infer_instance

lemma geometricallyReduced_ellOver : GeometricallyReduced (ellOver K a b).hom := by
  have : GeometricallyIntegral (ellOver K a b).hom := ellOver_geometricallyIntegral K a b
  infer_instance

lemma shortCurve_neg_some [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (x y : L)
    (h : ((shortCurve K a b).baseChange L).Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x (-y) (by
        have h1 := (shortCurve_baseChange_equation_iff K a b x y).mp h.1
        exact shortCurve_baseChange_nonsingular K a b hΔ L (by linear_combination h1)) := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    shortCurve, map_zero, zero_mul, sub_zero]

private abbrev invLoc (j : Bool) : (ellCover K a b).X j ⟶ (ellOver K a b).left :=
  match j with
  | false => (SAV.specMap (invAZ K a b) ≫ chartImmZ K a b).left
  | true => (SAV.specMap (invAY K a b) ≫ chartImmY K a b).left

private lemma invLoc_w (j : Bool) :
    invLoc K a b j ≫ (ellOver K a b).hom = (ellCover K a b).f j ≫ (ellOver K a b).hom := by
  cases j
  · exact (SAV.specMap (invAZ K a b) ≫ chartImmZ K a b).w.trans (chartImmZ K a b).w.symm
  · exact (SAV.specMap (invAY K a b) ≫ chartImmY K a b).w.trans (chartImmY K a b).w.symm

private lemma inv_local_pt [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (i : Bool)
    (q : Spec (.of L) ⟶ (ellCover K a b).X i)
    (hqw : q ≫ (ellCover K a b).f i ≫ (ellOver K a b).hom = (SAV.spec K L).hom) :
    ptEquiv K a b hΔ L (Over.homMk (q ≫ invLoc K a b i) (by rw [Category.assoc, invLoc_w, hqw])) =
      -(ptEquiv K a b hΔ L (Over.homMk (q ≫ (ellCover K a b).f i) (by rw [Category.assoc, hqw]))) := by
  cases i with
  | false =>
    let qO : SAV.spec K L ⟶ SAV.spec K (AZ K a b) :=
      Over.homMk q (by rw [← (chartImmZ K a b).w, ← Category.assoc]; exact hqw)
    obtain ⟨fZ, hfZ⟩ := algHom_of_spec_hom K qO
    have hq_eq : q = (SAV.specMap fZ).left := congrArg Over.Hom.left hfZ
    have hEq1 : Over.homMk (q ≫ (ellCover K a b).f false) (by rw [Category.assoc, hqw]) =
        SAV.specMap fZ ≫ chartImmZ K a b := by ext1; exact congrArg (· ≫ _) hq_eq
    have hEq2 : Over.homMk (q ≫ invLoc K a b false) (by rw [Category.assoc, invLoc_w, hqw]) =
        SAV.specMap (fZ.comp (invAZ K a b)) ≫ chartImmZ K a b := by
      ext1
      change q ≫ (SAV.specMap (invAZ K a b)).left ≫ (chartImmZ K a b).left =
        (SAV.specMap (fZ.comp (invAZ K a b))).left ≫ (chartImmZ K a b).left
      rw [hq_eq, ← Category.assoc, ← Over.comp_left, ← specMap_comp]
    rw [hEq1, hEq2]
    have hrel : fZ (yZ K a b) ^ 2 =
        fZ (xZ K a b) ^ 3 + algebraMap K L a * fZ (xZ K a b) + algebraMap K L b := by
      have h := congrArg fZ (yZ_sq K a b)
      simpa only [map_add, map_mul, map_pow, AlgHom.commutes] using h
    have hrel' : (-(fZ (yZ K a b))) ^ 2 =
        fZ (xZ K a b) ^ 3 + algebraMap K L a * fZ (xZ K a b) + algebraMap K L b := by
      linear_combination hrel
    have h1 : fZ = ptHomZ K a b (fZ (xZ K a b)) (fZ (yZ K a b)) hrel :=
      ptHomZ_ext K a b _ _ (ptHomZ_xZ K a b _ _ hrel).symm (ptHomZ_yZ K a b _ _ hrel).symm
    have h2 : fZ.comp (invAZ K a b) = ptHomZ K a b (fZ (xZ K a b)) (-(fZ (yZ K a b))) hrel' := by
      refine ptHomZ_ext K a b _ _ ?_ ?_
      · rw [AlgHom.comp_apply, invAZ, ptHomZ_xZ, ptHomZ_xZ]
      · rw [AlgHom.comp_apply, invAZ, ptHomZ_yZ, map_neg, ptHomZ_yZ]
    rw [h2]
    conv_rhs => rw [h1]
    change ptEquiv K a b hΔ L (ptSome K a b _ _ hrel') = -(ptEquiv K a b hΔ L (ptSome K a b _ _ hrel))
    rw [ptEquiv_ptSome, ptEquiv_ptSome, shortCurve_neg_some K a b hΔ L]
  | true =>
    let qO : SAV.spec K L ⟶ SAV.spec K (AY K a b) :=
      Over.homMk q (by rw [← (chartImmY K a b).w, ← Category.assoc]; exact hqw)
    obtain ⟨fY, hfY⟩ := algHom_of_spec_hom K qO
    have hq_eq : q = (SAV.specMap fY).left := congrArg Over.Hom.left hfY
    have hEq1 : Over.homMk (q ≫ (ellCover K a b).f true) (by rw [Category.assoc, hqw]) =
        SAV.specMap fY ≫ chartImmY K a b := by ext1; exact congrArg (· ≫ _) hq_eq
    have hEq2 : Over.homMk (q ≫ invLoc K a b true) (by rw [Category.assoc, invLoc_w, hqw]) =
        SAV.specMap (fY.comp (invAY K a b)) ≫ chartImmY K a b := by
      ext1
      change q ≫ (SAV.specMap (invAY K a b)).left ≫ (chartImmY K a b).left =
        (SAV.specMap (fY.comp (invAY K a b))).left ≫ (chartImmY K a b).left
      rw [hq_eq, ← Category.assoc, ← Over.comp_left, ← specMap_comp]
    rw [hEq1, hEq2]
    have hinv_z : (fY.comp (invAY K a b)) (zY K a b) = -(fY (zY K a b)) := by
      rw [AlgHom.comp_apply, invAY, ptHomY_zY, map_neg]
    have hinv_t : (fY.comp (invAY K a b)) (tY K a b) = -(fY (tY K a b)) := by
      rw [AlgHom.comp_apply, invAY, ptHomY_tY, map_neg]
    by_cases hz : fY (zY K a b) = 0
    · have hz' : (fY.comp (invAY K a b)) (zY K a b) = 0 := by rw [hinv_z, hz, neg_zero]
      rw [ptEquiv_chartY_of_eq_zero K a b hΔ L fY hz,
        ptEquiv_chartY_of_eq_zero K a b hΔ L _ hz']
      rfl
    · have hz' : (fY.comp (invAY K a b)) (zY K a b) ≠ 0 := by
        rw [hinv_z]; exact neg_ne_zero.mpr hz
      obtain ⟨h1, hp1⟩ := ptEquiv_chartY_of_ne_zero K a b hΔ L fY hz
      obtain ⟨h2, hp2⟩ := ptEquiv_chartY_of_ne_zero K a b hΔ L (fY.comp (invAY K a b)) hz'
      rw [hp1, hp2, shortCurve_neg_some K a b hΔ L]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨by rw [hinv_t, hinv_z, neg_div_neg_eq], by rw [hinv_z, div_neg]⟩

private lemma invLoc_compat [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (i j : (ellCover K a b).I₀) :
    pullback.fst ((ellCover K a b).f i) ((ellCover K a b).f j) ≫ invLoc K a b i =
      pullback.snd ((ellCover K a b).f i) ((ellCover K a b).f j) ≫ invLoc K a b j := by
  have : LocallyOfFiniteType (ellOver K a b).hom := locallyOfFiniteType_ellOver K a b
  have : IsSeparated (ellOver K a b).hom := isSeparated_ellOver K a b
  have : GeometricallyReduced (ellOver K a b).hom := geometricallyReduced_ellOver K a b
  have : IsOpenImmersion ((ellCover K a b).f i) := by
    cases i
    · exact isOpenImmersion_chartImmZ K a b
    · exact isOpenImmersion_chartImmY K a b
  have : IsOpenImmersion ((ellCover K a b).f j) := by
    cases j
    · exact isOpenImmersion_chartImmZ K a b
    · exact isOpenImmersion_chartImmY K a b
  let g_ij : pullback ((ellCover K a b).f i) ((ellCover K a b).f j) ⟶ (ellOver K a b).left :=
    pullback.fst ((ellCover K a b).f i) ((ellCover K a b).f j) ≫ (ellCover K a b).f i
  have hg_open : IsOpenImmersion g_ij := IsOpenImmersion.comp _ _
  let Pij : Over (Spec (.of K)) := Over.mk (g_ij ≫ (ellOver K a b).hom)
  have hg_lft : LocallyOfFiniteType g_ij := @locallyOfFiniteType_of_isOpenImmersion _ _ g_ij hg_open
  have : LocallyOfFiniteType Pij.hom :=
    MorphismProperty.comp_mem @LocallyOfFiniteType g_ij (ellOver K a b).hom
      hg_lft (locallyOfFiniteType_ellOver K a b)
  have : GeometricallyReduced Pij.hom :=
    @geometricallyReduced_of_isOpenImmersion _ _ _ g_ij hg_open (ellOver K a b).hom inferInstance
  let m1 : Pij ⟶ ellOver K a b :=
    Over.homMk (pullback.fst ((ellCover K a b).f i) ((ellCover K a b).f j) ≫ invLoc K a b i) (by
      rw [Category.assoc, invLoc_w]; rfl)
  let m2 : Pij ⟶ ellOver K a b :=
    Over.homMk (pullback.snd ((ellCover K a b).f i) ((ellCover K a b).f j) ≫ invLoc K a b j) (by
      rw [Category.assoc, invLoc_w, ← Category.assoc, ← pullback.condition, Category.assoc]; rfl)
  suffices m1 = m2 from congrArg Over.Hom.left this
  apply ext_over_field K
  intro y
  apply (ptEquiv K a b hΔ (AlgebraicClosure K)).injective
  have hy1 : (y.left ≫ pullback.fst ((ellCover K a b).f i) ((ellCover K a b).f j)) ≫
      (ellCover K a b).f i ≫ (ellOver K a b).hom = (SAV.spec K (AlgebraicClosure K)).hom := by
    rw [Category.assoc, ← Category.assoc (pullback.fst _ _)]
    exact y.w
  have hy2 : (y.left ≫ pullback.snd ((ellCover K a b).f i) ((ellCover K a b).f j)) ≫
      (ellCover K a b).f j ≫ (ellOver K a b).hom = (SAV.spec K (AlgebraicClosure K)).hom := by
    rw [Category.assoc, ← Category.assoc (pullback.snd _ _), ← pullback.condition,
      Category.assoc, ← Category.assoc (y.left)]
    exact hy1
  have hL := inv_local_pt K a b hΔ (AlgebraicClosure K) i
    (y.left ≫ pullback.fst ((ellCover K a b).f i) ((ellCover K a b).f j)) hy1
  have hR := inv_local_pt K a b hΔ (AlgebraicClosure K) j
    (y.left ≫ pullback.snd ((ellCover K a b).f i) ((ellCover K a b).f j)) hy2
  have hsame : (Over.homMk ((y.left ≫ pullback.fst ((ellCover K a b).f i) ((ellCover K a b).f j)) ≫
          (ellCover K a b).f i) (by rw [Category.assoc, hy1]) :
        SAV.spec K (AlgebraicClosure K) ⟶ ellOver K a b) =
      Over.homMk ((y.left ≫ pullback.snd ((ellCover K a b).f i) ((ellCover K a b).f j)) ≫
          (ellCover K a b).f j) (by rw [Category.assoc, hy2]) := by
    ext1; simp only [Over.homMk_left, Category.assoc, pullback.condition]
  have hL' : y ≫ m1 = Over.homMk ((y.left ≫ pullback.fst ((ellCover K a b).f i) ((ellCover K a b).f j)) ≫
      invLoc K a b i) (by rw [Category.assoc, invLoc_w, hy1]) := by ext1; simp [m1]
  have hR' : y ≫ m2 = Over.homMk ((y.left ≫ pullback.snd ((ellCover K a b).f i) ((ellCover K a b).f j)) ≫
      invLoc K a b j) (by rw [Category.assoc, invLoc_w, hy2]) := by ext1; simp [m2]
  rw [hL', hR', hL, hR, hsame]

def ellInv [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ellOver K a b ⟶ ellOver K a b :=
  Over.homMk ((ellCover K a b).glueMorphisms (invLoc K a b) (invLoc_compat K a b hΔ)) (by
    apply (ellCover K a b).hom_ext
    intro i
    rw [Scheme.Cover.ι_glueMorphisms_assoc, invLoc_w])

lemma ptEquiv_ellInv [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (p : SAV.spec K L ⟶ ellOver K a b) :
    ptEquiv K a b hΔ L (p ≫ ellInv K a b hΔ) = -(ptEquiv K a b hΔ L p) := by
  let qL : Spec (.of L) := IsLocalRing.closedPoint L
  let 𝒰 := ellCover K a b
  have hmem : p.left qL ∈ (chartImmZ K a b).left.opensRange ∨ p.left qL ∈ (chartImmY K a b).left.opensRange := by
    rw [opensRange_chartImmZ, opensRange_chartImmY]
    have htop : p.left qL ∈ Proj.basicOpen (grading K a b) (zS K a b) ⊔
        Proj.basicOpen (grading K a b) (yS K a b) := by
      rw [basicOpen_zS_sup_yS]; trivial
    exact htop
  have hex : ∃ (i : Bool) (q : Spec (.of L) ⟶ 𝒰.X i), q ≫ 𝒰.f i = p.left := by
    rcases hmem with hZ | hY
    · have hsub : Set.range p.left ⊆ Set.range (chartImmZ K a b).left := by
        rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim (α := PrimeSpectrum L) x qL]; exact hZ
      exact ⟨false, IsOpenImmersion.lift (chartImmZ K a b).left p.left hsub,
        IsOpenImmersion.lift_fac _ _ hsub⟩
    · have hsub : Set.range p.left ⊆ Set.range (chartImmY K a b).left := by
        rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim (α := PrimeSpectrum L) x qL]; exact hY
      exact ⟨true, IsOpenImmersion.lift (chartImmY K a b).left p.left hsub,
        IsOpenImmersion.lift_fac _ _ hsub⟩
  obtain ⟨i, q, hq⟩ := hex
  have hqw : q ≫ 𝒰.f i ≫ (ellOver K a b).hom = (SAV.spec K L).hom := by
    rw [← Category.assoc, hq, p.w]
  have h1 : p = Over.homMk (q ≫ 𝒰.f i) (by rw [Category.assoc, hqw]) := by ext1; exact hq.symm
  have h2 : p ≫ ellInv K a b hΔ = Over.homMk (q ≫ invLoc K a b i) (by rw [Category.assoc, invLoc_w, hqw]) := by
    ext1
    change p.left ≫ (ellInv K a b hΔ).left = q ≫ invLoc K a b i
    rw [← hq, Category.assoc]
    congr 1
    exact (ellCover K a b).ι_glueMorphisms (invLoc K a b) (invLoc_compat K a b hΔ) i
  rw [h2]
  conv_rhs => rw [h1]
  exact inv_local_pt K a b hΔ L i q hqw

end PointExt

end Conjectures.Bsd.PatchShaAvToNumberFieldProof
