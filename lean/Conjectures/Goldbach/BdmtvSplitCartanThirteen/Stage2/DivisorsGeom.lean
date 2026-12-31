import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.DivisorsCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Geometry of `Q_f`: Rational Points, Homogeneous Divisors, Projective Normality & Khuri-Makdisi

This module builds on `Stage2.DivisorsCore` over any field `F` with `(13 : F) ≠ 0`:
1. Projective points `QfPoint F`, embedding `ptPlace : QfPoint F → Place F` (bijecting onto
   degree-1 places), and Abel-Jacobi map `jEmb : QfPoint F → Pic0 F`.
2. Hyperplane divisor `H_Z = 2 P0 + P1 + P2`, embeddings `toAffFunc d` / `toFuncField d` of `V d F`,
   effective divisors `divHom d f hf`, ratios `divHomRatio`, and evaluation compatibility.
3. Projective normality `V d F ≃ₗ[F] rrSpace (d • H_Z)` via Laurent-series peeling and
   `3 × 3` Lagrange interpolation, plus exact Khuri-Makdisi `Pic0` certificates (`kmFlip_pic0`,
   `kmAdd_pic0`).
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 4: Rational Points `QfPoint F`, `ptPlace`, `jEmb`, `divHom`, and Khuri-Makdisi -/

/-- A nonzero triple `(x, y, z) ∈ F³` satisfying `Q_f(x, y, z) = 0`. -/
structure QfTriple (F : Type*) [Field F] where
  x : F
  y : F
  z : F
  hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
  hQ : qfPoly x y z = 0

/-- Projective equivalence setoid on `QfTriple F`. -/
def projSetoid (F : Type*) [Field F] : Setoid (QfTriple F) where
  r a b := ProjEq a.x a.y a.z b.x b.y b.z
  iseqv := ⟨fun a => projEq_refl a.x a.y a.z,
            fun h => projEq_symm h,
            fun h1 h2 => projEq_trans h1 h2⟩

/-- Projective `F`-rational points `Q_f(F)`. -/
abbrev QfPoint (F : Type*) [Field F] := Quotient (projSetoid F)

/-- Construct a point in `QfPoint F` from homogeneous coordinates `(x, y, z)`. -/
def mkPt {F : Type*} [Field F] (x y z : F) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hQ : qfPoly x y z = 0) : QfPoint F :=
  Quotient.mk (projSetoid F) ⟨x, y, z, hne, hQ⟩

theorem mkPt_eq_iff {F : Type*} [Field F] {x1 y1 z1 x2 y2 z2 : F}
    {hne1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0} {hQ1 : qfPoly x1 y1 z1 = 0}
    {hne2 : x2 ≠ 0 ∨ y2 ≠ 0 ∨ z2 ≠ 0} {hQ2 : qfPoly x2 y2 z2 = 0} :
    mkPt x1 y1 z1 hne1 hQ1 = mkPt x2 y2 z2 hne2 hQ2 ↔ ProjEq x1 y1 z1 x2 y2 z2 :=
  Quotient.eq (r := projSetoid F)

/-- The three canonical points at infinity `P0 = (1:0:0)`, `P1 = (0:1:0)`, `P2 = (1:1:0)`. -/
def P0_pt (F : Type*) [Field F] : QfPoint F :=
  mkPt 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)

def P1_pt (F : Type*) [Field F] : QfPoint F :=
  mkPt 0 1 0 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring)

def P2_pt (F : Type*) [Field F] : QfPoint F :=
  mkPt 1 1 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)

/-- Construct an affine `F`-point `(a : b : 1)` on `Q_f(F)`. -/
def mkAffPt {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) : QfPoint F :=
  mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ

/-- Evaluation algebra homomorphism `QfAffRing F →ₐ[F] F` at an affine point `(a, b, 1)`. -/
noncomputable def evAffPt {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) :
    QfAffRing F →ₐ[F] F where
  toRingHom :=
    AdjoinRoot.lift (Polynomial.evalRingHom b) a (by
      unfold qfPolyY
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
      unfold qfPoly at hQ
      linear_combination hQ)
  commutes' c := by
    change AdjoinRoot.lift (Polynomial.evalRingHom b) a _
      (AdjoinRoot.of (qfPolyY F) (Polynomial.C c)) = c
    simp

theorem evAffPt_affX {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) :
    evAffPt a b hQ (affX F) = a := by
  simp [evAffPt, affX]

theorem evAffPt_affY {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) :
    evAffPt a b hQ (affY F) = b := by
  simp [evAffPt, affY]

theorem evAffPt_surjective {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) :
    Function.Surjective (evAffPt a b hQ) := fun c =>
  ⟨algebraMap F (QfAffRing F) c, by simp⟩

/-- Height-one prime ideal `ker(evAffPt a b)` corresponding to an affine point `(a, b, 1)`. -/
noncomputable def affPtSpectrum {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) :
    IsDedekindDomain.HeightOneSpectrum (QfAffRing F) where
  asIdeal := RingHom.ker (evAffPt a b hQ).toRingHom
  isPrime := by
    have hsurj : Function.Surjective (evAffPt a b hQ).toRingHom := evAffPt_surjective a b hQ
    have hmax : (RingHom.ker (evAffPt a b hQ).toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ hsurj
    exact hmax.isPrime
  ne_bot := by
    intro hbot
    have hmem : affY F - algebraMap F (QfAffRing F) b ∈ RingHom.ker (evAffPt a b hQ).toRingHom := by
      rw [RingHom.mem_ker, map_sub]
      change evAffPt a b hQ (affY F) - evAffPt a b hQ (algebraMap F (QfAffRing F) b) = 0
      rw [evAffPt_affY, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [hbot, Ideal.mem_bot] at hmem
    have h0 : AdjoinRoot.of (qfPolyY F) (Polynomial.X - Polynomial.C b) = 0 := by
      have hcb : algebraMap F (QfAffRing F) b = AdjoinRoot.of (qfPolyY F) (Polynomial.C b) := rfl
      rw [map_sub, ← hcb]; exact hmem
    have h1 := congrArg (affToFuncField F) h0
    rw [affToFuncField_of, map_zero] at h1
    have h2 : algebraMap (Polynomial F) (RatFunc F) (Polynomial.X - Polynomial.C b) = 0 :=
      (AdjoinRoot.of (qfPolyY_ratFunc F)).injective (by rwa [map_zero])
    have h3 : (Polynomial.X - Polynomial.C b : Polynomial F) = 0 :=
      IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])
    have h4 := congrArg (fun p : Polynomial F => p.coeff 1) h3
    simp [Polynomial.coeff_X] at h4

/-- Place on `Q_f / F` associated to an `F`-rational point `P : QfPoint F`. -/
noncomputable def ptPlace {F : Type*} [Field F] : QfPoint F → Place F :=
  Quotient.lift
    (fun t : QfTriple F =>
      if hz : t.z = 0 then
        if t.x = 0 then Place.inf .P1
        else if t.y = 0 then Place.inf .P0
        else Place.inf .P2
      else
        Place.fin (affPtSpectrum (t.z⁻¹ * t.x) (t.z⁻¹ * t.y) (by
          have h1 : t.z⁻¹ * t.z = 1 := inv_mul_cancel₀ hz
          rw [← h1, qfPoly_homog, t.hQ, mul_zero])))
    (fun a b hab => by
      rcases hab with ⟨u, hu, hx, hy, hz⟩
      by_cases hbz : b.z = 0
      · have haz : a.z = 0 := by rw [hz, hbz, mul_zero]
        simp only [haz, hbz, ↓reduceDIte]
        have hax : a.x = 0 ↔ b.x = 0 := by rw [hx]; exact mul_eq_zero.trans (by simp [hu])
        have hay : a.y = 0 ↔ b.y = 0 := by rw [hy]; exact mul_eq_zero.trans (by simp [hu])
        simp [hax, hay]
      · have haz : a.z ≠ 0 := by rw [hz]; exact mul_ne_zero hu hbz
        simp only [haz, hbz, ↓reduceDIte]
        have hax : a.z⁻¹ * a.x = b.z⁻¹ * b.x := by
          rw [hx, hz, mul_inv_rev]; field_simp [hu, hbz]
        have hay : a.z⁻¹ * a.y = b.z⁻¹ * b.y := by
          rw [hy, hz, mul_inv_rev]; field_simp [hu, hbz]
        congr 1
        ext q
        simp only [affPtSpectrum, hax, hay])

theorem ptPlace_P0 (F : Type*) [Field F] : ptPlace (P0_pt F) = Place.inf .P0 := by
  simp [ptPlace, P0_pt, mkPt]

theorem ptPlace_P1 (F : Type*) [Field F] : ptPlace (P1_pt F) = Place.inf .P1 := by
  simp [ptPlace, P1_pt, mkPt]

theorem ptPlace_P2 (F : Type*) [Field F] : ptPlace (P2_pt F) = Place.inf .P2 := by
  simp [ptPlace, P2_pt, mkPt]

theorem ptPlace_mkAffPt {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) :
    ptPlace (mkAffPt a b hQ) = Place.fin (affPtSpectrum a b hQ) := by
  simp [ptPlace, mkAffPt, mkPt]

theorem placeDeg_ptPlace {F : Type*} [Field F] (P : QfPoint F) :
    placeDeg (ptPlace P) = 1 := by
  induction P using Quotient.inductionOn with
  | h t =>
    change placeDeg (if hz : t.z = 0 then _ else _) = 1
    by_cases hz : t.z = 0
    · simp only [hz, ↓reduceDIte]
      split_ifs <;> rfl
    · simp only [hz, ↓reduceDIte]
      let a := t.z⁻¹ * t.x
      let b := t.z⁻¹ * t.y
      have hQ : qfPoly a b 1 = 0 := by
        have h1 : t.z⁻¹ * t.z = 1 := inv_mul_cancel₀ hz
        rw [← h1, qfPoly_homog, t.hQ, mul_zero]
      let e : (QfAffRing F ⧸ (affPtSpectrum a b hQ).asIdeal) ≃ₐ[F] F :=
        Ideal.quotientKerAlgEquivOfSurjective (evAffPt_surjective a b hQ)
      change Module.finrank F (QfAffRing F ⧸ (affPtSpectrum a b hQ).asIdeal) = 1
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]

theorem ptPlace_injective (F : Type*) [Field F] : Function.Injective (ptPlace (F := F)) := by
  intro P Q hPQ
  induction P using Quotient.inductionOn with
  | h a =>
    induction Q using Quotient.inductionOn with
    | h b =>
      apply Quotient.sound
      change ProjEq a.x a.y a.z b.x b.y b.z
      change (if hz : a.z = 0 then _ else _) = (if hz : b.z = 0 then _ else _) at hPQ
      by_cases haz : a.z = 0 <;> by_cases hbz : b.z = 0
      · simp only [haz, hbz, ↓reduceDIte] at hPQ
        have ha_xy : a.x ≠ 0 ∨ a.y ≠ 0 := by
          rcases a.hne with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd haz h
        have hb_xy : b.x ≠ 0 ∨ b.y ≠ 0 := by
          rcases b.hne with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hbz h
        have haQ : qfPoly a.x a.y 0 = 0 := by
          calc qfPoly a.x a.y 0 = qfPoly a.x a.y a.z := by rw [haz]
            _ = 0 := a.hQ
        have hbQ : qfPoly b.x b.y 0 = 0 := by
          calc qfPoly b.x b.y 0 = qfPoly b.x b.y b.z := by rw [hbz]
            _ = 0 := b.hQ
        rw [haz, hbz]
        by_cases hax : a.x = 0 <;> by_cases hbx : b.x = 0
        · have hay : a.y ≠ 0 := ha_xy.resolve_left (not_not.mpr hax)
          have hby : b.y ≠ 0 := hb_xy.resolve_left (not_not.mpr hbx)
          exact ⟨a.y * b.y⁻¹, mul_ne_zero hay (inv_ne_zero hby),
            by simp [hax, hbx], by field_simp [hby], by ring⟩
        · exfalso
          simp only [hax, hbx, ↓reduceIte] at hPQ
          split_ifs at hPQ <;> cases hPQ
        · exfalso
          simp only [hax, hbx, ↓reduceIte] at hPQ
          split_ifs at hPQ <;> cases hPQ
        · simp only [hax, hbx, ↓reduceIte] at hPQ
          by_cases hay : a.y = 0 <;> by_cases hby : b.y = 0
          · exact ⟨a.x * b.x⁻¹, mul_ne_zero hax (inv_ne_zero hbx),
              by field_simp [hbx], by simp [hay, hby], by ring⟩
          · simp only [hay, hby, ↓reduceIte] at hPQ; cases hPQ
          · simp only [hay, hby, ↓reduceIte] at hPQ; cases hPQ
          · have ha_eq : a.y = a.x := by
              rw [qfPoly_zero_z] at haQ
              have h1 := (mul_eq_zero.mp haQ).resolve_left (mul_ne_zero hax (pow_ne_zero 2 hay))
              exact sub_eq_zero.mp h1
            have hb_eq : b.y = b.x := by
              rw [qfPoly_zero_z] at hbQ
              have h1 := (mul_eq_zero.mp hbQ).resolve_left (mul_ne_zero hbx (pow_ne_zero 2 hby))
              exact sub_eq_zero.mp h1
            exact ⟨a.x * b.x⁻¹, mul_ne_zero hax (inv_ne_zero hbx),
              by field_simp [hbx], by rw [ha_eq, hb_eq]; field_simp [hbx], by ring⟩
      · exfalso
        simp only [haz, hbz, ↓reduceDIte] at hPQ
        split_ifs at hPQ
      · exfalso
        simp only [haz, hbz, ↓reduceDIte] at hPQ
        split_ifs at hPQ
      · simp only [haz, hbz, ↓reduceDIte] at hPQ
        have hspec := Sum.inl.inj hPQ
        have haQ1 : qfPoly (a.z⁻¹ * a.x) (a.z⁻¹ * a.y) 1 = 0 := by
          have h1 : a.z⁻¹ * a.z = 1 := inv_mul_cancel₀ haz
          rw [← h1, qfPoly_homog, a.hQ, mul_zero]
        have hbQ1 : qfPoly (b.z⁻¹ * b.x) (b.z⁻¹ * b.y) 1 = 0 := by
          have h1 : b.z⁻¹ * b.z = 1 := inv_mul_cancel₀ hbz
          rw [← h1, qfPoly_homog, b.hQ, mul_zero]
        have hker : RingHom.ker (evAffPt (a.z⁻¹ * a.x) (a.z⁻¹ * a.y) haQ1).toRingHom =
          RingHom.ker (evAffPt (b.z⁻¹ * b.x) (b.z⁻¹ * b.y) hbQ1).toRingHom :=
          congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hspec
        have hx_mem : affX F - algebraMap F (QfAffRing F) (a.z⁻¹ * a.x) ∈
            RingHom.ker (evAffPt (b.z⁻¹ * b.x) (b.z⁻¹ * b.y) hbQ1).toRingHom := by
          rw [← hker, RingHom.mem_ker, map_sub]
          change evAffPt _ _ haQ1 (affX F) - evAffPt _ _ haQ1 (algebraMap F (QfAffRing F) _) = 0
          rw [evAffPt_affX, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        have hy_mem : affY F - algebraMap F (QfAffRing F) (a.z⁻¹ * a.y) ∈
            RingHom.ker (evAffPt (b.z⁻¹ * b.x) (b.z⁻¹ * b.y) hbQ1).toRingHom := by
          rw [← hker, RingHom.mem_ker, map_sub]
          change evAffPt _ _ haQ1 (affY F) - evAffPt _ _ haQ1 (algebraMap F (QfAffRing F) _) = 0
          rw [evAffPt_affY, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        rw [RingHom.mem_ker, map_sub] at hx_mem hy_mem
        change evAffPt _ _ hbQ1 (affX F) - evAffPt _ _ hbQ1 (algebraMap F (QfAffRing F) _) = 0 at hx_mem
        change evAffPt _ _ hbQ1 (affY F) - evAffPt _ _ hbQ1 (algebraMap F (QfAffRing F) _) = 0 at hy_mem
        rw [evAffPt_affX, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
          sub_eq_zero] at hx_mem
        rw [evAffPt_affY, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
          sub_eq_zero] at hy_mem
        refine ⟨a.z * b.z⁻¹, mul_ne_zero haz (inv_ne_zero hbz), ?_, ?_, by field_simp [hbz]⟩
        · calc a.x = a.z * (a.z⁻¹ * a.x) := (mul_inv_cancel_left₀ haz a.x).symm
            _ = a.z * (b.z⁻¹ * b.x) := by rw [← hx_mem]
            _ = a.z * b.z⁻¹ * b.x := by ring
        · calc a.y = a.z * (a.z⁻¹ * a.y) := (mul_inv_cancel_left₀ haz a.y).symm
            _ = a.z * (b.z⁻¹ * b.y) := by rw [← hy_mem]
            _ = a.z * b.z⁻¹ * b.y := by ring

/-- Every degree-1 place on `Q_f / F` is `ptPlace P` for a unique `P : QfPoint F`. -/
theorem exists_ptPlace_of_placeDeg_eq_one {F : Type*} [Field F] {v : Place F}
    (hdeg : placeDeg v = 1) : ∃ P : QfPoint F, ptPlace P = v := by
  cases v with
  | inr p =>
    cases p with
    | P0 => exact ⟨P0_pt F, ptPlace_P0 F⟩
    | P1 => exact ⟨P1_pt F, ptPlace_P1 F⟩
    | P2 => exact ⟨P2_pt F, ptPlace_P2 F⟩
  | inl w =>
    have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) := qfAffRing_quot_finite w.asIdeal
    let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have hbij : Function.Bijective (algebraMap F (QfAffRing F ⧸ w.asIdeal)) := by
      have hinj : Function.Injective (algebraMap F (QfAffRing F ⧸ w.asIdeal)) :=
        RingHom.injective _
      refine ⟨hinj, ?_⟩
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Algebra.linearMap F (QfAffRing F ⧸ w.asIdeal))
        (by rw [Module.finrank_self]; exact hdeg.symm)).mp hinj
    let e : (QfAffRing F ⧸ w.asIdeal) ≃ₐ[F] F :=
      (AlgEquiv.ofBijective (Algebra.ofId F (QfAffRing F ⧸ w.asIdeal)) hbij).symm
    let φ : QfAffRing F →ₐ[F] F := e.toAlgHom.comp (Ideal.Quotient.mkₐ F w.asIdeal)
    let a : F := φ (affX F)
    let b : F := φ (affY F)
    have hQ : qfPoly a b 1 = 0 := by
      have h1 := congrArg φ.toRingHom (qfPoly_affX_affY F)
      rw [map_qfPoly, map_one, map_zero] at h1
      exact h1
    refine ⟨mkAffPt a b hQ, ?_⟩
    rw [ptPlace_mkAffPt]
    congr 1
    apply IsDedekindDomain.HeightOneSpectrum.ext
    have hφ_eq : φ = evAffPt a b hQ := by
      apply AlgHom.toRingHom_injective
      apply AdjoinRoot.ringHom_ext
      · refine Polynomial.ringHom_ext (fun c => ?_) ?_
        · change φ (algebraMap F (QfAffRing F) c) = evAffPt a b hQ (algebraMap F (QfAffRing F) c)
          rw [AlgHom.commutes, AlgHom.commutes]
        · change φ (affY F) = evAffPt a b hQ (affY F)
          rw [evAffPt_affY]
      · change φ (affX F) = evAffPt a b hQ (affX F)
        rw [evAffPt_affX]
    change RingHom.ker (evAffPt a b hQ).toRingHom = w.asIdeal
    rw [← hφ_eq]
    ext r
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    change e (Ideal.Quotient.mk w.asIdeal r) = 0 ↔ r ∈ w.asIdeal
    rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Abel-Jacobi embedding `jEmb P = [ptPlace P - P0]` into `Pic0 F`. -/
noncomputable def jEmb {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (P : QfPoint F) : Pic0 F :=
  mkPic0 (Finsupp.single (ptPlace P) 1 - Finsupp.single (Place.inf .P0) 1) (by
    rw [map_sub, degDiv_single, degDiv_single, placeDeg_ptPlace]
    simp [placeDeg])

theorem jEmb_P0 (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] : jEmb (P0_pt F) = 0 := by
  simp only [jEmb, ptPlace_P0, sub_self]
  rw [mkPic0_eq_zero_iff]
  exact ⟨1, by simp [divFuncRaw_one]⟩

/-! ### Homogeneous Coordinate Evaluation into `QfAffRing F` and `QfFuncField F`, and `divHom` -/

/-- Canonical hyperplane divisor at infinity `H_Z = div(Z) = 2 P0 + P1 + P2` (degree `4`). -/
noncomputable def H_Z (F : Type*) [Field F] : Div F :=
  2 • Finsupp.single (Place.inf .P0) 1 + Finsupp.single (Place.inf .P1) 1 +
    Finsupp.single (Place.inf .P2) 1

theorem degDiv_H_Z (F : Type*) [Field F] : degDiv (H_Z F) = 4 := by
  simp [H_Z, degDiv_single, placeDeg]

theorem H_Z_apply_fin {F : Type*} [Field F]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) : H_Z F (Place.fin w) = 0 := by
  simp [H_Z, Place.fin, Place.inf]

theorem H_Z_apply_P0 (F : Type*) [Field F] : H_Z F (Place.inf .P0) = 2 := by
  simp [H_Z, Place.inf]

theorem H_Z_apply_P1 (F : Type*) [Field F] : H_Z F (Place.inf .P1) = 1 := by
  simp [H_Z, Place.inf]

theorem H_Z_apply_P2 (F : Type*) [Field F] : H_Z F (Place.inf .P2) = 1 := by
  simp [H_Z, Place.inf]

/-- Canonical algebra homomorphism `QfHomRing F →ₐ[F] QfAffRing F` setting `(X, Y, Z) ↦ (affX, affY, 1)`. -/
noncomputable def homToAff (F : Type*) [Field F] : QfHomRing F →ₐ[F] QfAffRing F :=
  Ideal.Quotient.liftₐ (Ideal.span {qfMvPoly F})
    (MvPolynomial.aeval ![affX F, affY F, (1 : QfAffRing F)]) fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have hq : MvPolynomial.aeval ![affX F, affY F, (1 : QfAffRing F)] (qfMvPoly F) = 0 := by
        simp only [qfMvPoly, qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat,
          MvPolynomial.aeval_X]
        exact qfPoly_affX_affY F
      rw [hq, zero_mul]

/-- Linear map `V d F →ₗ[F] QfAffRing F` dehomogenizing at `Z = 1`. -/
noncomputable def toAffFunc (d : ℕ) {F : Type*} [Field F] : V d F →ₗ[F] QfAffRing F :=
  (homToAff F).toLinearMap.comp (toQfHomRing d)

/-- Linear map `V d F →ₗ[F] QfFuncField F` dehomogenizing at `Z = 1`. -/
noncomputable def toFuncField (d : ℕ) {F : Type*} [Field F] : V d F →ₗ[F] QfFuncField F :=
  (IsScalarTower.toAlgHom F (QfAffRing F) (QfFuncField F)).toLinearMap.comp (toAffFunc d)

private lemma homToAff_qfHomMk {F : Type*} [Field F] (p : MvPolynomial (Fin 3) F) :
    homToAff F (qfHomMk F p) = MvPolynomial.aeval ![affX F, affY F, (1 : QfAffRing F)] p := rfl

theorem toAffFunc_apply (d : ℕ) {F : Type*} [Field F] (v : V d F) :
    toAffFunc d v = ∑ m : ReducedMon d,
      v m • ((affX F) ^ m.1.1 * (affY F) ^ m.1.2.1) := by
  change homToAff F (qfHomMk F (toMvPoly d v)) = _
  rw [homToAff_qfHomMk, toMvPoly]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, monXYZ, map_mul, map_pow,
    MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

theorem toAffFunc_mulV (d1 d2 : ℕ) {F : Type*} [Field F] (u : V d1 F) (v : V d2 F) :
    toAffFunc (d1 + d2) (mulV d1 d2 u v) = toAffFunc d1 u * toAffFunc d2 v := by
  simp only [toAffFunc, LinearMap.comp_apply, AlgHom.toLinearMap_apply, toQfHomRing_mulV, map_mul]

theorem toFuncField_mulV (d1 d2 : ℕ) {F : Type*} [Field F] (u : V d1 F) (v : V d2 F) :
    toFuncField (d1 + d2) (mulV d1 d2 u v) = toFuncField d1 u * toFuncField d2 v := by
  simp only [toFuncField, LinearMap.comp_apply, AlgHom.toLinearMap_apply, toAffFunc_mulV, map_mul]

theorem evAffPt_toAffFunc (d : ℕ) {F : Type*} [Field F] (v : V d F) (a b : F)
    (hQ : qfPoly a b 1 = 0) :
    evAffPt a b hQ (toAffFunc d v) = evalV d v a b 1 := by
  rw [toAffFunc_apply, map_sum, evalV]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_mul, map_pow, map_pow, evAffPt_affX, evAffPt_affY, smul_eq_mul]
  ring

theorem infEmb_affX (F : Type*) [Field F] (p : InfPlace) :
    infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) (affX F)) = infAlpha F p := by
  change infEmb F p (affToFuncField F (AdjoinRoot.root (qfPolyY F))) = infAlpha F p
  rw [affToFuncField_root, infEmb_root]

theorem infEmb_affY (F : Type*) [Field F] (p : InfPlace) :
    infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) (affY F)) = laurentTInv F := by
  change infEmb F p (affToFuncField F (AdjoinRoot.of (qfPolyY F) Polynomial.X)) = laurentTInv F
  rw [affToFuncField_of, infEmb_of, ratFuncToLaurent_algebraMap]
  simp [polyToLaurentInfty]

theorem infEmb_algebraMap_F (F : Type*) [Field F] (p : InfPlace) (c : F) :
    infEmb F p (algebraMap F (QfFuncField F) c) = HahnSeries.C c := by
  change infEmb F p (AdjoinRoot.of (qfPolyY_ratFunc F) (algebraMap F (RatFunc F) c)) = _
  rw [infEmb_of]
  change ratFuncToLaurent F (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c)) = _
  rw [ratFuncToLaurent_algebraMap]
  simp [polyToLaurentInfty]

theorem infEmb_toFuncField (d : ℕ) {F : Type*} [Field F] (f : V d F) (p : InfPlace) :
    infEmb F p (toFuncField d f) =
      ∑ m : ReducedMon d, HahnSeries.C (f m) *
        ((infAlpha F p) ^ m.1.1 * (laurentTInv F) ^ m.1.2.1) := by
  change infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d f)) = _
  rw [toAffFunc_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    infEmb_affX, infEmb_affY, ← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F),
    infEmb_algebraMap_F]

theorem laurentTInv_pow (F : Type*) [Field F] (n : ℕ) :
    (laurentTInv F) ^ n = HahnSeries.single (-(n : ℤ)) (1 : F) := by
  induction n with
  | zero => simp [HahnSeries.single_zero_one]
  | succ m ih =>
    rw [pow_succ, ih, laurentTInv, HahnSeries.single_mul_single, one_mul]
    congr 1; push_cast; ring

theorem infEmb_mon_order_P0 (F : Type*) [Field F] (a b : ℕ) :
    ((infAlpha F .P0) ^ a * (laurentTInv F) ^ b).order = -(2 * (a : ℤ) + (b : ℤ)) ∧
    ((infAlpha F .P0) ^ a * (laurentTInv F) ^ b).coeff (-(2 * (a : ℤ) + (b : ℤ))) = 1 := by
  have h1w : (1 + psIntToLaurent F w0Z) ^ a =
      HahnSeries.ofPowerSeries ℤ F ((PowerSeries.map (Int.castRingHom F)) ((1 + w0Z) ^ a)) := by
    simp [psIntToLaurent]
  have hprod : (infAlpha F .P0) ^ a * (laurentTInv F) ^ b =
      HahnSeries.single (-(2 * (a : ℤ) + (b : ℤ))) (1 : F) *
        (1 + psIntToLaurent F w0Z) ^ a := by
    rw [infAlpha, mul_pow, ← pow_mul, mul_right_comm, ← pow_add, laurentTInv_pow]
    have hidx : -((2 * a + b : ℕ) : ℤ) = -(2 * (a : ℤ) + (b : ℤ)) := by push_cast; ring
    rw [hidx]
  have hc0 : ((1 + psIntToLaurent F w0Z) ^ a).coeff 0 = 1 := by
    rw [h1w]
    change ((HahnSeries.ofPowerSeries ℤ F) _).coeff (0 : ℕ) = 1
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add, map_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff, w0Z_coeff_zero, add_zero, one_pow, map_one]
  have hlt : ∀ j < (0 : ℤ), ((1 + psIntToLaurent F w0Z) ^ a).coeff j = 0 := by
    intro j hj
    rw [h1w]
    exact psIntToLaurent_coeff_neg F ((1 + w0Z) ^ a) hj
  have hord1 : ((1 + psIntToLaurent F w0Z) ^ a).order = 0 :=
    laurent_order_eq (by rw [hc0]; exact one_ne_zero) hlt
  have hne1 : HahnSeries.single (-(2 * (a : ℤ) + (b : ℤ))) (1 : F) ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : F) ≠ 0) (by
      simpa using congrArg (fun s : LaurentSeries F => s.coeff (-(2 * (a : ℤ) + (b : ℤ)))) h)
  have hne2 : (1 + psIntToLaurent F w0Z) ^ a ≠ 0 := fun h =>
    (one_ne_zero : (1 : F) ≠ 0) (by rw [← hc0, h, HahnSeries.coeff_zero])
  constructor
  · rw [hprod, HahnSeries.order_mul hne1 hne2,
      HahnSeries.order_single (a := -(2 * (a : ℤ) + (b : ℤ))) (r := (1 : F)) one_ne_zero,
      hord1, add_zero]
  · rw [hprod, HahnSeries.coeff_single_mul, sub_self, one_mul, hc0]

/-- `toAffFunc d : V d F →ₗ[F] QfAffRing F` is INJECTIVE over EVERY field `F`! -/
theorem toAffFunc_injective (d : ℕ) {F : Type*} [Field F] :
    Function.Injective (toAffFunc d (F := F)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  -- Step 1: all `a ≥ 3` (hence `c = 0`) entries vanish by downward induction using `P0`-order!
  have hge3 : ∀ m : ReducedMon d, 3 ≤ m.1.1 → v m = 0 := by
    intro m hm3
    have haux : ∀ k : ℕ, ∀ m : ReducedMon d, 3 ≤ m.1.1 → d - m.1.1 ≤ k → v m = 0 := by
      intro k
      induction k with
      | zero =>
        intro m hm3 hle
        have hsum := m.2.1
        have hred := m.2.2
        have hc0 : m.1.2.2 = 0 := by omega
        have ha : m.1.1 = d := by omega
        have hb : m.1.2.1 = 0 := by omega
        have h0 : infEmb F .P0 (toFuncField d v) = 0 := by
          change infEmb F .P0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d v)) = 0
          rw [hv, map_zero, map_zero]
        have hc := congrArg (fun s : LaurentSeries F => s.coeff (-(2 * (d : ℤ)))) h0
        rw [infEmb_toFuncField, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
        rw [Finset.sum_eq_single m] at hc
        · rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero] at hc
          have h1 := (infEmb_mon_order_P0 F m.1.1 m.1.2.1).2
          rw [ha, hb] at h1 hc
          simp only [Nat.cast_zero, add_zero] at h1
          rw [h1, mul_one] at hc
          exact hc
        · intro t _ htm
          rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
          have hord := (infEmb_mon_order_P0 F t.1.1 t.1.2.1).1
          have htsum := t.2.1
          have hlt : -(2 * (d : ℤ)) < -(2 * (t.1.1 : ℤ) + (t.1.2.1 : ℤ)) := by
            by_contra hge
            have ht1 : t.1.1 = d := by omega
            have ht2 : t.1.2.1 = 0 := by omega
            have ht3 : t.1.2.2 = 0 := by omega
            exact htm (Subtype.ext (Prod.ext (by omega) (Prod.ext (by omega) (by omega))))
          rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hord]), mul_zero]
        · intro h; exact absurd (Finset.mem_univ m) h
      | succ k ih =>
        intro m hm3 hle
        by_cases hprev : d - m.1.1 ≤ k
        · exact ih m hm3 hprev
        · have hsum := m.2.1
          have hred := m.2.2
          have hc0 : m.1.2.2 = 0 := by omega
          have hda : d - m.1.1 = k + 1 := by omega
          have h0 : infEmb F .P0 (toFuncField d v) = 0 := by
            change infEmb F .P0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d v)) = 0
            rw [hv, map_zero, map_zero]
          have hc := congrArg (fun s : LaurentSeries F =>
            s.coeff (-(2 * (m.1.1 : ℤ) + (m.1.2.1 : ℤ)))) h0
          rw [infEmb_toFuncField, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
          rw [Finset.sum_eq_single m] at hc
          · rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
              (infEmb_mon_order_P0 F m.1.1 m.1.2.1).2, mul_one] at hc
            exact hc
          · intro t _ htm
            by_cases hgt : m.1.1 < t.1.1
            · have hvt : v t = 0 := ih t (by omega) (by omega)
              simp [hvt]
            · rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
              have hord := (infEmb_mon_order_P0 F t.1.1 t.1.2.1).1
              have htsum := t.2.1
              have hlt : -(2 * (m.1.1 : ℤ) + (m.1.2.1 : ℤ)) <
                  -(2 * (t.1.1 : ℤ) + (t.1.2.1 : ℤ)) := by
                by_contra hge
                have hteq : t.1.1 = m.1.1 := by omega
                have ht2 : t.1.2.1 = m.1.2.1 := by omega
                have ht3 : t.1.2.2 = m.1.2.2 := by omega
                exact htm (Subtype.ext (Prod.ext hteq (Prod.ext ht2 ht3)))
              rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hord]), mul_zero]
          · intro h; exact absurd (Finset.mem_univ m) h
    exact haux (d - m.1.1) m hm3 le_rfl
  -- Step 2: remaining terms have `a < 3`; use power basis `1, affX, affX^2` over `F[Y]`!
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  let pA (k : ℕ) : Polynomial F :=
    ∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = k),
      Polynomial.C (v m) * Polynomial.X ^ m.1.2.1
  have hterm : ∀ k : ℕ,
      (∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = k),
        v m • ((affX F) ^ m.1.1 * (affY F) ^ m.1.2.1)) =
      AdjoinRoot.of (qfPolyY F) (pA k) * (affX F) ^ k := by
    intro k
    simp only [pA, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    rw [hm.2, map_mul, map_pow, Algebra.smul_def]
    change algebraMap F (QfAffRing F) (v m) * ((affX F) ^ k * (affY F) ^ m.1.2.1) =
      (algebraMap F (QfAffRing F) (v m) * (affY F) ^ m.1.2.1) * (affX F) ^ k
    ring
  have hdisj01 : Disjoint (Finset.univ.filter fun m : ReducedMon d => m.1.1 = 0)
      (Finset.univ.filter fun m : ReducedMon d => m.1.1 = 1) :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hdisj012 : Disjoint ((Finset.univ.filter fun m : ReducedMon d => m.1.1 = 0) ∪
      (Finset.univ.filter fun m : ReducedMon d => m.1.1 = 1))
      (Finset.univ.filter fun m : ReducedMon d => m.1.1 = 2) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega,
           Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
  have hsplit : toAffFunc d v =
      AdjoinRoot.of (qfPolyY F) (pA 0) * (affX F) ^ 0 +
      AdjoinRoot.of (qfPolyY F) (pA 1) * (affX F) ^ 1 +
      AdjoinRoot.of (qfPolyY F) (pA 2) * (affX F) ^ 2 := by
    rw [toAffFunc_apply, ← hterm 0, ← hterm 1, ← hterm 2,
      ← Finset.sum_union hdisj01, ← Finset.sum_union hdisj012]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
    have hm3 : 3 ≤ m.1.1 := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hm
      omega
    rw [hge3 m hm3, zero_smul]
  have hcomb : toAffFunc d v =
      ∑ i : Fin pbA.dim, pA i.1 • pbA.basis i := by
    rw [hsplit]
    have h3 : (∑ i : Fin pbA.dim, pA i.1 • pbA.basis i) =
        ∑ i : Fin 3, pA i.1 • pbA.basis ⟨i.1, by omega⟩ :=
      Finset.sum_equiv (finCongr hdimA) (fun _ => by simp) (fun i _ => rfl)
    rw [h3, Fin.sum_univ_three]
    have hgen : pbA.gen = affX F := AdjoinRoot.powerBasis'_gen (qfPolyY_monic F)
    simp only [pbA.basis_eq_pow, Algebra.smul_def, hgen]
    rfl
  rw [hcomb] at hv
  have hp0 : ∀ k (hk : k < 3), pA k = 0 := by
    intro k hk
    let i : Fin pbA.dim := ⟨k, by omega⟩
    have h1 := congrArg (fun z => pbA.basis.repr z i) hv
    rw [map_sum, Finset.sum_apply', map_zero, Finset.sum_eq_single i] at h1
    · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, pbA.basis.repr_self,
        Finsupp.single_eq_same, mul_one] at h1
      exact h1
    · intro j _ hji
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, pbA.basis.repr_self,
        Finsupp.single_eq_of_ne hji.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  ext m
  by_cases hm3 : 3 ≤ m.1.1
  · exact hge3 m hm3
  · have hc := congrArg (fun p : Polynomial F => p.coeff m.1.2.1) (hp0 m.1.1 (by omega))
    rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single m] at hc
    · simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] using hc
    · intro t ht htm
      rw [Finset.mem_filter] at ht
      have hne_b : m.1.2.1 ≠ t.1.2.1 := by
        intro hb
        have htsum := t.2.1; have hmsum := m.2.1
        exact htm (Subtype.ext (Prod.ext (by omega) (Prod.ext hb.symm (by omega))))
      simp [Polynomial.lcoeff_apply, hne_b]
    · intro h
      exact absurd ((Finset.mem_filter (p := fun t : ReducedMon d => t.1.1 = m.1.1)).mpr
        ⟨Finset.mem_univ m, rfl⟩) h

theorem toFuncField_injective (d : ℕ) {F : Type*} [Field F] :
    Function.Injective (toFuncField d (F := F)) :=
  (affToFuncField_injective F).comp (toAffFunc_injective d)

/-- Unit wrapper for `toFuncField d f` when `f ≠ 0`. -/
noncomputable def toFuncFieldUnit (d : ℕ) {F : Type*} [Field F] (f : V d F) (hf : f ≠ 0) :
    (QfFuncField F)ˣ :=
  Units.mk0 (toFuncField d f) (fun h0 => hf (toFuncField_injective d (by rwa [map_zero])))

/-- The effective divisor `divHom d f hf = div(f / Z^d) + d • H_Z` of a nonzero homogeneous form
`f : V d F` on `Q_f`. -/
noncomputable def divHom (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : V d F) (hf : f ≠ 0) : Div F :=
  divFuncRaw (toFuncFieldUnit d f hf) + d • H_Z F

private lemma ordAt_inf_toFuncField_ge (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : V d F) (hf : f ≠ 0) (p : InfPlace) :
    -((d : ℤ) * H_Z F (Place.inf p)) ≤ ordAt (Place.inf p) (toFuncFieldUnit d f hf) := by
  have hord_mon : ∀ m : ReducedMon d, ∀ j < -((d : ℤ) * H_Z F (Place.inf p)),
      (HahnSeries.C (f m) * ((infAlpha F p) ^ m.1.1 * (laurentTInv F) ^ m.1.2.1)).coeff j = 0 := by
    intro m j hj
    by_cases hfm : f m = 0
    · simp [hfm]
    · have hne1 : (HahnSeries.C (f m) : LaurentSeries F) ≠ 0 := by
        intro h; exact hfm (by simpa using congrArg (fun s : LaurentSeries F => s.coeff 0) h)
      have hne_a : infAlpha F p ≠ 0 := by
        cases p with
        | P0 => intro h; have := infAlpha_order_P0 F; rw [h, HahnSeries.order_zero] at this; omega
        | P1 => intro h; have := infAlpha_order_P1 F; rw [h, HahnSeries.order_zero] at this; omega
        | P2 => intro h; have := infAlpha_order_P2 F; rw [h, HahnSeries.order_zero] at this; omega
      have hne_t : laurentTInv F ≠ 0 := by
        intro h
        exact (one_ne_zero : (1 : F) ≠ 0) (by
          simpa [laurentTInv] using congrArg (fun s : LaurentSeries F => s.coeff (-1)) h)
      have hord_prod : (HahnSeries.C (f m) *
          ((infAlpha F p) ^ m.1.1 * (laurentTInv F) ^ m.1.2.1)).order =
          (m.1.1 : ℤ) * (infAlpha F p).order - (m.1.2.1 : ℤ) := by
        rw [HahnSeries.order_mul hne1 (mul_ne_zero (pow_ne_zero _ hne_a) (pow_ne_zero _ hne_t)),
          HahnSeries.C_apply, HahnSeries.order_single (a := (0 : ℤ)) hfm, zero_add,
          HahnSeries.order_mul (pow_ne_zero _ hne_a) (pow_ne_zero _ hne_t)]
        have hpow_ord : ∀ (s : LaurentSeries F) (n : ℕ), s ≠ 0 → (s ^ n).order = n * s.order := by
          intro s n hs
          induction n with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hs) hs, ih]; push_cast; ring
        rw [hpow_ord _ _ hne_a, hpow_ord _ _ hne_t, laurentTInv,
          HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : F)) one_ne_zero]
        ring
      have hsum := m.2.1
      have hge : -((d : ℤ) * H_Z F (Place.inf p)) ≤
          (m.1.1 : ℤ) * (infAlpha F p).order - (m.1.2.1 : ℤ) := by
        cases p with
        | P0 => rw [H_Z_apply_P0, infAlpha_order_P0]; omega
        | P1 => rw [H_Z_apply_P1, infAlpha_order_P1]; omega
        | P2 => rw [H_Z_apply_P2, infAlpha_order_P2]; omega
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord_prod]; omega)
  by_contra hlt
  push Not at hlt
  have hlt' : (infEmb F p (toFuncField d f)).order < -((d : ℤ) * H_Z F (Place.inf p)) := hlt
  have hne : infEmb F p (toFuncField d f) ≠ 0 := fun h0 =>
    (toFuncFieldUnit d f hf).ne_zero (infEmb_injective F p (by rwa [map_zero]))
  set k := (infEmb F p (toFuncField d f)).order
  have hcoeff_ne : (infEmb F p (toFuncField d f)).coeff k ≠ 0 := by
    have htop := HahnSeries.order_eq_orderTop_of_ne_zero hne
    exact HahnSeries.coeff_orderTop_ne htop.symm
  apply hcoeff_ne
  rw [infEmb_toFuncField, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun m _ => hord_mon m k hlt'

theorem divHom_nonneg (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : V d F) (hf : f ≠ 0) : 0 ≤ divHom d f hf := by
  intro v
  cases v with
  | inl w =>
    simp only [Finsupp.zero_apply, divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply,
      H_Z_apply_fin, smul_zero, add_zero]
    have ha : toAffFunc d f ≠ 0 := fun h0 => hf (toAffFunc_injective d (by rwa [map_zero]))
    have heq : toFuncFieldUnit d f hf = Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d f))
        (by intro h0; exact ha (affToFuncField_injective F (by rwa [map_zero]))) := by
      ext; rfl
    rw [heq, ordAt_fin_algebraMap w ha]
    exact Nat.cast_nonneg _
  | inr p =>
    simp only [Finsupp.zero_apply, divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply,
      nsmul_eq_mul]
    have := ordAt_inf_toFuncField_ge d f hf p
    change 0 ≤ ordAt (Place.inf p) (toFuncFieldUnit d f hf) + (d : ℤ) * H_Z F (Place.inf p)
    omega

theorem degDiv_divHom (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : V d F) (hf : f ≠ 0) : degDiv (divHom d f hf) = 4 * (d : ℤ) := by
  rw [divHom, map_add, map_nsmul, degDiv_divFuncRaw, zero_add, degDiv_H_Z, nsmul_eq_mul]
  ring

theorem divHom_mulV (d1 d2 : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (u : V d1 F) (v : V d2 F) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : mulV d1 d2 u v ≠ 0) :
    divHom (d1 + d2) (mulV d1 d2 u v) huv = divHom d1 u hu + divHom d2 v hv := by
  have hunit : toFuncFieldUnit (d1 + d2) (mulV d1 d2 u v) huv =
      toFuncFieldUnit d1 u hu * toFuncFieldUnit d2 v hv := by
    ext; exact toFuncField_mulV d1 d2 u v
  rw [divHom, divHom, divHom, hunit, divFuncRaw_mul, add_smul]
  abel

theorem mulV_ne_zero {d1 d2 : ℕ} {F : Type*} [Field F] {u : V d1 F} {v : V d2 F}
    (hu : u ≠ 0) (hv : v ≠ 0) : mulV d1 d2 u v ≠ 0 := by
  intro h0
  have h1 := congrArg (toFuncField (d1 + d2)) h0
  rw [toFuncField_mulV, map_zero] at h1
  rcases mul_eq_zero.mp h1 with hu0 | hv0
  · exact hu (toFuncField_injective d1 (by rwa [map_zero]))
  · exact hv (toFuncField_injective d2 (by rwa [map_zero]))

theorem divHom_smul (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {c : F} (hc : c ≠ 0) {f : V d F} (hf : f ≠ 0) :
    divHom d (c • f) (smul_ne_zero hc hf) = divHom d f hf := by
  have hunit : toFuncFieldUnit d (c • f) (smul_ne_zero hc hf) =
      Units.mk0 (algebraMap F (QfFuncField F) c)
        (by intro h0; exact hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))) *
      toFuncFieldUnit d f hf := by
    ext
    change toFuncField d (c • f) = algebraMap F (QfFuncField F) c * toFuncField d f
    rw [map_smul, Algebra.smul_def]
  rw [divHom, divHom, hunit, divFuncRaw_mul, divFuncRaw_const hc, zero_add]

theorem divHom_add_ge (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {u v : V d F} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) :
    divHom d u hu ⊓ divHom d v hv ≤ divHom d (u + v) huv := by
  intro p
  simp only [Finsupp.inf_apply, divHom, Finsupp.add_apply, divFuncRaw_apply]
  have hsum_ne : (toFuncFieldUnit d u hu : QfFuncField F) + (toFuncFieldUnit d v hv : QfFuncField F) ≠ 0 := by
    change toFuncField d u + toFuncField d v ≠ 0
    rw [← map_add]
    exact (toFuncFieldUnit d (u + v) huv).ne_zero
  have hge := ordAt_add_ge p (toFuncFieldUnit d u hu).ne_zero (toFuncFieldUnit d v hv).ne_zero hsum_ne
  have heq : Units.mk0 ((toFuncFieldUnit d u hu : QfFuncField F) + (toFuncFieldUnit d v hv : QfFuncField F)) hsum_ne =
      toFuncFieldUnit d (u + v) huv := by
    ext; change toFuncField d u + toFuncField d v = toFuncField d (u + v); rw [map_add]
  rw [heq] at hge
  have hmin : min (ordAt p (toFuncFieldUnit d u hu) + (d • H_Z F) p)
      (ordAt p (toFuncFieldUnit d v hv) + (d • H_Z F) p) =
      min (ordAt p (toFuncFieldUnit d u hu)) (ordAt p (toFuncFieldUnit d v hv)) +
        (d • H_Z F) p := min_add_add_right _ _ _
  rw [hmin]
  exact Int.add_le_add_right hge _

/-- Divisor of a ratio `f / g` of two nonzero degree-`d` homogeneous forms (`[divHom f - divHom g] = 0`). -/
noncomputable def divHomRatio (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f g : V d F) (hf : f ≠ 0) (hg : g ≠ 0) : Div0 F :=
  divFunc (toFuncFieldUnit d f hf / toFuncFieldUnit d g hg)

theorem divHomRatio_val (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f g : V d F) (hf : f ≠ 0) (hg : g ≠ 0) :
    (divHomRatio d f g hf hg).val = divHom d f hf - divHom d g hg := by
  change divFuncRaw (toFuncFieldUnit d f hf / toFuncFieldUnit d g hg) = _
  rw [div_eq_mul_inv, divFuncRaw_mul, divFuncRaw_inv, divHom, divHom]
  abel

theorem divHom_sub_mem_Prin (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f g : V d F) (hf : f ≠ 0) (hg : g ≠ 0) :
    mkPic0 (divHom d f hf - divHom d g hg) (by
      rw [map_sub, degDiv_divHom, degDiv_divHom, sub_self]) = 0 := by
  rw [mkPic0_eq_zero_iff]
  refine ⟨toFuncFieldUnit d f hf / toFuncFieldUnit d g hg, ?_⟩
  exact divHomRatio_val d f g hf hg

/-- Evaluation compatibility: `divHom d f hf` has positive multiplicity at `ptPlace P`
iff `evalV d f` vanishes at `P`! -/
theorem divHom_ptPlace_pos_iff (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : V d F) (hf : f ≠ 0) (x y z : F) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0) :
    0 < divHom d f hf (ptPlace (mkPt x y z hne hQ)) ↔ evalV d f x y z = 0 := by
  by_cases hz : z = 0
  · subst hz
    have hxy : x ≠ 0 ∨ y ≠ 0 := by rcases hne with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd rfl h
    -- Helper: `evalV` scales homogeneously!
    have heval_hom : ∀ (t : F) (a b c : F), evalV d f (t * a) (t * b) (t * c) = t ^ d * evalV d f a b c := by
      intro t a b c
      simp only [evalV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hdeg := m.2.1
      calc f m * (t * a) ^ m.1.1 * (t * b) ^ m.1.2.1 * (t * c) ^ m.1.2.2
          = t ^ (m.1.1 + m.1.2.1 + m.1.2.2) * (f m * a ^ m.1.1 * b ^ m.1.2.1 * c ^ m.1.2.2) := by
              rw [pow_add, pow_add]; ring
        _ = t ^ d * (f m * a ^ m.1.1 * b ^ m.1.2.1 * c ^ m.1.2.2) := by rw [hdeg]
    -- Compute the leading coefficient of `infEmb F p (toFuncField d f)` at degree `-d * H_Z(p)`!
    have hlead : ∀ (p : InfPlace) (a b : F),
        (p = .P0 ∧ a = 1 ∧ b = 0) ∨ (p = .P1 ∧ a = 0 ∧ b = 1) ∨ (p = .P2 ∧ a = 1 ∧ b = 1) →
        (infEmb F p (toFuncField d f)).coeff (-((d : ℤ) * H_Z F (Place.inf p))) =
          evalV d f a b 0 := by
      intro p a b hpab
      rw [infEmb_toFuncField, HahnSeries.coeff_sum, evalV]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
      have hdeg := m.2.1
      rcases hpab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · -- P0 = (1, 0, 0)
        rw [H_Z_apply_P0]
        by_cases hm0 : m.1.1 = d
        · have hb0 : m.1.2.1 = 0 := by omega
          have hc0 : m.1.2.2 = 0 := by omega
          have h1 := (infEmb_mon_order_P0 F m.1.1 m.1.2.1).2
          rw [hm0, hb0] at h1
          simp only [Nat.cast_zero, add_zero] at h1
          rw [hm0, hb0, hc0, show -((d : ℤ) * 2) = -(2 * (d : ℤ)) by ring, h1]
          simp
        · have hord := (infEmb_mon_order_P0 F m.1.1 m.1.2.1).1
          have hlt : -((d : ℤ) * 2) < -(2 * (m.1.1 : ℤ) + (m.1.2.1 : ℤ)) := by omega
          rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hord]), mul_zero]
          have hbc : m.1.2.1 ≠ 0 ∨ m.1.2.2 ≠ 0 := by omega
          rcases hbc with h | h <;> simp [zero_pow, h]
      · -- P1 = (0, 1, 0)
        rw [H_Z_apply_P1, mul_one]
        by_cases hmb : m.1.2.1 = d
        · have ha0 : m.1.1 = 0 := by omega
          have hc0 : m.1.2.2 = 0 := by omega
          rw [ha0, hmb, hc0, pow_zero, one_mul, laurentTInv_pow, HahnSeries.coeff_single_same]
          simp
        · have hne_a : infAlpha F .P1 ≠ 0 := by
            intro h; have := infAlpha_order_P1 F; rw [h, HahnSeries.order_zero] at this; omega
          have hne_t : laurentTInv F ≠ 0 := by
            intro h; exact (one_ne_zero : (1 : F) ≠ 0) (by
              simpa [laurentTInv] using congrArg (fun s : LaurentSeries F => s.coeff (-1)) h)
          have hpow_ord : ∀ (s : LaurentSeries F) (n : ℕ), s ≠ 0 → (s ^ n).order = n * s.order := by
            intro s n hs; induction n with
            | zero => simp
            | succ k ih => rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hs) hs, ih]; push_cast; ring
          have hord : ((infAlpha F .P1) ^ m.1.1 * (laurentTInv F) ^ m.1.2.1).order =
              (m.1.1 : ℤ) - (m.1.2.1 : ℤ) := by
            rw [HahnSeries.order_mul (pow_ne_zero _ hne_a) (pow_ne_zero _ hne_t),
              hpow_ord _ _ hne_a, hpow_ord _ _ hne_t, infAlpha_order_P1, laurentTInv,
              HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : F)) one_ne_zero]
            ring
          have hlt : -(d : ℤ) < (m.1.1 : ℤ) - (m.1.2.1 : ℤ) := by omega
          rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hord]), mul_zero]
          have hac : m.1.1 ≠ 0 ∨ m.1.2.2 ≠ 0 := by omega
          rcases hac with h | h <;> simp [zero_pow, h]
      · -- P2 = (1, 1, 0)
        rw [H_Z_apply_P2, mul_one]
        by_cases hmc : m.1.2.2 = 0
        · have hprod : (infAlpha F .P2) ^ m.1.1 * (laurentTInv F) ^ m.1.2.1 =
              HahnSeries.single (-(d : ℤ)) (1 : F) * (1 + psIntToLaurent F w2Z) ^ m.1.1 := by
            rw [infAlpha, mul_pow, mul_right_comm, ← pow_add, laurentTInv_pow]
            have hidx : -((m.1.1 + m.1.2.1 : ℕ) : ℤ) = -(d : ℤ) := by omega
            rw [hidx]
          have hc0 : ((1 + psIntToLaurent F w2Z) ^ m.1.1).coeff 0 = 1 := by
            have h1w : (1 + psIntToLaurent F w2Z) ^ m.1.1 =
                HahnSeries.ofPowerSeries ℤ F ((PowerSeries.map (Int.castRingHom F)) ((1 + w2Z) ^ m.1.1)) := by
              simp [psIntToLaurent]
            rw [h1w]
            change ((HahnSeries.ofPowerSeries ℤ F) _).coeff (0 : ℕ) = 1
            rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map,
              PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add, map_one,
              ← PowerSeries.coeff_zero_eq_constantCoeff, w2Z_coeff_zero, add_zero, one_pow, map_one]
          rw [hprod, HahnSeries.coeff_single_mul, sub_self, one_mul, hc0, hmc]
          simp
        · have hne_a : infAlpha F .P2 ≠ 0 := by
            intro h; have := infAlpha_order_P2 F; rw [h, HahnSeries.order_zero] at this; omega
          have hne_t : laurentTInv F ≠ 0 := by
            intro h; exact (one_ne_zero : (1 : F) ≠ 0) (by
              simpa [laurentTInv] using congrArg (fun s : LaurentSeries F => s.coeff (-1)) h)
          have hpow_ord : ∀ (s : LaurentSeries F) (n : ℕ), s ≠ 0 → (s ^ n).order = n * s.order := by
            intro s n hs; induction n with
            | zero => simp
            | succ k ih => rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hs) hs, ih]; push_cast; ring
          have hord : ((infAlpha F .P2) ^ m.1.1 * (laurentTInv F) ^ m.1.2.1).order =
              -((m.1.1 : ℤ) + (m.1.2.1 : ℤ)) := by
            rw [HahnSeries.order_mul (pow_ne_zero _ hne_a) (pow_ne_zero _ hne_t),
              hpow_ord _ _ hne_a, hpow_ord _ _ hne_t, infAlpha_order_P2, laurentTInv,
              HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : F)) one_ne_zero]
            ring
          have hlt : -(d : ℤ) < -((m.1.1 : ℤ) + (m.1.2.1 : ℤ)) := by omega
          rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hord]), mul_zero]
          simp [zero_pow, hmc]
    have hiff_inf : ∀ (p : InfPlace) (a b : F),
        ((p = .P0 ∧ a = 1 ∧ b = 0) ∨ (p = .P1 ∧ a = 0 ∧ b = 1) ∨ (p = .P2 ∧ a = 1 ∧ b = 1)) →
        (0 < divHom d f hf (Place.inf p) ↔ evalV d f a b 0 = 0) := by
      intro p a b hpab
      have hge := ordAt_inf_toFuncField_ge d f hf p
      rw [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul,
        ← hlead p a b hpab]
      have hne_s : infEmb F p (toFuncField d f) ≠ 0 := fun h0 =>
        (toFuncFieldUnit d f hf).ne_zero (infEmb_injective F p (by rwa [map_zero]))
      constructor
      · intro hpos
        exact HahnSeries.coeff_eq_zero_of_lt_order (by
          change -((d : ℤ) * H_Z F (Place.inf p)) < ordAt (Place.inf p) (toFuncFieldUnit d f hf)
          omega)
      · intro h0
        by_contra hle
        have heq : (infEmb F p (toFuncField d f)).order = -((d : ℤ) * H_Z F (Place.inf p)) := by
          change ordAt (Place.inf p) (toFuncFieldUnit d f hf) = _; omega
        have htop := HahnSeries.order_eq_orderTop_of_ne_zero hne_s
        rw [heq] at htop
        exact HahnSeries.coeff_orderTop_ne htop.symm h0
    rcases (qfPoly_z_eq_zero_iff hxy).mp hQ with ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩
    · have hpt : mkPt x y 0 hne hQ = P0_pt F :=
        mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩
      rw [hpt, ptPlace_P0, hiff_inf .P0 1 0 (Or.inl ⟨rfl, rfl, rfl⟩)]
      have : evalV d f x y 0 = t ^ d * evalV d f 1 0 0 := by
        calc evalV d f x y 0 = evalV d f (t * 1) (t * 0) (t * 0) := by rw [hx, hy, mul_zero]
          _ = t ^ d * evalV d f 1 0 0 := heval_hom t 1 0 0
      rw [this]; exact (mul_eq_zero.trans (by simp [pow_ne_zero d ht])).symm
    · have hpt : mkPt x y 0 hne hQ = P1_pt F :=
        mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩
      rw [hpt, ptPlace_P1, hiff_inf .P1 0 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))]
      have : evalV d f x y 0 = t ^ d * evalV d f 0 1 0 := by
        calc evalV d f x y 0 = evalV d f (t * 0) (t * 1) (t * 0) := by rw [hx, hy, mul_zero]
          _ = t ^ d * evalV d f 0 1 0 := heval_hom t 0 1 0
      rw [this]; exact (mul_eq_zero.trans (by simp [pow_ne_zero d ht])).symm
    · have hpt : mkPt x y 0 hne hQ = P2_pt F :=
        mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by ring⟩
      rw [hpt, ptPlace_P2, hiff_inf .P2 1 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))]
      have : evalV d f x y 0 = t ^ d * evalV d f 1 1 0 := by
        calc evalV d f x y 0 = evalV d f (t * 1) (t * 1) (t * 0) := by rw [hx, hy, mul_zero]
          _ = t ^ d * evalV d f 1 1 0 := heval_hom t 1 1 0
      rw [this]; exact (mul_eq_zero.trans (by simp [pow_ne_zero d ht])).symm
  · -- Affine point `z ≠ 0`
    let a := z⁻¹ * x
    let b := z⁻¹ * y
    have hQ1 : qfPoly a b 1 = 0 := by
      have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
      rw [← h1, qfPoly_homog, hQ, mul_zero]
    have hpt : mkPt x y z hne hQ = mkAffPt a b hQ1 :=
      mkPt_eq_iff.mpr ⟨z, hz, (mul_inv_cancel_left₀ hz x).symm, (mul_inv_cancel_left₀ hz y).symm, by ring⟩
    rw [hpt, ptPlace_mkAffPt]
    let w := affPtSpectrum a b hQ1
    have ha_ne : toAffFunc d f ≠ 0 := fun h0 => hf (toAffFunc_injective d (by rwa [map_zero]))
    have heq_u : toFuncFieldUnit d f hf =
        Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d f))
          (by intro h0; exact ha_ne (affToFuncField_injective F (by rwa [map_zero]))) := by
      ext; rfl
    rw [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, H_Z_apply_fin,
      smul_zero, add_zero, heq_u, ordAt_fin_algebraMap w ha_ne]
    have heval_hom : evalV d f x y z = z ^ d * evalV d f a b 1 := by
      have hx : x = z * a := (mul_inv_cancel_left₀ hz x).symm
      have hy : y = z * b := (mul_inv_cancel_left₀ hz y).symm
      calc evalV d f x y z = evalV d f (z * a) (z * b) (z * 1) := by rw [hx, hy, mul_one]
        _ = z ^ d * evalV d f a b 1 := by
            simp only [evalV, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hdeg := m.2.1
            calc f m * (z * a) ^ m.1.1 * (z * b) ^ m.1.2.1 * (z * 1) ^ m.1.2.2
                = z ^ (m.1.1 + m.1.2.1 + m.1.2.2) * (f m * a ^ m.1.1 * b ^ m.1.2.1 * 1 ^ m.1.2.2) := by
                    rw [pow_add, pow_add]; ring
              _ = z ^ d * (f m * a ^ m.1.1 * b ^ m.1.2.1 * 1 ^ m.1.2.2) := by rw [hdeg]
    rw [heval_hom, mul_eq_zero, or_iff_right (pow_ne_zero d hz), ← evAffPt_toAffFunc d f a b hQ1]
    have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({toAffFunc d f} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha_ne)
    rw [Nat.cast_pos, pos_iff_ne_zero, ne_eq, multiplicity_eq_zero hfin, not_not,
      Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    rfl

/-! ### Riemann-Roch Space `rrSpace D`, `homSpace d E`, Projective Normality & Khuri-Makdisi -/

/-- The Riemann-Roch vector space `L(D) = { f ∈ F(Q_f) | f = 0 ∨ div(f) + D ≥ 0 }`. -/
noncomputable def rrSpace {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (D : Div F) : Submodule F (QfFuncField F) :=
  { carrier := { f : QfFuncField F | ∀ hf : f ≠ 0, ∀ v : Place F, -D v ≤ ordAt v (Units.mk0 f hf) }
    zero_mem' := fun hf => absurd rfl hf, add_mem' := by
      intro f g hf hg hfg v
      by_cases hf0 : f = 0
      · subst hf0; simpa using hg (by simpa using hfg) v
      · by_cases hg0 : g = 0
        · subst hg0; simpa using hf (by simpa using hfg) v
        · exact le_trans (le_min (hf hf0 v) (hg hg0 v)) (ordAt_add_ge v hf0 hg0 hfg)
    smul_mem' := by
      intro c f hf hcf v
      have hc : c ≠ 0 := by rintro rfl; exact hcf (zero_smul F f)
      have hf0 : f ≠ 0 := by rintro rfl; exact hcf (smul_zero c)
      have heq : Units.mk0 (c • f) hcf =
          Units.mk0 (algebraMap F (QfFuncField F) c)
            (by intro h0; exact hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))) *
          Units.mk0 f hf0 := by
        ext; simp [Algebra.smul_def]
      rw [heq, ordAt_mul, ordAt_const v hc, zero_add]
      exact hf hf0 v }

theorem mem_rrSpace_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {D : Div F}
    {f : QfFuncField F} :
    f ∈ rrSpace D ↔ ∀ hf : f ≠ 0, ∀ v : Place F, -D v ≤ ordAt v (Units.mk0 f hf) := Iff.rfl

/-- Subspace `homSpace d E = { f ∈ V d F | f = 0 ∨ E ≤ divHom d f }` of `V d F`. -/
noncomputable def homSpace (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (E : Div F) : Submodule F (V d F) :=
  { carrier := { f : V d F | ∀ hf : f ≠ 0, E ≤ divHom d f hf }
    zero_mem' := fun hf => absurd rfl hf, add_mem' := by
      intro u v hu hv huv
      by_cases hu0 : u = 0
      · subst hu0; simpa using hv (by simpa using huv)
      · by_cases hv0 : v = 0
        · subst hv0; simpa using hu (by simpa using huv)
        · exact le_trans (le_inf (hu hu0) (hv hv0)) (divHom_add_ge d hu0 hv0 huv)
    smul_mem' := by
      intro c f hf hcf
      have hc : c ≠ 0 := by rintro rfl; exact hcf (zero_smul F f)
      have hf0 : f ≠ 0 := by rintro rfl; exact hcf (smul_zero c)
      rw [divHom_smul d hc hf0]
      exact hf hf0 }

theorem mem_homSpace_iff {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Div F} {f : V d F} :
    f ∈ homSpace d E ↔ ∀ hf : f ≠ 0, E ≤ divHom d f hf := Iff.rfl

private lemma laurent_sub_order_eq {F : Type*} [Field F] {s1 s2 : LaurentSeries F}
    (hs1 : s1 ≠ 0) (_hs2 : s2 ≠ 0) (hlt : s1.order < s2.order) :
    (s1 - s2).order = s1.order := by
  have _ : s1 - s2 ≠ 0 := by
    intro h0
    have heq : s1 = s2 := sub_eq_zero.mp h0
    rw [heq] at hlt; exact lt_irrefl _ hlt
  refine laurent_order_eq ?_ ?_
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order hlt, sub_zero]
    exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hs1).symm
  · intro j hj
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order hj,
      HahnSeries.coeff_eq_zero_of_lt_order (lt_trans hj hlt), sub_zero]

private lemma laurent_order_div {F : Type*} [Field F] {s1 s2 : LaurentSeries F}
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    (s1 / s2).order = s1.order - s2.order := by
  have hmul : (s1 / s2) * s2 = s1 := div_mul_cancel₀ s1 hs2
  have hdiv_ne : s1 / s2 ≠ 0 := div_ne_zero hs1 hs2
  have ho := congrArg HahnSeries.order hmul
  rw [HahnSeries.order_mul hdiv_ne hs2] at ho
  omega

/-- **Projective Normality of `Q_f`**: for EVERY `d : ℕ`, `toFuncField d` maps `V d F`
isomorphically onto `rrSpace (d • H_Z F)`! -/
theorem toFuncField_mem_rrSpace (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : V d F) :
    toFuncField d v ∈ rrSpace (d • H_Z F) := by
  intro hv p
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (map_zero _)
  have hge := divHom_nonneg d v hv0 p
  simp only [Finsupp.zero_apply, divHom, Finsupp.add_apply, divFuncRaw_apply] at hge
  have heq : Units.mk0 (toFuncField d v) hv = toFuncFieldUnit d v hv0 := by ext; rfl
  rw [heq]
  omega

theorem toFuncField_surj_rrSpace (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {r : QfFuncField F} (hr : r ∈ rrSpace (d • H_Z F)) :
    ∃ v : V d F, toFuncField d v = r := by
  -- Step 1: peel off `X^a Y^{d-a}` for `a = d, d-1, ..., 3` so `ord_{P0}(r') ≥ -d - 2`!
  have hpeel : ∀ k : ℕ, ∀ r0 : QfFuncField F,
      r0 ∈ rrSpace (d • H_Z F) →
      (∀ hr0 : r0 ≠ 0, -((d : ℤ) + (k : ℤ)) ≤ ordAt (Place.inf .P0) (Units.mk0 r0 hr0)) →
      ∃ v1 : V d F,
        let r' := r0 - toFuncField d v1
        r' ∈ rrSpace (d • H_Z F) ∧
        (∀ hr' : r' ≠ 0, -((d : ℤ) + 2) ≤ ordAt (Place.inf .P0) (Units.mk0 r' hr')) := by
    intro k
    induction k with
    | zero =>
      intro r0 hr0 hord
      refine ⟨0, by simp only [map_zero, sub_zero]; exact hr0, fun hr' => by
        have := hord (by simpa using hr')
        have h1 : Units.mk0 (r0 - toFuncField d 0) hr' = Units.mk0 r0 (by simpa using hr') := by
          ext; simp
        rw [h1]; omega⟩
    | succ m ih =>
      intro r0 hr0 hord
      by_cases hm2 : m + 1 ≤ 2
      · refine ⟨0, by simp only [map_zero, sub_zero]; exact hr0, fun hr' => by
          have := hord (by simpa using hr')
          have h1 : Units.mk0 (r0 - toFuncField d 0) hr' = Units.mk0 r0 (by simpa using hr') := by
            ext; simp
          rw [h1]; omega⟩
      · by_cases hmd : m + 1 ≤ d
        · -- Subtract `c * X^{m+1} * Y^{d-(m+1)}` (which is in `ReducedMon d` since `c = 0`)!
          let c : F := (infEmb F .P0 r0).coeff (-((d : ℤ) + (m + 1 : ℤ)))
          let mon : ReducedMon d := ⟨(m + 1, d - (m + 1), 0), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
          let u : V d F := Pi.single mon c
          let r1 : QfFuncField F := r0 - toFuncField d u
          have hu_val : infEmb F .P0 (toFuncField d u) =
              HahnSeries.C c * ((infAlpha F .P0) ^ (m + 1) * (laurentTInv F) ^ (d - (m + 1))) := by
            rw [infEmb_toFuncField, Finset.sum_eq_single mon]
            · simp [u, mon]
            · intro t _ htm; simp [u, Pi.single_eq_of_ne htm]
            · intro h; exact absurd (Finset.mem_univ mon) h
          have hr1_mem : r1 ∈ rrSpace (d • H_Z F) :=
            Submodule.sub_mem _ hr0 (toFuncField_mem_rrSpace d u)
          have hr1_ord : ∀ hr1 : r1 ≠ 0,
              -((d : ℤ) + (m : ℤ)) ≤ ordAt (Place.inf .P0) (Units.mk0 r1 hr1) := by
            intro hr1
            have hr1_ge : -((d : ℤ) + (m + 1 : ℤ)) ≤ ordAt (Place.inf .P0) (Units.mk0 r1 hr1) := by
              by_cases hr00 : r0 = 0
              · exfalso
                apply hr1
                have hc0 : c = 0 := by simp [c, hr00]
                simp [r1, hr00, u, hc0]
              · by_cases hu0 : toFuncField d u = 0
                · have : r1 = r0 := by simp [r1, hu0]
                  have heq : Units.mk0 r1 hr1 = Units.mk0 r0 hr00 := by ext; exact this
                  rw [heq]; exact hord hr00
                · have hne_neg : -toFuncField d u ≠ 0 := neg_ne_zero.mpr hu0
                  have hge_u : -((d : ℤ) + (m + 1 : ℤ)) ≤
                      ordAt (Place.inf .P0) (Units.mk0 (-toFuncField d u) hne_neg) := by
                    have hneg_eq : Units.mk0 (-toFuncField d u) hne_neg =
                        -(Units.mk0 (toFuncField d u) hu0) := by ext; rfl
                    rw [hneg_eq, ordAt_neg]
                    have hc0 : c ≠ 0 := fun h => hu0 (by simp [u, h])
                    change -((d : ℤ) + (m + 1 : ℤ)) ≤ (infEmb F .P0 (toFuncField d u)).order
                    rw [hu_val]
                    have hneC : HahnSeries.C c ≠ 0 := fun h =>
                      hc0 (by simpa using congrArg (fun s : LaurentSeries F => s.coeff 0) h)
                    have hneM : (infAlpha F .P0) ^ (m + 1) * (laurentTInv F) ^ (d - (m + 1)) ≠ 0 := by
                      intro h
                      have := (infEmb_mon_order_P0 F (m + 1) (d - (m + 1))).2
                      rw [h, HahnSeries.coeff_zero] at this
                      exact one_ne_zero this.symm
                    rw [HahnSeries.order_mul hneC hneM, HahnSeries.C_apply,
                      HahnSeries.order_single (a := (0 : ℤ)) hc0, zero_add,
                      (infEmb_mon_order_P0 F (m + 1) (d - (m + 1))).1]
                    omega
                  have heq_sub : Units.mk0 r1 hr1 = Units.mk0 (r0 + (-toFuncField d u))
                      (by rwa [← sub_eq_add_neg]) := by ext; simp [r1, sub_eq_add_neg]
                  rw [heq_sub]
                  exact le_trans (le_min (hord hr00) hge_u) (ordAt_add_ge _ hr00 hne_neg _)
            -- And the coefficient of `r1` at `-(d + m + 1)` is ZERO!
            have hc_zero : (infEmb F .P0 r1).coeff (-((d : ℤ) + (m + 1 : ℤ))) = 0 := by
              rw [show r1 = r0 - toFuncField d u from rfl, map_sub, HahnSeries.coeff_sub,
                hu_val, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
              have hidx : -((d : ℤ) + (m + 1 : ℤ)) =
                  -(2 * ((m + 1 : ℕ) : ℤ) + ((d - (m + 1) : ℕ) : ℤ)) := by omega
              rw [hidx, (infEmb_mon_order_P0 F (m + 1) (d - (m + 1))).2, mul_one, ← hidx, sub_self]
            by_contra hlt
            have heq : (infEmb F .P0 r1).order = -((d : ℤ) + (m + 1 : ℤ)) := by
              change ordAt (Place.inf .P0) (Units.mk0 r1 hr1) = _; omega
            have hne_s : infEmb F .P0 r1 ≠ 0 := fun h => hr1 (infEmb_injective F .P0 (by rwa [map_zero]))
            have htop := HahnSeries.order_eq_orderTop_of_ne_zero hne_s
            rw [heq] at htop
            exact HahnSeries.coeff_orderTop_ne htop.symm hc_zero
          obtain ⟨v1, hv1_mem, hv1_ord⟩ := ih r1 hr1_mem hr1_ord
          have hsub_eq : r0 - toFuncField d (u + v1) = r1 - toFuncField d v1 := by
            rw [map_add]; simp only [r1]; ring
          refine ⟨u + v1, ?_, ?_⟩
          · rwa [hsub_eq]
          · intro hr'
            have hr1' : r1 - toFuncField d v1 ≠ 0 := by rwa [← hsub_eq]
            have hu_eq : Units.mk0 (r0 - toFuncField d (u + v1)) hr' =
                Units.mk0 (r1 - toFuncField d v1) hr1' := by ext; exact hsub_eq
            rw [hu_eq]
            exact hv1_ord hr1'
        · refine ih r0 hr0 fun hr0_ne => ?_
          have hP0 := hr0 hr0_ne (Place.inf .P0)
          simp only [Finsupp.smul_apply, H_Z_apply_P0, nsmul_eq_mul] at hP0
          omega
  obtain ⟨v1, hr'_mem, hr'_P0⟩ := hpeel d r hr (fun hr0 => by
    have hP0 := hr hr0 (Place.inf .P0)
    simp only [Finsupp.smul_apply, H_Z_apply_P0, nsmul_eq_mul] at hP0
    omega)
  set r' : QfFuncField F := r - toFuncField d v1
  -- Step 2: `r'` is integral in `QfAffRing F` via `mem_integers_of_valuation_le_one`!
  have hr'_aff : r' ∈ (algebraMap (QfAffRing F) (QfFuncField F)).range := by
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (QfFuncField F) r' ?_
    intro w
    by_cases hr'0 : r' = 0
    · rw [hr'0]; simp
    · have hw := hr'_mem hr'0 (Place.fin w)
      simp only [Finsupp.smul_apply, H_Z_apply_fin, smul_zero, neg_zero] at hw
      change 0 ≤ -(w.valuation (QfFuncField F) r').log at hw
      have hv_ne : w.valuation (QfFuncField F) r' ≠ 0 := (Valuation.ne_zero_iff _).mpr hr'0
      rw [← WithZero.exp_log hv_ne, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
  obtain ⟨a', ha'⟩ := hr'_aff
  -- Step 3: decompose `a' = p0(Y) + p1(Y) * affX + p2(Y) * affX^2` via `AdjoinRoot.powerBasis'`!
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  let p0 : Polynomial F := pbA.basis.repr a' ⟨0, by omega⟩
  let p1 : Polynomial F := pbA.basis.repr a' ⟨1, by omega⟩
  let p2 : Polynomial F := pbA.basis.repr a' ⟨2, by omega⟩
  have ha'_eq : a' = AdjoinRoot.of (qfPolyY F) p0
      + AdjoinRoot.of (qfPolyY F) p1 * affX F
      + AdjoinRoot.of (qfPolyY F) p2 * (affX F) ^ 2 := by
    have hsum := (pbA.basis.sum_repr a').symm
    have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr a' i • pbA.basis i) =
        ∑ i : Fin 3, pbA.basis.repr a' ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
      Finset.sum_equiv (finCongr hdimA) (fun _ => by simp) (fun i _ => by rfl)
    rw [h3, Fin.sum_univ_three] at hsum
    have hgen : pbA.gen = affX F := AdjoinRoot.powerBasis'_gen (qfPolyY_monic F)
    simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
  -- Embed `r'` into `LaurentSeries F` at `P0, P1, P2`!
  let α0 := infAlpha F .P0
  let α1 := infAlpha F .P1
  let α2 := infAlpha F .P2
  let s0 := polyToLaurentInfty F p0
  let s1 := polyToLaurentInfty F p1
  let s2 := polyToLaurentInfty F p2
  let r0L := infEmb F .P0 r'
  let r1L := infEmb F .P1 r'
  let r2L := infEmb F .P2 r'
  have hL : ∀ (p : InfPlace), infEmb F p r' = s0 + s1 * infAlpha F p + s2 * (infAlpha F p) ^ 2 := by
    intro p
    rw [← ha', ha'_eq, map_add, map_add, map_mul, map_mul, map_pow, map_add, map_add,
      map_mul, map_mul, map_pow, infEmb_affX]
    have hof : ∀ q : Polynomial F,
        infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q)) =
          polyToLaurentInfty F q := fun q => by
      change infEmb F p (affToFuncField F (AdjoinRoot.of (qfPolyY F) q)) = _
      rw [affToFuncField_of, infEmb_of, ratFuncToLaurent_algebraMap]
    rw [hof p0, hof p1, hof p2]
  have hα0_ne : α0 ≠ 0 := by
    intro h; have := infAlpha_order_P0 F; rw [show infAlpha F .P0 = 0 from h, HahnSeries.order_zero] at this; omega
  have hα1_ne : α1 ≠ 0 := by
    intro h; have := infAlpha_order_P1 F; rw [show infAlpha F .P1 = 0 from h, HahnSeries.order_zero] at this; omega
  have hα2_ne : α2 ≠ 0 := by
    intro h; have := infAlpha_order_P2 F; rw [show infAlpha F .P2 = 0 from h, HahnSeries.order_zero] at this; omega
  have hα01_ord : (α0 - α1).order = -2 := by
    rw [laurent_sub_order_eq hα0_ne hα1_ne (by simp [α0, α1, infAlpha_order_P0, infAlpha_order_P1]),
      infAlpha_order_P0]
  have hα02_ord : (α0 - α2).order = -2 := by
    rw [laurent_sub_order_eq hα0_ne hα2_ne (by simp [α0, α2, infAlpha_order_P0, infAlpha_order_P2]),
      infAlpha_order_P0]
  have hα21_ord : (α2 - α1).order = -1 := by
    rw [laurent_sub_order_eq hα2_ne hα1_ne (by simp [α2, α1, infAlpha_order_P2, infAlpha_order_P1]),
      infAlpha_order_P2]
  have hα01_ne : α0 - α1 ≠ 0 := sub_ne_zero.mpr fun h => by
    have := infAlpha_injective F h; cases this
  have hα02_ne : α0 - α2 ≠ 0 := sub_ne_zero.mpr fun h => by
    have := infAlpha_injective F h; cases this
  have hα21_ne : α2 - α1 ≠ 0 := sub_ne_zero.mpr fun h => by
    have := infAlpha_injective F h; cases this
  have hord_r0 : ∀ h : r0L ≠ 0, -((d : ℤ) + 2) ≤ r0L.order := fun h => by
    have hr'0 : r' ≠ 0 := fun h0 => h (by simp [r0L, h0])
    exact hr'_P0 hr'0
  have hord_r1 : ∀ h : r1L ≠ 0, -(d : ℤ) ≤ r1L.order := fun h => by
    have hr'0 : r' ≠ 0 := fun h0 => h (by simp [r1L, h0])
    have := hr'_mem hr'0 (Place.inf .P1)
    simp only [Finsupp.smul_apply, H_Z_apply_P1, nsmul_eq_mul, mul_one] at this
    exact this
  have hord_r2 : ∀ h : r2L ≠ 0, -(d : ℤ) ≤ r2L.order := fun h => by
    have hr'0 : r' ≠ 0 := fun h0 => h (by simp [r2L, h0])
    have := hr'_mem hr'0 (Place.inf .P2)
    simp only [Finsupp.smul_apply, H_Z_apply_P2, nsmul_eq_mul, mul_one] at this
    exact this
  have hord_sum3 : ∀ {x y z : LaurentSeries F} {m : ℤ},
      (x ≠ 0 → m ≤ x.order) → (y ≠ 0 → m ≤ y.order) → (z ≠ 0 → m ≤ z.order) →
      x + y + z ≠ 0 → m ≤ (x + y + z).order := by
    intro x y z m hx hy hz hne
    have hxy : x + y ≠ 0 → m ≤ (x + y).order := fun hxy0 => by
      by_cases hx0 : x = 0
      · subst hx0; simpa using hy (by simpa using hxy0)
      · by_cases hy0 : y = 0
        · subst hy0; simpa using hx (by simpa using hxy0)
        · exact le_trans (le_min (hx hx0) (hy hy0)) (HahnSeries.min_order_le_order_add hxy0)
    by_cases hxy0 : x + y = 0
    · rw [hxy0, zero_add] at hne ⊢; exact hz hne
    · by_cases hz0 : z = 0
      · subst hz0; simpa using hxy hxy0
      · exact le_trans (le_min (hxy hxy0) (hz hz0)) (HahnSeries.min_order_le_order_add hne)
  -- Bound `p2`: Lagrange interpolation `s2 = r0L/((α0-α1)(α0-α2)) + r1L/((α1-α0)(α1-α2)) + r2L/((α2-α0)(α2-α1))`!
  have hs2_eq : s2 = r0L / ((α0 - α1) * (α0 - α2))
      + r1L / ((α1 - α0) * (α1 - α2))
      + r2L / ((α2 - α0) * (α2 - α1)) := by
    have h10 : α1 - α0 ≠ 0 := neg_ne_zero.mpr hα01_ne |> fun h => by rwa [neg_sub] at h
    have h20 : α2 - α0 ≠ 0 := neg_ne_zero.mpr hα02_ne |> fun h => by rwa [neg_sub] at h
    have h12 : α1 - α2 ≠ 0 := neg_ne_zero.mpr hα21_ne |> fun h => by rwa [neg_sub] at h
    have hr0' : r0L = s0 + s1 * α0 + s2 * α0 ^ 2 := hL .P0
    have hr1' : r1L = s0 + s1 * α1 + s2 * α1 ^ 2 := hL .P1
    have hr2' : r2L = s0 + s1 * α2 + s2 * α2 ^ 2 := hL .P2
    rw [hr0', hr1', hr2']
    field_simp [hα01_ne, hα02_ne, hα21_ne, h10, h20, h12]
    ring
  have hp2_bound : p2 ≠ 0 → 2 ≤ d ∧ p2.natDegree ≤ d - 2 := by
    intro hp2
    have hs2_ne : s2 ≠ 0 := fun h => hp2 (polyToLaurentInfty_injective F (by rwa [map_zero]))
    have hs2_ord : 2 - (d : ℤ) ≤ s2.order := by
      rw [hs2_eq]
      refine hord_sum3 ?_ ?_ ?_ (by rwa [← hs2_eq])
      · intro h0
        have hr0_ne : r0L ≠ 0 := fun h => h0 (by simp [h])
        rw [laurent_order_div hr0_ne (mul_ne_zero hα01_ne hα02_ne),
          HahnSeries.order_mul hα01_ne hα02_ne, hα01_ord, hα02_ord]
        have := hord_r0 hr0_ne; omega
      · intro h1
        have hr1_ne : r1L ≠ 0 := fun h => h1 (by simp [h])
        have h10 : α1 - α0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hα01_ne
        have h12 : α1 - α2 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hα21_ne
        rw [laurent_order_div hr1_ne (mul_ne_zero h10 h12),
          HahnSeries.order_mul h10 h12,
          show (α1 - α0).order = -2 by rw [← neg_sub, HahnSeries.order_neg, hα01_ord],
          show (α1 - α2).order = -1 by rw [← neg_sub, HahnSeries.order_neg, hα21_ord]]
        have := hord_r1 hr1_ne; omega
      · intro h2
        have hr2_ne : r2L ≠ 0 := fun h => h2 (by simp [h])
        have h20 : α2 - α0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hα02_ne
        rw [laurent_order_div hr2_ne (mul_ne_zero h20 hα21_ne),
          HahnSeries.order_mul h20 hα21_ne,
          show (α2 - α0).order = -2 by rw [← neg_sub, HahnSeries.order_neg, hα02_ord],
          hα21_ord]
        have := hord_r2 hr2_ne; omega
    rw [polyToLaurentInfty_order F hp2] at hs2_ord
    omega
  -- Bound `p1`: `s1 = ((r2L - s2 * α2^2) - (r1L - s2 * α1^2)) / (α2 - α1)`!
  have hs1_eq : s1 = (r2L - r1L - s2 * (α2 ^ 2 - α1 ^ 2)) / (α2 - α1) := by
    have hr1' : r1L = s0 + s1 * α1 + s2 * α1 ^ 2 := hL .P1
    have hr2' : r2L = s0 + s1 * α2 + s2 * α2 ^ 2 := hL .P2
    rw [hr1', hr2']
    field_simp [hα21_ne]
    ring
  have hp1_bound : p1 ≠ 0 → 1 ≤ d ∧ p1.natDegree ≤ d - 1 := by
    intro hp1
    have hs1_ne : s1 ≠ 0 := fun h => hp1 (polyToLaurentInfty_injective F (by rwa [map_zero]))
    have hs1_ord : 1 - (d : ℤ) ≤ s1.order := by
      have hnum_ne : r2L - r1L - s2 * (α2 ^ 2 - α1 ^ 2) ≠ 0 := fun h =>
        hs1_ne (by rw [hs1_eq, h, zero_div])
      have hnum_ord : -(d : ℤ) ≤ (r2L - r1L - s2 * (α2 ^ 2 - α1 ^ 2)).order := by
        have heq : r2L - r1L - s2 * (α2 ^ 2 - α1 ^ 2) =
            r2L + (-r1L) + (-(s2 * (α2 ^ 2 - α1 ^ 2))) := by ring
        rw [heq]
        refine hord_sum3 hord_r2 (fun h => by
          rw [HahnSeries.order_neg]; exact hord_r1 (neg_ne_zero.mp h)) ?_ (by rwa [← heq])
        intro h3
        rw [HahnSeries.order_neg]
        have h3' : s2 * (α2 ^ 2 - α1 ^ 2) ≠ 0 := neg_ne_zero.mp h3
        have hs2_ne : s2 ≠ 0 := left_ne_zero_of_mul h3'
        have hp2_ne : p2 ≠ 0 := fun h => hs2_ne (by simp [s2, h])
        have hα21sq : (α2 ^ 2 - α1 ^ 2).order = -2 := by
          have h2sq : (α2 ^ 2).order = -2 := by
            rw [sq, HahnSeries.order_mul hα2_ne hα2_ne, infAlpha_order_P2]; ring
          have h1sq : (α1 ^ 2).order = 2 := by
            rw [sq, HahnSeries.order_mul hα1_ne hα1_ne, infAlpha_order_P1]; ring
          rw [laurent_sub_order_eq (pow_ne_zero 2 hα2_ne) (pow_ne_zero 2 hα1_ne) (by omega), h2sq]
        rw [HahnSeries.order_mul hs2_ne (right_ne_zero_of_mul h3'),
          polyToLaurentInfty_order F hp2_ne, hα21sq]
        have := hp2_bound hp2_ne; omega
      rw [hs1_eq, laurent_order_div hnum_ne hα21_ne, hα21_ord]
      omega
    rw [polyToLaurentInfty_order F hp1] at hs1_ord
    omega
  -- Bound `p0`: `s0 = r1L - s1 * α1 - s2 * α1^2`!
  have hs0_eq : s0 = r1L + (-(s1 * α1)) + (-(s2 * α1 ^ 2)) := by
    have hr1' : r1L = s0 + s1 * α1 + s2 * α1 ^ 2 := hL .P1
    linear_combination -hr1'
  have hp0_bound : p0 ≠ 0 → p0.natDegree ≤ d := by
    intro hp0
    have hs0_ne : s0 ≠ 0 := fun h => hp0 (polyToLaurentInfty_injective F (by rwa [map_zero]))
    have hs0_ord : -(d : ℤ) ≤ s0.order := by
      rw [hs0_eq]
      refine hord_sum3 hord_r1 ?_ ?_ (by rwa [← hs0_eq])
      · intro h1
        rw [HahnSeries.order_neg]
        have h1' : s1 * α1 ≠ 0 := neg_ne_zero.mp h1
        have hs1_ne : s1 ≠ 0 := left_ne_zero_of_mul h1'
        have hp1_ne : p1 ≠ 0 := fun h => hs1_ne (by simp [s1, h])
        rw [HahnSeries.order_mul hs1_ne hα1_ne, polyToLaurentInfty_order F hp1_ne, infAlpha_order_P1]
        have := hp1_bound hp1_ne; omega
      · intro h2
        rw [HahnSeries.order_neg]
        have h2' : s2 * α1 ^ 2 ≠ 0 := neg_ne_zero.mp h2
        have hs2_ne : s2 ≠ 0 := left_ne_zero_of_mul h2'
        have hp2_ne : p2 ≠ 0 := fun h => hs2_ne (by simp [s2, h])
        rw [HahnSeries.order_mul hs2_ne (pow_ne_zero 2 hα1_ne),
          polyToLaurentInfty_order F hp2_ne,
          show (α1 ^ 2).order = 2 by rw [sq, HahnSeries.order_mul hα1_ne hα1_ne, infAlpha_order_P1]; ring]
        have := hp2_bound hp2_ne; omega
    rw [polyToLaurentInfty_order F hp0] at hs0_ord
    omega
  -- Assemble `v2 : V d F` representing `a'`!
  let v2 : V d F := fun m =>
    if m.1.1 = 0 then p0.coeff m.1.2.1
    else if m.1.1 = 1 then p1.coeff m.1.2.1
    else if m.1.1 = 2 then p2.coeff m.1.2.1
    else 0
  have hv2_aff : toAffFunc d v2 = a' := by
    rw [toAffFunc_apply, ha'_eq]
    have hpoly_sum : ∀ (p : Polynomial F) (k : ℕ) (hk : k < 3)
        (hdeg : p ≠ 0 → k ≤ d ∧ p.natDegree ≤ d - k),
        (∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = k),
          p.coeff m.1.2.1 • (affX F ^ m.1.1 * affY F ^ m.1.2.1)) =
          AdjoinRoot.of (qfPolyY F) p * affX F ^ k := by
      intro p k hk hdeg
      by_cases hp0' : p = 0
      · subst hp0'; simp
      · obtain ⟨hkd, hpdeg⟩ := hdeg hp0'
        have hp_eq : p = ∑ b ∈ Finset.range (d - k + 1), Polynomial.C (p.coeff b) * Polynomial.X ^ b := by
          conv_lhs => rw [Polynomial.as_sum_range' p (d - k + 1) (by omega)]
          refine Finset.sum_congr rfl fun b _ => Polynomial.C_mul_X_pow_eq_monomial.symm
        conv_rhs => rw [hp_eq, map_sum, Finset.sum_mul]
        refine Finset.sum_bij
          (fun m _ => m.1.2.1)
          (fun m hm => by
            rw [Finset.mem_filter] at hm; rw [Finset.mem_range]; have := m.2.1; omega)
          (fun m1 hm1 m2 hm2 heq => by
            rw [Finset.mem_filter] at hm1 hm2
            have h1 := m1.2.1; have h2 := m2.2.1
            exact Subtype.ext (Prod.ext (by omega) (Prod.ext heq (by omega))))
          (fun b hb => by
            rw [Finset.mem_range] at hb
            refine ⟨⟨(k, b, d - k - b), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun m hm => by
            rw [Finset.mem_filter] at hm
            rw [hm.2, map_mul, map_pow, Algebra.smul_def]
            change algebraMap F (QfAffRing F) (p.coeff m.1.2.1) * (affX F ^ k * affY F ^ m.1.2.1) =
              (algebraMap F (QfAffRing F) (p.coeff m.1.2.1) * affY F ^ m.1.2.1) * affX F ^ k
            ring)
    have hsplit : (∑ m : ReducedMon d, v2 m • (affX F ^ m.1.1 * affY F ^ m.1.2.1)) =
        (∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = 0),
          p0.coeff m.1.2.1 • (affX F ^ m.1.1 * affY F ^ m.1.2.1))
        + (∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = 1),
          p1.coeff m.1.2.1 • (affX F ^ m.1.1 * affY F ^ m.1.2.1))
        + (∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = 2),
          p2.coeff m.1.2.1 • (affX F ^ m.1.1 * affY F ^ m.1.2.1)) := by
      have hdisj01 : Disjoint (Finset.univ.filter fun m : ReducedMon d => m.1.1 = 0)
          (Finset.univ.filter fun m : ReducedMon d => m.1.1 = 1) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
      have hdisj012 : Disjoint ((Finset.univ.filter fun m : ReducedMon d => m.1.1 = 0) ∪
          (Finset.univ.filter fun m : ReducedMon d => m.1.1 = 1))
          (Finset.univ.filter fun m : ReducedMon d => m.1.1 = 2) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega,
               Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
      have h0 : ∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = 0),
          v2 m • (affX F ^ m.1.1 * affY F ^ m.1.2.1) =
          ∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = 0),
            p0.coeff m.1.2.1 • (affX F ^ m.1.1 * affY F ^ m.1.2.1) :=
        Finset.sum_congr rfl fun m hm => by rw [Finset.mem_filter] at hm; simp [v2, hm.2]
      have h1 : ∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = 1),
          v2 m • (affX F ^ m.1.1 * affY F ^ m.1.2.1) =
          ∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = 1),
            p1.coeff m.1.2.1 • (affX F ^ m.1.1 * affY F ^ m.1.2.1) :=
        Finset.sum_congr rfl fun m hm => by rw [Finset.mem_filter] at hm; simp [v2, hm.2]
      have h2 : ∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = 2),
          v2 m • (affX F ^ m.1.1 * affY F ^ m.1.2.1) =
          ∑ m ∈ Finset.univ.filter (fun m : ReducedMon d => m.1.1 = 2),
            p2.coeff m.1.2.1 • (affX F ^ m.1.1 * affY F ^ m.1.2.1) :=
        Finset.sum_congr rfl fun m hm => by rw [Finset.mem_filter] at hm; simp [v2, hm.2]
      rw [← h0, ← h1, ← h2, ← Finset.sum_union hdisj01, ← Finset.sum_union hdisj012]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
      have hm3 : m.1.1 ≠ 0 ∧ m.1.1 ≠ 1 ∧ m.1.1 ≠ 2 := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hm
        exact ⟨hm.1.1, hm.1.2, hm.2⟩
      simp [v2, hm3.1, hm3.2.1, hm3.2.2]
    rw [hsplit,
      hpoly_sum p0 0 (by omega) (fun h => ⟨Nat.zero_le d, by simpa using hp0_bound h⟩),
      hpoly_sum p1 1 (by omega) hp1_bound,
      hpoly_sum p2 2 (by omega) hp2_bound]
    simp
  refine ⟨v1 + v2, ?_⟩
  rw [map_add]
  have hv2_ff : toFuncField d v2 = r' := by
    change algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d v2) = r'
    rw [hv2_aff, ha']
  rw [hv2_ff]
  simp [r']

/-- Linear equivalence `V d F ≃ₗ[F] rrSpace (d • H_Z F)` (projective normality of `Q_f`). -/
noncomputable def toFuncFieldEquivRRSpace (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] :
    V d F ≃ₗ[F] rrSpace (d • H_Z F) :=
  LinearEquiv.ofBijective
    ((toFuncField d).codRestrict (rrSpace (d • H_Z F)) (toFuncField_mem_rrSpace d))
    ⟨fun u v huv => toFuncField_injective d (congrArg Subtype.val huv),
     fun ⟨r, hr⟩ => by
       obtain ⟨v, hv⟩ := toFuncField_surj_rrSpace d hr
       exact ⟨v, Subtype.ext hv⟩⟩

/-- Every function in `L(0)` is constant (`rrSpace 0 = range (algebraMap F (QfFuncField F))`). -/
theorem mem_rrSpace_zero_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (r : QfFuncField F) :
    r ∈ rrSpace (0 : Div F) ↔ ∃ c : F, algebraMap F (QfFuncField F) c = r := by
  constructor
  · intro hr
    have hr0 : r ∈ rrSpace ((0 : ℕ) • H_Z F) := by simpa using hr
    obtain ⟨v, hv⟩ := toFuncField_surj_rrSpace 0 hr0
    let m0 : ReducedMon 0 := ⟨(0, 0, 0), ⟨rfl, by dsimp only; omega⟩⟩
    refine ⟨v m0, ?_⟩
    rw [← hv, IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F)]
    change algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) (v m0)) =
      algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc 0 v)
    congr 1
    rw [toAffFunc_apply, Finset.sum_eq_single m0]
    · simp [m0, Algebra.smul_def]
    · intro m _ hm
      have := m.2.1
      exact absurd (Subtype.ext (Prod.ext (by dsimp only [m0]; omega)
        (Prod.ext (by dsimp only [m0]; omega) (by dsimp only [m0]; omega)))) hm
    · intro h; exact absurd (Finset.mem_univ m0) h
  · rintro ⟨c, rfl⟩ hf p
    have hc : c ≠ 0 := by rintro rfl; exact hf (map_zero _)
    have heq : Units.mk0 (algebraMap F (QfFuncField F) c) hf =
        Units.mk0 (algebraMap F (QfFuncField F) c)
          (by intro h0; exact hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))) := rfl
    rw [heq, ordAt_const p hc]
    simp

/-- `homSpace d E` is isomorphic to `rrSpace (d • H_Z - E)` for any effective divisor `E ≥ 0`. -/
noncomputable def homSpaceEquivRRSpace (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Div F} (hE : 0 ≤ E) : homSpace d E ≃ₗ[F] rrSpace (d • H_Z F - E) :=
  LinearEquiv.ofBijective
    (((toFuncField d).comp (homSpace d E).subtype).codRestrict
      (rrSpace (d • H_Z F - E))
      (fun ⟨v, hv⟩ hne p => by
        dsimp only [LinearMap.comp_apply, Submodule.coe_subtype] at hne ⊢
        have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
        have hle := hv hv0 p
        simp only [divHom, Finsupp.add_apply, divFuncRaw_apply] at hle
        simp only [Finsupp.sub_apply]
        have heq : Units.mk0 (toFuncField d v) hne = toFuncFieldUnit d v hv0 := by ext; rfl
        rw [heq]; omega))
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (toFuncField_injective d (congrArg Subtype.val h)),
     fun ⟨r, hr⟩ => by
       have hr_d : r ∈ rrSpace (d • H_Z F) := by
         intro hr0 p
         have h1 := hr hr0 p
         simp only [Finsupp.sub_apply] at h1
         have hEp : 0 ≤ E p := hE p
         omega
       obtain ⟨v, hv⟩ := toFuncField_surj_rrSpace d hr_d
       refine ⟨⟨v, fun hv0 p => ?_⟩, Subtype.ext hv⟩
       have hr0 : r ≠ 0 := by rw [← hv]; exact (toFuncFieldUnit d v hv0).ne_zero
       have h1 := hr hr0 p
       simp only [Finsupp.sub_apply] at h1
       rw [divHom, Finsupp.add_apply, divFuncRaw_apply]
       have heq : Units.mk0 r hr0 = toFuncFieldUnit d v hv0 := by ext; exact hv.symm
       rw [← heq]; omega⟩

/-! ### Base-Locus `gcdDiv` and Exact Khuri-Makdisi `Pic0` Certificates -/

/-- The base-locus (greatest common divisor) `gcdDiv d W hW : Div F` of a nonzero subspace
`W ≤ V d F`: at every place `p`, `(gcdDiv d W hW) p = min_{w ∈ W \ {0}} (divHom d w) p`. -/
noncomputable def gcdDiv (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (W : Submodule F (V d F)) (hW : W ≠ ⊥) : Div F := by
  classical
  have hex : ∃ w : V d F, w ∈ W ∧ w ≠ 0 := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_bot_iff]
    exact fun w hw => h w hw
  let w0 : V d F := Classical.choose hex
  have hw0_mem : w0 ∈ W := (Classical.choose_spec hex).1
  have hw0_ne : w0 ≠ 0 := (Classical.choose_spec hex).2
  let valAt (p : Place F) : ℕ :=
    sInf { n : ℕ | ∃ (w : V d F) (hw : w ≠ 0), w ∈ W ∧ (divHom d w hw p).toNat = n }
  exact Finsupp.onFinset (divHom d w0 hw0_ne).support (fun p => (valAt p : ℤ)) (fun p hp => by
    have hmem0 : (divHom d w0 hw0_ne p).toNat ∈
        { n : ℕ | ∃ (w : V d F) (hw : w ≠ 0), w ∈ W ∧ (divHom d w hw p).toNat = n } :=
      ⟨w0, hw0_ne, hw0_mem, rfl⟩
    have hle : valAt p ≤ (divHom d w0 hw0_ne p).toNat := Nat.sInf_le hmem0
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hp
    have hnat0 : valAt p = 0 := by omega
    simp [hnat0])

theorem gcdDiv_nonneg (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (W : Submodule F (V d F)) (hW : W ≠ ⊥) : 0 ≤ gcdDiv d W hW := by
  intro p
  change (0 : ℤ) ≤ (_ : ℕ)
  exact Nat.cast_nonneg _

theorem gcdDiv_le_divHom (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {W : Submodule F (V d F)} (hW : W ≠ ⊥) {w : V d F} (hw_mem : w ∈ W) (hw : w ≠ 0) :
    gcdDiv d W hW ≤ divHom d w hw := by
  intro p
  have hmem : (divHom d w hw p).toNat ∈
      { n : ℕ | ∃ (u : V d F) (hu : u ≠ 0), u ∈ W ∧ (divHom d u hu p).toNat = n } :=
    ⟨w, hw, hw_mem, rfl⟩
  have hle : sInf { n : ℕ | ∃ (u : V d F) (hu : u ≠ 0), u ∈ W ∧ (divHom d u hu p).toNat = n } ≤
      (divHom d w hw p).toNat := Nat.sInf_le hmem
  have hnn : 0 ≤ divHom d w hw p := divHom_nonneg d w hw p
  change ((sInf { n : ℕ | ∃ (u : V d F) (hu : u ≠ 0), u ∈ W ∧ (divHom d u hu p).toNat = n } : ℕ) : ℤ) ≤ _
  omega

theorem le_gcdDiv_iff (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {W : Submodule F (V d F)} (hW : W ≠ ⊥) {E : Div F} :
    E ≤ gcdDiv d W hW ↔ W ≤ homSpace d E := by
  constructor
  · intro hle w hw hv
    exact hle.trans (gcdDiv_le_divHom d hW hw hv)
  · intro hWle p
    have hex : ∃ w : V d F, w ∈ W ∧ w ≠ 0 := by
      by_contra h; push Not at h; exact hW (eq_bot_iff.mpr fun w hw => h w hw)
    rcases hex with ⟨w0, hw0_mem, hw0_ne⟩
    have hne : ({ n : ℕ | ∃ (u : V d F) (hu : u ≠ 0), u ∈ W ∧ (divHom d u hu p).toNat = n }).Nonempty :=
      ⟨(divHom d w0 hw0_ne p).toNat, w0, hw0_ne, hw0_mem, rfl⟩
    have hmem_inf := Nat.sInf_mem hne
    rcases hmem_inf with ⟨u, hu_ne, hu_mem, hu_eq⟩
    have hEu : E p ≤ divHom d u hu_ne p := hWle hu_mem hu_ne p
    have hnn : 0 ≤ divHom d u hu_ne p := divHom_nonneg d u hu_ne p
    change E p ≤ ((sInf _ : ℕ) : ℤ)
    omega

theorem gcdDiv_eq_zero_top (d : ℕ) (_hd : 1 ≤ d) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] :
    gcdDiv d (⊤ : Submodule F (V d F)) (by
      intro hbot
      have hne : monToV d 0 0 d ≠ (0 : V d F) := by
        intro h0
        have := congrFun h0 ⟨(0, 0, d), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
        simp [monToV, redMonCoeff_of_reduced] at this
      exact hne (by have : monToV d 0 0 d ∈ (⊥ : Submodule F (V d F)) := hbot ▸ Submodule.mem_top; exact this))
      = 0 := by
  -- The three monomials `X^d`, `Y^d`, `Z^d` in `V d F` have no common zero on `Q_f`!
  apply le_antisymm _ (gcdDiv_nonneg d ⊤ _)
  intro p
  have hZ_ne : monToV d 0 0 d ≠ (0 : V d F) := by
    intro h0
    have := congrFun h0 ⟨(0, 0, d), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    simp [monToV, redMonCoeff_of_reduced] at this
  have hY_ne : monToV d 0 d 0 ≠ (0 : V d F) := by
    intro h0
    have := congrFun h0 ⟨(0, d, 0), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    simp [monToV, redMonCoeff_of_reduced] at this
  have hX_ne : monToV d d 0 0 ≠ (0 : V d F) := by
    intro h0
    have := congrFun h0 ⟨(d, 0, 0), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    simp [monToV, redMonCoeff_of_reduced] at this
  have haffZ : toAffFunc d (monToV (R := F) d 0 0 d) = (1 : QfAffRing F) := by
    change homToAff F (toQfHomRing d (monToV (R := F) d 0 0 d)) = 1
    rw [toQfHomRing_monToV (by omega : 0 + 0 + d = d), homToAff_qfHomMk]
    simp [monXYZ]
  have haffY : toAffFunc d (monToV (R := F) d 0 d 0) = (affY F) ^ d := by
    change homToAff F (toQfHomRing d (monToV (R := F) d 0 d 0)) = _
    rw [toQfHomRing_monToV (by omega : 0 + d + 0 = d), homToAff_qfHomMk]
    simp [monXYZ]
  have haffX : toAffFunc d (monToV (R := F) d d 0 0) = (affX F) ^ d := by
    change homToAff F (toQfHomRing d (monToV (R := F) d d 0 0)) = _
    rw [toQfHomRing_monToV (by omega : d + 0 + 0 = d), homToAff_qfHomMk]
    simp [monXYZ]
  cases p with
  | inl w =>
    refine (gcdDiv_le_divHom d _ Submodule.mem_top hZ_ne (Place.fin w)).trans ?_
    have hu1 : toFuncFieldUnit d (monToV d 0 0 d) hZ_ne = 1 := by
      ext
      change algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d (monToV d 0 0 d)) = 1
      rw [haffZ, map_one]
    simp [divHom, hu1, divFuncRaw_one, H_Z_apply_fin]
  | inr q =>
    cases q with
    | P0 =>
      refine (gcdDiv_le_divHom d _ Submodule.mem_top hX_ne (Place.inf .P0)).trans ?_
      have hu : infEmb F .P0 (toFuncField d (monToV d d 0 0)) = (infAlpha F .P0) ^ d := by
        change infEmb F .P0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d (monToV d d 0 0))) = _
        rw [haffX, map_pow, map_pow, infEmb_affX]
      have hord : ordAt (Place.inf .P0) (toFuncFieldUnit d (monToV d d 0 0) hX_ne) = -(2 * (d : ℤ)) := by
        change (infEmb F .P0 (toFuncField d (monToV d d 0 0))).order = _
        rw [hu]
        have h := (infEmb_mon_order_P0 F d 0).1
        simpa using h
      simp [divHom, hord, H_Z_apply_P0]; omega
    | P1 =>
      refine (gcdDiv_le_divHom d _ Submodule.mem_top hY_ne (Place.inf .P1)).trans ?_
      have hu : infEmb F .P1 (toFuncField d (monToV d 0 d 0)) = (laurentTInv F) ^ d := by
        change infEmb F .P1 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d (monToV d 0 d 0))) = _
        rw [haffY, map_pow, map_pow, infEmb_affY]
      have hord : ordAt (Place.inf .P1) (toFuncFieldUnit d (monToV d 0 d 0) hY_ne) = -(d : ℤ) := by
        change (infEmb F .P1 (toFuncField d (monToV d 0 d 0))).order = _
        rw [hu, laurentTInv_pow, HahnSeries.order_single (a := -(d : ℤ)) (r := (1 : F)) one_ne_zero]
      simp [divHom, hord, H_Z_apply_P1]
    | P2 =>
      refine (gcdDiv_le_divHom d _ Submodule.mem_top hY_ne (Place.inf .P2)).trans ?_
      have hu : infEmb F .P2 (toFuncField d (monToV d 0 d 0)) = (laurentTInv F) ^ d := by
        change infEmb F .P2 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d (monToV d 0 d 0))) = _
        rw [haffY, map_pow, map_pow, infEmb_affY]
      have hord : ordAt (Place.inf .P2) (toFuncFieldUnit d (monToV d 0 d 0) hY_ne) = -(d : ℤ) := by
        change (infEmb F .P2 (toFuncField d (monToV d 0 d 0))).order = _
        rw [hu, laurentTInv_pow, HahnSeries.order_single (a := -(d : ℤ)) (r := (1 : F)) one_ne_zero]
      simp [divHom, hord, H_Z_apply_P2]

/-- **Exact Khuri-Makdisi Flip Theorem in `Pic0 F`**:
If `Wx ≤ homSpace 4 E_x` and `Wy ≤ homSpace 4 E_y` (with `deg E_x = deg E_y = 8`),
and `f ∈ kmU6 Wx Wy` is nonzero, then:
1. `E_x + E_y ≤ divHom 6 f hf`, so `E_flip := divHom 6 f hf - (E_x + E_y)` is effective of degree `8`.
2. In `Pic0 F`: `[E_flip - 2 • H_Z] = -([E_x - 2 • H_Z] + [E_y - 2 • H_Z])`.
3. Whenever `gcdDiv 6 (kmU6 Wx Wy) _ = E_x + E_y`, `kmFlip Wx Wy f = homSpace 4 E_flip`! -/
theorem kmFlip_pic0 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {Wx Wy : Submodule F (V 4 F)} {Ex Ey : Div F}
    (hWx : Wx ≤ homSpace 4 Ex) (hWy : Wy ≤ homSpace 4 Ey)
    (hdegX : degDiv Ex = 8) (hdegY : degDiv Ey = 8)
    {f : V 6 F} (hf_mem : f ∈ kmU6 Wx Wy) (hf : f ≠ 0) :
    let Eflip := divHom 6 f hf - (Ex + Ey)
    0 ≤ Eflip ∧
    degDiv Eflip = 8 ∧
    mkPic0 (Eflip - 2 • H_Z F) (by
      rw [map_sub, map_nsmul, degDiv_H_Z, map_sub, degDiv_divHom, map_add, hdegX, hdegY]; norm_num) =
      -(mkPic0 (Ex - 2 • H_Z F) (by rw [map_sub, map_nsmul, degDiv_H_Z, hdegX]; norm_num) +
        mkPic0 (Ey - 2 • H_Z F) (by rw [map_sub, map_nsmul, degDiv_H_Z, hdegY]; norm_num)) ∧
    (∀ hU6 : kmU6 Wx Wy ≠ ⊥, gcdDiv 6 (kmU6 Wx Wy) hU6 = Ex + Ey →
      kmFlip Wx Wy f = homSpace 4 Eflip) := by
  -- First show `kmU6 Wx Wy ≤ homSpace 6 (Ex + Ey)`!
  have hU6_le : kmU6 Wx Wy ≤ homSpace 6 (Ex + Ey) := by
    intro u hu hu0
    have hmul_le : mulSubspace 4 4 Wx Wy ≤ homSpace 8 (Ex + Ey) := by
      rw [mulSubspace_le_iff]
      intro a ha b hb hab
      have ha0 : a ≠ 0 := by rintro rfl; exact hab (by simp)
      have hb0 : b ≠ 0 := by rintro rfl; exact hab (by simp)
      rw [divHom_mulV 4 4 a b ha0 hb0 hab]
      exact add_le_add (hWx ha ha0) (hWy hb hb0)
    have hq_le : ∀ (q : V 2 F) (hq : q ≠ 0), Ex + Ey ≤ divHom 6 u hu0 + divHom 2 q hq := by
      intro q hq
      have hmem : mulV 6 2 u q ∈ mulSubspace 4 4 Wx Wy := hu q Submodule.mem_top
      have hne : mulV 6 2 u q ≠ 0 := mulV_ne_zero hu0 hq
      have := hmul_le hmem hne
      rwa [divHom_mulV 6 2 u q hu0 hq hne] at this
    intro p
    -- Take inf over `q ∈ V 2 F \ {0}`, using `gcdDiv 2 ⊤ = 0`!
    have htop2 : (⊤ : Submodule F (V 2 F)) ≠ ⊥ := by
      intro hbot
      have hne : monToV 2 0 0 2 ≠ (0 : V 2 F) := by
        intro h0; have := congrFun h0 ⟨(0, 0, 2), ⟨rfl, by dsimp only; omega⟩⟩
        simp [monToV, redMonCoeff_of_reduced] at this
      exact hne (by have : monToV 2 0 0 2 ∈ (⊥ : Submodule F (V 2 F)) := hbot ▸ Submodule.mem_top; exact this)
    have h0 := gcdDiv_eq_zero_top 2 (by omega) (F := F)
    have hle_gcd : Ex + Ey - divHom 6 u hu0 ≤ gcdDiv 2 (⊤ : Submodule F (V 2 F)) htop2 := by
      rw [le_gcdDiv_iff]
      intro q _ hq v
      have := hq_le q hq v
      simp only [Finsupp.sub_apply, Finsupp.add_apply] at this ⊢
      omega
    have := hle_gcd p
    rw [h0] at this
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.zero_apply] at this ⊢
    omega
  have hExEy_le : Ex + Ey ≤ divHom 6 f hf := hU6_le hf_mem hf
  set Eflip := divHom 6 f hf - (Ex + Ey)
  have hEflip_nn : 0 ≤ Eflip := sub_nonneg.mpr hExEy_le
  have hEflip_deg : degDiv Eflip = 8 := by
    rw [map_sub, degDiv_divHom, map_add, hdegX, hdegY]; norm_num
  refine ⟨hEflip_nn, hEflip_deg, ?_, ?_⟩
  · -- `[Eflip - 2 H_Z] + [Ex - 2 H_Z] + [Ey - 2 H_Z] = [divHom 6 f - 6 H_Z] = [divFunc f] = 0`!
    rw [eq_neg_iff_add_eq_zero, ← mkPic0_add, ← mkPic0_add, mkPic0_eq_zero_iff]
    refine ⟨toFuncFieldUnit 6 f hf, ?_⟩
    have heq : Eflip - 2 • H_Z F + (Ex - 2 • H_Z F + (Ey - 2 • H_Z F)) =
        divHom 6 f hf - 6 • H_Z F := by
      simp only [Eflip]
      ext p; simp [nsmul_eq_mul]; ring
    rw [heq, divHom, add_sub_cancel_right]
  · intro hU6 hgcd
    apply le_antisymm
    · -- `kmFlip Wx Wy f ≤ homSpace 4 Eflip` via `kmFlip_divisor_certificate_mem`!
      intro w hw hw0
      have hu_bound : ∀ u ∈ kmU6 Wx Wy, ∀ hu : u ≠ 0,
          divHom 6 f hf - divHom 4 w hw0 ≤ divHom 6 u hu := by
        intro u hu hu0
        obtain ⟨v, hv⟩ := kmFlip_divisor_certificate_mem hw hu
        have hv0 : v ≠ 0 := by
          rintro rfl
          rw [map_zero, mul_zero] at hv
          have h1 := congrArg (homToAff F) hv
          rw [map_mul, map_zero] at h1
          rcases mul_eq_zero.mp h1 with hwa | hua
          · exact hw0 (toAffFunc_injective 4 (by simpa [toAffFunc] using hwa))
          · exact hu0 (toAffFunc_injective 6 (by simpa [toAffFunc] using hua))
        have hmul_eq : mulV 4 6 w u = mulV 4 6 v f := by
          apply toQfHomRing_injective (4 + 6)
          rw [toQfHomRing_mulV 4 6, toQfHomRing_mulV 4 6, hv, mul_comm]
        have hdiv_eq : divHom 4 w hw0 + divHom 6 u hu0 = divHom 4 v hv0 + divHom 6 f hf := by
          rw [← divHom_mulV 4 6 w u hw0 hu0 (mulV_ne_zero hw0 hu0),
            ← divHom_mulV 4 6 v f hv0 hf (mulV_ne_zero hv0 hf)]
          congr 1
        intro p
        have hvp : 0 ≤ divHom 4 v hv0 p := divHom_nonneg 4 v hv0 p
        have hp := congrFun (congrArg DFunLike.coe hdiv_eq) p
        simp only [Finsupp.add_apply, Finsupp.sub_apply] at hp ⊢
        omega
      have hle_g : divHom 6 f hf - divHom 4 w hw0 ≤ gcdDiv 6 (kmU6 Wx Wy) hU6 := by
        rw [le_gcdDiv_iff]
        intro u hu hu0
        exact hu_bound u hu hu0
      rw [hgcd] at hle_g
      intro p
      have := hle_g p
      simp only [Finsupp.sub_apply, Finsupp.add_apply] at this ⊢
      omega
    · -- `homSpace 4 Eflip ≤ kmFlip Wx Wy f` via projective normality `toFuncField_surj_rrSpace 4`!
      intro w hw u hu
      by_cases hw0 : w = 0
      · subst hw0; exact ⟨0, by simp⟩
      · by_cases hu0 : u = 0
        · subst hu0; exact ⟨0, by simp⟩
        · let r : QfFuncField F := (toFuncField 4 w * toFuncField 6 u) / toFuncField 6 f
          have hr_mem : r ∈ rrSpace (4 • H_Z F) := by
            intro hr0 p
            have hwu_ne : toFuncField 4 w * toFuncField 6 u ≠ 0 :=
              mul_ne_zero (toFuncFieldUnit 4 w hw0).ne_zero (toFuncFieldUnit 6 u hu0).ne_zero
            have hr_unit : Units.mk0 r hr0 =
                (toFuncFieldUnit 4 w hw0 * toFuncFieldUnit 6 u hu0) / toFuncFieldUnit 6 f hf := by
              ext; rfl
            rw [hr_unit, ordAt_div, ordAt_mul]
            have hw_le := hw hw0 p
            have hu_le := hU6_le hu hu0 p
            simp only [divHom, Finsupp.add_apply, Finsupp.sub_apply, divFuncRaw_apply,
              Finsupp.smul_apply, nsmul_eq_mul] at hw_le hu_le ⊢
            omega
          obtain ⟨v, hv⟩ := toFuncField_surj_rrSpace 4 hr_mem
          refine ⟨v, ?_⟩
          apply toFuncField_injective (4 + 6)
          rw [LinearMap.flip_apply, toFuncField_mulV 4 6, toFuncField_mulV 4 6, hv]
          exact div_mul_cancel₀ _ (toFuncFieldUnit 6 f hf).ne_zero

/-- **Exact Khuri-Makdisi Addition Theorem in `Pic0 F`**:
For `W_z = kmAdd W_0 W_x W_y f1 f2` with `W_0 = homSpace 4 D_0` (`deg D_0 = 8`),
`W_x ≤ homSpace 4 E_x`, `W_y ≤ homSpace 4 E_y` (`deg E_x = deg E_y = 8`),
`[E_z - D_0] = [E_x - D_0] + [E_y - D_0]` in `Pic0 F`! -/
theorem kmAdd_pic0 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {W0_sub Wx Wy : Submodule F (V 4 F)} {D0 Ex Ey : Div F}
    (hW0 : W0_sub ≤ homSpace 4 D0) (hWx : Wx ≤ homSpace 4 Ex) (hWy : Wy ≤ homSpace 4 Ey)
    (hdeg0 : degDiv D0 = 8) (hdegX : degDiv Ex = 8) (hdegY : degDiv Ey = 8)
    {f1 f2 : V 6 F} (hf1_mem : f1 ∈ kmU6 Wx Wy) (hf1 : f1 ≠ 0)
    (hU6_1 : kmU6 Wx Wy ≠ ⊥) (hgcd1 : gcdDiv 6 (kmU6 Wx Wy) hU6_1 = Ex + Ey)
    (hf2_mem : f2 ∈ kmU6 (kmFlip Wx Wy f1) W0_sub) (hf2 : f2 ≠ 0) :
    let Eflip := divHom 6 f1 hf1 - (Ex + Ey)
    let Ez := divHom 6 f2 hf2 - (Eflip + D0)
    0 ≤ Ez ∧
    degDiv Ez = 8 ∧
    mkPic0 (Ez - D0) (by
      rw [map_sub, map_sub, degDiv_divHom, map_add, map_sub, degDiv_divHom, map_add,
        hdegX, hdegY, hdeg0]; norm_num) =
      mkPic0 (Ex - D0) (by rw [map_sub, hdegX, hdeg0, sub_self]) +
      mkPic0 (Ey - D0) (by rw [map_sub, hdegY, hdeg0, sub_self]) := by
  have h1 := kmFlip_pic0 hWx hWy hdegX hdegY hf1_mem hf1
  have hflip_eq : kmFlip Wx Wy f1 = homSpace 4 (divHom 6 f1 hf1 - (Ex + Ey)) :=
    h1.2.2.2 hU6_1 hgcd1
  have h2 := kmFlip_pic0 (le_of_eq hflip_eq) hW0 h1.2.1 hdeg0 hf2_mem hf2
  refine ⟨h2.1, h2.2.1, ?_⟩
  -- `[Ez - 2 H_Z] = -([Eflip - 2 H_Z] + [D0 - 2 H_Z]) = [Ex - 2 H_Z] + [Ey - 2 H_Z] - [D0 - 2 H_Z]`!
  have hEq : mkPic0 (divHom 6 f2 hf2 - (divHom 6 f1 hf1 - (Ex + Ey) + D0) - 2 • H_Z F)
      (by rw [map_sub, map_nsmul, degDiv_H_Z, h2.2.1]; norm_num) =
      mkPic0 (Ex - 2 • H_Z F) (by rw [map_sub, map_nsmul, degDiv_H_Z, hdegX]; norm_num) +
      mkPic0 (Ey - 2 • H_Z F) (by rw [map_sub, map_nsmul, degDiv_H_Z, hdegY]; norm_num) -
      mkPic0 (D0 - 2 • H_Z F) (by rw [map_sub, map_nsmul, degDiv_H_Z, hdeg0]; norm_num) := by
    rw [h2.2.2.1, h1.2.2.1]; abel
  have hshift : ∀ (E : Div F) (hE : degDiv E = 8),
      mkPic0 (E - D0) (by rw [map_sub, hE, hdeg0, sub_self]) =
      mkPic0 (E - 2 • H_Z F) (by rw [map_sub, map_nsmul, degDiv_H_Z, hE]; norm_num) -
      mkPic0 (D0 - 2 • H_Z F) (by rw [map_sub, map_nsmul, degDiv_H_Z, hdeg0]; norm_num) := by
    intro E hE
    rw [← mkPic0_sub]
    congr 1; abel
  rw [hshift _ h2.2.1, hshift Ex hdegX, hshift Ey hdegY, hEq]
  abel

end Stage2
end BdmtvSplitCartan13

