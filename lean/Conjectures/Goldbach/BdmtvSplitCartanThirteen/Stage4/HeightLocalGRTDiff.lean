import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindPairing
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindDiff
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalShift
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalDecomp
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTLau
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTInf
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTQuad
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTFiber
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTRes

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Differential Operators and Global Third-Kind Ratio

1. Global algebraic derivation `jacAff` on `QfAffRing ℚ_[7]` and logarithmic derivative ratio
   `dlogRatio : QfFuncField ℚ_[7] → QfFuncField ℚ_[7]`, compatible with `ptLaurentEmb` and `infL1Emb`.
2. Global raw third-kind ratio `rRaw Q₁ m₁ m₀ : QfFuncField ℚ_[7]` via dual-chart secant formula
   `qfPoly_eq_secant_mul_H_add_B_mul_C`, with exact local behavior on `Q₁`, on `Q₂ ≠ Q₁`,
   and regularity at all finite places outside `{diskParamPt Q₁ m₁, diskParamPt Q₁ m₀}`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 1: Global Algebraic Derivation `jacAff` and `dlogRatio` -/

lemma affToFuncField_algebraMap_Z7 (c : ℤ_[7]) :
    algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7]) c) =
    algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]) c := by
  rw [IsScalarTower.algebraMap_apply ℤ_[7] ℚ_[7] (Stage2.QfAffRing ℚ_[7]),
    ← IsScalarTower.algebraMap_apply ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]),
    ← IsScalarTower.algebraMap_apply ℤ_[7] ℚ_[7] (Stage2.QfFuncField ℚ_[7])]

lemma ptLaurentEmb_algebraMap_Q7 (Q : Disk11) (m : ℤ_[7]) (q : ℚ_[7]) :
    ptLaurentEmb Q m (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) q) = HahnSeries.C q := by
  rw [IsScalarTower.algebraMap_apply ℚ_[7] (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])]
  change ptLaurentEmb Q m (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
    (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C q))) = _
  unfold ptLaurentEmb; dsimp only
  rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _

lemma ptLaurentEmb_algebraMap_Z7 (Q : Disk11) (m : ℤ_[7]) (c : ℤ_[7]) :
    ptLaurentEmb Q m (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]) c) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (PowerSeries.C c))) := by
  rw [shiftPS_C, PowerSeries.map_C, ofPS_C,
    IsScalarTower.algebraMap_apply ℤ_[7] ℚ_[7] (Stage2.QfFuncField ℚ_[7])]
  exact ptLaurentEmb_algebraMap_Q7 Q m (c : ℚ_[7])

lemma infL1Emb_algebraMap_Q7 (q : ℚ_[7]) :
    infL1Emb (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) q) =
      HahnSeries.ofPowerSeries ℤ AInfQ7 (PowerSeries.C (ofQ7AInfHom q)) := by
  rw [ofPS_C, IsScalarTower.algebraMap_apply ℚ_[7] (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])]
  change infL1Emb (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
    (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C q))) = _
  unfold infL1Emb; dsimp only
  rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _

lemma infL1Emb_algebraMap_Z7 (c : ℤ_[7]) :
    infL1Emb (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]) c) =
      HahnSeries.ofPowerSeries ℤ AInfQ7 (PowerSeries.C (ofQ7AInfHom (algebraMap ℤ_[7] ℚ_[7] c))) := by
  rw [IsScalarTower.algebraMap_apply ℤ_[7] ℚ_[7] (Stage2.QfFuncField ℚ_[7])]
  exact infL1Emb_algebraMap_Q7 (c : ℚ_[7])

private noncomputable def Q_Y_aff_Q7 : Stage2.QfAffRing ℚ_[7] :=
  qfDy (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1

private noncomputable def Q_Y_func_Q7 : Stage2.QfFuncField ℚ_[7] :=
  algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) Q_Y_aff_Q7

/-- Global derivation `a ↦ (∂a/∂X) Q_Y - (∂a/∂Y) Q_X` on `QfAffRing ℚ_[7]`. -/
noncomputable def jacAff (a : Stage2.QfAffRing ℚ_[7]) : Stage2.QfAffRing ℚ_[7] :=
  let pbA := AdjoinRoot.powerBasis' (Stage2.qfPolyY_monic ℚ_[7])
  have hdim : pbA.dim = 3 := by simp [pbA, Stage2.qfPolyY_natDegree]
  let p0 : Polynomial ℚ_[7] := pbA.basis.repr a ⟨0, by omega⟩
  let p1 : Polynomial ℚ_[7] := pbA.basis.repr a ⟨1, by omega⟩
  let p2 : Polynomial ℚ_[7] := pbA.basis.repr a ⟨2, by omega⟩
  (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p1 +
    2 * AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p2 * Stage2.affX ℚ_[7]) * Q_Y_aff_Q7 -
  (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.derivative p0) +
    AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.derivative p1) * Stage2.affX ℚ_[7] +
    AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.derivative p2) * (Stage2.affX ℚ_[7]) ^ 2) *
    Stage2.Q_X_aff ℚ_[7]

private lemma laurentDeriv_eval2_poly {K : Type*} [Field K]
    (ι : ℚ_[7] →+* K) (yL : LaurentSeries K) (p : Polynomial ℚ_[7]) :
    laurentDeriv (p.eval₂ ((HahnSeries.C (Γ := ℤ)).comp ι) yL) =
      (Polynomial.derivative p).eval₂ ((HahnSeries.C (Γ := ℤ)).comp ι) yL * laurentDeriv yL := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    simp only [Polynomial.eval₂_add, Polynomial.derivative_add, laurentDeriv_add, ih1, ih2, add_mul]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rw [laurentDeriv_mul, RingHom.comp_apply, laurentDeriv_C, zero_mul, zero_add, laurentDeriv_pow]
    simp only [RingHom.comp_apply, map_mul, map_natCast]
    ring

private lemma laurentDeriv_qfPoly_one {K : Type*} [Field K] (x y : LaurentSeries K) :
    laurentDeriv (qfPoly x y 1) = qfDx x y 1 * laurentDeriv x + qfDy x y 1 * laurentDeriv y := by
  unfold qfPoly qfDx qfDy
  have h2 : laurentDeriv (2 : LaurentSeries K) = 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ)) 2]; exact laurentDeriv_C _
  have h3 : laurentDeriv (3 : LaurentSeries K) = 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ)) 3]; exact laurentDeriv_C _
  have hC2 : HahnSeries.C (Γ := ℤ) (2 : K) = 2 := map_ofNat _ 2
  have hC3 : HahnSeries.C (Γ := ℤ) (3 : K) = 3 := map_ofNat _ 3
  have hC4 : HahnSeries.C (Γ := ℤ) (4 : K) = 4 := map_ofNat _ 4
  simp only [laurentDeriv_add, laurentDeriv_sub, laurentDeriv_mul, laurentDeriv_pow,
    laurentDeriv_one, h2, h3, Nat.cast_ofNat, hC2, hC3, hC4]
  ring

private lemma laurentDeriv_of_jacAff {K : Type*} [Field K]
    (ι : ℚ_[7] →+* K) (ψ : Stage2.QfFuncField ℚ_[7] →+* LaurentSeries K) (ω : LaurentSeries K)
    (hC : ∀ c : ℚ_[7], ψ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C c))) = HahnSeries.C (ι c))
    (hdY : laurentDeriv (ψ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]))) =
      -ω * ψ (Stage2.Q_X_func ℚ_[7]))
    (hdX : laurentDeriv (ψ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]))) =
      ω * ψ Q_Y_func_Q7)
    (a : Stage2.QfAffRing ℚ_[7]) :
    laurentDeriv (ψ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a)) =
      ω * ψ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (jacAff a)) := by
  let pbA := AdjoinRoot.powerBasis' (Stage2.qfPolyY_monic ℚ_[7])
  have hdim : pbA.dim = 3 := by simp [pbA, Stage2.qfPolyY_natDegree]
  let p0 : Polynomial ℚ_[7] := pbA.basis.repr a ⟨0, by omega⟩
  let p1 : Polynomial ℚ_[7] := pbA.basis.repr a ⟨1, by omega⟩
  let p2 : Polynomial ℚ_[7] := pbA.basis.repr a ⟨2, by omega⟩
  have ha_eq : a = AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p0 +
      AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p1 * Stage2.affX ℚ_[7] +
      AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p2 * (Stage2.affX ℚ_[7]) ^ 2 := by
    have hsum := (pbA.basis.sum_repr a).symm
    have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr a i • pbA.basis i) =
        ∑ i : Fin 3, pbA.basis.repr a ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
      Finset.sum_equiv (finCongr hdim) (fun _ => by simp) (fun _ _ => rfl)
    rw [h3, Fin.sum_univ_three] at hsum
    have hgen : pbA.gen = Stage2.affX ℚ_[7] := AdjoinRoot.powerBasis'_gen (Stage2.qfPolyY_monic ℚ_[7])
    simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
  have hpoly : ∀ p : Polynomial ℚ_[7],
      ψ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p)) =
        p.eval₂ ((HahnSeries.C (Γ := ℤ)).comp ι)
          (ψ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]))) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 => simp only [map_add, Polynomial.eval₂_add, ih1, ih2]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, hC, RingHom.comp_apply]
      rfl
  conv_lhs => rw [ha_eq]
  have hC2 : HahnSeries.C (Γ := ℤ) (2 : K) = 2 := map_ofNat _ 2
  simp only [map_add, map_mul, map_pow, laurentDeriv_add, laurentDeriv_mul, laurentDeriv_pow,
    hpoly, laurentDeriv_eval2_poly, hdX, hdY, Nat.cast_ofNat, hC2]
  unfold jacAff; dsimp only [p0, p1, p2]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hpoly]
  change _ = ω * ((_ * ψ Q_Y_func_Q7) - _ * ψ (Stage2.Q_X_func ℚ_[7]))
  ring

private lemma laurentDeriv_dx_of_dy {K : Type*} [Field K]
    (ψ : Stage2.QfFuncField ℚ_[7] →+* LaurentSeries K) (ω : LaurentSeries K)
    (hdY : laurentDeriv (ψ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]))) =
      -ω * ψ (Stage2.Q_X_func ℚ_[7])) :
    laurentDeriv (ψ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]))) =
      ω * ψ Q_Y_func_Q7 := by
  let ι := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
  let xL := ψ (ι (Stage2.affX ℚ_[7]))
  let yL := ψ (ι (Stage2.affY ℚ_[7]))
  have hQ0 : qfPoly xL yL 1 = 0 := by
    have h := congrArg (ψ.comp ι) (Stage2.qfPoly_affX_affY ℚ_[7])
    simpa only [RingHom.comp_apply, Stage2.map_qfPoly, map_one, map_zero] using h
  have hdQ : qfDx xL yL 1 * laurentDeriv xL + qfDy xL yL 1 * laurentDeriv yL = 0 := by
    have hd := congrArg laurentDeriv hQ0
    rw [laurentDeriv_qfPoly_one, laurentDeriv_zero] at hd; exact hd
  have hQX : ψ (Stage2.Q_X_func ℚ_[7]) = qfDx xL yL 1 := by
    change (ψ.comp ι) (qfDx (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1) = _
    rw [Stage2.map_qfDx, map_one]; rfl
  have hQY : ψ Q_Y_func_Q7 = qfDy xL yL 1 := by
    change (ψ.comp ι) (qfDy (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1) = _
    rw [Stage2.map_qfDy, map_one]; rfl
  have hqx_ne : qfDx xL yL 1 ≠ 0 := by
    rw [← hQX]
    exact fun h0 => Stage2.Q_X_func_ne_zero ℚ_[7] (ψ.injective (h0.trans (map_zero _).symm))
  have hfac : qfDx xL yL 1 * (laurentDeriv xL - ω * qfDy xL yL 1) = 0 := by
    change laurentDeriv yL = -ω * ψ (Stage2.Q_X_func ℚ_[7]) at hdY
    rw [hdY, hQX] at hdQ; linear_combination hdQ
  rw [hQY]; exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hqx_ne)

theorem ptLaurentEmb_jacAff (Q : Disk11) (m : ℤ_[7]) (a : Stage2.QfAffRing ℚ_[7]) :
    laurentDeriv (ptLaurentEmb Q m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a)) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))) *
      ptLaurentEmb Q m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (jacAff a)) := by
  have hdY : laurentDeriv (ptLaurentEmb Q m
      (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]))) =
      -HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))) *
      ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) := by
    have h := ptLaurentEmb_omegaPull2_mul_Q_X Q m; linear_combination h
  refine laurentDeriv_of_jacAff (RingHom.id ℚ_[7]) (ptLaurentEmb Q m) _ ?_ hdY
    (laurentDeriv_dx_of_dy (ptLaurentEmb Q m) _ hdY) a
  intro c
  change ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C c))) = _
  rw [Stage2.affToFuncField_of]
  unfold ptLaurentEmb; dsimp only
  rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _

theorem infL1Emb_jacAff (a : Stage2.QfAffRing ℚ_[7]) :
    laurentDeriv (infL1Emb (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a)) =
      HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) *
      infL1Emb (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (jacAff a)) := by
  have hdY : laurentDeriv (infL1Emb (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]))) =
      -HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) * infL1Emb (Stage2.Q_X_func ℚ_[7]) := by
    have h := infL1_omega2_mul_Q_X; linear_combination h
  refine laurentDeriv_of_jacAff ofQ7AInfHom infL1Emb _ ?_ hdY
    (laurentDeriv_dx_of_dy infL1Emb _ hdY) a
  intro c
  change infL1Emb (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C c))) = _
  rw [Stage2.affToFuncField_of]
  unfold infL1Emb; dsimp only
  rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _

theorem jacAff_mul (a b : Stage2.QfAffRing ℚ_[7]) :
    jacAff (a * b) = jacAff a * b + a * jacAff b := by
  have hω_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec .P3).omegaPullPS 2))) ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hω0, _, _⟩ := disk_aff_ps_spec .P3 0 (by
      intro h0; rcases (evalPS_zPS_eq_zero_iff .P3 0).mp h0 with ⟨p, hQ, _⟩
      cases p <;> cases hQ)
    intro h0
    have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0
    rw [ofPS_coeff_zero, HahnSeries.coeff_zero] at hc; exact hω0 hc
  have h1 := ptLaurentEmb_jacAff .P3 0 (a * b)
  rw [map_mul, map_mul, laurentDeriv_mul, ptLaurentEmb_jacAff .P3 0 a, ptLaurentEmb_jacAff .P3 0 b] at h1
  have h2 : HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec .P3).omegaPullPS 2))) *
      ptLaurentEmb .P3 0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (jacAff (a * b))) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec .P3).omegaPullPS 2))) *
      ptLaurentEmb .P3 0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (jacAff a * b + a * jacAff b)) := by
    rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul]; linear_combination -h1
  have h3 := mul_left_cancel₀ hω_ne h2
  exact Stage2.affToFuncField_injective ℚ_[7] ((ptLaurentEmb .P3 0).injective h3)

/-- Global logarithmic derivative ratio `(df / f) / ω_2` in `QfFuncField ℚ_[7]`. -/
noncomputable def dlogRatio (f : Stage2.QfFuncField ℚ_[7]) : Stage2.QfFuncField ℚ_[7] :=
  if _ : f = 0 then 0 else
    let ex := IsFractionRing.div_surjective (A := Stage2.QfAffRing ℚ_[7]) f
    let a := Classical.choose ex
    let b := Classical.choose (Classical.choose_spec ex)
    let ι := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
    (ι (jacAff a) * ι b - ι a * ι (jacAff b)) / (ι a * ι b)

theorem dlogRatio_eq_of_div {f : Stage2.QfFuncField ℚ_[7]} (hf : f ≠ 0)
    (a b : Stage2.QfAffRing ℚ_[7]) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : f = algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a /
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) b) :
    let ι := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
    dlogRatio f = (ι (jacAff a) * ι b - ι a * ι (jacAff b)) / (ι a * ι b) := by
  intro ι
  unfold dlogRatio
  rw [dite_eq_right_iff.mpr (fun h0 => (hf h0).elim)]
  set ex := IsFractionRing.div_surjective (A := Stage2.QfAffRing ℚ_[7]) f
  set a0 := Classical.choose ex
  set b0 := Classical.choose (Classical.choose_spec ex)
  have hb0_mem : b0 ∈ nonZeroDivisors (Stage2.QfAffRing ℚ_[7]) :=
    (Classical.choose_spec (Classical.choose_spec ex)).1
  have hab0 : ι a0 / ι b0 = f := (Classical.choose_spec (Classical.choose_spec ex)).2
  have hb0_ne : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0_mem
  have ha0_ne : a0 ≠ 0 := fun h0 => hf (by rw [← hab0, h0, map_zero, zero_div])
  have hi_ne : ∀ u : Stage2.QfAffRing ℚ_[7], u ≠ 0 → ι u ≠ 0 := fun u hu h0 =>
    hu (Stage2.affToFuncField_injective ℚ_[7] (h0.trans (map_zero _).symm))
  have hcross_ff : ι (a0 * b) = ι (a * b0) := by
    rw [map_mul, map_mul]
    have h1 : ι a0 / ι b0 = ι a / ι b := hab0.trans h
    have hb0i := hi_ne b0 hb0_ne; have hbi := hi_ne b hb
    calc ι a0 * ι b = (ι a0 / ι b0 * ι b0) * ι b := by rw [div_mul_cancel₀ _ hb0i]
      _ = (ι a / ι b * ι b) * ι b0 := by rw [h1]; ring
      _ = ι a * ι b0 := by rw [div_mul_cancel₀ _ hbi]
  have hcross : a0 * b = a * b0 := Stage2.affToFuncField_injective ℚ_[7] hcross_ff
  have hd := congrArg (fun x => ι (jacAff x)) hcross
  rw [jacAff_mul, jacAff_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul] at hd
  have hne1 : ι a0 * ι b0 ≠ 0 := mul_ne_zero (hi_ne a0 ha0_ne) (hi_ne b0 hb0_ne)
  have hne2 : ι a * ι b ≠ 0 := mul_ne_zero (hi_ne a ha) (hi_ne b hb)
  change (ι (jacAff a0) * ι b0 - ι a0 * ι (jacAff b0)) / (ι a0 * ι b0) =
    (ι (jacAff a) * ι b - ι a * ι (jacAff b)) / (ι a * ι b)
  rw [div_eq_div_iff hne1 hne2]
  have hcross_m : ι a0 * ι b = ι a * ι b0 := by simpa only [map_mul] using hcross_ff
  linear_combination (ι a * ι b0) * hd - (ι (jacAff a) * ι b0 + ι a * ι (jacAff b0)) * hcross_m

theorem ptLaurentEmb_dlogRatio (Q : Disk11) (m : ℤ_[7]) {f : Stage2.QfFuncField ℚ_[7]} (hf : f ≠ 0) :
    ptLaurentEmb Q m (dlogRatio f) *
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))) =
      laurentDeriv (ptLaurentEmb Q m f) / ptLaurentEmb Q m f := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Stage2.QfAffRing ℚ_[7]) f
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha_ne : a ≠ 0 := fun h0 => hf (by rw [← hab, h0, map_zero, zero_div])
  rw [dlogRatio_eq_of_div hf a b ha_ne hb_ne hab.symm, ← hab]
  set ι := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
  have haL : ptLaurentEmb Q m (ι a) ≠ 0 := fun h0 =>
    ha_ne (Stage2.affToFuncField_injective ℚ_[7] ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm)))
  have hbL : ptLaurentEmb Q m (ι b) ≠ 0 := fun h0 =>
    hb_ne (Stage2.affToFuncField_injective ℚ_[7] ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm)))
  rw [map_div₀, map_sub, map_mul, map_mul, map_mul, map_div₀, laurentDeriv_div _ hbL,
    ptLaurentEmb_jacAff Q m a, ptLaurentEmb_jacAff Q m b]
  field_simp [haL, hbL]; dsimp only [ι]; ring

theorem infL1Emb_dlogRatio {f : Stage2.QfFuncField ℚ_[7]} (hf : f ≠ 0) :
    infL1Emb (dlogRatio f) * HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) =
      laurentDeriv (infL1Emb f) / infL1Emb f := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Stage2.QfAffRing ℚ_[7]) f
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha_ne : a ≠ 0 := fun h0 => hf (by rw [← hab, h0, map_zero, zero_div])
  rw [dlogRatio_eq_of_div hf a b ha_ne hb_ne hab.symm, ← hab]
  set ι := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
  have haL : infL1Emb (ι a) ≠ 0 := fun h0 =>
    ha_ne (Stage2.affToFuncField_injective ℚ_[7] (infL1Emb.injective (h0.trans (map_zero _).symm)))
  have hbL : infL1Emb (ι b) ≠ 0 := fun h0 =>
    hb_ne (Stage2.affToFuncField_injective ℚ_[7] (infL1Emb.injective (h0.trans (map_zero _).symm)))
  rw [map_div₀, map_sub, map_mul, map_mul, map_mul, map_div₀, laurentDeriv_div _ hbL,
    infL1Emb_jacAff a, infL1Emb_jacAff b]
  field_simp [haL, hbL]; dsimp only [ι]; ring

/-- Regularity of `dlogRatio f` at any finite place `w` where `ord_w(f) = 0`. -/
theorem ordAt_dlogRatio_nonneg_of_ord_zero
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing ℚ_[7]))
    (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hord : Stage2.ordAt (Stage2.Place.fin w) f = 0)
    (hd0 : dlogRatio f.val ≠ 0) :
    0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (dlogRatio f.val) hd0) := by
  have hnn : ∀ hf0 : f.val ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 f.val hf0) := fun hf0 => by
    have hu : Units.mk0 f.val hf0 = f := by ext; rfl
    rw [hu, hord]
  obtain ⟨a, b, hb_notMem, hbf⟩ := Stage2.exists_denom_notMem_of_ordAt_fin_nonneg w hnn
  have hb_ne : b ≠ 0 := fun h0 => hb_notMem (h0 ▸ w.asIdeal.zero_mem)
  have hbi_ne : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) b ≠ 0 :=
    fun h0 => hb_ne (Stage2.affToFuncField_injective ℚ_[7] (h0.trans (map_zero _).symm))
  have hf_eq : f.val = algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a /
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) b := by
    rw [eq_div_iff hbi_ne, mul_comm]; exact hbf
  have ha_ne : a ≠ 0 := fun h0 => f.ne_zero (by rw [hf_eq, h0, map_zero, zero_div])
  have hai_ne : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a ≠ 0 :=
    fun h0 => ha_ne (Stage2.affToFuncField_injective ℚ_[7] (h0.trans (map_zero _).symm))
  have ha_notMem : a ∉ w.asIdeal := by
    intro ha_mem
    have hmult_b : multiplicity w.asIdeal (Ideal.span ({b} : Set (Stage2.QfAffRing ℚ_[7]))) = 0 := by
      by_contra hpos
      have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime)
        (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hb_ne)
      have hd := (hfm.pow_dvd_iff_le_multiplicity).mpr (show 1 ≤ multiplicity _ _ by omega)
      rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hd
      exact hb_notMem hd
    have hmult_a : 1 ≤ multiplicity w.asIdeal (Ideal.span ({a} : Set (Stage2.QfAffRing ℚ_[7]))) := by
      have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime)
        (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp ha_ne)
      exact (hfm.pow_dvd_iff_le_multiplicity).mp (by
        rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact ha_mem)
    have hfu : f = Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a) hai_ne /
        Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) b) hbi_ne := by
      ext; exact hf_eq
    rw [hfu, Stage2.ordAt_div, Stage2.ordAt_fin_algebraMap w ha_ne, Stage2.ordAt_fin_algebraMap w hb_ne,
      hmult_b] at hord
    omega
  have hab_notMem : a * b ∉ w.asIdeal := fun hmem =>
    (w.isPrime.mem_or_mem hmem).elim ha_notMem hb_notMem
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha_ne hb_ne
  let numAff : Stage2.QfAffRing ℚ_[7] := jacAff a * b - a * jacAff b
  have hd_eq : dlogRatio f.val =
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) numAff /
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (a * b) := by
    rw [dlogRatio_eq_of_div f.ne_zero a b ha_ne hb_ne hf_eq]
    simp only [numAff, map_sub, map_mul]
  have hnum_ff_ne : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) numAff ≠ 0 :=
    fun hz => hd0 (by rw [hd_eq, hz, zero_div])
  have hnum_ne : numAff ≠ 0 := fun hz => hnum_ff_ne (by rw [hz, map_zero])
  have hab_ff_ne : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (a * b) ≠ 0 :=
    fun hz => hab_ne (Stage2.affToFuncField_injective ℚ_[7] (hz.trans (map_zero _).symm))
  have hu : Units.mk0 (dlogRatio f.val) hd0 =
      Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) numAff) hnum_ff_ne /
      Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (a * b)) hab_ff_ne := by
    ext; exact hd_eq
  rw [hu, Stage2.ordAt_div, Stage2.ordAt_fin_algebraMap w hnum_ne, Stage2.ordAt_fin_algebraMap w hab_ne]
  have hmult0 : multiplicity w.asIdeal (Ideal.span ({a * b} : Set (Stage2.QfAffRing ℚ_[7]))) = 0 := by
    by_contra hpos
    have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime)
      (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hab_ne)
    have hd := (hfm.pow_dvd_iff_le_multiplicity).mpr (show 1 ≤ multiplicity _ _ by omega)
    rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hd
    exact hab_notMem hd
  rw [hmult0]; omega

/-! ## Section 2: Global Raw Third-Kind Ratio `rRaw` -/

/-- Global rational function `C_norm / L_sec` on `Q_f(ℚ_[7])` for `(Q₁, m₁, m₀)`. -/
noncomputable def rRaw (Q₁ : Disk11) (m₁ m₀ : ℤ_[7]) : Stage2.QfFuncField ℚ_[7] :=
  let S₁ := diskSpec Q₁
  let x := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])
  let y := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])
  let uvw := toUVW S₁.chart x y 1
  (normConic S₁ m₁ m₀).eval (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7])) uvw.1 uvw.2.1 /
    secantLineHom (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7])) S₁ m₁ m₀ x y 1

private lemma secantLine_aff_ne_zero (Q₁ : Disk11) (m₁ m₀ : ℤ_[7]) :
    secantLineHom (algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7])) (diskSpec Q₁) m₁ m₀
      (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1 ≠ 0 := by
  intro h0
  have h1 := congrArg (infL1Emb ∘ algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])) h0
  simp only [Function.comp_apply, map_zero] at h1
  have hz_ne : HahnSeries.ofPowerSeries ℤ AInfQ7 zInfPS ≠ 0 := fun hz =>
    not_isUnit_zero (ofPS_injective (hz.trans (map_zero _).symm) ▸ isUnit_zInfPS)
  have hc : ∀ c : ℤ_[7], infL1Emb (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7]) c)) =
      HahnSeries.ofPowerSeries ℤ AInfQ7 (PowerSeries.C (ofQ7AInfHom (algebraMap ℤ_[7] ℚ_[7] c))) := fun c => by
    rw [affToFuncField_algebraMap_Z7, infL1Emb_algebraMap_Z7]
  have hhom : infL1Emb (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (secantLineHom (algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7])) (diskSpec Q₁) m₁ m₀
        (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1)) =
      HahnSeries.ofPowerSeries ℤ AInfQ7
        (secantLineHom (PowerSeries.C.comp (ofQ7AInfHom.comp (algebraMap ℤ_[7] ℚ_[7])))
          (diskSpec Q₁) m₁ m₀ xInfPS yInfPS zInfPS) /
      HahnSeries.ofPowerSeries ℤ AInfQ7 zInfPS := by
    cases hch : (diskSpec Q₁).chart <;>
      (simp only [secantLineHom, toUVW, hch, map_sub, map_mul, map_one, infL1Emb_affX, infL1Emb_affY, hc,
        RingHom.comp_apply]; field_simp [hz_ne])
  rw [hhom, div_eq_zero_iff] at h1
  have hps0 : secantLineHom (PowerSeries.C.comp (ofQ7AInfHom.comp (algebraMap ℤ_[7] ℚ_[7])))
      (diskSpec Q₁) m₁ m₀ xInfPS yInfPS zInfPS = 0 :=
    ofPS_injective ((h1.resolve_right hz_ne).trans (map_zero _).symm)
  have hser0 := congrArg (fun p : PowerSeries AInfQ7 => PowerSeries.coeff 0 p) hps0
  rw [map_zero] at hser0
  have hx0 : PowerSeries.coeff 0 xInfPS = xSer2Z7.s0.coeQ7 := by
    have h := congrArg Ser5Q7.s0 toSer5Q7_xInfPS
    change PowerSeries.coeff 0 xInfPS = ofAInfQ7 xSer.s0 at h
    rw [h]; exact (coeQ7_ofAInfZ7 xSer.s0 isZ7Integral_xSer.1).symm
  have hy0 : PowerSeries.coeff 0 yInfPS = ySer2Z7.s0.coeQ7 := by
    have h := congrArg Ser5Q7.s0 toSer5Q7_yInfPS
    change PowerSeries.coeff 0 yInfPS = ofAInfQ7 ySer.s0 at h
    rw [h]; exact (coeQ7_ofAInfZ7 ySer.s0 isZ7Integral_ySer.1).symm
  have hz0 : PowerSeries.coeff 0 zInfPS = zSer2Z7.s0.coeQ7 := by
    have h := congrArg Ser5Q7.s0 toSer5Q7_zInfPS
    change PowerSeries.coeff 0 zInfPS = ofAInfQ7 zSer.s0 at h
    rw [h]; exact (coeQ7_ofAInfZ7 zSer.s0 isZ7Integral_zSer.1).symm
  have hZ0 : (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q₁) m₁ m₀ xSer2Z7 ySer2Z7 zSer2Z7).s0 = 0 := by
    apply AInfZ7.coeQ7_injective; rw [AInfZ7.coeQ7_zero]
    have hofZ : ∀ c : ℤ_[7], (Ser2Z7.ofZ7Hom c).s0.coeQ7 = ofQ7AInfHom (algebraMap ℤ_[7] ℚ_[7] c) := fun c => by
      change (Ser2Z7.ofZ7 c).s0.coeQ7 = AInfQ7.ofQ7 (c : ℚ_[7])
      apply AInfQ7.ext <;> simp [Ser2Z7.ofZ7, Ser2Z7.ofAInf, AInfZ7.ofZ7, AInfZ7.coeQ7, AInfQ7.ofQ7]
    cases hch : (diskSpec Q₁).chart <;>
      (simp only [secantLineHom, toUVW, hch, Ser2Z7.sub_s0, Ser2Z7.mul_s0,
        AInfZ7.coeQ7_sub, AInfZ7.coeQ7_mul, hofZ, ← hx0, ← hy0, ← hz0]
       simp only [secantLineHom, toUVW, hch, map_sub, PowerSeries.coeff_C_mul, RingHom.comp_apply] at hser0
       exact hser0)
  apply secantLine_inf_ne_zero Q₁ m₁ m₀
  rw [hZ0]; apply AInfF7.ext <;> simp [toAInfF7]

private lemma bFactor_aff_ne_zero (Q₁ : Disk11) (m₁ m₀ : ℤ_[7]) :
    let S₁ := diskSpec Q₁
    let uvw := toUVW S₁.chart (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1
    (uvw.2.1 - algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramV m₁) * uvw.1) *
    (uvw.2.1 - algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramV m₀) * uvw.1) ≠ 0 := by
  intro S₁ uvw h0
  have h1 := congrArg (ptLaurentEmb Q₁ 0 ∘ algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])) h0
  simp only [Function.comp_apply, map_zero] at h1
  let φ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
  have hz_ne : φ S₁.zPS ≠ 0 := by simpa [φ, S₁, shiftPS_zero] using disk_zPS_shift_Q7_ne_zero Q₁ 0
  have hc : ∀ c : ℤ_[7], ptLaurentEmb Q₁ 0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7]) c)) = φ (PowerSeries.C c) := fun c => by
    rw [affToFuncField_algebraMap_Z7, ptLaurentEmb_algebraMap_Z7, shiftPS_zero]; rfl
  have hx : ptLaurentEmb Q₁ 0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])) =
      φ S₁.xPS / φ S₁.zPS := by simpa [φ, S₁, shiftPS_zero] using ptLaurentEmb_affX Q₁ 0
  have hy : ptLaurentEmb Q₁ 0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) =
      φ S₁.yPS / φ S₁.zPS := by simpa [φ, S₁, shiftPS_zero] using ptLaurentEmb_affY Q₁ 0
  have hB_ps : ∀ m : ℤ_[7],
      (toUVW S₁.chart S₁.xPS S₁.yPS S₁.zPS).2.1 - PowerSeries.C (S₁.paramV m) * (toUVW S₁.chart S₁.xPS S₁.yPS S₁.zPS).1 =
        PowerSeries.X - PowerSeries.C (7 * m) := fun m => by
    cases hch : S₁.chart <;>
      simp [toUVW, DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW, DiskSpec.paramV, hch]
  have hval : ptLaurentEmb Q₁ 0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      ((uvw.2.1 - algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramV m₁) * uvw.1) *
       (uvw.2.1 - algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramV m₀) * uvw.1))) =
      φ ((PowerSeries.X - PowerSeries.C (7 * m₁)) * (PowerSeries.X - PowerSeries.C (7 * m₀))) / (φ S₁.zPS) ^ 2 := by
    rw [map_mul, ← hB_ps m₁, ← hB_ps m₀]
    dsimp only [uvw]
    cases hch : S₁.chart <;>
      (simp only [toUVW, map_mul, map_sub, map_one, hx, hy, hc]; field_simp [hz_ne])
  rw [hval, div_eq_zero_iff] at h1
  have hprod0 := h1.resolve_right (pow_ne_zero 2 hz_ne)
  have hps0 : PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
      ((PowerSeries.X - PowerSeries.C (7 * m₁)) * (PowerSeries.X - PowerSeries.C (7 * m₀))) = 0 :=
    ofPS_injective (hprod0.trans (map_zero _).symm)
  have hc2 := congrArg (PowerSeries.coeff 2) hps0
  rw [map_zero, PowerSeries.coeff_map] at hc2
  have hc2_one : PowerSeries.coeff 2 ((PowerSeries.X - PowerSeries.C (7 * m₁)) * (PowerSeries.X - PowerSeries.C (7 * m₀))) = 1 := by
    rw [show (PowerSeries.X - PowerSeries.C (7 * m₁)) * (PowerSeries.X - PowerSeries.C (7 * m₀)) =
      PowerSeries.X ^ 2 - PowerSeries.C (7 * m₁ + 7 * m₀) * PowerSeries.X + PowerSeries.C ((7 * m₁) * (7 * m₀)) by
        simp only [map_add, map_mul]; ring]
    rw [map_add, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_C]
    simp
  rw [hc2_one, map_one] at hc2; exact one_ne_zero hc2

/-- Dual-chart identity for `rRaw Q₁ m₁ m₀` in `QfFuncField ℚ_[7]`. -/
theorem rRaw_eq_dual_chart (Q₁ : Disk11) (m₁ m₀ : ℤ_[7]) :
    let S₁ := diskSpec Q₁
    let x := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])
    let y := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])
    let uvw := toUVW S₁.chart x y 1
    let φ := algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7])
    rRaw Q₁ m₁ m₀ =
      φ (S₁.sign * (7 * (m₁ - m₀))) *
        (chartDeg4 S₁.chart).cubicH φ (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀) uvw.1 uvw.2.1 uvw.2.2 /
      ((uvw.2.1 - φ (S₁.paramV m₁) * uvw.1) * (uvw.2.1 - φ (S₁.paramV m₀) * uvw.1)) := by
  intro S₁ x y uvw φ
  have hQ0 : qfPoly x y 1 = 0 := by
    have h := congrArg (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])) (Stage2.qfPoly_affX_affY ℚ_[7])
    simpa only [Stage2.map_qfPoly, map_one, map_zero] using h
  have hsec := qfPoly_eq_secant_mul_H_add_B_mul_C φ S₁ m₁ m₀ x y 1
  rw [hQ0] at hsec
  have hL_ne : secantLineHom φ S₁ m₁ m₀ x y 1 ≠ 0 := by
    have h := secantLine_aff_ne_zero Q₁ m₁ m₀
    intro h0; apply h; apply Stage2.affToFuncField_injective ℚ_[7]
    rw [map_zero]; convert h0 using 1
    change algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) _ = _
    dsimp only [S₁, x, y, φ]
    cases hch : (diskSpec Q₁).chart <;>
      simp [secantLineHom, toUVW, hch, affToFuncField_algebraMap_Z7]
  have hB_ne : (uvw.2.1 - φ (S₁.paramV m₁) * uvw.1) * (uvw.2.1 - φ (S₁.paramV m₀) * uvw.1) ≠ 0 := by
    have h := bFactor_aff_ne_zero Q₁ m₁ m₀
    intro h0; apply h; apply Stage2.affToFuncField_injective ℚ_[7]
    rw [map_zero]; convert h0 using 1
    change algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) _ = _
    dsimp only [S₁, uvw, x, y, φ]
    cases hch : (diskSpec Q₁).chart <;>
      simp [toUVW, affToFuncField_algebraMap_Z7]
  unfold rRaw; dsimp only
  rw [normConic_eval, div_eq_div_iff hL_ne hB_ne]
  have hneg : φ (-S₁.sign * (7 * (m₁ - m₀))) = -φ (S₁.sign * (7 * (m₁ - m₀))) := by
    rw [show -S₁.sign * (7 * (m₁ - m₀)) = -(S₁.sign * (7 * (m₁ - m₀))) by ring, map_neg]
  rw [hneg]
  linear_combination φ (S₁.sign * (7 * (m₁ - m₀))) * hsec

/-- Regularity of `rRaw Q₁ m₁ m₀` at every finite place `w` outside `{diskParamPt Q₁ m₁, diskParamPt Q₁ m₀}`! -/
theorem ordAt_rRaw_nonneg_of_ne_poles (Q₁ : Disk11) (m₁ m₀ : ℤ_[7])
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing ℚ_[7]))
    (hne1 : Stage2.Place.fin w ≠ Stage2.ptPlace (diskParamPt Q₁ m₁))
    (hne0 : Stage2.Place.fin w ≠ Stage2.ptPlace (diskParamPt Q₁ m₀))
    (hr0 : rRaw Q₁ m₁ m₀ ≠ 0) :
    0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (rRaw Q₁ m₁ m₀) hr0) := by
  let S₁ := diskSpec Q₁
  let ι := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
  let φA := algebraMap ℤ_[7] (Stage2.QfAffRing ℚ_[7])
  let uvwA := toUVW S₁.chart (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1
  let L_aff : Stage2.QfAffRing ℚ_[7] := secantLineHom φA S₁ m₁ m₀ (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1
  let B_aff : Stage2.QfAffRing ℚ_[7] :=
    (uvwA.2.1 - φA (S₁.paramV m₁) * uvwA.1) * (uvwA.2.1 - φA (S₁.paramV m₀) * uvwA.1)
  have hord_of_div : ∀ (num den : Stage2.QfAffRing ℚ_[7]), den ∉ w.asIdeal →
      rRaw Q₁ m₁ m₀ = ι num / ι den →
      0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (rRaw Q₁ m₁ m₀) hr0) := by
    intro num den hden hdiv
    have hden_ne : den ≠ 0 := fun h0 => hden (h0 ▸ w.asIdeal.zero_mem)
    have hden_ff : ι den ≠ 0 := fun h0 => hden_ne (Stage2.affToFuncField_injective ℚ_[7] (h0.trans (map_zero _).symm))
    have hnum_ff : ι num ≠ 0 := fun h0 => hr0 (by rw [hdiv, h0, zero_div])
    have hnum_ne : num ≠ 0 := fun h0 => hnum_ff (by rw [h0, map_zero])
    have hu : Units.mk0 (rRaw Q₁ m₁ m₀) hr0 = Units.mk0 (ι num) hnum_ff / Units.mk0 (ι den) hden_ff := by
      ext; exact hdiv
    rw [hu, Stage2.ordAt_div, Stage2.ordAt_fin_algebraMap w hnum_ne, Stage2.ordAt_fin_algebraMap w hden_ne]
    have hmult0 : multiplicity w.asIdeal (Ideal.span ({den} : Set (Stage2.QfAffRing ℚ_[7]))) = 0 := by
      by_contra hpos
      have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime)
        (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hden_ne)
      have hd := (hfm.pow_dvd_iff_le_multiplicity).mpr (show 1 ≤ multiplicity _ _ by omega)
      rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hd
      exact hden hd
    rw [hmult0]; omega
  by_cases hL : L_aff ∉ w.asIdeal
  · refine hord_of_div ((normConic S₁ m₁ m₀).eval φA uvwA.1 uvwA.2.1) L_aff hL ?_
    unfold rRaw; dsimp only [L_aff, uvwA, ι, φA, S₁]
    cases hch : (diskSpec Q₁).chart <;>
      simp [QuadForm2.eval, secantLineHom, toUVW, hch, affToFuncField_algebraMap_Z7]
  · push Not at hL
    have hB : B_aff ∉ w.asIdeal := by
      intro hB_mem
      have hstep : ∀ (m : ℤ_[7]),
          secantA S₁ m₁ m₀ * S₁.paramV m + secantB S₁ m₁ m₀ = S₁.paramW m →
          uvwA.2.1 - φA (S₁.paramV m) * uvwA.1 ∈ w.asIdeal →
          Stage2.Place.fin w = Stage2.ptPlace (diskParamPt Q₁ m) := by
        intro m hinc hv_mem
        have hw_mem : uvwA.2.2 - φA (S₁.paramW m) * uvwA.1 ∈ w.asIdeal := by
          have heq : uvwA.2.2 - φA (S₁.paramW m) * uvwA.1 =
              L_aff + φA (secantA S₁ m₁ m₀) * (uvwA.2.1 - φA (S₁.paramV m) * uvwA.1) := by
            rw [← hinc, map_add, map_mul]; dsimp only [L_aff, secantLineHom, uvwA]; ring
          rw [heq]; exact w.asIdeal.add_mem hL (Ideal.mul_mem_left _ _ hv_mem)
        have h1_not : (1 : Stage2.QfAffRing ℚ_[7]) ∉ w.asIdeal := w.isPrime.one_notMem
        have hparam := S₁.toUVW_param m
        have hz_ne : evalPS (7 * m) (dvd_mul_right 7 m) S₁.zPS ≠ 0 := by
          intro hz0
          have hzm : (S₁.param m).2.2 = 0 := hz0
          cases hch : S₁.chart
          · have hwm0 : S₁.paramW m = 0 := by
              have h := congrArg (fun p => p.2.2) hparam
              simpa [toUVW, hch, hzm] using h.symm
            rw [hwm0, map_zero, zero_mul, sub_zero] at hw_mem
            exact h1_not (by simpa [uvwA, toUVW, hch] using hw_mem)
          · have hvm0 : S₁.paramV m = 0 := by
              have h := congrArg (fun p => p.2.1) hparam
              simpa [toUVW, hch, hzm] using h.symm
            rw [hvm0, map_zero, zero_mul, sub_zero] at hv_mem
            exact h1_not (by simpa [uvwA, toUVW, hch] using hv_mem)
          · have hvm0 : S₁.paramV m = 0 := by
              have h := congrArg (fun p => p.2.1) hparam
              simpa [toUVW, hch, hzm] using h.symm
            rw [hvm0, map_zero, zero_mul, sub_zero] at hv_mem
            exact h1_not (by simpa [uvwA, toUVW, hch] using hv_mem)
        obtain ⟨_, _, hQ0, _, _, _, _, _, _, _, _, _, hpl⟩ := disk_aff_ps_spec Q₁ m hz_ne
        rw [hpl]
        congr 1
        let x0 : ℚ_[7] := ((evalPS (7 * m) (dvd_mul_right 7 m) S₁.xPS : ℤ_[7]) : ℚ_[7]) /
          ((evalPS (7 * m) (dvd_mul_right 7 m) S₁.zPS : ℤ_[7]) : ℚ_[7])
        let y0 : ℚ_[7] := ((evalPS (7 * m) (dvd_mul_right 7 m) S₁.yPS : ℤ_[7]) : ℚ_[7]) /
          ((evalPS (7 * m) (dvd_mul_right 7 m) S₁.zPS : ℤ_[7]) : ℚ_[7])
        have hxy_mem : Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0 ∈ w.asIdeal ∧
            Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal := by
          have hzQ_ne : ((evalPS (7 * m) (dvd_mul_right 7 m) S₁.zPS : ℤ_[7]) : ℚ_[7]) ≠ 0 :=
            fun h0 => hz_ne (PadicInt.coe_inj.mp h0)
          have hφA : ∀ c : ℤ_[7], φA c = algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (c : ℚ_[7]) := fun c =>
            IsScalarTower.algebraMap_apply ℤ_[7] ℚ_[7] (Stage2.QfAffRing ℚ_[7]) c
          cases hch : S₁.chart
          · have hxm : evalPS (7 * m) (dvd_mul_right 7 m) S₁.xPS = 1 := by
              have h := congrArg (fun p => p.1) hparam; simpa [toUVW, hch, DiskSpec.param] using h
            have hym : evalPS (7 * m) (dvd_mul_right 7 m) S₁.yPS = S₁.paramV m := by
              have h := congrArg (fun p => p.2.1) hparam; simpa [toUVW, hch, DiskSpec.param] using h
            have hzm : evalPS (7 * m) (dvd_mul_right 7 m) S₁.zPS = S₁.paramW m := by
              have h := congrArg (fun p => p.2.2) hparam; simpa [toUVW, hch, DiskSpec.param] using h
            simp only [uvwA, toUVW, hch, hφA] at hv_mem hw_mem
            have hx_mem : Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0 ∈ w.asIdeal := by
              have h1 := Ideal.mul_mem_left w.asIdeal
                (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (-((S₁.paramW m : ℤ_[7]) : ℚ_[7])⁻¹)) hw_mem
              have heq : algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (-((S₁.paramW m : ℤ_[7]) : ℚ_[7])⁻¹) *
                  (1 - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramW m : ℚ_[7]) * Stage2.affX ℚ_[7]) =
                  Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0 := by
                have hzmQ : ((S₁.paramW m : ℤ_[7]) : ℚ_[7]) ≠ 0 := by rwa [← hzm]
                have hx0_eq : x0 = ((S₁.paramW m : ℤ_[7]) : ℚ_[7])⁻¹ := by simp [x0, hxm, hzm]
                rw [hx0_eq, mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel₀ hzmQ]
                simp only [map_neg, map_one]; ring
              rwa [heq] at h1
            have hy_mem : Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal := by
              have h1 := w.asIdeal.add_mem hv_mem
                (Ideal.mul_mem_left w.asIdeal (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramV m : ℚ_[7])) hx_mem)
              have heq : (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramV m : ℚ_[7]) * Stage2.affX ℚ_[7]) +
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramV m : ℚ_[7]) *
                    (Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0) =
                  Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 := by
                have hy0_eq : y0 = (S₁.paramV m : ℚ_[7]) * x0 := by simp [x0, y0, hxm, hym, div_eq_mul_inv]
                rw [hy0_eq, map_mul]; ring
              rwa [heq] at h1
            exact ⟨hx_mem, hy_mem⟩
          · have hxm : evalPS (7 * m) (dvd_mul_right 7 m) S₁.xPS = 1 := by
              have h := congrArg (fun p => p.1) hparam; simpa [toUVW, hch, DiskSpec.param] using h
            have hzm : evalPS (7 * m) (dvd_mul_right 7 m) S₁.zPS = S₁.paramV m := by
              have h := congrArg (fun p => p.2.1) hparam; simpa [toUVW, hch, DiskSpec.param] using h
            have hym : evalPS (7 * m) (dvd_mul_right 7 m) S₁.yPS = S₁.paramW m := by
              have h := congrArg (fun p => p.2.2) hparam; simpa [toUVW, hch, DiskSpec.param] using h
            simp only [uvwA, toUVW, hch, hφA] at hv_mem hw_mem
            have hx_mem : Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0 ∈ w.asIdeal := by
              have h1 := Ideal.mul_mem_left w.asIdeal
                (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (-((S₁.paramV m : ℤ_[7]) : ℚ_[7])⁻¹)) hv_mem
              have heq : algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (-((S₁.paramV m : ℤ_[7]) : ℚ_[7])⁻¹) *
                  (1 - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramV m : ℚ_[7]) * Stage2.affX ℚ_[7]) =
                  Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0 := by
                have hzmQ : ((S₁.paramV m : ℤ_[7]) : ℚ_[7]) ≠ 0 := by rwa [← hzm]
                have hx0_eq : x0 = ((S₁.paramV m : ℤ_[7]) : ℚ_[7])⁻¹ := by simp [x0, hxm, hzm]
                rw [hx0_eq, mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel₀ hzmQ]
                simp only [map_neg, map_one]; ring
              rwa [heq] at h1
            have hy_mem : Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal := by
              have h1 := w.asIdeal.add_mem hw_mem
                (Ideal.mul_mem_left w.asIdeal (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramW m : ℚ_[7])) hx_mem)
              have heq : (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramW m : ℚ_[7]) * Stage2.affX ℚ_[7]) +
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramW m : ℚ_[7]) *
                    (Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0) =
                  Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 := by
                have hy0_eq : y0 = (S₁.paramW m : ℚ_[7]) * x0 := by simp [x0, y0, hxm, hym, div_eq_mul_inv]
                rw [hy0_eq, map_mul]; ring
              rwa [heq] at h1
            exact ⟨hx_mem, hy_mem⟩
          · have hym : evalPS (7 * m) (dvd_mul_right 7 m) S₁.yPS = 1 := by
              have h := congrArg (fun p => p.1) hparam; simpa [toUVW, hch, DiskSpec.param] using h
            have hzm : evalPS (7 * m) (dvd_mul_right 7 m) S₁.zPS = S₁.paramV m := by
              have h := congrArg (fun p => p.2.1) hparam; simpa [toUVW, hch, DiskSpec.param] using h
            have hxm : evalPS (7 * m) (dvd_mul_right 7 m) S₁.xPS = S₁.paramW m := by
              have h := congrArg (fun p => p.2.2) hparam; simpa [toUVW, hch, DiskSpec.param] using h
            simp only [uvwA, toUVW, hch, hφA] at hv_mem hw_mem
            have hy_mem : Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal := by
              have h1 := Ideal.mul_mem_left w.asIdeal
                (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (-((S₁.paramV m : ℤ_[7]) : ℚ_[7])⁻¹)) hv_mem
              have heq : algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (-((S₁.paramV m : ℤ_[7]) : ℚ_[7])⁻¹) *
                  (1 - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramV m : ℚ_[7]) * Stage2.affY ℚ_[7]) =
                  Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 := by
                have hzmQ : ((S₁.paramV m : ℤ_[7]) : ℚ_[7]) ≠ 0 := by rwa [← hzm]
                have hy0_eq : y0 = ((S₁.paramV m : ℤ_[7]) : ℚ_[7])⁻¹ := by simp [y0, hym, hzm]
                rw [hy0_eq, mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel₀ hzmQ]
                simp only [map_neg, map_one]; ring
              rwa [heq] at h1
            have hx_mem : Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0 ∈ w.asIdeal := by
              have h1 := w.asIdeal.add_mem hw_mem
                (Ideal.mul_mem_left w.asIdeal (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramW m : ℚ_[7])) hy_mem)
              have heq : (Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramW m : ℚ_[7]) * Stage2.affY ℚ_[7]) +
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (S₁.paramW m : ℚ_[7]) *
                    (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0) =
                  Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0 := by
                have hx0_eq : x0 = (S₁.paramW m : ℚ_[7]) * y0 := by simp [x0, y0, hxm, hym, div_eq_mul_inv]
                rw [hx0_eq, map_mul]; ring
              rwa [heq] at h1
            exact ⟨hx_mem, hy_mem⟩
        let w0 := Stage2.affPtSpectrum x0 y0 hQ0
        have hle : w0.asIdeal ≤ w.asIdeal := by
          intro r hr
          have hev0 : Stage2.evAffPt x0 y0 hQ0 r = 0 := hr
          have hsub_mem : r - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Stage2.evAffPt x0 y0 hQ0 r) ∈ w.asIdeal := by
            let pbA := AdjoinRoot.powerBasis' (Stage2.qfPolyY_monic ℚ_[7])
            have hdim : pbA.dim = 3 := by simp [pbA, Stage2.qfPolyY_natDegree]
            let p0 : Polynomial ℚ_[7] := pbA.basis.repr r ⟨0, by omega⟩
            let p1 : Polynomial ℚ_[7] := pbA.basis.repr r ⟨1, by omega⟩
            let p2 : Polynomial ℚ_[7] := pbA.basis.repr r ⟨2, by omega⟩
            have hr_eq : r = AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p0 +
                AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p1 * Stage2.affX ℚ_[7] +
                AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p2 * (Stage2.affX ℚ_[7]) ^ 2 := by
              have hsum := (pbA.basis.sum_repr r).symm
              have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr r i • pbA.basis i) =
                  ∑ i : Fin 3, pbA.basis.repr r ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
                Finset.sum_equiv (finCongr hdim) (fun _ => by simp) (fun _ _ => rfl)
              rw [h3, Fin.sum_univ_three] at hsum
              have hgen : pbA.gen = Stage2.affX ℚ_[7] := AdjoinRoot.powerBasis'_gen (Stage2.qfPolyY_monic ℚ_[7])
              simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
            have hpoly_sub : ∀ p : Polynomial ℚ_[7],
                AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p -
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p.eval y0) ∈ w.asIdeal := fun p => by
              have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C y0)
              rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
              have hmap := congrArg (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7])) hdiv
              rw [map_add, map_mul, map_sub] at hmap
              have hC_eq : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C (p.eval y0)) =
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p.eval y0) := rfl
              have hC_y0 : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C y0) =
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 := rfl
              have hX_y : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X = Stage2.affY ℚ_[7] := rfl
              rw [hC_eq, hC_y0, hX_y] at hmap
              have heq : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p -
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p.eval y0) =
                  (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0) *
                    AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (p /ₘ (Polynomial.X - Polynomial.C y0)) := by
                linear_combination -hmap
              rw [heq]; exact Ideal.mul_mem_right _ _ hxy_mem.2
            have hev_p : ∀ p : Polynomial ℚ_[7],
                Stage2.evAffPt x0 y0 hQ0 (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p) = p.eval y0 := fun p => by
              induction p using Polynomial.induction_on' with
              | add q1 q2 ih1 ih2 => simp [map_add, ih1, ih2]
              | monomial k c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
                  Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
                change Stage2.evAffPt x0 y0 hQ0 (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) c) *
                    Stage2.evAffPt x0 y0 hQ0 (Stage2.affY ℚ_[7]) ^ k = c * y0 ^ k
                rw [AlgHom.commutes, Stage2.evAffPt_affY]; rfl
            have hev_r : Stage2.evAffPt x0 y0 hQ0 r = p0.eval y0 + p1.eval y0 * x0 + p2.eval y0 * x0 ^ 2 := by
              rw [hr_eq, map_add, map_add, map_mul, map_mul, map_pow, hev_p, hev_p, hev_p, Stage2.evAffPt_affX]
            rw [hev_r, hr_eq]
            have hdecomp :
                (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p0 +
                  AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p1 * Stage2.affX ℚ_[7] +
                  AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p2 * Stage2.affX ℚ_[7] ^ 2) -
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p0.eval y0 + p1.eval y0 * x0 + p2.eval y0 * x0 ^ 2) =
                (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p0 - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p0.eval y0)) +
                (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p1 - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p1.eval y0)) * Stage2.affX ℚ_[7] +
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p1.eval y0) * (Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0) +
                (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p2 - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p2.eval y0)) * Stage2.affX ℚ_[7] ^ 2 +
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (p2.eval y0) *
                  (Stage2.affX ℚ_[7] + algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0) *
                  (Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x0) := by
              simp only [map_add, map_mul, map_pow]; ring
            rw [hdecomp]
            exact w.asIdeal.add_mem (w.asIdeal.add_mem (w.asIdeal.add_mem (w.asIdeal.add_mem
              (hpoly_sub p0) (Ideal.mul_mem_right _ _ (hpoly_sub p1)))
              (Ideal.mul_mem_left _ _ hxy_mem.1))
              (Ideal.mul_mem_right _ _ (hpoly_sub p2)))
              (Ideal.mul_mem_left _ _ hxy_mem.1)
          rw [hev0, map_zero, sub_zero] at hsub_mem; exact hsub_mem
        have hmax : w0.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w0.ne_bot w0.isPrime
        exact IsDedekindDomain.HeightOneSpectrum.ext (hmax.eq_of_le w.isPrime.ne_top hle).symm
      rcases w.isPrime.mem_or_mem hB_mem with h1 | h0
      · exact hne1 (hstep m₁ (secant_incidence_left S₁ m₁ m₀) h1)
      · exact hne0 (hstep m₀ (secant_incidence_right S₁ m₁ m₀) h0)
    refine hord_of_div
      (φA (S₁.sign * (7 * (m₁ - m₀))) *
        (chartDeg4 S₁.chart).cubicH φA (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀) uvwA.1 uvwA.2.1 uvwA.2.2)
      B_aff hB ?_
    rw [rRaw_eq_dual_chart]
    dsimp only [B_aff, uvwA, ι, φA, S₁]
    cases hch : (diskSpec Q₁).chart <;>
      simp [Deg4Form.cubicH, toUVW, affToFuncField_algebraMap_Z7]

/-- Pullback of `rRaw Q₁ m₁ m₀ * ω_2` onto a DISJOINT disk `Q₂ ≠ Q₁` equals `rawThirdKindPullPS`! -/
theorem ptLaurentEmb_rRaw_mul_omega2_disj (Q₁ : Disk11) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (m : ℤ_[7]) :
    ptLaurentEmb Q₂ m (rRaw Q₁ m₁ m₀) *
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q₂).omegaPullPS 2))) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (rawThirdKindPullPS Q₁ m₁ m₀ Q₂ hne))) := by
  let S₁ := diskSpec Q₁; let S₂ := diskSpec Q₂
  let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
  have hz_ne : ψ S₂.zPS ≠ 0 := disk_zPS_shift_Q7_ne_zero Q₂ m
  have hL_ps_ne : ψ (secantLineHom PowerSeries.C S₁ m₁ m₀ S₂.xPS S₂.yPS S₂.zPS) ≠ 0 := by
    intro h0
    have h1 : PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
        (shiftPS m (secantLineHom PowerSeries.C S₁ m₁ m₀ S₂.xPS S₂.yPS S₂.zPS)) = 0 :=
      ofPS_injective (h0.trans (map_zero _).symm)
    have h2 : shiftPS m (secantLineHom PowerSeries.C S₁ m₁ m₀ S₂.xPS S₂.yPS S₂.zPS) = 0 := by
      apply PowerSeries.ext; intro n
      exact PadicInt.coe_inj.mp (by simpa using congrArg (PowerSeries.coeff n) h1)
    have h3 := congrArg (shiftPS (-m)) h2
    rw [shiftPS_neg_cancel, map_zero] at h3
    exact secantLinePS_ne_zero Q₁ Q₂ hne m₁ m₀ h3
  have hc : ∀ c : ℤ_[7], ptLaurentEmb Q₂ m (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]) c) =
      ψ (PowerSeries.C c) := fun c => ptLaurentEmb_algebraMap_Z7 Q₂ m c
  have hx : ptLaurentEmb Q₂ m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])) =
      ψ S₂.xPS / ψ S₂.zPS := ptLaurentEmb_affX Q₂ m
  have hy : ptLaurentEmb Q₂ m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) =
      ψ S₂.yPS / ψ S₂.zPS := ptLaurentEmb_affY Q₂ m
  have hrel := congrArg ψ (secantLine_mul_rawThirdKindPullPS Q₁ m₁ m₀ Q₂ hne)
  rw [map_mul] at hrel
  have hnum_eq : ptLaurentEmb Q₂ m (rRaw Q₁ m₁ m₀) * ψ (S₂.omegaPullPS 2) =
      ψ ((normConic S₁ m₁ m₀).eval PowerSeries.C (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1
          (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 * (PowerSeries.C S₂.sign * S₂.invDQPS)) /
        ψ (secantLineHom PowerSeries.C S₁ m₁ m₀ S₂.xPS S₂.yPS S₂.zPS) := by
    unfold rRaw; dsimp only
    have hω2 : S₂.omegaPullPS 2 = (PowerSeries.C S₂.sign * S₂.invDQPS) * S₂.zPS := by
      dsimp only [DiskSpec.omegaPullPS]; ring
    rw [hω2, map_mul, map_div₀]
    change (ptLaurentEmb Q₂ m ((normConic S₁ m₁ m₀).eval (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]))
          (toUVW S₁.chart _ _ 1).1 (toUVW S₁.chart _ _ 1).2.1) /
        ptLaurentEmb Q₂ m (secantLineHom (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7])) S₁ m₁ m₀ _ _ 1)) *
        (ψ (PowerSeries.C S₂.sign * S₂.invDQPS) * ψ S₂.zPS) = _
    cases hch : S₁.chart <;>
      (simp only [QuadForm2.eval, secantLineHom, toUVW, hch, map_add, map_sub, map_mul, map_pow, map_one,
        hx, hy, hc]; field_simp [hz_ne, hL_ps_ne])
  change ptLaurentEmb Q₂ m (rRaw Q₁ m₁ m₀) * ψ (S₂.omegaPullPS 2) = ψ (rawThirdKindPullPS Q₁ m₁ m₀ Q₂ hne)
  rw [hnum_eq, ← hrel, mul_div_cancel_left₀ _ hL_ps_ne]

/-- **Own-Disk Residue & Pole Cancellation for `rRaw`**:
On its own disk `Q₁`, for ANY `m : ℤ_[7]`,
`ptLaurentEmb Q₁ m (rRaw Q₁ m₁ m₀) * ofPSQ (shiftPS m ω2) - (1 / (T + 7*(m - m₁)) - 1 / (T + 7*(m - m₀)))`
is a HOLOMORPHIC power series in `ofPSQ`! -/
theorem ptLaurentEmb_rRaw_mul_omega2_own (Q₁ : Disk11) (m₁ m₀ m : ℤ_[7]) :
    ∃ h : PowerSeries ℚ_[7],
      ptLaurentEmb Q₁ m (rRaw Q₁ m₁ m₀) *
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q₁).omegaPullPS 2))) -
      ((HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m₁)))))⁻¹ -
       (HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m₀)))))⁻¹) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] h := by
  let S₁ := diskSpec Q₁
  let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
  by_cases hmeq : m₁ = m₀
  · subst hmeq
    refine ⟨0, ?_⟩
    have hr0 : rRaw Q₁ m₁ m₁ = 0 := by
      unfold rRaw; dsimp only; rw [normConic_eval]; simp
    rw [hr0, map_zero, zero_mul, sub_self, sub_self, map_zero]
  · let uvwPS := toUVW S₁.chart S₁.xPS S₁.yPS S₁.zPS
    let G : PowerSeries ℤ_[7] :=
      (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀)
        uvwPS.1 uvwPS.2.1 uvwPS.2.2 * S₁.invDQPS
    have hevG : ∀ n : ℤ_[7],
        (n = m₁ ∨ n = m₀) → evalPS (7 * n) (dvd_mul_right 7 n) (G - 1) = 0 := by
      intro n hn
      have hinc : secantA S₁ m₁ m₀ * S₁.paramV n + secantB S₁ m₁ m₀ = S₁.paramW n :=
        hn.elim (fun h => h ▸ secant_incidence_left S₁ m₁ m₀) (fun h => h ▸ secant_incidence_right S₁ m₁ m₀)
      have hcub_eq : (chartDeg4 S₁.chart).cubicH (RingHom.id ℤ_[7]) (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀)
          1 (S₁.paramV n) (S₁.paramW n) =
          evalPS (7 * n) (dvd_mul_right 7 n) (S₁.dQImpPS S₁.xPS S₁.yPS S₁.zPS) := by
        have hparam := S₁.toUVW_param n
        have hv1 : PowerSeries.C (S₁.paramV n) - PowerSeries.C (S₁.paramV m₁) * 1 = 0 ∨
            PowerSeries.C (S₁.paramV n) - PowerSeries.C (S₁.paramV m₀) * 1 = 0 :=
          hn.elim (fun h => Or.inl (by rw [h, mul_one, sub_self])) (fun h => Or.inr (by rw [h, mul_one, sub_self]))
        have hB0 : (PowerSeries.C (S₁.paramV n) - PowerSeries.C (S₁.paramV m₁) * (1 : PowerSeries ℤ_[7])) *
            (PowerSeries.C (S₁.paramV n) - PowerSeries.C (S₁.paramV m₀) * 1) = 0 :=
          hv1.elim (fun h => by rw [h, zero_mul]) (fun h => by rw [h, mul_zero])
        have hsecX : (PowerSeries.C (S₁.paramW n) + PowerSeries.X) -
            PowerSeries.C (secantA S₁ m₁ m₀) * PowerSeries.C (S₁.paramV n) -
            PowerSeries.C (secantB S₁ m₁ m₀) * 1 = PowerSeries.X := by
          rw [mul_one, ← map_mul, ← hinc, map_add]; ring
        have hc0_cub : PowerSeries.coeff 0 ((chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀)
            1 (PowerSeries.C (S₁.paramV n)) (PowerSeries.C (S₁.paramW n) + PowerSeries.X)) =
            (chartDeg4 S₁.chart).cubicH (RingHom.id ℤ_[7]) (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀)
              1 (S₁.paramV n) (S₁.paramW n) := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]
          simp [Deg4Form.cubicH]
        cases hch : S₁.chart
        · rw [hch] at hc0_cub
          have h := qfPoly_eq_secant_mul_H_add_B_mul_C PowerSeries.C S₁ m₁ m₀
            (1 : PowerSeries ℤ_[7]) (PowerSeries.C (S₁.paramV n)) (PowerSeries.C (S₁.paramW n) + PowerSeries.X)
          simp only [toUVW, secantLineHom, hch, hB0, zero_mul, add_zero, hsecX] at h
          have hc1 := congrArg (PowerSeries.coeff 1) h
          rw [PowerSeries.coeff_succ_X_mul, hc0_cub] at hc1
          have hder := congrArg (PowerSeries.coeff 0)
            (psDeriv_qfPoly (1 : PowerSeries ℤ_[7]) (PowerSeries.C (S₁.paramV n)) (PowerSeries.C (S₁.paramW n) + PowerSeries.X))
          rw [psDeriv_one, psDeriv_C, psDeriv_add, psDeriv_C, psDeriv_X, mul_zero, mul_zero, zero_add,
            zero_add, zero_add, mul_one, coeff_psDeriv, Nat.cast_one, one_mul] at hder
          have hc0_dz : PowerSeries.coeff 0 (qfDz (1 : PowerSeries ℤ_[7]) (PowerSeries.C (S₁.paramV n))
              (PowerSeries.C (S₁.paramW n) + PowerSeries.X)) = qfDz 1 (S₁.paramV n) (S₁.paramW n) := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, Stage2.map_qfDz]; simp
          rw [hc0_dz] at hder
          have hp_eq : S₁.param n = (1, S₁.paramV n, S₁.paramW n) := by simpa [toUVW, hch] using hparam
          have hev_dq : evalPS (7 * n) (dvd_mul_right 7 n) (S₁.dQImpPS S₁.xPS S₁.yPS S₁.zPS) =
              qfDz 1 (S₁.paramV n) (S₁.paramW n) := by
            simp only [DiskSpec.dQImpPS, hch, Stage2.map_qfDz]
            change qfDz (S₁.param n).1 (S₁.param n).2.1 (S₁.param n).2.2 = _; rw [hp_eq]
          rw [hev_dq, ← hder, hc1]
        · rw [hch] at hc0_cub
          have h := qfPoly_eq_secant_mul_H_add_B_mul_C PowerSeries.C S₁ m₁ m₀
            (1 : PowerSeries ℤ_[7]) (PowerSeries.C (S₁.paramW n) + PowerSeries.X) (PowerSeries.C (S₁.paramV n))
          simp only [toUVW, secantLineHom, hch, hB0, zero_mul, add_zero, hsecX] at h
          have hc1 := congrArg (PowerSeries.coeff 1) h
          rw [PowerSeries.coeff_succ_X_mul, hc0_cub] at hc1
          have hder := congrArg (PowerSeries.coeff 0)
            (psDeriv_qfPoly (1 : PowerSeries ℤ_[7]) (PowerSeries.C (S₁.paramW n) + PowerSeries.X) (PowerSeries.C (S₁.paramV n)))
          rw [psDeriv_one, psDeriv_C, psDeriv_add, psDeriv_C, psDeriv_X, mul_zero, mul_zero, zero_add,
            zero_add, add_zero, mul_one, coeff_psDeriv, Nat.cast_one, one_mul] at hder
          have hc0_dy : PowerSeries.coeff 0 (qfDy (1 : PowerSeries ℤ_[7]) (PowerSeries.C (S₁.paramW n) + PowerSeries.X)
              (PowerSeries.C (S₁.paramV n))) = qfDy 1 (S₁.paramW n) (S₁.paramV n) := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, Stage2.map_qfDy]; simp
          rw [hc0_dy] at hder
          have hp_eq : (S₁.param n).1 = 1 ∧ (S₁.param n).2.2 = S₁.paramV n ∧ (S₁.param n).2.1 = S₁.paramW n := by
            simpa [toUVW, hch, Prod.mk.injEq] using hparam
          have hev_dq : evalPS (7 * n) (dvd_mul_right 7 n) (S₁.dQImpPS S₁.xPS S₁.yPS S₁.zPS) =
              qfDy 1 (S₁.paramW n) (S₁.paramV n) := by
            simp only [DiskSpec.dQImpPS, hch, Stage2.map_qfDy]
            change qfDy (S₁.param n).1 (S₁.param n).2.1 (S₁.param n).2.2 = _
            rw [hp_eq.1, hp_eq.2.1, hp_eq.2.2]
          rw [hev_dq, ← hder, hc1]
        · rw [hch] at hc0_cub
          have h := qfPoly_eq_secant_mul_H_add_B_mul_C PowerSeries.C S₁ m₁ m₀
            (PowerSeries.C (S₁.paramW n) + PowerSeries.X) (1 : PowerSeries ℤ_[7]) (PowerSeries.C (S₁.paramV n))
          simp only [toUVW, secantLineHom, hch, hB0, zero_mul, add_zero, hsecX] at h
          have hc1 := congrArg (PowerSeries.coeff 1) h
          rw [PowerSeries.coeff_succ_X_mul, hc0_cub] at hc1
          have hder := congrArg (PowerSeries.coeff 0)
            (psDeriv_qfPoly (PowerSeries.C (S₁.paramW n) + PowerSeries.X) (1 : PowerSeries ℤ_[7]) (PowerSeries.C (S₁.paramV n)))
          rw [psDeriv_one, psDeriv_C, psDeriv_add, psDeriv_C, psDeriv_X, mul_zero, mul_zero, zero_add, add_zero, add_zero,
            mul_one, coeff_psDeriv, Nat.cast_one, one_mul] at hder
          have hc0_dx : PowerSeries.coeff 0 (qfDx (PowerSeries.C (S₁.paramW n) + PowerSeries.X) (1 : PowerSeries ℤ_[7])
              (PowerSeries.C (S₁.paramV n))) = qfDx (S₁.paramW n) 1 (S₁.paramV n) := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, Stage2.map_qfDx]; simp
          rw [hc0_dx] at hder
          have hp_eq : (S₁.param n).2.1 = 1 ∧ (S₁.param n).2.2 = S₁.paramV n ∧ (S₁.param n).1 = S₁.paramW n := by
            simpa [toUVW, hch, Prod.mk.injEq] using hparam
          have hev_dq : evalPS (7 * n) (dvd_mul_right 7 n) (S₁.dQImpPS S₁.xPS S₁.yPS S₁.zPS) =
              qfDx (S₁.paramW n) 1 (S₁.paramV n) := by
            simp only [DiskSpec.dQImpPS, hch, Stage2.map_qfDx]
            change qfDx (S₁.param n).1 (S₁.param n).2.1 (S₁.param n).2.2 = _
            rw [hp_eq.1, hp_eq.2.1, hp_eq.2.2]
          rw [hev_dq, ← hder, hc1]
      have hinv := congrArg (evalPS (7 * n) (dvd_mul_right 7 n)) S₁.invDQPS_mul
      rw [map_mul, map_one] at hinv
      have hGev : evalPS (7 * n) (dvd_mul_right 7 n) G =
          evalPS (7 * n) (dvd_mul_right 7 n) (S₁.dQImpPS S₁.xPS S₁.yPS S₁.zPS) *
            evalPS (7 * n) (dvd_mul_right 7 n) S₁.invDQPS := by
        dsimp only [G]
        rw [map_mul, ← hcub_eq]
        congr 1
        have hp := S₁.toUVW_param n
        have hu1 : evalPS (7 * n) (dvd_mul_right 7 n) uvwPS.1 = 1 := by
          cases hch : S₁.chart <;> simp only [uvwPS, toUVW, hch] <;>
            (have h := congrArg (fun p => p.1) hp; simpa [toUVW, hch, DiskSpec.param] using h)
        have hv1 : evalPS (7 * n) (dvd_mul_right 7 n) uvwPS.2.1 = S₁.paramV n := by
          cases hch : S₁.chart <;> simp only [uvwPS, toUVW, hch] <;>
            (have h := congrArg (fun p => p.2.1) hp; simpa [toUVW, hch, DiskSpec.param] using h)
        have hw1 : evalPS (7 * n) (dvd_mul_right 7 n) uvwPS.2.2 = S₁.paramW n := by
          cases hch : S₁.chart <;> simp only [uvwPS, toUVW, hch] <;>
            (have h := congrArg (fun p => p.2.2) hp; simpa [toUVW, hch, DiskSpec.param] using h)
        simp only [Deg4Form.cubicH, map_add, map_mul, map_pow, evalPS_C, hu1, hv1, hw1]; rfl
      rw [map_sub, map_one, hGev, mul_comm, hinv, sub_self]
    have hdvd1 : ∃ q1 : PowerSeries ℤ_[7], G - 1 = (PowerSeries.X - PowerSeries.C (7 * m₁)) * q1 := by
      let gs := shiftPS m₁ (G - 1)
      have hgs0 : PowerSeries.coeff 0 gs = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; exact hevG m₁ (Or.inl rfl)
      let q1s : PowerSeries ℤ_[7] := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) gs
      have hgs_eq : gs = PowerSeries.X * q1s := by
        apply PowerSeries.ext; intro k; cases k with
        | zero => simp [hgs0]
        | succ r => rw [PowerSeries.coeff_succ_X_mul]; simp [q1s]
      refine ⟨shiftPS (-m₁) q1s, ?_⟩
      have h1 := congrArg (shiftPS (-m₁)) hgs_eq
      rw [shiftPS_neg_cancel, map_mul, shiftPS_X] at h1
      rw [h1]; congr 1; rw [mul_neg, map_neg]; ring
    rcases hdvd1 with ⟨q1, hq1⟩
    have hq1_ev : evalPS (7 * m₀) (dvd_mul_right 7 m₀) q1 = 0 := by
      have h0 := hevG m₀ (Or.inr rfl)
      rw [hq1, map_mul, map_sub, evalPS_X, evalPS_C] at h0
      have hne7 : (7 : ℤ_[7]) * m₀ - 7 * m₁ ≠ 0 := by
        rw [← mul_sub]; exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hmeq))
      exact (mul_eq_zero.mp h0).resolve_left hne7
    have hdvd2 : ∃ q2 : PowerSeries ℤ_[7], q1 = (PowerSeries.X - PowerSeries.C (7 * m₀)) * q2 := by
      let q1s := shiftPS m₀ q1
      have hq1s0 : PowerSeries.coeff 0 q1s = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; exact hq1_ev
      let q2s : PowerSeries ℤ_[7] := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) q1s
      have hq1s_eq : q1s = PowerSeries.X * q2s := by
        apply PowerSeries.ext; intro k; cases k with
        | zero => simp [hq1s0]
        | succ r => rw [PowerSeries.coeff_succ_X_mul]; simp [q2s]
      refine ⟨shiftPS (-m₀) q2s, ?_⟩
      have h1 := congrArg (shiftPS (-m₀)) hq1s_eq
      rw [shiftPS_neg_cancel, map_mul, shiftPS_X] at h1
      rw [h1]; congr 1; rw [mul_neg, map_neg]; ring
    rcases hdvd2 with ⟨q2, hq2⟩
    have hG_sub : G - 1 = (PowerSeries.X - PowerSeries.C (7 * m₁)) * (PowerSeries.X - PowerSeries.C (7 * m₀)) * q2 := by
      rw [hq1, hq2]; ring
    refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (PowerSeries.C (7 * (m₁ - m₀)) * q2)), ?_⟩
    have hz_ne : ψ S₁.zPS ≠ 0 := disk_zPS_shift_Q7_ne_zero Q₁ m
    have hc : ∀ c : ℤ_[7], ptLaurentEmb Q₁ m (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]) c) =
        ψ (PowerSeries.C c) := fun c => ptLaurentEmb_algebraMap_Z7 Q₁ m c
    have hx : ptLaurentEmb Q₁ m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])) =
        ψ S₁.xPS / ψ S₁.zPS := ptLaurentEmb_affX Q₁ m
    have hy : ptLaurentEmb Q₁ m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) =
        ψ S₁.yPS / ψ S₁.zPS := ptLaurentEmb_affY Q₁ m
    have hlin_sh : ∀ n : ℤ_[7],
        shiftPS m (PowerSeries.X - PowerSeries.C (7 * n)) = PowerSeries.X + PowerSeries.C (7 * (m - n)) := fun n => by
      rw [map_sub, shiftPS_X, shiftPS_C, add_sub_assoc, ← map_sub, ← mul_sub]
    have hlin_ne : ∀ n : ℤ_[7],
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - n)))) ≠ 0 := fun n h0 => by
      have hc1 := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 1) h0
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, ofPS_coeff_nat, HahnSeries.coeff_zero, PowerSeries.coeff_map,
        map_add, PowerSeries.coeff_X, PowerSeries.coeff_C] at hc1
      simp at hc1
    have hB_ps : ∀ n : ℤ_[7],
        uvwPS.2.1 - PowerSeries.C (S₁.paramV n) * uvwPS.1 = PowerSeries.X - PowerSeries.C (7 * n) := fun n => by
      cases hch : S₁.chart <;>
        simp [uvwPS, toUVW, DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW, DiskSpec.paramV, hch]
    have hsign2 : S₁.sign * S₁.sign = 1 := by
      cases hch : S₁.chart <;> simp [DiskSpec.sign, hch]
    have hrRaw_val : ptLaurentEmb Q₁ m (rRaw Q₁ m₁ m₀) * ψ (S₁.omegaPullPS 2) =
        ψ (PowerSeries.C (7 * (m₁ - m₀)) * G) /
          (ψ (PowerSeries.X - PowerSeries.C (7 * m₁)) * ψ (PowerSeries.X - PowerSeries.C (7 * m₀))) := by
      rw [rRaw_eq_dual_chart]
      have hω2 : S₁.omegaPullPS 2 = PowerSeries.C S₁.sign * S₁.zPS * S₁.invDQPS := rfl
      rw [hω2, map_div₀ (ptLaurentEmb Q₁ m), map_mul (ptLaurentEmb Q₁ m), map_mul (ptLaurentEmb Q₁ m),
        map_mul ψ (PowerSeries.C S₁.sign * S₁.zPS), map_mul ψ (PowerSeries.C S₁.sign), ← hB_ps m₁, ← hB_ps m₀]
      have hL1 : ψ (uvwPS.2.1 - PowerSeries.C (S₁.paramV m₁) * uvwPS.1) ≠ 0 := by
        rw [hB_ps m₁]; change HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m _)) ≠ 0
        rw [hlin_sh m₁]; exact hlin_ne m₁
      have hL0 : ψ (uvwPS.2.1 - PowerSeries.C (S₁.paramV m₀) * uvwPS.1) ≠ 0 := by
        rw [hB_ps m₀]; change HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m _)) ≠ 0
        rw [hlin_sh m₀]; exact hlin_ne m₀
      have hsc_eq : ψ (PowerSeries.C (S₁.sign * (7 * (m₁ - m₀)))) * ψ (PowerSeries.C S₁.sign) =
          ψ (PowerSeries.C (7 * (m₁ - m₀))) := by
        rw [← map_mul, ← map_mul, show S₁.sign * (7 * (m₁ - m₀)) * S₁.sign = (S₁.sign * S₁.sign) * (7 * (m₁ - m₀)) by ring,
          hsign2, one_mul]
      dsimp only [G]
      rw [map_mul ψ (PowerSeries.C (7 * (m₁ - m₀))), map_mul ψ _ S₁.invDQPS, ← hsc_eq]
      let uvwF := toUVW S₁.chart
        (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]))
        (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) 1
      have huvw : ptLaurentEmb Q₁ m uvwF.1 = ψ uvwPS.1 / ψ S₁.zPS ∧
          ptLaurentEmb Q₁ m uvwF.2.1 = ψ uvwPS.2.1 / ψ S₁.zPS ∧
          ptLaurentEmb Q₁ m uvwF.2.2 = ψ uvwPS.2.2 / ψ S₁.zPS := by
        cases hch : S₁.chart <;>
          simp only [uvwF, uvwPS, toUVW, hch, hx, hy, map_one, div_self hz_ne, and_self]
      have hcub_emb : ptLaurentEmb Q₁ m ((chartDeg4 S₁.chart).cubicH (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]))
            (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀) uvwF.1 uvwF.2.1 uvwF.2.2) =
          ψ ((chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀)
            uvwPS.1 uvwPS.2.1 uvwPS.2.2) / (ψ S₁.zPS) ^ 3 := by
        have hhom_deg3 : ∀ (F : Deg4Form ℤ_[7]) (a b : ℤ_[7]) (u v w z : LaurentSeries ℚ_[7]), z ≠ 0 →
            F.cubicH (ψ.comp PowerSeries.C) a b (u / z) (v / z) (w / z) =
            F.cubicH (ψ.comp PowerSeries.C) a b u v w / z ^ 3 := fun F a b u v w z hz => by
          dsimp only [Deg4Form.cubicH]; field_simp [hz]
        have hmap_H : ptLaurentEmb Q₁ m ((chartDeg4 S₁.chart).cubicH (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]))
              (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀) uvwF.1 uvwF.2.1 uvwF.2.2) =
            (chartDeg4 S₁.chart).cubicH (ψ.comp PowerSeries.C) (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀)
              (ψ uvwPS.1 / ψ S₁.zPS) (ψ uvwPS.2.1 / ψ S₁.zPS) (ψ uvwPS.2.2 / ψ S₁.zPS) := by
          simp only [Deg4Form.cubicH, map_add, map_mul, map_pow, hc, huvw.1, huvw.2.1, huvw.2.2, RingHom.comp_apply]
        have hmap_H2 : ψ ((chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀)
              uvwPS.1 uvwPS.2.1 uvwPS.2.2) =
            (chartDeg4 S₁.chart).cubicH (ψ.comp PowerSeries.C) (secantA S₁ m₁ m₀) (secantB S₁ m₁ m₀)
              (ψ uvwPS.1) (ψ uvwPS.2.1) (ψ uvwPS.2.2) := by
          simp only [Deg4Form.cubicH, map_add, map_mul, map_pow, RingHom.comp_apply]
        rw [hmap_H, hmap_H2, hhom_deg3 _ _ _ _ _ _ _ hz_ne]
      have hden_emb : ∀ k : ℤ_[7],
          ptLaurentEmb Q₁ m (uvwF.2.1 - algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]) (S₁.paramV k) * uvwF.1) =
          ψ (uvwPS.2.1 - PowerSeries.C (S₁.paramV k) * uvwPS.1) / ψ S₁.zPS := fun k => by
        rw [map_sub, map_mul, map_sub, map_mul, hc, huvw.1, huvw.2.1]; field_simp [hz_ne]
      rw [hc, hcub_emb, hden_emb m₁, hden_emb m₀]
      field_simp [hz_ne, hL1, hL0]; dsimp only [S₁]; ring
    change ptLaurentEmb Q₁ m (rRaw Q₁ m₁ m₀) * ψ (S₁.omegaPullPS 2) - _ = ψ (PowerSeries.C (7 * (m₁ - m₀)) * q2)
    rw [hrRaw_val]
    set X1 := HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m₁))))
    set X0 := HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m₀))))
    have hX1_eq : ψ (PowerSeries.X - PowerSeries.C (7 * m₁)) = X1 := by
      change HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m _)) = _
      rw [hlin_sh m₁]
    have hX0_eq : ψ (PowerSeries.X - PowerSeries.C (7 * m₀)) = X0 := by
      change HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m _)) = _
      rw [hlin_sh m₀]
    have hdiff_X : X0 - X1 = ψ (PowerSeries.C (7 * (m₁ - m₀))) := by
      rw [← hX1_eq, ← hX0_eq, ← map_sub]
      congr 1; rw [show (PowerSeries.X - PowerSeries.C (7 * m₀)) - (PowerSeries.X - PowerSeries.C (7 * m₁)) =
        PowerSeries.C (7 * m₁) - PowerSeries.C (7 * m₀) by ring, ← map_sub, ← mul_sub]
    have hG_ψ : ψ G = 1 + X1 * X0 * ψ q2 := by
      have h := congrArg ψ hG_sub
      rw [map_sub, map_one, map_mul ψ _ q2, map_mul ψ (PowerSeries.X - PowerSeries.C (7 * m₁)), hX1_eq, hX0_eq] at h
      linear_combination h
    rw [hX1_eq, hX0_eq, map_mul ψ _ G, map_mul ψ _ q2, hG_ψ]
    have hne1 : X1 ≠ 0 := hlin_ne m₁
    have hne0 : X0 ≠ 0 := hlin_ne m₀
    field_simp [hne1, hne0]
    rw [← hdiff_X]; ring

end BdmtvSplitCartan13.Stage4
