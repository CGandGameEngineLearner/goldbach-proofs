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
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTDiff

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Exactness Theorem for Tiny Principal Divisors

Truncates `infL1Emb` to `Ser2Q7` at `L₁ = 0`, proves the holomorphic difference
`Δ_func ∈ Stage2.rrSpace (1 • Stage2.H_Z ℚ_[7])`, identifies its coefficients via
`grt_logTrunc_eta` + `inf_log_residue_eq_cupInf2Z7`, and proves the universal
**Exactness Theorem for Tiny Principal Divisors** (`exactness_tiny_principal`).
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical
open Filter

private noncomputable def toSer2Q7 : PowerSeries AInfQ7 →+* Ser2Q7 where
  toFun f := ⟨PowerSeries.coeff 0 f, PowerSeries.coeff 1 f⟩
  map_one' := by apply Ser2Q7.ext <;> simp [PowerSeries.coeff_one]
  map_mul' a b := by
    apply Ser2Q7.ext
    · simp [ps_coeff_mul_eq_sum]
    · simp [ps_coeff_mul_eq_sum, Finset.sum_range_succ]
  map_zero' := by apply Ser2Q7.ext <;> simp
  map_add' a b := by apply Ser2Q7.ext <;> simp

private lemma toSer2Q7_xInfPS : toSer2Q7 xInfPS = Ser2Z7.coeQ7 xSer2Z7 := by
  have h5 := toSer5Q7_xInfPS
  have h0 := congrArg Ser5Q7.s0 h5; have h1 := congrArg Ser5Q7.s1 h5
  apply Ser2Q7.ext
  · exact h0.trans (coeQ7_ofAInfZ7 xSer.s0 isZ7Integral_xSer.1).symm
  · exact h1.trans (coeQ7_ofAInfZ7 xSer.s1 isZ7Integral_xSer.2.1).symm

private lemma toSer2Q7_yInfPS : toSer2Q7 yInfPS = Ser2Z7.coeQ7 ySer2Z7 := by
  have h5 := toSer5Q7_yInfPS
  have h0 := congrArg Ser5Q7.s0 h5; have h1 := congrArg Ser5Q7.s1 h5
  apply Ser2Q7.ext
  · exact h0.trans (coeQ7_ofAInfZ7 ySer.s0 isZ7Integral_ySer.1).symm
  · exact h1.trans (coeQ7_ofAInfZ7 ySer.s1 isZ7Integral_ySer.2.1).symm

private lemma toSer2Q7_zInfPS : toSer2Q7 zInfPS = Ser2Z7.coeQ7 zSer2Z7 := by
  have h5 := toSer5Q7_zInfPS
  have h0 := congrArg Ser5Q7.s0 h5; have h1 := congrArg Ser5Q7.s1 h5
  apply Ser2Q7.ext
  · exact h0.trans (coeQ7_ofAInfZ7 zSer.s0 isZ7Integral_zSer.1).symm
  · exact h1.trans (coeQ7_ofAInfZ7 zSer.s1 isZ7Integral_zSer.2.1).symm

private lemma toSer2Q7_invDQInfPS : toSer2Q7 invDQInfPS = Ser2Z7.coeQ7 invDQSer2Z7 := by
  have h5 := toSer5Q7_invDQInfPS
  have h0 := congrArg Ser5Q7.s0 h5; have h1 := congrArg Ser5Q7.s1 h5
  apply Ser2Q7.ext
  · exact h0.trans (coeQ7_ofAInfZ7 invDQSer.s0 isZ7Integral_invDQSer.1).symm
  · exact h1.trans (coeQ7_ofAInfZ7 invDQSer.s1 isZ7Integral_invDQSer.2.1).symm

private lemma cupInf2Q7_add (u v : Ser2Q7) (j : Fin 3) :
    cupInf2Q7 (u + v) j = cupInf2Q7 u j + cupInf2Q7 v j := by
  unfold cupInf2Q7
  have hsc : ∀ (c : ℚ_[7]) (a b : AInfQ7), AInfQ7.scale c (a + b) = AInfQ7.scale c a + AInfQ7.scale c b :=
    fun _ _ _ => by apply AInfQ7.ext <;> simp [AInfQ7.scale] <;> ring
  simp only [Ser2Q7.sum_s0, Ser2Q7.sum_s1, add_mul, hsc]
  have hrew : u.s0 * ofAInfQ7 (etaSer j).s1 + v.s0 * ofAInfQ7 (etaSer j).s1 +
      (AInfQ7.scale (1 / 2) (u.s1 * ofAInfQ7 (etaSer j).s0) + AInfQ7.scale (1 / 2) (v.s1 * ofAInfQ7 (etaSer j).s0)) =
      (u.s0 * ofAInfQ7 (etaSer j).s1 + AInfQ7.scale (1 / 2) (u.s1 * ofAInfQ7 (etaSer j).s0)) +
      (v.s0 * ofAInfQ7 (etaSer j).s1 + AInfQ7.scale (1 / 2) (v.s1 * ofAInfQ7 (etaSer j).s0)) := by ring
  rw [hrew, AInfQ7.trace_add]

private lemma cupInf2Q7_sub (u v : Ser2Q7) (j : Fin 3) :
    cupInf2Q7 (u - v) j = cupInf2Q7 u j - cupInf2Q7 v j := by
  have h := cupInf2Q7_add (u - v) v j; rw [sub_add_cancel] at h; linear_combination -h

private lemma cupInf2Q7_ofQ7_mul (c : ℚ_[7]) (u : Ser2Q7) (j : Fin 3) :
    cupInf2Q7 (Ser2Q7.ofQ7 c * u) j = c * cupInf2Q7 u j := by
  unfold cupInf2Q7
  have hmul : ∀ x : AInfQ7, AInfQ7.ofQ7 c * x = AInfQ7.scale c x := fun x => by
    apply AInfQ7.ext <;>
      simp [AInfQ7.ofQ7, AInfQ7.scale, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  have hsc_mul : ∀ x y : AInfQ7, AInfQ7.scale c x * y = AInfQ7.scale c (x * y) := fun _ _ => by
    apply AInfQ7.ext <;>
      simp [AInfQ7.scale, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;> ring
  have hsc_comm : ∀ a b : ℚ_[7], ∀ x : AInfQ7, AInfQ7.scale a (AInfQ7.scale b x) = AInfQ7.scale b (AInfQ7.scale a x) :=
    fun _ _ _ => by apply AInfQ7.ext <;> simp [AInfQ7.scale] <;> ring
  have hsc_add : ∀ x y : AInfQ7, AInfQ7.scale c (x + y) = AInfQ7.scale c x + AInfQ7.scale c y :=
    fun _ _ => by apply AInfQ7.ext <;> simp [AInfQ7.scale] <;> ring
  rw [← AInfQ7.trace_scale, hsc_add]
  congr 1
  simp only [Ser2Q7.mul_s0, Ser2Q7.mul_s1, Ser2Q7.ofQ7, Ser2Q7.ofAInf, zero_mul, add_zero, hmul]
  rw [hsc_mul, hsc_mul, hsc_comm (1 / 2) c]

private lemma cupInf2Q7_sum {α : Type*} (s : Finset α) (g : α → Ser2Q7) (j : Fin 3) :
    cupInf2Q7 (∑ k ∈ s, g k) j = ∑ k ∈ s, cupInf2Q7 (g k) j := by
  induction s using Finset.induction_on with
  | empty => simp [cupInf2Q7, AInfQ7.scale, AInfQ7.trace]
  | insert a s ha ih => rw [Finset.sum_insert ha, cupInf2Q7_add, ih, Finset.sum_insert ha]

private lemma infL1Emb_rRaw_mul_omega_toSer2Q7 (Q₁ : Disk11) (m₁ m₀ : ℤ_[7]) :
    ∃ rPS : PowerSeries AInfQ7,
      infL1Emb (rRaw Q₁ m₁ m₀) * HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) =
        HahnSeries.ofPowerSeries ℤ AInfQ7 rPS ∧
      toSer2Q7 rPS = Ser2Z7.coeQ7
        ((normConic (diskSpec Q₁) m₁ m₀).eval Ser2Z7.ofZ7Hom
            (toUVW (diskSpec Q₁).chart xSer2Z7 ySer2Z7 zSer2Z7).1
            (toUVW (diskSpec Q₁).chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 *
          Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q₁) m₁ m₀ xSer2Z7 ySer2Z7 zSer2Z7)
            (secantLine_inf_ne_zero Q₁ m₁ m₀) * invDQSer2Z7) := by
  let S₁ := diskSpec Q₁
  let φP : ℤ_[7] →+* PowerSeries AInfQ7 := PowerSeries.C.comp (ofQ7AInfHom.comp (algebraMap ℤ_[7] ℚ_[7]))
  let lPS : PowerSeries AInfQ7 := secantLineHom φP S₁ m₁ m₀ xInfPS yInfPS zInfPS
  let lSer := secantLineHom Ser2Z7.ofZ7Hom S₁ m₁ m₀ xSer2Z7 ySer2Z7 zSer2Z7
  have hcoe : ∀ s : Ser2Z7, s.coeQ7 = Ser2Z7.coeHom s := fun _ => rfl
  have hto2_φP : ∀ c : ℤ_[7], toSer2Q7 (φP c) = Ser2Z7.coeHom (Ser2Z7.ofZ7Hom c) := fun c => by
    have h1 : toSer2Q7 (φP c) = ⟨AInfQ7.ofQ7 (c : ℚ_[7]), 0⟩ := by
      apply Ser2Q7.ext
      · change PowerSeries.coeff 0 (PowerSeries.C (AInfQ7.ofQ7 (c : ℚ_[7]))) = _; simp
      · change PowerSeries.coeff 1 (PowerSeries.C (AInfQ7.ofQ7 (c : ℚ_[7]))) = _; simp
    have h2 : Ser2Z7.coeHom (Ser2Z7.ofZ7Hom c) = (Ser2Z7.ofZ7 c).coeQ7 := rfl
    rw [h1, h2]
    apply Ser2Q7.ext <;> apply AInfQ7.ext <;>
      simp [Ser2Z7.ofZ7, Ser2Z7.ofAInf, Ser2Z7.coeQ7, AInfZ7.ofZ7, AInfZ7.coeQ7, AInfQ7.ofQ7]
  have hto2_lPS : toSer2Q7 lPS = Ser2Z7.coeQ7 lSer := by
    rw [hcoe]
    cases hch : S₁.chart <;>
      simp [lPS, lSer, secantLineHom, toUVW, hch, toSer2Q7_xInfPS, toSer2Q7_yInfPS, toSer2Q7_zInfPS, hto2_φP, hcoe]
  have hlPS0_ne : PowerSeries.constantCoeff lPS ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    have h0 : PowerSeries.coeff 0 lPS = lSer.s0.coeQ7 := congrArg Ser2Q7.s0 hto2_lPS
    rw [h0]
    intro hz
    have hzZ : lSer.s0 = 0 := AInfZ7.coeQ7_injective (hz.trans AInfZ7.coeQ7_zero.symm)
    apply secantLine_inf_ne_zero Q₁ m₁ m₀
    rw [show secantLineHom Ser2Z7.ofZ7Hom S₁ m₁ m₀ xSer2Z7 ySer2Z7 zSer2Z7 = lSer from rfl, hzZ]
    apply AInfF7.ext <;> simp [toAInfF7]
  have hl_u : IsUnit lPS := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hlPS0_ne)
  let invLPS : PowerSeries AInfQ7 := hl_u.unit⁻¹.1
  have hl_inv : lPS * invLPS = 1 := hl_u.mul_val_inv
  have hto2_invL : toSer2Q7 invLPS = Ser2Z7.coeQ7 (Ser2Z7.inv lSer (secantLine_inf_ne_zero Q₁ m₁ m₀)) := by
    have h1 := congrArg toSer2Q7 hl_inv
    rw [map_mul, map_one, hto2_lPS] at h1
    have h2 : Ser2Z7.coeQ7 lSer * Ser2Z7.coeQ7 (Ser2Z7.inv lSer (secantLine_inf_ne_zero Q₁ m₁ m₀)) = 1 := by
      rw [hcoe, hcoe, ← map_mul, Ser2Z7.mul_inv, map_one]
    calc toSer2Q7 invLPS = 1 * toSer2Q7 invLPS := (one_mul _).symm
      _ = (Ser2Z7.coeQ7 (Ser2Z7.inv lSer (secantLine_inf_ne_zero Q₁ m₁ m₀)) * Ser2Z7.coeQ7 lSer) * toSer2Q7 invLPS := by
          rw [mul_comm (Ser2Z7.coeQ7 (Ser2Z7.inv lSer (secantLine_inf_ne_zero Q₁ m₁ m₀))), h2]
      _ = Ser2Z7.coeQ7 (Ser2Z7.inv lSer (secantLine_inf_ne_zero Q₁ m₁ m₀)) * (Ser2Z7.coeQ7 lSer * toSer2Q7 invLPS) := mul_assoc _ _ _
      _ = _ := by rw [h1, mul_one]
  let cPS : PowerSeries AInfQ7 :=
    (normConic S₁ m₁ m₀).eval φP (toUVW S₁.chart xInfPS yInfPS zInfPS).1 (toUVW S₁.chart xInfPS yInfPS zInfPS).2.1
  refine ⟨cPS * invLPS * invDQInfPS, ?_, ?_⟩
  · have hz_ne : HahnSeries.ofPowerSeries ℤ AInfQ7 zInfPS ≠ 0 := fun hz =>
      not_isUnit_zero (ofPS_injective (hz.trans (map_zero _).symm) ▸ isUnit_zInfPS)
    have hlL_inv : HahnSeries.ofPowerSeries ℤ AInfQ7 lPS * HahnSeries.ofPowerSeries ℤ AInfQ7 invLPS = 1 := by
      rw [← map_mul, hl_inv, map_one]
    have hlL_ne : HahnSeries.ofPowerSeries ℤ AInfQ7 lPS ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hlL_inv; exact zero_ne_one hlL_inv
    have hc : ∀ c : ℤ_[7], infL1Emb (algebraMap ℤ_[7] (Stage2.QfFuncField ℚ_[7]) c) =
        HahnSeries.ofPowerSeries ℤ AInfQ7 (φP c) := fun c => infL1Emb_algebraMap_Z7 c
    have hquot : infL1Emb (rRaw Q₁ m₁ m₀) * HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) =
        HahnSeries.ofPowerSeries ℤ AInfQ7 (cPS * invDQInfPS) / HahnSeries.ofPowerSeries ℤ AInfQ7 lPS := by
      unfold rRaw; dsimp only [cPS, lPS, S₁]
      rw [map_div₀]
      cases hch : (diskSpec Q₁).chart <;>
        (simp only [QuadForm2.eval, secantLineHom, toUVW, hch, map_add, map_sub, map_mul, map_pow, map_one,
          infL1Emb_affX, infL1Emb_affY, hc]; field_simp [hz_ne, hlL_ne])
    rw [hquot, div_eq_iff hlL_ne, map_mul, map_mul, map_mul]
    calc HahnSeries.ofPowerSeries ℤ AInfQ7 cPS * HahnSeries.ofPowerSeries ℤ AInfQ7 invDQInfPS
        = HahnSeries.ofPowerSeries ℤ AInfQ7 cPS * HahnSeries.ofPowerSeries ℤ AInfQ7 invDQInfPS *
            (HahnSeries.ofPowerSeries ℤ AInfQ7 lPS * HahnSeries.ofPowerSeries ℤ AInfQ7 invLPS) := by
            rw [hlL_inv, mul_one]
      _ = _ := by ring
  · rw [map_mul, map_mul, hto2_invL, toSer2Q7_invDQInfPS]
    have hc_ser : toSer2Q7 cPS = Ser2Z7.coeQ7
        ((normConic S₁ m₁ m₀).eval Ser2Z7.ofZ7Hom
          (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).1
          (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).2.1) := by
      rw [hcoe]
      cases hch : S₁.chart <;>
        simp [cPS, QuadForm2.eval, toUVW, hch, toSer2Q7_xInfPS, toSer2Q7_yInfPS, toSer2Q7_zInfPS, hto2_φP, hcoe]
    rw [hc_ser, hcoe, hcoe, hcoe, hcoe]
    simp only [map_mul]; rfl

/-- Step 1 of `exactness_tiny_principal`: `dlogRatio fUnit - ∑ rRaw` lies in `H^0(Ω^1)`. -/
private lemma exactness_holo_diff {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (d : ℕ) (A B : Stage2.V d ℤ_[7])
    (hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0)
    (uA uB : Disk11 → PowerSeries ℤ_[7])
    (huA : ∀ D : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uA D)) ≠ 0)
    (huB : ∀ D : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uB D)) ≠ 0)
    (hA_fac : ∀ D : Disk11,
      evalV_PS d A D = (∏ k ∈ I.filter (fun k => Q_d k = D), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA D)
    (hB_fac : ∀ D : Disk11,
      evalV_PS d B D = (∏ k ∈ I.filter (fun k => Q_d k = D), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB D)
    (hf_div : Stage2.divFuncRaw
      (Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
       Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne) =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ))) :
    let fUnit := Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
      Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne
    ∃ aQ : Fin 3 → ℚ_[7],
      dlogRatio fUnit.val - ∑ k ∈ I, rRaw (Q_d k) (m₁ k) (m₀ k) =
        ∑ j : Fin 3, algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (aQ j) * omegaRatioFunc j := by
  intro fUnit
  let Δ_func : Stage2.QfFuncField ℚ_[7] :=
    dlogRatio fUnit.val - ∑ k ∈ I, rRaw (Q_d k) (m₁ k) (m₀ k)
  have hΔ_disk : ∀ (D : Disk11) (m : ℤ_[7]), ∃ h : PowerSeries ℚ_[7],
      ptLaurentEmb D m Δ_func *
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec D).omegaPullPS 2))) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] h := by
    intro D m
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
    let ID := I.filter (fun k => Q_d k = D)
    let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB D))).unit⁻¹.1
    have huB_inv : uB D * uBInv = 1 :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB D))).mul_val_inv
    let uD : PowerSeries ℤ_[7] := uA D * uBInv
    have huD_u : IsUnit uD :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huA D))).mul
        (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB D))).unit⁻¹.isUnit
    let invUD : PowerSeries ℤ_[7] := huD_u.unit⁻¹.1
    have huD_inv : uD * invUD = 1 := huD_u.mul_val_inv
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
    have hf_emb : ptLaurentEmb D m fUnit.val =
        (∏ k ∈ ID, (ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)) / ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))) *
          ψ uD := by
      have h1 : ptLaurentEmb D m fUnit.val = ψ (evalV_PS d A D) / ψ (evalV_PS d B D) := by
        change ptLaurentEmb D m (Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
          Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)) = _
        rw [map_div₀, ptLaurentEmb_toFuncField_Z7, ptLaurentEmb_toFuncField_Z7]
        exact div_div_div_cancel_right₀ (pow_ne_zero d (disk_zPS_shift_Q7_ne_zero D m)) _ _
      have hID : I.filter (fun k => Q_d k = D) = ID := rfl
      rw [h1, hA_fac D, hB_fac D, hID, map_mul, map_mul, map_prod, map_prod, Finset.prod_div_distrib]
      have huBL : ψ (uB D) * ψ uBInv = 1 := by rw [← map_mul, huB_inv, map_one]
      have huB_ne : ψ (uB D) ≠ 0 := fun h0 => by rw [h0, zero_mul] at huBL; exact zero_ne_one huBL
      have hP_ne : ∏ k ∈ ID, ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ => by
          change HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m _)) ≠ 0
          rw [hlin_sh]; exact hlin_ne (m₀ k)
      have huD_eq : ψ uD = ψ (uA D) * ψ uBInv := map_mul ψ (uA D) uBInv
      rw [huD_eq]
      field_simp [huB_ne, hP_ne]
      calc (∏ k ∈ ID, ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * ψ (uA D)
          = (∏ k ∈ ID, ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * ψ (uA D) * (ψ (uB D) * ψ uBInv) := by
            rw [huBL, mul_one]
        _ = _ := by ring
    have hdlog_prod : ∀ s : Finset ι,
        laurentDeriv (∏ k ∈ s, (ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)) /
            ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))) /
        (∏ k ∈ s, (ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)) /
            ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))) =
        ∑ k ∈ s, ((ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)))⁻¹ -
                  (ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))⁻¹) := by
      intro s
      have hne_term : ∀ (n : ℤ_[7]), ψ (PowerSeries.X - PowerSeries.C (7 * n)) ≠ 0 := fun n => by
        change HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m _)) ≠ 0
        rw [hlin_sh]; exact hlin_ne n
      have hder_lin : ∀ (n : ℤ_[7]), laurentDeriv (ψ (PowerSeries.X - PowerSeries.C (7 * n))) = 1 := fun n => by
        change laurentDeriv (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m _))) = 1
        rw [hlin_sh, laurentDeriv_ofPS, psDeriv_map, psDeriv_add, psDeriv_X, psDeriv_C, add_zero, map_one, map_one]
      induction s using Finset.induction_on with
      | empty => simp [laurentDeriv_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, laurentDeriv_mul]
        set fa := ψ (PowerSeries.X - PowerSeries.C (7 * m₁ a)) / ψ (PowerSeries.X - PowerSeries.C (7 * m₀ a))
        set Ps := ∏ k ∈ s, (ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)) / ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))
        have hfa_ne : fa ≠ 0 := div_ne_zero (hne_term _) (hne_term _)
        have hPs_ne : Ps ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => div_ne_zero (hne_term _) (hne_term _)
        have hstep : (laurentDeriv fa * Ps + fa * laurentDeriv Ps) / (fa * Ps) =
            laurentDeriv fa / fa + laurentDeriv Ps / Ps := by field_simp [hfa_ne, hPs_ne]
        rw [hstep, ih]
        congr 1
        dsimp only [fa]
        rw [laurentDeriv_div _ (hne_term _), hder_lin, hder_lin]
        have h1 := hne_term (m₁ a); have h0 := hne_term (m₀ a)
        field_simp [h1, h0]
    have hdlog_f : ptLaurentEmb D m (dlogRatio fUnit.val) * ψ ((diskSpec D).omegaPullPS 2) =
        (∑ k ∈ ID, ((ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)))⁻¹ -
                    (ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))⁻¹)) +
        ψ (derivPS uD * invUD) := by
      have hdl := ptLaurentEmb_dlogRatio D m fUnit.ne_zero
      change ptLaurentEmb D m (dlogRatio fUnit.val) * ψ ((diskSpec D).omegaPullPS 2) = _ at hdl
      rw [hdl, hf_emb, laurentDeriv_mul]
      set P := ∏ k ∈ ID, (ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)) / ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))
      have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => div_ne_zero
        (by change HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m _)) ≠ 0; rw [hlin_sh]; exact hlin_ne _)
        (by change HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m _)) ≠ 0; rw [hlin_sh]; exact hlin_ne _)
      have huDL : ψ uD * ψ invUD = 1 := by rw [← map_mul, huD_inv, map_one]
      have huD_ne : ψ uD ≠ 0 := fun h0 => by rw [h0, zero_mul] at huDL; exact zero_ne_one huDL
      have hsplit : (laurentDeriv P * ψ uD + P * laurentDeriv (ψ uD)) / (P * ψ uD) =
          laurentDeriv P / P + laurentDeriv (ψ uD) / ψ uD := by field_simp [hP_ne, huD_ne]
      rw [hsplit, hdlog_prod ID]
      congr 1
      have hdu : laurentDeriv (ψ uD) = ψ (derivPS uD) := by
        change laurentDeriv (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m uD))) =
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (derivPS uD)))
        rw [laurentDeriv_ofPS, psDeriv_map, psDeriv_eq_derivPS, derivPS_shiftPS]
      rw [hdu, div_eq_iff huD_ne, map_mul, mul_assoc, mul_comm (ψ invUD), huDL, mul_one]
    have hex_own : ∀ k ∈ ID, ∃ hk : PowerSeries ℚ_[7],
        ptLaurentEmb D m (rRaw (Q_d k) (m₁ k) (m₀ k)) * ψ ((diskSpec D).omegaPullPS 2) -
        ((ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)))⁻¹ - (ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))⁻¹) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] hk := fun k hk => by
      have hq : Q_d k = D := (Finset.mem_filter.mp hk).2
      rw [hq]
      obtain ⟨h, hh⟩ := ptLaurentEmb_rRaw_mul_omega2_own D (m₁ k) (m₀ k) m
      refine ⟨h, ?_⟩
      simpa only [ψ, RingHom.comp_apply, hlin_sh] using hh
    let hOwn : ι → PowerSeries ℚ_[7] := fun k => if hk : k ∈ ID then Classical.choose (hex_own k hk) else 0
    let hDisj : ι → PowerSeries ℚ_[7] := fun k =>
      if hk : Q_d k ≠ D then
        PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (rawThirdKindPullPS (Q_d k) (m₁ k) (m₀ k) D hk.symm))
      else 0
    refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (derivPS uD * invUD)) -
      ∑ k ∈ ID, hOwn k - ∑ k ∈ I.filter (fun k => ¬ Q_d k = D), hDisj k, ?_⟩
    dsimp only [Δ_func]
    rw [map_sub, sub_mul, map_sum, Finset.sum_mul,
      ← Finset.sum_filter_add_sum_filter_not I (fun k => Q_d k = D)]
    change ptLaurentEmb D m (dlogRatio fUnit.val) * ψ ((diskSpec D).omegaPullPS 2) -
        ((∑ k ∈ ID, ptLaurentEmb D m (rRaw (Q_d k) (m₁ k) (m₀ k)) * ψ ((diskSpec D).omegaPullPS 2)) +
         (∑ k ∈ I.filter (fun k => ¬ Q_d k = D), ptLaurentEmb D m (rRaw (Q_d k) (m₁ k) (m₀ k)) * ψ ((diskSpec D).omegaPullPS 2))) = _
    rw [hdlog_f]
    have hown_sum : ∑ k ∈ ID, ptLaurentEmb D m (rRaw (Q_d k) (m₁ k) (m₀ k)) * ψ ((diskSpec D).omegaPullPS 2) =
        (∑ k ∈ ID, ((ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)))⁻¹ -
                    (ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))⁻¹)) +
        HahnSeries.ofPowerSeries ℤ ℚ_[7] (∑ k ∈ ID, hOwn k) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hh : ptLaurentEmb D m (rRaw (Q_d k) (m₁ k) (m₀ k)) * ψ ((diskSpec D).omegaPullPS 2) -
          ((ψ (PowerSeries.X - PowerSeries.C (7 * m₁ k)))⁻¹ - (ψ (PowerSeries.X - PowerSeries.C (7 * m₀ k)))⁻¹) =
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (hOwn k) := by
        simp only [hOwn, hk, ↓reduceDIte]; exact Classical.choose_spec (hex_own k hk)
      linear_combination hh
    have hdisj_sum : ∑ k ∈ I.filter (fun k => ¬ Q_d k = D),
          ptLaurentEmb D m (rRaw (Q_d k) (m₁ k) (m₀ k)) * ψ ((diskSpec D).omegaPullPS 2) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] (∑ k ∈ I.filter (fun k => ¬ Q_d k = D), hDisj k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne' : Q_d k ≠ D := (Finset.mem_filter.mp hk).2
      have hd_eq : hDisj k = PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
          (shiftPS m (rawThirdKindPullPS (Q_d k) (m₁ k) (m₀ k) D hne'.symm)) := by
        dsimp only [hDisj]; split_ifs; rfl
      rw [hd_eq]
      exact ptLaurentEmb_rRaw_mul_omega2_disj (Q_d k) (m₁ k) (m₀ k) D hne'.symm m
    rw [hown_sum, hdisj_sum, map_sub, map_sub]
    change _ = ψ (derivPS uD * invUD) - HahnSeries.ofPowerSeries ℤ ℚ_[7] (∑ k ∈ ID, hOwn k) -
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (∑ k ∈ I.filter (fun k => ¬ Q_d k = D), hDisj k)
    ring
  have hΔ_rr : Δ_func ∈ Stage2.rrSpace (1 • Stage2.H_Z ℚ_[7]) := by
    intro hΔ0 v
    cases v with
    | inr p =>
      change -(1 • Stage2.H_Z ℚ_[7]) (Stage2.Place.inf p) ≤ Stage2.ordAt (Stage2.Place.inf p) (Units.mk0 Δ_func hΔ0)
      conv_rhs => rw [← ptPlace_diskParamPt_inf p, ordAt_ptPlace_eq_ptLaurentEmb_order (infPlaceToDisk p) 0 (Units.mk0 Δ_func hΔ0)]
      simp only [Units.val_mk0]
      obtain ⟨h, hh⟩ := hΔ_disk (infPlaceToDisk p) 0
      have hω2_ord : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).omegaPullPS 2)))).order =
          Stage2.H_Z ℚ_[7] (Stage2.Place.inf p) := by
        rw [shiftPS_zero]
        let D := infPlaceToDisk p; let S := diskSpec D
        have hs_ne : (S.sign : ℚ_[7]) ≠ 0 := by dsimp only [DiskSpec.sign]; cases S.chart <;> norm_num
        have hi_ne : ((PowerSeries.coeff 0 S.invDQPS : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
          intro h0; have hz := PadicInt.coe_eq_zero.mp h0
          have hm := congrArg (PowerSeries.coeff 0) S.invDQPS_mul
          rw [ps_coeff_mul_eq_sum, Finset.sum_range_one, Nat.sub_zero, hz, zero_mul, PowerSeries.coeff_one] at hm
          simp at hm
        have hu_ord : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C S.sign * S.invDQPS))).order = 0 := by
          have hc0 : PowerSeries.coeff 0 (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C S.sign * S.invDQPS)) ≠ 0 := by
            rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul]; exact mul_ne_zero hs_ne hi_ne
          exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [ofPS_coeff_zero]; exact hc0)) (ofPS_order_nonneg _)
        have hu_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C S.sign * S.invDQPS)) ≠ 0 := by
          intro h0
          have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0
          rw [ofPS_coeff_zero, HahnSeries.coeff_zero, PowerSeries.coeff_map, PowerSeries.coeff_C_mul] at hc
          exact (mul_ne_zero hs_ne hi_ne) hc
        have hω_split : S.omegaPullPS 2 = (PowerSeries.C S.sign * S.invDQPS) * S.zPS := by
          dsimp only [DiskSpec.omegaPullPS]; ring
        have hz_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS) ≠ 0 := by
          simpa [shiftPS_zero] using disk_zPS_shift_Q7_ne_zero D 0
        rw [hω_split, map_mul, map_mul, HahnSeries.order_mul hu_ne hz_ne, hu_ord, zero_add]
        have hz_ord_eq : ∀ (k : ℕ),
            (∀ j < k, PowerSeries.coeff j S.zPS = 0) → PowerSeries.coeff k S.zPS ≠ 0 →
            (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS)).order = (k : ℤ) := by
          intro k hlt hne_k
          have hck : (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS)).coeff (k : ℤ) ≠ 0 := by
            rw [ofPS_coeff_nat, PowerSeries.coeff_map]; exact fun h0 => hne_k (PadicInt.coe_inj.mp h0)
          apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hck)
          by_contra hlt_ord; push Not at hlt_ord
          have hne_ord := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hz_ne).symm
          cases ho : (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS)).order with
          | ofNat n =>
            rw [ho, Int.ofNat_eq_natCast] at hlt_ord hne_ord
            rw [ofPS_coeff_nat, PowerSeries.coeff_map, hlt n (by omega), map_zero] at hne_ord
            exact hne_ord rfl
          | negSucc n =>
            rw [ho] at hne_ord; exact hne_ord (ofPS_coeff_neg _ (by omega))
        cases p with
        | P0 =>
          rw [Stage2.H_Z_apply_P0]
          have hc0 : PowerSeries.coeff 0 S.zPS = 0 := by
            have h := (diskSpec .P0).coeff0_coords.2.2; simpa [S, D, infPlaceToDisk, diskSpec] using h
          have hc12 : PowerSeries.coeff 1 S.zPS = 0 ∧ PowerSeries.coeff 2 S.zPS = 1 := by
            have hQ0 : qfPoly (1 : PowerSeries ℤ_[7]) PowerSeries.X S.zPS = 0 := by
              have h := (diskSpec .P0).qfPoly_PS
              have hx : (diskSpec .P0).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
              have hy : (diskSpec .P0).yPS = PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
              rwa [hx, hy] at h
            have hmul0 : ∀ a b : PowerSeries ℤ_[7], PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 0 b = 0 →
                PowerSeries.coeff 1 (a * b) = 0 := fun a b ha hb => by
              rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, ha, hb]
            have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℤ_[7]) = 0 := by simp
            have hz2_0 : PowerSeries.coeff 0 (S.zPS ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hc0]
            have hz3_0 : PowerSeries.coeff 0 (S.zPS ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp [hc0]
            have hX2_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp
            have h2c : ∀ (n : ℕ) (g : PowerSeries ℤ_[7]), PowerSeries.coeff n (2 * g) = 2 * PowerSeries.coeff n g := fun n g => by
              rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
            have h3c : ∀ (n : ℕ) (g : PowerSeries ℤ_[7]), PowerSeries.coeff n (3 * g) = 3 * PowerSeries.coeff n g := fun n g => by
              rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
            have hc1 : PowerSeries.coeff 1 S.zPS = 0 := by
              have hc := congrArg (PowerSeries.coeff 1) hQ0
              simp only [qfPoly, one_pow, one_mul, mul_assoc, map_add, map_sub, map_zero, h2c, h3c,
                show PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 0 from by rw [sq]; exact hmul0 _ _ hX0 hX0,
                show PowerSeries.coeff 1 (S.zPS ^ 2) = 0 from by rw [sq]; exact hmul0 _ _ hc0 hc0,
                show PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 3) = 0 from by rw [pow_succ]; exact hmul0 _ _ hX2_0 hX0,
                hmul0 _ _ hX0 hz2_0,
                show PowerSeries.coeff 1 (S.zPS ^ 3) = 0 from by rw [pow_succ]; exact hmul0 _ _ hz2_0 hc0,
                hmul0 _ _ hX2_0 hz2_0, hmul0 _ _ hX0 hz3_0,
                show PowerSeries.coeff 1 (S.zPS ^ 4) = 0 from by rw [pow_succ]; exact hmul0 _ _ hz3_0 hc0] at hc
              linear_combination hc
            have hc2 : PowerSeries.coeff 2 S.zPS = 1 := by
              have h01 : ∀ a b : PowerSeries ℤ_[7], PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 1 a = 0 →
                  PowerSeries.coeff 0 b = 0 → PowerSeries.coeff 2 (a * b) = 0 := fun a b ha0 ha1 hb0 => by
                rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, ha0, ha1, hb0]
              have hX2_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hX0 hX0
              have hz2_1 : PowerSeries.coeff 1 (S.zPS ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hc0 hc0
              have hz3_1 : PowerSeries.coeff 1 (S.zPS ^ 3) = 0 := by rw [pow_succ]; exact hmul0 _ _ hz2_0 hc0
              have hX2_2 : PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 1 := by rw [PowerSeries.coeff_X_pow]; simp
              have hc := congrArg (PowerSeries.coeff 2) hQ0
              simp only [qfPoly, one_pow, one_mul, mul_assoc, map_add, map_sub, map_zero, h2c, h3c, hX2_2,
                show PowerSeries.coeff 2 (S.zPS ^ 2) = 0 from by rw [sq]; exact h01 _ _ hc0 hc1 hc0,
                show PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 3) = 0 from by rw [pow_succ]; exact h01 _ _ hX2_0 hX2_1 hX0,
                show PowerSeries.coeff 2 (PowerSeries.X * S.zPS ^ 2) = 0 from by rw [mul_comm]; exact h01 _ _ hz2_0 hz2_1 hX0,
                show PowerSeries.coeff 2 (S.zPS ^ 3) = 0 from by rw [pow_succ]; exact h01 _ _ hz2_0 hz2_1 hc0,
                h01 _ _ hX2_0 hX2_1 hz2_0,
                show PowerSeries.coeff 2 (PowerSeries.X * S.zPS ^ 3) = 0 from by rw [mul_comm]; exact h01 _ _ hz3_0 hz3_1 hX0,
                show PowerSeries.coeff 2 (S.zPS ^ 4) = 0 from by rw [pow_succ]; exact h01 _ _ hz3_0 hz3_1 hc0] at hc
              linear_combination hc
            exact ⟨hc1, hc2⟩
          refine hz_ord_eq 2 ?_ (by rw [hc12.2]; exact one_ne_zero)
          intro j hj; have hj01 : j = 0 ∨ j = 1 := by omega
          rcases hj01 with rfl | rfl
          · exact hc0
          · exact hc12.1
        | P1 =>
          rw [Stage2.H_Z_apply_P1]
          have hzX : S.zPS = PowerSeries.X := by simp [S, D, infPlaceToDisk, diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW]
          refine hz_ord_eq 1 ?_ (by simp [hzX])
          intro j hj; have hj0 : j = 0 := by omega
          subst hj0; simp [hzX]
        | P2 =>
          rw [Stage2.H_Z_apply_P2]
          have hc0 : PowerSeries.coeff 0 S.zPS = 0 := by
            have h := (diskSpec .P2).coeff0_coords.2.2; simpa [S, D, infPlaceToDisk, diskSpec] using h
          have hc1 : PowerSeries.coeff 1 S.zPS = -1 := by
            have hQ0 : qfPoly (1 : PowerSeries ℤ_[7]) (1 + PowerSeries.X) S.zPS = 0 := by
              have h := (diskSpec .P2).qfPoly_PS
              have hx : (diskSpec .P2).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
              have hy : (diskSpec .P2).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
              rwa [hx, hy] at h
            have hmul0 : ∀ a b : PowerSeries ℤ_[7], PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 0 b = 0 →
                PowerSeries.coeff 1 (a * b) = 0 := fun a b ha hb => by
              rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, ha, hb]
            have hz2_0 : PowerSeries.coeff 0 (S.zPS ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hc0]
            have hz2_1 : PowerSeries.coeff 1 (S.zPS ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hc0 hc0
            have hz3_0 : PowerSeries.coeff 0 (S.zPS ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp [hc0]
            have hz3_1 : PowerSeries.coeff 1 (S.zPS ^ 3) = 0 := by rw [pow_succ]; exact hmul0 _ _ hz2_0 hc0
            have hz4_1 : PowerSeries.coeff 1 (S.zPS ^ 4) = 0 := by rw [pow_succ]; exact hmul0 _ _ hz3_0 hc0
            have hmul_z2 : ∀ g : PowerSeries ℤ_[7], PowerSeries.coeff 1 (g * S.zPS ^ 2) = 0 := fun g => by
              rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, hz2_0, hz2_1]
            have hmul_z3 : ∀ g : PowerSeries ℤ_[7], PowerSeries.coeff 1 (g * S.zPS ^ 3) = 0 := fun g => by
              rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, hz3_0, hz3_1]
            have hy2_1 : PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 2 := by
              rw [sq, add_mul, mul_add, mul_add]; simp [PowerSeries.coeff_X, PowerSeries.coeff_one]; norm_num
            have hy3_1 : PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℤ_[7]) ^ 3) = 3 := by
              have : (1 + PowerSeries.X : PowerSeries ℤ_[7]) ^ 3 =
                  1 + PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
                simp only [map_ofNat]; ring
              rw [this]; simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
            have h2c : ∀ g : PowerSeries ℤ_[7], PowerSeries.coeff 1 (2 * g) = 2 * PowerSeries.coeff 1 g := fun g => by
              rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
            have h3c : ∀ g : PowerSeries ℤ_[7], PowerSeries.coeff 1 (3 * g) = 3 * PowerSeries.coeff 1 g := fun g => by
              rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
            have hc := congrArg (PowerSeries.coeff 1) hQ0
            simp only [qfPoly, one_pow, one_mul, mul_assoc, map_add, map_sub, map_zero, h2c, h3c,
              hy2_1, hy3_1, hz2_1, hmul_z2, hz3_1, hmul_z3, hz4_1] at hc
            linear_combination hc
          refine hz_ord_eq 1 ?_ (by rw [hc1]; norm_num)
          intro j hj; have hj0 : j = 0 := by omega
          subst hj0; exact hc0
      have hΔL_ne : ptLaurentEmb (infPlaceToDisk p) 0 Δ_func ≠ 0 :=
        fun h0 => hΔ0 ((ptLaurentEmb (infPlaceToDisk p) 0).injective (h0.trans (map_zero _).symm))
      have hωL_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).omegaPullPS 2))) ≠ 0 := by
        intro h0
        have ho := congrArg HahnSeries.order h0
        rw [hω2_ord, HahnSeries.order_zero] at ho
        cases p <;> simp [Stage2.H_Z_apply_P0, Stage2.H_Z_apply_P1, Stage2.H_Z_apply_P2] at ho
      have hmul_ord := congrArg HahnSeries.order hh
      rw [HahnSeries.order_mul hΔL_ne hωL_ne, hω2_ord] at hmul_ord
      have hnn : 0 ≤ (HahnSeries.ofPowerSeries ℤ ℚ_[7] h).order := ofPS_order_nonneg h
      simp only [one_smul]; omega
    | inl w =>
      change -(1 • Stage2.H_Z ℚ_[7]) (Stage2.Place.fin w) ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 Δ_func hΔ0)
      simp only [one_smul, Stage2.H_Z_apply_fin, neg_zero]
      by_cases hhit : ∃ k ∈ I, Stage2.Place.fin w = Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k)) ∨
          Stage2.Place.fin w = Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))
      · rcases hhit with ⟨k0, _, hpl | hpl⟩
        · have hz_ne : evalPS (7 * m₁ k0) (dvd_mul_right 7 (m₁ k0)) (diskSpec (Q_d k0)).zPS ≠ 0 := by
            intro hz0; rcases (evalPS_zPS_eq_zero_iff (Q_d k0) (m₁ k0)).mp hz0 with ⟨p, hQ, hm⟩
            rw [hQ, hm, ptPlace_diskParamPt_inf] at hpl; cases hpl
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hω0, _, _⟩ := disk_aff_ps_spec (Q_d k0) (m₁ k0) hz_ne
          obtain ⟨h, hh⟩ := hΔ_disk (Q_d k0) (m₁ k0)
          have hΔL_ne : ptLaurentEmb (Q_d k0) (m₁ k0) Δ_func ≠ 0 :=
            fun h0 => hΔ0 ((ptLaurentEmb (Q_d k0) (m₁ k0)).injective (h0.trans (map_zero _).symm))
          have hωL_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS (m₁ k0) ((diskSpec (Q_d k0)).omegaPullPS 2))) ≠ 0 :=
            fun h0 => hω0 (by have := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0; simpa [ofPS_coeff_zero] using this)
          have hω_ord : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS (m₁ k0) ((diskSpec (Q_d k0)).omegaPullPS 2)))).order = 0 :=
            le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [ofPS_coeff_zero]; exact hω0)) (ofPS_order_nonneg _)
          rw [hpl, ordAt_ptPlace_eq_ptLaurentEmb_order (Q_d k0) (m₁ k0) (Units.mk0 Δ_func hΔ0)]
          simp only [Units.val_mk0]
          have hmul_ord := congrArg HahnSeries.order hh
          rw [HahnSeries.order_mul hΔL_ne hωL_ne, hω_ord, add_zero] at hmul_ord
          rw [hmul_ord]; exact ofPS_order_nonneg h
        · have hz_ne : evalPS (7 * m₀ k0) (dvd_mul_right 7 (m₀ k0)) (diskSpec (Q_d k0)).zPS ≠ 0 := by
            intro hz0; rcases (evalPS_zPS_eq_zero_iff (Q_d k0) (m₀ k0)).mp hz0 with ⟨p, hQ, hm⟩
            rw [hQ, hm, ptPlace_diskParamPt_inf] at hpl; cases hpl
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hω0, _, _⟩ := disk_aff_ps_spec (Q_d k0) (m₀ k0) hz_ne
          obtain ⟨h, hh⟩ := hΔ_disk (Q_d k0) (m₀ k0)
          have hΔL_ne : ptLaurentEmb (Q_d k0) (m₀ k0) Δ_func ≠ 0 :=
            fun h0 => hΔ0 ((ptLaurentEmb (Q_d k0) (m₀ k0)).injective (h0.trans (map_zero _).symm))
          have hωL_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS (m₀ k0) ((diskSpec (Q_d k0)).omegaPullPS 2))) ≠ 0 :=
            fun h0 => hω0 (by have := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0; simpa [ofPS_coeff_zero] using this)
          have hω_ord : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS (m₀ k0) ((diskSpec (Q_d k0)).omegaPullPS 2)))).order = 0 :=
            le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [ofPS_coeff_zero]; exact hω0)) (ofPS_order_nonneg _)
          rw [hpl, ordAt_ptPlace_eq_ptLaurentEmb_order (Q_d k0) (m₀ k0) (Units.mk0 Δ_func hΔ0)]
          simp only [Units.val_mk0]
          have hmul_ord := congrArg HahnSeries.order hh
          rw [HahnSeries.order_mul hΔL_ne hωL_ne, hω_ord, add_zero] at hmul_ord
          rw [hmul_ord]; exact ofPS_order_nonneg h
      · push Not at hhit
        have hord_f : Stage2.ordAt (Stage2.Place.fin w) fUnit = 0 := by
          have h1 := congrFun (congrArg DFunLike.coe hf_div) (Stage2.Place.fin w)
          have hsum_app : ∀ (s : Finset ι) (F : ι → Stage2.Div ℚ_[7]) (u : Stage2.Place ℚ_[7]),
              (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons x s hx ihs => simp
          rw [Stage2.divFuncRaw_apply, hsum_app] at h1
          rw [h1]
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (hhit k hk).1,
            Finsupp.single_eq_of_ne (hhit k hk).2, sub_self]
        have hord_add : ∀ a b : Stage2.QfFuncField ℚ_[7],
            (∀ ha : a ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 a ha)) →
            (∀ hb : b ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 b hb)) →
            ∀ hab : a + b ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (a + b) hab) := by
          intro a b ha hb hab
          by_cases ha0 : a = 0
          · subst ha0; simp only [zero_add] at hab ⊢; exact hb hab
          · by_cases hb0 : b = 0
            · subst hb0; simp only [add_zero] at hab ⊢; exact ha hab
            · exact le_trans (le_min (ha ha0) (hb hb0)) (Stage2.ordAt_add_ge _ ha0 hb0 hab)
        have hord_sum : ∀ s : Finset ι, (∀ k ∈ s, ∀ hr : rRaw (Q_d k) (m₁ k) (m₀ k) ≠ 0,
            0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (rRaw (Q_d k) (m₁ k) (m₀ k)) hr)) →
            ∀ hs : ∑ k ∈ s, rRaw (Q_d k) (m₁ k) (m₀ k) ≠ 0,
              0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (∑ k ∈ s, rRaw (Q_d k) (m₁ k) (m₀ k)) hs) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _ hs; simp at hs
          | insert x s hx ih =>
            intro hmem hs
            have hsum_eq : ∑ k ∈ insert x s, rRaw (Q_d k) (m₁ k) (m₀ k) =
                rRaw (Q_d x) (m₁ x) (m₀ x) + ∑ k ∈ s, rRaw (Q_d k) (m₁ k) (m₀ k) := Finset.sum_insert hx
            have hs' : rRaw (Q_d x) (m₁ x) (m₀ x) + ∑ k ∈ s, rRaw (Q_d k) (m₁ k) (m₀ k) ≠ 0 := hsum_eq ▸ hs
            have hu : Units.mk0 (∑ k ∈ insert x s, rRaw (Q_d k) (m₁ k) (m₀ k)) hs = Units.mk0 _ hs' := by
              ext; exact hsum_eq
            rw [hu]
            exact hord_add _ _ (hmem x (Finset.mem_insert_self x s))
              (ih fun k hk => hmem k (Finset.mem_insert_of_mem hk)) hs'
        have hord_neg : ∀ b : Stage2.QfFuncField ℚ_[7],
            (∀ hb : b ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 b hb)) →
            ∀ hnb : -b ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (-b) hnb) := by
          intro b hb hnb
          have hb0 : b ≠ 0 := neg_ne_zero.mp hnb
          have hu : Units.mk0 (-b) hnb = -(Units.mk0 b hb0) := by ext; rfl
          rw [hu, Stage2.ordAt_neg]; exact hb hb0
        have hΔ_sub : Δ_func = dlogRatio fUnit.val + -(∑ k ∈ I, rRaw (Q_d k) (m₁ k) (m₀ k)) :=
          sub_eq_add_neg _ _
        have hΔ0' : dlogRatio fUnit.val + -(∑ k ∈ I, rRaw (Q_d k) (m₁ k) (m₀ k)) ≠ 0 := by rwa [← hΔ_sub]
        have hu_eq : Units.mk0 Δ_func hΔ0 = Units.mk0 _ hΔ0' := by ext; exact hΔ_sub
        rw [hu_eq]
        exact hord_add _ _ (ordAt_dlogRatio_nonneg_of_ord_zero w fUnit hord_f)
          (hord_neg _ (hord_sum I fun k hk => ordAt_rRaw_nonneg_of_ne_poles (Q_d k) (m₁ k) (m₀ k) w (hhit k hk).1 (hhit k hk).2))
          hΔ0'
  obtain ⟨v1, hv1⟩ := Stage2.toFuncField_surj_rrSpace 1 hΔ_rr
  let mx : Stage2.ReducedMon 1 := ⟨(1, 0, 0), by decide, by decide⟩
  let my : Stage2.ReducedMon 1 := ⟨(0, 1, 0), by decide, by decide⟩
  let mz : Stage2.ReducedMon 1 := ⟨(0, 0, 1), by decide, by decide⟩
  refine ⟨![v1 mx, v1 my, v1 mz], ?_⟩
  have hfin : (Finset.univ : Finset (Stage2.ReducedMon 1)) = {mx, my, mz} := by
    ext ⟨⟨a, b, c⟩, hd, _⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    dsimp only at hd
    have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hsc : ∀ q : ℚ_[7], Stage2.affToFuncField ℚ_[7] (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) q) =
      algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) q := fun q =>
    (IsScalarTower.algebraMap_apply ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) q).symm
  change Δ_func = _
  rw [← hv1, Fin.sum_univ_three]
  change Stage2.affToFuncField ℚ_[7] (Stage2.toAffFunc 1 v1) = _
  rw [Stage2.toAffFunc_apply, hfin,
    Finset.sum_insert (by simp [show mx ≠ my by decide, show mx ≠ mz by decide]),
    Finset.sum_insert (by simp [show my ≠ mz by decide]), Finset.sum_singleton]
  simp only [mx, my, mz, omegaRatioFunc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pow_one, pow_zero, mul_one, one_mul, map_add, map_mul,
    Algebra.smul_def, hsc]
  rw [show Stage2.affToFuncField ℚ_[7] = algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) from rfl]
  ring

/-- Step 2 of `exactness_tiny_principal`: identify the holomorphic coefficients `aQ j` via `L₁ = 0`. -/
private lemma exactness_aQ_eq {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (d : ℕ) (A B : Stage2.V d ℤ_[7])
    (hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0)
    (hB_inf : toAInfF7 (evalV_Ser5Z7 d B).s0 ≠ ⟨0, 0, 0, 0⟩)
    (U_inf : Ser5Z7) (uA uB : Disk11 → PowerSeries ℤ_[7])
    (huB : ∀ D : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uB D)) ≠ 0)
    (hu_mod7 : ∀ D : Disk11, PowerSeries.map PadicInt.toZMod (uA D) = PowerSeries.map PadicInt.toZMod (uB D))
    (hA_fac : ∀ D : Disk11,
      evalV_PS d A D = (∏ k ∈ I.filter (fun k => Q_d k = D), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA D)
    (hB_fac : ∀ D : Disk11,
      evalV_PS d B D = (∏ k ∈ I.filter (fun k => Q_d k = D), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB D)
    (hU_inf : evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf = 1 + Ser5Z7.ofZ7 7 * U_inf)
    (hf_div : Stage2.divFuncRaw
      (Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
       Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne) =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)))
    (aQ : Fin 3 → ℚ_[7])
    (hΔ_eq_aQ :
      let fUnit := Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
        Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne
      dlogRatio fUnit.val - ∑ k ∈ I, rRaw (Q_d k) (m₁ k) (m₀ k) =
        ∑ j : Fin 3, algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (aQ j) * omegaRatioFunc j)
    (j : Fin 3) :
    aQ j = ((-∑ k ∈ I, hCoeffs (Q_d k) (m₁ k) (m₀ k) j : ℤ_[7]) : ℚ_[7]) := by
  let fUnit : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
    Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne
  let fInf : Ser5Z7 := evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf
  have hF0 : toAInfF7 fInf.toSer2.s0 ≠ ⟨0, 0, 0, 0⟩ := by
    have h1 : toAInfF7 fInf.s0 = ⟨1, 0, 0, 0⟩ := by
      dsimp only [fInf]; rw [hU_inf]
      have h7 : PadicInt.toZMod (7 : ℤ_[7]) = 0 := by rw [toZMod_eq_zero_iff_dvd_seven]
      have h0 : toAInfF7 (Ser5Z7.ofZ7 7 * U_inf).s0 = ⟨0, 0, 0, 0⟩ := by
        rw [Ser5Z7.mul_s0, toAInfF7_mul]
        simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf, AInfZ7.ofZ7, toAInfF7, h7, AInfF7.mul]
      have hadd : ∀ x y : AInfZ7, toAInfF7 (x + y) =
          ⟨(toAInfF7 x).c0 + (toAInfF7 y).c0, (toAInfF7 x).c1 + (toAInfF7 y).c1,
           (toAInfF7 x).c2 + (toAInfF7 y).c2, (toAInfF7 x).c3 + (toAInfF7 y).c3⟩ := fun _ _ => by simp [toAInfF7]
      rw [Ser5Z7.sum_s0, hadd, h0]; simp [toAInfF7]
    change toAInfF7 fInf.s0 ≠ ⟨0, 0, 0, 0⟩; rw [h1]; decide
  have hcup_dlog : cupInf2Z7 (derivSer5Z7 fInf * Ser2Z7.inv fInf.toSer2 hF0) j =
      ∑ k ∈ I, (intEta (Q_d k) j (m₁ k) - intEta (Q_d k) j (m₀ k)) := by
    let fQ : Disk11 → Ann7 := fun D =>
      let ID := I.filter (fun k => Q_d k = D)
      let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB D))).unit⁻¹.1
      (∏ k ∈ ID, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) * Ann7.ofPS (uA D * uBInv)
    have hu_one : ∀ D : Disk11,
        let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB D))).unit⁻¹.1
        PadicInt.toZMod (PowerSeries.constantCoeff (uA D * uBInv)) = 1 := fun D => by
      dsimp only
      let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB D))).unit⁻¹.1
      have hmul1 : uB D * uBInv = 1 :=
        (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB D))).mul_val_inv
      have hc_eq : PadicInt.toZMod (PowerSeries.constantCoeff (uA D)) =
          PadicInt.toZMod (PowerSeries.constantCoeff (uB D)) := by
        have h := congrArg (PowerSeries.coeff 0) (hu_mod7 D)
        simpa only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] using h
      have hprod1 : PadicInt.toZMod (PowerSeries.constantCoeff (uB D)) *
          PadicInt.toZMod (PowerSeries.constantCoeff uBInv) = 1 := by
        rw [← map_mul, ← map_mul, hmul1, map_one, map_one]
      rw [map_mul, map_mul, hc_eq, hprod1]
    have hlim_inf := inf_log_residue_eq_cupInf2Z7 fInf U_inf hU_inf j
    have hlim_D : ∀ D : Disk11,
        Tendsto (fun N : ℕ => Ann7.res0 (Ann7.logTruncAnn N (fQ D) * Ann7.ofPS ((diskSpec D).etaPullPS j)))
          atTop (nhds (-∑ k ∈ I.filter (fun k => Q_d k = D),
            ((intEta (Q_d k) j (m₁ k) - intEta (Q_d k) j (m₀ k) : ℤ_[7]) : ℚ_[7]))) := fun D => by
      have h := Ann7.annulus_log_residue_multi_eq_neg_intPS (I.filter (fun k => Q_d k = D)) m₁ m₀
        (uA D * (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB D))).unit⁻¹.1)
        ((diskSpec D).etaPullPS j) (hu_one D)
      have hsum_eq : (∑ k ∈ I.filter (fun k => Q_d k = D),
            ((intPS ((diskSpec D).etaPullPS j) (m₁ k) - intPS ((diskSpec D).etaPullPS j) (m₀ k) : ℤ_[7]) : ℚ_[7])) =
          ∑ k ∈ I.filter (fun k => Q_d k = D),
            ((intEta (Q_d k) j (m₁ k) - intEta (Q_d k) j (m₀ k) : ℤ_[7]) : ℚ_[7]) :=
        Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]; rfl
      rwa [hsum_eq] at h
    have hlim_disk : Tendsto (fun N : ℕ => ∑ D : Disk11,
        Ann7.res0 (Ann7.logTruncAnn N (fQ D) * Ann7.ofPS ((diskSpec D).etaPullPS j)))
        atTop (nhds (∑ D : Disk11, -∑ k ∈ I.filter (fun k => Q_d k = D),
          ((intEta (Q_d k) j (m₁ k) - intEta (Q_d k) j (m₀ k) : ℤ_[7]) : ℚ_[7]))) := by
      have hsum_t : ∀ (s : Finset Disk11) (F : Disk11 → ℕ → ℚ_[7]) (L : Disk11 → ℚ_[7]),
          (∀ D ∈ s, Tendsto (F D) atTop (nhds (L D))) →
          Tendsto (fun N => ∑ D ∈ s, F D N) atTop (nhds (∑ D ∈ s, L D)) := by
        intro s F L hF
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          simp_rw [Finset.sum_insert hx]
          exact (hF x (Finset.mem_insert_self x s)).add
            (ih fun D hD => hF D (Finset.mem_insert_of_mem hD))
      exact hsum_t Finset.univ _ _ fun D _ => hlim_D D
    have hlim_zero : Tendsto (fun N : ℕ => resInfM3 (logTruncSer5Q7 N fInf.coeQ7) j +
        ∑ D : Disk11, Ann7.res0 (Ann7.logTruncAnn N (fQ D) * Ann7.ofPS ((diskSpec D).etaPullPS j)))
        atTop (nhds 0) :=
      tendsto_const_nhds.congr (fun N =>
        (grt_logTrunc_eta I Q_d m₁ m₀ d A B hA_ne hB_ne hB_inf uA uB huB hA_fac hB_fac hf_div N j).symm)
    have heq0 := tendsto_nhds_unique (hlim_inf.add hlim_disk) hlim_zero
    rw [Finset.sum_neg_distrib, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
      ← PadicInt.coe_sum] at heq0
    exact PadicInt.coe_inj.mp (by linear_combination heq0)
  have hSer2_eq : Ser2Z7.coeQ7 (derivSer5Z7 fInf * Ser2Z7.inv fInf.toSer2 hF0) -
      ∑ k ∈ I, Ser2Z7.coeQ7
        ((normConic (diskSpec (Q_d k)) (m₁ k) (m₀ k)).eval Ser2Z7.ofZ7Hom
            (toUVW (diskSpec (Q_d k)).chart xSer2Z7 ySer2Z7 zSer2Z7).1
            (toUVW (diskSpec (Q_d k)).chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 *
          Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec (Q_d k)) (m₁ k) (m₀ k) xSer2Z7 ySer2Z7 zSer2Z7)
            (secantLine_inf_ne_zero (Q_d k) (m₁ k) (m₀ k)) * invDQSer2Z7) =
      ∑ x : Fin 3, Ser2Q7.ofQ7 (aQ x) * Ser2Z7.coeQ7 (omegaSer2Z7 x) := by
    have hz_ne : HahnSeries.ofPowerSeries ℤ AInfQ7 zInfPS ≠ 0 := fun hz =>
      not_isUnit_zero (ofPS_injective (hz.trans (map_zero _).symm) ▸ isUnit_zInfPS)
    have hB0_ne : PowerSeries.constantCoeff (evalV_InfPS d B) ≠ 0 := by
      have h0 := congrArg Ser5Q7.s0 (toSer5Q7_evalV_InfPS d B)
      change PowerSeries.coeff 0 (evalV_InfPS d B) = (evalV_Ser5Z7 d B).s0.coeQ7 at h0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, h0]
      intro hz
      have hzZ : (evalV_Ser5Z7 d B).s0 = 0 := AInfZ7.coeQ7_injective (hz.trans AInfZ7.coeQ7_zero.symm)
      apply hB_inf; rw [hzZ]; apply AInfF7.ext <;> simp [toAInfF7]
    have hB_u : IsUnit (evalV_InfPS d B) := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hB0_ne)
    let invB : PowerSeries AInfQ7 := hB_u.unit⁻¹.1
    let fInfPS : PowerSeries AInfQ7 := evalV_InfPS d A * invB
    have hto5_fInf : toSer5Q7 fInfPS = fInf.coeQ7 := by
      let coe5 : Ser5Z7 →+* Ser5Q7 :=
        { toFun := Ser5Z7.coeQ7
          map_one' := by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_one, AInfZ7.coeQ7_zero]
          map_mul' := fun x y => by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_add]
          map_zero' := by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_zero]
          map_add' := fun x y => by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_add] }
      have h1 : coe5 (evalV_Ser5Z7 d B) * toSer5Q7 invB = 1 := by
        have hm := congrArg toSer5Q7 hB_u.mul_val_inv
        rw [map_mul, map_one, toSer5Q7_evalV_InfPS] at hm; exact hm
      have h2 : coe5 (evalV_Ser5Z7 d B) * coe5 (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf) = 1 := by
        rw [← map_mul, Ser5Z7.mul_inv, map_one]
      have hinv_eq : toSer5Q7 invB = coe5 (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf) := by
        calc toSer5Q7 invB = 1 * toSer5Q7 invB := (one_mul _).symm
          _ = (coe5 (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf) * coe5 (evalV_Ser5Z7 d B)) * toSer5Q7 invB := by
              rw [mul_comm (coe5 (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf)), h2]
          _ = coe5 (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf) * (coe5 (evalV_Ser5Z7 d B) * toSer5Q7 invB) := mul_assoc _ _ _
          _ = _ := by rw [h1, mul_one]
      change toSer5Q7 (evalV_InfPS d A * invB) = coe5 (evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf)
      rw [map_mul, map_mul, toSer5Q7_evalV_InfPS, hinv_eq]; rfl
    have hfInf0_ne : PowerSeries.constantCoeff fInfPS ≠ 0 := by
      have h0 := congrArg Ser5Q7.s0 hto5_fInf
      change PowerSeries.coeff 0 fInfPS = fInf.s0.coeQ7 at h0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, h0]
      intro hz
      have hzZ : fInf.s0 = 0 := AInfZ7.coeQ7_injective (hz.trans AInfZ7.coeQ7_zero.symm)
      have hF0' : toAInfF7 fInf.s0 ≠ ⟨0, 0, 0, 0⟩ := hF0
      apply hF0'; rw [hzZ]; apply AInfF7.ext <;> simp [toAInfF7]
    have hf_u : IsUnit fInfPS := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hfInf0_ne)
    let invFInfPS : PowerSeries AInfQ7 := hf_u.unit⁻¹.1
    have hf_emb : infL1Emb fUnit.val = HahnSeries.ofPowerSeries ℤ AInfQ7 fInfPS := by
      change infL1Emb (Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
        Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)) = _
      rw [map_div₀, infL1Emb_toFuncField_Z7, infL1Emb_toFuncField_Z7,
        div_div_div_cancel_right₀ (pow_ne_zero d hz_ne)]
      have hBL : HahnSeries.ofPowerSeries ℤ AInfQ7 (evalV_InfPS d B) * HahnSeries.ofPowerSeries ℤ AInfQ7 invB = 1 := by
        rw [← map_mul, hB_u.mul_val_inv, map_one]
      have hB_ne' : HahnSeries.ofPowerSeries ℤ AInfQ7 (evalV_InfPS d B) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hBL; exact zero_ne_one hBL
      rw [div_eq_iff hB_ne', map_mul, mul_assoc, mul_comm (HahnSeries.ofPowerSeries ℤ AInfQ7 invB), hBL, mul_one]
    have hdlog_inf : infL1Emb (dlogRatio fUnit.val) * HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) =
        HahnSeries.ofPowerSeries ℤ AInfQ7 (psDeriv fInfPS * invFInfPS) := by
      rw [infL1Emb_dlogRatio fUnit.ne_zero, hf_emb, laurentDeriv_ofPS]
      have hFL : HahnSeries.ofPowerSeries ℤ AInfQ7 fInfPS * HahnSeries.ofPowerSeries ℤ AInfQ7 invFInfPS = 1 := by
        rw [← map_mul, hf_u.mul_val_inv, map_one]
      have hF_ne : HahnSeries.ofPowerSeries ℤ AInfQ7 fInfPS ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hFL; exact zero_ne_one hFL
      rw [div_eq_iff hF_ne, map_mul, mul_assoc, mul_comm (HahnSeries.ofPowerSeries ℤ AInfQ7 invFInfPS), hFL, mul_one]
    have hto2_dlog : toSer2Q7 (psDeriv fInfPS * invFInfPS) =
        Ser2Z7.coeQ7 (derivSer5Z7 fInf * Ser2Z7.inv fInf.toSer2 hF0) := by
      rw [map_mul]
      have h1 : toSer2Q7 (psDeriv fInfPS) = Ser2Z7.coeQ7 (derivSer5Z7 fInf) := by
        have hs1 : PowerSeries.coeff 1 fInfPS = fInf.s1.coeQ7 := congrArg Ser5Q7.s1 hto5_fInf
        have hs2 : PowerSeries.coeff 2 fInfPS = fInf.s2.coeQ7 := congrArg Ser5Q7.s2 hto5_fInf
        apply Ser2Q7.ext
        · change PowerSeries.coeff 0 (psDeriv fInfPS) = fInf.s1.coeQ7
          rw [coeff_psDeriv, Nat.cast_one, one_mul]; exact hs1
        · change PowerSeries.coeff 1 (psDeriv fInfPS) = (AInfZ7.scale 2 fInf.s2).coeQ7
          rw [coeff_psDeriv, show (1 + 1 : ℕ) = 2 from rfl, Nat.cast_ofNat]
          have h2 : (2 : AInfQ7) * PowerSeries.coeff 2 fInfPS = AInfQ7.scale 2 (PowerSeries.coeff 2 fInfPS) := by
            have h2a : (2 : AInfQ7) = AInfQ7.ofQ7 2 := (map_ofNat ofQ7AInfHom 2).symm
            rw [h2a]; apply AInfQ7.ext <;>
              simp [AInfQ7.ofQ7, AInfQ7.scale, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
          rw [h2, hs2]
          apply AInfQ7.ext <;> simp [AInfQ7.scale, AInfZ7.scale, AInfZ7.coeQ7,
            PadicInt.coe_mul, padicInt_coe_ofNat 2]
      have h2 : toSer2Q7 invFInfPS = Ser2Z7.coeQ7 (Ser2Z7.inv fInf.toSer2 hF0) := by
        have hf2 : toSer2Q7 fInfPS = Ser2Z7.coeQ7 fInf.toSer2 := by
          apply Ser2Q7.ext
          · exact congrArg Ser5Q7.s0 hto5_fInf
          · exact congrArg Ser5Q7.s1 hto5_fInf
        have hm1 := congrArg toSer2Q7 hf_u.mul_val_inv
        rw [map_mul, map_one, hf2] at hm1
        have hm2 : Ser2Z7.coeQ7 fInf.toSer2 * Ser2Z7.coeQ7 (Ser2Z7.inv fInf.toSer2 hF0) = 1 := by
          change Ser2Z7.coeHom fInf.toSer2 * Ser2Z7.coeHom (Ser2Z7.inv fInf.toSer2 hF0) = 1
          rw [← map_mul, Ser2Z7.mul_inv, map_one]
        calc toSer2Q7 invFInfPS = 1 * toSer2Q7 invFInfPS := (one_mul _).symm
          _ = (Ser2Z7.coeQ7 (Ser2Z7.inv fInf.toSer2 hF0) * Ser2Z7.coeQ7 fInf.toSer2) * toSer2Q7 invFInfPS := by
              rw [mul_comm (Ser2Z7.coeQ7 (Ser2Z7.inv fInf.toSer2 hF0)), hm2]
          _ = _ := by rw [mul_assoc, hm1, mul_one]
      rw [h1, h2]; change Ser2Z7.coeHom _ * Ser2Z7.coeHom _ = Ser2Z7.coeHom _; exact (map_mul _ _ _).symm
    have hω_inf : ∀ x : Fin 3,
        ∃ wPS : PowerSeries AInfQ7,
          infL1Emb (omegaRatioFunc x) * HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) =
            HahnSeries.ofPowerSeries ℤ AInfQ7 wPS ∧
          toSer2Q7 wPS = Ser2Z7.coeQ7 (omegaSer2Z7 x) := fun x => by
      fin_cases x
      · refine ⟨xInfPS * invDQInfPS, ?_, ?_⟩
        · dsimp only [omegaRatioFunc]; rw [infL1Emb_affX, map_mul, map_mul]; field_simp [hz_ne]
        · have h5 : toSer5Q7 (xInfPS * invDQInfPS) = ofSer5Q7 (omegaSer 0) := by
            rw [map_mul, toSer5Q7_xInfPS, toSer5Q7_invDQInfPS, ← map_mul]; rfl
          apply Ser2Q7.ext
          · exact (congrArg Ser5Q7.s0 h5).trans (coeQ7_ofAInfZ7 (omegaSer 0).s0 (isZ7Integral_omegaSer 0).1).symm
          · exact (congrArg Ser5Q7.s1 h5).trans (coeQ7_ofAInfZ7 (omegaSer 0).s1 (isZ7Integral_omegaSer 0).2.1).symm
      · refine ⟨yInfPS * invDQInfPS, ?_, ?_⟩
        · dsimp only [omegaRatioFunc]; rw [infL1Emb_affY, map_mul, map_mul]; field_simp [hz_ne]
        · have h5 : toSer5Q7 (yInfPS * invDQInfPS) = ofSer5Q7 (omegaSer 1) := by
            rw [map_mul, toSer5Q7_yInfPS, toSer5Q7_invDQInfPS, ← map_mul]; rfl
          apply Ser2Q7.ext
          · exact (congrArg Ser5Q7.s0 h5).trans (coeQ7_ofAInfZ7 (omegaSer 1).s0 (isZ7Integral_omegaSer 1).1).symm
          · exact (congrArg Ser5Q7.s1 h5).trans (coeQ7_ofAInfZ7 (omegaSer 1).s1 (isZ7Integral_omegaSer 1).2.1).symm
      · refine ⟨zInfPS * invDQInfPS, ?_, ?_⟩
        · dsimp only [omegaRatioFunc]; rw [map_one, one_mul]
        · have h5 : toSer5Q7 (zInfPS * invDQInfPS) = ofSer5Q7 (omegaSer 2) := by
            rw [map_mul, toSer5Q7_zInfPS, toSer5Q7_invDQInfPS, ← map_mul]; rfl
          apply Ser2Q7.ext
          · exact (congrArg Ser5Q7.s0 h5).trans (coeQ7_ofAInfZ7 (omegaSer 2).s0 (isZ7Integral_omegaSer 2).1).symm
          · exact (congrArg Ser5Q7.s1 h5).trans (coeQ7_ofAInfZ7 (omegaSer 2).s1 (isZ7Integral_omegaSer 2).2.1).symm
    let rPS_of : ι → PowerSeries AInfQ7 := fun k => Classical.choose (infL1Emb_rRaw_mul_omega_toSer2Q7 (Q_d k) (m₁ k) (m₀ k))
    let wPS_of : Fin 3 → PowerSeries AInfQ7 := fun x => Classical.choose (hω_inf x)
    have hEqL := congrArg (fun g => infL1Emb g * HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS)) hΔ_eq_aQ
    rw [map_sub, sub_mul, map_sum, Finset.sum_mul, map_sum, Finset.sum_mul, hdlog_inf] at hEqL
    have hrSum : ∑ k ∈ I, infL1Emb (rRaw (Q_d k) (m₁ k) (m₀ k)) * HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) =
        HahnSeries.ofPowerSeries ℤ AInfQ7 (∑ k ∈ I, rPS_of k) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ =>
        (Classical.choose_spec (infL1Emb_rRaw_mul_omega_toSer2Q7 (Q_d k) (m₁ k) (m₀ k))).1
    have hwSum : ∑ x : Fin 3, infL1Emb (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (aQ x) * omegaRatioFunc x) *
          HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) =
        HahnSeries.ofPowerSeries ℤ AInfQ7 (∑ x : Fin 3, PowerSeries.C (ofQ7AInfHom (aQ x)) * wPS_of x) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul infL1Emb, infL1Emb_algebraMap_Q7, mul_assoc, (Classical.choose_spec (hω_inf x)).1, ← map_mul]
    rw [hrSum, hwSum, ← map_sub] at hEqL
    have hps_eq := congrArg toSer2Q7 (ofPS_injective hEqL)
    rw [map_sub, map_sum, map_sum, hto2_dlog] at hps_eq
    have hr_ser : ∑ k ∈ I, toSer2Q7 (rPS_of k) = ∑ k ∈ I, Ser2Z7.coeQ7
        ((normConic (diskSpec (Q_d k)) (m₁ k) (m₀ k)).eval Ser2Z7.ofZ7Hom
            (toUVW (diskSpec (Q_d k)).chart xSer2Z7 ySer2Z7 zSer2Z7).1
            (toUVW (diskSpec (Q_d k)).chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 *
          Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec (Q_d k)) (m₁ k) (m₀ k) xSer2Z7 ySer2Z7 zSer2Z7)
            (secantLine_inf_ne_zero (Q_d k) (m₁ k) (m₀ k)) * invDQSer2Z7) :=
      Finset.sum_congr rfl fun k _ => (Classical.choose_spec (infL1Emb_rRaw_mul_omega_toSer2Q7 (Q_d k) (m₁ k) (m₀ k))).2
    rw [hr_ser] at hps_eq
    rw [hps_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, (Classical.choose_spec (hω_inf x)).2]
    congr 1
    apply Ser2Q7.ext
    · change PowerSeries.coeff 0 (PowerSeries.C (ofQ7AInfHom (aQ x))) = AInfQ7.ofQ7 (aQ x)
      rw [PowerSeries.coeff_C]; rfl
    · simp [toSer2Q7, Ser2Q7.ofQ7, Ser2Q7.ofAInf]
  have hc := congrArg (fun w => cupInf2Q7 w j) hSer2_eq
  rw [cupInf2Q7_sub, cupInf2Q7_sum, cupInf2Q7_sum, ← coe_cupInf2Z7, hcup_dlog] at hc
  have hR : ∑ x : Fin 3, cupInf2Q7 (Ser2Q7.ofQ7 (aQ x) * Ser2Z7.coeQ7 (omegaSer2Z7 x)) j = aQ j := by
    rw [Fin.sum_univ_three]
    simp only [cupInf2Q7_ofQ7_mul, ← coe_cupInf2Z7, cupInf2Z7_omega_eta]
    fin_cases j <;> simp
  have hL : ∑ k ∈ I, cupInf2Q7 (Ser2Z7.coeQ7
      ((normConic (diskSpec (Q_d k)) (m₁ k) (m₀ k)).eval Ser2Z7.ofZ7Hom
          (toUVW (diskSpec (Q_d k)).chart xSer2Z7 ySer2Z7 zSer2Z7).1
          (toUVW (diskSpec (Q_d k)).chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 *
        Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec (Q_d k)) (m₁ k) (m₀ k) xSer2Z7 ySer2Z7 zSer2Z7)
          (secantLine_inf_ne_zero (Q_d k) (m₁ k) (m₀ k)) * invDQSer2Z7)) j =
      ((∑ k ∈ I, hInfCoeffs (Q_d k) (m₁ k) (m₀ k) j : ℤ_[7]) : ℚ_[7]) := by
    rw [PadicInt.coe_sum]
    refine Finset.sum_congr rfl fun k _ => (coe_cupInf2Z7 _ j).symm
  rw [hR, hL, ← PadicInt.coe_sub] at hc
  rw [← hc]
  congr 1
  simp only [hCoeffs, Finset.sum_sub_distrib, neg_sub]
  rfl

/-- **Universal Exactness Theorem for Tiny Principal Divisors on `Q_f(ℚ_[7])`**:
For ANY finite sum of tiny pairs `(Q_d k, m₁ k, m₀ k)` (`k ∈ I`), any principal function `f` with
`divFuncRaw f = ∑ k ∈ I, ([diskParamPt (Q_d k) (m₁ k)] - [diskParamPt (Q_d k) (m₀ k)])`,
any disjoint disk `Q` (`∀ k ∈ I, Q ≠ Q_d k`), and ANY `n₁, n₀ : ℤ_[7]`:
`∑ k ∈ I.attach, pairThirdKindAll (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) n₁ n₀ =`
`  log7 (evalDiv f ([diskParamPt Q n₁] - [diskParamPt Q n₀]))`! -/
theorem exactness_tiny_principal {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hf : Stage2.divFuncRaw f =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)))
    (Q : Disk11) (hne : ∀ k ∈ I, Q ≠ Q_d k) (n₁ n₀ : ℤ_[7]) :
    ∑ k ∈ I.attach, pairThirdKindAll (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) n₁ n₀ =
      log7 (Stage2.evalDiv f
        (Finsupp.single (Stage2.ptPlace (diskParamPt Q n₁)) 1 -
         Finsupp.single (Stage2.ptPlace (diskParamPt Q n₀)) 1)) := by
  obtain ⟨d, A, B, hA_ne, hB_ne, hB_inf, c, hc, U_inf, uA, uB, _, hcf, hU_inf, hQ_spec⟩ :=
    exists_tiny_func_decomp I Q_d m₁ m₀ f hf
  have huA : ∀ D : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uA D)) ≠ 0 :=
    fun D => (hQ_spec D).1
  have huB : ∀ D : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uB D)) ≠ 0 :=
    fun D => (hQ_spec D).2.1
  have hu_mod7 : ∀ D : Disk11, PowerSeries.map PadicInt.toZMod (uA D) = PowerSeries.map PadicInt.toZMod (uB D) :=
    fun D => (hQ_spec D).2.2.1
  have hA_fac : ∀ D : Disk11,
      evalV_PS d A D = (∏ k ∈ I.filter (fun k => Q_d k = D), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA D :=
    fun D => (hQ_spec D).2.2.2.1
  have hB_fac : ∀ D : Disk11,
      evalV_PS d B D = (∏ k ∈ I.filter (fun k => Q_d k = D), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB D :=
    fun D => (hQ_spec D).2.2.2.2
  let fUnit : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
    Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne
  have hfUnit_eq : fUnit =
      Units.mk0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c)
        (fun h0 => hc ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h0.trans (map_zero _).symm))) * f := by
    ext; exact hcf.symm
  have hf_div : Stage2.divFuncRaw fUnit =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)) := by
    rw [← hf, hfUnit_eq]; ext p
    rw [Stage2.divFuncRaw_apply, Stage2.divFuncRaw_apply, Stage2.ordAt_mul, Stage2.ordAt_const p hc, zero_add]
  obtain ⟨aQ, hΔ_eq_aQ⟩ := exactness_holo_diff I Q_d m₁ m₀ d A B hA_ne hB_ne uA uB huA huB hA_fac hB_fac hf_div
  have haQ_eq : ∀ j : Fin 3, aQ j = ((-∑ k ∈ I, hCoeffs (Q_d k) (m₁ k) (m₀ k) j : ℤ_[7]) : ℚ_[7]) := fun j =>
    exactness_aQ_eq I Q_d m₁ m₀ d A B hA_ne hB_ne hB_inf U_inf uA uB huB hu_mod7 hA_fac hB_fac hU_inf hf_div aQ hΔ_eq_aQ j
  -- Pull back `hΔ_eq_aQ` onto the disjoint target disk `Q` at `m = 0` and integrate from `n₀` to `n₁`!
  have hIQ_empty : I.filter (fun k => Q_d k = Q) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk => (hne k hk).symm
  let uBInvQ := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).unit⁻¹.1
  let fQ_ps : PowerSeries ℤ_[7] := uA Q * uBInvQ
  have hfQ_nz : PadicInt.toZMod (PowerSeries.constantCoeff fQ_ps) ≠ 0 := by
    have hmul1 : uB Q * uBInvQ = 1 :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).mul_val_inv
    have hprod1 : PadicInt.toZMod (PowerSeries.constantCoeff (uB Q)) *
        PadicInt.toZMod (PowerSeries.constantCoeff uBInvQ) = 1 := by
      rw [← map_mul, ← map_mul, hmul1, map_one, map_one]
    have hinv_nz : PadicInt.toZMod (PowerSeries.constantCoeff uBInvQ) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hprod1; exact zero_ne_one hprod1
    dsimp only [fQ_ps]; rw [map_mul, map_mul]; exact mul_ne_zero (huA Q) hinv_nz
  let invFQ_ps := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ_nz)).unit⁻¹.1
  have hpull_eq : ∑ k ∈ I.attach, thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) =
      derivPS fQ_ps * invFQ_ps := by
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
    have hψ_inj : Function.Injective ψ := fun p1 p2 h => by
      change HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) p1) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) p2) at h
      have h1 := ofPS_injective h
      apply PowerSeries.ext; intro n
      exact PadicInt.coe_inj.mp (by simpa using congrArg (PowerSeries.coeff n) h1)
    have hfQ_emb : ptLaurentEmb Q 0 fUnit.val = ψ fQ_ps := by
      have h1 : ptLaurentEmb Q 0 fUnit.val = ψ (evalV_PS d A Q) / ψ (evalV_PS d B Q) := by
        change ptLaurentEmb Q 0 (Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
          Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)) = _
        rw [map_div₀, ptLaurentEmb_toFuncField_Z7, ptLaurentEmb_toFuncField_Z7,
          shiftPS_zero, shiftPS_zero, shiftPS_zero]
        exact div_div_div_cancel_right₀ (by simpa [shiftPS_zero] using pow_ne_zero d (disk_zPS_shift_Q7_ne_zero Q 0)) _ _
      rw [h1, hA_fac Q, hB_fac Q, hIQ_empty, Finset.prod_empty, one_mul, Finset.prod_empty, one_mul]
      have huB_inv : uB Q * uBInvQ = 1 :=
        (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).mul_val_inv
      have huBL : ψ (uB Q) * ψ uBInvQ = 1 := by rw [← map_mul, huB_inv, map_one]
      have huB_ne : ψ (uB Q) ≠ 0 := fun h0 => by rw [h0, zero_mul] at huBL; exact zero_ne_one huBL
      rw [div_eq_iff huB_ne]; dsimp only [fQ_ps]; rw [map_mul, mul_assoc, mul_comm (ψ uBInvQ), huBL, mul_one]
    have hdlog_Q : ptLaurentEmb Q 0 (dlogRatio fUnit.val) * ψ ((diskSpec Q).omegaPullPS 2) =
        ψ (derivPS fQ_ps * invFQ_ps) := by
      have h := ptLaurentEmb_dlogRatio Q 0 fUnit.ne_zero
      rw [shiftPS_zero, hfQ_emb] at h
      change ptLaurentEmb Q 0 (dlogRatio fUnit.val) * ψ ((diskSpec Q).omegaPullPS 2) = laurentDeriv (ψ fQ_ps) / ψ fQ_ps at h
      rw [h]
      have hfL : ψ fQ_ps * ψ invFQ_ps = 1 := by
        rw [← map_mul, (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ_nz)).mul_val_inv, map_one]
      have hf_ne' : ψ fQ_ps ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfL; exact zero_ne_one hfL
      have hder : laurentDeriv (ψ fQ_ps) = ψ (derivPS fQ_ps) := by
        change laurentDeriv (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) fQ_ps)) = _
        rw [laurentDeriv_ofPS, psDeriv_map, psDeriv_eq_derivPS]; rfl
      rw [hder, div_eq_iff hf_ne', map_mul, mul_assoc, mul_comm (ψ invFQ_ps), hfL, mul_one]
    have hEqQ := congrArg (fun g => ptLaurentEmb Q 0 g * ψ ((diskSpec Q).omegaPullPS 2)) hΔ_eq_aQ
    rw [map_sub, sub_mul, map_sum, Finset.sum_mul, map_sum, Finset.sum_mul, hdlog_Q] at hEqQ
    have hrQ : ∑ k ∈ I, ptLaurentEmb Q 0 (rRaw (Q_d k) (m₁ k) (m₀ k)) * ψ ((diskSpec Q).omegaPullPS 2) =
        ψ (∑ k ∈ I.attach, rawThirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2)) := by
      rw [map_sum, ← Finset.sum_attach I (fun k => ptLaurentEmb Q 0 (rRaw (Q_d k) (m₁ k) (m₀ k)) * ψ ((diskSpec Q).omegaPullPS 2))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h := ptLaurentEmb_rRaw_mul_omega2_disj (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) 0
      rw [shiftPS_zero, shiftPS_zero] at h; exact h
    have hwQ : ∑ j : Fin 3, ptLaurentEmb Q 0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (aQ j) * omegaRatioFunc j) *
          ψ ((diskSpec Q).omegaPullPS 2) =
        ψ (∑ j : Fin 3, PowerSeries.C (-∑ k ∈ I, hCoeffs (Q_d k) (m₁ k) (m₀ k) j) * (diskSpec Q).omegaPullPS j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ptLaurentEmb_algebraMap_Q7, haQ_eq j, mul_assoc]
      have hω := ptLaurentEmb_omegaPull_eq Q 0 j
      rw [shiftPS_zero, shiftPS_zero] at hω
      change ψ ((diskSpec Q).omegaPullPS j) = ptLaurentEmb Q 0 (omegaRatioFunc j) * ψ ((diskSpec Q).omegaPullPS 2) at hω
      rw [← hω, map_mul]
      congr 1
      change HahnSeries.C ((-∑ k ∈ I, hCoeffs (Q_d k) (m₁ k) (m₀ k) j : ℤ_[7]) : ℚ_[7]) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C _))
      rw [PowerSeries.map_C, ofPS_C]; rfl
    rw [hrQ, hwQ, ← map_sub] at hEqQ
    have hpsQ := hψ_inj hEqQ
    unfold thirdKindPullPS
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have hsum_h : ∑ j : Fin 3, ∑ k ∈ I.attach, PowerSeries.C (hCoeffs (Q_d k.1) (m₁ k.1) (m₀ k.1) j) * (diskSpec Q).omegaPullPS j =
        -(∑ j : Fin 3, PowerSeries.C (-∑ k ∈ I, hCoeffs (Q_d k) (m₁ k) (m₀ k) j) * (diskSpec Q).omegaPullPS j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← map_sum, map_neg, neg_mul, neg_neg]
      congr 2; exact Finset.sum_attach I (fun k => hCoeffs (Q_d k) (m₁ k) (m₀ k) j)
    rw [hsum_h]; linear_combination -hpsQ
  have hint_sum : ∀ (s : Finset {x // x ∈ I}) (g : {x // x ∈ I} → PowerSeries ℤ_[7]) (n : ℤ_[7]),
      intPS (∑ k ∈ s, g k) n = ∑ k ∈ s, intPS (g k) n := by
    intro s g n
    induction s using Finset.induction_on with
    | empty =>
      have hz : ∀ k : ℕ, intPSCoeff 0 k * n ^ k = 0 := fun k => by cases k <;> simp [intPSCoeff, scaleDiv7Pow_zero]
      simp [intPS, hz]
    | insert x s hx ih => rw [Finset.sum_insert hx, intPS_add, ih, Finset.sum_insert hx]
  have hLHS : ∑ k ∈ I.attach, pairThirdKindAll (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2) n₁ n₀ =
      log7 ((evalPS (7 * n₁) (dvd_mul_right 7 n₁) fQ_ps : ℚ_[7]) /
            (evalPS (7 * n₀) (dvd_mul_right 7 n₀) fQ_ps : ℚ_[7])) := by
    rw [log7_evalPS_div_eq_intPS_logDeriv fQ_ps hfQ_nz n₁ n₀]
    change ∑ k ∈ I.attach, (intPS (thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2)) n₁ -
      intPS (thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2)) n₀) = _
    rw [Finset.sum_sub_distrib,
      (hint_sum I.attach (fun k => thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2)) n₁).symm,
      (hint_sum I.attach (fun k => thirdKindPullPS (Q_d k.1) (m₁ k.1) (m₀ k.1) Q (hne k.1 k.2)) n₀).symm,
      hpull_eq]
  rw [hLHS]; congr 1
  have hev_AB : ∀ (g : Stage2.V d ℤ_[7]) (n : ℤ_[7]),
      Stage2.evalV d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g)
        ((diskParam Q n).1 : ℚ_[7]) ((diskParam Q n).2.1 : ℚ_[7]) ((diskParam Q n).2.2 : ℚ_[7]) =
      ((evalPS (7 * n) (dvd_mul_right 7 n) (evalV_PS d g Q) : ℤ_[7]) : ℚ_[7]) := fun g n => by
    rw [evalV_PS, Stage2.mapV_evalV]
    have hmc : Stage2.mapV d (evalPS (7 * n) (dvd_mul_right 7 n)) (Stage2.mapV d PowerSeries.C g) = g := by
      funext t; simp [Stage2.mapV, evalPS_C]
    rw [hmc]
    exact (Stage2.mapV_evalV d (algebraMap ℤ_[7] ℚ_[7]) g _ _ _).symm
  have hev_nz : ∀ (u : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0 →
      ∀ n : ℤ_[7], ((evalPS (7 * n) (dvd_mul_right 7 n) u : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun u hu n h0 => by
    have hz := PadicInt.coe_eq_zero.mp h0
    have hm := toZMod_evalPS (dvd_mul_right 7 n) u
    rw [hz, map_zero] at hm; exact hu hm.symm
  have hA1 : Stage2.evalV d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A)
      ((diskParam Q n₁).1 : ℚ_[7]) ((diskParam Q n₁).2.1 : ℚ_[7]) ((diskParam Q n₁).2.2 : ℚ_[7]) ≠ 0 := by
    rw [hev_AB, hA_fac Q, hIQ_empty, Finset.prod_empty, one_mul]; exact hev_nz (uA Q) (huA Q) n₁
  have hB1 : Stage2.evalV d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)
      ((diskParam Q n₁).1 : ℚ_[7]) ((diskParam Q n₁).2.1 : ℚ_[7]) ((diskParam Q n₁).2.2 : ℚ_[7]) ≠ 0 := by
    rw [hev_AB, hB_fac Q, hIQ_empty, Finset.prod_empty, one_mul]; exact hev_nz (uB Q) (huB Q) n₁
  have hA0 : Stage2.evalV d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A)
      ((diskParam Q n₀).1 : ℚ_[7]) ((diskParam Q n₀).2.1 : ℚ_[7]) ((diskParam Q n₀).2.2 : ℚ_[7]) ≠ 0 := by
    rw [hev_AB, hA_fac Q, hIQ_empty, Finset.prod_empty, one_mul]; exact hev_nz (uA Q) (huA Q) n₀
  have hB0 : Stage2.evalV d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)
      ((diskParam Q n₀).1 : ℚ_[7]) ((diskParam Q n₀).2.1 : ℚ_[7]) ((diskParam Q n₀).2.2 : ℚ_[7]) ≠ 0 := by
    rw [hev_AB, hB_fac Q, hIQ_empty, Finset.prod_empty, one_mul]; exact hev_nz (uB Q) (huB Q) n₀
  have hev_fUnit : Stage2.evalDiv fUnit
      (Finsupp.single (Stage2.ptPlace (diskParamPt Q n₁)) 1 -
       Finsupp.single (Stage2.ptPlace (diskParamPt Q n₀)) 1) =
      ((evalPS (7 * n₁) (dvd_mul_right 7 n₁) fQ_ps : ℤ_[7]) : ℚ_[7]) /
      ((evalPS (7 * n₀) (dvd_mul_right 7 n₀) fQ_ps : ℤ_[7]) : ℚ_[7]) := by
    have hdiv := Stage2.evalDiv_divHomRatio_ptPlace (d := d) (F := ℚ_[7])
      (hne1 := diskParam_coe_ne Q n₁) (hQ1 := diskParam_coe_qfPoly Q n₁)
      (hne2 := diskParam_coe_ne Q n₀) (hQ2 := diskParam_coe_qfPoly Q n₀) hA1 hB1 hA0 hB0
    have hu_eq : Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) (fun h => hA1 (by rw [h, Stage2.evalV_zero])) /
        Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) (fun h => hB1 (by rw [h, Stage2.evalV_zero])) =
        fUnit := by ext; rfl
    dsimp only at hdiv
    rw [hu_eq] at hdiv
    change Stage2.evalDiv fUnit
      (Finsupp.single (Stage2.ptPlace (diskParamPt Q n₁)) 1 -
       Finsupp.single (Stage2.ptPlace (diskParamPt Q n₀)) 1) = _ at hdiv
    rw [hdiv, hev_AB A n₁, hev_AB B n₁, hev_AB A n₀, hev_AB B n₀,
      hA_fac Q, hB_fac Q, hIQ_empty, Finset.prod_empty, one_mul, Finset.prod_empty, one_mul]
    have hinv_ev : ∀ n : ℤ_[7],
        ((evalPS (7 * n) (dvd_mul_right 7 n) (uB Q) : ℤ_[7]) : ℚ_[7]) *
        ((evalPS (7 * n) (dvd_mul_right 7 n) uBInvQ : ℤ_[7]) : ℚ_[7]) = 1 := fun n => by
      rw [← PadicInt.coe_mul, ← map_mul,
        (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).mul_val_inv,
        map_one, PadicInt.coe_one]
    have hq_ev : ∀ n : ℤ_[7],
        ((evalPS (7 * n) (dvd_mul_right 7 n) (uA Q) : ℤ_[7]) : ℚ_[7]) /
        ((evalPS (7 * n) (dvd_mul_right 7 n) (uB Q) : ℤ_[7]) : ℚ_[7]) =
        ((evalPS (7 * n) (dvd_mul_right 7 n) fQ_ps : ℤ_[7]) : ℚ_[7]) := fun n => by
      dsimp only [fQ_ps]; rw [map_mul, PadicInt.coe_mul, div_eq_iff (hev_nz (uB Q) (huB Q) n),
        mul_assoc, mul_comm ((evalPS (7 * n) (dvd_mul_right 7 n) uBInvQ : ℤ_[7]) : ℚ_[7]),
        hinv_ev n, mul_one]
    rw [hq_ev n₁, hq_ev n₀]
  have hev_const : Stage2.evalDiv fUnit
      (Finsupp.single (Stage2.ptPlace (diskParamPt Q n₁)) 1 -
       Finsupp.single (Stage2.ptPlace (diskParamPt Q n₀)) 1) =
      Stage2.evalDiv f
        (Finsupp.single (Stage2.ptPlace (diskParamPt Q n₁)) 1 -
         Finsupp.single (Stage2.ptPlace (diskParamPt Q n₀)) 1) := by
    let cU : (Stage2.QfFuncField ℚ_[7])ˣ := Units.mk0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c)
      (fun h0 => hc ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h0.trans (map_zero _).symm)))
    have hdeg_c : Stage2.evalDiv cU
        (Finsupp.single (Stage2.ptPlace (diskParamPt Q n₁)) 1 -
         Finsupp.single (Stage2.ptPlace (diskParamPt Q n₀)) 1) = 1 := by
      rw [sub_eq_add_neg, Stage2.evalDiv_add cU (fun p _ => Stage2.ordAt_const p hc) (fun p _ => Stage2.ordAt_const p hc),
        show -(Finsupp.single (Stage2.ptPlace (diskParamPt Q n₀)) (1 : ℤ)) =
          (-1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q n₀)) (1 : ℤ) by simp,
        Stage2.evalDiv_zsmul cU (-1) (fun p _ => Stage2.ordAt_const p hc),
        Stage2.evalDiv_single cU _ 1, Stage2.evalDiv_single cU _ 1]
      have hnr : ∀ P : Stage2.QfPoint ℚ_[7], Stage2.normRes (Stage2.ptPlace P) cU.val = c := fun P => by
        change Stage2.normRes (Stage2.ptPlace P) (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c) = c
        rw [Stage2.normRes_const, Stage2.placeDeg_ptPlace, pow_one]
      rw [hnr, hnr, zpow_one, zpow_neg_one, mul_inv_cancel₀ hc]
    have hdisj_f : ∀ p ∈ (Finsupp.single (Stage2.ptPlace (diskParamPt Q n₁)) (1 : ℤ) -
        Finsupp.single (Stage2.ptPlace (diskParamPt Q n₀)) (1 : ℤ)).support,
        Stage2.ordAt p f = 0 := by
      intro p hp
      rw [Finsupp.mem_support_iff] at hp
      have h1 := congrFun (congrArg DFunLike.coe hf) p
      have hsum_app : ∀ (s : Finset ι) (F : ι → Stage2.Div ℚ_[7]) (u : Stage2.Place ℚ_[7]),
          (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ihs => simp
      rw [Stage2.divFuncRaw_apply, hsum_app] at h1
      rw [h1]
      have hp_eq : p = Stage2.ptPlace (diskParamPt Q n₁) ∨ p = Stage2.ptPlace (diskParamPt Q n₀) := by
        by_contra hnot; push Not at hnot
        apply hp
        rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2, sub_self]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne_pt : ∀ n m : ℤ_[7], Stage2.ptPlace (diskParamPt Q n) ≠ Stage2.ptPlace (diskParamPt (Q_d k) m) :=
        fun n m heq => hne k hk (ptPlace_diskParamPt_inj heq).1
      rw [Finsupp.sub_apply]
      rcases hp_eq with rfl | rfl
      · rw [Finsupp.single_eq_of_ne (hne_pt n₁ (m₁ k)), Finsupp.single_eq_of_ne (hne_pt n₁ (m₀ k)), sub_self]
      · rw [Finsupp.single_eq_of_ne (hne_pt n₀ (m₁ k)), Finsupp.single_eq_of_ne (hne_pt n₀ (m₀ k)), sub_self]
    rw [hfUnit_eq, Stage2.evalDiv_mul cU f (fun p _ => Stage2.ordAt_const p hc) hdisj_f, hdeg_c, one_mul]
  rw [← hev_const, hev_fUnit]

end BdmtvSplitCartan13.Stage4
