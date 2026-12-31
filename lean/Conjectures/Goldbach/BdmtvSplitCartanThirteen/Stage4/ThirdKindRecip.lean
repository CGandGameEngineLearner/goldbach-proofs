import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCerts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindPairing
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindBidiff

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Foundation 6e: Exact Coleman-Gross Reciprocity and Mod 7^5 Evaluation

Proves `pairThirdKindAll_eq_doubleIntBidiff` and exact reciprocity `pairThirdKind_reciprocity`
on every disjoint pair of residue disks `Q_2 ≠ Q_1`, and provides the computable mod `7^5`
bivariate evaluator `ModBiv4` together with the verified `(P1, m=3)` vs `(P4, n=5)` unit test
(`= 16072 mod 7^5` in both directions).
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology

/-- **Core Identification Theorem**: `pairThirdKindAll` equals the symmetric canonical bidifferential
  double integral `doubleIntBidiff` on EVERY disjoint pair of residue disks `Q₂ ≠ Q₁`! -/
private lemma pairThirdKindAll_diffQuot_tendsto (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ m : ℤ_[7]) :
    Tendsto (fun h : ℕ =>
      ((pairThirdKindAll Q₁ (m + (7 : ℤ_[7]) ^ h) 0 Q₂ hne n₁ n₀ -
        pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀ : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
      atTop (nhds ((intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne)) n₁ -
        intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne)) n₀ : ℤ_[7]) : ℚ_[7])) := by
  let S₁ := diskSpec Q₁; let S₂ := diskSpec Q₂
  let uvw := toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS
  let omU := PowerSeries.C S₂.sign * S₂.invDQPS
  let rawQ : ℤ_[7] → PowerSeries ℤ_[7] := fun m' =>
    if htan : tanLineNonzeroMod7 Q₁ Q₂ = true then
      let invL := (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m' m).unit⁻¹.1
      PowerSeries.C (-S₁.sign) * (rawConic S₁ m' m).eval PowerSeries.C uvw.1 uvw.2.1 * invL * omU
    else
      let htanF : tanLineNonzeroMod7 Q₁ Q₂ = false := Bool.eq_false_iff.mpr htan
      let invB := (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m' m).unit⁻¹.1
      PowerSeries.C S₁.sign *
        (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m' m) (secantB S₁ m' m)
          uvw.1 uvw.2.1 uvw.2.2 * invB * omU
  let hInfQ : ℤ_[7] → Fin 3 → ℤ_[7] := fun m' j =>
    let uvwI := toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7
    let lSer := secantLineHom Ser2Z7.ofZ7Hom S₁ m' m xSer2Z7 ySer2Z7 zSer2Z7
    cupInf2Z7 (Ser2Z7.ofZ7 (-S₁.sign) * (rawConic S₁ m' m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1 *
      Ser2Z7.inv lSer (secantLine_inf_ne_zero Q₁ m' m) * invDQSer2Z7) j
  -- `7^h ∣ (rawQ (m + 7^h) - rawQ m)` coefficient-wise AND `7^h ∣ (hInfQ (m + 7^h) j - hInfQ m j)`!
  have h7h_a : ∀ h : ℕ, (7 : ℤ_[7]) ^ h ∣ (secantA S₁ (m + (7 : ℤ_[7]) ^ h) m - secantA S₁ m m) := fun h =>
    dvd_trans (pow_dvd_pow 7 (Nat.le_succ h)) (seven_pow_dvd_slopeW_sub S₁ m h)
  have h7h_v : ∀ h : ℕ, (7 : ℤ_[7]) ^ h ∣ (S₁.paramV (m + (7 : ℤ_[7]) ^ h) - S₁.paramV m) := fun h => by
    have hd : S₁.paramV (m + (7 : ℤ_[7]) ^ h) - S₁.paramV m = 7 * (7 : ℤ_[7]) ^ h := by
      cases hc : S₁.chart <;> simp [DiskSpec.paramV, hc] <;> ring
    rw [hd]; exact dvd_mul_left _ _
  have h7h_b : ∀ h : ℕ, (7 : ℤ_[7]) ^ h ∣ (secantB S₁ (m + (7 : ℤ_[7]) ^ h) m - secantB S₁ m m) := fun h => by
    have hd : secantB S₁ (m + (7 : ℤ_[7]) ^ h) m - secantB S₁ m m =
        -(secantA S₁ (m + (7 : ℤ_[7]) ^ h) m - secantA S₁ m m) * S₁.paramV m := by
      unfold secantB; ring
    rw [hd]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (h7h_a h)) _
  have h7h_conic : ∀ h : ℕ,
      (7 : ℤ_[7]) ^ h ∣ ((rawConic S₁ (m + (7 : ℤ_[7]) ^ h) m).c2 - (rawConic S₁ m m).c2) ∧
      (7 : ℤ_[7]) ^ h ∣ ((rawConic S₁ (m + (7 : ℤ_[7]) ^ h) m).c1 - (rawConic S₁ m m).c1) ∧
      (7 : ℤ_[7]) ^ h ∣ ((rawConic S₁ (m + (7 : ℤ_[7]) ^ h) m).c0 - (rawConic S₁ m m).c0) := fun h => by
    have hmod_a : PadicInt.toZModPow h (secantA S₁ (m + (7 : ℤ_[7]) ^ h) m) = PadicInt.toZModPow h (secantA S₁ m m) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact (toZModPow_eq_zero_iff_dvd_seven_pow h _).mpr (h7h_a h))
    have hmod_b : PadicInt.toZModPow h (secantB S₁ (m + (7 : ℤ_[7]) ^ h) m) = PadicInt.toZModPow h (secantB S₁ m m) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact (toZModPow_eq_zero_iff_dvd_seven_pow h _).mpr (h7h_b h))
    have hmod_v : PadicInt.toZModPow h (S₁.paramV (m + (7 : ℤ_[7]) ^ h)) = PadicInt.toZModPow h (S₁.paramV m) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact (toZModPow_eq_zero_iff_dvd_seven_pow h _).mpr (h7h_v h))
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [← toZModPow_eq_zero_iff_dvd_seven_pow, map_sub, sub_eq_zero]
       simp only [rawConic, Deg4Form.rawConic, Deg4Form.quarticOnLine, map_add, map_sub, map_mul, map_pow, map_ofNat,
         hmod_a, hmod_b, hmod_v])
  -- Congruence mod `7^h` for `rawQ (m + 7^h)` and `rawQ m` (hence `intPS (rawQ (m + 7^h)) n - intPS (rawQ m) n` is divisible by `7^h`!)
  have h7h_raw : ∀ h : ℕ, ∀ k : ℕ, (7 : ℤ_[7]) ^ h ∣ PowerSeries.coeff k (rawQ (m + (7 : ℤ_[7]) ^ h) - rawQ m) := by
    intro h k
    -- Lift the ring hom `toZModPow h` to `PowerSeries (ZMod (7^h))`!
    let π : PowerSeries ℤ_[7] →+* PowerSeries (ZMod (7 ^ h)) := PowerSeries.map (PadicInt.toZModPow h)
    have hmod_a : PadicInt.toZModPow h (secantA S₁ (m + (7 : ℤ_[7]) ^ h) m) = PadicInt.toZModPow h (secantA S₁ m m) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact (toZModPow_eq_zero_iff_dvd_seven_pow h _).mpr (h7h_a h))
    have hmod_b : PadicInt.toZModPow h (secantB S₁ (m + (7 : ℤ_[7]) ^ h) m) = PadicInt.toZModPow h (secantB S₁ m m) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact (toZModPow_eq_zero_iff_dvd_seven_pow h _).mpr (h7h_b h))
    have hmod_v : PadicInt.toZModPow h (S₁.paramV (m + (7 : ℤ_[7]) ^ h)) = PadicInt.toZModPow h (S₁.paramV m) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact (toZModPow_eq_zero_iff_dvd_seven_pow h _).mpr (h7h_v h))
    have hπ_eq : π (rawQ (m + (7 : ℤ_[7]) ^ h)) = π (rawQ m) := by
      dsimp only [rawQ]
      split_ifs with htan
      · have hL_eq : π (secantLineHom PowerSeries.C S₁ (m + (7 : ℤ_[7]) ^ h) m S₂.xPS S₂.yPS S₂.zPS) =
            π (secantLineHom PowerSeries.C S₁ m m S₂.xPS S₂.yPS S₂.zPS) := by
          cases hc : S₁.chart <;>
            simp [secantLineHom, toUVW, hc, π, PowerSeries.map_C, hmod_a, hmod_b]
        have hinv_eq : π (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan (m + (7 : ℤ_[7]) ^ h) m).unit⁻¹.1 =
            π (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m m).unit⁻¹.1 := by
          have hm1 := congrArg π (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan (m + (7 : ℤ_[7]) ^ h) m).mul_val_inv
          have hm2 := congrArg π (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m m).val_inv_mul
          rw [map_mul, map_one, hL_eq] at hm1
          rw [map_mul, map_one] at hm2
          calc π (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan (m + (7 : ℤ_[7]) ^ h) m).unit⁻¹.1
              = (π (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m m).unit⁻¹.1 *
                  π (secantLineHom PowerSeries.C S₁ m m S₂.xPS S₂.yPS S₂.zPS)) *
                  π (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan (m + (7 : ℤ_[7]) ^ h) m).unit⁻¹.1 := by rw [hm2, one_mul]
            _ = π (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m m).unit⁻¹.1 * 1 := by rw [mul_assoc, hm1]
            _ = _ := mul_one _
        rcases h7h_conic h with ⟨hc2, hc1, hc0⟩
        have hm2 : PadicInt.toZModPow h (rawConic S₁ (m + (7 : ℤ_[7]) ^ h) m).c2 = PadicInt.toZModPow h (rawConic S₁ m m).c2 :=
          sub_eq_zero.mp (by rw [← map_sub]; exact (toZModPow_eq_zero_iff_dvd_seven_pow h _).mpr hc2)
        have hm1 : PadicInt.toZModPow h (rawConic S₁ (m + (7 : ℤ_[7]) ^ h) m).c1 = PadicInt.toZModPow h (rawConic S₁ m m).c1 :=
          sub_eq_zero.mp (by rw [← map_sub]; exact (toZModPow_eq_zero_iff_dvd_seven_pow h _).mpr hc1)
        have hm0 : PadicInt.toZModPow h (rawConic S₁ (m + (7 : ℤ_[7]) ^ h) m).c0 = PadicInt.toZModPow h (rawConic S₁ m m).c0 :=
          sub_eq_zero.mp (by rw [← map_sub]; exact (toZModPow_eq_zero_iff_dvd_seven_pow h _).mpr hc0)
        simp only [map_mul, hinv_eq, QuadForm2.eval, map_add, π, PowerSeries.map_C, hm2, hm1, hm0]
      · have htanF : tanLineNonzeroMod7 Q₁ Q₂ = false := Bool.eq_false_iff.mpr htan
        have hB_eq : π ((uvw.2.1 - PowerSeries.C (S₁.paramV (m + (7 : ℤ_[7]) ^ h)) * uvw.1) *
              (uvw.2.1 - PowerSeries.C (S₁.paramV m) * uvw.1)) =
            π ((uvw.2.1 - PowerSeries.C (S₁.paramV m) * uvw.1) *
              (uvw.2.1 - PowerSeries.C (S₁.paramV m) * uvw.1)) := by
          simp [π, PowerSeries.map_C, hmod_v]
        have hinv_eq : π (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF (m + (7 : ℤ_[7]) ^ h) m).unit⁻¹.1 =
            π (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m m).unit⁻¹.1 := by
          have hm1 := congrArg π (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF (m + (7 : ℤ_[7]) ^ h) m).mul_val_inv
          have hm2 := congrArg π (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m m).val_inv_mul
          rw [map_mul, map_one] at hm1 hm2
          change π ((uvw.2.1 - PowerSeries.C (S₁.paramV (m + (7 : ℤ_[7]) ^ h)) * uvw.1) *
              (uvw.2.1 - PowerSeries.C (S₁.paramV m) * uvw.1)) * _ = 1 at hm1
          rw [hB_eq] at hm1
          calc π (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF (m + (7 : ℤ_[7]) ^ h) m).unit⁻¹.1
              = (π (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m m).unit⁻¹.1 * _) *
                  π (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF (m + (7 : ℤ_[7]) ^ h) m).unit⁻¹.1 := by rw [hm2, one_mul]
            _ = π (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m m).unit⁻¹.1 * 1 := by rw [mul_assoc, hm1]
            _ = _ := mul_one _
        have hH_eq' : π ((chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ (m + (7 : ℤ_[7]) ^ h) m)
              (secantB S₁ (m + (7 : ℤ_[7]) ^ h) m) uvw.1 uvw.2.1 uvw.2.2) =
            π ((chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m m) (secantB S₁ m m) uvw.1 uvw.2.1 uvw.2.2) := by
          simp only [Deg4Form.cubicH, map_add, map_mul, map_pow, π, PowerSeries.map_C, hmod_a, hmod_b]
        simp only [map_mul, hH_eq', hinv_eq]
    rw [← toZModPow_eq_zero_iff_dvd_seven_pow]
    have hc := congrArg (PowerSeries.coeff k) (sub_eq_zero.mpr hπ_eq)
    simpa [π, PowerSeries.coeff_map, map_sub] using hc
  have h7h_intRaw : ∀ (h : ℕ) (n : ℤ_[7]), (7 : ℤ_[7]) ^ h ∣ (intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n - intPS (rawQ m) n) := by
    intro h n
    have hsub : intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n - intPS (rawQ m) n = intPS (rawQ (m + (7 : ℤ_[7]) ^ h) - rawQ m) n := by
      have ha := intPS_add (rawQ (m + (7 : ℤ_[7]) ^ h) - rawQ m) (rawQ m) n
      rw [sub_add_cancel] at ha; linear_combination ha
    rw [hsub, ← norm_le_seven_neg_pow_iff_dvd, intPS]
    refine norm_tsum_le_of_forall_norm_le (by positivity) (summable_intPS_term _ n) fun k => ?_
    cases k with
    | zero => simp [intPSCoeff]
    | succ r =>
      rcases h7h_raw h r with ⟨q, hq⟩
      have hd : (7 : ℤ_[7]) ^ h ∣ intPSCoeff (rawQ (m + (7 : ℤ_[7]) ^ h) - rawQ m) (r + 1) * n ^ (r + 1) := by
        simp only [intPSCoeff, hq, scaleDiv7Pow_mul_left]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact (norm_le_seven_neg_pow_iff_dvd h _).mpr hd
  have h7h_hInf : ∀ (h : ℕ) (j : Fin 3), (7 : ℤ_[7]) ^ h ∣ (hInfQ (m + (7 : ℤ_[7]) ^ h) j - hInfQ m j) := by
    intro h j
    -- Notice `invL(m + 7^h) - invL(m) = - invL(m + 7^h) * (L(m + 7^h) - L(m)) * invL(m)`,
    -- and `7^h ∣ (L(m + 7^h) - L(m))`!
    let uvwI := toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7
    let Lh := secantLineHom Ser2Z7.ofZ7Hom S₁ (m + (7 : ℤ_[7]) ^ h) m xSer2Z7 ySer2Z7 zSer2Z7
    let L0 := secantLineHom Ser2Z7.ofZ7Hom S₁ m m xSer2Z7 ySer2Z7 zSer2Z7
    let iLh := Ser2Z7.inv Lh (secantLine_inf_ne_zero Q₁ (m + (7 : ℤ_[7]) ^ h) m)
    let iL0 := Ser2Z7.inv L0 (secantLine_inf_ne_zero Q₁ m m)
    rcases h7h_a h with ⟨qa, hqa⟩
    rcases h7h_b h with ⟨qb, hqb⟩
    rcases h7h_conic h with ⟨⟨q2, hq2⟩, ⟨q1, hq1⟩, ⟨q0, hq0⟩⟩
    have hL_diff : Lh - L0 = Ser2Z7.ofZ7 ((7 : ℤ_[7]) ^ h) * (-(Ser2Z7.ofZ7 qa * uvwI.2.1 + Ser2Z7.ofZ7 qb * uvwI.1)) := by
      have hofZ7 : ∀ x : ℤ_[7], Ser2Z7.ofZ7Hom x = Ser2Z7.ofZ7 x := fun _ => rfl
      have haS := congrArg Ser2Z7.ofZ7Hom hqa
      have hbS := congrArg Ser2Z7.ofZ7Hom hqb
      rw [map_sub, map_mul] at haS hbS
      simp only [hofZ7] at haS hbS
      dsimp only [Lh, L0, secantLineHom, uvwI]
      simp only [hofZ7]
      linear_combination -uvwI.2.1 * haS - uvwI.1 * hbS
    have hiL_diff : iLh - iL0 = -(iLh * (Lh - L0) * iL0) := by
      have h1 : Lh * iLh = 1 := Ser2Z7.mul_inv _ _
      have h2 : L0 * iL0 = 1 := Ser2Z7.mul_inv _ _
      calc iLh - iL0 = iLh * (L0 * iL0) - (Lh * iLh) * iL0 := by rw [h1, h2, mul_one, one_mul]
        _ = -(iLh * (Lh - L0) * iL0) := by ring
    have hC_diff : (rawConic S₁ (m + (7 : ℤ_[7]) ^ h) m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1 -
        (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1 =
        Ser2Z7.ofZ7 ((7 : ℤ_[7]) ^ h) * (Ser2Z7.ofZ7 q2 * uvwI.2.1 ^ 2 + Ser2Z7.ofZ7 q1 * uvwI.1 * uvwI.2.1 + Ser2Z7.ofZ7 q0 * uvwI.1 ^ 2) := by
      have hofZ7 : ∀ x : ℤ_[7], Ser2Z7.ofZ7Hom x = Ser2Z7.ofZ7 x := fun _ => rfl
      have h2S := congrArg Ser2Z7.ofZ7Hom hq2
      have h1S := congrArg Ser2Z7.ofZ7Hom hq1
      have h0S := congrArg Ser2Z7.ofZ7Hom hq0
      rw [map_sub, map_mul] at h2S h1S h0S
      simp only [hofZ7] at h2S h1S h0S
      dsimp only [QuadForm2.eval]
      simp only [hofZ7]
      linear_combination uvwI.2.1 ^ 2 * h2S + uvwI.1 * uvwI.2.1 * h1S + uvwI.1 ^ 2 * h0S
    let Ch := (rawConic S₁ (m + (7 : ℤ_[7]) ^ h) m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1
    let C0 := (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1
    have hW_diff : Ser2Z7.ofZ7 (-S₁.sign) * Ch * iLh * invDQSer2Z7 -
        Ser2Z7.ofZ7 (-S₁.sign) * C0 * iL0 * invDQSer2Z7 =
        Ser2Z7.ofZ7 ((7 : ℤ_[7]) ^ h) *
          (Ser2Z7.ofZ7 (-S₁.sign) * ((Ser2Z7.ofZ7 q2 * uvwI.2.1 ^ 2 + Ser2Z7.ofZ7 q1 * uvwI.1 * uvwI.2.1 + Ser2Z7.ofZ7 q0 * uvwI.1 ^ 2) * iLh -
            C0 * iLh * (-(Ser2Z7.ofZ7 qa * uvwI.2.1 + Ser2Z7.ofZ7 qb * uvwI.1)) * iL0) * invDQSer2Z7) := by
      linear_combination (Ser2Z7.ofZ7 (-S₁.sign) * iLh * invDQSer2Z7) * hC_diff
        + (Ser2Z7.ofZ7 (-S₁.sign) * C0 * invDQSer2Z7) * hiL_diff
        - (Ser2Z7.ofZ7 (-S₁.sign) * C0 * iLh * iL0 * invDQSer2Z7) * hL_diff
    change cupInf2Z7 _ j - cupInf2Z7 _ j |> ((7 : ℤ_[7]) ^ h ∣ ·)
    rw [← cupInf2Z7_sub, hW_diff, cupInf2Z7_ofZ7_mul]
    exact dvd_mul_right _ _
  have htend_raw : Tendsto (fun h : ℕ =>
      ((intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₁ - intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₀ : ℤ_[7]) : ℚ_[7]))
      atTop (nhds ((intPS (rawQ m) n₁ - intPS (rawQ m) n₀ : ℤ_[7]) : ℚ_[7])) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Tendsto (fun h : ℕ => ((7 : ℝ)⁻¹) ^ h) atTop (nhds 0) :=
      summable_geom_seven_inv.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht0
    rcases ht0 ε hε with ⟨N, hN⟩
    refine ⟨N, fun h hh => ?_⟩
    rw [dist_eq_norm, ← PadicInt.coe_sub, PadicInt.norm_coe]
    have hd : (7 : ℤ_[7]) ^ h ∣ ((intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₁ - intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₀) -
        (intPS (rawQ m) n₁ - intPS (rawQ m) n₀)) := by
      have hrew : (intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₁ - intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₀) -
          (intPS (rawQ m) n₁ - intPS (rawQ m) n₀) =
          (intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₁ - intPS (rawQ m) n₁) -
          (intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₀ - intPS (rawQ m) n₀) := by ring
      rw [hrew]; exact dvd_sub (h7h_intRaw h n₁) (h7h_intRaw h n₀)
    have hle : ‖(intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₁ - intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₀) -
        (intPS (rawQ m) n₁ - intPS (rawQ m) n₀)‖ ≤ ((7 : ℝ)⁻¹) ^ h := by
      have h1 := (norm_le_seven_neg_pow_iff_dvd h _).mpr hd
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at h1
    have hlt : ((7 : ℝ)⁻¹) ^ h < ε := by
      have h1 := hN h hh; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact lt_of_le_of_lt hle hlt
  have htend_hInf : ∀ j : Fin 3, Tendsto (fun h : ℕ => ((hInfQ (m + (7 : ℤ_[7]) ^ h) j : ℤ_[7]) : ℚ_[7]))
      atTop (nhds ((hInfQ m j : ℤ_[7]) : ℚ_[7])) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Tendsto (fun h : ℕ => ((7 : ℝ)⁻¹) ^ h) atTop (nhds 0) :=
      summable_geom_seven_inv.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht0
    rcases ht0 ε hε with ⟨N, hN⟩
    refine ⟨N, fun h hh => ?_⟩
    rw [dist_eq_norm, ← PadicInt.coe_sub, PadicInt.norm_coe]
    have hle : ‖hInfQ (m + (7 : ℤ_[7]) ^ h) j - hInfQ m j‖ ≤ ((7 : ℝ)⁻¹) ^ h := by
      have h1 := (norm_le_seven_neg_pow_iff_dvd h _).mpr (h7h_hInf h j)
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at h1
    have hlt : ((7 : ℝ)⁻¹) ^ h < ε := by
      have h1 := hN h hh; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact lt_of_le_of_lt hle hlt
  have htend_eta : ∀ j : Fin 3, Tendsto (fun h : ℕ =>
      ((intEta Q₁ j (m + (7 : ℤ_[7]) ^ h) - intEta Q₁ j m : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
      atTop (nhds ((etaPull Q₁ j m : ℤ_[7]) : ℚ_[7])) := fun j =>
    tendsto_intPS_diffQuot ((diskSpec Q₁).etaPullPS j) m
  -- Combine into the exact limit of the `F` difference quotient!
  have hF_lim : Tendsto (fun h : ℕ =>
      ((pairThirdKindAll Q₁ (m + (7 : ℤ_[7]) ^ h) 0 Q₂ hne n₁ n₀ -
        pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀ : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
      atTop (nhds ((intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne)) n₁ -
        intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne)) n₀ : ℤ_[7]) : ℚ_[7])) := by
    have htarget : ((intPS (rawQ m) n₁ - intPS (rawQ m) n₀ : ℤ_[7]) : ℚ_[7]) -
        ∑ j : Fin 3, (((hInfQ m j : ℤ_[7]) : ℚ_[7]) - ((etaPull Q₁ j m : ℤ_[7]) : ℚ_[7])) *
          ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7]) =
        ((intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne)) n₁ -
          intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne)) n₀ : ℤ_[7]) : ℚ_[7]) := by
      have htan_eq := tangent_quot_eq_bidiff Q₁ m Q₂ hne
      rw [← htan_eq]
      have hint_sub : ∀ (f g : PowerSeries ℤ_[7]) (x : ℤ_[7]), intPS (f - g) x = intPS f x - intPS g x := by
        intro f g x; have h := intPS_add (f - g) g x; rw [sub_add_cancel] at h; linear_combination -h
      have hint_sum : ∀ (f : Fin 3 → PowerSeries ℤ_[7]) (x : ℤ_[7]),
          intPS (∑ j : Fin 3, f j) x = ∑ j : Fin 3, intPS (f j) x := fun f x => by
        rw [Fin.sum_univ_three, Fin.sum_univ_three, intPS_add, intPS_add]
      rw [hint_sub, hint_sub, hint_sum, hint_sum]
      simp only [intPS_C_mul]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul]
      dsimp only [intOmega, hInfQ, rawQ, S₁, S₂]
      ring
    rw [← htarget]
    have hterm : ∀ j : Fin 3, Tendsto (fun h : ℕ =>
        (((hInfQ (m + (7 : ℤ_[7]) ^ h) j : ℤ_[7]) : ℚ_[7]) -
          ((intEta Q₁ j (m + (7 : ℤ_[7]) ^ h) - intEta Q₁ j m : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h)) *
          ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7]))
        atTop (nhds ((((hInfQ m j : ℤ_[7]) : ℚ_[7]) - ((etaPull Q₁ j m : ℤ_[7]) : ℚ_[7])) *
          ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7]))) := fun j =>
      ((htend_hInf j).sub (htend_eta j)).mul_const _
    have hsum_lim : Tendsto (fun h : ℕ =>
        ((intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₁ - intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₀ : ℤ_[7]) : ℚ_[7]) -
        ∑ j : Fin 3, (((hInfQ (m + (7 : ℤ_[7]) ^ h) j : ℤ_[7]) : ℚ_[7]) -
          ((intEta Q₁ j (m + (7 : ℤ_[7]) ^ h) - intEta Q₁ j m : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h)) *
          ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7]))
        atTop (nhds (((intPS (rawQ m) n₁ - intPS (rawQ m) n₀ : ℤ_[7]) : ℚ_[7]) -
          ∑ j : Fin 3, (((hInfQ m j : ℤ_[7]) : ℚ_[7]) - ((etaPull Q₁ j m : ℤ_[7]) : ℚ_[7])) *
            ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7]))) := by
      refine htend_raw.sub ?_
      simp_rw [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    refine hsum_lim.congr fun h => ?_
    have hcoc := pairThirdKindAll_add_left Q₁ (m + (7 : ℤ_[7]) ^ h) m 0 Q₂ hne n₁ n₀
    have hdiff_eq : pairThirdKindAll Q₁ (m + (7 : ℤ_[7]) ^ h) 0 Q₂ hne n₁ n₀ -
        pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀ =
        pairThirdKindAll Q₁ (m + (7 : ℤ_[7]) ^ h) m Q₂ hne n₁ n₀ := by linear_combination hcoc
    rw [hdiff_eq]
    have hraw_fac : rawThirdKindPullPS Q₁ (m + (7 : ℤ_[7]) ^ h) m Q₂ hne =
        PowerSeries.C (7 * (7 : ℤ_[7]) ^ h) * rawQ (m + (7 : ℤ_[7]) ^ h) := by
      unfold rawThirdKindPullPS
      dsimp only [rawQ]
      split_ifs with htan
      · rw [normConic_eval, show -S₁.sign * (7 * (m + (7 : ℤ_[7]) ^ h - m)) = (7 * (7 : ℤ_[7]) ^ h) * (-S₁.sign) by ring, map_mul]
        ring
      · rw [show S₁.sign * (7 * (m + (7 : ℤ_[7]) ^ h - m)) = (7 * (7 : ℤ_[7]) ^ h) * S₁.sign by ring, map_mul]
        ring
    have hhInf_fac : ∀ j : Fin 3, hInfCoeffs Q₁ (m + (7 : ℤ_[7]) ^ h) m j =
        (7 * (7 : ℤ_[7]) ^ h) * hInfQ (m + (7 : ℤ_[7]) ^ h) j := fun j => by
      unfold hInfCoeffs
      dsimp only [hInfQ, S₁]
      rw [normConic_eval,
        show -(diskSpec Q₁).sign * (7 * (m + (7 : ℤ_[7]) ^ h - m)) = (7 * (7 : ℤ_[7]) ^ h) * (-(diskSpec Q₁).sign) by ring,
        map_mul]
      have hassoc : Ser2Z7.ofZ7Hom (7 * (7 : ℤ_[7]) ^ h) * Ser2Z7.ofZ7Hom (-(diskSpec Q₁).sign) *
          (rawConic (diskSpec Q₁) (m + (7 : ℤ_[7]) ^ h) m).eval Ser2Z7.ofZ7Hom
            (toUVW (diskSpec Q₁).chart xSer2Z7 ySer2Z7 zSer2Z7).1
            (toUVW (diskSpec Q₁).chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 *
          Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q₁) (m + (7 : ℤ_[7]) ^ h) m xSer2Z7 ySer2Z7 zSer2Z7)
            (secantLine_inf_ne_zero Q₁ (m + (7 : ℤ_[7]) ^ h) m) * invDQSer2Z7 =
          Ser2Z7.ofZ7 (7 * (7 : ℤ_[7]) ^ h) *
            (Ser2Z7.ofZ7 (-(diskSpec Q₁).sign) *
              (rawConic (diskSpec Q₁) (m + (7 : ℤ_[7]) ^ h) m).eval Ser2Z7.ofZ7Hom
                (toUVW (diskSpec Q₁).chart xSer2Z7 ySer2Z7 zSer2Z7).1
                (toUVW (diskSpec Q₁).chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 *
              Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom (diskSpec Q₁) (m + (7 : ℤ_[7]) ^ h) m xSer2Z7 ySer2Z7 zSer2Z7)
                (secantLine_inf_ne_zero Q₁ (m + (7 : ℤ_[7]) ^ h) m) * invDQSer2Z7) := by
        change Ser2Z7.ofZ7 _ * Ser2Z7.ofZ7 _ * _ * _ * _ = _; ring
      rw [hassoc, cupInf2Z7_ofZ7_mul]
    have hint_sub : ∀ (f g : PowerSeries ℤ_[7]) (x : ℤ_[7]), intPS (f - g) x = intPS f x - intPS g x := by
      intro f g x; have h1 := intPS_add (f - g) g x; rw [sub_add_cancel] at h1; linear_combination -h1
    have hint_sum : ∀ (f : Fin 3 → PowerSeries ℤ_[7]) (x : ℤ_[7]),
        intPS (∑ j : Fin 3, f j) x = ∑ j : Fin 3, intPS (f j) x := fun f x => by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, intPS_add, intPS_add]
    have hpair_exp : pairThirdKindAll Q₁ (m + (7 : ℤ_[7]) ^ h) m Q₂ hne n₁ n₀ =
        (7 * (7 : ℤ_[7]) ^ h) * (intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₁ - intPS (rawQ (m + (7 : ℤ_[7]) ^ h)) n₀) -
        ∑ j : Fin 3, ((7 * (7 : ℤ_[7]) ^ h) * hInfQ (m + (7 : ℤ_[7]) ^ h) j -
          (intEta Q₁ j (m + (7 : ℤ_[7]) ^ h) - intEta Q₁ j m)) * (intOmega Q₂ j n₁ - intOmega Q₂ j n₀) := by
      unfold pairThirdKindAll thirdKindPullPS
      rw [hint_sub, hint_sub, hint_sum, hint_sum, hraw_fac, intPS_C_mul, intPS_C_mul]
      simp only [intPS_C_mul, hCoeffs, hhInf_fac]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [intOmega]
      ring
    rw [hpair_exp]
    have h7ne : (7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero h (by norm_num))
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, padicInt_coe_ofNat 7]
    field_simp [h7ne]
  exact hF_lim

theorem pairThirdKindAll_eq_doubleIntBidiff (Q₁ : Disk11) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ = doubleIntBidiff Q₁ Q₂ hne m₁ m₀ n₁ n₀ := by
  -- Reduce to `m₀ = 0` via the exact left cocycle law!
  suffices h0 : ∀ m : ℤ_[7], pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀ = doubleIntBidiff Q₁ Q₂ hne m 0 n₁ n₀ by
    have h1 := pairThirdKindAll_add_left Q₁ m₁ m₀ 0 Q₂ hne n₁ n₀
    have h2 := doubleIntBidiff_add_left Q₁ Q₂ hne m₁ m₀ 0 n₁ n₀
    rw [h0 m₁, h0 m₀] at h1
    linear_combination h2 - h1
  -- Show `H(m) = pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀ - doubleIntBidiff Q₁ Q₂ hne m 0 n₁ n₀` is analytic with zero derivative!
  rcases pairThirdKindAll_zero_right_analytic Q₁ Q₂ hne n₁ n₀ with ⟨F_holo, hF⟩
  let gPS : PowerSeries ℤ_[7] :=
    PowerSeries.mk fun i =>
      intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n₁ -
      intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n₀
  let c : ℕ → ℚ_[7] := fun k =>
    ((PowerSeries.coeff k F_holo : ℤ_[7]) : ℚ_[7]) * (7 : ℚ_[7]) ^ k
    + ∑ j : Fin 3, ((intPSCoeff ((diskSpec Q₁).etaPullPS j) k : ℤ_[7]) : ℚ_[7]) * ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7])
    - ((intPSCoeff gPS k : ℤ_[7]) : ℚ_[7])
  let hcoe_hom : ℤ_[7] →+ ℚ_[7] :=
    { toFun := (↑·), map_zero' := PadicInt.coe_zero, map_add' := PadicInt.coe_add }
  have hcoe_cont : Continuous hcoe_hom :=
    Isometry.continuous fun x y => by simp only [edist_dist, dist_eq_norm, PadicInt.norm_def, hcoe_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← PadicInt.coe_sub]
  have hc_bound : ∀ k, ‖c k‖ ≤ 1 * ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := fun k => by
    rw [one_mul]
    have h1 : ‖((PowerSeries.coeff k F_holo : ℤ_[7]) : ℚ_[7]) * (7 : ℚ_[7]) ^ k‖ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := by
      rw [norm_mul, PadicInt.norm_coe, padic_norm_seven_pow, zpow_neg, zpow_natCast, ← inv_pow]
      have h1le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc ‖PowerSeries.coeff k F_holo‖ * ((7 : ℝ)⁻¹) ^ k ≤ 1 * ((7 : ℝ)⁻¹) ^ k :=
            mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)
        _ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := mul_le_mul_of_nonneg_right h1le (by positivity)
    have hint_le : ∀ f : PowerSeries ℤ_[7], ‖((intPSCoeff f k : ℤ_[7]) : ℚ_[7])‖ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := fun f => by
      rw [PadicInt.norm_coe]
      cases k with
      | zero => simp [intPSCoeff]
      | succ r =>
        calc ‖intPSCoeff f (r + 1)‖
            ≤ ((r + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (r + 1) :=
              norm_scaleDiv7Pow_le_linear_geom (r + 1) (Nat.succ_pos r) _
          _ ≤ ((r + 2 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (r + 1) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (r + 1)) (by positivity)
    have h2 : ‖∑ j : Fin 3, ((intPSCoeff ((diskSpec Q₁).etaPullPS j) k : ℤ_[7]) : ℚ_[7]) *
          ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7])‖ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := by
      rw [Fin.sum_univ_three]
      have hj : ∀ j : Fin 3, ‖((intPSCoeff ((diskSpec Q₁).etaPullPS j) k : ℤ_[7]) : ℚ_[7]) *
          ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7])‖ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := fun j => by
        rw [norm_mul, PadicInt.norm_coe]
        calc ‖((intPSCoeff ((diskSpec Q₁).etaPullPS j) k : ℤ_[7]) : ℚ_[7])‖ * ‖intOmega Q₂ j n₁ - intOmega Q₂ j n₀‖
            ≤ (((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k) * 1 :=
              mul_le_mul (hint_le _) (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hj 0) (hj 1))) (hj 2))
    have h3 : ‖-((intPSCoeff gPS k : ℤ_[7]) : ℚ_[7])‖ ≤ ((k + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ k := by
      rw [norm_neg]; exact hint_le gPS
    dsimp only [c]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)
  have hH_eq : ∀ m : ℤ_[7],
      ((pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀ - doubleIntBidiff Q₁ Q₂ hne m 0 n₁ n₀ : ℤ_[7]) : ℚ_[7]) =
      ∑' k : ℕ, c k * (m : ℚ_[7]) ^ k := by
    intro m
    have hG0 : doubleIntBidiff Q₁ Q₂ hne m 0 n₁ n₀ = intPS gPS m := by
      unfold doubleIntBidiff; dsimp only; rw [intPS_zero, sub_zero]
    rw [hF m, hG0, PadicInt.coe_sub, PadicInt.coe_add]
    have hsum_F : HasSum (fun k => ((PowerSeries.coeff k F_holo : ℤ_[7]) : ℚ_[7]) * (7 : ℚ_[7]) ^ k * (m : ℚ_[7]) ^ k)
        ((evalPS (7 * m) (dvd_mul_right 7 m) F_holo : ℤ_[7]) : ℚ_[7]) := by
      have hs := ((summable_powerSeries_term F_holo (dvd_mul_right 7 m)).hasSum).map hcoe_hom hcoe_cont
      refine hs.congr_fun fun k => ?_
      simp [hcoe_hom, PadicInt.coe_mul, PadicInt.coe_pow, padicInt_coe_ofNat 7, mul_pow]; ring
    have hsum_int : ∀ f : PowerSeries ℤ_[7],
        HasSum (fun k => ((intPSCoeff f k : ℤ_[7]) : ℚ_[7]) * (m : ℚ_[7]) ^ k) ((intPS f m : ℤ_[7]) : ℚ_[7]) := fun f => by
      have hs := ((summable_intPS_term f m).hasSum).map hcoe_hom hcoe_cont
      refine hs.congr_fun fun k => ?_
      simp [hcoe_hom, PadicInt.coe_mul, PadicInt.coe_pow]
    have hsum_eta : HasSum (fun k => (∑ j : Fin 3, ((intPSCoeff ((diskSpec Q₁).etaPullPS j) k : ℤ_[7]) : ℚ_[7]) *
          ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7])) * (m : ℚ_[7]) ^ k)
        ((∑ j : Fin 3, intEta Q₁ j m * (intOmega Q₂ j n₁ - intOmega Q₂ j n₀) : ℤ_[7]) : ℚ_[7]) := by
      have hj : ∀ j : Fin 3, HasSum (fun k => ((intPSCoeff ((diskSpec Q₁).etaPullPS j) k : ℤ_[7]) : ℚ_[7]) *
          ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7]) * (m : ℚ_[7]) ^ k)
          ((intEta Q₁ j m * (intOmega Q₂ j n₁ - intOmega Q₂ j n₀) : ℤ_[7]) : ℚ_[7]) := fun j => by
        have hs := (hsum_int ((diskSpec Q₁).etaPullPS j)).mul_right ((intOmega Q₂ j n₁ - intOmega Q₂ j n₀ : ℤ_[7]) : ℚ_[7])
        rw [PadicInt.coe_mul]
        exact hs.congr_fun fun k => by ring
      rw [Fin.sum_univ_three]
      simp only [PadicInt.coe_add]
      have h012 := ((hj 0).add (hj 1)).add (hj 2)
      refine h012.congr_fun fun k => ?_
      rw [Fin.sum_univ_three]; ring
    have htot := (hsum_F.add hsum_eta).sub (hsum_int gPS)
    refine (htot.congr_fun fun k => ?_).tsum_eq.symm
    dsimp only [c]; ring
  have hc0 : c 0 = 0 := by
    have h0 := hH_eq 0
    rw [pairThirdKindAll_zero_left, doubleIntBidiff, sub_self, sub_self, PadicInt.coe_zero] at h0
    have hsum0 := (tendsto_analytic_diffQuot (by norm_num) hc_bound 0).1.tsum_eq_zero_add
    simp only [PadicInt.coe_zero] at hsum0
    rw [hsum0] at h0
    have htail : ∑' k : ℕ, c (k + 1) * (0 : ℚ_[7]) ^ (k + 1) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero _)]
    rw [htail, add_zero, pow_zero, mul_one] at h0
    exact h0.symm
  -- Step 3: prove the difference quotient of `H` at EVERY `m : ℤ_[7]` tends to `0`!
  have hderiv0 : ∀ m : ℤ_[7],
      Tendsto (fun h : ℕ =>
        ((∑' k : ℕ, c k * ((m + (7 : ℤ_[7]) ^ h : ℤ_[7]) : ℚ_[7]) ^ k) -
         (∑' k : ℕ, c k * (m : ℚ_[7]) ^ k)) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
        atTop (nhds 0) := by
    intro m
    -- Limit of `G` difference quotient = `evalPS (7*m) gPS` = `intPS (B_ev) n₁ - intPS (B_ev) n₀`!
    have hG_lim : Tendsto (fun h : ℕ =>
        ((doubleIntBidiff Q₁ Q₂ hne (m + (7 : ℤ_[7]) ^ h) 0 n₁ n₀ -
          doubleIntBidiff Q₁ Q₂ hne m 0 n₁ n₀ : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
        atTop (nhds ((evalPS (7 * m) (dvd_mul_right 7 m) gPS : ℤ_[7]) : ℚ_[7])) := by
      have hg := tendsto_intPS_diffQuot gPS m
      refine hg.congr fun h => ?_
      simp [doubleIntBidiff, intPS_zero, gPS]
    have hB_int : evalPS (7 * m) (dvd_mul_right 7 m) gPS =
        intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne)) n₁ -
        intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne)) n₀ := by
      have h1 := intPS_evalT1_biv (bidiffBivPS Q₁ Q₂ hne) m n₁
      have h2 := intPS_evalT1_biv (bidiffBivPS Q₁ Q₂ hne) m n₀
      rw [h1, h2, ← map_sub]
      congr 1
    -- Limit of `F` difference quotient using `pairThirdKindAll_add_left`!
    -- Notice: `pairThirdKindAll(m + 7^h, 0) - pairThirdKindAll(m, 0) = pairThirdKindAll(m + 7^h, m)`,
    -- where `rawThirdKindPullPS(m + 7^h, m)` and `hInfCoeffs(m + 7^h, m)` carry an EXACT factor `7 * 7^h`!
    have hF_lim : Tendsto (fun h : ℕ =>
        ((pairThirdKindAll Q₁ (m + (7 : ℤ_[7]) ^ h) 0 Q₂ hne n₁ n₀ -
          pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀ : ℤ_[7]) : ℚ_[7]) / ((7 : ℚ_[7]) * (7 : ℚ_[7]) ^ h))
        atTop (nhds ((evalPS (7 * m) (dvd_mul_right 7 m) gPS : ℤ_[7]) : ℚ_[7])) := by
      rw [hB_int]
      exact pairThirdKindAll_diffQuot_tendsto Q₁ Q₂ hne n₁ n₀ m
    have hdiff_lim := hF_lim.sub hG_lim
    rw [sub_self] at hdiff_lim
    refine hdiff_lim.congr fun h => ?_
    rw [← hH_eq (m + (7 : ℤ_[7]) ^ h), ← hH_eq m]
    simp only [PadicInt.coe_sub]
    ring
  intro m
  have h0 := analytic_eq_zero_of_diffQuot_zero (by norm_num) hc0 hc_bound hderiv0 m
  rw [← hH_eq m] at h0
  exact sub_eq_zero.mp (PadicInt.coe_eq_zero.mp h0)

theorem pairThirdKind_eq_doubleIntBidiff (Q₁ : Disk11) (hQ₁ : IsGoodDisk Q₁) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₁ n₀ = doubleIntBidiff Q₁ Q₂ hne m₁ m₀ n₁ n₀ :=
  pairThirdKindAll_eq_doubleIntBidiff Q₁ m₁ m₀ Q₂ hne n₁ n₀

/-- **EXACT RECIPROCITY THEOREM (All 11 Disks)**:
  `∫_{S - Q} ω^{(W)}_{R - P} = ∫_{R - P} ω^{(W)}_{S - Q}` for EVERY disjoint pair of residue disks `Q₂ ≠ Q₁`
  and ALL parameters `m₁, m₀, n₁, n₀ ∈ ℤ_[7]`! -/
theorem pairThirdKindAll_reciprocity (Q₁ : Disk11) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ = pairThirdKindAll Q₂ n₁ n₀ Q₁ hne.symm m₁ m₀ := by
  rw [pairThirdKindAll_eq_doubleIntBidiff, pairThirdKindAll_eq_doubleIntBidiff]
  exact doubleIntBidiff_symm Q₁ Q₂ hne m₁ m₀ n₁ n₀

/-- **EXACT RECIPROCITY THEOREM (Good Disks)**:
  `pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₁ n₀ = pairThirdKind Q₂ hQ₂ n₁ n₀ Q₁ hne.symm m₁ m₀`. -/
theorem pairThirdKind_reciprocity (Q₁ : Disk11) (hQ₁ : IsGoodDisk Q₁) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hQ₂ : IsGoodDisk Q₂) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₁ n₀ = pairThirdKind Q₂ hQ₂ n₁ n₀ Q₁ hne.symm m₁ m₀ :=
  pairThirdKindAll_reciprocity Q₁ m₁ m₀ Q₂ hne n₁ n₀


/-! ## Section 4: Mod `7^5` Bivariate Evaluation `ModBiv4` and Concrete `(P1, P4)` Unit Test -/

/-- Truncated univariate power series `c0 + c1 T + c2 T^2 + c3 T^3` over `ZMod (7^5)`. -/
structure ModSer4 where
  c0 : ZMod (7 ^ 5)
  c1 : ZMod (7 ^ 5)
  c2 : ZMod (7 ^ 5)
  c3 : ZMod (7 ^ 5)
  deriving DecidableEq

theorem ModSer4.ext {x y : ModSer4} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; rfl

namespace ModSer4

def zero : ModSer4 := ⟨0, 0, 0, 0⟩
def one : ModSer4 := ⟨1, 0, 0, 0⟩
def ofConst (a : ZMod (7 ^ 5)) : ModSer4 := ⟨a, 0, 0, 0⟩
def neg (a : ModSer4) : ModSer4 := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
def sum (a b : ModSer4) : ModSer4 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
def diff (a b : ModSer4) : ModSer4 := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩
def mul (a b : ModSer4) : ModSer4 :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩

instance : Zero ModSer4 := ⟨zero⟩
instance : One ModSer4 := ⟨one⟩
instance : Add ModSer4 := ⟨sum⟩
instance : Neg ModSer4 := ⟨neg⟩
instance : Sub ModSer4 := ⟨diff⟩
instance : Mul ModSer4 := ⟨mul⟩
instance : NatCast ModSer4 := ⟨fun n => ofConst n⟩
instance : IntCast ModSer4 := ⟨fun z => ofConst z⟩

@[simp] lemma zero_c0 : (0 : ModSer4).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : ModSer4).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : ModSer4).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : ModSer4).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : ModSer4).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : ModSer4).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : ModSer4).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : ModSer4).c3 = 0 := rfl
@[simp] lemma sum_c0 (a b : ModSer4) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma sum_c1 (a b : ModSer4) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma sum_c2 (a b : ModSer4) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma sum_c3 (a b : ModSer4) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma neg_c0 (a : ModSer4) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : ModSer4) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : ModSer4) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c3 (a : ModSer4) : (-a).c3 = -a.c3 := rfl
@[simp] lemma sub_c0 (a b : ModSer4) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : ModSer4) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : ModSer4) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c3 (a b : ModSer4) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma mul_c0 (a b : ModSer4) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_c1 (a b : ModSer4) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma mul_c2 (a b : ModSer4) : (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] lemma mul_c3 (a b : ModSer4) : (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 := rfl
@[simp] lemma ofConst_c0 (a : ZMod (7 ^ 5)) : (ofConst a).c0 = a := rfl
@[simp] lemma ofConst_c1 (a : ZMod (7 ^ 5)) : (ofConst a).c1 = 0 := rfl
@[simp] lemma ofConst_c2 (a : ZMod (7 ^ 5)) : (ofConst a).c2 = 0 := rfl
@[simp] lemma ofConst_c3 (a : ZMod (7 ^ 5)) : (ofConst a).c3 = 0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : ModSer4).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : ModSer4).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : ModSer4).c2 = 0 := rfl
@[simp] lemma natCast_c3 (n : ℕ) : (n : ModSer4).c3 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : ModSer4).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : ModSer4).c1 = 0 := rfl
@[simp] lemma intCast_c2 (z : ℤ) : (z : ModSer4).c2 = 0 := rfl
@[simp] lemma intCast_c3 (z : ℤ) : (z : ModSer4).c3 = 0 := rfl

instance : CommRing ModSer4 :=
  { zero_add := fun a => by apply ModSer4.ext <;> simp, add_zero := fun a => by apply ModSer4.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply ModSer4.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply ModSer4.ext <;> simp <;> ring,
    natCast := Nat.cast, natCast_zero := by apply ModSer4.ext <;> simp, natCast_succ := fun n => by apply ModSer4.ext <;> simp,
    intCast := Int.cast, intCast_ofNat := fun n => by apply ModSer4.ext <;> simp, intCast_negSucc := fun n => by apply ModSer4.ext <;> simp,
    neg_add_cancel := fun a => by apply ModSer4.ext <;> simp,
    left_distrib := fun a b c => by apply ModSer4.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply ModSer4.ext <;> simp <;> ring,
    zero_mul := fun a => by apply ModSer4.ext <;> simp, mul_zero := fun a => by apply ModSer4.ext <;> simp,
    mul_assoc := fun a b c => by apply ModSer4.ext <;> simp <;> ring,
    one_mul := fun a => by apply ModSer4.ext <;> simp, mul_one := fun a => by apply ModSer4.ext <;> simp,
    mul_comm := fun a b => by apply ModSer4.ext <;> simp <;> ring,
    sub_eq_add_neg := fun a b => by apply ModSer4.ext <;> simp [sub_eq_add_neg] }

def ofModSer5 (s : ModSer5) : ModSer4 := ⟨s.c0, s.c1, s.c2, s.c3⟩

def evalInt5 (s : ModSer4) (m : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  7 * s.c0 * m + 8428 * s.c1 * m ^ 2 + 11319 * s.c2 * m ^ 3 + 4802 * s.c3 * m ^ 4

end ModSer4

/-- Truncated bivariate power series `∑_{i, j < 4} c_{i, j} T₁^i T₂^j` over `ZMod (7^5)`
  (stored as `r_j : ModSer4` for `j = 0, 1, 2, 3`, where `r_j.c_i` is the `T₁^i T₂^j` coeff). -/
structure ModBiv4 where
  r0 : ModSer4
  r1 : ModSer4
  r2 : ModSer4
  r3 : ModSer4
  deriving DecidableEq

theorem ModBiv4.ext {x y : ModBiv4} (h0 : x.r0 = y.r0) (h1 : x.r1 = y.r1) (h2 : x.r2 = y.r2) (h3 : x.r3 = y.r3) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; rfl

namespace ModBiv4

def zero : ModBiv4 := ⟨0, 0, 0, 0⟩
def one : ModBiv4 := ⟨1, 0, 0, 0⟩
def ofT1 (a : ModSer4) : ModBiv4 := ⟨a, 0, 0, 0⟩
def ofT2 (b : ModSer4) : ModBiv4 :=
  ⟨ModSer4.ofConst b.c0, ModSer4.ofConst b.c1, ModSer4.ofConst b.c2, ModSer4.ofConst b.c3⟩
def ofConst (a : ZMod (7 ^ 5)) : ModBiv4 := ofT1 (ModSer4.ofConst a)
def neg (a : ModBiv4) : ModBiv4 := ⟨-a.r0, -a.r1, -a.r2, -a.r3⟩
def sum (a b : ModBiv4) : ModBiv4 := ⟨a.r0 + b.r0, a.r1 + b.r1, a.r2 + b.r2, a.r3 + b.r3⟩
def diff (a b : ModBiv4) : ModBiv4 := ⟨a.r0 - b.r0, a.r1 - b.r1, a.r2 - b.r2, a.r3 - b.r3⟩
def mul (a b : ModBiv4) : ModBiv4 :=
  ⟨a.r0 * b.r0,
   a.r0 * b.r1 + a.r1 * b.r0,
   a.r0 * b.r2 + a.r1 * b.r1 + a.r2 * b.r0,
   a.r0 * b.r3 + a.r1 * b.r2 + a.r2 * b.r1 + a.r3 * b.r0⟩

instance : Zero ModBiv4 := ⟨zero⟩
instance : One ModBiv4 := ⟨one⟩
instance : Add ModBiv4 := ⟨sum⟩
instance : Neg ModBiv4 := ⟨neg⟩
instance : Sub ModBiv4 := ⟨diff⟩
instance : Mul ModBiv4 := ⟨mul⟩
instance : NatCast ModBiv4 := ⟨fun n => ofConst n⟩
instance : IntCast ModBiv4 := ⟨fun z => ofConst z⟩

@[simp] lemma zero_r0 : (0 : ModBiv4).r0 = 0 := rfl
@[simp] lemma zero_r1 : (0 : ModBiv4).r1 = 0 := rfl
@[simp] lemma zero_r2 : (0 : ModBiv4).r2 = 0 := rfl
@[simp] lemma zero_r3 : (0 : ModBiv4).r3 = 0 := rfl
@[simp] lemma one_r0 : (1 : ModBiv4).r0 = 1 := rfl
@[simp] lemma one_r1 : (1 : ModBiv4).r1 = 0 := rfl
@[simp] lemma one_r2 : (1 : ModBiv4).r2 = 0 := rfl
@[simp] lemma one_r3 : (1 : ModBiv4).r3 = 0 := rfl
@[simp] lemma sum_r0 (a b : ModBiv4) : (a + b).r0 = a.r0 + b.r0 := rfl
@[simp] lemma sum_r1 (a b : ModBiv4) : (a + b).r1 = a.r1 + b.r1 := rfl
@[simp] lemma sum_r2 (a b : ModBiv4) : (a + b).r2 = a.r2 + b.r2 := rfl
@[simp] lemma sum_r3 (a b : ModBiv4) : (a + b).r3 = a.r3 + b.r3 := rfl
@[simp] lemma neg_r0 (a : ModBiv4) : (-a).r0 = -a.r0 := rfl
@[simp] lemma neg_r1 (a : ModBiv4) : (-a).r1 = -a.r1 := rfl
@[simp] lemma neg_r2 (a : ModBiv4) : (-a).r2 = -a.r2 := rfl
@[simp] lemma neg_r3 (a : ModBiv4) : (-a).r3 = -a.r3 := rfl
@[simp] lemma sub_r0 (a b : ModBiv4) : (a - b).r0 = a.r0 - b.r0 := rfl
@[simp] lemma sub_r1 (a b : ModBiv4) : (a - b).r1 = a.r1 - b.r1 := rfl
@[simp] lemma sub_r2 (a b : ModBiv4) : (a - b).r2 = a.r2 - b.r2 := rfl
@[simp] lemma sub_r3 (a b : ModBiv4) : (a - b).r3 = a.r3 - b.r3 := rfl
@[simp] lemma mul_r0 (a b : ModBiv4) : (a * b).r0 = a.r0 * b.r0 := rfl
@[simp] lemma mul_r1 (a b : ModBiv4) : (a * b).r1 = a.r0 * b.r1 + a.r1 * b.r0 := rfl
@[simp] lemma mul_r2 (a b : ModBiv4) : (a * b).r2 = a.r0 * b.r2 + a.r1 * b.r1 + a.r2 * b.r0 := rfl
@[simp] lemma mul_r3 (a b : ModBiv4) : (a * b).r3 = a.r0 * b.r3 + a.r1 * b.r2 + a.r2 * b.r1 + a.r3 * b.r0 := rfl
@[simp] lemma ofConst_r0 (a : ZMod (7 ^ 5)) : (ofConst a).r0 = ModSer4.ofConst a := rfl
@[simp] lemma ofConst_r1 (a : ZMod (7 ^ 5)) : (ofConst a).r1 = 0 := rfl
@[simp] lemma ofConst_r2 (a : ZMod (7 ^ 5)) : (ofConst a).r2 = 0 := rfl
@[simp] lemma ofConst_r3 (a : ZMod (7 ^ 5)) : (ofConst a).r3 = 0 := rfl
@[simp] lemma natCast_r0 (n : ℕ) : (n : ModBiv4).r0 = n := rfl
@[simp] lemma natCast_r1 (n : ℕ) : (n : ModBiv4).r1 = 0 := rfl
@[simp] lemma natCast_r2 (n : ℕ) : (n : ModBiv4).r2 = 0 := rfl
@[simp] lemma natCast_r3 (n : ℕ) : (n : ModBiv4).r3 = 0 := rfl
@[simp] lemma intCast_r0 (z : ℤ) : (z : ModBiv4).r0 = z := rfl
@[simp] lemma intCast_r1 (z : ℤ) : (z : ModBiv4).r1 = 0 := rfl
@[simp] lemma intCast_r2 (z : ℤ) : (z : ModBiv4).r2 = 0 := rfl
@[simp] lemma intCast_r3 (z : ℤ) : (z : ModBiv4).r3 = 0 := rfl

instance : CommRing ModBiv4 :=
  { zero_add := fun a => by apply ModBiv4.ext <;> simp, add_zero := fun a => by apply ModBiv4.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply ModBiv4.ext <;> (simp only [sum_r0, sum_r1, sum_r2, sum_r3]; ring),
    zsmul := zsmulRec, add_comm := fun a b => by apply ModBiv4.ext <;> (simp only [sum_r0, sum_r1, sum_r2, sum_r3]; ring),
    natCast := Nat.cast,
    natCast_zero := by apply ModBiv4.ext <;> simp,
    natCast_succ := fun n => by apply ModBiv4.ext <;> simp,
    intCast := Int.cast,
    intCast_ofNat := fun n => by apply ModBiv4.ext <;> simp,
    intCast_negSucc := fun n => by apply ModBiv4.ext <;> simp,
    neg_add_cancel := fun a => by apply ModBiv4.ext <;> simp,
    left_distrib := fun a b c => by
      apply ModBiv4.ext <;> (simp only [sum_r0, sum_r1, sum_r2, sum_r3, mul_r0, mul_r1, mul_r2, mul_r3]; ring),
    right_distrib := fun a b c => by
      apply ModBiv4.ext <;> (simp only [sum_r0, sum_r1, sum_r2, sum_r3, mul_r0, mul_r1, mul_r2, mul_r3]; ring),
    zero_mul := fun a => by
      apply ModBiv4.ext <;> (simp only [zero_r0, zero_r1, zero_r2, zero_r3, mul_r0, mul_r1, mul_r2, mul_r3]; ring),
    mul_zero := fun a => by
      apply ModBiv4.ext <;> (simp only [zero_r0, zero_r1, zero_r2, zero_r3, mul_r0, mul_r1, mul_r2, mul_r3]; ring),
    mul_assoc := fun a b c => by
      apply ModBiv4.ext <;> (simp only [mul_r0, mul_r1, mul_r2, mul_r3]; ring),
    one_mul := fun a => by
      apply ModBiv4.ext <;> (simp only [one_r0, one_r1, one_r2, one_r3, mul_r0, mul_r1, mul_r2, mul_r3]; ring),
    mul_one := fun a => by
      apply ModBiv4.ext <;> (simp only [one_r0, one_r1, one_r2, one_r3, mul_r0, mul_r1, mul_r2, mul_r3]; ring),
    mul_comm := fun a b => by
      apply ModBiv4.ext <;> (simp only [mul_r0, mul_r1, mul_r2, mul_r3]; ring),
    sub_eq_add_neg := fun a b => by
      apply ModBiv4.ext <;> (simp only [sub_r0, sub_r1, sub_r2, sub_r3, sum_r0, sum_r1, sum_r2, sum_r3,
        neg_r0, neg_r1, neg_r2, neg_r3]; ring) }

/-- Evaluate the double integral `∬ B(T₁, T₂) dT₁ dT₂` mod `7^5` over `[m₀, m₁] × [n₀, n₁]`. -/
def evalDoubleInt5 (B : ModBiv4) (m₁ m₀ n₁ n₀ : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  let d0 := ModSer4.evalInt5 B.r0 m₁ - ModSer4.evalInt5 B.r0 m₀
  let d1 := ModSer4.evalInt5 B.r1 m₁ - ModSer4.evalInt5 B.r1 m₀
  let d2 := ModSer4.evalInt5 B.r2 m₁ - ModSer4.evalInt5 B.r2 m₀
  let d3 := ModSer4.evalInt5 B.r3 m₁ - ModSer4.evalInt5 B.r3 m₀
  ModSer4.evalInt5 ⟨d0, d1, d2, d3⟩ n₁ - ModSer4.evalInt5 ⟨d0, d1, d2, d3⟩ n₀

end ModBiv4

/-- Canonical truncation ring hom `PowerSeries ℤ_[7] →+* ModSer4`. -/
noncomputable def toModSer4 : PowerSeries ℤ_[7] →+* ModSer4 where
  toFun f :=
    ⟨PadicInt.toZModPow 5 (PowerSeries.coeff 0 f),
     PadicInt.toZModPow 5 (PowerSeries.coeff 1 f),
     PadicInt.toZModPow 5 (PowerSeries.coeff 2 f),
     PadicInt.toZModPow 5 (PowerSeries.coeff 3 f)⟩
  map_one' := by apply ModSer4.ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    have hm : ∀ n, PowerSeries.coeff n (f * g) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := fun n => by
      rw [PowerSeries.coeff_mul]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n
    apply ModSer4.ext <;> simp [hm, Finset.sum_range_succ]
  map_zero' := by apply ModSer4.ext <;> simp
  map_add' f g := by apply ModSer4.ext <;> simp

@[simp] lemma toModSer4_c0 (f : PowerSeries ℤ_[7]) : (toModSer4 f).c0 = PadicInt.toZModPow 5 (PowerSeries.coeff 0 f) := rfl
@[simp] lemma toModSer4_c1 (f : PowerSeries ℤ_[7]) : (toModSer4 f).c1 = PadicInt.toZModPow 5 (PowerSeries.coeff 1 f) := rfl
@[simp] lemma toModSer4_c2 (f : PowerSeries ℤ_[7]) : (toModSer4 f).c2 = PadicInt.toZModPow 5 (PowerSeries.coeff 2 f) := rfl
@[simp] lemma toModSer4_c3 (f : PowerSeries ℤ_[7]) : (toModSer4 f).c3 = PadicInt.toZModPow 5 (PowerSeries.coeff 3 f) := rfl

theorem toModSer4_eq_ofModSer5 (f : PowerSeries ℤ_[7]) :
    toModSer4 f = ModSer4.ofModSer5 (toModSer5 f) := rfl

/-- Canonical truncation ring hom `PowerSeries (PowerSeries ℤ_[7]) →+* ModBiv4`. -/
noncomputable def toModBiv4 : PowerSeries (PowerSeries ℤ_[7]) →+* ModBiv4 where
  toFun F :=
    ⟨toModSer4 (PowerSeries.coeff 0 F),
     toModSer4 (PowerSeries.coeff 1 F),
     toModSer4 (PowerSeries.coeff 2 F),
     toModSer4 (PowerSeries.coeff 3 F)⟩
  map_one' := by apply ModBiv4.ext <;> simp [PowerSeries.coeff_one]
  map_mul' F G := by
    have hm : ∀ n, PowerSeries.coeff n (F * G) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff (n - k) G := fun n => by
      rw [PowerSeries.coeff_mul]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G) n
    apply ModBiv4.ext <;> simp [hm, Finset.sum_range_succ]
  map_zero' := by apply ModBiv4.ext <;> simp
  map_add' F G := by apply ModBiv4.ext <;> simp

@[simp] lemma toModBiv4_r0 (F : PowerSeries (PowerSeries ℤ_[7])) : (toModBiv4 F).r0 = toModSer4 (PowerSeries.coeff 0 F) := rfl
@[simp] lemma toModBiv4_r1 (F : PowerSeries (PowerSeries ℤ_[7])) : (toModBiv4 F).r1 = toModSer4 (PowerSeries.coeff 1 F) := rfl
@[simp] lemma toModBiv4_r2 (F : PowerSeries (PowerSeries ℤ_[7])) : (toModBiv4 F).r2 = toModSer4 (PowerSeries.coeff 2 F) := rfl
@[simp] lemma toModBiv4_r3 (F : PowerSeries (PowerSeries ℤ_[7])) : (toModBiv4 F).r3 = toModSer4 (PowerSeries.coeff 3 F) := rfl

theorem toModBiv4_liftT1 (f : PowerSeries ℤ_[7]) :
    toModBiv4 (liftT1 f) = ModBiv4.ofT1 (toModSer4 f) := by
  apply ModBiv4.ext <;> simp [liftT1, ModBiv4.ofT1]

theorem toModBiv4_liftT2 (f : PowerSeries ℤ_[7]) :
    toModBiv4 (liftT2 f) = ModBiv4.ofT2 (toModSer4 f) := by
  have hcc : ∀ n : ℕ, PowerSeries.coeff n (liftT2 f) = PowerSeries.C (PowerSeries.coeff n f) := fun n => by
    simp [liftT2, PowerSeries.coeff_map]
  apply ModBiv4.ext <;> (apply ModSer4.ext <;> simp [ModBiv4.ofT2, ModSer4.ofConst, hcc])

theorem modBiv4_eq_of_mul_eq_one {a b c : ModBiv4} (hab : a * b = 1) (hcb : c * b = 1) : a = c := by
  calc a = a * 1 := (mul_one a).symm
    _ = a * (c * b) := by rw [hcb]
    _ = (a * b) * c := by ring
    _ = 1 * c := by rw [hab]
    _ = c := one_mul c

/-- **Universal Mod `7^5` Formula for `doubleIntBidiff` and `pairThirdKind`** on ANY disjoint pair `Q₂ ≠ Q₁`! -/
theorem toZModPow5_doubleIntBidiff (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (m₁ m₀ n₁ n₀ : ℤ_[7]) :
    PadicInt.toZModPow 5 (doubleIntBidiff Q₁ Q₂ hne m₁ m₀ n₁ n₀) =
      ModBiv4.evalDoubleInt5 (toModBiv4 (bidiffBivPS Q₁ Q₂ hne))
        (PadicInt.toZModPow 5 m₁) (PadicInt.toZModPow 5 m₀)
        (PadicInt.toZModPow 5 n₁) (PadicInt.toZModPow 5 n₀) := by
  unfold doubleIntBidiff
  rw [map_sub, toZModPow5_intPS, toZModPow5_intPS]
  simp only [PowerSeries.coeff_mk, map_sub, toZModPow5_intPS]
  simp only [ModBiv4.evalDoubleInt5, ModSer4.evalInt5,
    toModBiv4_r0, toModBiv4_r1, toModBiv4_r2, toModBiv4_r3,
    toModSer4_c0, toModSer4_c1, toModSer4_c2, toModSer4_c3, bidiffCoeff]
  ring

theorem toZModPow5_pairThirdKind (Q₁ : Disk11) (hQ₁ : IsGoodDisk Q₁) (m₁ m₀ : ℤ_[7])
    (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    PadicInt.toZModPow 5 (pairThirdKind Q₁ hQ₁ m₁ m₀ Q₂ hne n₁ n₀) =
      ModBiv4.evalDoubleInt5 (toModBiv4 (bidiffBivPS Q₁ Q₂ hne))
        (PadicInt.toZModPow 5 m₁) (PadicInt.toZModPow 5 m₀)
        (PadicInt.toZModPow 5 n₁) (PadicInt.toZModPow 5 n₀) := by
  rw [pairThirdKind_eq_doubleIntBidiff]
  exact toZModPow5_doubleIntBidiff Q₁ Q₂ hne m₁ m₀ n₁ n₀

/-- Verified `(P1, P4)` inverse minor square mod `7^5`. -/
def invM2_P1_P4 : ModBiv4 :=
  ⟨⟨1, 0, 16805, 6⟩, ⟨0, 0, 16805, 6⟩, 0, 0⟩

/-- Verified `(P1, P4)` canonical bidifferential `B^{(W)}` mod `7^5` through `O(T₁^3, T₂^3)`. -/
def bidiff4_P1_P4 : ModBiv4 :=
  ⟨⟨4941, 12650, 7284, 10607⟩,
   ⟨6521, 8916, 78, 2498⟩,
   ⟨875, 13260, 10395, 10489⟩,
   ⟨6584, 15654, 8014, 1730⟩⟩

theorem toModBiv4_bidiffBivPS_P1_P4 :
    toModBiv4 (bidiffBivPS .P1 .P4 (by decide)) = bidiff4_P1_P4 := by
  have hmc : minorChartMod7 .P1 .P4 = 0 := by decide
  have hx1 : toModSer4 (diskSpec .P1).xPS = ModSer4.ofModSer5 (diskX5 .P1) := by
    rw [toModSer4_eq_ofModSer5, (toModSer5_coords .P1).1]
  have hy1 : toModSer4 (diskSpec .P1).yPS = ModSer4.ofModSer5 (diskY5 .P1) := by
    rw [toModSer4_eq_ofModSer5, (toModSer5_coords .P1).2.1]
  have hz1 : toModSer4 (diskSpec .P1).zPS = ModSer4.ofModSer5 (diskZ5 .P1) := by
    rw [toModSer4_eq_ofModSer5, (toModSer5_coords .P1).2.2]
  have hx4 : toModSer4 (diskSpec .P4).xPS = ModSer4.ofModSer5 (diskX5 .P4) := by
    rw [toModSer4_eq_ofModSer5, (toModSer5_coords .P4).1]
  have hy4 : toModSer4 (diskSpec .P4).yPS = ModSer4.ofModSer5 (diskY5 .P4) := by
    rw [toModSer4_eq_ofModSer5, (toModSer5_coords .P4).2.1]
  have hz4 : toModSer4 (diskSpec .P4).zPS = ModSer4.ofModSer5 (diskZ5 .P4) := by
    rw [toModSer4_eq_ofModSer5, (toModSer5_coords .P4).2.2]
  have hd1 : toModSer4 (diskSpec .P1).invDQPS = ModSer4.ofModSer5 (diskInvDQ5 .P1) := by
    rw [toModSer4_eq_ofModSer5, toModSer5_invDQPS .P1]
  have hd4 : toModSer4 (diskSpec .P4).invDQPS = ModSer4.ofModSer5 (diskInvDQ5 .P4) := by
    rw [toModSer4_eq_ofModSer5, toModSer5_invDQPS .P4]
  have hinv_m2 : toModBiv4 (isUnit_selectedMinor_biv .P1 .P4 (by decide)).unit⁻¹.1 = invM2_P1_P4 := by
    have hm1 := congrArg toModBiv4 (isUnit_selectedMinor_biv .P1 .P4 (by decide)).val_inv_mul
    rw [map_mul, map_one] at hm1
    simp only [hmc, map_pow, map_sub, map_mul, toModBiv4_liftT1, toModBiv4_liftT2, hx1, hy1, hx4, hy4] at hm1
    exact modBiv4_eq_of_mul_eq_one hm1 (by decide)
  have hmap_C : ∀ c : ℤ_[7], toModBiv4 ((liftT1.comp PowerSeries.C) c) = ModBiv4.ofConst (PadicInt.toZModPow 5 c) := fun c => by
    apply ModBiv4.ext <;> (apply ModSer4.ext <;> simp [toModBiv4, liftT1, toModSer4, ModBiv4.ofConst, ModBiv4.ofT1, ModSer4.ofConst])
  have hmap_phi : toModBiv4 (phiWXY_hom (liftT1.comp PowerSeries.C)
      (liftT1 (diskSpec .P1).xPS) (liftT1 (diskSpec .P1).yPS) (liftT1 (diskSpec .P1).zPS)
      (liftT2 (diskSpec .P4).xPS) (liftT2 (diskSpec .P4).yPS) (liftT2 (diskSpec .P4).zPS)) =
      phi0XY (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 .P1)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 .P1)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 .P1)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 .P4)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 .P4)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 .P4))) +
      (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 .P1)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 .P4)) -
       ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 .P1)) * ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 .P4))) ^ 2 *
      (ModBiv4.ofConst 16616 * bilAWNum
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 .P1)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 .P1)))
             (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 .P1)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 .P4)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 .P4)))
             (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 .P4)))) := by
    unfold phiWXY_hom
    rw [map_add, map_mul, map_mul, map_pow, map_sub, map_mul, map_mul, hmap_C,
      DiskSpec.toZModPow5_invEtaDenZ7, toModBiv4_liftT1, toModBiv4_liftT1, toModBiv4_liftT2, toModBiv4_liftT2,
      hx1, hy1, hx4, hy4]
    have h0 : toModBiv4 (phi0XY (liftT1 (diskSpec .P1).xPS) (liftT1 (diskSpec .P1).yPS) (liftT1 (diskSpec .P1).zPS)
        (liftT2 (diskSpec .P4).xPS) (liftT2 (diskSpec .P4).yPS) (liftT2 (diskSpec .P4).zPS)) =
        phi0XY (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 .P1)))
               (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 .P1)))
               (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 .P1)))
               (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 .P4)))
               (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 .P4)))
               (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 .P4))) := by
      simp only [phi0XY, map_add, map_sub, map_mul, map_pow, map_ofNat,
        toModBiv4_liftT1, toModBiv4_liftT2, hx1, hy1, hz1, hx4, hy4, hz4]
    have hb : toModBiv4 (bilAWNum (liftT1 (diskSpec .P1).xPS) (liftT1 (diskSpec .P1).yPS) (liftT1 (diskSpec .P1).zPS)
        (liftT2 (diskSpec .P4).xPS) (liftT2 (diskSpec .P4).yPS) (liftT2 (diskSpec .P4).zPS)) =
        bilAWNum (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 .P1)))
                 (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 .P1)))
                 (ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 .P1)))
                 (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 .P4)))
                 (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 .P4)))
                 (ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 .P4))) := by
      simp only [bilAWNum, map_add, map_sub, map_mul, map_neg, map_ofNat,
        toModBiv4_liftT1, toModBiv4_liftT2, hx1, hy1, hz1, hx4, hy4, hz4]
    rw [h0, hb]
  unfold bidiffBivPS
  rw [map_mul, map_mul, map_mul, hinv_m2, toModBiv4_liftT1, toModBiv4_liftT2,
    map_mul, map_mul, hd1, hd4]
  simp only [hmc, hmap_phi]
  have hs1 : toModSer4 (PowerSeries.C (diskSpec .P1).sign) = 1 := by
    apply ModSer4.ext <;> simp [toModSer4, diskSpec, DiskSpec.sign]
  have hs4 : toModSer4 (PowerSeries.C (diskSpec .P4).sign) = 1 := by
    apply ModSer4.ext <;> simp [toModSer4, diskSpec, DiskSpec.sign]
  rw [hs1, hs4, one_mul, one_mul]
  decide +kernel

/-- **Verified Unit Test `(P1, m=3)` vs `(P4, n=5)` mod `7^5`** (matches `proto_heights_verify.py`!). -/
theorem toZModPow5_pairThirdKind_P1_P4 :
    PadicInt.toZModPow 5 (pairThirdKind .P1 (by decide) 3 0 .P4 (by decide) 5 0) = 16072 := by
  rw [toZModPow5_pairThirdKind, toModBiv4_bidiffBivPS_P1_P4]
  simp only [map_ofNat, map_zero]
  decide

/-- **Verified Swapped Unit Test `(P4, n=5)` vs `(P1, m=3)` mod `7^5`** (reciprocity match = `16072`!). -/
theorem toZModPow5_pairThirdKind_P4_P1 :
    PadicInt.toZModPow 5 (pairThirdKind .P4 (by decide) 5 0 .P1 (by decide) 3 0) = 16072 := by
  rw [pairThirdKind_reciprocity .P4 (by decide) 5 0 .P1 (by decide) (by decide) 3 0]
  exact toZModPow5_pairThirdKind_P1_P4


end BdmtvSplitCartan13.Stage4
