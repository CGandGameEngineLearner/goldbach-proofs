import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.ArithmeticLeRfl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SumLeDist2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.LamIsRat

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial lab dataExtIff)
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5)

namespace ArithmeticCondition_98

theorem disjointUnionEqSumIdentity (t : ℝ) : (disjointUnionImpl t : ℝ) = 2 + (sumIdentity_11 t : ℝ) / 2 := by
  simp [disjointUnionImpl]

theorem finrankLeNcard {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((sumIdentity_11 t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (sumIdentity_11 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  push_cast
  nlinarith

theorem ncardCardEqAdd (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (ncardCard v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, SubringArithmeticCondition_7.minEqQ]
  simp
  ring

theorem mulBoundInProof_15 {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a) (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) : N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N * (S - N) ≤ (T * a) * L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

theorem addBound_380 {H r ν : ℝ} (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤ (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + H / 2 by positivity)]

theorem cardLeOne {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (hR0Impl : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR hR0Impl (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem powBoundInProof_677 {T c l J D₁ D₂ : ℝ} (hT0Impl : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (hPowBound_73 : D₁ ≤ J ^ 2 / 2) (hPowBound_75 : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (hPowLeJ_7 : l ^ 7 ≤ J) : T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have hLamEqLeSelfPow_3 : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJImpl : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans hPowLeJ_7
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right hJImpl (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have e3Impl : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem topBound_4 {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (isPreconnectedInProof_12 : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := TranscendentalAevalCondition.powBoundInProof_35 hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) isPreconnectedInProof_12
  have c3Impl := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end ArithmeticCondition_98

open ArithmeticCondition_98 in
theorem logBoundRed : ArithmeticCondition_98 := by
  intro logBound onePointInfinite red lines polynomialMvPolynomial_2 testInProof K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ differentiableOnEqExp he₁ he₂ hPowBound_73 hPowBound_75
  obtain ⟨hT, halImpl, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ sumIffAeval s := (Arithmetic.ScaleRegime.xLeSubring le_rfl).trans hT
  have hl : sumIffAeval s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans halImpl
  have t1 : (1 : ℝ) ≤ sumIffAeval s := by linarith
  have hOneBound_36 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.arithmeticSubIff_2 s hW.ok
  have hnPImpl := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.valuePos_13 (C₀ := 10) le_rfl) s hW.ok
  have hPowLeJ_7 : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.hBeBound; omega)).trans hbe
  have hLamEqLeSelfPow_3 : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have hJImpl : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((sumIdentity_11 (sumIffAeval s) + 2 : ℕ) : ℝ) ≤ s.lam := finrankLeNcard ht hl
  have hk' : (sumIdentity_11 (sumIffAeval s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have hT0Impl : (disjointUnionImpl (sumIffAeval s) : ℝ) = 2 + (sumIdentity_11 (sumIffAeval s) : ℝ) / 2 := disjointUnionEqSumIdentity _
  have hH0 : (0 : ℝ) ≤ sumIdentity_11 (sumIffAeval s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (subringMembership s) s.lam := hw.mulBoundInProof_2
  have hScIdentity_5 : lo (subringMembership s) s.lam ≤ s.lam := hw.lo_le
  have hDisjointUnionIdentity : 1 ≤ (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam := by rw [hT0Impl]; nlinarith
  obtain ⟨y, z, R, r, hR, hvImpl, hDz, isOpenMemTarget⟩ := onePointInfinite U hA hW hj hPowBound_73 hPowBound_75
  choose hf hz spanUniv_33 hy hzy hcyImpl using hvImpl
  have comapInProof_11 : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (powBoundInProof_677 (by rw [hT0Impl]; positivity)
    (by rw [hT0Impl]; linarith) (by linarith) hScIdentity_5 hPowBound_73 hPowBound_75 (by linarith) hPowLeJ_7)
  have hred := red z R Q hf hz hA hW.ok hQ hk hR differentiableOnEqExp comapInProof_11
  obtain ⟨houseInProof_8, logHeightLeNum⟩ := TranscendentalAevalCondition.isRatOff hA hf hz hQ spanUniv_33
  obtain ⟨_, rfl, hFinrankIdentity⟩ := Arithmetic.ScaleRegime.logBound_40 hA 2
  have hk2Impl : ((sumIdentity_11 (sumIffAeval s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := Arithmetic.ScaleRegime.iffSubIffSubring.1 hFinrankIdentity s hW.ok (dataExtIff z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl hk2Impl hR
  generalize (dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1)) = h₀ at houseInProof_8 logHeightLeNum hhf hred
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (radius h₀.shiftByNegFirstMoment * (∑ v, radius (z v).shiftByNegFirstMoment - radius h₀.shiftByNegFirstMoment)) + s.lam ^ 15
    at hhf
  push_cast at houseInProof_8
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (TranscendentalAevalCondition.powNonneg U.leRfl_3 hnPImpl) (TranscendentalAevalCondition.powNonneg U.lift₂ hnPImpl)
  have torsionPoints_2 : erImpl s 5 ≤ 10⁻¹ := by
    have h1 : (sumIffAeval s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.tiImpl 1 ≤ 10⁻¹ := by
    rw [Sc.tiImpl, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, valuationAlgebraMap_5, hDepGt_3⟩ := (isOpenMemTarget.depGt hred).jLeFinrank (by linarith) hnPImpl
  have hAddLeFoldl := logBound hW p
  have hLtInProof_11 : ε₁ + ε₂ ≤ 2 * (sumIffAeval s)⁻¹ ^ 5 := by
    have e5 : erImpl s 5 = (sumIffAeval s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, hHprod, hprodImpl⟩ := testInProof hAddLeFoldl hj hε0 hLtInProof_11
  have hLogBound_36 := (lines (𝒮 p) hAddLeFoldl hj (U.valuationIdentity_2 p)).2
  have hdefImpl := polynomialMvPolynomial_2 (r := r) (r₀ := 2) (fun v => A.reduceFiltration p.1 (y v)) (fun v => A.reduceFiltration p.1 (z v).shiftByNegFirstMoment) (Q : ℤ)
    hAddLeFoldl hν hLogBound_36 hHprod fun v => ⟨(resIdentity_2 p.1 (y v)).2.trans (hy v), (valuationAlgebraMap_5 v).trans (by linarith),
      (resIdentity_2 p.1 _).1.trans (L2Filtration.valueEqZero_13 (subEqOne A) _),
      by rw [← ArithmeticGaussianGeometry.resIdentity]; exact (distBound_3 p.1 _ _).trans (hcyImpl v)⟩
  have hr : r ≤ sumIdentity_16 (subringMembership s) s.lam j + (lo (subringMembership s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : radius (A.reduceFiltration p.1 (y 0)) ≤ dist (A.reduceFiltration p.1 (y 0)) ((𝒮 p).evalEqZero_2 (U.x p 0)) + radius ((𝒮 p).evalEqZero_2 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : radius ((𝒮 p).evalEqZero_2 (U.x p 0)) = sumIdentity_16 (subringMembership s) s.lam j := (hLogBound_36 _).1
    rw [(resIdentity_2 p.1 (y 0)).2, hy 0] at h1
    linarith [valuationAlgebraMap_5 0]
  have hS : ∑ v, radius (z v).shiftByNegFirstMoment ≤ 2 * ((sumIdentity_11 (sumIffAeval s) : ℝ) + 2) + (2 + (sumIdentity_11 (sumIffAeval s) : ℝ) / 2) * r := by
    rw [← ncardCardEqAdd]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : radius (z v).shiftByNegFirstMoment ≤ dist (z v).shiftByNegFirstMoment (ncardCard v • y v) + radius (ncardCard v • y v) := dist_triangle _ _ _
    rw [valuationIdentity_3, hy v] at h1
    linarith [hcyImpl v]
  have hza : ∑ v, dist (A.reduceFiltration p.1 (z v)) (A.reduceFiltration p.1 (z v).shiftByNegFirstMoment) ≤ 2 * ((sumIdentity_11 (sumIffAeval s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (TranscendentalAevalCondition.distBound_79 p.1 _ _).trans (by rw [dist_self]; linarith [spanUniv_33 v])
  have hD := (TranscendentalAevalCondition.distBound_79 p.1 h₀ _).trans (add_le_add houseInProof_8 ((hDepGt_3 fun v => A.reduceFiltration p.1 (z v).shiftByNegFirstMoment).trans
    (add_le_add hza le_rfl)))
  have hAddBound_20 : radius (hZImpl p.1 (existsIdealMvPolynomial _) (fun v => A.reduceFiltration p.1 (z v).shiftByNegFirstMoment) (Q : ℤ)) ≤
      radius h₀.shiftByNegFirstMoment + dist (A.reduceFiltration p.1 h₀.shiftByNegFirstMoment) (hZImpl p.1 (existsIdealMvPolynomial _) (fun v => A.reduceFiltration p.1 (z v).shiftByNegFirstMoment) (Q : ℤ)) := by
    have h1 := dist_triangle (hZImpl p.1 (existsIdealMvPolynomial _) (fun v => A.reduceFiltration p.1 (z v).shiftByNegFirstMoment) (Q : ℤ)) (A.reduceFiltration p.1 h₀.shiftByNegFirstMoment) 0
    have h2 : dist (A.reduceFiltration p.1 h₀.shiftByNegFirstMoment) 0 = radius h₀.shiftByNegFirstMoment := (resIdentity_2 p.1 _).2
    have h3 := dist_comm (hZImpl p.1 (existsIdealMvPolynomial _) (fun v => A.reduceFiltration p.1 (z v).shiftByNegFirstMoment) (Q : ℤ)) (A.reduceFiltration p.1 h₀.shiftByNegFirstMoment)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, radius (A.reduceFiltration p.1 (z v).shiftByNegFirstMoment) = ∑ v, radius (z v).shiftByNegFirstMoment :=
    Finset.sum_congr rfl fun v _ => (resIdentity_2 p.1 _).2
  rw [hsa] at hdefImpl
  have hNlt : sumIdentity_36 (sumIffAeval s) (subringMembership s) s.lam (sumIdentity_16 (subringMembership s) s.lam j) (lo (subringMembership s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((sumIdentity_11 (sumIffAeval s) : ℝ) + 2) =
      sumIdentity_36 (sumIffAeval s) (subringMembership s) s.lam (sumIdentity_16 (subringMembership s) s.lam j) (lo (subringMembership s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold sumIdentity_36
    ring
  have hdiff : ∑ v, radius (z v).shiftByNegFirstMoment - radius h₀.shiftByNegFirstMoment ≤
      sumIdentity_36 (sumIffAeval s) (subringMembership s) s.lam (sumIdentity_16 (subringMembership s) s.lam j) (lo (subringMembership s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ disjointUnionImpl (sumIffAeval s) := by rw [hT0Impl]; positivity
  have hLoNonneg_2 : 0 ≤ lo (subringMembership s) s.lam := by linarith
  have hX : ∑ v, radius (z v).shiftByNegFirstMoment ≤ disjointUnionImpl (sumIffAeval s) * (sumIdentity_16 (subringMembership s) s.lam j + lo (subringMembership s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [hT0Impl]
    have := addBound_380 hH0 (show r ≤ sumIdentity_16 (subringMembership s) s.lam j + lo (subringMembership s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have hWLeD : 0 ≤ windowMass (subringMembership s) := by linarith [hw.hLe_7, hw.pos]
  have equationInProof : (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam * valuationIdentity_5 s =
      disjointUnionImpl (sumIffAeval s) * ((1 + 3 / √(sumIffAeval s)) * lo (subringMembership s) s.lam ^ 2 * windowMass (subringMembership s)) := by
    rw [Arithmetic.ScaleRegime.valuationIdentity_5]
    ring
  have hfac : radius h₀.shiftByNegFirstMoment * (∑ v, radius (z v).shiftByNegFirstMoment - radius h₀.shiftByNegFirstMoment) ≤ disjointUnionImpl (sumIffAeval s) * lo (subringMembership s) s.lam * valuationIdentity_5 s := by
    rw [equationInProof]
    refine mulBoundInProof_15 dist_nonneg hT (by have := mul_nonneg hLoNonneg_2 hε0; linarith) hX hdiff hprodImpl (by positivity)
  have hLogLePow_12 := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.shiftByNegFirstMoment, logHeightLeNum.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact cardLeOne hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact topBound_4 le_rfl hDz hLogLePow_12 hDisjointUnionIdentity (by linarith)
  · refine (isOpenMemTarget.depGt hred).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : sumIdentity_11 (sumIffAeval s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((hLamEqLeSelfPow_3.trans hPowLeJ_7).trans (this.trans q.2.1))
    have hc := TranscendentalAevalCondition.injectiveGtOnePoint (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [LamDenseIsDenseLamData.appIncGt _ hc]
    have h4 : ∑ v, dist (A.reduceFiltration q.1 (z v)) ((𝒮 q).evalEqZero_2 (ncardCard v • U.x q v)) ≤
        2 * ((sumIdentity_11 (sumIffAeval s) : ℝ) + 2) + (2 + (sumIdentity_11 (sumIffAeval s) : ℝ) / 2) * (lo (subringMembership s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← ncardCardEqAdd]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [LamDenseIsDenseLamData.isometryDistEqEq]
      have d1 := dist_triangle (A.reduceFiltration q.1 (z v)) (ncardCard v • A.reduceFiltration q.1 (y v)) (ncardCard v • (𝒮 q).evalEqZero_2 (U.x q v))
      rw [RadialMetricAction.distIdentity] at d1
      have d2 : dist (A.reduceFiltration q.1 (z v)) (ncardCard v • A.reduceFiltration q.1 (y v)) ≤ 2 := by
        rw [← ArithmeticGaussianGeometry.resIdentity]
        exact (distBound_3 q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (ncardCard v))
      linarith
    have h5 := (TranscendentalAevalCondition.distBound_79 q.1 h₀ _).trans (add_le_add houseInProof_8 ((h₂ fun v => (𝒮 q).evalEqZero_2 (ncardCard v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [hT0Impl]
    have := addBound_380 hH0 (le_refl (lo (subringMembership s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end Arithmetic.E.WidthExponentTheory
