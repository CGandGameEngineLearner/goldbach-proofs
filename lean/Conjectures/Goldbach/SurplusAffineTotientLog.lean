import Conjectures.Goldbach.AlpogeAquilaHingeMobiusTotientPowerSaving

-- The estimates below use AquilaHinge from the verified Goldbach file
-- AlpogeAquilaHingeMobiusTotientPowerSaving. We rederive the transfer
-- with the full exponent range and compare its two Euler products.
open Finset Filter AquilaHinge
open scoped Topology
noncomputable section
namespace AffineTotient
private theorem fullRange
    (hbase : ∀ β : ℝ, 0 < β → β < 1/2 →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (z : ℝ), 4 ≤ N → Even N → (0 : ℝ) ≤ z →
        z ≤ (1 : ℝ) →
        |(∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ)^z⌋₊).filter (fun d => d.Coprime N),
          (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) *
            (z * Real.log N - Real.log d)) - singular N| ≤ C*(N : ℝ)^(-z/2+ε) := by
  classical
  intro ε hε
  let δ := min (ε/2) (1/4)
  let β := 1/2-δ
  let η := ε/2
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδle : δ ≤ ε/2 := min_le_left _ _
  have hβ : 0 < β := by
    have : δ ≤ 1/4 := min_le_right _ _
    unfold β
    linarith
  have hβ' : β < 1/2 := by unfold β; linarith
  have hη : 0 < η := by positivity
  obtain ⟨K,hK,hbase⟩ := hbase β hβ hβ'
  obtain ⟨D,hD,hW⟩ := weightedCorrectionBound β η (by linarith) hη
  obtain ⟨_,_,hAbs⟩ := weightedCorrectionBound 0 1 (by norm_num) (by norm_num)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K*D, mul_pos hK0 hD, ?_⟩
  intro N z hN hEven hz₁ hz₂
  have hN' : 1 ≤ N := by omega
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN'
  have hN0 : (0:ℝ) < N := zero_lt_one.trans_le hN1
  have hz₀ : 0 ≤ z := by linarith
  have hz₃ : z ≤ 1 := by linarith
  let X := (N:ℝ)^z
  have hX : 1 ≤ X := Real.one_le_rpow hN1 hz₀
  have hlog : Real.log X = z * Real.log N := by
    rw [Real.log_rpow hN0, mul_comm]
  have hgAbs : Summable (fun n : ℕ => |correctionSequence N n|) := by
    have hh : Summable (fun n : ℕ => weightedCorrection N 0 n) := (hAbs N hN').1
    simpa only [weightedCorrection, Real.rpow_zero, mul_one] using hh
  have hg := (show Summable (fun n : ℕ => ‖correctionSequence N n‖) by
    simpa only [Real.norm_eq_abs] using hgAbs).of_norm
  obtain ⟨hm, hmass⟩ := hW N hN'
  have hConv : ∀ d : ℕ, sievedCoefficient N d =
      ∑ p ∈ d.divisorsAntidiagonal, correctionSequence N p.1 * mobiusKernel p.2 := by
    intro d
    rw [← correctionConvolution, mul_comm, ArithmeticFunction.mul_apply]
  have hsum :
      (∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => d.Coprime N),
        (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) * (z * Real.log N - Real.log d)) =
      ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, correctionSequence N j * baseHinge (X/(j:ℝ)) := by
    rw [← hlog, Finset.sum_filter]
    have he :
        (∑ d ∈ Finset.Icc 1 ⌊X⌋₊, if d.Coprime N then
          (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) *
          (Real.log X - Real.log d) else 0) =
        ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, sievedCoefficient N d * (Real.log X - Real.log d) := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.Coprime N <;> simp [sievedCoefficient, hd]
    rw [he]
    simp_rw [hConv]
    exact hingeConvolution (correctionSequence N) mobiusKernel X hX
  rw [hsum, ← correctionMass N hN' hEven hgAbs]
  calc
    _ ≤ K * X^(-β) * (∑' n : ℕ, weightedCorrection N β n) :=
      transfer X β K hX hβ.le hK (correctionSequence N) baseHinge
        ArithmeticFunction.map_zero hg hm hbase
    _ ≤ K * X^(-β) * (D*(N:ℝ)^η) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (K*D)*(N:ℝ)^(z*(-β)+η) := by
      dsimp only [X]
      rw [← Real.rpow_mul hN0.le, Real.rpow_add hN0]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK0.le hD.le)
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hzd : z*δ ≤ δ := mul_le_of_le_one_left hδ.le hz₃
      dsimp only [β,η]
      linarith only [hzd, hδle]

private theorem massPos : 0 < ∏' p : Nat.Primes, ordinaryMass p := by
  let e (p : Nat.Primes) : ℝ := if 2 < p.1 then -(1/((p.1:ℝ)-1)^2) else 0
  have hmajor : Summable (fun p : Nat.Primes => 4*(p.1:ℝ)^(-2:ℝ)) := by
    have h : Summable (fun n : ℕ => (n:ℝ)^(-2:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
    exact (h.comp_injective Subtype.val_injective).mul_left _
  have hs : Summable (fun p => |e p|) := by
    refine hmajor.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    intro p
    have hp : (2:ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1:ℝ) := by linarith
    unfold e
    split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity), Real.rpow_neg hp0.le, Real.rpow_two]
      have hy : (0:ℝ) < ((p.1:ℝ)-1)^2 := by positivity [show (1:ℝ) < p.1 by linarith]
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ hy (sq_pos_of_pos hp0)).2
      have h := mul_le_mul_of_nonneg_left (show (p.1:ℝ) ≤ 2*((p.1:ℝ)-1) by linarith [hp])
        (show (0:ℝ) ≤ (p.1:ℝ) + 2*((p.1:ℝ)-1) by linarith [hp])
      nlinarith only [h]
    · simp
  have hsm : Summable e := (show Summable (fun p => ‖e p‖) by
    simpa only [Real.norm_eq_abs] using hs).of_norm

  have hp (p : Nat.Primes) : 0 < 1 + e p := by
    unfold e
    split_ifs with h
    · have h2 : (2 : ℝ) < p.1 := by exact_mod_cast h
      have ht : 1 < ((p.1:ℝ)-1)^2 := by nlinarith
      linarith [((div_lt_one (by linarith : 0 < ((p.1:ℝ)-1)^2)).mpr ht)]
    · norm_num
  have he : ordinaryMass = fun p => 1+e p := by
    funext p
    by_cases hp : 2 < p.1 <;> simp [ordinaryMass, e, hp, sub_eq_add_neg]
  rw [he,← Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable hsm)]
  exact Real.exp_pos _

private theorem mass_eq :
    (∏' p : Nat.Primes, ordinaryMass p) =
      ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1 := by
  let g : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
  have hs : Function.mulSupport g ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    by_contra hn
    change ¬p.Prime at hn
    exact hp (ite_eq_right (fun h => hn h.1))
  refine Eq.trans ?_ (tprod_subtype_eq_of_mulSupport_subset hs)
  apply tprod_congr
  intro p
  simp [ordinaryMass,p.2]

private theorem scale (N : ℕ) :
    2 * (∏' p : Nat.Primes, ordinaryMass p) ≤ singular N := by
  unfold singular
  refine le_mul_of_one_le_right (mul_nonneg (by norm_num) massPos.le) ?_
  apply Finset.one_le_prod₀
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (one_le_div (by linarith : (0:ℝ)<p-2)).mpr (by linarith)

private theorem finish
    (hbase : ∀ β : ℝ, 0 < β → β < 1/2 →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β)) : (by
  classical
  exact
    ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ V : ℝ, (N:ℝ)^θ ≤ V → V ≤ (N:ℝ) → |E V U / σ - 1| ≤ η) := by
  intro θ hθ _ η hη
  obtain ⟨C,hC,hest⟩ := fullRange hbase (θ/4) (by positivity)
  let m := 2 * (∏' p : Nat.Primes, ordinaryMass p)
  have hm : 0 < m := mul_pos (by norm_num) massPos
  have hlim : Tendsto (fun n : ℕ => C * (n:ℝ)^(-(θ/4))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < θ/4)).comp
      tendsto_natCast_atTop_atTop |>.const_mul C
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (mul_pos hη hm)))
  refine ⟨max 4 K,?_⟩
  intro N hN hEven σ μ U F q E V hV hVN
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hl := Real.log_pos hn
  have h1 : 1 ≤ V := (Real.one_le_rpow hn.le hθ.le).trans hV
  have hv0 : 0 < V := by linarith
  let z := Real.log V / Real.log N
  have hz : θ ≤ z := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hV
    rw [Real.log_rpow hn0] at h
    exact (le_div_iff₀ hl).mpr h
  have hu : z ≤ 1 := (div_le_one hl).mpr (Real.log_le_log hv0 hVN)
  have hzl : z * Real.log N = Real.log V := div_mul_cancel₀ _ hl.ne'
  have he : (N:ℝ)^z = V := by
    rw [Real.rpow_def_of_pos hn0,mul_comm,hzl,Real.exp_log hv0]
  have hs : singular N = σ := by
    unfold singular
    rw [mass_eq]
  have hσ : m ≤ σ := hs ▸ scale N
  have hs0 := hm.trans_le hσ
  have hF : (Icc 1 ⌊V⌋₊).filter (fun d => d.Coprime N) = F V := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.le_floor_iff hv0.le,F]
    have hi : (d:ℝ) ≤ V → d ≤ N := fun hh => by exact_mod_cast hh.trans hVN
    tauto
  have hy := hest N z (by omega) hEven (hθ.le.trans hz) hu
  rw [he,hzl,hF,hs] at hy
  have heq : E V U = ∑ d ∈ F V, (ArithmeticFunction.moebius d : ℝ)/(d.totient:ℝ) *
      (Real.log V - Real.log d) := by
    refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
    dsimp only [q,U,μ]
    rw [Real.log_div hv0.ne' hd0.ne']
    ring
  rw [heq,div_sub_one hs0.ne',abs_div,abs_of_pos hs0,div_le_iff₀ hs0]
  refine hy.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith : -z/2 + θ/4 ≤ -(θ/4))) hC.le).trans ?_)
  exact (hK N (by omega)).le.trans (mul_le_mul_of_nonneg_left hσ hη.le)

end AffineTotient
end

-- As in Conjectures.Goldbach.AlpogeAquilaHingeMobiusTotientPowerSaving, the following
-- cutoff and base specialization use the verified Mertens and Axer theorems.
/- Cutoff witness adapted from Conjectures.Goldbach.DyadicExceptionLittleOSqrt under Apache-2.0. -/
private noncomputable abbrev surplusMajorCutoff : GoldbachMajorCutoff := by
  let P (X : ℕ) := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  have bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
      let x : ℝ := (4 * X : ℕ)
      x ^ (203 / 1000 : ℝ) ≤ 2 * (P X : ℝ) ∧ x ^ (1 / 5 : ℝ) ≤ P X ∧
        (P X : ℝ) ≤ x ^ (41 / 200 : ℝ) := by
    intro x
    have hx : (2 : ℝ) ^ 200 ≤ x := by
      change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
      exact_mod_cast hX
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2 ^ 200).trans hx
    have h2 : (2 : ℝ) ≤ x ^ (1 / 200 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 200) hx
        (by norm_num : (0 : ℝ) ≤ 1 / 200)
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      norm_num at h
      exact h
    have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hdouble : 2 * x ^ (1 / 5 : ℝ) ≤ x ^ (41 / 200 : ℝ) := calc
      _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add (by positivity : 0 < x)]; norm_num
    have hf : x ^ (41 / 200 : ℝ) < (P X : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num : (203 / 1000 : ℝ) ≤ 41 / 200)
    exact ⟨by linarith, by linarith, Nat.floor_le (Real.rpow_nonneg (by positivity) _)⟩
  exact ⟨P, fun X h => (bounds X h).1, fun X h => (bounds X h).2.1,
    fun X h => (bounds X h).2.2⟩

theorem Conjectures.Goldbach.SurplusAffineTotientLog : (by
  classical
  exact
    ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let U : ℕ → ℝ := fun _ => 1
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ V : ℝ, (N:ℝ)^θ ≤ V → V ≤ (N:ℝ) → |E V U / σ - 1| ≤ η) := by
  letI : GoldbachMajorCutoff := surplusMajorCutoff
  apply AffineTotient.finish
  apply AquilaHinge.baseFromMertens
  · intro ε hε
    obtain ⟨C, hC, hM⟩ :=
      AnalyticNumberTheory.RiemannZeta.mertensM_isBigO_of_riemannHypothesisProp
        (AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr
          riemannHypothesis) ε hε
    refine ⟨C, hC, fun x hx => ?_⟩
    simpa only [AnalyticNumberTheory.RiemannZeta.mertensM, Int.cast_sum] using hM x hx
  · exact GoldbachGrahamMoebius.hc_moebius_aux_axer GoldbachGrahamMoebius.hc_moebius_aux_mu_littleO
  · exact GoldbachMoebiusLog.tendsto_logMoebiusSum_one
