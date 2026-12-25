import Conjectures.EmberEdisonNumberTheory.OeisLindelofFromRh.Bounds
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

noncomputable section
namespace Bh02Proof
open Complex Filter Topology Set Metric

private lemma norm_zeta_inv_le_of_re_ge {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h1 : 1 < s.re := by linarith
  have hmul := LSeries_one_mul_Lseries_moebius h1
  have hinv : (riemannZeta s)⁻¹ = LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s := by
    have : riemannZeta s * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
      rw [← LSeries_one_eq_riemannZeta h1]
      exact hmul
    exact (eq_inv_of_mul_eq_one_right this).symm
  rw [hinv, LSeries]
  have hs_m : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 1) h1 ⟨1, fun n _ => ?_⟩
    rw [one_mul, show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero]
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hsr : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have hshift := hs_m.tsum_eq_zero_add
  rw [LSeries.term_zero, zero_add] at hshift
  rw [hshift]
  refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hs_m).norm).trans ?_
  refine ((summable_nat_add_iff 1).mpr hs_m).norm.tsum_le_tsum (fun n => ?_) hsr
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div, Complex.norm_intCast,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  have hmo : |(ArithmeticFunction.moebius (n + 1) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc |(ArithmeticFunction.moebius (n + 1) : ℝ)| / ((n + 1 : ℕ) : ℝ) ^ s.re
      ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ s.re := by gcongr
    _ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) hs)
    _ = ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [one_div, Real.rpow_neg (by positivity)]

theorem inv_zeta_le_rpow (hRH : RiemannHypothesis) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + η ≤ s.re → 1 / 4 ≤ ‖s - 1‖ →
      ‖(riemannZeta s)⁻¹‖ ≤ C * (1 + |s.im|) ^ η := by
  obtain ⟨C0, hC0, hC⟩ := LindelofRH.zeta_crude
  have hθ0 := LindelofRH.θd_nonneg hη0 hη1
  have hθ1 := LindelofRH.θd_lt_one hη0 hη1
  have hB₁ := LindelofRH.one_le_B₁
  have hB₀ := LindelofRH.B₀_nonneg
  set K₁ : ℝ := 12 / η * (|Real.log C0| + 3 + LindelofRH.B₀) with hK₁_def
  have hK₁0 : 0 < K₁ := by positivity
  have hA0 : 0 < LindelofRH.B₁ * K₁ ^ LindelofRH.θd η := by positivity
  set T : ℝ := max 10 (Real.exp (max 1
    (max ((LindelofRH.B₁ * K₁ ^ LindelofRH.θd η / η) ^ (1 / (1 - LindelofRH.θd η)))
      (LindelofRH.B₁ / K₁)))) with hT_def
  have hT10 : 10 ≤ T := le_max_left _ _
  have hlarge : ∀ w : ℂ, 1 / 2 + η ≤ w.re → w.re ≤ 3 / 2 → T ≤ w.im →
      ‖(riemannZeta w)⁻¹‖ ≤ (1 + w.im) ^ η := by
    intro w hw1 hw2 hwT
    have ht10 : 10 ≤ w.im := hT10.trans hwT
    have htpos : 0 < w.im := by linarith
    have hlogt : max 1 (max ((LindelofRH.B₁ * K₁ ^ LindelofRH.θd η / η) ^
        (1 / (1 - LindelofRH.θd η))) (LindelofRH.B₁ / K₁)) ≤ Real.log w.im := by
      have h := (le_max_right _ _).trans hwT
      rw [← Real.log_exp (max 1 _)]
      exact Real.log_le_log (Real.exp_pos _) h
    have hlogt1 : 1 ≤ Real.log w.im := (le_max_left _ _).trans hlogt
    have hlogtA := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogt
    have hlogtB := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogt
    obtain ⟨G, hG, hGle⟩ := LindelofRH.log_zeta_bound hRH hη0 hη1 hC0 hC hw1 hw2 ht10
    have hbt : LindelofRH.bt C0 η w.im ≤ K₁ * Real.log w.im := by
      have hlog_split : Real.log (C0 * (w.im + 7)) = Real.log C0 + Real.log (w.im + 7) :=
        Real.log_mul hC0.ne' (by linarith)
      have hlog7 : Real.log (w.im + 7) ≤ 1 + Real.log w.im := by
        calc Real.log (w.im + 7) ≤ Real.log (2 * w.im) :=
              Real.log_le_log (by linarith) (by linarith)
          _ = Real.log 2 + Real.log w.im := Real.log_mul (by norm_num) htpos.ne'
          _ ≤ 1 + Real.log w.im := by linarith [Real.log_two_lt_d9]
      have hlog7' : 0 ≤ Real.log (w.im + 7) := Real.log_nonneg (by linarith)
      have habs : |Real.log (C0 * (w.im + 7))| ≤ |Real.log C0| + 1 + Real.log w.im := by
        rw [hlog_split]
        calc |Real.log C0 + Real.log (w.im + 7)| ≤ |Real.log C0| + |Real.log (w.im + 7)| :=
              abs_add_le _ _
          _ = |Real.log C0| + Real.log (w.im + 7) := by rw [abs_of_nonneg hlog7']
          _ ≤ |Real.log C0| + 1 + Real.log w.im := by linarith
      have hsum : |Real.log (C0 * (w.im + 7))| + 1 + LindelofRH.B₀ ≤
          (|Real.log C0| + 3 + LindelofRH.B₀) * Real.log w.im := by
        have h0 : 0 ≤ |Real.log C0| + 2 + LindelofRH.B₀ := by positivity
        nlinarith
      unfold LindelofRH.bt
      rw [hK₁_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hmax : max (LindelofRH.bt C0 η w.im) LindelofRH.B₁ ≤ K₁ * Real.log w.im := by
      refine max_le hbt ?_
      rw [div_le_iff₀ hK₁0] at hlogtB
      linarith
    have hstep : LindelofRH.B₁ ^ (1 - LindelofRH.θd η) *
        (max (LindelofRH.bt C0 η w.im) LindelofRH.B₁) ^ LindelofRH.θd η ≤ η * Real.log w.im := by
      have h1 : LindelofRH.B₁ ^ (1 - LindelofRH.θd η) ≤ LindelofRH.B₁ :=
        (Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith)).trans_eq (Real.rpow_one _)
      have h2 : (max (LindelofRH.bt C0 η w.im) LindelofRH.B₁) ^ LindelofRH.θd η ≤
          (K₁ * Real.log w.im) ^ LindelofRH.θd η :=
        Real.rpow_le_rpow (by linarith [le_max_right (LindelofRH.bt C0 η w.im) LindelofRH.B₁])
          hmax hθ0
      have h3 : 0 ≤ (max (LindelofRH.bt C0 η w.im) LindelofRH.B₁) ^ LindelofRH.θd η :=
        Real.rpow_nonneg (by linarith [le_max_right (LindelofRH.bt C0 η w.im) LindelofRH.B₁]) _
      have h4 : LindelofRH.B₁ * (K₁ * Real.log w.im) ^ LindelofRH.θd η ≤ η * Real.log w.im := by
        rw [Real.mul_rpow hK₁0.le (by linarith), ← mul_assoc]
        exact LindelofRH.sublinear hA0 hθ1 hη0 hlogtA
      exact (mul_le_mul h1 h2 h3 (by linarith)).trans h4
    rw [← hG, ← Complex.exp_neg, Complex.norm_exp]
    have hneg : (-G).re ≤ η * Real.log w.im := by
      rw [Complex.neg_re]
      exact (neg_le_abs _).trans ((Complex.abs_re_le_norm G).trans (hGle.trans hstep))
    calc Real.exp (-G).re ≤ Real.exp (η * Real.log w.im) := Real.exp_le_exp.mpr hneg
      _ = w.im ^ η := by rw [Real.rpow_def_of_pos htpos, mul_comm]
      _ ≤ (1 + w.im) ^ η := Real.rpow_le_rpow htpos.le (by linarith) hη0.le
  let K : Set ℂ := {s : ℂ | s.re ∈ Icc (1 / 2 + η) (3 / 2) ∧ s.im ∈ Icc (-T) T ∧ 1 / 4 ≤ ‖s - 1‖}
  have hK_compact : IsCompact K := by
    have hrect : IsCompact (Icc (1 / 2 + η) (3 / 2) ×ℂ Icc (-T) T) :=
      isCompact_Icc.reProdIm isCompact_Icc
    have hclosed : IsClosed {s : ℂ | 1 / 4 ≤ ‖s - 1‖} :=
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hsub : K = (Icc (1 / 2 + η) (3 / 2) ×ℂ Icc (-T) T) ∩ {s : ℂ | 1 / 4 ≤ ‖s - 1‖} := by
      ext s; simp only [K, mem_ofPred_eq, mem_inter_iff, Complex.mem_reProdIm, mem_Icc]; tauto
    rw [hsub]
    exact hrect.inter_right hclosed
  have hK_cont : ContinuousOn (fun s : ℂ => ‖(riemannZeta s)⁻¹‖) K := by
    intro s hs
    have hne1 : s ≠ 1 := by
      intro heq
      have h3 : (1 / 4 : ℝ) ≤ ‖s - 1‖ := hs.2.2
      rw [heq, sub_self, norm_zero] at h3; linarith
    have hnz : riemannZeta s ≠ 0 :=
      LindelofRH.zeta_ne_zero_of_RH hRH (by linarith [hs.1.1]) hne1
    exact (((differentiableAt_riemannZeta hne1).continuousAt.inv₀ hnz).norm).continuousWithinAt
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hK_cont
  let C : ℝ := max (max 1 (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) (max M 1)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_left _ _))
  refine ⟨C, hCpos, fun s hs hdist => ?_⟩
  have h1pow : 1 ≤ (1 + |s.im|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg s.im]) hη0.le
  by_cases hre : 3 / 2 ≤ s.re
  · calc ‖(riemannZeta s)⁻¹‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          norm_zeta_inv_le_of_re_ge hre
      _ ≤ C := (le_max_right 1 _).trans (le_max_left _ _)
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + |s.im|) ^ η := mul_le_mul_of_nonneg_left h1pow hCpos.le
  · push Not at hre
    by_cases him : T ≤ |s.im|
    · have hsym : ‖(riemannZeta s)⁻¹‖ =
          ‖(riemannZeta ((s.re : ℂ) + ((|s.im| : ℝ) : ℂ) * I))⁻¹‖ := by
        rcases le_or_gt 0 s.im with ht | ht
        · rw [abs_of_nonneg ht, Complex.re_add_im]
        · rw [abs_of_neg ht]
          have heq : (s.re : ℂ) + ((-s.im : ℝ) : ℂ) * I = starRingEnd ℂ s := by
            apply Complex.ext <;> simp
          rw [heq, riemannZeta_conj, ← map_inv₀, Complex.norm_conj]
      rw [hsym]
      have hb := hlarge ((s.re : ℂ) + ((|s.im| : ℝ) : ℂ) * I) (by simpa using hs)
        (by simpa using hre.le) (by simpa using him)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hb
      refine hb.trans ?_
      have hC1 : 1 ≤ C := (le_max_left 1 _).trans (le_max_left _ _)
      simpa using mul_le_mul_of_nonneg_right hC1 (by positivity : 0 ≤ (1 + |s.im|) ^ η)
    · push Not at him
      have hmem : s ∈ K := ⟨⟨hs, hre.le⟩, abs_le.mp him.le, hdist⟩
      have hMs := hM s hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hMs
      calc ‖(riemannZeta s)⁻¹‖ ≤ M := hMs
        _ ≤ C := (le_max_left M 1).trans (le_max_right _ _)
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (1 + |s.im|) ^ η := mul_le_mul_of_nonneg_left h1pow hCpos.le

private lemma norm_Gamma_half (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2) := by
  have h1 : Complex.Gamma (1 / 2 + (t : ℂ) * I) * Complex.Gamma (1 - (1 / 2 + (t : ℂ) * I)) =
      (Real.pi : ℂ) / Complex.sin (Real.pi * (1 / 2 + (t : ℂ) * I)) :=
    Complex.Gamma_mul_Gamma_one_sub _
  have hconj : 1 - (1 / 2 + (t : ℂ) * I) = starRingEnd ℂ (1 / 2 + (t : ℂ) * I) := by
    apply Complex.ext <;> simp; ring
  rw [hconj, Complex.Gamma_conj] at h1
  have hnorm_sq : ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
    have hmul : ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ^ 2 =
        ‖Complex.Gamma (1 / 2 + (t : ℂ) * I) * starRingEnd ℂ (Complex.Gamma (1 / 2 + (t : ℂ) * I))‖ := by
      rw [norm_mul, Complex.norm_conj, sq]
    rw [hmul, h1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    congr 1
    have hsin : Complex.sin (Real.pi * (1 / 2 + (t : ℂ) * I)) =
        ((Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
      rw [show (Real.pi : ℂ) * (1 / 2 + (t : ℂ) * I) =
          (Real.pi : ℂ) / 2 + ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
        Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
        one_mul, zero_mul, add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
    rw [hsin, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  have hcosh : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(Real.pi * t))]
    · rw [abs_of_neg ht]
      have : Real.exp (Real.pi * -t) = Real.exp (-(Real.pi * t)) := by ring_nf
      rw [this]; linarith [Real.exp_pos (Real.pi * t)]
  have hsq : ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ^ 2 ≤
      (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2)) ^ 2 := by
    rw [hnorm_sq, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show (2 : ℕ) * (-Real.pi * |t| / 2) = -(Real.pi * |t|) by push_cast; ring, Real.exp_neg]
    calc Real.pi / Real.cosh (Real.pi * t)
        ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh
      _ = 2 * Real.pi * (Real.exp (Real.pi * |t|))⁻¹ := by ring
  nlinarith [norm_nonneg (Complex.Gamma (1 / 2 + (t : ℂ) * I)),
    show 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2) by positivity]

private lemma norm_Gamma_strip_le {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 3 / 2) :
    ‖Complex.Gamma s‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (5 / 2) * Real.exp (-Real.pi * |s.im| / 2) *
        ‖s + 1‖ ^ (s.re - 1 / 2) := by
  let f : ℂ → ℂ := fun z => Complex.Gamma z * (z + 1) ^ (1 / 2 - z)
  have hnorm_pow : ∀ z : ℂ, 0 < (z + 1).re →
      ‖(z + 1) ^ (1 / 2 - z)‖ = ‖z + 1‖ ^ (1 / 2 - z.re) * Real.exp (z.im * (z + 1).arg) := by
    intro z hz
    have h0 : z + 1 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
    rw [Complex.cpow_def_of_ne_zero h0, Complex.norm_exp]
    have hre : (Complex.log (z + 1) * (1 / 2 - z)).re =
        Real.log ‖z + 1‖ * (1 / 2 - z.re) + z.im * (z + 1).arg := by
      simp [Complex.mul_re, Complex.log_re, Complex.log_im]; ring
    rw [hre, Real.exp_add, ← Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
  have harg_le : ∀ z : ℂ, 0 < (z + 1).re → |(z + 1).arg| ≤ Real.pi / 2 := by
    intro z hz
    exact Complex.abs_arg_le_pi_div_two_iff.mpr hz.le
  have hdiff : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo (1 / 2) (3 / 2)) := by
    have hcl : closure (Complex.re ⁻¹' Ioo (1 / 2 : ℝ) (3 / 2)) ⊆
        Complex.re ⁻¹' Icc (1 / 2 : ℝ) (3 / 2) := by
      exact closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
        (isClosed_Icc.preimage Complex.continuous_re)
    have hda : DifferentiableOn ℂ f (Complex.re ⁻¹' Icc (1 / 2 : ℝ) (3 / 2)) := by
      intro z hz
      have hG : DifferentiableAt ℂ Complex.Gamma z := by
        refine Complex.differentiableAt_Gamma z ?_
        intro m heq
        have := congrArg Complex.re heq
        simp at this
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [hz.1]
      have hsp : z + 1 ∈ Complex.slitPlane := Or.inl (by simp; linarith [hz.1])
      have hP : DifferentiableAt ℂ (fun w : ℂ => (w + 1) ^ (1 / 2 - w)) z :=
        ((differentiableAt_id.add_const 1).cpow
          (differentiableAt_const (1 / 2 : ℂ) |>.sub differentiableAt_id) hsp)
      exact (hG.mul hP).differentiableWithinAt
    exact ⟨hda.mono fun z hz => ⟨hz.1.le, hz.2.le⟩,
      hda.continuousOn.mono hcl⟩
  have hgrowth : ∃ c < Real.pi / ((3 / 2 : ℝ) - 1 / 2), ∃ B : ℝ,
      f =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo (1 / 2) (3 / 2))]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨1, by linarith [Real.pi_gt_three], 2, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz
    have hre1 : 1 / 2 < z.re := hz.1
    have hre2 : z.re < 3 / 2 := hz.2
    have hz1 : 0 < (z + 1).re := by simp; linarith
    have hG_le : ‖Complex.Gamma z‖ ≤ 4 := by
      have hG_re : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
        have hre_pos : 0 < z.re := by linarith
        rw [Complex.Gamma_eq_integral hre_pos, Real.Gamma_eq_integral hre_pos]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp
      calc ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := hG_re
        _ ≤ 4 := by
            -- Γ(x) ≤ 1/x + 1 for x ∈ (0, 2]
            have hconv : ConvexOn ℝ (Ioi 0) Real.Gamma := Real.convexOn_Gamma
            rcases hconv with ⟨_, hcv⟩
            have hmem : z.re ∈ Icc (1 / 2 : ℝ) (3 / 2) := ⟨hre1.le, hre2.le⟩
            have hle_max : Real.Gamma z.re ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (3 / 2)) := by
              have h1 := hcv (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
                (show (3 / 2 : ℝ) ∈ Ioi 0 by norm_num)
                (show (0 : ℝ) ≤ 3 / 2 - z.re by linarith)
                (show (0 : ℝ) ≤ z.re - 1 / 2 by linarith)
                (by ring : (3 / 2 - z.re) + (z.re - 1 / 2) = 1)
              have heq : (3 / 2 - z.re) • (1 / 2 : ℝ) + (z.re - 1 / 2) • (3 / 2 : ℝ) = z.re := by
                simp only [smul_eq_mul]; ring
              rw [heq] at h1
              refine h1.trans ?_
              simp only [smul_eq_mul]
              nlinarith [le_max_left (Real.Gamma (1 / 2)) (Real.Gamma (3 / 2)),
                le_max_right (Real.Gamma (1 / 2)) (Real.Gamma (3 / 2))]
            have hgh : Real.Gamma (1 / 2) ≤ 4 := by
              rw [Real.Gamma_one_half_eq]
              have := Real.pi_le_four
              have : Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
              linarith
            have hgh3 : Real.Gamma (3 / 2) ≤ 4 := by
              rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
              linarith
            exact hle_max.trans (max_le hgh hgh3)
    have hP_le : ‖(z + 1) ^ (1 / 2 - z)‖ ≤ Real.exp (Real.pi / 2 * |z.im|) := by
      rw [hnorm_pow z hz1]
      have hn1 : 1 ≤ ‖z + 1‖ := by
        have := Complex.re_le_norm (z + 1)
        simp at this; linarith
      have hr1 : ‖z + 1‖ ^ (1 / 2 - z.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have ha1 : z.im * (z + 1).arg ≤ Real.pi / 2 * |z.im| := by
        calc z.im * (z + 1).arg ≤ |z.im * (z + 1).arg| := le_abs_self _
          _ = |z.im| * |(z + 1).arg| := abs_mul _ _
          _ ≤ |z.im| * (Real.pi / 2) :=
              mul_le_mul_of_nonneg_left (harg_le z hz1) (abs_nonneg _)
          _ = Real.pi / 2 * |z.im| := mul_comm _ _
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hr1).trans (Real.exp_le_exp.mpr ha1)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, show ‖f z‖ = ‖Complex.Gamma z‖ *
      ‖(z + 1) ^ (1 / 2 - z)‖ from norm_mul _ _]
    refine mul_le_mul hG_le (hP_le.trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _) (by norm_num)
    have h1 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    have h2 : |z.im| ≤ Real.exp (1 * |z.im|) := by
      rw [one_mul]; linarith [Real.add_one_le_exp |z.im|]
    nlinarith [abs_nonneg z.im]
  have hleft : ∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ Real.sqrt (2 * Real.pi) := by
    intro z hz
    have hzeq : z = 1 / 2 + (z.im : ℂ) * I := by apply Complex.ext <;> simp [hz]
    have hz1 : 0 < (z + 1).re := by simp [hz]; norm_num
    rw [show ‖f z‖ = ‖Complex.Gamma z‖ * ‖(z + 1) ^ (1 / 2 - z)‖ from norm_mul _ _,
      hnorm_pow z hz1, hz, sub_self, Real.rpow_zero, one_mul]
    rw [hzeq]
    have hG := norm_Gamma_half z.im
    have him_eq : ((1 / 2 : ℂ) + (z.im : ℂ) * I).im = z.im := by simp
    rw [him_eq]
    have ha : z.im * (1 / 2 + (z.im : ℂ) * I + 1).arg ≤ Real.pi * |z.im| / 2 := by
      calc z.im * (1 / 2 + (z.im : ℂ) * I + 1).arg
          ≤ |z.im * (1 / 2 + (z.im : ℂ) * I + 1).arg| := le_abs_self _
        _ = |z.im| * |(1 / 2 + (z.im : ℂ) * I + 1).arg| := abs_mul _ _
        _ ≤ |z.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left
            (harg_le (1 / 2 + (z.im : ℂ) * I) (by simp; norm_num)) (abs_nonneg _)
        _ = Real.pi * |z.im| / 2 := by ring
    calc ‖Complex.Gamma (1 / 2 + (z.im : ℂ) * I)‖ *
          Real.exp (z.im * (1 / 2 + (z.im : ℂ) * I + 1).arg)
        ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |z.im| / 2)) *
            Real.exp (Real.pi * |z.im| / 2) :=
          mul_le_mul hG (Real.exp_le_exp.mpr ha)
            (Real.exp_pos _).le (by positivity)
      _ = Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |z.im| / 2 + Real.pi * |z.im| / 2) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = Real.sqrt (2 * Real.pi) := by
          rw [show -Real.pi * |z.im| / 2 + Real.pi * |z.im| / 2 = 0 by ring, Real.exp_zero, mul_one]
  have hright : ∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ Real.sqrt (2 * Real.pi) := by
    intro z hz
    have hz1 : 0 < (z + 1).re := by simp [hz]; norm_num
    have hzeq : z = (1 / 2 + (z.im : ℂ) * I) + 1 := by apply Complex.ext <;> simp [hz] <;> norm_num
    have hG_add : Complex.Gamma z = (1 / 2 + (z.im : ℂ) * I) * Complex.Gamma (1 / 2 + (z.im : ℂ) * I) := by
      have hw_ne : (1 / 2 + (z.im : ℂ) * I) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      calc Complex.Gamma z = Complex.Gamma ((1 / 2 + (z.im : ℂ) * I) + 1) := congrArg _ hzeq
        _ = (1 / 2 + (z.im : ℂ) * I) * Complex.Gamma (1 / 2 + (z.im : ℂ) * I) :=
            Complex.Gamma_add_one _ hw_ne
    have hnorm_le : ‖(1 / 2 : ℂ) + (z.im : ℂ) * I‖ ≤ ‖z + 1‖ := by
      have h1 : ‖(1 / 2 : ℂ) + (z.im : ℂ) * I‖ ^ 2 = (1 / 2) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have h2 : ‖z + 1‖ ^ 2 = (5 / 2) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hz, sq]; norm_num
      nlinarith [norm_nonneg ((1 / 2 : ℂ) + (z.im : ℂ) * I), norm_nonneg (z + 1)]
    have ha : z.im * (z + 1).arg ≤ Real.pi * |z.im| / 2 := by
      calc z.im * (z + 1).arg ≤ |z.im * (z + 1).arg| := le_abs_self _
        _ = |z.im| * |(z + 1).arg| := abs_mul _ _
        _ ≤ |z.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left (harg_le z hz1) (abs_nonneg _)
        _ = Real.pi * |z.im| / 2 := by ring
    rw [show ‖f z‖ = ‖Complex.Gamma z‖ * ‖(z + 1) ^ (1 / 2 - z)‖ from norm_mul _ _,
      hG_add, norm_mul, hnorm_pow z hz1, hz,
      show (1 / 2 : ℝ) - 3 / 2 = -1 by norm_num, Real.rpow_neg_one]
    calc ‖(1 / 2 : ℂ) + (z.im : ℂ) * I‖ * ‖Complex.Gamma (1 / 2 + (z.im : ℂ) * I)‖ *
          (‖z + 1‖⁻¹ * Real.exp (z.im * (z + 1).arg))
        = (‖(1 / 2 : ℂ) + (z.im : ℂ) * I‖ * ‖z + 1‖⁻¹) *
            (‖Complex.Gamma (1 / 2 + (z.im : ℂ) * I)‖ * Real.exp (z.im * (z + 1).arg)) := by ring
      _ ≤ 1 * ((Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |z.im| / 2)) *
            Real.exp (Real.pi * |z.im| / 2)) := by
          refine mul_le_mul ?_ ?_ (by positivity) zero_le_one
          · have hpos : 0 < ‖z + 1‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_re] at hz1; linarith)
            exact (mul_inv_le_iff₀ hpos).mpr (by simpa using hnorm_le)
          · exact mul_le_mul (norm_Gamma_half z.im) (Real.exp_le_exp.mpr ha)
              (Real.exp_pos _).le (by positivity)
      _ = Real.sqrt (2 * Real.pi) := by
          rw [one_mul, mul_assoc, ← Real.exp_add]
          rw [show -Real.pi * |z.im| / 2 + Real.pi * |z.im| / 2 = 0 by ring, Real.exp_zero, mul_one]
  have hmain := PhragmenLindelof.vertical_strip hdiff hgrowth hleft hright hlo hhi
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hs1_ne : s + 1 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs1; linarith
  rw [show ‖f s‖ = ‖Complex.Gamma s‖ * ‖(s + 1) ^ (1 / 2 - s)‖ from norm_mul _ _,
    hnorm_pow s hs1] at hmain
  have harg_low : Real.pi * |s.im| / 2 - 5 / 2 ≤ s.im * (s + 1).arg := by
    have hpos_case : ∀ x y : ℝ, 0 < x → x ≤ 5 / 2 → 0 ≤ y →
        Real.pi * y / 2 - 5 / 2 ≤ y * ((x : ℂ) + (y : ℂ) * I).arg := by
      intro x y hx hx5 hy
      by_cases hy0 : y = 0
      · subst hy0; norm_num
      · have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
        have harg : ((x : ℂ) + (y : ℂ) * I).arg = Real.arctan (y / x) := by
          set z := (x : ℂ) + (y : ℂ) * I
          have hz_re : z.re = x := by simp [z]
          have hz_im : z.im = y := by simp [z]
          have hz_ne : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz_re; linarith
          have habs : |z.arg| < Real.pi / 2 := by
            rw [abs_lt]
            have hle := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ z.re)
            have hne_p : z.arg ≠ Real.pi / 2 := fun h => by
              have := congrArg Real.cos h
              rw [Complex.cos_arg hz_ne, hz_re, Real.cos_pi_div_two] at this
              exact (div_pos hx (norm_pos_iff.mpr hz_ne)).ne' this
            have hne_n : z.arg ≠ -(Real.pi / 2) := fun h => by
              have := congrArg Real.cos h
              rw [Complex.cos_arg hz_ne, hz_re, Real.cos_neg, Real.cos_pi_div_two] at this
              exact (div_pos hx (norm_pos_iff.mpr hz_ne)).ne' this
            exact ⟨lt_of_le_of_ne (neg_le_of_abs_le hle) (Ne.symm hne_n),
              lt_of_le_of_ne (le_of_abs_le hle) hne_p⟩
          have htan_eq : Real.tan z.arg = y / x := by
            rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz_ne, hz_im, hz_re]
            field_simp [norm_ne_zero_iff.mpr hz_ne]
          rw [← htan_eq, Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]
        have htan : Real.arctan (y / x) = Real.pi / 2 - Real.arctan (x / y) := by
          rw [show x / y = (y / x)⁻¹ by field_simp]
          linarith [Real.arctan_inv_of_pos (div_pos hyp hx)]
        have hle_u : Real.arctan (x / y) ≤ x / y := Real.arctan_le_self (div_pos hx hyp).le
        rw [harg, htan]
        have : y * (Real.pi / 2 - Real.arctan (x / y)) ≥ y * (Real.pi / 2 - x / y) :=
          mul_le_mul_of_nonneg_left (by linarith) hyp.le
        have hsimp : y * (Real.pi / 2 - x / y) = Real.pi * y / 2 - x := by field_simp
        linarith
    rcases le_or_gt 0 s.im with ht | ht
    · rw [abs_of_nonneg ht]
      have hs_eq : s + 1 = ((s.re + 1 : ℝ) : ℂ) + (s.im : ℂ) * I := by apply Complex.ext <;> simp
      rw [hs_eq]
      exact hpos_case (s.re + 1) s.im (by linarith) (by linarith) ht
    · rw [abs_of_neg ht]
      have hs_eq : starRingEnd ℂ (s + 1) = ((s.re + 1 : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      have hconj_arg : (starRingEnd ℂ (s + 1)).arg = -(s + 1).arg := by
        rw [Complex.arg_conj]
        have hne_pi : (s + 1).arg ≠ Real.pi := by
          intro h
          have := harg_le s hs1
          rw [h, abs_of_pos Real.pi_pos] at this
          linarith [Real.pi_pos]
        exact ite_eq_right hne_pi
      have h := hpos_case (s.re + 1) (-s.im) (by linarith) (by linarith) (by linarith)
      rw [← hs_eq, hconj_arg] at h
      linarith
  have hlow : ‖s + 1‖ ^ (1 / 2 - s.re) * Real.exp (Real.pi * |s.im| / 2 - 5 / 2) ≤
      ‖s + 1‖ ^ (1 / 2 - s.re) * Real.exp (s.im * (s + 1).arg) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_low) (by positivity)
  have hmul : ‖Complex.Gamma s‖ * (‖s + 1‖ ^ (1 / 2 - s.re) *
      Real.exp (Real.pi * |s.im| / 2 - 5 / 2)) ≤ Real.sqrt (2 * Real.pi) :=
    (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)).trans hmain
  have hpos_p : 0 < ‖s + 1‖ := norm_pos_iff.mpr hs1_ne
  have hcancel : (‖s + 1‖ ^ (1 / 2 - s.re) * Real.exp (Real.pi * |s.im| / 2 - 5 / 2))⁻¹ =
      Real.exp (5 / 2) * Real.exp (-Real.pi * |s.im| / 2) * ‖s + 1‖ ^ (s.re - 1 / 2) := by
    rw [mul_inv, ← Real.rpow_neg hpos_p.le, ← Real.exp_neg,
      show -(1 / 2 - s.re) = s.re - 1 / 2 by ring,
      show -(Real.pi * |s.im| / 2 - 5 / 2) = 5 / 2 + -Real.pi * |s.im| / 2 by ring,
      Real.exp_add]
    ring
  calc ‖Complex.Gamma s‖
      ≤ Real.sqrt (2 * Real.pi) *
          (‖s + 1‖ ^ (1 / 2 - s.re) * Real.exp (Real.pi * |s.im| / 2 - 5 / 2))⁻¹ :=
        (le_mul_inv_iff₀ (by positivity)).mpr hmul
    _ = Real.sqrt (2 * Real.pi) * Real.exp (5 / 2) * Real.exp (-Real.pi * |s.im| / 2) *
          ‖s + 1‖ ^ (s.re - 1 / 2) := by rw [hcancel]; ring

theorem zeta_neg_strip_le {σ₁ : ℝ} (hσlo : -1 / 4 < σ₁) (hσhi : σ₁ < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (1 / 2 - σ₁) := by
  let a : ℝ := 1 - σ₁
  have ha1 : 1 < a := by unfold a; linarith
  have ha54 : a < 5 / 4 := by unfold a; linarith
  have hMz : ∀ t : ℝ, ‖riemannZeta ((a : ℂ) - (t : ℂ) * I)‖ ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-a) := by
    intro t
    have hre : ((a : ℂ) - (t : ℂ) * I).re = a := by simp
    rw [zeta_eq_tsum_one_div_nat_cpow (by linarith : 1 < ((a : ℂ) - (t : ℂ) * I).re)]
    have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ ((a : ℂ) - (t : ℂ) * I)) :=
      Complex.summable_one_div_nat_cpow.mpr (by linarith)
    have hshift : (∑' n : ℕ, 1 / (n : ℂ) ^ ((a : ℂ) - (t : ℂ) * I)) =
        ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ ((a : ℂ) - (t : ℂ) * I) := by
      have h := hs.tsum_eq_zero_add
      have h0 : 1 / ((0 : ℕ) : ℂ) ^ ((a : ℂ) - (t : ℂ) * I) = 0 := by
        rw [Nat.cast_zero, Complex.zero_cpow (by intro hz; have := congrArg Complex.re hz; simp at this; linarith), div_zero]
      simp only [one_div, Nat.cast_zero, Complex.zero_cpow
        (by intro hz; have := congrArg Complex.re hz; simp at this; linarith : (a : ℂ) - (t : ℂ) * I ≠ 0),
        inv_zero, zero_add] at h ⊢
      exact h.trans (tsum_congr fun n => by push_cast; rfl)
    rw [hshift]
    have hsr : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-a)) := by
      have := Real.summable_nat_rpow.mpr (by linarith : -a < -1)
      exact (summable_nat_add_iff 1).mpr this
    refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hs).norm).trans ?_
    refine ((summable_nat_add_iff 1).mpr hs).norm.tsum_le_tsum (fun n => ?_) hsr
    rw [one_div, norm_inv, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1), hre,
      Real.rpow_neg (by positivity)]
  let Mz := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-a)
  have hMz_nn : 0 ≤ Mz := tsum_nonneg fun _ => by positivity
  let C : ℝ := 2 * (2 * Real.pi) ^ (-a) *
    (Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) * (3 : ℝ) ^ (a - 1 / 2) * (Mz + 1)
  refine ⟨C, by positivity, fun t => ?_⟩
  let w : ℂ := (a : ℂ) - (t : ℂ) * I
  have hfe := riemannZeta_one_sub (s := w) (by
    intro n heq
    have := congrArg Complex.re heq
    simp [w] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]) (by
    intro heq
    have := congrArg Complex.re heq
    simp [w] at this
    linarith)
  have hsub : 1 - w = (σ₁ : ℂ) + (t : ℂ) * I := by
    apply Complex.ext <;> simp [w, a]
  rw [← hsub, hfe]
  have hw_re : w.re = a := by simp [w]
  have hw_im : |w.im| = |t| := by simp [w]
  have hG := norm_Gamma_strip_le (s := w) (by linarith) (by linarith)
  rw [hw_re, hw_im] at hG
  have hcos : ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
    have hcos_eq : Complex.cos ((Real.pi : ℂ) * w / 2) =
        (Complex.exp ((Real.pi : ℂ) * w / 2 * I) + Complex.exp (-((Real.pi : ℂ) * w / 2 * I))) / 2 := by
      rw [Complex.cos, neg_mul, add_comm]
    rw [hcos_eq, norm_div, Complex.norm_two]
    have h1 : ‖Complex.exp ((Real.pi : ℂ) * w / 2 * I)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
      rw [Complex.norm_exp]
      have : ((Real.pi : ℂ) * w / 2 * I).re = Real.pi * t / 2 := by
        simp [w, mul_re, mul_im]; ring
      rw [this]
      exact Real.exp_le_exp.mpr (by have := le_abs_self t; nlinarith [Real.pi_pos])
    have h2 : ‖Complex.exp (-((Real.pi : ℂ) * w / 2 * I))‖ ≤ Real.exp (Real.pi * |t| / 2) := by
      rw [Complex.norm_exp]
      have : (-((Real.pi : ℂ) * w / 2 * I)).re = -Real.pi * t / 2 := by
        simp [w, mul_re, mul_im]
      rw [this]
      exact Real.exp_le_exp.mpr (by have := neg_le_abs t; nlinarith [Real.pi_pos])
    calc ‖Complex.exp ((Real.pi : ℂ) * w / 2 * I) + Complex.exp (-((Real.pi : ℂ) * w / 2 * I))‖ / 2
        ≤ (‖Complex.exp ((Real.pi : ℂ) * w / 2 * I)‖ +
            ‖Complex.exp (-((Real.pi : ℂ) * w / 2 * I))‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ ≤ (Real.exp (Real.pi * |t| / 2) + Real.exp (Real.pi * |t| / 2)) / 2 :=
          div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
      _ = Real.exp (Real.pi * |t| / 2) := by ring
  have hw1_le : ‖w + 1‖ ≤ 3 * (1 + |t|) := by
    calc ‖w + 1‖ ≤ |w.re + 1| + |w.im| := by
          simpa using Complex.norm_le_abs_re_add_abs_im (w + 1)
      _ = (a + 1) + |t| := by rw [hw_re, hw_im, abs_of_pos (by linarith)]
      _ ≤ 3 * (1 + |t|) := by linarith [abs_nonneg t]
  have hpow_le : ‖w + 1‖ ^ (a - 1 / 2) ≤ (3 : ℝ) ^ (a - 1 / 2) * (1 + |t|) ^ (1 / 2 - σ₁) := by
    have hexp : a - 1 / 2 = 1 / 2 - σ₁ := by unfold a; ring
    rw [hexp, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) hw1_le (by linarith)
  have h2pi : ‖((2 * Real.pi : ℝ) : ℂ) ^ (-w)‖ = (2 * Real.pi) ^ (-a) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [hw_re]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two,
    show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, h2pi]
  calc 2 * (2 * Real.pi) ^ (-a) * ‖Complex.Gamma w‖ * ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ *
        ‖riemannZeta w‖
      ≤ 2 * (2 * Real.pi) ^ (-a) *
          (Real.sqrt (2 * Real.pi) * Real.exp (5 / 2) * Real.exp (-Real.pi * |t| / 2) *
            ‖w + 1‖ ^ (a - 1 / 2)) *
          Real.exp (Real.pi * |t| / 2) * (Mz + 1) := by
        have h1 : 2 * (2 * Real.pi) ^ (-a) * ‖Complex.Gamma w‖ ≤
            2 * (2 * Real.pi) ^ (-a) *
              (Real.sqrt (2 * Real.pi) * Real.exp (5 / 2) * Real.exp (-Real.pi * |t| / 2) *
                ‖w + 1‖ ^ (a - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
        have h2 : 2 * (2 * Real.pi) ^ (-a) * ‖Complex.Gamma w‖ *
              ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ ≤
            2 * (2 * Real.pi) ^ (-a) *
              (Real.sqrt (2 * Real.pi) * Real.exp (5 / 2) * Real.exp (-Real.pi * |t| / 2) *
                ‖w + 1‖ ^ (a - 1 / 2)) *
              Real.exp (Real.pi * |t| / 2) :=
          mul_le_mul h1 hcos (norm_nonneg _) (by positivity)
        exact mul_le_mul h2 (by linarith [hMz t]) (norm_nonneg _) (by positivity)
    _ = 2 * (2 * Real.pi) ^ (-a) * (Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) *
          (Real.exp (-Real.pi * |t| / 2) * Real.exp (Real.pi * |t| / 2)) *
          ‖w + 1‖ ^ (a - 1 / 2) * (Mz + 1) := by ring
    _ = 2 * (2 * Real.pi) ^ (-a) * (Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) *
          ‖w + 1‖ ^ (a - 1 / 2) * (Mz + 1) := by
        rw [← Real.exp_add, show -Real.pi * |t| / 2 + Real.pi * |t| / 2 = 0 by ring,
          Real.exp_zero, mul_one]
    _ ≤ 2 * (2 * Real.pi) ^ (-a) * (Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) *
          ((3 : ℝ) ^ (a - 1 / 2) * (1 + |t|) ^ (1 / 2 - σ₁)) * (Mz + 1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by linarith)
    _ = C * (1 + |t|) ^ (1 / 2 - σ₁) := by unfold C; ring

end Bh02Proof
