import Mathlib
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.WattMaass

/- Expand the smooth weights into packets and estimate their Kloosterman sums. -/
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000

noncomputable section

-- LogSeries
section
open Finset Filter Asymptotics
open scoped FourierTransform
noncomputable section
namespace WattLocal

def logPhase (k : ℤ) (x : ℝ) : ℂ :=
  fourier k ((x / 16 : ℝ) : UnitAddCircle)

def logCoeff (g : ℝ → ℂ) (k : ℤ) : ℂ :=
  𝓕 (fun t : ℝ => g (16 * t)) (k : ℝ)

lemma norm_logPhase (k : ℤ) (x : ℝ) : ‖logPhase k x‖ = 1 := Circle.norm_coe _

lemma logPhase_exp (k : ℤ) (x : ℝ) :
    logPhase k x = Complex.exp ((2 * Real.pi * Complex.I * k / 16) * x) := by
  rw [logPhase, fourier_coe_apply]
  push_cast
  congr 1
  ring

lemma logPhase_add (k : ℤ) (x y : ℝ) : logPhase k (x+y) = logPhase k x * logPhase k y := by
  rw [logPhase_exp, logPhase_exp, logPhase_exp, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem log_series {g : ℝ → ℂ} (hg : Continuous g) (hz : ∀ x : ℝ, 1 < |x| → g x = 0)
    (hs : Summable (logCoeff g)) {v : ℝ} (hv : |v| ≤ 14) :
    HasSum (fun k : ℤ => logCoeff g k * logPhase k v) (g v) := by
  let f := fun t : ℝ => g (16 * t)
  have cf : Continuous f := hg.comp (by fun_prop : Continuous fun t : ℝ => 16 * t)
  have ho : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [(isCompact_Icc (a := (-1:ℝ)) (b := 1)).compl_mem_cocompact] with x hx
    have hx' : 1 < |16*x| := by
      have h : 1 < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
      linarith
    rw [show f x = 0 from hz _ hx', norm_zero]
    positivity
  have hsum := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable cf one_lt_two ho hs (v/16)
  have ht : (∑' j : ℤ, f (v/16 + (j:ℝ))) = g v := by
    rw [tsum_eq_single 0]
    · simp only [f, Int.cast_zero, add_zero, show 16 * (v / 16) = v by ring]
    · intro j hj
      have hj' : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
      apply hz
      have h := abs_sub (16*(j:ℝ)+v) v
      rw [add_sub_cancel_right] at h
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)] at h
      rw [show 16 * (v/16+(j:ℝ)) = 16*(j:ℝ)+v by ring]
      linarith
  have ht' : Summable (fun k : ℤ => logCoeff g k * logPhase k v) :=
    hs.norm.of_norm_bounded (fun k => by rw [norm_mul,norm_logPhase,mul_one])
  exact (ht'.hasSum_iff).mpr (hsum.symm.trans ht)

end WattLocal
end
end

-- WaveCut
section
open Finset
open scoped ContDiff
noncomputable section
namespace WattLocal

def cutoff : ContDiffBump (0:ℝ) := ⟨3, 5, by norm_num, by norm_num⟩

def window (x : ℝ) : ℂ := cutoff x

lemma window_smooth : ContDiff ℝ ∞ window :=
  Complex.ofRealCLM.contDiff.comp cutoff.contDiff

lemma window_one {x : ℝ} (hx : |x| ≤ 3) : window x = 1 := by
  have h : x ∈ Metric.closedBall (0:ℝ) cutoff.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx
  simp [window, cutoff.one_of_mem_closedBall h]

lemma window_zero {x : ℝ} (hx : 5 ≤ |x|) : window x = 0 := by
  have h : cutoff.rOut ≤ dist x (0:ℝ) := by rw [Real.dist_eq, sub_zero]; exact hx
  simp [window, cutoff.zero_of_le_dist h]

def traceWave (k : ℤ) : ℝ → ℂ := window * (fun u => logPhase k (-u))

lemma traceWave_support (k : ℤ) : Function.support (traceWave k) ⊆ Set.Icc (-8) 8 := by
  intro x hx
  have h : |x| < 5 := lt_of_not_ge (fun h =>
    hx (by simp [traceWave, window_zero h]))
  exact abs_le.mp (h.le.trans (by norm_num))

def phaseSpeed (k : ℤ) : ℂ := -(2 * (Real.pi:ℂ) * Complex.I * k / 16)

lemma phase_eq (k : ℤ) : (fun u : ℝ => logPhase k (-u)) =
    (fun u : ℝ => Complex.exp (phaseSpeed k * u)) := by
  ext u : 1
  rw [logPhase_exp, Complex.ofReal_neg, mul_neg, phaseSpeed, neg_mul]

lemma phase_smooth (k : ℤ) : ContDiff ℝ ∞ (fun u : ℝ => logPhase k (-u)) := by
  rw [phase_eq]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma traceWave_smooth (k : ℤ) : ContDiff ℝ ∞ (traceWave k) :=
  window_smooth.mul (phase_smooth k)

lemma linear_exp_deriv (c : ℂ) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => Complex.exp (c * t)) =
      fun t : ℝ => c^j * Complex.exp (c * t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h : HasDerivAt (fun x : ℝ => c * (x:ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    exact ((h.cexp.const_mul (c^j)).deriv).trans (by rw [pow_succ]; ring)

lemma phase_deriv_bound (k : ℤ) (j : ℕ) (u : ℝ) :
    ‖iteratedDeriv j (fun x : ℝ => logPhase k (-x)) u‖ ≤ (1+|(k:ℝ)|)^j := by
  rw [phase_eq, linear_exp_deriv, norm_mul, norm_pow]
  have he : Complex.exp (phaseSpeed k * u) = logPhase k (-u) :=
    (congrFun (phase_eq k) u).symm
  rw [he, norm_logPhase, mul_one]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [phaseSpeed, norm_neg, norm_div, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
  linarith [abs_nonneg (k:ℝ), mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (k:ℝ))]

end WattLocal
end
end

-- WaveDeriv
section
open Finset
open scoped ContDiff
namespace WattLocal

theorem traceWave_derivatives :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℤ) (x : ℝ), x ∈ Set.Icc (-8) 8 →
      ∀ j : ℕ, j ≤ 4 → ‖iteratedDeriv j (traceWave k) x‖ ≤ K * (1+|(k:ℝ)|)^4 := by
  have hw (j : ℕ) : Continuous (iteratedDeriv j window) :=
    window_smooth.continuous_iteratedDeriv j (by simp)
  choose B hB using fun j : ℕ =>
    (isCompact_Icc (a := (-8:ℝ)) (b := 8)).exists_bound_of_continuousOn (hw j).continuousOn
  let A (j : ℕ) := ∑ i ∈ range (j+1), (j.choose i : ℝ) * |B i|
  have ha (j : ℕ) : 0 ≤ A j := sum_nonneg fun _ _ => by positivity
  have hb : 0 ≤ ∑ j ∈ range 5, A j := sum_nonneg fun j _ => ha j
  refine ⟨1+∑ j ∈ range 5, A j, by positivity, fun k x hx j hj => ?_⟩
  have ht : 1 ≤ 1+|(k:ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
  rw [traceWave, iteratedDeriv_mul (window_smooth.of_le (by simp)).contDiffAt
    ((phase_smooth k).of_le (by simp)).contDiffAt]
  calc
    _ ≤ ∑ i ∈ range (j+1), ((j.choose i : ℝ)*|B i|) * (1+|(k:ℝ)|)^4 := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hB i x hx).trans (le_abs_self _)) (by positivity))
        ((phase_deriv_bound k (j-i) x).trans
          (pow_le_pow_right₀ ht ((Nat.sub_le _ _).trans hj))) (norm_nonneg _) (by positivity)
    _ = A j * (1+|(k:ℝ)|)^4 := by unfold A; rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((single_le_sum (f := A) (fun i _ => ha i) (mem_range.mpr (show j < 5 by omega))).trans
        (le_add_of_nonneg_left zero_le_one)) (by positivity)

end WattLocal
end

-- WaveSeries
section
namespace WattLocal

theorem traceWave_identity {a b v : ℝ} (k : ℤ) :
    logPhase k a * logPhase k b * traceWave k (a+b-v) =
      logPhase k v * window (a+b-v) := by
  rw [traceWave, Pi.mul_apply, ← logPhase_add]
  conv_rhs => rw [show v = a+b + -(a+b-v) by ring, logPhase_add]
  rw [show a+b-(a+b + -(a+b-v)) = a+b-v by ring]
  ring

theorem wave_series {g : ℝ → ℂ} (hg : Continuous g) (hz : ∀ x : ℝ, 1 < |x| → g x = 0)
    (hs : Summable (logCoeff g)) {a b : ℝ} (hh : |a+b| ≤ 2) (v : ℝ) :
    HasSum (fun k : ℤ => logCoeff g k * logPhase k a * logPhase k b * traceWave k (a+b-v))
      (g v) := by
  rcases le_or_gt |v| 14 with hv | hv
  · have ht : g v * window (a+b-v) = g v := by
      rcases le_or_gt |v| 1 with h|h
      · rw [window_one ((abs_sub _ _).trans (by linarith)), mul_one]
      · rw [hz _ h, zero_mul]
    rw [← ht]
    apply HasSum.congr_fun ((log_series hg hz hs hv).mul_right (window (a+b-v)))
    intro k
    simp only [mul_assoc]
    rw [← mul_assoc (logPhase k a), traceWave_identity]
  · have ht : 5 ≤ |a+b-v| := by
      have ht := abs_sub (a+b) (a+b-v)
      rw [sub_sub_cancel] at ht
      linarith
    simp only [traceWave, Pi.mul_apply, window_zero ht, zero_mul, mul_zero, hz v (by linarith)]
    exact hasSum_zero

lemma log_ratio_dyad {m M : ℝ} (hM : 0 < M) (hm : M ≤ m) (hm' : m ≤ 2*M) :
    0 ≤ Real.log (m/M) ∧ Real.log (m/M) ≤ 1 := by
  have h : 1 ≤ m / M := (one_le_div hM).mpr hm
  have h' : m/M ≤ 2 := (div_le_iff₀ hM).mpr hm'
  exact ⟨Real.log_nonneg h,(Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h)).trans (by linarith)⟩

end WattLocal
end

-- Statement
section
namespace WattLocal

def Target : Prop :=
letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∀ (B : ℕ → ℝ), (∀ j : ℕ, 0 < B j) →
  ∃ C_bound : ℝ, 0 < C_bound ∧
    ∀ (R S N₁ N₂ C D : ℝ),
      1 ≤ R → 1 ≤ S → 1 ≤ N₁ → 1 ≤ N₂ → 1 ≤ C → 1 ≤ D →
      ∀ (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
      ∀ (w : ℕ → ℕ → ℂ) (ψ₁ ψ₂ : ℝ → ℂ) (Φ : ℕ → ℕ → ℝ → ℝ → ℝ → ℂ),
        (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → ψ₁ t = 0) →
        (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → ψ₂ t = 0) →
        (∀ j : ℕ, Differentiable ℝ (iteratedDeriv j ψ₁) ∧
          ∀ t : ℝ, ‖iteratedDeriv j ψ₁ t‖ ≤ B j) →
        (∀ j : ℕ, Differentiable ℝ (iteratedDeriv j ψ₂) ∧
          ∀ t : ℝ, ‖iteratedDeriv j ψ₂ t‖ ≤ B j) →
        (∀ r s : ℕ, ∀ x y z : ℝ,
          (x < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < x ∨
           y < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < y ∨
           z < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < z) → Φ r s x y z = 0) →
        (let Φ₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
           fun r s j₃ x y z => iteratedDeriv j₃ (fun z' => Φ r s x y z') z;
         let Φ₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
           fun r s j₂ j₃ x y z => iteratedDeriv j₂ (fun y' => Φ₃ r s j₃ x y' z) y;
         let Φ₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
           fun r s j₁ j₂ j₃ x y z => iteratedDeriv j₁ (fun x' => Φ₂ r s j₂ j₃ x' y z) x;
         (∀ r s j₃ x y, Differentiable ℝ (fun z => Φ₃ r s j₃ x y z)) ∧
         (∀ r s j₂ j₃ x z, Differentiable ℝ (fun y => Φ₂ r s j₂ j₃ x y z)) ∧
         (∀ r s j₁ j₂ j₃ y z, Differentiable ℝ (fun x => Φ₁ r s j₁ j₂ j₃ x y z)) ∧
         (∀ r s j₁ j₂ j₃,
           Continuous (fun p : ℝ × ℝ × ℝ => Φ₁ r s j₁ j₂ j₃ p.1 p.2.1 p.2.2) ∧
           ∀ x y z : ℝ, ‖Φ₁ r s j₁ j₂ j₃ x y z‖ ≤ B (j₁ + j₂ + j₃))) →
        (let γ : ℕ → ℂ := fun n =>
           ∑ u ∈ n.divisors, ψ₁ ((u : ℝ) / N₁) * ψ₂ (((n / u : ℕ) : ℝ) / N₂);
         ‖∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
           ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
             w r s *
               ∑ n ∈ Finset.Icc 1 ⌊3 * N₁ * N₂⌋₊,
                 γ n *
                   ∑ c ∈ Finset.Icc 1 ⌊3 * C⌋₊,
                     ∑ d ∈ (Finset.Icc 1 ⌊3 * D⌋₊).filter
                       (fun d : ℕ => Nat.Coprime (r * d) (s * c)),
                       (let m_sc : ℕ := s * c;
                        let rd_val : ℕ := r * d;
                        Φ r s ((n : ℝ) / (N₁ * N₂)) ((d : ℝ) / D) ((c : ℝ) / C) *
                          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                            (((sgn * (n : ℤ) * ((ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ) : ℤ) : ℤ) : ℂ) /
                              (m_sc : ℂ))))‖ ≤
         C_bound * ((R * S * N₁ * N₂ * C * D) ^ ε) *
           Real.sqrt (∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
             ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
               ‖w r s‖ ^ 2) *
           Real.sqrt (N₁ * N₂) *
           Real.sqrt (D ^ 2 * (N₁ * N₂) * R +
             ((1 + (C ^ 2) / (R ^ 2 * S *
               max (1 : ℝ) (((R * S) ^ 2) / ((N₁ * N₂) ^ ((3 : ℝ) / 2))))) ^ ((7 : ℝ) / 32)) *
               C * S * (C + D * R) * (R * S + N₁ * N₂)))

end WattLocal
end

-- Analytic
section
/- Interfaces for the level-aspect incomplete Kloosterman inequality.
   The proof of IncompleteBound 0 is in WattPascadi. -/

noncomputable section
namespace WattLocal

abbrev Box := ℕ → ℕ → ℝ → ℝ → ℝ → ℂ

def Supported (Φ : Box) : Prop :=
  (∀ r s : ℕ, ∀ x y z : ℝ,
    (x < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < x ∨
     y < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < y ∨
     z < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < z) → Φ r s x y z = 0)

def SmoothBounds (B : ℕ → ℝ) (Φ : Box) : Prop :=
  (let Φ₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
     fun r s j₃ x y z => iteratedDeriv j₃ (fun z' => Φ r s x y z') z;
   let Φ₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
     fun r s j₂ j₃ x y z => iteratedDeriv j₂ (fun y' => Φ₃ r s j₃ x y' z) y;
   let Φ₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
     fun r s j₁ j₂ j₃ x y z => iteratedDeriv j₁ (fun x' => Φ₂ r s j₂ j₃ x' y z) x;
   (∀ r s j₃ x y, Differentiable ℝ (fun z => Φ₃ r s j₃ x y z)) ∧
   (∀ r s j₂ j₃ x z, Differentiable ℝ (fun y => Φ₂ r s j₂ j₃ x y z)) ∧
   (∀ r s j₁ j₂ j₃ y z, Differentiable ℝ (fun x => Φ₁ r s j₁ j₂ j₃ x y z)) ∧
   (∀ r s j₁ j₂ j₃,
     Continuous (fun p : ℝ × ℝ × ℝ => Φ₁ r s j₁ j₂ j₃ p.1 p.2.1 p.2.2) ∧
     ∀ x y z : ℝ, ‖Φ₁ r s j₁ j₂ j₃ x y z‖ ≤ B (j₁ + j₂ + j₃)))

def form (R S N C D : ℝ) (sgn : ℤ) (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (Φ : Box) : ℂ :=
  ∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
   ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
     w r s *
       ∑ n ∈ Finset.Icc 1 ⌊3 * N⌋₊,
         a n *
           ∑ c ∈ Finset.Icc 1 ⌊3 * C⌋₊,
             ∑ d ∈ (Finset.Icc 1 ⌊3 * D⌋₊).filter
               (fun d : ℕ => Nat.Coprime (r * d) (s * c)),
               (let m_sc : ℕ := s * c;
                let rd_val : ℕ := r * d;
                Φ r s ((n : ℝ) / N) ((d : ℝ) / D) ((c : ℝ) / C) *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                    (((sgn * (n : ℤ) * ((ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ) : ℤ) : ℤ) : ℂ) /
                      (m_sc : ℂ))))

def weights (R S : ℝ) (w : ℕ → ℕ → ℂ) : ℝ :=
  Real.sqrt (∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
    ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
      ‖w r s‖ ^ 2)

def energy (N : ℝ) (a : ℕ → ℂ) : ℝ :=
  Real.sqrt (∑ n ∈ Finset.Icc 1 ⌊3 * N⌋₊, ‖a n‖ ^ 2)

def scale (R S N C D : ℝ) : ℝ := R * S * N * C * D

def cost (R S N C D loss : ℝ) : ℝ :=
  Real.sqrt (D ^ 2 * N * R + loss * C * S * (C + D * R) * (R * S + N))

def twist (R S N C : ℝ) : ℝ :=
  (1 + (C ^ 2) / (R ^ 2 * S * max (1 : ℝ) (((R * S) ^ 2) / (N ^ ((3 : ℝ) / 2)))))
      ^ ((7 : ℝ) / 32)

def productSeq (N₁ N₂ : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∑ u ∈ n.divisors, ψ₁ ((u : ℝ) / N₁) * ψ₂ (((n / u : ℕ) : ℝ) / N₂)

/-- The general-sequence version of the incomplete Kloosterman bound
    with spectral parameter θ. It uses Y = 1 and an explicit fixed
    support interval. See Pascadi, arXiv:2505.00653, Props. 3.3 and 3.7. -/
def IncompleteBound (θ : ℝ) : Prop :=
  ∀ (δ : ℝ), 0 < δ →
    ∀ B : ℕ → ℝ, (∀ j, 0 < B j) →
      ∃ K : ℝ, 0 < K ∧
        ∀ R S N C D : ℝ, 1 ≤ R → 1 ≤ S → 1 ≤ N → 1 ≤ C → 1 ≤ D →
        ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
        ∀ (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (Φ : Box),
          Supported Φ → SmoothBounds B Φ →
          ‖form R S N C D sgn w a Φ‖ ≤ K * (scale R S N C D ^ δ) *
            weights R S w * energy N a *
            cost R S N C D ((1 + C ^ 2 / (R ^ 2 * S)) ^ θ)

end WattLocal
end
end

-- CompactFourier
section
open Set Filter MeasureTheory
open scoped FourierTransform ContDiff Topology

namespace WattLocal

lemma derivative_support {f : ℝ → ℂ} {K : Set ℝ} (hK : IsClosed K)
    (hs : Function.support f ⊆ K) (n : ℕ) :
    Function.support (iteratedDeriv n f) ⊆ K := by
  intro x hx
  by_contra hn
  have he : f =ᶠ[𝓝 x] (0 : ℝ → ℂ) :=
    (hK.isOpen_compl.eventually_mem hn).mono fun y hy =>
      not_ne_iff.mp (fun h => hy (hs h))
  exact hx ((he.iteratedDeriv_eq n).trans iteratedDeriv_const_zero)

lemma integral_box {f : ℝ → ℂ} {B : ℝ} (hs : Function.support f ⊆ Icc (-4) 4)
    (hb : ∀ x ∈ Icc (-4:ℝ) 4, ‖f x‖ ≤ B) :
    (∫ x, ‖f x‖) ≤ B * 8 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-4:ℝ) 4) (by
    intro x hx
    exact norm_eq_zero.mpr (not_ne_iff.mp (fun h => hx (hs h))))]
  have he := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := Icc (-4:ℝ) 4) (f := fun x => ‖f x‖)
    isCompact_Icc.measure_lt_top (fun x hx => by simpa using hb x hx)
  rw [Real.volume_real_Icc, show (max (4 - (-4)) 0 : ℝ) = 8 by norm_num] at he
  exact (le_abs_self _).trans he

theorem compact_fourier_decay {f : ℝ → ℂ} {B₀ Bn : ℝ} (n : ℕ)
    (hf : ContDiff ℝ ∞ f) (hs : Function.support f ⊆ Icc (-4) 4)
    (hb₀ : ∀ x ∈ Icc (-4:ℝ) 4, ‖f x‖ ≤ B₀)
    (hbn : ∀ x ∈ Icc (-4:ℝ) 4, ‖iteratedDeriv n f x‖ ≤ Bn) (u : ℝ) :
    (1 + |u|^n) * ‖𝓕 f u‖ ≤ B₀ * 8 + ((2 * Real.pi)^n)⁻¹ * (Bn * 8) := by
  have hi (k : ℕ) : Integrable (iteratedDeriv k f) :=
    (hf.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (derivative_support isClosed_Icc hs k))
  refine (Real.one_add_pow_mul_norm_fourier_le (hf.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞))
    (fun k _ => hi k) u).trans ?_
  exact add_le_add (integral_box hs hb₀)
    (mul_le_mul_of_nonneg_left (integral_box (derivative_support isClosed_Icc hs n) hbn)
      (by positivity))

end WattLocal
end

-- Amplitude
section
open MeasureTheory Set
noncomputable section
namespace WattLocal

structure Amplitude (B : ℕ → ℝ) where
  F : ℕ → ℕ → ℝ → ℝ → ℂ
  cont : ∀ l j, Continuous (fun p : ℝ × ℝ => F l j p.1 p.2)
  dy : ∀ l j y z, HasDerivAt (fun x => F l j x z) (F (l+1) j y z) y
  dz : ∀ j y z, HasDerivAt (F 0 j y) (F 0 (j+1) y z) z
  supp : ∀ l j y z, F l j y z ≠ 0 → y ∈ Icc (1/2) (5/2) ∧ z ∈ Icc (1/2) (5/2)
  norm_le : ∀ l j y z, ‖F l j y z‖ ≤ B (l+j)

variable {B : ℕ → ℝ} {Φ : Box}

def amplitude (h : Supported Φ) (h' : SmoothBounds B Φ) (r s : ℕ) (x : ℝ) :
    Amplitude B where
  F l j y z := iteratedDeriv l (fun y' => iteratedDeriv j (Φ r s x y') z) y
  cont l j := by
    have hc := (h'.2.2.2 r s 0 l j).1
    simp only [iteratedDeriv_zero] at hc
    exact hc.comp (show Continuous (fun p : ℝ × ℝ => (x,p)) by fun_prop)
  dy l j y z := by
    rw [iteratedDeriv_succ]
    exact (h'.2.1 r s l j x z y).hasDerivAt
  dz j y z := by
    simp only [iteratedDeriv_zero, iteratedDeriv_succ]
    exact (h'.1 r s j x y z).hasDerivAt
  supp l j y z hy := by
    have hz (u : ℝ) : Function.support (Φ r s x u) ⊆ Icc (1/2) (5/2) := by
      intro v hv
      exact ⟨le_of_not_gt fun a => hv (h _ _ _ _ _ (by tauto)),
             le_of_not_gt fun a => hv (h _ _ _ _ _ (by tauto))⟩
    constructor
    · apply derivative_support isClosed_Icc _ l hy
      intro u hu
      by_contra hn
      have he : Φ r s x u = 0 := funext fun v => h _ _ _ _ _ (by
        simp only [mem_Icc, not_and_or, not_le] at hn
        tauto)
      exact hu (by change iteratedDeriv j (Φ r s x u) z = 0; rw [he]; exact iteratedDeriv_const_zero)
    · by_contra hn
      have he : (fun u => iteratedDeriv j (Φ r s x u) z) = 0 := by
        funext u
        exact not_ne_iff.mp fun hu => hn (derivative_support isClosed_Icc (hz u) j hu)
      apply hy
      rw [he]
      exact iteratedDeriv_const_zero
  norm_le l j y z := by
    simpa only [iteratedDeriv_zero, zero_add] using (h'.2.2.2 r s 0 l j).2 x y z

@[simp] lemma amplitude_eval (h : Supported Φ) (h' : SmoothBounds B Φ) (r s : ℕ) (x y z : ℝ) :
    (amplitude h h' r s x).F 0 0 y z = Φ r s x y z := by
  simp only [amplitude, iteratedDeriv_zero]

end WattLocal
end
end

-- Moment
section
open Set Filter MeasureTheory
open scoped FourierTransform
noncomputable section
namespace WattLocal

lemma abs_of_exp_mem {v : ℝ} (hv : Real.exp v ∈ Icc (1/2) (5/2)) : |v| ≤ 1 := by
  rw [abs_le]
  constructor
  · apply Real.exp_le_exp.mp
    rw [Real.exp_neg]
    apply LE.le.trans _ hv.1
    rw [one_div]
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 2) Real.exp_one_gt_two.le)
  · exact Real.exp_le_exp.mp (hv.2.trans (by linarith [Real.exp_one_gt_d9]))

def tauC : ℂ := 2 * Real.pi * Complex.I

lemma tauC_norm : ‖tauC‖ = 2 * Real.pi := by
  simp [tauC, Real.pi_pos.le]

def phaseE (u x : ℝ) : ℂ := Complex.exp (-tauC * u * x)

lemma norm_phaseE (u x : ℝ) : ‖phaseE u x‖ = 1 := by
  rw [phaseE, Complex.norm_exp]
  simp [tauC]

lemma fourier_phase (f : ℝ → ℂ) (u : ℝ) :
    𝓕 f u = ∫ x, phaseE u x * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [phaseE, tauC, smul_eq_mul]
  push_cast
  congr 2
  ring

namespace Amplitude
variable {B : ℕ → ℝ} (f : Amplitude B)

def kernel (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) (p : ℝ × ℝ) : ℂ :=
  phaseE k p.1 * phaseE (t * Real.exp (-16*p.1)) p.2 *
  (p.2 : ℂ)^a * (Real.exp (16*b*p.1) : ℂ) * f.F l j p.2 (Real.exp (16*p.1))

def moment (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) : ℂ :=
  ∫ p, f.kernel k t a b l j p

def slice (t v : ℝ) : ℂ :=
  𝓕 (fun y => f.F 0 0 y (Real.exp v)) (t * Real.exp (-v))

lemma slice_zero (t v : ℝ) (hv : 1 < |v|) : f.slice t v = 0 := by
  have he : (fun y => f.F 0 0 y (Real.exp v)) = 0 := by
    ext y
    exact not_ne_iff.mp fun hh => hv.not_ge (abs_of_exp_mem (f.supp _ _ _ _ hh).2)
  rw [slice, he, fourier_phase]
  simp

lemma kernel_cont (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) :
    Continuous (f.kernel k t a b l j) := by
  unfold kernel phaseE
  exact Continuous.mul (by fun_prop)
    ((f.cont l j).comp (show Continuous (fun p : ℝ × ℝ => (p.2, Real.exp (16*p.1))) by fun_prop))

lemma kernel_supp (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) :
    Function.support (f.kernel k t a b l j) ⊆ Icc (-4:ℝ) 4 ×ˢ Icc (-4:ℝ) 4 := by
  intro p hp
  have hf : f.F l j p.2 (Real.exp (16*p.1)) ≠ 0 := fun he => hp (by simp [kernel,he])
  obtain ⟨⟨hy,hY⟩,hz⟩ := f.supp _ _ _ _ hf
  obtain ⟨hw,hW⟩ := abs_le.mp (abs_of_exp_mem hz)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma kernel_int (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) :
    Integrable (f.kernel k t a b l j) :=
  (f.kernel_cont k t a b l j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      (f.kernel_supp _ _ _ _ _ _))

lemma logCoeff_slice (k : ℤ) (t : ℝ) :
    logCoeff (f.slice t) k = f.moment k t 0 0 0 0 := by
  rw [logCoeff, fourier_phase, moment, Measure.volume_eq_prod,
    integral_prod _ (f.kernel_int _ _ _ _ _ _)]
  apply integral_congr_ae
  filter_upwards with w
  rw [slice, fourier_phase, ← integral_const_mul]
  simp only [kernel, pow_zero, mul_one, mul_zero, zero_mul, Real.exp_zero,
    Complex.ofReal_one, neg_mul, mul_assoc]

end Amplitude
end WattLocal
end
end

-- KernelDeriv
section
open MeasureTheory
noncomputable section
namespace WattLocal

lemma hasDerivAt_phaseE (u x : ℝ) :
    HasDerivAt (phaseE u) (phaseE u x * (-tauC * u)) x := by
  have d : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  simpa only [mul_one, phaseE] using! (d.const_mul (-tauC * u)).cexp

lemma hasDerivAt_expScale (b x : ℝ) :
    HasDerivAt (fun w : ℝ => Real.exp (b*w)) (Real.exp (b*x)*b) x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul b).exp

lemma hasDerivAt_phaseE_exp (t w y : ℝ) :
    HasDerivAt (fun v : ℝ => phaseE (t * Real.exp (-16*v)) y)
      (phaseE (t * Real.exp (-16*w)) y *
       (16 * tauC * t * (Real.exp (-16*w) : ℂ) * y)) w := by
  have h := ((((hasDerivAt_expScale (-16) w).const_mul t).ofReal_comp.const_mul
    (-tauC)).mul_const (y:ℂ)).cexp
  convert h using 1 <;> try rfl
  unfold phaseE
  push_cast
  ring

namespace Amplitude
variable {B : ℕ → ℝ} (f : Amplitude B)

set_option maxHeartbeats 600000 in
theorem kernel_dy (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) (w y : ℝ) :
    HasDerivAt (fun u => f.kernel k t a (b+1) l j (w,u))
      (a * f.kernel k t (a-1) (b+1) l j (w,y) + f.kernel k t a (b+1) (l+1) j (w,y)
        - tauC * t * f.kernel k t a b l j (w,y)) y := by
  have d : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 y := by
    simpa using (hasDerivAt_id' y).ofReal_comp
  have h := ((((hasDerivAt_phaseE (t * Real.exp (-16*w)) y).const_mul (phaseE k w)).mul
    (d.pow a)).mul_const (Real.exp (16*(b+1)*w) : ℂ)).mul (f.dy l j y (Real.exp (16*w)))
  convert h using 1 <;> try rfl
  simp only [kernel, Pi.mul_apply, Pi.pow_apply, show 16 * (b+1)*w = 16*b*w + 16*w by ring, Real.exp_add,
    show -16*w = -(16*w) by ring, Real.exp_neg]
  push_cast
  have hne : (Real.exp (16*w) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  field_simp
  ring

set_option maxHeartbeats 700000 in
theorem kernel_dw (k t : ℝ) (a : ℕ) (b : ℝ) (j : ℕ) (w y : ℝ) :
    HasDerivAt (fun u => f.kernel k t a b 0 j (u,y))
      (16 * ((b:ℂ) * f.kernel k t a b 0 j (w,y) + f.kernel k t a (b+1) 0 (j+1) (w,y)
         + tauC * t * f.kernel k t (a+1) (b-1) 0 j (w,y)) -
       tauC * k * f.kernel k t a b 0 j (w,y)) w := by
  have dz := (f.dz j y (Real.exp (16*w))).scomp w (hasDerivAt_expScale 16 w)
  have h := ((((hasDerivAt_phaseE k w).mul (hasDerivAt_phaseE_exp t w y)).mul_const
    ((y:ℂ)^a)).mul (hasDerivAt_expScale (16*b) w).ofReal_comp).mul dz
  convert h using 1 <;> try rfl
  simp only [kernel, Pi.mul_apply, Pi.pow_apply, show 16 * (b+1)*w = 16*b*w + 16*w by ring,
    show 16 * (b-1)*w = 16*b*w + (-16*w) by ring, Real.exp_add, Complex.real_smul,
    Function.comp_apply]
  push_cast
  ring
end Amplitude
end WattLocal
end
end

-- MomentIBP
section
open MeasureTheory
noncomputable section
namespace WattLocal

lemma integral_dy_zero {f g : ℝ × ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ w y, HasDerivAt (fun u => f (w,u)) (g (w,y)) y) : ∫ p, g p = 0 := by
  rw [Measure.volume_eq_prod] at hf hg ⊢
  rw [integral_prod _ hg]
  apply integral_eq_zero_of_ae
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with w hw hw'
  exact integral_eq_zero_of_hasDerivAt_of_integrable (hd w) hw' hw

lemma integral_dw_zero {f g : ℝ × ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ w y, HasDerivAt (fun u => f (u,y)) (g (w,y)) w) : ∫ p, g p = 0 := by
  rw [Measure.volume_eq_prod] at hf hg ⊢
  rw [integral_prod_symm _ hg]
  apply integral_eq_zero_of_ae
  filter_upwards [hf.prod_left_ae, hg.prod_left_ae] with y hy hy'
  exact integral_eq_zero_of_hasDerivAt_of_integrable (fun w => hd w y) hy' hy

namespace Amplitude
variable {B : ℕ → ℝ} (f : Amplitude B)

lemma moment_dy (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) :
    tauC * t * f.moment k t a b l j =
    a * f.moment k t (a-1) (b+1) l j + f.moment k t a (b+1) (l+1) j := by
  have A := (f.kernel_int k t (a-1) (b+1) l j).const_mul (a:ℂ)
  have D := f.kernel_int k t a (b+1) (l+1) j
  have C := (f.kernel_int k t a b l j).const_mul (tauC*t)
  have h := integral_dy_zero (f.kernel_int k t a (b+1) l j) ((A.add D).sub C)
    (f.kernel_dy k t a b l j)
  rw [integral_sub' (A.add D) C, integral_add' A D, integral_const_mul,
    integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

lemma moment_dw (k t : ℝ) (a : ℕ) (b : ℝ) (j : ℕ) :
    tauC * k * f.moment k t a b 0 j =
    16 * ((b:ℂ) * f.moment k t a b 0 j + f.moment k t a (b+1) 0 (j+1) +
      tauC * t * f.moment k t (a+1) (b-1) 0 j) := by
  have A := (f.kernel_int k t a b 0 j).const_mul (b:ℂ)
  have D := f.kernel_int k t a (b+1) 0 (j+1)
  have T := (f.kernel_int k t (a+1) (b-1) 0 j).const_mul (tauC*t)
  have C := (f.kernel_int k t a b 0 j).const_mul (tauC*k)
  have L := ((A.add D).add T).const_mul (16:ℂ)
  have h := integral_dw_zero (f.kernel_int k t a b 0 j) (L.sub C)
    (f.kernel_dw k t a b j)
  rw [integral_sub' L C, integral_const_mul, integral_add' (A.add D) T, integral_add' A D,
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

end Amplitude
end WattLocal
end
end

-- RectBound
section
open Finset
noncomputable section
namespace WattLocal

def RectBound (S U : Finset ℕ) (Z : ℕ → ℕ → ℂ) (L : ℝ) : Prop :=
  ∀ c d : ℕ → ℂ, (∀ m ∈ S, ‖c m‖ ≤ 1) → (∀ n ∈ U, ‖d n‖ ≤ 1) →
    ‖∑ m ∈ S, ∑ n ∈ U, Z m n * c m * d n‖ ≤ L

namespace RectBound
variable {S U : Finset ℕ} {Z : ℕ → ℕ → ℂ} {L : ℝ}

lemma nonneg (h : RectBound S U Z L) : 0 ≤ L :=
  (norm_nonneg _).trans (h 0 0 (by simp) (by simp))

lemma with_col_bound (h : RectBound S U Z L) (c d : ℕ → ℂ) {A : ℝ} (hA : 0 < A)
    (hc : ∀ m ∈ S, ‖c m‖ ≤ 1) (hd : ∀ n ∈ U, ‖d n‖ ≤ A) :
    ‖∑ m ∈ S, ∑ n ∈ U, Z m n * c m * d n‖ ≤ A * L := by
  have hh := h c (fun n => d n / A) hc fun n hn => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le, div_le_iff₀ hA, one_mul]
    exact hd n hn
  simp only [← mul_div_assoc, ← Finset.sum_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hA.le, div_le_iff₀ hA] at hh
  rwa [mul_comm]

lemma with_row (h : RectBound S U Z L) (v : ℕ → ℂ) {A : ℝ} (hA : 0 < A)
    (hv : ∀ m ∈ S, ‖v m‖ ≤ A) :
    RectBound S U (fun m n => Z m n * v m) (A * L) := by
  intro c d hc hd
  have hh := h (fun m => v m * c m / A) d (fun m hm => by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le, div_le_iff₀ hA,
      one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hc m hm)).trans (hv m hm)) hd
  simp only [← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hA.le, div_le_iff₀ hA] at hh
  simpa only [mul_assoc, mul_comm A L] using hh

lemma div_row (h : RectBound S U Z L) {v : ℕ → ℝ} (hv : ∀ m ∈ S, 1 ≤ v m) :
    RectBound S U (fun m n => Z m n * (v m : ℂ)⁻¹) L := by
  have hv' (m) (hm : m ∈ S) : ‖(v m : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hv m hm))]
    exact inv_le_one_of_one_le₀ (hv m hm)
  simpa only [one_mul] using h.with_row _ zero_lt_one hv'

end RectBound
end WattLocal
end
end

-- PacketBase
section
open MeasureTheory Set
noncomputable section
namespace WattLocal

def squareBox : Set (ℝ × ℝ) := Icc (-4:ℝ) 4 ×ˢ Icc (-4:ℝ) 4

lemma norm_integral_square {f : ℝ × ℝ → ℂ} {A : ℝ} (hs : Function.support f ⊆ squareBox)
    (hb : ∀ x ∈ squareBox, ‖f x‖ ≤ A) : ‖∫ x, f x‖ ≤ A * 64 := by
  have kv : IsCompact squareBox := isCompact_Icc.prod isCompact_Icc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := squareBox)
    (fun x hx => not_ne_iff.mp fun hn => hx (hs hn))]
  have he := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure (ℝ × ℝ))) kv.measure_lt_top hb
  have hvol : (volume : Measure (ℝ × ℝ)).real squareBox = 64 := by
    rw [Measure.real, squareBox, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    norm_num [Real.volume_Icc]
  rwa [hvol] at he

variable {B : ℕ → ℝ} {S U : Finset ℕ} {Z : ℕ → ℕ → ℂ} {L : ℝ}

def momentSum (S U : Finset ℕ) (Z : ℕ → ℕ → ℂ) (v : ℕ → ℝ) (f : ℕ → Amplitude B)
    (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) : ℂ :=
  ∑ m ∈ S, ∑ n ∈ U, Z m n * (f n).moment k (t*v m) a b l j

def ampBound (B : ℕ → ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) :=
  (4:ℝ)^a * Real.exp (64*|b|) * B (l+j)

lemma ampBound_pos (hp : ∀ j, 0 < B j) (a : ℕ) (b : ℝ) (l j : ℕ) :
    0 < ampBound B a b l j := by
  unfold ampBound
  have := hp (l+j)
  positivity

lemma ampBound_col (hp : ∀ j, 0 < B j) (g : Amplitude B) (k : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ)
    (p : ℝ × ℝ) (h : p ∈ squareBox) :
    ‖phaseE k p.1 * (p.2:ℂ)^a * (Real.exp (16*b*p.1) : ℂ) * g.F l j p.2 (Real.exp (16*p.1))‖ ≤
      ampBound B a b l j := by
  have hw : |p.1| ≤ 4 := abs_le.mpr h.1
  have hy : |p.2| ≤ 4 := abs_le.mpr h.2
  have hm : 16*b*p.1 ≤ 64*|b| := by
    calc
      _ ≤ |16*b*p.1| := le_abs_self _
      _ = 16*|b| * |p.1| := by simp [abs_mul]
      _ ≤ 16*|b| * 4 := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  simp only [norm_mul, norm_phaseE, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ampBound]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy _)
    (Real.exp_le_exp.mpr hm) (by positivity) (by positivity))
    (g.norm_le _ _ _ _) (norm_nonneg _) (by positivity)

theorem momentSum_base (hp : ∀ j, 0 < B j) (h : RectBound S U Z L) (v : ℕ → ℝ)
    (f : ℕ → Amplitude B) (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) :
    ‖momentSum S U Z v f k t a b l j‖ ≤ (ampBound B a b l j * 64) * L := by
  let G (m n : ℕ) (p : ℝ × ℝ) := Z m n * (f n).kernel k (t*v m) a b l j p
  have hi (m n) : Integrable (G m n) := ((f n).kernel_int k (t*v m) a b l j).const_mul _
  have he : momentSum S U Z v f k t a b l j =
      ∫ p, ∑ m ∈ S, ∑ n ∈ U, G m n p := by
    rw [integral_finsetSum S (f := fun m p => ∑ n ∈ U, G m n p)
      (fun m _ => integrable_finsetSum U (fun n _ => hi m n))]
    unfold momentSum
    apply Finset.sum_congr rfl
    intro m _
    rw [integral_finsetSum U (f := G m) (fun n _ => hi m n)]
    simp only [G, Amplitude.moment, integral_const_mul]
  rw [he, mul_right_comm]
  refine norm_integral_square ?_ ?_
  · intro p hp'
    by_contra hn
    have hn' (m n) : G m n p = 0 := by
      have hg : (f n).kernel k (t*v m) a b l j p = 0 :=
        not_ne_iff.mp fun hh => hn ((f n).kernel_supp _ _ _ _ _ _ hh)
      simp [G, hg]
    exact hp' (by simp [hn'])
  intro p hpp
  let c (m : ℕ) := phaseE (t*v m * Real.exp (-16*p.1)) p.2
  let d (n : ℕ) := phaseE k p.1 * (p.2:ℂ)^a * (Real.exp (16*b*p.1) : ℂ) *
    (f n).F l j p.2 (Real.exp (16*p.1))
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.with_col_bound c d (ampBound_pos hp a b l j)
    (fun m _ => (norm_phaseE _ _).le) (fun n _ => ampBound_col hp (f n) _ _ _ _ _ p hpp))
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [G, Amplitude.kernel, c, d]
  ring

end WattLocal
end
end

-- SumIdentity
section
open Finset
noncomputable section
namespace WattLocal

variable {B : ℕ → ℝ} {S U : Finset ℕ} {Z : ℕ → ℕ → ℂ} {v : ℕ → ℝ}

theorem momentSum_dy (U : Finset ℕ) (Z : ℕ → ℕ → ℂ) (hv : ∀ m ∈ S, 1 ≤ v m)
    (f : ℕ → Amplitude B) (k t : ℝ) (a : ℕ) (b : ℝ) (l j : ℕ) :
    tauC * t * momentSum S U Z v f k t a b l j =
      a * momentSum S U (fun m n => Z m n * (v m : ℂ)⁻¹) v f k t (a-1) (b+1) l j +
      momentSum S U (fun m n => Z m n * (v m : ℂ)⁻¹) v f k t a (b+1) (l+1) j := by
  simp only [momentSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
  have hm' : (v m : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le (hv m hm)).ne'
  have h := (f n).moment_dy k (t*v m) a b l j
  rw [Complex.ofReal_mul] at h
  field_simp
  linear_combination Z m n * h

theorem momentSum_dw (S U : Finset ℕ) (Z : ℕ → ℕ → ℂ) (v : ℕ → ℝ)
    (f : ℕ → Amplitude B) (k t : ℝ) (a : ℕ) (b : ℝ) (j : ℕ) :
    tauC * k * momentSum S U Z v f k t a b 0 j =
    16 * ((b:ℂ) * momentSum S U Z v f k t a b 0 j +
      momentSum S U Z v f k t a (b+1) 0 (j+1) +
      tauC * t * momentSum S U (fun m n => Z m n * (v m : ℂ)) v f k t (a+1) (b-1) 0 j) := by
  simp only [momentSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have h := (f n).moment_dw k (t*v m) a b j
  rw [Complex.ofReal_mul] at h
  linear_combination Z m n * h

end WattLocal
end
end

-- MomentDecayY
section
open Finset
namespace WattLocal

lemma tau_lower (t : ℝ) (z : ℂ) : |t| * ‖z‖ ≤ ‖tauC * t * z‖ := by
  rw [norm_mul, norm_mul, tauC_norm, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

theorem momentSum_y_decay {B : ℕ → ℝ} (hp : ∀ j, 0 < B j) (q a : ℕ) (b : ℝ) (l j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Finset ℕ} {Z : ℕ → ℕ → ℂ} {L : ℝ} {v : ℕ → ℝ},
      RectBound S U Z L → (∀ m ∈ S, 1 ≤ v m) →
      ∀ (f : ℕ → Amplitude B) (k t : ℝ),
        |t|^q * ‖momentSum S U Z v f k t a b l j‖ ≤ C * L := by
  induction q generalizing a b l with
  | zero =>
    refine ⟨ampBound B a b l j * 64, mul_pos (ampBound_pos hp a b l j) (by norm_num),
      fun {_ _ _ _ _} h _ f k t => ?_⟩
    rw [pow_zero, one_mul]
    exact momentSum_base hp h _ f k t a b l j
  | succ q ih =>
    obtain ⟨A,hA,ha⟩ := ih (a-1) (b+1) l
    obtain ⟨D,hD,hd⟩ := ih a (b+1) (l+1)
    refine ⟨a*A+D, by positivity, ?_⟩
    intro S U Z L v h hv f k t
    have h₁ := ha (h.div_row hv) hv f k t
    have h₂ := hd (h.div_row hv) hv f k t
    rw [pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (tau_lower _ _) (by positivity)) ?_
    rw [momentSum_dy _ _ hv]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)) ?_
    rw [norm_mul, Complex.norm_natCast, mul_add, mul_left_comm (|t|^q) (a:ℝ), add_mul,
      mul_assoc (a:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂

end WattLocal
end

-- MomentDecayW
section
open Finset
namespace WattLocal

lemma scalar_dw_bound {A B C D P L b t : ℝ} {x y z : ℂ}
    (hP : 0 ≤ P) (hx : P * ‖x‖ ≤ A * L) (hy : P * ‖y‖ ≤ B * L)
    (hz : P * |t| * ‖z‖ ≤ C * (2*L))
    (hd : D ≤ P * ‖16 * ((b:ℂ) * x + y + tauC * t * z)‖) :
    D ≤ (16 * (|b| * A+B+2*Real.pi*C*2)) * L := by
  apply hd.trans
  rw [norm_mul, show ‖(16:ℂ)‖ = 16 by norm_num, mul_left_comm P 16, mul_assoc (16:ℝ) _ L]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 16)
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) hP).trans ?_
  rw [norm_mul (b:ℂ), Complex.norm_real, Real.norm_eq_abs, norm_mul (tauC * _),
    norm_mul tauC, tauC_norm, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = |b| * (P*‖x‖) + P*‖y‖ + 2*Real.pi * (P * |t| * ‖z‖) := by ring
    _ ≤ |b| * (A*L) + B*L + 2*Real.pi * (C*(2*L)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hy)
        (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = _ := by ring

theorem momentSum_decay {B : ℕ → ℝ} (hp : ∀ j, 0 < B j) (p q a : ℕ) (b : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Finset ℕ} {Z : ℕ → ℕ → ℂ} {L : ℝ} {v : ℕ → ℝ},
      RectBound S U Z L → (∀ m ∈ S, 1 ≤ v m) → (∀ m ∈ S, v m ≤ 2) →
      ∀ (f : ℕ → Amplitude B) (k t : ℝ),
        |k|^p * |t|^q * ‖momentSum S U Z v f k t a b 0 j‖ ≤ C * L := by
  induction p generalizing q a b j with
  | zero =>
    obtain ⟨A,hA,ha⟩ := momentSum_y_decay hp q a b 0 j
    exact ⟨A,hA, fun {_ _ _ _ _} h hv _ f k t => by
      rw [pow_zero, one_mul]
      exact ha h hv f k t⟩
  | succ p ih =>
    obtain ⟨A,hA,ha⟩ := ih q a b j
    obtain ⟨F,hF,hf⟩ := ih q a (b+1) (j+1)
    obtain ⟨C,hC,hc⟩ := ih (q+1) (a+1) (b-1) j
    refine ⟨16 * (|b| * A + F + 2*Real.pi*C*2), by positivity, ?_⟩
    intro S U Z L v h hv hv' f k t
    have h' := h.with_row (fun m => (v m:ℂ)) (by norm_num : (0:ℝ) < 2) fun m hm => by
      rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hv m hm))]
      exact hv' m hm
    have hC' := hc h' hv hv' f k t
    rw [pow_succ, ← mul_assoc] at hC'
    refine scalar_dw_bound (by positivity) (ha h hv hv' f k t) (hf h hv hv' f k t) hC' ?_
    rw [← momentSum_dw, pow_succ, mul_right_comm (|k|^p) |k|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (tau_lower _ _) (by positivity)

end WattLocal
end

-- MomentBox
section
open Finset Filter
noncomputable section
namespace WattLocal

def decayDen (x : ℝ) := 1 + |x|^8

lemma decayDen_ge (x : ℝ) : 1 ≤ decayDen x := le_add_of_nonneg_right (by positivity)
lemma decayDen_pos (x : ℝ) : 0 < decayDen x := zero_lt_one.trans_le (decayDen_ge x)

def waveCost (k : ℤ) : ℝ := (1 + |(k:ℝ)|)^4 / decayDen k

lemma waveCost_nonneg (k : ℤ) : 0 ≤ waveCost k := by
  unfold waveCost decayDen
  positivity

lemma summable_waveCost : Summable waveCost := by
  have h : Summable (fun k : ℤ => 16 * (1 / (k:ℝ)^4)) :=
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < 4)).mul_left 16
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [Set.finite_singleton (0:ℤ) |>.compl_mem_cofinite] with k hk
  have hn : k ≠ 0 := hk
  have ha : 1 ≤ |(k:ℝ)| := by exact_mod_cast (Int.one_le_abs hn)
  have hp := zero_lt_one.trans_le ha
  rw [Real.norm_of_nonneg (waveCost_nonneg k), waveCost, ← (show Even (4:ℕ) by decide).pow_abs (k:ℝ)]
  refine (div_le_iff₀ (decayDen_pos _)).mpr ?_
  calc
    _ ≤ (2 * |(k:ℝ)|)^4 := by gcongr; linarith
    _ = 16 * (1/|(k:ℝ)|^4) * |(k:ℝ)|^8 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem momentSum_box {B : ℕ → ℝ} (hp : ∀ j, 0 < B j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Finset ℕ} {Z : ℕ → ℕ → ℂ} {L : ℝ} {v : ℕ → ℝ},
      RectBound S U Z L → (∀ m ∈ S, 1 ≤ v m) → (∀ m ∈ S, v m ≤ 2) →
      ∀ (f : ℕ → Amplitude B) (k : ℤ) (t : ℝ),
        decayDen k * decayDen t *
          ‖∑ m ∈ S, ∑ n ∈ U, Z m n * logCoeff ((f n).slice (t*v m)) k‖ ≤ C * L := by
  obtain ⟨A,hA,ha⟩ := momentSum_decay hp 0 0 0 0 0
  obtain ⟨D,hD,hd⟩ := momentSum_decay hp 0 8 0 0 0
  obtain ⟨F,hF,hf⟩ := momentSum_decay hp 8 0 0 0 0
  obtain ⟨G,hG,hg⟩ := momentSum_decay hp 8 8 0 0 0
  refine ⟨A+D+F+G, by positivity, ?_⟩
  intro S U Z L v h hv hv' f k t
  have hh := add_le_add (add_le_add (add_le_add (ha h hv hv' f k t)
    (hd h hv hv' f k t)) (hf h hv hv' f k t)) (hg h hv hv' f k t)
  simp only [Amplitude.logCoeff_slice]
  simp only [momentSum, pow_zero, one_mul, mul_one] at hh
  unfold decayDen
  convert hh using 1 <;> ring

lemma summable_logCoeff_slice {B : ℕ → ℝ} (hp : ∀ j, 0 < B j) (f : Amplitude B) (t : ℝ) :
    Summable (logCoeff (f.slice t)) := by
  obtain ⟨C,hC,hc⟩ := momentSum_box hp
  have h : RectBound {0} {0} (fun _ _ => 1) 1 := by
    intro c d hc hd
    simp only [sum_singleton, one_mul, norm_mul]
    exact mul_le_one₀ (hc _ (mem_singleton_self _)) (norm_nonneg _) (hd _ (mem_singleton_self _))
  apply Summable.of_norm_bounded (summable_waveCost.mul_left C)
  intro k
  have he := hc (v := fun _ => 1) h (by simp) (by simp) (fun _ => f) k t
  simp only [sum_singleton, one_mul, mul_one] at he
  rw [waveCost, ← mul_div_assoc, le_div_iff₀ (decayDen_pos _), mul_comm _ (decayDen k)]
  have ht := decayDen_ge t
  have hk := decayDen_pos k
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hk.le ht)
    (norm_nonneg _)).trans (he.trans (le_mul_of_one_le_right hC.le
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))))

end WattLocal
end
end

-- SliceWave
section
open MeasureTheory Set
namespace WattLocal
variable {B : ℕ → ℝ}

theorem Amplitude.slice_continuous (f : Amplitude B) (t : ℝ) : Continuous (f.slice t) := by
  let F (v y : ℝ) := phaseE (t * Real.exp (-v)) y * f.F 0 0 y (Real.exp v)
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F phaseE
    exact Continuous.mul (by fun_prop) ((f.cont 0 0).comp
      (show Continuous (fun p : ℝ × ℝ => (p.2, Real.exp p.1)) by fun_prop))
  have he : f.slice t = fun v => ∫ y in (-4:ℝ)..4, F v y := by
    funext v
    rw [slice, fourier_phase, intervalIntegral.integral_of_le (by norm_num)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hz : f.F 0 0 y (Real.exp v) = 0 := by
      by_contra hn
      have h := (f.supp _ _ _ _ hn).1
      exact hy ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [F, hz]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _

theorem Amplitude.slice_hasSum (f : Amplitude B) (hp : ∀ j, 0 < B j)
    (t : ℝ) {a b : ℝ} (hab : |a+b| ≤ 2) (v : ℝ) :
    HasSum (fun k : ℤ => logCoeff (f.slice t) k * logPhase k a * logPhase k b *
      traceWave k (a+b-v)) (f.slice t v) :=
  wave_series (f.slice_continuous t) (f.slice_zero t) (summable_logCoeff_slice hp f t) hab v

end WattLocal
end

-- WaveEstimate
section
open Finset
namespace WattLocal

theorem wave_estimate {B : ℕ → ℝ} (hp : ∀ j, 0 < B j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Finset ℕ} {Z : ℤ → ℕ → ℕ → ℂ}
      {L : ℝ} {v : ℕ → ℝ} {t : ℝ} {f : ℕ → Amplitude B} {T : ℂ},
      (∀ k : ℤ, RectBound S U (Z k) (L * (1 + |(k:ℝ)|)^4)) →
      (∀ m ∈ S, 1 ≤ v m) → (∀ m ∈ S, v m ≤ 2) →
      HasSum (fun k : ℤ => ∑ m ∈ S, ∑ n ∈ U, Z k m n * logCoeff ((f n).slice (t*v m)) k) T →
      decayDen t * ‖T‖ ≤ C * L := by
  obtain ⟨C,hC,hc⟩ := momentSum_box hp
  let A := ∑' k : ℤ, waveCost k
  have hA : 0 < A := summable_waveCost.tsum_pos waveCost_nonneg 0 (by norm_num [waveCost,decayDen])
  refine ⟨C*A, by positivity, ?_⟩
  intro S U Z L v t f T h hv hv' hs
  have hsum := summable_waveCost.hasSum.mul_left (C * L / decayDen t)
  have hk (k : ℤ) :
      ‖∑ m ∈ S, ∑ n ∈ U, Z k m n * logCoeff ((f n).slice (t*v m)) k‖ ≤
      C * L / decayDen t * waveCost k := by
    have ht := decayDen_pos t
    have hkk := decayDen_pos k
    apply (le_div_iff₀' (mul_pos hkk ht)).mpr (hc (h k) hv hv' f k t) |>.trans_eq
    rw [waveCost]
    field_simp <;> ring
  apply (mul_le_mul_of_nonneg_left (hs.norm_le_of_bounded hsum hk) (decayDen_pos _).le).trans_eq
  change decayDen t * (C*L / decayDen t * A) = _
  have := decayDen_pos t
  field_simp <;> ring

end WattLocal
end

-- RectTrace
section
open Finset
open scoped ComplexConjugate
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace WattLocal

lemma Dyad.card_le {M : ℕ} {S : Finset ℕ} (h : Dyad M S) : S.card ≤ M := by
  have hi : S ⊆ Finset.Ico M (2*M) := fun m hm => mem_Ico.mpr (h.2 m hm)
  exact (card_le_card hi).trans (by rw [Nat.card_Ico]; omega)

lemma Dyad.energy_one {M : ℕ} {S : Finset ℕ} (h : Dyad M S) (Q : ℕ)
    (a : ℕ → ℂ) (ha : ∀ m ∈ S, ‖a m‖ ≤ 1) :
    bandEnergy Q M S a ≤ (1 + (M:ℝ)/Q) * M := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _ ∈ S, (1:ℝ) := Finset.sum_le_sum fun m hm =>
      pow_le_one₀ (norm_nonneg _) (ha m hm)
    _ = S.card := by simp
    _ ≤ _ := by exact_mod_cast h.card_le

lemma bandEnergy_le {a d : ℕ → ℂ} {S : Finset ℕ} (Q N : ℕ)
    (h : ∀ n ∈ S, ‖d n‖ ≤ ‖a n‖) : bandEnergy Q N S d ≤ bandEnergy Q N S a :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) 2) (by positivity)

def traceScale (Q M N : ℕ) (U : Finset ℕ) (a : ℕ → ℂ) (X : ℝ) : ℝ :=
  (1 + |Real.log X|) * (1+X)^4 * Real.sqrt ((1 + (M:ℝ)/Q) * M) *
    Real.sqrt (bandEnergy Q N U a)

def traceMatrix (r s : ℕ) (ε : ℤ) (X : ℝ) (α β : ℕ → ℝ)
    (a : ℕ → ℂ) (k : ℤ) (m n : ℕ) : ℂ :=
  logPhase k (α m) * logPhase k (β n) * a n *
    geom r s ε (fun w => traceWave k (Real.log (w / X))) m n

theorem rect_trace {K : ℝ} (hK : 0 < K) (h : FlatTrace K) :
    ∃ F : ℝ, 0 < F ∧ ∀ {r s : ℕ} {ε : ℤ}, 0 < r → 0 < s → r.Coprime s → |ε| = 1 →
    ∀ {X : ℝ}, 0 < X → ∀ {M N : ℕ} {S U : Finset ℕ}, Dyad M S → Dyad N U →
    ∀ (α β : ℕ → ℝ) (a : ℕ → ℂ) (k : ℤ),
      RectBound S U (traceMatrix r s ε X α β a k)
        (F * traceScale (r*s) M N U a X * (1 + |(k:ℝ)|)^4) := by
  obtain ⟨A,hA,ha⟩ := traceWave_derivatives
  refine ⟨K*A, by positivity, ?_⟩
  intro r s ε hr hs hcp he X hx M N S U hS hU α β a k c d hc hd
  let c' (m : ℕ) := conj (logPhase k (α m) * c m)
  let d' (n : ℕ) := logPhase k (β n) * a n * d n
  have hc' (m) (hm : m ∈ S) : ‖c' m‖ ≤ 1 := by
    simpa only [c', Complex.norm_conj, norm_mul, norm_logPhase, one_mul] using hc m hm
  have hd' (n) (hn : n ∈ U) : ‖d' n‖ ≤ ‖a n‖ := by
    simp only [d', norm_mul, norm_logPhase, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hd n hn)
  have hh := h hr hs hcp he hx (by positivity : 0 ≤ A*(1+|(k:ℝ)|)^4)
    (traceWave_smooth k) (traceWave_support k) (ha k) hS hU c' d'
  refine le_trans (le_of_eq (congrArg norm ?_)) (hh.trans ?_)
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [c', d', starRingEnd_self_apply, traceMatrix]
    ring
  calc
    _ ≤ K * (A*(1+|(k:ℝ)|)^4) * (1+|Real.log X|) * (1+X)^4 *
        Real.sqrt ((1+(M:ℝ)/(r*s:ℕ)) * M) * Real.sqrt (bandEnergy (r*s) N U a) := by
      gcongr
      · exact hS.energy_one _ c' hc'
      · exact bandEnergy_le _ _ hd'
    _ = _ := by unfold traceScale; ring

end WattLocal
end
end

-- GeoScale
section
open Finset
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace WattLocal

def geoX (r s : ℕ) (C : ℝ) (M N : ℕ) : ℝ :=
  4*Real.pi*Real.sqrt ((M:ℝ)*N) / (s*C*Real.sqrt r)

def slope (M m : ℕ) : ℝ := Real.log ((m:ℝ)/M) / 2

lemma geoX_pos {r s M N : ℕ} {C : ℝ} (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hM : 0 < M) (hN : 0 < N) : 0 < geoX r s C M N := by unfold geoX; positivity

lemma slope_range {M : ℕ} {S : Finset ℕ} (h : Dyad M S) (m : ℕ) (hm : m ∈ S) :
    0 ≤ slope M m ∧ slope M m ≤ 1/2 := by
  obtain ⟨h₁,h₂⟩ := log_ratio_dyad (show (0:ℝ) < M by exact_mod_cast h.1)
    (show (M:ℝ) ≤ m by exact_mod_cast (h.2 m hm).1)
    (by exact_mod_cast (h.2 m hm).2.le)
  unfold slope
  constructor <;> linarith

lemma slope_pair {M N : ℕ} {S U : Finset ℕ} (hS : Dyad M S) (hU : Dyad N U)
    {m n : ℕ} (hm : m ∈ S) (hn : n ∈ U) : |slope M m + slope N n| ≤ 2 := by
  obtain ⟨hm₁,hm₂⟩ := slope_range hS m hm
  obtain ⟨hn₁,hn₂⟩ := slope_range hU n hn
  rw [abs_le]
  constructor <;> linarith

lemma geo_log {r s m n M N c : ℕ} {C : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hC : 0 < C) (hm : 0 < m) (hn : 0 < n) (hM : 0 < M) (hN : 0 < N) :
    Real.log (geoX r s c m n / geoX r s C M N) =
      slope M m + slope N n - Real.log (c/C) := by
  unfold geoX slope
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

def geoFactor (r s c : ℕ) (ε : ℤ) (m n : ℕ) :=
  geomTerm r s c ε (fun _ => 1) m n

theorem geomTerm_eq (r s c : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) :
    geomTerm r s c ε Φ m n = geoFactor r s c ε m n * Φ (geoX r s c m n) := by
  unfold geoFactor geomTerm geoX
  split
  · simp only [Nat.cast_mul, one_mul]
    ring
  · simp

lemma geoFactor_zero (r s : ℕ) (ε : ℤ) (m n : ℕ) :
    geoFactor r s 0 ε m n = 0 := by simp [geoFactor,geomTerm]

end WattLocal
end
end

-- GeoWave
section
open Finset MeasureTheory
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped FourierTransform
noncomputable section
namespace WattLocal

variable {B : ℕ → ℝ}

def cRange (C : ℝ) := Finset.Icc 1 ⌊3*C⌋₊
def cWide (C : ℝ) := Finset.Icc 1 ⌊Real.exp 8 * C⌋₊

lemma cRange_sub {C : ℝ} (hC : 0 < C) : cRange C ⊆ cWide C := by
  apply Finset.Icc_subset_Icc le_rfl
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 8]) hC.le)

lemma slice_off {C : ℝ} {c : ℕ} (hC : 0 < C) (hc : 0 < c) (h : c ∉ cRange C)
    (f : Amplitude B) (t : ℝ) : f.slice t (Real.log (c/C)) = 0 := by
  have hbig : ⌊3*C⌋₊ < c := lt_of_not_ge fun h' => h (mem_Icc.mpr ⟨hc,h'⟩)
  have hbig' : (5:ℝ)/2 < c/C :=
    (show (5:ℝ)/2 < 3 by norm_num).trans ((lt_div_iff₀ hC).mpr (Nat.lt_of_floor_lt hbig))
  have hz : (fun y => f.F 0 0 y (Real.exp (Real.log (c/C)))) = 0 := by
    funext y
    rw [Real.exp_log (by positivity)]
    exact not_ne_iff.mp fun hn => hbig'.not_ge (f.supp _ _ _ _ hn).2.2
  rw [Amplitude.slice, hz, fourier_phase]
  simp

lemma traceWave_off {c : ℕ} {C a b : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hab : |a+b| ≤ 2) (h : c ∉ cWide C) (k : ℤ) :
    traceWave k (a+b-Real.log (c/C)) = 0 := by
  have hbig : ⌊Real.exp 8*C⌋₊ < c := lt_of_not_ge fun h' => h (mem_Icc.mpr ⟨hc,h'⟩)
  have hb : 8 < Real.log (c/C) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr ((lt_div_iff₀ hC).mpr (Nat.lt_of_floor_lt hbig))
  have hh : 5 ≤ |a+b-Real.log (c/C)| := by
    linarith [(abs_le.mp hab).2, neg_le_abs (a+b-Real.log (c/C))]
  simp [traceWave, window_zero hh]

lemma trace_geom_sum {r s m n M N : ℕ} {C : ℝ} (ε : ℤ) (hr : 0 < r) (hs : 0 < s)
    (hC : 0 < C) (hm : 0 < m) (hn : 0 < n) (hM : 0 < M) (hN : 0 < N)
    (hab : |slope M m + slope N n| ≤ 2) (k : ℤ) :
    geom r s ε (fun w => traceWave k (Real.log (w / geoX r s C M N))) m n =
    ∑ c ∈ cWide C, geoFactor r s c ε m n *
      traceWave k (slope M m + slope N n - Real.log (c/C)) := by
  have he (c : ℕ) : geomTerm r s c ε
      (fun w => traceWave k (Real.log (w / geoX r s C M N))) m n =
      geoFactor r s c ε m n * traceWave k (slope M m + slope N n - Real.log (c/C)) := by
    rw [geomTerm_eq]
    rcases Nat.eq_zero_or_pos c with h|h
    · rw [h,geoFactor_zero,zero_mul,zero_mul]
    · rw [geo_log hr hs h hC hm hn hM hN]
  simp only [geom, he]
  refine tsum_eq_sum fun c hc => ?_
  rcases Nat.eq_zero_or_pos c with h|h
  · rw [h, geoFactor_zero, zero_mul]
  · rw [traceWave_off hC h hab hc k, mul_zero]

def geomPacket (r s : ℕ) (C : ℝ) (ε : ℤ) (m n : ℕ) (f : Amplitude B) (t : ℝ) :=
  ∑ c ∈ cRange C, geoFactor r s c ε m n * f.slice t (Real.log (c/C))

theorem geomPacket_hasSum (hp : ∀ j, 0 < B j) {r s m n M N : ℕ} {C : ℝ} (ε : ℤ)
    (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (hN : 0 < N) (hab : |slope M m + slope N n| ≤ 2)
    (f : Amplitude B) (t : ℝ) (a : ℕ → ℂ) :
    HasSum (fun k : ℤ => traceMatrix r s ε (geoX r s C M N) (slope M) (slope N) a k m n *
        logCoeff (f.slice t) k) (a n * geomPacket r s C ε m n f t) := by
  have he : geomPacket r s C ε m n f t =
      ∑ c ∈ cWide C, geoFactor r s c ε m n * f.slice t (Real.log (c/C)) := by
    apply Finset.sum_subset (cRange_sub hC)
    intro c hc hh
    rw [slice_off hC (mem_Icc.mp hc).1 hh, mul_zero]
  rw [he]
  have h := hasSum_sum (s := cWide C) fun c _ =>
    (f.slice_hasSum hp t hab (Real.log (c/C))).mul_left (geoFactor r s c ε m n)
  refine (h.mul_left (a n)).congr_fun fun k => ?_
  rw [traceMatrix, trace_geom_sum ε hr hs hC hm hn hM hN hab]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  ring

end WattLocal
end
end

-- GeoBand
section
open Finset
noncomputable section
namespace WattLocal

def BandBound (B : ℕ → ℝ) (F : ℝ) : Prop :=
  ∀ {r s : ℕ} {ε : ℤ}, 0 < r → 0 < s → r.Coprime s → |ε| = 1 →
    ∀ {C : ℝ}, 0 < C → ∀ {M N : ℕ} {S U : Finset ℕ}, Dyad M S → Dyad N U →
    ∀ (a : ℕ → ℂ) (f : ℕ → Amplitude B) (t : ℝ),
      decayDen t * ‖∑ m ∈ S, ∑ n ∈ U, a n *
        geomPacket r s C ε m n (f n) (t * (m/M))‖ ≤
      F * traceScale (r*s) M N U a (geoX r s C M N)

theorem packet_sieve {B : ℕ → ℝ} (hp : ∀ i, 0 < B i) {K : ℝ}
    (hK : 0 < K) (h : FlatTrace K) : ∃ F : ℝ, 0 < F ∧ BandBound B F := by
  obtain ⟨A,hA,ha⟩ := rect_trace hK h
  obtain ⟨D,hD,hd⟩ := wave_estimate hp
  refine ⟨D*A, by positivity, ?_⟩
  intro r s ε hr hs hrs he C hc M N S U hS hU a f t
  have hX := geoX_pos hr hs hc hS.1 hU.1
  have hv (m) (hm : m ∈ S) : (1:ℝ) ≤ m/M :=
    (one_le_div (by exact_mod_cast hS.1 : 0 < (M:ℝ))).mpr (by exact_mod_cast (hS.2 m hm).1)
  have hv' (m) (hm : m ∈ S) : (m:ℝ)/M ≤ 2 :=
    (div_le_iff₀ (by exact_mod_cast hS.1 : 0 < (M:ℝ))).mpr (by exact_mod_cast (hS.2 m hm).2.le)
  rw [mul_assoc D A]
  refine hd (v := fun m => (m:ℝ)/M) (f := f) (ha hr hs hrs he hX hS hU (slope M) (slope N) a)
      hv hv' ?_
  exact hasSum_sum (s := S) fun m hm => hasSum_sum (s := U) fun n hn =>
    geomPacket_hasSum hp ε hr hs hc (hS.pos m hm) (hU.pos n hn) hS.1 hU.1
      (slope_pair hS hU hm hn) (f n) (t * ((m:ℝ)/M)) a

end WattLocal
end
end
