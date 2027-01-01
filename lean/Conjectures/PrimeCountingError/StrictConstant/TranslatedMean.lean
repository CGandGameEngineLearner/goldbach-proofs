import Mathlib
import Conjectures.PrimeCountingError.StrictConstant.Bilinear

-- Prime-counting error project. Strict coefficient bound under RH.

-- PrimeError.RectangleTotal
section
noncomputable section

open Finset Filter StrictPCE.Sieve

open scoped Classical Topology

namespace StrictPCE.Coefficient.Rectangle

theorem expense_linear {c : ℝ} (hc : 0 ≤ c) (Q : ℕ) :
    expense (fun q _ => c*q) Q ≤ c * (Q:ℝ)^3 := by
  have he (q : ℕ) (hq : q ∈ Icc 2 Q) :
      (∑ _ ∈ primitives q, c*q) ≤ (Q:ℝ)*(c*Q) := by
    obtain ⟨hp,hq⟩ := mem_Icc.mp hq
    have hq' : 0 < q := by omega
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul (Nat.cast_le.mpr ((card_primitives_le hq').trans hq))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) hc) (by positivity) (by positivity)
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul]
  have hh : (Icc 2 Q).card ≤ Q := by rw [Nat.card_Icc]; omega
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
    (show 0 ≤ (Q:ℝ)*(c*Q) by positivity)).trans_eq
  ring

def targetCost (C K T : ℝ) (D Q : ℕ) :=
  overhead C K T * (T*D) * Real.sqrt (Q/sieveGain T)

theorem short_expense {C K T : ℝ} {D Q : ℕ}
    (hc : 0 ≤ C) (hk : 0 ≤ K) (ht : 1 < T) (hQ : 0 < Q) (hq : (Q:ℝ) ≤ sieveGain T) :
    expense (fun q _ => (2*T*D/T^(1/60:ℝ)) * (Real.log (2*T*Real.sqrt T) * (3*C*q))) Q ≤
      targetCost C K T D Q := by
  have ht' := zero_lt_one.trans ht
  have hh := height_one ht.le
  have hh' := zero_lt_one.trans_le hh
  have hlog : 0 ≤ Real.log (2*T*Real.sqrt T) := by
    rw [mul_assoc]
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) hh)
  have hu : Real.log (2*T*Real.sqrt T) ≤ heightLog T := by
    rw [mul_assoc]
    exact (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2^17) hh'.le)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hv := sieveGain_one ht.le
  have hv' := zero_lt_one.trans_le hv
  have hq' : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hw : 1/sieveGain T ≤ Real.sqrt (Q/sieveGain T) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ 1/sieveGain T) ((one_div_le_one_div_of_le zero_lt_one hv).trans_eq
      (by norm_num))).trans (div_le_div_of_nonneg_right hq' hv'.le)
  let b := (2*T*D/T^(1/60:ℝ)) * (Real.log (2*T*Real.sqrt T) * (3*C))
  have hb : 0 ≤ b := by unfold b; positivity
  have he : (fun q : ℕ => fun _ : DirichletCharacter ℂ q =>
      (2*T*D/T^(1/60:ℝ)) * (Real.log (2*T*Real.sqrt T) * (3*C*q))) =
      fun q : ℕ => fun _ : DirichletCharacter ℂ q => b*q := by
    funext q χ
    unfold b
    ring
  rw [he]
  apply (expense_linear hb Q).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) hq 3) hb).trans
  calc
    _ = (6*C*Real.log (2*T*Real.sqrt T)) * (T*D) * (1/sieveGain T) := by
      unfold b
      rw [← sieveGain_four ht']
      field_simp
      ring
    _ ≤ _ := by
      have hm : 6*C*Real.log (2*T*Real.sqrt T) ≤ overhead C K T :=
        (mul_le_mul_of_nonneg_left hu (by positivity)).trans
          (le_add_of_nonneg_left (rowPrice_nonneg hk hh _))
      exact mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity)) hw (by positivity)
        (mul_nonneg (overhead_nonneg hk hc ht.le) (by positivity))

theorem uniform_expense {g : ℝ → ℝ} {σ C K T : ℝ} {D Q ℓ : ℕ}
    (hg : Controlled g C) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1)
    (he : Envelope g (32*2^17) K) (h : SieveReady σ T)
    (hD : 0 < D) (hQ : 1 < Q) (hℓ : 0 < ℓ) (hc : Compatible T D Q ℓ) :
    ∃ F : Characters, expense F Q ≤ targetCost C K T D Q ∧ (∀ q χ, 0 ≤ F q χ) ∧
      ∀ q ∈ qBlock Q, ∀ χ ∈ primitives q, ∀ d ∈ dBlock T D,
        ‖divisorRow g T d ℓ χ‖ ≤ F q χ := by
  have ht : 1 < T := by linarith only [h.ht]
  have ht' := zero_lt_one.trans ht
  have hQ' := Nat.lt_trans Nat.zero_lt_one hQ
  have hv := sieveGain_one ht.le
  obtain ⟨hD',hr,hz,hl⟩ := scale_conditions h hQ' hℓ hc
  have h₀ := hg.nonneg
  have h₁ := he.nonneg
  rcases le_total (Q:ℝ) (sieveGain T) with hq|hq
  · refine ⟨_,short_expense (D := D) h₀ h₁ ht hQ' hq,?_,?_⟩
    · intro q χ
      have hh := height_one ht.le
      have hlog : 0 ≤ Real.log (2*T*Real.sqrt T) := by
        rw [mul_assoc]
        exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) hh)
      positivity
    · intro q hq' χ hχ d hd
      have hw : ∀ x, 1 < x → g x = 0 :=
        fun x hx => Classical.byContradiction fun hh => hx.not_ge (hs x hh).2
      exact divisorRow_small_bound hg hw ht (mem_Icc.mp (mem_filter.mp hq').1).1 hχ hD hD'
        (mem_filter.mp hd).1 (mem_filter.mp hd).2.2 hℓ
  · obtain ⟨F,hF,hF',hF''⟩ := row_envelope he hs ht.le hD hD' hℓ hQ hv hq hr hz hl (depth_gt T)
    refine ⟨F,hF.trans ?_,hF',fun q _ χ _ d hd =>
      hF'' q χ d (mem_filter.mp hd).1 (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2⟩
    have hr' : T*D/ℓ ≤ T*D := div_le_self (by positivity) (by exact_mod_cast hℓ)
    have hr'' : T*D/ℓ ≤ lengthLimit T := hr'.trans (mul_le_mul_of_nonneg_left hD' ht'.le)
    have h₂ := zero_le_one.trans (heightLog_one ht.le)
    have h₃ : rowPrice K (sieveDepth T) (T*D/ℓ) ≤ overhead C K T :=
      (rowPrice_mono h₁ hr hr'' _).trans (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h₃ hr' (zero_le_one.trans hr) (overhead_nonneg h₁ h₀ ht.le))
      (Real.sqrt_nonneg _)

def blockBudget (C K T : ℝ) :=
  4*(heightLog T)^4 * overhead C K T * T / Real.sqrt (sieveGain T)

theorem blockBudget_nonneg {C K T : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K) (ht : 1 ≤ T) :
    0 ≤ blockBudget C K T := by
  have hh := overhead_nonneg hk hc ht
  unfold blockBudget
  positivity

theorem block_bound {g : ℝ → ℝ} {σ C K T : ℝ} {D Q ℓ : ℕ}
    (hg : Controlled g C) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1)
    (he : Envelope g (32*2^17) K) (h : SieveReady σ T)
    (hD : 0 < D) (hQ : 1 < Q) (hℓ : 0 < ℓ) :
    blockCost g T D Q ℓ ≤ blockBudget C K T / ℓ := by
  have ht : 1 ≤ T := by linarith only [h.ht]
  have ht' := zero_lt_one.trans_le ht
  have hQ' := Nat.lt_trans Nat.zero_lt_one hQ
  have hv := zero_lt_one.trans_le (sieveGain_one ht)
  have ho := overhead_nonneg he.nonneg hg.nonneg ht
  by_cases hc : Compatible T D Q ℓ
  case neg =>
    rw [blockCost_zero hc g]
    exact div_nonneg (blockBudget_nonneg hg.nonneg he.nonneg ht) (Nat.cast_nonneg _)
  obtain ⟨F,hF,h₀,h₁⟩ := uniform_expense hg hs he h hD hQ hℓ hc
  apply (envelope_transfer hD hQ' hℓ h₀ h₁).trans
  have hm := logD_le ht hD (scale_conditions h hQ' hℓ hc).d_upper
  apply (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (logD_pos hD).le hm 4)
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) hF (expense_nonneg h₀ _)
      (by positivity)).trans_eq
  rw [targetCost,blockBudget,Real.sqrt_div (Nat.cast_nonneg Q)]
  field_simp

theorem harmonic_block {g : ℝ → ℝ} {σ C K T : ℝ} {D Q : ℕ}
    (hg : Controlled g C) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1)
    (he : Envelope g (32*2^17) K) (h : SieveReady σ T) (hD : 0 < D) (hQ : 1 < Q) :
    (∑ ℓ ∈ Ioc 0 (2*D), blockCost g T D Q ℓ) ≤ blockBudget C K T * heightLog T := by
  have ht : 1 ≤ T := by linarith only [h.ht]
  have hb := blockBudget_nonneg hg.nonneg he.nonneg ht
  by_cases hd : (D:ℝ) ≤ Real.sqrt T
  · have h₁ (ℓ : ℕ) (hℓ : ℓ ∈ Ioc 0 (2*D)) :
        blockCost g T D Q ℓ ≤ blockBudget C K T * (1/(ℓ:ℝ)) := by
      rw [← mul_div_assoc,mul_one]
      exact block_bound hg hs he h hD hQ (mem_Ioc.mp hℓ).1
    apply (sum_le_sum h₁).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hb
    apply le_trans _ (logD_le ht hD hd)
    simpa only [harmonicMoment,pow_zero,pow_one,Nat.cast_mul,Nat.cast_ofNat,logD]
      using harmonicMoment_bound (2*D) 0
  · have h₁ (ℓ : ℕ) (_ : ℓ ∈ Ioc 0 (2*D)) : blockCost g T D Q ℓ = 0 := by
      apply blockCost_zero
      rintro ⟨q,hq,d,hd',hqd⟩
      obtain ⟨hd',h₁,-⟩ := mem_filter.mp hd'
      apply hd
      exact (Nat.le_floor_iff (Real.sqrt_nonneg T)).mp
        (h₁.trans (mem_Icc.mp (mem_filter.mp hd').1).2)
    rw [sum_eq_zero h₁]
    exact mul_nonneg hb (zero_le_one.trans (heightLog_one ht))

def logarithmicLoss (C K T : ℝ) :=
  (sieveDepth T:ℝ)^2 * (4*(heightLog T)^4 * overhead C K T * heightLog T)

theorem total_envelope {g : ℝ → ℝ} {σ C K T : ℝ}
    (hg : Controlled g C) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1)
    (he : Envelope g (32*2^17) K) (h : SieveReady σ T) :
    conductorEnvelope g T ≤ T * (logarithmicLoss C K T / Real.sqrt (sieveGain T)) := by
  have ht : 1 ≤ T := by linarith only [h.ht]
  apply (dyadic_cover (top_lt_depth ht) g).trans
  have hh (i : ℕ) (_ : i ∈ range (sieveDepth T)) (j : ℕ) (_ : j ∈ range (sieveDepth T)) :
      (∑ ℓ ∈ Ioc 0 (2*2^i), blockCost g T (2^i) (2^(j+1)) ℓ) ≤
        blockBudget C K T * heightLog T :=
    harmonic_block hg hs he h (by positivity) (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _))
  apply (sum_le_sum fun i hi => sum_le_sum (hh i hi)).trans
  simp only [sum_const,nsmul_eq_mul,card_range]
  unfold logarithmicLoss blockBudget
  exact le_of_eq (by ring)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleArithmetic
section
noncomputable section

open Finset Filter StrictPCE.Sieve

open scoped Classical Topology

namespace StrictPCE.Coefficient.Rectangle

def Subpower (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun T => f T / T^ε) atTop (𝓝 0)

namespace Subpower

variable {f g : ℝ → ℝ}

theorem const (c : ℝ) : Subpower (fun _ => c) :=
  fun _ he => tendsto_const_nhds.div_atTop (tendsto_rpow_atTop he)

theorem log : Subpower Real.log :=
  fun _ he => (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero

theorem add (hf : Subpower f) (hg : Subpower g) : Subpower (fun T => f T + g T) := by
  intro ε he
  simpa only [add_div,add_zero] using (hf ε he).add (hg ε he)

theorem mul (hf : Subpower f) (hg : Subpower g) : Subpower (fun T => f T * g T) := by
  intro ε he
  have h := (hf (ε/2) (half_pos he)).mul (hg (ε/2) (half_pos he))
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [div_mul_div_comm,← Real.rpow_add ht,add_halves]

theorem pow (hf : Subpower f) (k : ℕ) : Subpower (fun T => f T ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem congr (hf : Subpower f) (h : ∀ᶠ T in atTop, f T = g T) : Subpower g := by
  intro ε he
  exact (hf ε he).congr' (h.mono fun _ hT => by rw [hT])

theorem dominated (hg : Subpower g) (h : ∀ᶠ T in atTop, 0 ≤ f T ∧ f T ≤ g T) :
    Subpower f := by
  intro ε he
  apply squeeze_zero' _ _ (hg ε he)
  · filter_upwards [h,eventually_gt_atTop (0:ℝ)] with T hT ht
    exact div_nonneg hT.1 (by positivity)
  · filter_upwards [h,eventually_gt_atTop (0:ℝ)] with T hT ht
    exact div_le_div_of_nonneg_right hT.2 (by positivity)

theorem log_length : Subpower (fun T => Real.log (lengthLimit T)) := by
  apply (log.add (log.mul (const (1/2)))).congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [lengthLimit,Real.log_mul ht.ne' (Real.sqrt_pos.mpr ht).ne',Real.log_sqrt ht.le]
  ring

theorem log_height : Subpower heightLog := by
  apply ((const 1).add ((const (Real.log (2^17))).add log_length)).congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  have hh : 0 < lengthLimit T := by unfold lengthLimit; positivity
  rw [heightLog,Real.log_mul (by norm_num) hh.ne']

theorem depth : Subpower (fun T => (sieveDepth T:ℝ)) := by
  apply ((log_length.mul (const (Real.log 2)⁻¹)).add (const 1)).dominated
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  have h₁ := height_one ht
  have h₂ : 0 < hbLength T := Nat.floor_pos.mpr h₁
  have h₃ := Nat.pow_log_le_self 2 h₂.ne'
  have h₄ : (2:ℝ)^(Nat.log 2 (hbLength T)) ≤ lengthLimit T :=
    (show (2:ℝ)^(Nat.log 2 (hbLength T)) ≤ hbLength T by exact_mod_cast h₃).trans
      (Nat.floor_le (zero_le_one.trans h₁))
  have h₅ := Real.log_le_log (by positivity) h₄
  rw [Real.log_pow] at h₅
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [sieveDepth,Nat.cast_add,Nat.cast_one,← div_eq_mul_inv]
  exact add_le_add_left ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h₅) _

end Subpower

theorem logarithmicLoss_subpower (C K : ℝ) : Subpower (logarithmicLoss C K) := by
  have hl := Subpower.log_height
  have hd := Subpower.depth
  have hA : Subpower (fun T => allowance 17 (1+Real.log (2^17*lengthLimit T)) (lengthLimit T)) :=
    (((Subpower.const 2).mul hl).pow 2).add
      (((hl.pow 17).pow 2).mul (hl.pow (2^(17*2):ℕ)))
  have hP : Subpower (fun T => rowPrice K (sieveDepth T) (lengthLimit T)) :=
    (((((Subpower.const (∑ j ∈ range 8, ‖hbCoefficient j‖)).mul (hd.pow 17)).mul
      (Subpower.const K)).mul (Subpower.const (1+8*Real.pi))).mul hA).mul (Subpower.const (2^17))
  have hO : Subpower (overhead C K) := hP.add ((Subpower.const (6*C)).mul hl)
  exact (hd.pow 2).mul ((((Subpower.const 4).mul (hl.pow 4)).mul hO).mul hl)

theorem logarithmicLoss_limit (C K : ℝ) :
    Tendsto (fun T => logarithmicLoss C K T / Real.sqrt (sieveGain T)) atTop (𝓝 0) := by
  apply (logarithmicLoss_subpower C K (1/480) (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [sieveGain,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le]
  norm_num

theorem envelope_nonneg (g : ℝ → ℝ) (T : ℝ) : 0 ≤ conductorEnvelope g T := by
  rw [conductorEnvelope_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (weight_nonneg _) (rowNorm_nonneg ..)

theorem arithmetic_limit {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1) :
    Tendsto (fun T => conductorEnvelope g T / T) atTop (𝓝 0) := by
  have hc : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g)
      (closure_minimal (fun x hx => hs x hx) isClosed_Icc)
  obtain ⟨C,hC⟩ := controlled_of_compact hg hc
  obtain ⟨K,hK⟩ := envelope_exists hg hc (32*2^17)
  apply squeeze_zero' _ _ (logarithmicLoss_limit C K)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
    exact div_nonneg (envelope_nonneg _ _) ht
  · filter_upwards [ready_eventually hσ] with T h
    have hp : 0 < T := by linarith only [h.ht]
    rw [div_le_iff₀ hp,mul_comm _ T]
    exact total_envelope hC hs hK h

theorem conductor_cancellation {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1) :
    ConductorCancellation g := by
  unfold ConductorCancellation
  apply squeeze_zero' _ _ (arithmetic_limit hσ hg hs)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    exact div_nonneg (envelope_nonneg _ _) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with T ht hl
    exact div_le_div_of_nonneg_left (envelope_nonneg _ _) ht
      (le_mul_of_one_le_right ht.le (one_le_pow₀ hl))

theorem centered_limit {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc σ 1) (hb : FitsCutoff g) :
    Tendsto (centeredMean g) atTop (𝓝 0) :=
  centeredMean_of_primitive hb (primitive_of_conductor (conductor_cancellation hσ hg hs))

theorem window_centered_limit {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (centeredMean (window σ)) atTop (𝓝 0) := by
  refine centered_limit hσ (window_smooth σ) ?_ (window_fits _)
  intro x hx
  have h := window_support hσ (subset_closure (show x ∈ Function.support (window σ) from hx))
  exact ⟨h.1,h.2.trans (sub_le_self _ hσ.le)⟩

theorem window_arithmetic : WindowArithmetic := by
  intro n ε hε
  have h := window_centered_limit (width_pos n)
  exact (h.eventually (lt_mem_nhds (neg_lt_zero.mpr hε))).mono fun _ hx => le_of_lt hx

end StrictPCE.Coefficient.Rectangle
end
end

-- integration.CurvedFirst
section
noncomputable section

open Real Filter MeasureTheory Set

open scoped Topology

open StrictPCE.Curved StrictPCE.Mellin

namespace StrictPCE.Coefficient.Rectangle

theorem actual_stationary (hRH : RiemannHypothesis) :
    WindowStationary xiOrdinate xiCount :=
  Window.window_stationary hRH (fun _ => Window.packet_estimate _)

def ShiftOnWindows : Prop :=
  ∀ n : ℕ, ∀ᵐ δ ∂volume.restrict (Ioo (0:ℝ) (1/6)),
    Tendsto (fun T => translate (xiCount T) (unitPhase xiOrdinate δ T)
      (smoothWeight xiOrdinate n T) (test xiOrdinate T)) atTop (𝓝 0)

theorem actual_first_input (hRH : RiemannHypothesis)
    (hu : ShiftOnWindows) : FirstInput := by
  apply (ae_all_iff.mpr hu).mono
  intro δ hδ ε hε
  obtain ⟨n,hn⟩ := (window_first_upper Poisson.xiCount_limit
    (actual_stationary hRH) window_arithmetic hε).exists
  filter_upwards [hn,(hδ n).eventually (gt_mem_nhds hε)] with T hm hv
  exact ⟨_,window_weights _ _ _ _,hm,by rw [zero_add]; exact le_of_lt hv⟩

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.ReflectedSum
section
noncomputable section

open Filter Real Finset

open scoped Topology

open StrictPCE.Curved StrictPCE.SmoothLift

namespace StrictPCE.Coefficient.Rectangle

def translatedGap (g : ℝ → ℝ) (γ : ℕ → ℝ) (n : ℕ) (T x : ℝ) (i : Pair) : ℂ :=
  twisted γ n (cutoff g γ T) (log (x * ratio i)) +
    ↑(√(x * ratio i)) * shiftedPrime g T (x * ratio i)

def TranslatedTwist (g : ℝ → ℝ) (γ : ℕ → ℝ) (N : ℝ → ℕ) (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i ∈ support T,
    ‖translatedGap g γ (N T) T (T^(2+δ)) i‖ ≤ C * T^(1/4:ℝ)

def aggregate (g : ℝ → ℝ) (γ : ℕ → ℝ) (n : ℕ) (T x : ℝ) : ℂ :=
  ∑ i ∈ support T, (coeff i:ℂ) * translatedGap g γ n T x i

variable {g : ℝ → ℝ} {γ : ℕ → ℝ} {N : ℝ → ℕ} {δ T : ℝ}

lemma new_freq (hT : 1 < T) (δ : ℝ) {i : Pair} (hi : i ∈ support T) :
    log (T^(2+δ) * ratio i) = freq i + (2+δ)*log T := by
  have ht := zero_lt_one.trans hT
  rw [log_mul (by positivity) (ratio_length hT hi).1.ne',Real.log_rpow ht, add_comm]
  rfl

theorem aggregate_eq (g : ℝ → ℝ) (γ : ℕ → ℝ) (n : ℕ) (hT : 1 < T) (δ : ℝ) :
    aggregate g γ n T (T^(2+δ)) =
      ↑(log T) * firstSum γ T n (cutoff g γ T) ((2+δ)*log T) +
        ↑(√(T^(2+δ))) * shiftedMain g T (T^(2+δ)) := by
  have ht := zero_lt_one.trans hT
  have hl := log_pos hT
  rw [aggregate,firstSum,shiftedMain,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hd,hk,_⟩ := support_coordinates hT hi
  have hC : (coeff i:ℂ) * (√(ratio i):ℂ) = ↑(principal i.1) := by
    rw [← Complex.ofReal_mul,ratio,coeff_ratio hd hk]
  have hn : (log T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  rw [translatedGap,new_freq hT δ hi,Real.sqrt_mul (by positivity),
    Complex.ofReal_mul,Complex.ofReal_div,← hC]
  dsimp only [ratio]
  field_simp

theorem aggregate_limit (hN : CountLimit N) (h : TranslatedTwist g γ N δ) :
    Tendsto (fun T => ‖aggregate g γ (N T) T (T^(2+δ))‖ / ((N T:ℝ) * log T))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := h
  let F (T : ℝ) (i : Pair) :=
    ‖(coeff i:ℂ) * translatedGap g γ (N T) T (T^(2+δ)) i‖
  have hf : Tendsto (fun T => normalizedSum T (N T) (F T)) atTop (𝓝 0) := by
    apply normalized_tendsto hC hN
    filter_upwards [h,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T ht hl
    intro i hi
    have he : |coeff i| ≤ (Real.log T)^2 + coeff i ^ 2 := by
      nlinarith only [(show 1 ≤ (Real.log T)^2 from one_le_pow₀ hl),sq_nonneg (|coeff i|-1),
        sq_abs (coeff i),sq_nonneg (coeff i)]
    dsimp only [F]
    rw [abs_of_nonneg (norm_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul (ht i hi) he (abs_nonneg _) ((norm_nonneg _).trans (ht i hi))
  apply squeeze_zero' _ _ hf
  · filter_upwards [eventually_gt_atTop 1] with T ht
    exact div_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (log_pos ht).le)
  · filter_upwards [eventually_gt_atTop 1] with T ht
    exact div_le_div_of_nonneg_right (norm_sum_le _ _)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos ht).le)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.ReflectedLimit
section
noncomputable section

open Real Filter

open scoped Topology

open StrictPCE.SmoothLift

namespace StrictPCE.Coefficient.Rectangle

variable {g : ℝ → ℝ} {γ : ℕ → ℝ} {N : ℝ → ℕ} {δ : ℝ}

lemma arithmetic_normalized (hN : CountLimit N) (h : TranslatedArithmetic g δ) :
    Tendsto (fun T => √(T^(2+δ)) * ‖shiftedMain g T (T^(2+δ))‖ / ((N T:ℝ)*log T))
      atTop (𝓝 0) := by
  have he := h.div hN (by positivity : (1/(2*π):ℝ) ≠ 0)
  have hz := he.div_atTop ((tendsto_pow_atTop (n := 2) (by decide)).comp Real.tendsto_log_atTop)
  apply hz.congr'
  filter_upwards [eventually_gt_atTop 1] with T hT
  dsimp
  have ht := zero_lt_one.trans hT
  have hl := log_pos hT
  by_cases hn : N T = 0
  · simp [hn]
  have hnn : (N T:ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

lemma translate_le (g : ℝ → ℝ) (γ : ℕ → ℝ) (n : ℕ) {T : ℝ} (hT : 1 < T) (δ : ℝ) :
    translate n (unitPhase γ δ T) (cutoff g γ T) (test γ T) ≤
      ‖aggregate g γ n T (T^(2+δ))‖ / ((n:ℝ)*log T) +
      √(T^(2+δ)) * ‖shiftedMain g T (T^(2+δ))‖ / ((n:ℝ)*log T) := by
  have hl := log_pos hT
  rw [translate_eq,← add_div]
  let a := firstSum γ T n (cutoff g γ T) ((2+δ)*log T)
  let b := ↑(√(T^(2+δ))) * shiftedMain g T (T^(2+δ))
  have he : ↑(log T) * a = aggregate g γ n T (T^(2+δ)) - b := by
    rw [aggregate_eq _ _ _ hT,add_sub_cancel_right]
  have h : ‖↑(log T) * a‖ ≤ ‖aggregate g γ n T (T^(2+δ))‖ + ‖b‖ := by
    rw [he]
    exact norm_sub_le _ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hl.le,show ‖b‖ =
      √(T^(2+δ)) * ‖shiftedMain g T (T^(2+δ))‖ from by
    unfold b
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]] at h
  apply le_trans _ (div_le_div_of_nonneg_right h (by positivity))
  rw [mul_comm (n:ℝ),mul_div_mul_left _ _ hl.ne']

theorem translate_tendsto (hN : CountLimit N)
    (he : TranslatedTwist g γ N δ) (ha : TranslatedArithmetic g δ) :
    Tendsto (fun T => translate (N T) (unitPhase γ δ T) (cutoff g γ T) (test γ T))
      atTop (𝓝 0) := by
  have hl := (aggregate_limit hN he).add (arithmetic_normalized hN ha)
  rw [zero_add] at hl
  apply squeeze_zero' _ _ hl
  · filter_upwards with T
    rw [translate_eq]
    positivity
  · filter_upwards [eventually_gt_atTop 1] with T hT
    exact translate_le g γ (N T) hT δ

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.ReciprocalPhase
section
noncomputable section

open Finset

namespace StrictPCE.Reciprocal

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * ↑(2*Real.pi*x))

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,phase,phase,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase_nat (k : ℕ) : phase k = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast
  ring

theorem phase_sub_nat (x : ℝ) (k : ℕ) : phase (x-k) = phase x := by
  have he := phase_add (x-k) k
  rwa [sub_add_cancel,phase_nat,mul_one,eq_comm] at he

theorem phase_lipschitz (x y : ℝ) : ‖phase x - phase y‖ ≤ 16*|x-y| := by
  have he : phase x - phase y = phase y * (phase (x-y)-1) := by
    rw [mul_sub,← phase_add,show y+(x-y) = x by ring,mul_one]
  rw [he,norm_mul,phase_norm,one_mul,phase]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem phase_lower {x : ℝ} (hx : |x| ≤ 1/2) : 4*|x| ≤ ‖phase x - 1‖ := by
  rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    show 2*Real.pi*x/2 = Real.pi*x by ring,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h : |Real.pi*x| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hh := Real.mul_abs_le_abs_sin h
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc,div_mul_cancel₀ _ Real.pi_pos.ne'] at hh
  linarith

theorem phase_ne {x : ℝ} (hx : x ≠ 0) (hu : |x| ≤ 1/2) : phase x - 1 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (phase_lower hu))

def kernel (x : ℝ) : ℂ := phase x / (phase x - 1)

theorem kernel_norm {x : ℝ} (hx : x ≠ 0) (hu : |x| ≤ 1/2) :
    ‖kernel x‖ ≤ |x⁻¹| := by
  rw [kernel,norm_div,phase_norm,abs_inv,← one_div]
  exact one_div_le_one_div_of_le (abs_pos.mpr hx)
    ((le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans (phase_lower hu))

theorem kernel_diff {u v : ℝ} (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    (hp : 0 < u*v) (h : v ≤ u) :
    ‖kernel v - kernel u‖ ≤ v⁻¹ - u⁻¹ := by
  have hu' := left_ne_zero_of_mul hp.ne'
  have hv' := right_ne_zero_of_mul hp.ne'
  have he : kernel v - kernel u = (phase u - phase v) / ((phase u-1)*(phase v-1)) := by
    have h₁ := phase_ne hu' hu
    have h₂ := phase_ne hv' hv
    unfold kernel
    field_simp
    ring
  rw [he,norm_div,norm_mul]
  have hh : 16*(u*v) ≤ ‖phase u-1‖*‖phase v-1‖ := by
    have h₁ := mul_le_mul (phase_lower hu) (phase_lower hv)
      (by positivity) (norm_nonneg _)
    rw [show 4*|u| *(4*|v|) = 16*(|u| *|v|) by ring,← abs_mul,abs_of_pos hp] at h₁
    exact h₁
  apply (div_le_div₀ (by positivity) (phase_lipschitz u v) (by positivity) hh).trans_eq
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  field_simp

theorem kernel_step {u : ℝ} (h₀ : u ≠ 0) (hu : |u| ≤ 1/2)
    {x y : ℂ} (h : x = y * phase u) :
    x + kernel u * y = kernel u * x := by
  rw [h,kernel]
  have h₁ := phase_ne h₀ hu
  field_simp
  ring

theorem first_difference (z : ℕ → ℂ) (u : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    {η : ℝ} (hη : 0 < η) (hz : ∀ n, ‖z n‖ = 1)
    (hs : ∀ n ∈ Icc a b, z n = z (n+1) * phase (u n))
    (hu : ∀ n ∈ Icc a b, η ≤ |u n| ∧ |u n| ≤ 1/2)
    (hm : ∀ n ∈ Ico a b, u (n+1) ≤ u n ∧ 0 < u n * u (n+1)) :
    ‖∑ n ∈ Icc a b, z n‖ ≤ 4/η := by
  have h₀ (n : ℕ) (hn : n ∈ Icc a b) : u n ≠ 0 :=
    abs_pos.mp (hη.trans_le (hu _ hn).1)
  have hk (n : ℕ) (hn : n ∈ Icc a b) :
      ‖kernel (u n) * z (n+1)‖ ≤ 1/η := by
    rw [norm_mul,hz,mul_one]
    apply (kernel_norm (h₀ _ hn) (hu _ hn).2).trans
    rw [abs_inv,← one_div]
    exact one_div_le_one_div_of_le hη (hu _ hn).1
  have hi (k : ℕ) (ha : a ≤ k) (hb : k ≤ b) :
      ‖(∑ n ∈ Icc a k, z n) + kernel (u k) * z (k+1)‖ ≤ 2/η + (u k)⁻¹ := by
    induction k,ha using Nat.le_induction with
    | base =>
      have hh := mem_Icc.mpr (show a ≤ a ∧ a ≤ b from ⟨le_rfl,hb⟩)
      rw [Icc_self,sum_singleton,kernel_step (h₀ _ hh) (hu _ hh).2 (hs _ hh),
        norm_mul,hz,mul_one]
      have h₁ := kernel_norm (h₀ _ hh) (hu _ hh).2
      have h₂ : |(u a)⁻¹| ≤ 1/η := by
        rw [abs_inv,← one_div]
        exact one_div_le_one_div_of_le hη (hu _ hh).1
      rw [show 2/η = 2*(1/η) by ring]
      linarith only [h₁,h₂,neg_le_abs ((u a)⁻¹)]
    | succ k ha ih =>
      have hh := mem_Icc.mpr (show a ≤ k+1 ∧ k+1 ≤ b from ⟨by omega,hb⟩)
      have hh' := mem_Icc.mpr (show a ≤ k ∧ k ≤ b from ⟨ha,by omega⟩)
      obtain ⟨h₁,h₂⟩ := hm k (mem_Ico.mpr ⟨ha,hb⟩)
      rw [sum_Icc_succ_top (by omega),add_assoc,kernel_step (h₀ _ hh) (hu _ hh).2 (hs _ hh)]
      rw [show (∑ n ∈ Icc a k, z n) + kernel (u (k+1)) * z (k+1) =
          ((∑ n ∈ Icc a k, z n) + kernel (u k) * z (k+1)) +
          (kernel (u (k+1)) - kernel (u k)) * z (k+1) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul _ (z (k+1)),hz,mul_one]
      linarith only [ih (by omega),kernel_diff (hu _ hh').2 (hu _ hh).2 h₂ h₁]
  have hb := mem_Icc.mpr (show a ≤ b ∧ b ≤ b from ⟨hab,le_rfl⟩)
  have hu' : |(u b)⁻¹| ≤ 1/η := by
    rw [abs_inv,← one_div]
    exact one_div_le_one_div_of_le hη (hu _ hb).1
  have hn := norm_sub_le ((∑ n ∈ Icc a b, z n) + kernel (u b)*z (b+1))
    (kernel (u b)*z (b+1))
  rw [add_sub_cancel_right] at hn
  linarith only [hn,hi _ hab le_rfl,hk _ hb,le_abs_self ((u b)⁻¹),hu',
    show 2/η = 2*(1/η) by ring,show 4/η = 4*(1/η) by ring]

end StrictPCE.Reciprocal
end
end

-- PrimeError.ReciprocalBand
section
noncomputable section

open Finset

namespace StrictPCE.Reciprocal

def wave (x : ℝ) (n : ℕ) := phase (x / n)

def dec (x : ℝ) (n : ℕ) := x / ((n:ℝ)*(n+1))

def Segment (s : Finset ℕ) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ n, a ≤ n → n ≤ b → n ∈ s

theorem dec_pos {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) : 0 < dec x n := by
  unfold dec
  positivity

theorem dec_mono {x : ℝ} (hx : 0 < x) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    dec x b ≤ dec x a := by
  unfold dec
  apply div_le_div_of_nonneg_left hx.le (by positivity)
  have hm : (a:ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul hm (add_le_add_left hm _) (by positivity) (by positivity)

theorem wave_step (x : ℝ) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    wave x n = wave x (n+1) * phase (dec x n - m) := by
  rw [wave,wave,phase_sub_nat,← phase_add]
  congr 1
  rw [dec,Nat.cast_add,Nat.cast_one]
  field_simp

theorem Segment.eq_interval {s : Finset ℕ} (h : Segment s) (hs : s.Nonempty) :
    ∃ a ∈ s, ∃ b ∈ s, a ≤ b ∧ s = Icc a b := by
  let a := s.min' hs
  let b := s.max' hs
  have ha : a ∈ s := min'_mem s hs
  have hb : b ∈ s := max'_mem s hs
  refine ⟨a,ha,b,hb,min'_le _ _ hb,?_⟩
  ext n
  exact ⟨fun hn => mem_Icc.mpr ⟨min'_le _ _ hn,le_max' _ _ hn⟩,
    fun hn => h _ ha _ hb n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2⟩

theorem segment_bound {s : Finset ℕ} (hs : Segment s) {x η : ℝ} (hx : 0 < x)
    (hη : 0 < η) (hp : ∀ n ∈ s, 0 < n) (m : ℕ)
    (h₁ : ∀ n ∈ s, |dec x n - m| ≤ 1/2)
    (h₂ : (∀ n ∈ s, η ≤ dec x n - m) ∨ (∀ n ∈ s, dec x n - m ≤ -η)) :
    ‖∑ n ∈ s, wave x n‖ ≤ 4/η := by
  by_cases h : s.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp h,sum_empty,norm_zero]; positivity
  obtain ⟨a,ha,b,hb,hab,he⟩ := hs.eq_interval h
  subst s
  refine first_difference (wave x) (fun n => dec x n - m) hab hη (fun _ => phase_norm _)
    (fun n hn => wave_step _ (hp n hn) _) ?_ ?_
  · intro n hn
    refine ⟨?_,h₁ n hn⟩
    rcases h₂ with h|h
    · exact (h n hn).trans (le_abs_self _)
    · exact (show η ≤ -(dec x n - m) by linarith only [h n hn]).trans (neg_le_abs _)
  · intro n hn
    obtain ⟨hn,hb⟩ := mem_Ico.mp hn
    have hn' := mem_Icc.mpr (show a ≤ n ∧ n ≤ b from ⟨hn,hb.le⟩)
    have hn'' := mem_Icc.mpr (show a ≤ n+1 ∧ n+1 ≤ b from ⟨by omega,hb⟩)
    refine ⟨sub_le_sub (dec_mono hx (hp _ hn') (Nat.le_succ n)) le_rfl,?_⟩
    rcases h₂ with h|h
    · exact mul_pos (hη.trans_le (h n hn')) (hη.trans_le (h _ hn''))
    · exact mul_pos_of_neg_of_neg ((h n hn').trans_lt (neg_lt_zero.mpr hη))
        ((h _ hn'').trans_lt (neg_lt_zero.mpr hη))

theorem near_count {s : Finset ℕ} {x B η : ℝ} (hx : 0 < x) (hB : 0 < B) (hη : 0 < η)
    (m : ℕ) (hp : ∀ n ∈ s, 0 < n ∧ (n:ℝ)+1 ≤ B)
    (hs : ∀ n ∈ s, 1/2 ≤ dec x n ∧ |dec x n - m| ≤ η) :
    (s.card:ℝ) ≤ 4*η*B+1 := by
  by_cases h : s.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]; positivity
  let a := s.min' h
  let b := s.max' h
  have ha : a ∈ s := min'_mem s h
  have hb : b ∈ s := max'_mem s h
  have hab : a ≤ b := min'_le _ _ hb
  have ha' := (hp _ ha).1
  have hb' := (hp _ hb).1
  have hs₀ : s ⊆ Icc a b := fun _ hn => mem_Icc.mpr ⟨min'_le _ _ hn,le_max' _ _ hn⟩
  have hcard := card_le_card hs₀
  rw [Nat.card_Icc] at hcard
  have hcard' : (s.card:ℝ) + a ≤ (b:ℝ)+1 := by
    exact_mod_cast (show s.card + a ≤ b+1 by omega)
  have hgap : dec x b*((b:ℝ)+1) ≤ dec x a*((a:ℝ)+1) := by
    unfold dec
    rw [← div_div,← div_div]
    rw [div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
    exact div_le_div_of_nonneg_left hx.le (by positivity) (Nat.cast_le.mpr hab)
  have hd : dec x a - dec x b ≤ 2*η := by
    linarith only [(abs_le.mp (hs _ ha).2).2,(abs_le.mp (hs _ hb).2).1]
  have hu := mul_le_mul_of_nonneg_right hd (show 0 ≤ (a:ℝ)+1 by positivity)
  have hv := mul_le_mul_of_nonneg_left (hp _ ha).2 hη.le
  have hw := mul_le_mul_of_nonneg_right (hs _ hb).1 (sub_nonneg.mpr
    (show (a:ℝ) ≤ b by exact_mod_cast hab))
  linarith only [hcard',hgap,hu,hv,hw]

theorem positive_bin {s : Finset ℕ} (hs : Segment s) {x B : ℝ} (hx : 0 < x) (hB : 1 ≤ B)
    (hp : ∀ n ∈ s, 0 < n ∧ (n:ℝ)+1 ≤ B)
    {m : ℕ} (hm : 0 < m) (hu : ∀ n ∈ s, |dec x n - m| ≤ 1/2) :
    ‖∑ n ∈ s, wave x n‖ ≤ 13*Real.sqrt B := by
  have hB₁ := zero_lt_one.trans_le hB
  let η := 1/Real.sqrt B
  have hη : 0 < η := by unfold η; positivity
  classical
  let P (n : ℕ) := η ≤ dec x n - m
  let Q (n : ℕ) := dec x n - m ≤ -η
  let t := s.filter fun n => ¬ P n
  have h₁ : Segment (s.filter P) := by
    intro a ha b hb n hn hn'
    obtain ⟨ha,-⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have hd := hs _ ha _ hb _ hn hn'
    exact mem_filter.mpr ⟨hd,hb'.trans (sub_le_sub (dec_mono hx (hp _ hd).1 hn') le_rfl)⟩
  have h₂ : Segment (t.filter Q) := by
    intro a ha b hb n hn hn'
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨ha,ha''⟩ := mem_filter.mp ha
    have hb' := (mem_filter.mp (mem_filter.mp hb).1).1
    have hd := hs _ ha _ hb' _ hn hn'
    have h₀ : dec x n - m ≤ dec x a - m :=
      sub_le_sub (dec_mono hx (hp _ ha).1 hn) le_rfl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,fun h => ha'' (h.trans h₀)⟩,h₀.trans ha'⟩
  have ha := segment_bound h₁ hx hη (fun n hn => (hp n (mem_filter.mp hn).1).1)
    m (fun n hn => hu n (mem_filter.mp hn).1) (Or.inl fun _ hn => (mem_filter.mp hn).2)
  have hb := segment_bound h₂ hx hη
    (fun n hn => (hp n (mem_filter.mp (mem_filter.mp hn).1).1).1)
    m (fun n hn => hu n (mem_filter.mp (mem_filter.mp hn).1).1)
      (Or.inr fun _ hn => (mem_filter.mp hn).2)
  let v := t.filter fun n => ¬ Q n
  have hv (n : ℕ) (hn : n ∈ v) : 1/2 ≤ dec x n ∧ |dec x n - m| ≤ η := by
    obtain ⟨hn,h₁⟩ := mem_filter.mp hn
    obtain ⟨hn,h₂⟩ := mem_filter.mp hn
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have h₃ := (abs_le.mp (hu n hn)).1
    unfold P at h₂
    unfold Q at h₁
    rw [abs_le]
    exact ⟨by linarith,le_of_not_ge h₁,le_of_not_ge h₂⟩
  have hc := near_count hx hB₁ hη m
    (fun n hn => hp n (mem_filter.mp (mem_filter.mp hn).1).1) hv
  have hc' : ‖∑ n ∈ v, wave x n‖ ≤ 4*η*B+1 := by
    apply le_trans _ hc
    simpa only [wave,phase_norm,sum_const,nsmul_eq_mul,mul_one] using
      (norm_sum_le v (wave x))
  rw [← sum_filter_add_sum_filter_not s P,← sum_filter_add_sum_filter_not t Q]
  apply (norm_add_le _ _).trans
  apply (add_le_add ha ((norm_add_le _ _).trans (add_le_add hb hc'))).trans
  have hs' : 4/η = 4 * Real.sqrt B := by unfold η; field_simp
  have ht : 4*η*B = 4 * Real.sqrt B := by
    unfold η
    field_simp
    rw [Real.sq_sqrt hB₁.le]
  linarith only [hs',ht,Real.one_le_sqrt.mpr hB]

theorem reciprocal_sum {a b : ℕ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    ‖∑ n ∈ Icc a b, wave x n‖ ≤
      4*((b:ℝ)+1)^2/x + (x/(a:ℝ)^2+1)*(13*Real.sqrt ((b:ℝ)+1)) := by
  let label (n : ℕ) := ⌊dec x n + 1/2⌋₊
  let s (m : ℕ) := (Icc a b).filter fun n => label n = m
  let M := ⌊x/(a:ℝ)^2+1/2⌋₊
  have h₁ (n : ℕ) (hn : n ∈ Icc a b) : 0 < n := ha.trans_le (mem_Icc.mp hn).1
  have hl (n : ℕ) (hn : n ∈ Icc a b) : label n ≤ M := by
    apply Nat.floor_mono
    apply add_le_add_left
    apply (dec_mono hx ha (mem_Icc.mp hn).1).trans
    rw [dec,sq]
    exact div_le_div_of_nonneg_left hx.le (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
  have hp (m n : ℕ) (hn : n ∈ s m) : 0 < n ∧ (n:ℝ)+1 ≤ (b:ℝ)+1 :=
    ⟨h₁ _ (mem_filter.mp hn).1,add_le_add_left
      (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2) _⟩
  have hs (m : ℕ) : Segment (s m) := by
    intro c hc d hd n hc' hd'
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    obtain ⟨hd,hf⟩ := mem_filter.mp hd
    have hn : n ∈ Icc a b :=
      mem_Icc.mpr ⟨(mem_Icc.mp hc).1.trans hc',hd'.trans (mem_Icc.mp hd).2⟩
    refine mem_filter.mpr ⟨hn,le_antisymm ?_ ?_⟩
    · rw [← he]
      exact Nat.floor_mono (add_le_add_left (dec_mono hx (h₁ _ hc) hc') _)
    · rw [← hf]
      exact Nat.floor_mono (add_le_add_left (dec_mono hx (h₁ _ hn) hd') _)
  have hu (m n : ℕ) (hn : n ∈ s m) : |dec x n - m| ≤ 1/2 := by
    have h := dec_pos hx (hp _ _ hn).1
    rw [← (mem_filter.mp hn).2,abs_le]
    unfold label
    constructor
    · linarith only [Nat.floor_le (by positivity : 0 ≤ dec x n+1/2)]
    · linarith only [Nat.lt_floor_add_one (dec x n+1/2)]
  have hz : ‖∑ n ∈ s 0, wave x n‖ ≤ 4*((b:ℝ)+1)^2/x := by
    let η := x/((b:ℝ)+1)^2
    have hη : 0 < η := by unfold η; positivity
    have hv (n : ℕ) (hn : n ∈ s 0) : η ≤ dec x n - (0:ℕ) := by
      obtain ⟨hn,hb⟩ := hp _ _ hn
      rw [Nat.cast_zero,sub_zero,dec]
      apply div_le_div_of_nonneg_left hx.le (by positivity)
      rw [sq]
      exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans hb) hb (by positivity)
        (by positivity)
    apply (segment_bound (hs 0) hx hη (fun n hn => (hp _ _ hn).1) 0 (hu 0) (Or.inl hv)).trans_eq
    unfold η
    rw [div_div_eq_mul_div]
  have hm (m : ℕ) (hm : m ∈ Ioc 0 M) :
      ‖∑ n ∈ s m, wave x n‖ ≤ 13*Real.sqrt ((b:ℝ)+1) :=
    positive_bin (hs m) hx (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hp m)
      (mem_Ioc.mp hm).1 (hu m)
  have heq : (∑ n ∈ Icc a b, wave x n) = ∑ m ∈ Icc 0 M, ∑ n ∈ s m, wave x n := by
    unfold s
    rw [sum_fiberwise_eq_sum_filter]
    exact (sum_subset (filter_subset _ _) (fun n hn he => False.elim (he
      (mem_filter.mpr ⟨hn,mem_Icc.mpr ⟨Nat.zero_le _,hl n hn⟩⟩)))).symm
  have hi : Icc 0 M = insert 0 (Ioc 0 M) := by
    ext n
    simp only [mem_Icc,mem_insert,mem_Ioc]
    omega
  rw [heq,hi,sum_insert (by simp)]
  apply (norm_add_le _ _).trans
  refine add_le_add hz ((norm_sum_le_of_le _ hm).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  exact mul_le_mul_of_nonneg_right
    ((Nat.floor_le (by positivity : 0 ≤ x/(a:ℝ)^2+1/2)).trans
      (add_le_add_right (by norm_num : (1:ℝ)/2 ≤ 1) _)) (by positivity)

end StrictPCE.Reciprocal
end
end

-- PrimeError.ReciprocalGram
section
noncomputable section

open Finset

open scoped ComplexConjugate

namespace StrictPCE.Reciprocal

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    mul_neg,Complex.ofReal_neg,neg_mul]

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem wave_sub (x y : ℝ) (n : ℕ) : wave (x-y) n = wave x n * conj (wave y n) := by
  rw [wave,wave,wave,sub_div,phase_sub]

theorem wave_norm (x : ℝ) (n : ℕ) : ‖wave x n‖ = 1 := phase_norm _

theorem wave_norm_sum_abs (s : Finset ℕ) (x : ℝ) :
    ‖∑ n ∈ s, wave x n‖ = ‖∑ n ∈ s, wave |x| n‖ := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp only [wave,neg_div,phase_neg,← map_sum,RCLike.norm_conj]

theorem short_sum {R b : ℕ} (hr : 0 < R) (hb : b ≤ 2*R)
    {V x : ℝ} (hv : 1 ≤ V)
    (h₁ : (R:ℝ)*Real.sqrt R ≤ |x|) (h₂ : |x| ≤ V*(R:ℝ)^2) :
    ‖∑ n ∈ Ico R b, wave x n‖ ≤ 68 * V * Real.sqrt R := by
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hv' := zero_lt_one.trans_le hv
  have hx := lt_of_lt_of_le (by positivity) h₁
  cases b with
  | zero => simp; positivity
  | succ b =>
    have hb' : (b:ℝ)+1 ≤ 2*R := by exact_mod_cast hb
    have hs : Real.sqrt ((b:ℝ)+1) ≤ 2*Real.sqrt R := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,Real.sq_sqrt hr'.le]
      exact ⟨by positivity,by linarith⟩
    have ha : 4*((b:ℝ)+1)^2 / |x| ≤ 16*Real.sqrt R := by
      apply (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb' 2)
          (by norm_num : (0:ℝ) ≤ 4)) (by positivity) h₁).trans_eq
      field_simp
      rw [Real.sq_sqrt hr'.le]
      ring
    have hm : |x|/(R:ℝ)^2+1 ≤ 2*V := by
      linarith only [hv,(div_le_iff₀ (by positivity : 0 < (R:ℝ)^2)).mpr h₂]
    rw [wave_norm_sum_abs,Ico_add_one_right_eq_Icc]
    apply (reciprocal_sum hr hx).trans
    apply (add_le_add ha (mul_le_mul hm
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 13)) (by positivity)
        (by positivity))).trans
    linarith only [le_mul_of_one_le_left (Real.sqrt_nonneg (R:ℝ)) hv]

theorem partial_sum (w z : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    (∑ n ∈ Ico a b, w n * z n) =
      w b * (∑ n ∈ Ico a b, z n) +
        ∑ n ∈ Ico a b, (w n - w (n+1)) * ∑ j ∈ Ico a (n+1), z j := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab,ih,sum_Ico_succ_top hab,sum_Ico_succ_top hab,
      sum_Ico_succ_top hab]
    ring

structure WindowBound (w : ℕ → ℂ) (R : ℕ) (C : ℝ) : Prop where
  bound : ∀ n ∈ Icc R (2*R), ‖w n‖ ≤ C
  diff : ∀ n ∈ Ico R (2*R), ‖w n - w (n+1)‖ ≤ C / R

theorem weighted_partial {u v : ℕ → ℂ} {C : ℝ} {R : ℕ}
    (hR : 0 < R) (hc : 0 ≤ C) (hu : WindowBound u R C) (hv : WindowBound v R C)
    {f : ℕ → ℂ} {H : ℝ} (_hh : 0 ≤ H)
    (hf : ∀ b ≤ 2*R, ‖∑ n ∈ Ico R b, f n‖ ≤ H) :
    ‖∑ n ∈ Ico R (2*R), (u n * conj (v n)) * f n‖ ≤ 3*C^2*H := by
  let w (n : ℕ) := u n * conj (v n)
  have hm : R ≤ 2*R := by omega
  have h₁ : ‖w (2*R)‖ ≤ C^2 := by
    unfold w
    rw [norm_mul,RCLike.norm_conj,sq]
    exact mul_le_mul (hu.bound _ (mem_Icc.mpr ⟨hm,le_rfl⟩))
      (hv.bound _ (mem_Icc.mpr ⟨hm,le_rfl⟩)) (norm_nonneg _) hc
  have h₂ (i : ℕ) (hi : i ∈ Ico R (2*R)) : ‖w i - w (i+1)‖ ≤ 2*C^2 / R := by
    have ⟨hl,hr⟩ := mem_Ico.mp hi
    have he : w i - w (i+1) = (u i - u (i+1))*conj (v i)
        + u (i+1)*conj (v i - v (i+1)) := by
      rw [map_sub]
      unfold w
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
    apply (add_le_add
      (mul_le_mul (hu.diff _ hi) (hv.bound _ (mem_Icc.mpr ⟨hl,hr.le⟩))
        (norm_nonneg _) (by positivity))
      (mul_le_mul (hu.bound _ (mem_Icc.mpr ⟨by omega,hr⟩)) (hv.diff _ hi)
        (norm_nonneg _) hc)).trans_eq
    ring
  change ‖∑ n ∈ Ico R (2*R), w n * f n‖ ≤ _
  rw [partial_sum w f hm]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hs (i : ℕ) (hi : i ∈ Ico R (2*R)) :
      ‖(w i - w (i+1)) * ∑ j ∈ Ico R (i+1), f j‖ ≤ 2*C^2/R*H := by
    rw [norm_mul]
    exact mul_le_mul (h₂ _ hi) (hf _ (mem_Ico.mp hi).2) (norm_nonneg _) (by positivity)
  apply (add_le_add (mul_le_mul h₁ (hf _ le_rfl) (norm_nonneg _) (by positivity))
    (norm_sum_le_of_le _ hs)).trans_eq
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*R-R = R by omega]
  field_simp
  ring

def gram (R : ℕ) (x : ℝ) (u v : ℕ → ℂ) :=
  ∑ n ∈ Ico R (2*R), (u n * conj (v n)) * wave x n

theorem gram_diag {R : ℕ} {C : ℝ} {u : ℕ → ℂ} (hr : 0 < R)
    (hc : 0 ≤ C) (hu : WindowBound u R C) :
    ‖gram R 0 u u‖ ≤ 3*C^2*R := by
  apply weighted_partial hr hc hu hu (Nat.cast_nonneg R)
  intro b hb
  have he : (Ico R b).card ≤ R := by rw [Nat.card_Ico]; omega
  apply le_trans _ (Nat.cast_le.mpr he : ((Ico R b).card:ℝ) ≤ R)
  simpa only [wave_norm,sum_const,nsmul_eq_mul,mul_one] using
    norm_sum_le (Ico R b) (wave 0)

theorem gram_offdiag {R : ℕ} {C V x : ℝ} {u v : ℕ → ℂ} (hr : 0 < R)
    (hc : 0 ≤ C) (hu : WindowBound u R C) (hw : WindowBound v R C) (hv : 1 ≤ V)
    (h₁ : (R:ℝ)*Real.sqrt R ≤ |x|) (h₂ : |x| ≤ V*(R:ℝ)^2) :
    ‖gram R x u v‖ ≤ 204*C^2*V*Real.sqrt R := by
  apply (weighted_partial hr hc hu hw (show 0 ≤ 68*V*Real.sqrt R by positivity)
    (fun _ hb => short_sum hr hb hv h₁ h₂)).trans_eq
  ring

end StrictPCE.Reciprocal
end
end

-- PrimeError.ReciprocalBins
section
noncomputable section

open Finset

open scoped ComplexConjugate

namespace StrictPCE.Reciprocal

def index (V : ℝ) (R : ℕ) (y : ℝ) := ⌊y/(V*(R:ℝ)^2)⌋₊

def bins (T V : ℝ) (R : ℕ) := ⌊T/(V*R)⌋₊ + 1

variable {ι : Type*} {s : Finset ι} {y : ι → ℝ} {T V : ℝ} {R : ℕ}

structure Separated (s : Finset ι) (y : ι → ℝ) (T V : ℝ) (R : ℕ) : Prop where
  hr : 0 < R
  hv : 1 ≤ V
  small : V ≤ Real.sqrt R
  length : V*R ≤ T
  size : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ T*R
  gap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → V^2*R*Real.sqrt R ≤ |y i - y j|

theorem Separated.index_lt (h : Separated s y T V R) (i : ι) (hi : i ∈ s) :
    index V R (y i) < bins T V R := by
  have hr := h.hr
  have hv := zero_lt_one.trans_le h.hv
  apply Nat.lt_succ_of_le
  apply Nat.floor_mono
  apply (div_le_div_of_nonneg_right (h.size _ hi).2 (by positivity : 0 ≤ V*(R:ℝ)^2)).trans_eq
  field_simp

theorem Separated.bins_bound (h : Separated s y T V R) :
    (bins T V R:ℝ)*(R:ℝ) ≤ 2*T/V := by
  have hr := h.hr
  have hv := zero_lt_one.trans_le h.hv
  have ht := lt_of_lt_of_le (by positivity) h.length
  have h₁ : 1 ≤ T/(V*R) := (one_le_div (by positivity)).mpr h.length
  have h₂ : (bins T V R:ℝ) ≤ 2*(T/(V*R)) := by
    rw [bins,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,Nat.floor_le (zero_le_one.trans h₁)]
  apply (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg R)).trans_eq
  field_simp

theorem index_interval {z : ℝ} (hv : 1 ≤ V) (hr : 0 < R) (hz : 0 ≤ z)
    {m : ℕ} (hm : index V R z = m) :
    0 ≤ z - m*(V*(R:ℝ)^2) ∧ z - m*(V*(R:ℝ)^2) < V*(R:ℝ)^2 := by
  have hv' := zero_lt_one.trans_le hv
  have hw : 0 < V*(R:ℝ)^2 := by positivity
  subst m
  unfold index
  have h₁ := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hz hw.le))
  have h₂ := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (z/(V*(R:ℝ)^2)))
  exact ⟨sub_nonneg.mpr h₁,by linarith only [h₂]⟩

theorem Separated.same_index (h : Separated s y T V R)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (he : index V R (y i) = index V R (y j)) :
    |y i - y j| ≤ V*(R:ℝ)^2 := by
  obtain ⟨h₁,h₂⟩ := index_interval h.hv h.hr (h.size _ hi).1 he
  obtain ⟨h₃,h₄⟩ := index_interval h.hv h.hr (h.size _ hj).1 rfl
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem Separated.card (h : Separated s y T V R) (m : ℕ) :
    ((s.filter (fun i => index V R (y i) = m)).card:ℝ) ≤ 2*(Real.sqrt R/V) := by
  let t := s.filter fun i => index V R (y i) = m
  let D := V^2*R*Real.sqrt R
  let A := m*(V*(R:ℝ)^2)
  let z (i : ι) := (y i - A)/D
  let f (i : ι) := ⌊z i⌋₊
  have hr := h.hr
  have hv := zero_lt_one.trans_le h.hv
  have hd : 0 < D := by unfold D; positivity
  have hz (i : ι) (hi : i ∈ t) : 0 ≤ z i ∧ z i ≤ Real.sqrt R/V := by
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := index_interval h.hv hr (h.size _ hi).1 hi'
    refine ⟨div_nonneg h₁ hd.le,(div_le_div_of_nonneg_right h₂.le hd.le).trans_eq ?_⟩
    unfold D
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hf (i : ι) (hi : i ∈ t) (j : ι) (hj : j ∈ t)
      (he : f i = f j) : y i - y j < D := by
    have h₁ : z i < (f j:ℝ) + 1 := by rw [← he]; exact Nat.lt_floor_add_one _
    have h₂ : (f j:ℝ) ≤ z j := Nat.floor_le (hz _ hj).1
    have h₃ : z i - z j < 1 := by linarith only [h₁,h₂]
    unfold z at h₃
    rw [← sub_div,div_lt_iff₀ hd,one_mul] at h₃
    linarith only [h₃]
  have hinj : Set.InjOn f ↑t := by
    intro i hi j hj he
    by_contra hne
    have hh := h.gap _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 hne
    have hv : |y i-y j| < D := abs_lt.mpr
      ⟨by linarith only [hf j hj i hi he.symm],hf i hi j hj he⟩
    exact hv.not_ge hh
  have hm : t.card ≤ (range (⌊Real.sqrt R/V⌋₊+1)).card := by
    apply card_le_card_of_injOn f _ hinj
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hz _ hi).2))
  rw [card_range] at hm
  apply (Nat.cast_le.mpr hm : (t.card:ℝ) ≤ ((⌊Real.sqrt R/V⌋₊+1:ℕ):ℝ)).trans
  rw [Nat.cast_add,Nat.cast_one]
  have hx : 1 ≤ Real.sqrt R/V := (one_le_div hv).mpr h.small
  linarith only [hx,Nat.floor_le (zero_le_one.trans hx)]

def weightedWave (y : ι → ℝ) (w : ι → ℕ → ℂ) (i : ι) (n : ℕ) :=
  w i n * wave (y i) n

theorem weightedWave_gram (y : ι → ℝ) (w : ι → ℕ → ℂ) (i j : ι) (R : ℕ) :
    (∑ n ∈ Ico R (2*R), weightedWave y w i n * conj (weightedWave y w j n)) =
      gram R (y i-y j) (w i) (w j) := by
  unfold gram
  refine sum_congr rfl fun n _ => ?_
  rw [wave_sub,weightedWave,weightedWave,map_mul]
  ring

theorem Separated.row (h : Separated s y T V R) {C : ℝ} (hc : 0 ≤ C)
    {w : ι → ℕ → ℂ} (hw : ∀ i ∈ s, WindowBound (w i) R C)
    (m : ℕ) (i : ι) (hi : i ∈ s) (hi' : index V R (y i) = m) :
    (∑ j ∈ s with index V R (y j) = m,
      ‖∑ n ∈ Ico R (2*R), weightedWave y w i n * conj (weightedWave y w j n)‖) ≤
      411*C^2*R := by
  classical
  let t := s.filter fun j => index V R (y j) = m
  have hit : i ∈ t := mem_filter.mpr ⟨hi,hi'⟩
  have hv := zero_lt_one.trans_le h.hv
  have hr := h.hr
  have he (j : ι) (hj : j ∈ t.erase i) :
      ‖gram R (y i-y j) (w i) (w j)‖ ≤ 204*C^2*V*Real.sqrt R := by
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have h₁ := h.gap i hi j hj hji.symm
    have h₂ := h.same_index hi hj (hi'.trans hj'.symm)
    apply gram_offdiag hr hc (hw i hi) (hw j hj) h.hv _ h₂
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg R) (one_le_pow₀ h.hv)) (Real.sqrt_nonneg _)) h₁
  simp_rw [weightedWave_gram]
  rw [← add_sum_erase _ _ hit,sub_self]
  apply (add_le_add (gram_diag hr hc (hw _ hi)) (sum_le_sum he)).trans
  rw [sum_const,nsmul_eq_mul]
  have hcard : ((t.erase i).card:ℝ) ≤ 2*(Real.sqrt R/V) :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (h.card m)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ 204*C^2*V*Real.sqrt R by positivity))).trans_eq
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

end StrictPCE.Reciprocal
end
end

-- PrimeError.RectangleShiftScale
section
noncomputable section

open Filter Finset StrictPCE.SmoothLift StrictPCE.Reciprocal

open scoped Classical Topology

namespace StrictPCE.Coefficient.Rectangle

def shiftedFreq (x : ℝ) (i : Pair) := x * ((i.2:ℝ) / i.1)

def shiftedSupport (a T x : ℝ) (R : ℕ) :=
  (support T).filter fun i => a*T*R ≤ 8*shiftedFreq x i ∧ shiftedFreq x i ≤ T*R

structure ShiftScale (a T x : ℝ) : Prop where
  ha : 0 < a
  ht : 1 < T
  lower : T^2 ≤ x
  upper : x ≤ T^(13/6:ℝ)
  size : 8*(sieveGain T)^2 ≤ a*T^(1/60:ℝ)

theorem shiftScale_eventually {a δ : ℝ} (ha : 0 < a) (hδ : δ ∈ Set.Icc (0:ℝ) (1/6)) :
    ∀ᶠ T : ℝ in atTop, ShiftScale a T (T^(2+δ)) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/120)).eventually
      (eventually_ge_atTop (8/a))] with T ht hh
  have ht' := zero_lt_one.trans ht
  refine ⟨ha,ht,?_,Real.rpow_le_rpow_of_exponent_le ht.le (by linarith only [hδ.2]),?_⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht.le (by push_cast; linarith only [hδ.1])
  · unfold sieveGain
    rw [← Real.rpow_mul_natCast ht'.le]
    apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hh) (by positivity)).trans_eq
    rw [mul_comm _ a,mul_assoc,← Real.rpow_add ht']
    norm_num

variable {a T x : ℝ} {i j : Pair} {R : ℕ}

theorem ShiftScale.pos (h : ShiftScale a T x) : 0 < x :=
  lt_of_lt_of_le (pow_pos (zero_lt_one.trans h.ht) _) h.lower

theorem ShiftScale.freq_pos (h : ShiftScale a T x) (hi : i ∈ support T) :
    0 < shiftedFreq x i := by
  obtain ⟨hd,hk,_⟩ := support_coordinates h.ht hi
  exact mul_pos h.pos (by positivity)

theorem ShiftScale.lower_freq (h : ShiftScale a T x) (hi : i ∈ support T) :
    T*(sieveGain T)^2 ≤ shiftedFreq x i := by
  obtain ⟨hd,hk,hd',_⟩ := support_coordinates h.ht hi
  have ht := zero_lt_one.trans h.ht
  have hk' : (1:ℝ) ≤ i.2 := by exact_mod_cast hk
  rw [shiftedFreq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_trans _ (le_mul_of_one_le_right h.pos.le hk')
  apply le_trans _ h.lower
  apply (mul_le_mul_of_nonneg_left hd' (by unfold sieveGain; positivity :
    0 ≤ T*(sieveGain T)^2)).trans
  rw [sieveGain,← Real.rpow_mul_natCast ht.le,mul_assoc,← Real.rpow_add ht,sq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le h.ht.le (by norm_num)) ht.le

theorem ShiftScale.upper_freq (h : ShiftScale a T x) (hi : i ∈ support T) :
    shiftedFreq x i ≤ T^(59/30:ℝ) := by
  obtain ⟨hd,hk,_,hk'⟩ := support_coordinates h.ht hi
  have ht := zero_lt_one.trans h.ht
  have hlow : T^(3/10:ℝ) ≤ i.1 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow ht]
    exact (support_box (Real.log_pos h.ht) hi).2.1.2.1
  rw [shiftedFreq,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply (mul_le_mul h.upper hk' (by positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ T^(59/30:ℝ)))
  rw [← Real.rpow_add ht,← Real.rpow_add ht]
  norm_num

theorem ShiftScale.active_length (h : ShiftScale a T x) (hi : i ∈ support T)
    (hr : a*T*R ≤ 8*shiftedFreq x i) : sieveGain T * R ≤ T := by
  have ht := zero_lt_one.trans h.ht
  have ha := h.ha
  have hv := sieveGain_one h.ht.le
  have hv₀ := zero_lt_one.trans_le hv
  have hu : 8*sieveGain T ≤ a*T^(1/30:ℝ) := by
    apply le_trans _ (h.size.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h.ht.le (by norm_num : (1:ℝ)/60 ≤ 1/30)) ha.le))
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hv (by norm_num)) (by positivity)
  have hw : a*T*R ≤ 8*T^(59/30:ℝ) :=
    hr.trans (mul_le_mul_of_nonneg_left (h.upper_freq hi) (by norm_num))
  have hb := mul_le_mul hw hu (by positivity) (by positivity)
  rw [show 8*T^(59/30:ℝ)*(a*T^(1/30:ℝ)) = 8*a*(T^(59/30:ℝ)*T^(1/30:ℝ)) by ring,
    ← Real.rpow_add ht,show (59/30:ℝ)+1/30=2 by norm_num,Real.rpow_two] at hb
  apply le_of_mul_le_mul_left _ (show 0 < 8*a*T by positivity)
  linarith only [hb]

theorem ShiftScale.size_cube (h : ShiftScale a T x) :
    8^3 * (sieveGain T)^4 ≤ a^3 * T^(1/20:ℝ) := by
  have ht := zero_lt_one.trans h.ht
  have hv := sieveGain_one h.ht.le
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 8*(sieveGain T)^2 by positivity) h.size 3
  rw [mul_pow,← pow_mul,mul_pow,← Real.rpow_mul_natCast ht.le,
    show (1/60:ℝ)*(3:ℕ)=1/20 by norm_num] at h₁
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hv (by norm_num : 4 ≤ 2*3)) (by norm_num : (0:ℝ) ≤ 8^3)) h₁

theorem ShiftScale.product (h : ShiftScale a T x) (hi : i ∈ support T) (hj : j ∈ support T) :
    8^3*(sieveGain T)^4 * (x*i.1*i.2*(j.2:ℝ)^2) ≤ a^3 * T^3 := by
  obtain ⟨_,_,hd,hk⟩ := support_coordinates h.ht hi
  have hk' := (support_coordinates h.ht hj).2.2.2
  have ht := zero_lt_one.trans h.ht
  have ha := h.ha
  have hx := h.pos
  have h₁ := mul_le_mul (mul_le_mul h.upper hd (Nat.cast_nonneg _) (by positivity))
    hk (Nat.cast_nonneg _) (by positivity)
  have h₂ := mul_le_mul h₁ (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2) (by positivity)
    (by positivity)
  apply (mul_le_mul h.size_cube h₂ (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht,← Real.rpow_add ht,← Real.rpow_add ht,
    mul_assoc (a^3),← Real.rpow_add ht]
  norm_num

theorem ShiftScale.frequency_gap (h : ShiftScale a T x)
    (hi : i ∈ support T) (hj : j ∈ support T) (hne : i ≠ j) :
    x / ((i.1:ℝ)*j.1) ≤ |shiftedFreq x i - shiftedFreq x j| := by
  obtain ⟨hd,hk,_⟩ := support_coordinates h.ht hi
  obtain ⟨he,hl,_⟩ := support_coordinates h.ht hj
  have hx := h.pos
  have hm : i.2*j.1 ≠ j.2*i.1 := by
    intro hh
    apply hne
    apply freq_injOn hi hj
    rw [freq,freq]
    congr 1
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast hh)
  have h₁ : 1 ≤ |(i.2:ℝ)*j.1 - (j.2:ℝ)*i.1| := by
    rcases lt_or_gt_of_ne hm with h₀|h₀
    · have hh : (i.2:ℝ)*j.1+1 ≤ (j.2:ℝ)*i.1 := by exact_mod_cast h₀
      exact le_trans (by linarith only [hh]) (neg_le_abs _)
    · have hh : (j.2:ℝ)*i.1+1 ≤ (i.2:ℝ)*j.1 := by exact_mod_cast h₀
      exact le_trans (by linarith only [hh]) (le_abs_self _)
  rw [shiftedFreq,shiftedFreq,← mul_sub,div_sub_div _ _ (by positivity) (by positivity),
    mul_comm (i.1:ℝ) (j.2:ℝ),abs_mul,abs_of_pos hx,abs_div,abs_of_pos (show 0 < (i.1:ℝ)*j.1 by positivity),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hx.le h₁) (by positivity)

theorem ShiftScale.scale_gap (h : ShiftScale a T x)
    (hi : i ∈ shiftedSupport a T x R) (hj : j ∈ shiftedSupport a T x R) :
    (sieveGain T)^2*R*Real.sqrt R ≤ x / ((i.1:ℝ)*j.1) := by
  obtain ⟨hi,hi',-⟩ := mem_filter.mp hi
  obtain ⟨hj,hj',-⟩ := mem_filter.mp hj
  have hd := (support_coordinates h.ht hi).1
  have he := (support_coordinates h.ht hj).1
  have ht := zero_lt_one.trans h.ht
  have ha := h.ha
  have hx := h.pos
  have h₁ (p : Pair) (hp : 0 < p.1) (h₀ : a*T*R ≤ 8*shiftedFreq x p) :
      a*T*R*p.1 ≤ 8*x*p.2 := by
    apply (le_div_iff₀ (by positivity)).mp
    rw [mul_div_assoc,mul_assoc (8:ℝ)]
    exact h₀
  have hi₁ := h₁ _ hd hi'
  have hj₁ := h₁ _ he hj'
  have hm := mul_le_mul hi₁ (pow_le_pow_left₀ (by positivity) hj₁ 2)
    (by positivity) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (sieveGain T)^4*i.1 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (h.product hi hj) (sq_nonneg x)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ hx.le
  apply le_of_mul_le_mul_left _ (show 0 < a^3*T^3 by positivity)
  simp only [mul_pow,← pow_mul,Real.sq_sqrt (Nat.cast_nonneg R)]
  rw [show (2:ℕ)*2=4 by norm_num]
  linarith only [h₂,h₃]

theorem ShiftScale.separated (h : ShiftScale a T x) (hr : 0 < R)
    (hs : (shiftedSupport a T x R).Nonempty) :
    Separated (shiftedSupport a T x R) (shiftedFreq x) T (sieveGain T) R := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
  have hv := sieveGain_one h.ht.le
  have hh : sieveGain T ≤ Real.sqrt R := by
    apply Real.le_sqrt_of_sq_le
    exact le_of_mul_le_mul_left ((h.lower_freq hi).trans h₂) (zero_lt_one.trans h.ht)
  refine ⟨hr,hv,hh,h.active_length hi h₁,fun j hj =>
    ⟨(h.freq_pos (mem_filter.mp hj).1).le,(mem_filter.mp hj).2.2⟩,?_⟩
  intro j hj k hk hjk
  exact (h.scale_gap hj hk).trans
    (h.frequency_gap (mem_filter.mp hj).1 (mem_filter.mp hk).1 hjk)

theorem ShiftScale.window_range (h : ShiftScale a T x) {n : ℕ} (hn : 0 < n)
    (hi : i ∈ support T) {g : ℝ → ℝ} (hs : tsupport g ⊆ Set.Icc a 1)
    (hg : g (2*Real.pi*(shiftedFreq x i/n)/T) ≠ 0) :
    a*T*n ≤ 8*shiftedFreq x i ∧ shiftedFreq x i ≤ T*(n:ℝ)/2 := by
  have hx := h.freq_pos hi
  have ht := zero_lt_one.trans h.ht
  have h₀ := hs (subset_closure (show 2*Real.pi*(shiftedFreq x i/n)/T ∈
    Function.support g from hg))
  obtain ⟨h₁,h₂⟩ := h₀
  rw [le_div_iff₀ ht,← mul_div_assoc,le_div_iff₀ (by positivity)] at h₁
  rw [div_le_iff₀ ht,one_mul,← mul_div_assoc,div_le_iff₀ (by positivity)] at h₂
  constructor
  · exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hx.le)
  · linarith only [h₂,mul_le_mul_of_nonneg_right Real.pi_gt_three.le hx.le,hx]

theorem ShiftScale.mem_active (h : ShiftScale a T x) {n : ℕ} (hr : 0 < R)
    (hn : n ∈ Ico R (2*R)) (hi : i ∈ support T) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ Set.Icc a 1) (hg : g (2*Real.pi*(shiftedFreq x i/n)/T) ≠ 0) :
    i ∈ shiftedSupport a T x R := by
  obtain ⟨hn,h₂⟩ := mem_Ico.mp hn
  obtain ⟨hl,hu⟩ := h.window_range (hr.trans_le hn) hi hs hg
  have ht := zero_lt_one.trans h.ht
  refine mem_filter.mpr ⟨hi,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
    (mul_nonneg h.ha.le ht.le)).trans hl,?_⟩
  have h₃ : (n:ℝ) ≤ 2*R := by exact_mod_cast h₂.le
  linarith only [hu,mul_le_mul_of_nonneg_left h₃ ht.le]

theorem ShiftScale.freq_size (h : ShiftScale a T x) (hi : i ∈ shiftedSupport a T x R) :
    (i.2:ℝ) ≤ (T*R/x)*i.1 := by
  obtain ⟨hi,-,h₂⟩ := mem_filter.mp hi
  have hd := (support_coordinates h.ht hi).1
  rw [shiftedFreq,mul_comm] at h₂
  exact (div_le_iff₀ (by positivity)).mp ((le_div_iff₀ h.pos).mpr h₂)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.ReciprocalMatrix
section
noncomputable section

open Finset

open scoped ComplexConjugate

namespace StrictPCE.Reciprocal

theorem gram_identity {ι : Type*} (s : Finset ι) (n : Finset ℕ) (c : ι → ℂ)
    (u : ι → ℕ → ℂ) :
    (∑ k ∈ n, ‖∑ i ∈ s, c i * u i k‖^2) =
      (∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j)) * ∑ k ∈ n, u i k * conj (u j k)).re := by
  have h (k : ℕ) : (∑ i ∈ s, c i * u i k) * conj (∑ i ∈ s, c i * u i k) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j)) * (u i k * conj (u j k)) := by
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  calc
    _ = (∑ k ∈ n, (∑ i ∈ s, c i * u i k) * conj (∑ i ∈ s, c i * u i k)).re := by
      simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = _ := by
      simp_rw [h]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

theorem gram_bound {ι : Type*} (s : Finset ι) (n : Finset ℕ) (c : ι → ℂ)
    (u : ι → ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i ∈ s, (∑ j ∈ s, ‖∑ k ∈ n, u i k * conj (u j k)‖) ≤ B) :
    (∑ k ∈ n, ‖∑ i ∈ s, c i * u i k‖^2) ≤ B * (∑ i ∈ s, ‖c i‖^2) := by
  let G (i j : ι) := ‖∑ k ∈ n, u i k * conj (u j k)‖
  have sym (i j : ι) : G j i = G i j := by
    unfold G
    rw [← Complex.norm_conj (∑ k ∈ n, u j k * conj (u i k))]
    simp only [map_sum, map_mul, starRingEnd_self_apply]
    congr 1
    exact sum_congr rfl fun k _ => mul_comm _ _
  let F (i j : ι) := G i j * ‖c i‖^2
  have diag : (∑ i ∈ s, ∑ j ∈ s, F i j) ≤ B * ∑ i ∈ s, ‖c i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold F
    rw [← sum_mul]
    exact mul_le_mul (hb i hi) le_rfl (sq_nonneg _) hB
  rw [gram_identity]
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun i hi => norm_sum_le _ _)).trans ?_
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ ≤ (∑ i ∈ s, ∑ j ∈ s, F i j) + (∑ i ∈ s, ∑ j ∈ s, F j i) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← mul_sum, norm_mul, norm_mul, Complex.norm_conj]
      change 2 * (‖c i‖ * ‖c j‖ * G i j) ≤ F i j + F j i
      unfold F
      rw [sym i j]
      have h : 0 ≤ G i j := norm_nonneg _
      linarith only [mul_nonneg h (sq_nonneg (‖c i‖ - ‖c j‖))]
    _ ≤ _ := by
      rw [show (∑ i ∈ s, ∑ j ∈ s, F j i) = ∑ i ∈ s, ∑ j ∈ s, F i j from sum_comm,
        two_mul]
      exact add_le_add diag diag

theorem matrix_bound {ι : Type*} (s : Finset ι) (n : Finset ℕ) (c : ι → ℂ)
    (u : ι → ℕ → ℂ) (label : ι → ℕ) {J : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hl : ∀ i ∈ s, label i < J)
    (hb : ∀ m ∈ Finset.range J, ∀ i ∈ s, label i = m →
      (∑ j ∈ s with label j = m, ‖∑ k ∈ n, u i k * conj (u j k)‖) ≤ B) :
    (∑ k ∈ n, ‖∑ i ∈ s, c i * u i k‖^2) ≤ (J:ℝ)*B*(∑ i ∈ s, ‖c i‖^2) := by
  have hm : ∀ i ∈ s, label i ∈ Finset.range J := fun i hi => mem_range.mpr (hl i hi)
  let S (m : ℕ) := s.filter (fun i => label i = m)
  let V (m k : ℕ) := ∑ i ∈ S m, c i * u i k
  have energy (m : ℕ) (h : m ∈ range J) :
      (∑ k ∈ n, ‖V m k‖^2) ≤ B * ∑ i ∈ S m, ‖c i‖^2 := by
    apply gram_bound (S m) n c u hB
    intro i hi
    exact hb m h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have combine (k : ℕ) : ‖∑ i ∈ s, c i * u i k‖^2 ≤
      (J:ℝ) * ∑ m ∈ range J, ‖V m k‖^2 := by
    have h : (∑ i ∈ s, c i * u i k) = ∑ m ∈ range J, V m k :=
      (sum_fiberwise_of_maps_to hm _).symm
    rw [h]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa only [card_range] using
      (sq_sum_le_card_mul_sum_sq (s := range J) (f := fun m => ‖V m k‖))
  calc
    _ ≤ ∑ k ∈ n, (J:ℝ) * ∑ m ∈ range J, ‖V m k‖^2 := sum_le_sum fun k _ => combine k
    _ = (J:ℝ) * ∑ m ∈ range J, ∑ k ∈ n, ‖V m k‖^2 := by rw [← mul_sum, sum_comm]
    _ ≤ (J:ℝ) * ∑ m ∈ range J, B * ∑ i ∈ S m, ‖c i‖^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum energy) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← mul_sum, ← mul_assoc]
      exact congrArg ((J:ℝ) * B * ·) (sum_fiberwise_of_maps_to hm _)

end StrictPCE.Reciprocal
end
end

-- PrimeError.RectangleShiftMass
section
noncomputable section

open Finset StrictPCE.Sieve

open StrictPCE.SmoothLift (Pair)

namespace StrictPCE.Coefficient.Rectangle

private theorem log_shift_le {T : ℝ} (ht : 1 ≤ T) {d : ℕ}
    (hd : 0 < d) (hx : d ≤ ⌊Real.sqrt T⌋₊) :
    1 + Real.log d ≤ heightLog T := by
  apply le_trans _ (logD_le ht hd ((Nat.le_floor_iff (Real.sqrt_nonneg T)).mp hx))
  unfold logD
  exact add_le_add_right (Real.log_le_log (by positivity) (by linarith)) _

theorem principal_sq_le {T : ℝ} (ht : 1 ≤ T) {d : ℕ} (hd : 0 < d)
    (hx : d ≤ ⌊Real.sqrt T⌋₊) :
    ‖(principal d : ℂ)‖^2 ≤ (heightLog T)^4 / (d:ℝ)^2 := by
  have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hl : 0 ≤ 1 + Real.log d := by
    have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    exact add_nonneg zero_le_one (Real.log_nonneg h)
  have htot : |(d.totient:ℝ)| = (d.totient:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs, principal, abs_div, htot, div_pow]
  apply le_trans _ ((squared_totient hd).trans <|
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hl (log_shift_le ht hd hx) 4) (sq_nonneg _))
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hm 2

theorem shift_mass {T L : ℝ} (ht : 1 < T) (hl : 0 ≤ L) {s : Finset Pair}
    (hs : s ⊆ support T) (h : ∀ i ∈ s, (i.2:ℝ) ≤ L*i.1) :
    (∑ i ∈ s, ‖(principal i.1:ℂ)‖^2) ≤ L*(heightLog T)^5 := by
  let X := ⌊Real.sqrt T⌋₊
  have hx : 0 < X := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr ht.le)
  have hd (i : Pair) (hi : i ∈ s) : i.1 ∈ Ioc 0 X ∧ 0 < i.2 := by
    have ht' := (mem_product.mp (mem_filter.mp (hs hi)).1)
    exact ⟨mem_Ioc.mpr (mem_Icc.mp ht'.1), (mem_Icc.mp ht'.2).1⟩
  have hmap : ∀ i ∈ s, i.1 ∈ Ioc 0 X := fun i hi => (hd i hi).1
  have count (d : ℕ) : ((s.filter fun i => i.1 = d).card : ℝ) ≤ L*d := by
    have hc : (s.filter fun i => i.1 = d).card ≤ (Ioc 0 ⌊L*d⌋₊).card := by
      apply card_le_card_of_injOn (fun i : Pair => i.2)
      · intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        apply mem_Ioc.mpr
        refine ⟨(hd _ hi).2,Nat.le_floor ?_⟩
        rw [← he]
        exact h i hi
      · intro i hi j hj he
        exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have row (d : ℕ) (hd' : d ∈ Ioc 0 X) :
      (∑ i ∈ s with i.1 = d, ‖(principal i.1:ℂ)‖^2) ≤
        L * (heightLog T)^4 * (1/(d:ℝ)) := by
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hd'
    calc
      _ ≤ ∑ _i ∈ s.filter (fun i => i.1 = d), (heightLog T)^4 / (d:ℝ)^2 := by
        refine sum_le_sum fun i hi => ?_
        rw [(mem_filter.mp hi).2]
        exact principal_sq_le ht.le hp hu
      _ = ((s.filter fun i => i.1 = d).card : ℝ) * ((heightLog T)^4 / (d:ℝ)^2) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ L*d * ((heightLog T)^4 / (d:ℝ)^2) :=
        mul_le_mul_of_nonneg_right (count d) (by positivity)
      _ = _ := by field_simp
  have hsum : (∑ d ∈ Ioc 0 X, 1/(d:ℝ)) ≤ heightLog T := by
    apply le_trans _ (log_shift_le ht.le hx le_rfl)
    simpa only [harmonicMoment,pow_zero,pow_one] using harmonicMoment_bound X 0
  rw [← sum_fiberwise_of_maps_to hmap]
  apply (sum_le_sum row).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ L * (heightLog T)^4)).trans_eq
    (by ring)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleShiftBlock
section
noncomputable section

open Finset StrictPCE.SmoothLift StrictPCE.Reciprocal

open ArithmeticFunction hiding log

open scoped Classical

namespace StrictPCE.Coefficient.Rectangle

structure ShiftWindow (g : ℝ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ y, |g y| ≤ C
  lipschitz : ∀ x y, y ≤ x → |g x - g y| ≤ C*(x-y)

theorem shiftWindow_exists {a : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Set.Icc a 1) : ∃ C, ShiftWindow g C := by
  have hc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) hs
  have hd := contDiff_one_iff_deriv.mp hg
  have hb (f : ℝ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ y, |f y| ≤ A := by
    obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from hs).exists_bound_of_continuousOn
      hf.continuousOn
    refine ⟨|B|,abs_nonneg _,fun y => ?_⟩
    by_cases hy : y ∈ tsupport f
    · exact (Real.norm_eq_abs (f y)).symm.trans_le ((hB y hy).trans (le_abs_self _))
    · rw [image_eq_zero_of_notMem_tsupport hy,abs_zero]
      exact abs_nonneg _
  obtain ⟨A,ha,hA⟩ := hb g hg.continuous hc
  obtain ⟨B,hb,hB⟩ := hb _ hd.2 hc.deriv
  refine ⟨A+B,by positivity,fun x => (hA x).trans (le_add_of_nonneg_right hb),?_⟩
  intro x y hy
  rcases hy.eq_or_lt with rfl|hy
  · simp
  obtain ⟨z,_,hz⟩ := exists_deriv_eq_slope g hy hg.continuous.continuousOn
    hd.1.differentiableOn
  rw [← div_le_iff₀ (sub_pos.mpr hy),← abs_of_pos (sub_pos.mpr hy),← abs_div,← hz]
  exact (hB z).trans (le_add_of_nonneg_left ha)

def shiftedWindow (g : ℝ → ℝ) (T x : ℝ) (i : Pair) (n : ℕ) : ℂ :=
  g (2*Real.pi*(shiftedFreq x i/n)/T)

variable {g : ℝ → ℝ} {C a T x : ℝ} {R : ℕ}

theorem window_bound (h : ShiftScale a T x) (hg : ShiftWindow g C) (hr : 0 < R)
    {i : Pair} (hi : i ∈ shiftedSupport a T x R) :
    WindowBound (shiftedWindow g T x i) R (8*C) := by
  have hc := hg.nonneg
  have ht := zero_lt_one.trans h.ht
  have hx := h.freq_pos (mem_filter.mp hi).1
  have hu := (mem_filter.mp hi).2.2
  constructor
  · intro n _
    rw [shiftedWindow,Complex.norm_real,Real.norm_eq_abs]
    exact (hg.bound _).trans (le_mul_of_one_le_left hc (by norm_num))
  intro n hn
  have hn' := (mem_Ico.mp hn).1
  have hp := hr.trans_le hn'
  let u (k : ℕ) := 2*Real.pi*(shiftedFreq x i/k)/T
  have he : u n - u (n+1) =
      (2*Real.pi*shiftedFreq x i) / (T*n*((n:ℝ)+1)) := by
    unfold u
    rw [Nat.cast_succ]
    field_simp
    ring
  have h₁ : u (n+1) ≤ u n := sub_nonneg.mp (by rw [he]; positivity)
  have h₂ : u n - u (n+1) ≤ 8/R := by
    rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : (R:ℝ) ≤ n := by exact_mod_cast hn'
    have h₁ := mul_le_mul (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four])
      hu hx.le (by norm_num)
    have h₂ := mul_le_mul ha (ha.trans (le_add_of_nonneg_right zero_le_one))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg R),
      mul_le_mul_of_nonneg_left h₂ ht.le]
  rw [shiftedWindow,shiftedWindow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply (hg.lipschitz _ _ h₁).trans
  exact (mul_le_mul_of_nonneg_left h₂ hc).trans_eq (by ring)

theorem separated_energy {ι : Type*} {s : Finset ι} {y : ι → ℝ} {V : ℝ}
    (h : Separated s y T V R) {w : ι → ℕ → ℂ}
    (hc : 0 ≤ C) (hw : ∀ i ∈ s, WindowBound (w i) R C) (c : ι → ℂ) :
    (∑ n ∈ Ico R (2*R), ‖∑ i ∈ s, c i * weightedWave y w i n‖^2) ≤
      822*C^2*(T/V) * ∑ i ∈ s, ‖c i‖^2 := by
  have hr := h.hr
  apply (matrix_bound s (Ico R (2*R)) c (weightedWave y w)
    (fun i => index V R (y i)) (by positivity : 0 ≤ 411*C^2*R) h.index_lt
    (fun m _ i hi he => h.row hc hw m i hi he)).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left h.bins_bound (sq_nonneg C)
  rw [mul_div_assoc 2] at hh
  linarith only [hh]

def shiftedInner (g : ℝ → ℝ) (a T x : ℝ) (R n : ℕ) :=
  ∑ i ∈ shiftedSupport a T x R, (principal i.1:ℂ) *
    weightedWave (shiftedFreq x) (shiftedWindow g T x) i n

def shiftedBlock (g : ℝ → ℝ) (a T x : ℝ) (R : ℕ) :=
  ∑ n ∈ Ico R (2*R), (↑(Λ n/(n:ℝ)):ℂ) * shiftedInner g a T x R n

theorem inner_bound (h : ShiftScale a T x) (hg : ShiftWindow g C) (hr : 0 < R)
    (hs : (shiftedSupport a T x R).Nonempty) :
    (∑ n ∈ Ico R (2*R), ‖shiftedInner g a T x R n‖^2) ≤
      822*(8*C)^2*(T/sieveGain T)*(T*R/x*(heightLog T)^5) := by
  have ht := zero_lt_one.trans h.ht
  have hx := h.pos
  have hv := zero_lt_one.trans_le (sieveGain_one h.ht.le)
  have hc := hg.nonneg
  apply (separated_energy (h.separated hr hs) (show 0 ≤ 8*C by positivity)
    (fun _ hi => window_bound h hg hr hi) (fun i => (principal i.1:ℂ))).trans
  exact mul_le_mul_of_nonneg_left (shift_mass h.ht (by positivity)
    (filter_subset _ _) (fun _ hi => h.freq_size hi)) (by positivity)

theorem prime_weight_bound (h : ShiftScale a T x) (hr : 0 < R)
    (hs : (shiftedSupport a T x R).Nonempty) :
    (∑ n ∈ Ico R (2*R), ‖(↑(Λ n/(n:ℝ)):ℂ)‖^2) ≤ (heightLog T)^2/R := by
  have ht := zero_lt_one.trans h.ht
  have ht' : T ≤ lengthLimit T :=
    le_mul_of_one_le_right ht.le (Real.one_le_sqrt.mpr h.ht.le)
  have hr' : (R:ℝ) ≤ T := (le_mul_of_one_le_left (Nat.cast_nonneg _) (sieveGain_one h.ht.le)).trans
    (h.separated hr hs).length
  have hh (n : ℕ) (hn : n ∈ Ico R (2*R)) :
      ‖(↑(Λ n/(n:ℝ)):ℂ)‖^2 ≤ (heightLog T/R)^2 := by
    obtain ⟨hn,h₂⟩ := mem_Ico.mp hn
    have hp := hr.trans_le hn
    have he : (n:ℝ) ≤ 2^17*lengthLimit T :=
      (show (n:ℝ) ≤ 2*R by exact_mod_cast h₂.le).trans
        (mul_le_mul (by norm_num) (hr'.trans ht') (Nat.cast_nonneg _) (by norm_num))
    have hh : Λ n ≤ heightLog T :=
      vonMangoldt_le_log.trans ((Real.log_le_log (by positivity) he).trans
        (le_add_of_nonneg_left zero_le_one))
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))]
    exact div_le_div₀ (zero_le_one.trans (heightLog_one h.ht.le)) hh
      (by positivity) (Nat.cast_le.mpr hn)
  apply (sum_le_sum hh).trans_eq
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*R-R=R by omega]
  field_simp

theorem block_norm_sq (h : ShiftScale a T x) (hg : ShiftWindow g C) (hr : 0 < R)
    (hs : (shiftedSupport a T x R).Nonempty) :
    ‖shiftedBlock g a T x R‖^2 ≤
      ((heightLog T)^2/R)*(822*(8*C)^2*(T/sieveGain T)*(T*R/x*(heightLog T)^5)) := by
  let f (n : ℕ) := (↑(Λ n/(n:ℝ)):ℂ)
  let z := shiftedInner g a T x R
  have h₁ : ‖shiftedBlock g a T x R‖ ≤ ∑ n ∈ Ico R (2*R), ‖f n‖ * ‖z n‖ :=
    norm_sum_le_of_le _ fun _ _ => (norm_mul _ _).le
  apply (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact mul_le_mul (prime_weight_bound h hr hs) (inner_bound h hg hr hs)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem block_norm (h : ShiftScale a T x) (hg : ShiftWindow g C) (hr : 0 < R) :
    Real.sqrt x / T * ‖shiftedBlock g a T x R‖ ≤
      230*C*(heightLog T)^4 / Real.sqrt (sieveGain T) := by
  have hc := hg.nonneg
  have ht := zero_lt_one.trans h.ht
  have hx := h.pos
  have hv := zero_lt_one.trans_le (sieveGain_one h.ht.le)
  have hl := heightLog_one h.ht.le
  by_cases hs : (shiftedSupport a T x R).Nonempty
  case neg =>
    have he := not_nonempty_iff_eq_empty.mp hs
    simp only [shiftedBlock,shiftedInner,he,sum_empty,mul_zero,sum_const_zero,norm_zero]
    positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,Real.sq_sqrt hx.le,div_pow,Real.sq_sqrt hv.le]
  apply (mul_le_mul_of_nonneg_left (block_norm_sq h hg hr hs) (by positivity : 0 ≤ x/T^2)).trans
  calc
    _ = 52608*C^2*(heightLog T)^7 / sieveGain T := by field_simp; ring
    _ ≤ 52900*C^2*(heightLog T)^8 / sieveGain T :=
      div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (by norm_num : (52608:ℝ) ≤ 52900) (sq_nonneg C))
        (pow_le_pow_right₀ hl (by norm_num)) (by positivity) (by positivity)) hv.le
    _ = _ := by ring

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleShift
section
noncomputable section

open Filter Finset StrictPCE.SmoothLift StrictPCE.Reciprocal

open ArithmeticFunction hiding log

open scoped Classical Topology

namespace StrictPCE.Coefficient.Rectangle

theorem dyadic_n_sum (f : ℕ → ℂ) (E : ℕ) :
    (∑ n ∈ Ico 1 (2^E), f n) =
      ∑ j ∈ range E, ∑ n ∈ Ico (2^j) (2*2^j), f n := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [sum_range_succ,← ih,pow_succ',sum_Ico_consecutive f
      (one_le_pow₀ (by norm_num)) (Nat.le_mul_of_pos_left _ (by norm_num))]

variable {g : ℝ → ℝ} {C a T x : ℝ}

theorem shift_vanishes (h : ShiftScale a T x) (hs : tsupport g ⊆ Set.Icc a 1)
    {i : Pair} (hi : i ∈ support T) (n : ℕ) (hn : n ∉ Ico 1 (2^(sieveDepth T))) :
    shiftedTerm g T (shiftedFreq x i) n = 0 := by
  by_cases hp : n = 0
  · simp [shiftedTerm,hp]
  have hh : g (2*Real.pi*(shiftedFreq x i/n)/T) = 0 := by
    by_contra hv
    have hm := h.active_length hi (h.window_range (Nat.pos_of_ne_zero hp) hi hs hv).1
    have hu : (n:ℝ) ≤ lengthLimit T :=
      ((le_mul_of_one_le_left (Nat.cast_nonneg _) (sieveGain_one h.ht.le)).trans hm).trans
        (le_mul_of_one_le_right (zero_le_one.trans h.ht.le) (Real.one_le_sqrt.mpr h.ht.le))
    have he : n ≤ hbLength T := Nat.le_floor hu
    exact hn (mem_Ico.mpr ⟨Nat.pos_of_ne_zero hp,he.trans_lt (depth_gt T)⟩)
  rw [shiftedTerm,hh,mul_zero,Complex.ofReal_zero,zero_mul]

theorem shiftedPrime_cut (h : ShiftScale a T x) (hs : tsupport g ⊆ Set.Icc a 1)
    {i : Pair} (hi : i ∈ support T) :
    shiftedPrime g T (shiftedFreq x i) =
      ∑ n ∈ Ico 1 (2^(sieveDepth T)), shiftedTerm g T (shiftedFreq x i) n :=
  tsum_eq_sum (shift_vanishes h hs hi)

theorem active_sum (h : ShiftScale a T x) (hs : tsupport g ⊆ Set.Icc a 1)
    {R n : ℕ} (hr : 0 < R) (hn : n ∈ Ico R (2*R)) :
    (∑ i ∈ support T, (principal i.1:ℂ) * shiftedTerm g T (shiftedFreq x i) n) =
      ↑(Λ n / (n:ℝ)) * shiftedInner g a T x R n := by
  have h₁ (i : Pair) (hi : i ∈ support T) (he : i ∉ shiftedSupport a T x R) :
      (principal i.1:ℂ) * shiftedTerm g T (shiftedFreq x i) n = 0 := by
    have hm : g (2*Real.pi*(shiftedFreq x i/n)/T) = 0 :=
      Classical.byContradiction fun hw => he (h.mem_active hr hn hi hs hw)
    rw [shiftedTerm,hm,mul_zero,Complex.ofReal_zero,zero_mul,mul_zero]
  have hu : shiftedSupport a T x R ⊆ support T := filter_subset _ _
  rw [← sum_subset hu h₁,shiftedInner,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [shiftedTerm,weightedWave,shiftedWindow,StrictPCE.Reciprocal.wave,StrictPCE.Reciprocal.phase,
    Complex.ofReal_mul,
    mul_comm Complex.I]
  ring

theorem shiftedMain_blocks (h : ShiftScale a T x) (hs : tsupport g ⊆ Set.Icc a 1) :
    shiftedMain g T x = ∑ j ∈ range (sieveDepth T), shiftedBlock g a T x (2^j) := by
  calc
    _ = ∑ i ∈ support T, ∑ n ∈ Ico 1 (2^(sieveDepth T)),
        (principal i.1:ℂ) * shiftedTerm g T (shiftedFreq x i) n := by
      refine sum_congr rfl fun i hi => ?_
      change (principal i.1:ℂ) * shiftedPrime g T (shiftedFreq x i) = _
      rw [shiftedPrime_cut h hs hi,mul_sum]
    _ = _ := by
      rw [sum_comm,dyadic_n_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun n hn => ?_
      exact active_sum h hs (by positivity) hn

def shiftedLoss (C T : ℝ) := (sieveDepth T:ℝ) * (230*C*(heightLog T)^4)

theorem shiftedMain_bound (h : ShiftScale a T x) (hs : tsupport g ⊆ Set.Icc a 1)
    (hg : ShiftWindow g C) :
    Real.sqrt x/T * ‖shiftedMain g T x‖ ≤ shiftedLoss C T / Real.sqrt (sieveGain T) := by
  have ht := zero_lt_one.trans h.ht
  rw [shiftedMain_blocks h hs]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (by positivity : 0 ≤ Real.sqrt x/T)).trans
  rw [mul_sum]
  apply (sum_le_sum fun j (_ : j ∈ range (sieveDepth T)) =>
    block_norm h hg (R := 2^j) (by positivity)).trans_eq
  rw [sum_const,nsmul_eq_mul,card_range,shiftedLoss,← mul_div_assoc]

theorem shiftedLoss_limit (C : ℝ) :
    Tendsto (fun T => shiftedLoss C T / Real.sqrt (sieveGain T)) atTop (𝓝 0) := by
  have h : Subpower (shiftedLoss C) := Subpower.depth.mul
    ((Subpower.const (230*C)).mul (Subpower.log_height.pow 4))
  apply (h (1/480) (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [sieveGain,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le]
  norm_num

theorem shifted_arithmetic_of_scale {X : ℝ → ℝ} (h : ∀ᶠ T in atTop, ShiftScale a T (X T))
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ Set.Icc a 1) :
    Tendsto (fun T => Real.sqrt (X T)/T * ‖shiftedMain g T (X T)‖) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := shiftWindow_exists hg hs
  apply squeeze_zero' _ _ (shiftedLoss_limit C)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    positivity
  · exact h.mono fun _ hT => shiftedMain_bound hT hs hC

theorem translated_arithmetic {a δ : ℝ} (ha : 0 < a)
    (hδ : δ ∈ Set.Icc (0:ℝ) (1/6)) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ Set.Icc a 1) :
    TranslatedArithmetic g δ :=
  shifted_arithmetic_of_scale (shiftScale_eventually ha hδ) hg hs

end StrictPCE.Coefficient.Rectangle
end
end

-- integration.FirstStrict
section
noncomputable section

open Real Filter MeasureTheory Set

open scoped Topology

open StrictPCE.Curved StrictPCE.Mellin

namespace StrictPCE.Coefficient.Rectangle

variable {δ : ℝ}

theorem translated_twist (hRH : RiemannHypothesis) (w : Window)
    (hδ : δ ∈ Icc (0:ℝ) (1/6)) : TranslatedTwist w.g xiOrdinate xiCount δ := by
  obtain ⟨B,hB,h⟩ := w.reciprocal_twist hRH
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),h] with T hT he
  intro i hi
  obtain ⟨hl,hu⟩ := translated_height hT hδ hi
  exact he _ hl hu

theorem smooth_translate (hRH : RiemannHypothesis) (w : Window)
    (hδ : δ ∈ Icc (0:ℝ) (1/6)) :
    Tendsto (fun T => translate (xiCount T) (unitPhase xiOrdinate δ T)
      (cutoff w.g xiOrdinate T) (test xiOrdinate T)) atTop (𝓝 0) :=
  translate_tendsto Poisson.xiCount_limit (translated_twist hRH w hδ)
    (translated_arithmetic w.pos hδ (w.smooth.of_le (by norm_num)) (w.supp.trans Ioo_subset_Icc_self))

theorem actual_shift (hRH : RiemannHypothesis) (hδ : δ ∈ Icc (0:ℝ) (1/6)) :
    WindowShift xiOrdinate xiCount δ :=
  fun n => smooth_translate hRH (Window.ofWidth (width_pos n) (width_le n)) hδ

theorem actual_input (hRH : RiemannHypothesis) : FirstInput := by
  apply actual_first_input hRH
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with δ hδ
  exact actual_shift hRH (Ioo_subset_Icc_self hδ) n

theorem strict_both (hRH : RiemannHypothesis) (c : ℝ) :
    ∀ᶠ x in atTop, |primeCount x - (liFromTwo x + c)| <
      (999 / 1000 / (8 * Real.pi)) * √x * log x ∧
      |psiErr x| < (999 / 1000 / (8 * Real.pi)) * √x * (log x)^2 :=
  eventual_of_first hRH c (actual_input hRH)

end StrictPCE.Coefficient.Rectangle
end
end
