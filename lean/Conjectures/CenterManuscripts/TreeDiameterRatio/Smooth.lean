import Conjectures.CenterManuscripts.TreeDiameterRatio.Kernel

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset Filter Topology

namespace TreeRatio
noncomputable section

variable {ρ : ℝ}

def D (ρ : ℝ) := derivSeq (mass ρ)
def Y (ρ : ℝ) : SeqR := fun n => D ρ n / Q ρ n
def B (ρ : ℝ) := unitSeq + bonus ρ

theorem thin_B (h : Critical ρ) : Thin (B ρ) := by
  have hu := thin_bonus h
  refine ⟨fun i => add_nonneg (by simp [unitSeq]; split <;> simp) (hu.nn i),?_,?_⟩
  · have ho : Summable unitSeq := by
      apply summable_of_ne_finset_zero (s := {0})
      intro i hi
      simp only [mem_singleton] at hi
      simp [unitSeq,hi]
    exact ho.add hu.sm
  · apply hu.decay.congr'
    filter_upwards [eventually_gt_atTop 0] with i hi
    simp [B,unitSeq,hi.ne']

theorem D_nn (h : Critical ρ) (n : ℕ) : 0 ≤ D ρ n :=
  mul_nonneg (Nat.cast_nonneg _) (mass_nonneg h n)

theorem Y_nn (h : Critical ρ) (n : ℕ) : 0 ≤ Y ρ n :=
  div_nonneg (D_nn h n) (q_pos h n).le

theorem D_le (h : Critical ρ) (n : ℕ) : D ρ n ≤ cv (B ρ) (Q ρ) n := by
  have hn := (thin_B h).nn
  calc
    _ = S ρ 0 * D ρ (n-0) := by rw [s_zero,one_mul,Nat.sub_zero]
    _ ≤ cv (S ρ) (D ρ) n := by
      exact single_le_sum (f := fun i => S ρ i * D ρ (n-i))
        (fun i _ => mul_nonneg (s_nonneg h i) (D_nn h _)) (mem_range.mpr (Nat.succ_pos _))
    _ = cv (B ρ) (Q ρ - S ρ) n := congrFun (s_identity ρ) n
    _ ≤ _ := by
      rw [cv_right_sub,Pi.sub_apply]
      exact sub_le_self _ (cv_nonneg hn (s_nonneg h) _)

theorem Y_bound (h : Critical ρ) : ∃ C : ℝ, 0 < C ∧ ∀ n, Y ρ n ≤ C := by
  have hb := thin_B h
  obtain ⟨K,hK⟩ := (kernel_bound h hb 1 (by norm_num)).exists
  let U := 1 + (∑ i ∈ range K, B ρ i) * (2*control ρ)
  have hu : ∀ᶠ n in atTop, Y ρ n ≤ U := by
    filter_upwards [eventually_ge_atTop (2*K)] with n hn
    refine (div_le_iff₀ (q_pos h n)).mpr ((D_le h n).trans ?_)
    have sub : range K ⊆ range (n+1) := range_mono (by omega)
    unfold cv U
    rw [← sum_sdiff sub (f := fun i => B ρ i * Q ρ (n-i)),add_mul,mul_assoc, sum_mul]
    exact add_le_add (hK n) (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (q_near h (by have := mem_range.mp hi; omega)) (hb.nn _))
  obtain ⟨C,hC⟩ := (isBoundedUnder_of_eventually_le hu).bddAbove_range
  exact ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n => (hC (Set.mem_range_self n)).trans (le_max_left _ _)⟩

theorem D_tend (h : Critical ρ) : Tendsto (D ρ) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := Y_bound h
  have hu := (q_tend h).const_mul C
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (D_nn h)
    fun n => (div_le_iff₀ (q_pos h n)).mp (hc n)

theorem thin_A (h : Critical ρ) : Thin (mass ρ) := by
  have hs : Summable (mass ρ) := summable_of_sum_range_le (mass_nonneg h) h.le
  refine ⟨mass_nonneg h,hs,?_⟩
  simpa only [D,derivSeq,add_mul,one_mul,add_zero,Pi.add_def] using
    (D_tend h).add hs.tendsto_atTop_zero

theorem mass_relative (h : Critical ρ) :
    Tendsto (fun n => mass ρ n / Q ρ n) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := Y_bound h
  have hu : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall (fun n => div_nonneg (mass_nonneg h n) (q_pos h n).le)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm,← mul_div_assoc]
  exact hc n

theorem q_shift_one (h : Critical ρ) :
    Tendsto (fun n => Q ρ (n-1) / Q ρ n) atTop (𝓝 1) := by
  have hu := (mass_relative h).const_add 1
  rw [add_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he := q_step ρ k
  have hp := q_pos h (k+1)
  change 1 + mass ρ (k+1)/Q ρ (k+1) = Q ρ k/Q ρ (k+1)
  field_simp
  linarith

theorem q_shift (h : Critical ρ) (k : ℕ) :
    Tendsto (fun n => Q ρ (n-k) / Q ρ n) atTop (𝓝 1) := by
  induction k with
  | zero =>
    apply tendsto_const_nhds.congr'
    exact .of_forall fun n => by simp [div_self (q_pos h n).ne']
  | succ k ih =>
    have ht := ((q_shift_one h).comp (tendsto_sub_atTop_nat k)).mul ih
    rw [one_mul] at ht
    apply ht.congr'
    refine .of_forall fun n => ?_
    simp only [Function.comp_apply,Nat.sub_sub]
    exact div_mul_div_cancel₀ (q_pos h (n-k)).ne'

end
end TreeRatio

namespace TreeRatio
noncomputable section

variable {ρ : ℝ} {u v : SeqR}

theorem approx_cv (h : Critical ρ) (hu : Thin u) {C : ℝ} (hc : 0 < C)
    (hv : ∀ n, |v n| ≤ C*Q ρ n) (e : ℝ) (he : 0 < e) :
    ∀ᶠ K in atTop, ∀ᶠ n in atTop,
      |cv u v n / Q ρ n - ∑ i ∈ range K, u i * (v (n-i)/Q ρ (n-i))| ≤ e := by
  filter_upwards [kernel_bound h hu (e/2/C) (by positivity)] with K hk
  have shift (i : ℕ) :
      Tendsto (fun n => u i*v (n-i)/Q ρ n - u i*(v (n-i)/Q ρ (n-i))) atTop (𝓝 0) := by
    have ht := (((q_shift h i).sub_const 1).abs.const_mul (u i*C))
    simp only [sub_self,abs_zero,mul_zero] at ht
    apply Metric.tendsto_nhds.mpr
    intro d hd
    filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    rw [Real.dist_eq,sub_zero]
    refine lt_of_le_of_lt ?_ hn
    have hp := q_pos h n
    have hq := q_pos h (n-i)
    have eq : u i*v (n-i)/Q ρ n - u i*(v (n-i)/Q ρ (n-i)) =
        u i*(v (n-i)/Q ρ (n-i))*(Q ρ (n-i)/Q ρ n-1) := by
      field_simp
    rw [eq,abs_mul,abs_mul,abs_div,abs_of_nonneg (hu.nn i),abs_of_pos hq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mpr (hv _)) (hu.nn i)) (abs_nonneg _)
  have ht := tendsto_finsetSum (range K) (fun i _ => shift i)
  simp only [sum_const_zero,sum_sub_distrib] at ht
  filter_upwards [eventually_ge_atTop K,
    Metric.tendsto_nhds.mp ht (e/2) (by positivity)] with n hn hsmall
  rw [Real.dist_eq,sub_zero,← sum_div,abs_lt] at hsmall
  have sub : range K ⊆ range (n+1) := range_mono (by omega)
  have ht' : |∑ i ∈ range (n+1) \ range K, u i*v (n-i)| ≤ e/2 * Q ρ n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hk n) hc.le
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne',mul_sum] at h1
    refine le_trans (sum_le_sum ?_) h1
    intro i _
    rw [abs_mul,abs_of_nonneg (hu.nn i),mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hv _) (hu.nn i)
  have hp := q_pos h n
  have hs : |(∑ i ∈ range (n+1) \ range K, u i*v (n-i))/Q ρ n| ≤ e/2 := by
    rw [abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr ht'
  rw [cv,← sum_sdiff sub (f := fun i => u i*v (n-i)),add_div,abs_le]
  rw [abs_le] at hs
  constructor <;> linarith

theorem cv_limit (h : Critical ρ) (hu : Thin u) {C : ℝ} (hc : 0 < C)
    (hv : ∀ n, |v n| ≤ C*Q ρ n) {L : ℝ}
    (hl : Tendsto (fun n => v n / Q ρ n) atTop (𝓝 L)) :
    Tendsto (fun n => cv u v n / Q ρ n) atTop (𝓝 ((∑' i, u i)*L)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have he3 : 0 < e/3 := by positivity
  have hs := hu.sm.hasSum.tendsto_sum_nat.mul_const L
  obtain ⟨K,hK,hK'⟩ := ((approx_cv h hu hc hv _ he3).and (Metric.tendsto_nhds.mp hs _ he3)).exists
  have ht := tendsto_finsetSum (range K) fun i _ =>
    (hl.comp (tendsto_sub_atTop_nat i)).const_mul (u i)
  simp only [Function.comp_def,← sum_mul] at ht
  filter_upwards [hK,Metric.tendsto_nhds.mp ht _ he3] with n hn hn'
  rw [Real.dist_eq,abs_lt] at hK' hn' ⊢
  rw [abs_le] at hn
  constructor <;> linarith

theorem S_relative (h : Critical ρ) :
    Tendsto (fun n => S ρ n / Q ρ n) atTop (𝓝 0) := by
  have hu := (thin_S h).decay.const_mul (4*sMass ρ)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => div_nonneg (s_nonneg h n) (q_pos h n).le) ?_
  intro n
  have hv : Real.sqrt ((n:ℝ)+1) ≤ (n:ℝ)+1 :=
    Real.sqrt_le_left (by positivity) |>.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hp := q_pos h n
  have hm : 0 < sMass ρ := by linarith [sMass_ge h]
  rw [div_le_iff₀ hp]
  have hb := (q_lo h n).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hp.le) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hb (s_nonneg h n)]

theorem S_D_limit (h : Critical ρ) :
    Tendsto (fun n => cv (S ρ) (D ρ) n / Q ρ n) atTop (𝓝 (∑' i, B ρ i)) := by
  have ht : Tendsto (fun n => (Q ρ - S ρ) n / Q ρ n) atTop (𝓝 1) := by
    have hh := (S_relative h).const_sub 1
    rw [sub_zero] at hh
    apply hh.congr'
    exact .of_forall fun n => by simp only [Pi.sub_apply,sub_div,div_self (q_pos h n).ne']
  have hb (n : ℕ) : |(Q ρ - S ρ) n| ≤ 1 * Q ρ n := by
    rw [Pi.sub_apply,one_mul,abs_of_nonneg (sub_nonneg.mpr (s_le h n))]
    exact sub_le_self _ (s_nonneg h n)
  have he : cv (S ρ) (D ρ) = cv (B ρ) (Q ρ - S ρ) := s_identity _
  rw [he]
  simpa using cv_limit h (thin_B h) zero_lt_one hb ht

theorem A_D_limit (h : Critical ρ) :
    Tendsto (fun n => Y ρ n - cv (mass ρ) (D ρ) n / Q ρ n) atTop (𝓝 0) := by
  obtain ⟨C,hc,hb⟩ := Y_bound h
  have hm (n : ℕ) : |mass ρ n| ≤ C * Q ρ n := by
    rw [abs_of_nonneg (mass_nonneg h n)]
    by_cases hn : n = 0
    · subst n; rw [mass_zero]; exact mul_nonneg hc.le (q_pos h 0).le
    have hu := (div_le_iff₀ (q_pos h n)).mp (hb n)
    exact le_trans (le_mul_of_one_le_left (mass_nonneg h n)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn : (1:ℝ) ≤ n)) hu
  have ht := cv_limit h (thin_B h) hc hm (mass_relative h)
  rw [mul_zero] at ht
  apply ht.congr'
  refine .of_forall fun n => ?_
  have he : D ρ n = cv (mass ρ) (D ρ) n + cv (B ρ) (mass ρ) n := by
    rw [cv_comm (mass ρ)]
    exact congrFun (euler ρ) n
  change cv (B ρ) (mass ρ) n / Q ρ n = Y ρ n - cv (mass ρ) (D ρ) n / Q ρ n
  rw [Y,he,add_div,add_sub_cancel_left]

end
end TreeRatio

namespace TreeRatio
noncomputable section

variable {ρ : ℝ}

theorem damping (h : Critical ρ) :
    ∃ t : ℝ, 0 < t ∧ ∀ K : ℕ,
      (∑ i ∈ range K, |mass ρ (i+1) - t*S ρ (i+1)|) ≤ 1+t/2 := by
  have hs := (s_summable h).hasSum.tendsto_sum_nat
  obtain ⟨k,hk⟩ := (hs.eventually
    (lt_mem_nhds (show (∑' i, S ρ i) - 1/2 < ∑' i, S ρ i by linarith))).exists
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ range k, t*S ρ (i+1) < mass ρ (i+1) := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    exact (continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using mass_pos h i))
  have ho : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hp,hsmall⟩ := (ho.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,hp,fun K => ?_⟩
  have hw : (∑ i ∈ range K, mass ρ (i+1)) ≤ 1 := mass_bound
    (fun i => mass_nonneg h (i+1)) (weight_mass h.tend) _
  have htail : (∑ i ∈ (range K).filter (fun i => k ≤ i), S ρ (i+1)) ≤ 1/2 := by
    let T := (range K).filter (fun i => k ≤ i)
    have hd : Disjoint (range k) T := by
      rw [disjoint_left]
      exact fun i hi h' => ((mem_range.mp hi).not_ge (mem_filter.mp h').2)
    have hq := (s_summable h).sum_le_tsum (range k ∪ T) (fun i _ => s_nonneg h i)
    rw [sum_union hd] at hq
    refine (sum_le_sum (g := S ρ) (fun i _ => (s_dec h).antitone (Nat.le_succ i))).trans ?_
    change (∑ i ∈ T, S ρ i) ≤ _
    linarith
  have hterm (i : ℕ) : |mass ρ (i+1) - t*S ρ (i+1)| ≤
      mass ρ (i+1) + t*(if k ≤ i then S ρ (i+1) else 0) := by
    have hi := mass_pos h i
    have hn := mul_nonneg hp.le (s_nonneg h (i+1))
    rw [abs_le]
    split
    · constructor <;> linarith
    next hg =>
      have := hsmall i (mem_range.mpr (lt_of_not_ge hg))
      constructor <;> linarith
  refine (sum_le_sum (fun i (_ : i ∈ range K) => hterm i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter]
  linarith only [hw,mul_le_mul_of_nonneg_left htail hp.le]

theorem contract {x : SeqR} {t : ℝ} (ht : 0 < t)
    (hb : ∃ C : ℝ, ∀ i, |x i| ≤ C)
    (hr : ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∃ f : SeqR,
      (∑ i ∈ range K, |f i|) ≤ 1+t/2 ∧
      ∀ᶠ n in atTop, |(1+t)*x n - ∑ i ∈ range K, f i*x (n-(i+1))| ≤ e) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  let L := limsup (fun n => |x n|) atTop
  have hu : atTop.IsBoundedUnder (· ≤ ·) (fun n => |x n|) :=
    ⟨C,eventually_map.mpr (.of_forall hC)⟩
  have hl : L ≤ 0 := by
    by_contra! hp
    let e := (t*L/4)/(2+t)
    have he : 0 < e := by unfold e; positivity
    have heq : e*(2+t) = t*L/4 := div_mul_cancel₀ _ (by positivity)
    have heB : ∀ᶠ n in atTop, |x n| ≤ L+e :=
      (eventually_lt_of_limsup_lt (show L < L+e by linarith) hu).mono fun _ h => h.le
    obtain ⟨K,f,hf,hk⟩ := hr _ he
    have hall : ∀ᶠ n in atTop, ∀ i ∈ range K, |x (n-(i+1))| ≤ L+e :=
      (eventually_all_finset _).mpr fun i _ => (tendsto_sub_atTop_nat _).eventually heB
    have hlim : L ≤ (e+(1+t/2)*(L+e))/(1+t) := by
      apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun n => abs_nonneg (x n)))
      filter_upwards [hall,hk] with n hn h
      have hsum : |∑ i ∈ range K, f i*x (n-(i+1))| ≤ (1+t/2)*(L+e) := by
        refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ L+e)))
        rw [sum_mul]
        apply sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hn i hi) (abs_nonneg _)
      rw [le_div_iff₀ (by positivity : 0 < 1+t),mul_comm,← abs_of_pos (show 0 < 1+t by positivity),
        ← abs_mul]
      rw [abs_le] at h hsum ⊢
      constructor <;> linarith
    rw [le_div_iff₀ (by positivity : 0 < 1+t)] at hlim
    nlinarith
  rw [Metric.tendsto_nhds]
  intro e he
  simp only [Real.dist_eq,sub_zero]
  exact eventually_lt_of_limsup_lt (hl.trans_lt he) hu

def lead (ρ : ℝ) := (∑' i, B ρ i) / sMass ρ

theorem lead_pos (h : Critical ρ) : 0 < lead ρ := by
  have h1 := (thin_B h).sm.sum_le_tsum {0} (fun i _ => (thin_B h).nn i)
  have h2 : (1:ℝ) ≤ ∑' i, B ρ i := by
    simpa [B,unitSeq,bonus_zero] using h1
  exact div_pos (by linarith) (by linarith [sMass_ge h])

theorem Y_limit (h : Critical ρ) : Tendsto (Y ρ) atTop (𝓝 (lead ρ)) := by
  let x : SeqR := fun i => Y ρ i - lead ρ
  let v : SeqR := fun i => D ρ i - lead ρ * Q ρ i
  obtain ⟨C,hc,hb⟩ := Y_bound h
  have hl := lead_pos h
  have hv (n : ℕ) : |v n| ≤ (C+lead ρ)*Q ρ n := by
    have hp := q_pos h n
    have h1 := (div_le_iff₀ hp).mp (hb n)
    unfold v
    rw [abs_le]
    constructor <;> nlinarith [D_nn h n]
  have he (n : ℕ) : v n / Q ρ n = x n := by
    unfold v x Y
    rw [sub_div,mul_div_cancel_right₀ _ (q_pos h n).ne']
  have hx : ∃ M : ℝ, ∀ i, |x i| ≤ M := by
    refine ⟨C+lead ρ,fun i => ?_⟩
    unfold x
    rw [abs_le]
    constructor <;> linarith [Y_nn h i,hb i]
  have hcv (u : SeqR) (n : ℕ) : cv u v n / Q ρ n =
      cv u (D ρ) n / Q ρ n - lead ρ * (cv u (Q ρ) n / Q ρ n) := by
    have hu : cv u v n = cv u (D ρ) n - lead ρ * cv u (Q ρ) n := by
      rw [cv,cv,cv,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold v; ring
    rw [hu,sub_div,mul_div_assoc]
  have hq : Tendsto (fun n => Q ρ n / Q ρ n) atTop (𝓝 1) := by simpa using q_shift h 0
  have hsq := cv_limit h (thin_S h) zero_lt_one
    (fun n => (show |Q ρ n| ≤ 1*Q ρ n by rw [one_mul,abs_of_pos (q_pos h n)])) hq
  have hvs : Tendsto (fun n => cv (S ρ) v n / Q ρ n) atTop (𝓝 0) := by
    have hh := (S_D_limit h).sub (hsq.const_mul (lead ρ))
    have hm : 0 < sMass ρ := by linarith [sMass_ge h]
    change Tendsto _ _ (𝓝 ((∑' i, B ρ i) - lead ρ * (sMass ρ*1))) at hh
    rw [mul_one,lead,div_mul_cancel₀ _ hm.ne',sub_self] at hh
    exact hh.congr' (.of_forall fun n => (hcv (S ρ) n).symm)
  have hva : Tendsto (fun n => x n - cv (mass ρ) v n / Q ρ n) atTop (𝓝 0) := by
    have hh := (A_D_limit h).sub ((S_relative h).const_mul (lead ρ))
    rw [mul_zero,sub_zero] at hh
    have heq : cv (mass ρ) (Q ρ) = Q ρ - S ρ := by
      rw [S,← tails,cv_sub,cv_unit]
      exact (sub_sub_cancel _ _).symm
    apply hh.congr'
    filter_upwards with n
    rw [hcv,heq,Pi.sub_apply,sub_div,div_self (q_pos h n).ne']
    unfold x
    ring
  obtain ⟨t,ht,hts⟩ := damping h
  have hx0 : Tendsto x atTop (𝓝 0) := by
    refine contract ht hx ?_
    intro e he'
    let d := e/(2+2*t)
    have hd : 0 < d := by unfold d; positivity
    have hde : d*(2+2*t) = e := div_mul_cancel₀ _ (by positivity)
    obtain ⟨k,hk,ha,hs⟩ := ((eventually_ge_atTop 1).and
      ((approx_cv h (thin_A h) (by positivity) hv d hd).and
        (approx_cv h (thin_S h) (by positivity) hv d hd))).exists
    obtain ⟨K,rfl⟩ : ∃ K, k = K+1 := ⟨k-1,by omega⟩
    refine ⟨K,fun i => mass ρ (i+1) - t*S ρ (i+1),hts K,?_⟩
    filter_upwards [ha,hs,Metric.tendsto_nhds.mp hva d hd,Metric.tendsto_nhds.mp hvs d hd]
      with n hn hn' va vs
    simp only [he,abs_le] at hn hn'
    rw [sum_range_succ',mass_zero,zero_mul,add_zero] at hn
    rw [sum_range_succ',s_zero,one_mul,Nat.sub_zero] at hn'
    rw [Real.dist_eq,sub_zero,abs_lt] at va vs
    simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    rw [abs_le]
    have h1 := mul_le_mul_of_nonneg_left hn'.1 ht.le
    have h2 := mul_le_mul_of_nonneg_left hn'.2 ht.le
    have h3 := mul_le_mul_of_nonneg_left vs.1.le ht.le
    have h4 := mul_le_mul_of_nonneg_left vs.2.le ht.le
    constructor <;> linarith only [h1,h2,h3,h4,hn,va,hde]
  simpa [x] using hx0.add_const (lead ρ)

end
end TreeRatio
