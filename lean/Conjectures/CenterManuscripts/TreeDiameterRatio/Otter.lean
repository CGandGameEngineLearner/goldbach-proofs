import Conjectures.CenterManuscripts.TreeDiameterRatio.Smooth

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Filter Topology Finset

namespace TreeRatio
noncomputable section

variable {ρ : ℝ}

theorem sums_B (h : Critical ρ) : 1 ≤ ∑' i, B ρ i := by
  have h1 := (thin_B h).sm.sum_le_tsum {0} (fun i _ => (thin_B h).nn i)
  simpa [B,unitSeq,bonus_zero] using h1

theorem thin_DB (h : Critical ρ) : Thin (derivSeq (B ρ)) := by
  have h1 : Summable (derivSeq (B ρ)) := by
    have eq : derivSeq (B ρ) = fun n : ℕ => (n:ℝ)^1 * bonus ρ n := by
      funext i
      by_cases he : i = 0
      · simp [he,derivSeq]
      simp [derivSeq,B,unitSeq,he]
    rw [eq]
    exact bonus_summable h 1
  refine ⟨fun i => mul_nonneg (Nat.cast_nonneg _) ((thin_B h).nn _),h1,?_⟩
  have ht := (bonus_summable h 2).tendsto_atTop_zero.add h1.tendsto_atTop_zero
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [derivSeq,B,Pi.add_apply,unitSeq,ite_eq_right hn.ne']
  ring

def freeMass (ρ : ℝ) (n : ℕ) := total n * ρ^n

def freeLead (ρ : ℝ) := (∑' i, B ρ i)*lead ρ

theorem freeLead_pos (h : Critical ρ) : 0 < freeLead ρ :=
  mul_pos (by linarith [sums_B h]) (lead_pos h)

theorem diag_bound (h : Critical ρ) (n : ℕ) : (diagonal n : ℝ)*ρ^n ≤ (3/4:ℝ)^n := by
  have hp := h.pos
  unfold diagonal
  split
  next he =>
    obtain ⟨d,rfl⟩ := he
    have hu := (coeff_le rn (Nat.lt_succ_self d) hp.le).trans (h.le _)
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),two_mul,pow_add,← mul_assoc]
    exact (mul_le_of_le_one_left (pow_nonneg hp.le _) hu).trans
      (by rw [← two_mul,pow_mul]; exact pow_le_pow_left₀ hp.le (by linarith [h.half]) _)
  next => simp; positivity

theorem diag_limit (h : Critical ρ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * ((diagonal n : ℝ)*ρ^n) / Q ρ n) atTop (𝓝 0) := by
  have hm : 0 < sMass ρ := by linarith [sMass_ge h]
  have hp := h.pos
  have ht := (summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖(3/4:ℝ)‖ < 1 by norm_num)).tendsto_atTop_zero.const_mul (8*sMass ρ)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun n => div_nonneg (by positivity) (q_pos h n).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : Real.sqrt ((n:ℝ)+1) ≤ 2*n :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hq := q_pos h n
  have hu := (q_lo h n).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hq.le) (by positivity))
  rw [div_le_iff₀ hq]
  refine (mul_le_mul_of_nonneg_left (diag_bound h n) (sq_nonneg (n:ℝ))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (n:ℝ)^2*(3/4:ℝ)^n by positivity)]

theorem free_limit (h : Critical ρ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * freeMass ρ n / Q ρ n) atTop (𝓝 (freeLead ρ)) := by
  obtain ⟨C,hc,hb⟩ := Y_bound h
  have hd (n : ℕ) : |D ρ n| ≤ C * Q ρ n := by
    rw [abs_of_nonneg (D_nn h n)]
    exact (div_le_iff₀ (q_pos h n)).mp (hb n)
  have hm (n : ℕ) : |mass ρ n| ≤ C * Q ρ n := by
    by_cases hn : n = 0
    · subst n; rw [mass_zero,abs_zero]; exact mul_nonneg hc.le (q_pos h 0).le
    rw [abs_of_nonneg (mass_nonneg h n)]
    exact le_trans (le_mul_of_one_le_left (mass_nonneg h n)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn : (1:ℝ) ≤ n))
        ((div_le_iff₀ (q_pos h n)).mp (hb n))
  have h1 := cv_limit h (thin_DB h) hc hm (mass_relative h)
  have h2 := cv_limit h (thin_B h) hc hd (Y_limit h)
  have ht := (h1.add h2).add ((diag_limit h).div_const 2)
  rw [mul_zero,zero_add,zero_div,add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  have he : (n:ℝ)*cv (B ρ) (mass ρ) n =
      cv (derivSeq (B ρ)) (mass ρ) n + cv (B ρ) (D ρ) n := by
    rw [cv_comm (B ρ) (D ρ)]
    exact congrFun (cv_deriv (B ρ) (mass ρ)) n
  have hv : (n:ℝ)*remainder (mass ρ) n = cv (B ρ) (mass ρ) n + cv (B ρ) (mass ρ) n :=
    congrFun (derivative_remainder ρ) n
  change cv (derivSeq (B ρ)) (mass ρ) n / Q ρ n + cv (B ρ) (D ρ) n / Q ρ n +
    (n:ℝ)^2 * ((diagonal n:ℝ)*ρ^n) / Q ρ n / 2 = _
  rw [← add_div,← he,div_right_comm,← add_div]
  unfold freeMass
  congr 1
  linarith only [congrArg (fun x => (n:ℝ)*x) hv,
    congrArg (fun x => (n:ℝ)^2*x) (normalized_free ρ n)]

theorem order_shift (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ) / (↑(n-k) : ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (k:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := (ht.const_sub 1).inv₀ (by norm_num)
  rw [sub_zero,inv_one] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  simp only [Nat.cast_sub hn.le]
  rw [← div_self hp.ne',← sub_div,inv_div]

theorem total_shift (h : Critical ρ) (k : ℕ) :
    Tendsto (fun n => total (n-k)/total n) atTop (𝓝 (ρ^k)) := by
  have hf := free_limit h
  have ht := ((((hf.comp (tendsto_sub_atTop_nat k)).div hf (freeLead_pos h).ne').mul
    (q_shift h k)).mul ((order_shift k).pow 2)).mul_const (ρ^k)
  simp only [div_self (freeLead_pos h).ne',one_mul,one_pow] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop k,total_pos] with n hn hx
  have hp := h.pos
  have hq := q_pos h n
  have hq' := q_pos h (n-k)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : 0 < (↑(n-k):ℝ) := by exact_mod_cast (show 0 < n-k by omega)
  simp only [Pi.div_apply,Function.comp_apply,freeMass]
  have he : ρ^(n-k)*ρ^k = ρ^n := by rw [← pow_add,Nat.sub_add_cancel hn.le]
  rw [← he]
  field_simp

structure Estimates (ρ C : ℝ) : Prop where
  one : 1 ≤ C
  ra : ∀ n : ℕ, (n:ℝ)*mass ρ n ≤ C*Q ρ n
  fa : ∀ n : ℕ, (n:ℝ)^2*freeMass ρ n ≤ C*Q ρ n
  fb : ∀ᶠ n in atTop, Q ρ n ≤ C*((n:ℝ)^2*freeMass ρ n)
  avg : 2*control ρ ≤ C
  rad : 4*sMass ρ ≤ C

theorem free_nn (h : Critical ρ) (n : ℕ) : 0 ≤ freeMass ρ n := by
  have := h.pos
  unfold freeMass total
  positivity

theorem estimates (h : Critical ρ) : ∃ C, Estimates ρ C := by
  obtain ⟨a,_,ha⟩ := Y_bound h
  have ht := free_limit h
  obtain ⟨b,hb⟩ := ht.isBoundedUnder_le.bddAbove_range
  let c := freeLead ρ / 2
  have hc : 0 < c := half_pos (freeLead_pos h)
  let C := max (max (max a b) (max (1/c) 1)) (max (2*control ρ) (4*sMass ρ))
  have h1 : a ≤ C := by unfold C; grind
  have h2 : b ≤ C := by unfold C; grind
  have h3 : 1/c ≤ C := by unfold C; grind
  refine ⟨C,by unfold C; grind, ?_,?_,?_,by unfold C; grind,by unfold C; grind⟩
  · intro n
    exact (div_le_iff₀ (q_pos h n)).mp ((ha n).trans h1)
  · intro n
    exact (div_le_iff₀ (q_pos h n)).mp ((hb (Set.mem_range_self n)).trans h2)
  · filter_upwards [ht.eventually (lt_mem_nhds (show c < freeLead ρ by unfold c; linarith [freeLead_pos h]))] with n hn
    have he := (lt_div_iff₀ (q_pos h n)).mp hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h3
      (mul_nonneg (sq_nonneg _) (free_nn h n)))
    rw [one_div,le_inv_mul_iff₀ hc]
    exact he.le

end
end TreeRatio
