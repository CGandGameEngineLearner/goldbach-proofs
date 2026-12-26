import Conjectures.TriangleLogSaving.Bh03.Base

noncomputable section
open scoped Classical
open Finset Filter MeasureTheory
namespace BH26

def GoodGrid (u : ℝ) (G : Finset ℕ) : Prop :=
  G ⊆ range (gridSize (T u)) ∧
  (((range (gridSize (T u)) \ G).card : ℝ) ≤ (gridSize (T u):ℝ) / 2^24)

def qpoly (q : ℕ → ℂ) (m : ℕ) (h : ℝ) (w : ℂ) : ℂ :=
  ∑ j ∈ range (m+1), q j * Complex.exp ((((j:ℝ)*h:ℝ):ℂ)*w)

def Packet (P : ℕ → Bool) (α K d H h u t : ℝ) (m : ℕ) : Prop :=
  ∃ (q : ℕ → ℂ) (J₀ : ℂ → ℂ),
   (∑ j ∈ range (m+1), q j) = 1 ∧
   (∑ j ∈ range (m+1), ‖q j‖) ≤ K ∧
   (∀ w : ℂ, -d ≤ w.re → w.re ≤ 3-α/2 → |w.im| ≤ H →
      AnalyticAt ℂ J₀ w ∧ ‖J₀ w‖ ≤ K*(1+u)) ∧
   ∀ y : ℝ, |y| ≤ H →
      let w := ((3-α/2:ℝ):ℂ) + y * Complex.I
      J₀ w = qpoly q m h w * Dir (a P) (((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I + w)

def HighInput (P : ℕ → Bool) (α : ℝ) : Prop :=
  ∃ (m : ℕ) (K d H h : ℝ), 0 < K ∧ 0 < d ∧ d < 1 ∧ 0 < H ∧
   (3-α/2) + (1/8:ℝ)*(3-α/2)^2 < (1/8:ℝ)*H^2 ∧
   ∀ᶠ u : ℝ in atTop, ∃ G : Finset ℕ, GoodGrid u G ∧
    ∀ l ∈ G, Packet P α K d H h u (grid (T u) l) m

theorem abs_lseries {f : ℕ → ℝ} {s : ℂ} (h : Abs f s.re) :
    LSeriesSummable (fun n => (f n : ℂ)) s := by
  apply Summable.of_norm_bounded h
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  · rw [ite_eq_right hn, Complex.norm_real, Real.norm_eq_abs, wt,
      Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), div_eq_mul_inv,
      ← Real.exp_neg, neg_mul, mul_comm s.re]

theorem dir_analytic {f : ℕ → ℝ} {α : ℝ} (h : ∀ r : ℝ, α < r → Abs f r)
    (s : ℂ) (hs : α < s.re) : AnalyticAt ℂ (Dir f) s := by
  apply LSeries_analyticOnNhd
  have hconv := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f := fun n => (f n : ℂ)) (x := α) (fun y hy => abs_lseries (h y hy))
  exact hconv.trans_lt (EReal.coe_lt_coe_iff.mpr hs)

theorem dir_eq_exp {f : ℕ → ℝ} (hf : f 0 = 0) (s : ℂ) :
    Dir f s = ∑' n, (f n:ℂ) * Complex.exp (-s*(Real.log n:ℂ)) := by
  unfold Dir LSeries
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · simp [hn,hf]
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero
    (Nat.cast_ne_zero.mpr hn), div_eq_mul_inv, ← Complex.exp_neg,
    Complex.natCast_log, neg_mul, mul_comm s]

theorem a_zero (P : ℕ → Bool) : a P 0 = 0 := by
  simp [a, primePowers]

theorem a_one (P : ℕ → Bool) : a P 1 = 0 := by
  simp [a, primePowers]

theorem expSmall_zero : ExpSmall (fun _ => 0) := by
  exact ⟨1, one_pos, Eventually.of_forall fun _ => (Real.exp_pos _).le⟩

theorem expSmall_exp {κ : ℝ} (hk : 0 < κ) :
    ExpSmall (fun u => Real.exp (-κ*u)) := by
  exact ⟨κ, hk, Eventually.of_forall fun _ => le_rfl⟩

namespace ExpSmall
variable {f g : ℝ → ℝ}

theorem mono (h : ExpSmall f) (hg : ∀ᶠ u : ℝ in atTop, g u ≤ f u) : ExpSmall g := by
  obtain ⟨κ, hκ, he⟩ := h
  exact ⟨κ, hκ, (hg.and he).mono fun _ h' => h'.1.trans h'.2⟩

theorem const_mul (h : ExpSmall f) {c : ℝ} (hc : 0 ≤ c) :
    ExpSmall (fun u => c * f u) := by
  obtain ⟨κ, hκ, he⟩ := h
  refine ⟨κ/2, by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (c/(κ/2))] with u hu hcu
  have hce : c ≤ Real.exp (κ/2*u) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h' := (div_le_iff₀ (by positivity : 0 < κ/2)).mp hcu
    nlinarith
  exact (mul_le_mul_of_nonneg_left hu hc).trans <|
    (mul_le_mul_of_nonneg_right hce (Real.exp_pos _).le).trans <|
      by rw [← Real.exp_add]; apply le_of_eq; congr 1; ring

theorem add (hf : ExpSmall f) (hg : ExpSmall g) : ExpSmall (fun u => f u + g u) := by
  obtain ⟨k, hk, hf⟩ := hf
  obtain ⟨l, hl, hg⟩ := hg
  apply ((expSmall_exp (lt_min hk hl)).const_mul (by norm_num : (0:ℝ) ≤ 2)).mono
  filter_upwards [hf, hg, eventually_ge_atTop (0:ℝ)] with u hu hv h0
  rw [two_mul]
  exact add_le_add (hu.trans <| Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left k l)) h0))
    (hv.trans <| Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right k l)) h0))

theorem id_mul (h : ExpSmall f) : ExpSmall (fun u => u * f u) := by
  obtain ⟨κ, hκ, he⟩ := h
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (κ/2)
    (by positivity)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  refine ⟨κ/2, by positivity, ?_⟩
  filter_upwards [he, hl, eventually_ge_atTop (0:ℝ)] with u hu hh h0
  simp only [Real.rpow_one] at hh
  calc
    u * f u ≤ u * Real.exp (-κ*u) := mul_le_mul_of_nonneg_left hu h0
    _ = u * Real.exp (-(κ/2)*u) * Real.exp (-(κ/2)*u) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hh.le

end ExpSmall
end BH26
