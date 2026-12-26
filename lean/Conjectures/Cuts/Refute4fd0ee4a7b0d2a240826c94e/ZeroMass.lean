import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Formula

noncomputable section
namespace Quarter
open MeasureTheory Complex Finset
open scoped Classical
open Conjectures.TriangleLogSaving.Pv06.ExplicitKernel
open AnalyticNumberTheory.RiemannZeta

def decay (d : ℤ) : ℝ := 1 / (1+|(d:ℝ)|)^((3:ℝ)/2)
lemma decay_pos (d : ℤ) : 0 < decay d := by unfold decay; positivity

lemma decay_sum : Summable decay := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr (by norm_num)
  apply Summable.of_nat_of_neg <;> apply h.congr <;> intro n <;>
    simp [decay,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),add_comm]

lemma height_min (t : ℝ) : 1/2 ≤ Real.log (2+|t|) := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by linarith [abs_nonneg t] : 2 ≤ 2+|t|)
  linarith [Real.log_two_gt_d9]

lemma log_shift (t : ℝ) (d : ℤ) :
    Real.log (|((d+⌊t⌋:ℤ):ℝ)|+2) ≤ 7 * Real.log (2+|t|) * Real.sqrt (1+|(d:ℝ)|) := by
  let D := 1+|(d:ℝ)|
  have hd : 1 ≤ D := by unfold D; linarith [abs_nonneg (d:ℝ)]
  have hd0 : 0 < D := by linarith
  have hf : |(⌊t⌋:ℝ)| ≤ |t|+1 := by
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one t,neg_le_abs t],
      by linarith [Int.floor_le t,le_abs_self t]⟩
  have harg : |((d+⌊t⌋:ℤ):ℝ)|+2 ≤ (2+|t|)*(2*D) := by
    rw [Int.cast_add]
    unfold D
    nlinarith [abs_add_le (d:ℝ) (⌊t⌋:ℝ),abs_nonneg t,abs_nonneg (d:ℝ)]
  apply (Real.log_le_log (by positivity) harg).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hd0.ne']
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hd0)
  rw [Real.log_sqrt hd0.le] at h1
  have hs : 1 ≤ Real.sqrt D := by simpa using Real.sqrt_le_sqrt hd
  change _ ≤ _ * Real.sqrt D
  nlinarith [height_min t,Real.log_two_lt_d9]

lemma zero_piece {X : ℝ} (hX : 1 ≤ X) (hRH : RiemannHypothesis)
    {s z : ℂ} (hs : 0 ≤ s.re) (hz : z ∈ CriticalStripZeros)
    (d : ℤ) (hd : ⌊z.im⌋ - ⌊s.im⌋ = d) :
    ‖V X s z‖ ≤ X^(1/2-s.re) * (4800 / (1+|(d:ℝ)|)^2) := by
  have hz' := root_re hRH hz
  have h : |(d:ℝ)| ≤ ‖z-s‖+1 := by
    rw [←hd,Int.cast_sub]
    have hi := abs_le.mp (abs_im_le_norm (z-s))
    rw [sub_im] at hi
    exact abs_le.mpr ⟨by linarith [hi.1,Int.floor_le s.im,Int.lt_floor_add_one z.im],
      by linarith [hi.2,Int.floor_le z.im,Int.lt_floor_add_one s.im]⟩
  rw [V_norm (by linarith : 0 < X),hz']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (W_bound (z:=z-s) (by rw [sub_re,hz']; linarith)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 1+|(d:ℝ)|)
    (by linarith [norm_nonneg (z-s)] : 1+|(d:ℝ)| ≤ 2 * (1+‖z-s‖)) 2]

lemma decay_rw (d : ℤ) : Real.sqrt (1+|(d:ℝ)|) / (1+|(d:ℝ)|)^2 = decay d := by
  have hd : 0 < 1+|(d:ℝ)| := by positivity
  rw [Real.sqrt_eq_rpow,←Real.rpow_two,←Real.rpow_sub hd,decay,one_div ((1+|(d:ℝ)|)^((3:ℝ)/2)),←Real.rpow_neg hd.le]
  congr 1; norm_num

lemma zero_sum (hRH : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ B : ℝ, 0 < B ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {s : ℂ}, 0 ≤ s.re →
    ‖∑' n, V X s (Z.zero n)‖ ≤ B * X^(1/2-s.re) * Real.log (2+|s.im|) := by
  obtain ⟨C,hC,hcount⟩ := unitBlock_card_le Z hRH
  have hd : 0 < ∑' d : ℤ, decay d := decay_sum.tsum_pos (fun d => (decay_pos d).le) 0 (decay_pos 0)
  refine ⟨33600*C*(∑' d, decay d),by positivity,?_⟩
  intro X hX s hs
  have hX0 : 0 < X := by linarith
  have hl : 0 < Real.log (2+|s.im|) := by linarith [height_min s.im]
  have hsum := (explicit_twist Z hX hs).2.1.norm
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply hsum.tsum_le_of_sum_le
  intro S
  let f := fun n => ⌊(Z.zero n).im⌋ - ⌊s.im⌋
  let a := 33600*C * X^(1/2-s.re) * Real.log (2+|s.im|)
  have ha : 0 ≤ a := by unfold a; positivity
  have hor : ∀ n ∈ S, f n ∈ S.image f := fun n h => mem_image_of_mem _ h
  rw [←sum_fiberwise_of_maps_to hor]
  calc
    _ ≤ ∑ d ∈ S.image f, a * decay d := by
      refine sum_le_sum fun d _ => ?_
      let T := S.filter (fun n => f n = d)
      let m := d + ⌊s.im⌋
      have ht : T ⊆ unitBlock Z m := by
        intro n hn
        have he : ⌊(Z.zero n).im⌋ = m := sub_eq_iff_eq_add.mp (mem_filter.mp hn).2
        rw [mem_unitBlock_iff,←he]
        exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
      have hcard : (T.card:ℝ) ≤ C * (7 * Real.log (2+|s.im|) * Real.sqrt (1+|(d:ℝ)|)) :=
        le_trans (by exact_mod_cast card_le_card ht : (T.card:ℝ) ≤ ((unitBlock Z m).card:ℝ))
          ((hcount m).trans (mul_le_mul_of_nonneg_left (log_shift s.im d) hC.le))
      calc
        _ ≤ ∑ _n ∈ T, X^(1/2-s.re) * (4800 / (1+|(d:ℝ)|)^2) :=
           sum_le_sum fun n hn => zero_piece hX hRH hs (Z.mem_strip n) d (mem_filter.mp hn).2
        _ ≤ C * (7 * Real.log (2+|s.im|) * Real.sqrt (1+|(d:ℝ)|)) *
            (X^(1/2-s.re) * (4800 / (1+|(d:ℝ)|)^2)) := by
           rw [sum_const,nsmul_eq_mul]
           exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = a * decay d := by rw [←decay_rw]; unfold a; ring
    _ ≤ _ := by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (decay_sum.sum_le_tsum _ fun d _ => (decay_pos d).le) ha).trans_eq
        (by unfold a; ring)
end Quarter
