import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductTight
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Shared

noncomputable section
namespace GPath.PSteps

open MeasureTheory Filter Topology GPathBridge GPathHeat TothPTL
open scoped Classical

variable {d r : ℕ}

def amp (j : J r) (i : Fin r) := Real.sqrt ((j i:ℝ)+1)
def scale (s : Scene d r) (j : J r) (i : Fin r) := Real.sqrt (s.mid j i) / Real.sqrt s.β
def vel (z : Fin r → Y d) (j : J r) (i : Fin r) (k : Fin d) := z i k / amp j i
def innerTime (s : Scene d r) (j : J r) (i : Fin r) (q : Q) :=
  min (s.mid j i) (max 0 ((q.val:ℝ)*s.tm j i - s.h))

lemma mid_pos {s : Scene d r} (hv : s.Valid) (j : J r) (i : Fin r) : 0 < s.mid j i := by
  have hβ : 0 < s.β := zero_lt_one.trans_le hv.1
  unfold Scene.mid Scene.tm
  nlinarith [hv.2.2, Nat.cast_nonneg (α:=ℝ) (j i)]

lemma time_ok {s : Scene d r} (hv : s.Valid) (j : J r) (i : Fin r)
    {m : ℕ} (hm : s.h ≤ s.mid j i / m) : Multi.spaced (s.mid j i) m (innerTime s j i) := by
  intro q
  have hq : 0 ≤ (q.val:ℝ) := by exact_mod_cast q.property.1
  have hu : (q.val:ℝ) ≤ 1 := by exact_mod_cast q.property.2
  have hp := mid_pos hv j i
  have h0 : 0 < s.h := zero_lt_one.trans_le hv.2.1
  refine ⟨le_min hp.le (le_max_left _ _), min_le_left _ _, le_trans ?_ hm⟩
  have h₁ := mul_nonneg hq h0.le
  have h₂ := mul_le_of_le_one_left h0.le hu
  have h₃ := mul_le_of_le_one_left hp.le hu
  have h₄ := mul_nonneg hq hp.le
  rw [abs_le, sub_le_iff_le_add, le_sub_iff_add_le]
  unfold innerTime
  refine ⟨le_min (by linarith) (le_max_of_le_right ?_), min_le_of_right_le (max_le (by linarith) ?_)⟩
  all_goals unfold Scene.mid; linarith

lemma mid_ratio {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0)) (j : J r) (i : Fin r) :
    Tendsto (fun n => (s n).mid j i / (s n).β) atTop (𝓝 ((j i:ℝ)+1)) := by
  have h := (tendsto_const_nhds (x:=(j i:ℝ)+1)).sub (hh.const_mul 2)
  rw [mul_zero,sub_zero] at h
  refine h.congr fun n => ?_
  have hp : 0 < (s n).β := zero_lt_one.trans_le (hv n).1
  simp only [Scene.mid,Scene.tm,sub_div,mul_div_cancel_right₀ _ hp.ne',mul_div_assoc]

lemma mid_top {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hb : Tendsto (fun n => (s n).β) atTop atTop)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0)) (j : J r) (i : Fin r) :
    Tendsto (fun n => (s n).mid j i) atTop atTop := by
  refine (hb.atTop_mul_pos (by positivity) (mid_ratio hv hh j i)).congr fun n => ?_
  have hp : 0 < (s n).β := zero_lt_one.trans_le (hv n).1
  exact mul_div_cancel₀ _ hp.ne'

lemma inner_spaced {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0)) (j : J r) (i : Fin r)
    {m : ℕ} (hm : 0 < m) :
    ∀ᶠ n in atTop, Multi.spaced ((s n).mid j i) m (innerTime (s n) j i) := by
  have h := (mid_ratio hv hh j i).div_const (m:ℝ)
  filter_upwards [hh.eventually_lt h (by positivity)] with n hn
  apply time_ok (hv n)
  have hp : 0 < (s n).β := zero_lt_one.trans_le (hv n).1
  rw [div_right_comm] at hn
  exact (div_le_div_iff_of_pos_right hp).mp hn.le

lemma scale_limit {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0)) (j : J r) :
    Tendsto (fun n => scale (s n) j) atTop (𝓝 (amp j)) := by
  refine tendsto_pi_nhds.mpr fun i => (mid_ratio hv hh j i).sqrt.congr fun n => ?_
  exact Real.sqrt_div (mid_pos (hv n) j i).le _

lemma gap_limit {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0)) {z : Fin r → Y d}
    (hz : ∀ i k, Tendsto (fun n => (s n).off i k) atTop (𝓝 (z i k)))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) {j : J r}
    (ω : ∀ n, (s n).I.Ω) (hg : ∀ᶠ n in atTop, (s n).Good j (η n) (ω n))
    (i : Fin r) (k : Fin d) :
    Tendsto (fun n => (((s n).gap (ω n) i k):ℝ)/Real.sqrt ((s n).mid j i))
      atTop (𝓝 (vel z j i k)) := by
  have hc : Tendsto (fun n => (((s n).gap (ω n) i k):ℝ)/Real.sqrt ((s n).β) -
      (s n).off i k) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => 2*η n) atTop (𝓝 0) := by simpa using hη.const_mul 2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hg] with n hn
    obtain ⟨hl,hr,_⟩ := hn i
    have hβ : 0 < (s n).β := zero_lt_one.trans_le (hv n).1
    simp only [Real.norm_eq_abs,Scene.off,Scene.gap,Pi.sub_apply,Int.cast_sub,← sub_div,
      abs_div,abs_of_pos (by positivity : 0 < Real.sqrt (s n).β)]
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt (s n).β),abs_le]
    constructor <;> linarith [abs_le.mp (hl k),abs_le.mp (hr k)]
  have hd := hc.add (hz i k)
  rw [zero_add] at hd
  have hp : 0 < amp j i := by unfold amp; positivity
  refine (hd.div (tendsto_pi_nhds.mp (scale_limit hv hh j) i) hp.ne').congr fun n => ?_
  have hβ : 0 < (s n).β := zero_lt_one.trans_le (hv n).1
  simp only [Pi.div_apply,sub_add_cancel,scale]
  exact div_div_div_cancel_right₀ (by positivity : Real.sqrt (s n).β ≠ 0) _ _

end GPath.PSteps
end
