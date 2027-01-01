import Conjectures.EdgePublic.FerroHalfCircleClockTail.GapShift
noncomputable section
namespace FTOD.HC.Gap
open Filter Finset Equiv Matrix NormedSpace EndWindow.Last
open scoped Classical Topology Matrix.Norms.L2Operator

variable {l : ℕ}


def coeff (s : ℝ) (n : ℕ) := s^n / (n.factorial:ℝ)

def Sum (s : ℝ) (G : ℕ → W l → ℝ) (w : W l) (a : ℝ) :=
  HasSum (fun n => coeff s n * G n w) a

lemma ker_hasSum {A I : Type} [Fintype A] [DecidableEq A]
    (d : I → A → A) (D : Finset I) (F : A → ℝ) (s : ℝ) (x : A) :
    HasSum (fun n => coeff s n * (gen d D ^ n *ᵥ F) x) (runKer d D s F x) := by
  let M := s • gen d D
  have he : HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹) • M^n) (exp M) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).hasSum
  have h := hasSum_sum (s := (univ : Finset A)) fun y _ =>
    (Pi.hasSum.mp (Pi.hasSum.mp he x) y).mul_right (F y)
  refine h.congr_fun fun n => ?_
  simp only [coeff,M,smul_pow,Matrix.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma sum_runs (D : Finset (E l)) (F : W l → ℝ) (s : ℝ) (w : W l) :
    Sum s (runs D F) w (runKer tick D s F w) :=
  ker_hasSum tick D F s w

lemma sum_univ (F : W l → ℝ) (s : ℝ) :
    Sum s (runs univ F) (zeroW l) (∑ w, ker l s w * F w) :=
  sum_runs _ _ _ _

lemma sum_mark {s c : ℝ} {G : ℕ → W l → ℝ} {w : W l}
    (h : Sum s G w c) : Sum s (mark G) w (s*c) := by
  unfold Sum at *
  rw [← hasSum_nat_add_iff' 1,sum_range_one,mark_zero,mul_zero,sub_zero]
  refine (h.mul_left s).congr_fun fun n => ?_
  rw [mark_succ,coeff,coeff,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hh : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

lemma sum_shadow (x : X l) (F : W l → ℝ) (s : ℝ)
    (h0 : ∀ w, Clear x w → F w + s * F (tick (x,0) w) = 0) :
    Sum s (shadow x F) (zeroW l) 0 := by
  let G w := F (tick (x,0) w)
  have hclear : Clear x (zeroW l) := ⟨notMem_empty _, rfl, rfl⟩
  have hc (n : ℕ) :
      runs (far x) F n (zeroW l) = -s * runs (far x) G n (zeroW l) := by
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left (clear_cancel x s F h0 n _ hclear)
  have hg := sum_runs (far x) G s (zeroW l)
  have hm := sum_mark hg
  unfold Sum at *
  have h := (hg.mul_left (-s)).add hm
  rw [neg_mul,neg_add_cancel] at h
  refine h.congr_fun fun n => ?_
  rw [shadow,hc]
  unfold G
  ring

lemma sum_cost (U : W l → ℝ) (s : ℝ) :
    Sum s (cost s U) (zeroW l) (2664*s^2 * ∑ w, ker l s w * U w) := by
  have h := sum_mark (sum_univ U s)
  have h' := sum_mark h
  unfold Sum at *
  have hz := (h'.mul_left 2592).add (h.mul_left (72*s))
  rw [show 2664*s^2 * ∑ w, ker l s w * U w =
    2592 * (s*(s*∑ w, ker l s w * U w)) + 72*s*(s*∑ w, ker l s w * U w) by ring]
  refine hz.congr_fun fun n => ?_
  rw [cost]
  ring

end FTOD.HC.Gap
