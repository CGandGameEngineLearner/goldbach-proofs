import Conjectures.Cuts.Refute92d1305f419496a992206c8f.WeightBase
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Size
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Cross

-- Uses our verified GR05 prime and roughness weights through WeightBase.
open Finset Real
open scoped Classical
noncomputable section
namespace AsymG
open Crown

private theorem bandLog {n x : ℕ} (hx : x ∈ band n) :
    0 ≤ log x ∧ log x ≤ log n ∧ log n ≤ 1 + log x := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  unfold AsymG.lo at hl
  unfold hiB at hu
  have hp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  refine ⟨log_nonneg (by exact_mod_cast (show 1 ≤ x by omega)),
    log_le_log hp (by exact_mod_cast (show x ≤ n by omega)), ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : (n:ℝ) ≤ 2*x := by exact_mod_cast (show n ≤ 2*x by omega)
  have h := log_le_log hn h2
  rw [log_mul (by norm_num) hp.ne'] at h
  linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem pairGap {n x y : ℕ} (g : Room n) (hx : x ∈ band n) (hy : y ∈ band n) :
    |1 - log x * log y / (log n)^2| ≤ 2 / log n := by
  obtain ⟨_, h₁, h₂⟩ := bandLog hx
  obtain ⟨h₃, h₄, h₅⟩ := bandLog hy
  have hp : 0 < log n := by rw [g.logeq]; exact pow_pos g.tp _
  have h : log x * log y ≤ (log n)^2 := by
    rw [sq]
    exact mul_le_mul h₁ h₄ h₃ hp.le
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h))]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h₂ h₃, mul_le_mul_of_nonneg_left h₅ hp.le, h₄]

private theorem corrLog (n D : ℕ) (d : ℤ) :
    corr (J n D) (band n) (shifted n D) pw d =
      ∑ x ∈ move n D, ∑ y ∈ core n, if (y:ℤ)-x=d then log x * log y else 0 := by
  unfold corr
  rw [← sum_subset (show move n D ⊆ J n D from filter_subset _ _) (by
    intro x hx h
    have h' : ¬ (x.Prime ∧ clean n (x+D)) := fun hq => h (mem_filter.mpr ⟨hx,hq⟩)
    by_cases hp : x.Prime
    · have hq : ¬ clean n (x+D) := fun hc => h' ⟨hp,hc⟩
      simp [shifted, rough, hq]
    · simp [shifted, pw, hp])]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_subset (show core n ⊆ band n from filter_subset _ _) (by
    intro y hy h
    have h' : ¬ y.Prime := fun hp => h (mem_filter.mpr ⟨hy,hp⟩)
    simp [pw, h'])]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hp,hc⟩ := (mem_filter.mp hx).2
  simp [shifted, pw, hp, rough, hc, (mem_filter.mp hy).2]

private theorem crossGap {n D : ℕ} (g : Room n) (hd : 8*D ≤ n) (d : ℤ) :
    |cross (move n D) (core n) d -
      corr (J n D) (band n) (shifted n D) pw d / (log n)^2| ≤
      2 / log n * cross (move n D) (core n) d := by
  rw [cross_sum, corrLog, sum_div, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [sum_div, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
  have hs : J n D ⊆ band n := by
    have hu : D ≤ hiB n := by unfold hiB; omega
    refine Icc_subset_Icc le_rfl ?_
    exact (Nat.le_add_right _ D).trans_eq (Nat.sub_add_cancel hu)
  split
  · rw [mul_one]
    exact pairGap g (hs (mem_filter.mp hx).1) (mem_filter.mp hy).1
  · simp

private theorem gapNum {n : ℕ} (g : Room n) :
    (2 / log n)^2 * (z n 23 * (z n 23 * z n 15)) ≤ vol n 91 := by
  have eq : z n 23 / log n = z n 39 := by
    rw [g.zz, g.zz, g.logeq, show 39 = 23+16 by decide, pow_add]
    have := g.tp
    field_simp
  calc
    _ = 4 * ((z n 23 / log n) * (z n 23 / log n) * z n 15) := by ring
    _ = 4 * vol n 93 := by rw [eq, g.three]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (show 4 ≤ T n by linarith only [g.big])
      (g.vp 93).le).trans (g.vstep (by decide))

theorem unweight {n D : ℕ} (g : Room n) (hd : 8*D ≤ n)
    (hm : ((move n D).card:ℝ) ≤ z n 23) (hb : ((core n).card:ℝ) ≤ z n 15) :
    ∑ d ∈ W n, (cross (move n D) (core n) d -
      corr (J n D) (band n) (shifted n D) pw d / (log n)^2)^2 ≤ vol n 91 := by
  let X := move n D
  let Y := core n
  have allSq : ∑ d ∈ W n, (cross X Y d)^2 ≤ z n 23 * (z n 23 * z n 15) := by
    calc
      _ ≤ ∑ d ∈ W n, z n 23 * cross X Y d := by
        refine sum_le_sum fun d _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right ((le_left X Y d).trans hm) (cross_nn X Y d)
      _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((le_total X Y _).trans ?_) (g.zp 23).le
        exact mul_le_mul hm hb (Nat.cast_nonneg _) (g.zp 23).le
  calc
    _ ≤ ∑ d ∈ W n, (2 / log n)^2 * (cross X Y d)^2 := by
      refine sum_le_sum fun d _ => ?_
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (crossGap g hd d) 2
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left allSq (sq_nonneg _)).trans (gapNum g)

end AsymG
