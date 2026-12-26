import Conjectures.TriangleLogSaving.Ra01.Flow

/-!
Control the size of the balancing flow. Only one centered Gram
bound enters the energy estimate. Column weights are clipped to
make the conversion from energy to capacity uniform.
-/
namespace RAOne.LB
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] {B Q : ι → ι → ℝ} {g T : ι → ℝ}

def lost (g : ι → ℝ) := ∑ j, (1 - g j)
def clip (b : ℝ) (T : ι → ℝ) (j : ι) := min 1 (b / T j)
def size (F : ι → ι → ℝ) := ∑ i, ∑ j, F i j ^ 2

structure Window (b : ℝ) (T g : ι → ℝ) : Prop where
  lo : ∀ j, 0 ≤ g j
  hi : ∀ j, g j ≤ 1
  cap : ∀ j, g j * T j ≤ b

variable {b : ℝ}

lemma window_clip (hb : 0 ≤ b) (ht : ∀ j, 0 < T j) : Window b T (clip b T) :=
  ⟨fun j => le_min zero_le_one (div_nonneg hb (ht j).le), fun j => min_le_left _ _,
    fun j => (le_div_iff₀ (ht j)).mp (min_le_right _ _)⟩

lemma Balanced.work_split (h : Balanced B Q T) (g y : ι → ℝ) :
    work B Q g y =
    (∑ i, (∑ j, B i j * g j) * y i ^ 2) - ∑ j, g j * T j * push Q y j ^ 2 := by
  have he (i j : ι) : y i * flow B Q g y i j =
      B i j * g j * y i ^ 2 - B i j * y i * (g j * push Q y j) := by unfold flow; ring
  have hsub : ∑ i, ∑ j, B i j * y i * (g j * push Q y j) =
      ∑ j, g j * T j * push Q y j ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, h.scale_push]
    ring
  unfold work lap rowsum
  simp_rw [mul_sum, he, sum_sub_distrib]
  rw [hsub]
  simp_rw [sum_mul]

def LowerForm (B Q : ι → ι → ℝ) (g : ι → ℝ) (t : ℝ) : Prop :=
  ∀ y : ι → ℝ, ∑ i, y i = 0 →
    ∑ i, (rowsum B i - t) * y i ^ 2 ≤ work B Q g y

lemma Balanced.coercive (h : Balanced B Q T) (hw : Window b T g)
    (r : ℝ) (hm : ∀ y : ι → ℝ, ∑ i, y i = 0 →
      ∑ j, T j * push Q y j ^ 2 ≤ r * ∑ i, y i ^ 2) :
    LowerForm B Q g (r + lost g) := by
  intro y hy
  have hl (i : ι) : rowsum B i - lost g ≤ ∑ j, B i j * g j := by
    unfold rowsum lost
    rw [← sum_sub_distrib]
    exact sum_le_sum fun j _ => by nlinarith [(h.bounds i j).2, hw.hi j]
  have hr : ∑ j, g j * T j * push Q y j ^ 2 ≤ r * ∑ i, y i ^ 2 := by
    refine le_trans (sum_le_sum ?_) (hm y hy)
    intro j _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (h.pos j).le (hw.hi j)) (sq_nonneg _)
  rw [h.work_split]
  refine le_trans ?_ (sub_le_sub (sum_le_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg (y i)))) hr)
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => le_of_eq (by ring)

theorem LowerForm.obtain_flow [Nonempty ι] {t : ℝ} (hs : LowerForm B Q g t)
    (h : Balanced B Q T) (hd : ∀ i, t < rowsum B i) :
    ∃ y, (∀ i, lap B Q g y i = -imbalance Q i) ∧
      work B Q g y ≤ ∑ i, imbalance Q i ^ 2 / (rowsum B i - t) := by
  have hpos (i : ι) := sub_pos.mpr (hd i)
  have strict (y : ι → ℝ) (hy : ∑ i, y i = 0) (he : work B Q g y = 0) : y = 0 := by
    have hz := (hs y hy).trans_eq he
    have hn (i) (_ : i ∈ univ) := mul_nonneg (hpos i).le (sq_nonneg (y i))
    have hf := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hz (sum_nonneg hn))
    funext i
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hf i (mem_univ _))).resolve_left (hpos i).ne')
  obtain ⟨y,hy,he⟩ := h.solve strict
  refine ⟨y,he,?_⟩
  have haux (i : ι) :
      2 * (y i * lap B Q g y i) - (rowsum B i - t) * y i ^ 2 ≤
        imbalance Q i ^ 2 / (rowsum B i - t) := by
    rw [he, le_div_iff₀ (hpos i)]
    nlinarith only [sq_nonneg (imbalance Q i + (rowsum B i-t)*y i)]
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => haux i))
  rw [sum_sub_distrib, ← mul_sum]
  change work B Q g y ≤ 2 * work B Q g y - _
  linarith only [hs y hy]

lemma Balanced.flow_bounds (h : Balanced B Q T) (hw : Window b T g) (y : ι → ℝ) :
    size (flow B Q g y) ≤ work B Q g y ∧
      ∑ i, ∑ j, flow B Q g y i j ^ 2 / Q i j ≤ b * work B Q g y := by
  rw [h.work_eq]
  constructor
  · refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
    have hg : B i j * g j ≤ 1 :=
      mul_le_one₀ (h.bounds i j).2 (hw.lo j) (hw.hi j)
    rw [flow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (mul_nonneg (h.bounds i j).1
      (hw.lo j)) hg (by decide : 2 ≠ 0)) (sq_nonneg _)
  · simp_rw [mul_sum]
    refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
    rw [h.scaled, flow]
    rcases (h.bounds i j).1.eq_or_lt with he|hp
    · simp [← he]
    have ht := h.pos j
    field_simp
    have hn := mul_nonneg (hw.lo j) (sq_nonneg (y i - push Q y j))
    nlinarith only [mul_le_mul_of_nonneg_right (hw.cap j) hn]

end
end RAOne.LB
