import Conjectures.TriangleLogSaving.Ra01.Signed

/-!
A weighted least squares problem on the incidence graph. Adding
the sum of the coordinates resolves the constant null direction.
-/
namespace RAOne.LB
noncomputable section
open Finset
variable {ι : Type} [Fintype ι]

def rowsum (F : ι → ι → ℝ) (i : ι) := ∑ j, F i j
def imbalance (Q : ι → ι → ℝ) (i : ι) := rowsum Q i - 1

def flow (B Q : ι → ι → ℝ) (g y : ι → ℝ) (i j : ι) :=
  B i j * g j * (y i - push Q y j)

def lap (B Q : ι → ι → ℝ) (g y : ι → ℝ) := rowsum (flow B Q g y)

def work (B Q : ι → ι → ℝ) (g y : ι → ℝ) := ∑ i, y i * lap B Q g y i

def op (B Q : ι → ι → ℝ) (g : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun y i := lap B Q g y i + ∑ l, y l
  map_add' y z := by
    funext i
    have hd (j : ι) : flow B Q g (y+z) i j = flow B Q g y i j + flow B Q g z i j := by
      simp only [flow, push, Pi.add_apply, mul_add, sum_add_distrib]
      ring
    simp only [lap, rowsum, hd, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c y := by
    funext i
    have hd (j : ι) : flow B Q g (c • y) i j = c * flow B Q g y i j := by
      have hp : push Q (c • y) j = c * push Q y j := by
        rw [push, push, mul_sum]
        exact sum_congr rfl fun l _ => mul_left_comm _ _ _
      simp only [flow, hp, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [lap, rowsum, hd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    ring

variable {B Q : ι → ι → ℝ} {g T : ι → ℝ}

structure Balanced (B Q : ι → ι → ℝ) (T : ι → ℝ) : Prop where
  pos : ∀ j, 0 < T j
  mass : ∀ j, ∑ i, B i j = T j
  scaled : ∀ i j, Q i j = B i j / T j
  bounds : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1

lemma Balanced.col (h : Balanced B Q T) (j : ι) : ∑ i, Q i j = 1 := by
  simp_rw [h.scaled, ← sum_div, h.mass, div_self (h.pos j).ne']

lemma Balanced.dev (h : Balanced B Q T) : ∑ i, imbalance Q i = 0 := by
  unfold imbalance rowsum
  rw [sum_sub_distrib, sum_comm]
  simp_rw [h.col, sub_self]

lemma Balanced.scale_push (h : Balanced B Q T) (y : ι → ℝ) (j : ι) :
    ∑ i, B i j * y i = T j * push Q y j := by
  unfold push
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [h.scaled, ← mul_assoc, mul_div_cancel₀ _ (h.pos j).ne']

lemma Balanced.conserve (h : Balanced B Q T) (g y : ι → ℝ) (j : ι) :
    ∑ i, flow B Q g y i j = 0 := by
  have he i : flow B Q g y i j = g j * (B i j * y i - B i j * push Q y j) := by
    unfold flow; ring
  simp_rw [he, ← mul_sum, sum_sub_distrib, h.scale_push y, ← sum_mul, h.mass, sub_self, mul_zero]

lemma Balanced.sum_op (h : Balanced B Q T) (y : ι → ℝ) :
    ∑ i, op B Q g y i = (Fintype.card ι : ℝ) * ∑ i, y i := by
  change ∑ i, ((∑ j, flow B Q g y i j) + ∑ l, y l) = _
  rw [sum_add_distrib, sum_comm]
  simp [h.conserve, nsmul_eq_mul]

lemma Balanced.solve [Nonempty ι] (h : Balanced B Q T)
    (strict : ∀ y : ι → ℝ, ∑ i, y i = 0 → work B Q g y = 0 → y = 0) :
    ∃ y, ∑ i, y i = 0 ∧ ∀ i, lap B Q g y i = -imbalance Q i := by
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have zero (y : ι → ℝ) (hy : ∑ i, op B Q g y i = 0) : ∑ i, y i = 0 := by
    rw [h.sum_op] at hy
    exact (mul_eq_zero.mp hy).resolve_left hm.ne'
  have hinj : Function.Injective (op B Q g) := by
    intro y z hyz
    have hd : op B Q g (y-z) = 0 := by rw [map_sub, hyz, sub_self]
    have h0 := zero (y-z) (by simp [hd])
    apply sub_eq_zero.mp
    apply strict _ h0
    refine sum_eq_zero fun i _ => ?_
    have hi : lap B Q g (y-z) i + ∑ l, (y-z) l = 0 := congrFun hd i
    rw [h0, add_zero] at hi
    rw [hi, mul_zero]
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hinj (-imbalance Q)
  have h0 := zero y (by simp [hy, sum_neg_distrib, h.dev])
  refine ⟨y,h0,fun i => ?_⟩
  have he : lap B Q g y i + ∑ l, y l = -imbalance Q i := congrFun hy i
  rwa [h0, add_zero] at he

lemma Balanced.work_eq (h : Balanced B Q T) (g y : ι → ℝ) :
    work B Q g y = ∑ i, ∑ j, B i j * g j * (y i - push Q y j)^2 := by
  have he (i j : ι) : y i * flow B Q g y i j =
      B i j * g j * (y i - push Q y j)^2 + push Q y j * flow B Q g y i j := by
    unfold flow; ring
  have hz : ∑ i, ∑ j, push Q y j * flow B Q g y i j = 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum, h.conserve, mul_zero, sum_const_zero]
  unfold work lap rowsum
  simp_rw [mul_sum, he, sum_add_distrib]
  rw [hz, add_zero]

end
end RAOne.LB
