import Conjectures.Collatz.InverseSublinearBias.Smooth

noncomputable section
open Finset
namespace SubBias

def Safe (p D : ℝ) (r n N : ℕ) : Prop :=
  ∀ m : ℕ, ∀ x, Level m x → V p r n N (m+D) x ≤ (m+D)^2

def part (p : ℝ) (r n N i : ℕ) (S x : ℝ) :=
  ∑ j ∈ range (N+1), (S+r*↑(i+j:ℕ))*U p r n (i+j) x

variable {n r m N i j : ℕ} {p D S x : ℝ}

lemma V_zero (p : ℝ) (r n : ℕ) (S x : ℝ) : V p r n 0 S x = S := by
  simp [V,U]

lemma V_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (hS : 0 ≤ S) (r n N : ℕ) (x : ℝ) :
    0 ≤ V p r n N S x :=
  sum_nonneg (fun _ _ => mul_nonneg (by positivity) (U_nonneg hp hq ..))

lemma V_mono (hp : 0 ≤ p) (hq : p ≤ 1) (hS : 0 ≤ S) (hi : i ≤ N) (r n : ℕ) (x : ℝ) :
    V p r n i S x ≤ V p r n N S x :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ =>
    mul_nonneg (by positivity) (U_nonneg hp hq ..))

lemma Safe.mono (hs : Safe p D r n N) (hp : 0 ≤ p) (hq : p ≤ 1) (hd : 0 ≤ D)
    (hi : i ≤ N) : Safe p D r n i := fun m x hx =>
  (V_mono hp hq (by positivity) hi r n x).trans (hs m x hx)

lemma part_zero (p : ℝ) (r n N : ℕ) (S x : ℝ) : part p r n N 0 S x = V p r n N S x := by
  simp only [part,V,zero_add]

lemma part_step (p : ℝ) (r n N i : ℕ) (S x : ℝ) :
    part p r n N (i+1) S x = kernel p r n (part p r n N i (S+r)) x := by
  have e (j : ℕ) : S+r*↑(i+1+j:ℕ) = S+r+r*↑(i+j:ℕ) := by push_cast; ring
  unfold part
  simp_rw [e,show ∀ j : ℕ, i+1+j=i+j+1 by intro; omega,U,kernel,row,mul_sum]
  rw [sum_comm (s:=range (N+1))]
  apply sum_congr rfl
  intro h _
  rw [sum_comm (s:=range (N+1))]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  ring

lemma V_step (p : ℝ) (r n N : ℕ) (S x : ℝ) :
    V p r n (N+1) S x = S + kernel p r n (V p r n N (S+r)) x := by
  have e : V p r n (N+1) S x = part p r n N 1 S x + S := by
    rw [V,sum_range_succ']
    simp only [part,add_comm 1,Nat.cast_zero,U,mul_zero,add_zero,mul_one]
  rw [e,part_step,add_comm]
  exact congrArg (fun f => S+kernel p r n f x) (funext (part_zero p r n N (S+r)))

lemma kernel_dom (hp : 0 ≤ p) (hq : p ≤ 1)
    {f g : ℝ → ℝ} {C : ℝ} (hx : Level m x)
    (hf : ∀ y, Level (m+r) y → f y ≤ C*g y) :
    kernel p r n f x ≤ C*kernel p r n g x := by
  rw [kernel,kernel,mul_sum]
  apply sum_le_sum
  intro h _
  rw [mul_left_comm C,row,row]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp hq ..)
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hf _ (hx.branch _ _ _)) (cap_nonneg ..)

lemma part_bound (hp : 0 ≤ p) (hq : p ≤ 1) (hs : Safe p D r n N) (hx : Level m x) (i : ℕ) :
    part p r n N i (m+D) x ≤ (m+D+r*i)^2 * U p r n i x := by
  induction i generalizing m x with
  | zero => rw [part_zero,U,Nat.cast_zero,mul_zero,add_zero,mul_one]; exact hs m x hx
  | succ i ih =>
    rw [part_step,U]
    apply kernel_dom hp hq hx
    intro y hy
    have he := ih hy
    rw [Nat.cast_add,show (m:ℝ)+r+D=m+D+r by ring] at he
    rw [Nat.cast_succ,show m+D+r*((i:ℝ)+1)=m+D+r+r*i by ring]
    exact he

lemma V_tail (hp : 0 ≤ p) (hq : p ≤ 1) (hd : 0 ≤ D) (hs : Safe p D r n N)
    (hx : Level m x) (hi : i ≤ N) :
    V p r n N (m+D) x ≤ V p r n i (m+D) x + (m+D+r*i)^2 * U p r n i x := by
  have e : V p r n N (m+D) x = (∑ j ∈ range i, (m+D+r*j)*U p r n j x) +
      part p r n (N-i) i (m+D) x := by
    rw [V,show N+1=i+(N-i+1) by omega,sum_range_add]
    rfl
  rw [e]
  apply add_le_add _ (part_bound hp hq (hs.mono hp hq hd (Nat.sub_le ..)) hx i)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ =>
    mul_nonneg (by positivity) (U_nonneg hp hq ..))

lemma V_scale (hp : 0 ≤ p) (hq : p ≤ 1) (hd : 0 < D) (hS : D ≤ S)
    (r n N : ℕ) (x : ℝ) : D * V p r n N S x ≤ S * V p r n N (r+D) x := by
  rw [V,V,mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (U_nonneg hp hq ..)
  have hr := Nat.cast_nonneg (α:=ℝ) r
  linarith only [mul_nonneg (hd.le.trans hS) hr,
    mul_nonneg (sub_nonneg.mpr hS) (mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) j))]

end SubBias
