import Mathlib

/-! MD §§3–5. A finite permutation is a family of vertex-disjoint directed
cycles. The proof charges the log-log increments with a potential on slow
vertices. No bound on cycle lengths enters the argument. -/
namespace UpwardOrder.MD
open Finset
open scoped Classical
noncomputable section

def L (x : ℕ) := Real.log (x : ℝ)
def height (x : ℕ) := Real.log (L x)
def fall (x y : ℕ) : ℝ := max 0 (height x - height y)
def fast (x y : ℕ) : Prop := 1008 * L x < 1000 * L y
def price (x y : ℕ) : ℝ := 3 + 340 * fall x y

theorem Lpos {x : ℕ} (hx : 1 < x) : 0 < L x :=
  Real.log_pos (by exact_mod_cast hx)

theorem Lmono {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : L x ≤ L y :=
  Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxy)

theorem Lmul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    L (x * y) = L x + L y := by
  unfold L
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

theorem Lpow (x k : ℕ) : L (x ^ k) = k * L x := by
  simp only [L, Nat.cast_pow, Real.log_pow]

theorem step_height {x y : ℕ} {r : ℝ} (hx : 1 < x) (hy : 1 < y) (hr : 0 < r)
    (h : r * L x ≤ L y) : 1 - 1 / r ≤ height y - height x := by
  have hp := Lpos hx
  have hq := Lpos hy
  have h1 : L x / L y ≤ 1 / r := by
    rw [div_le_div_iff₀ hq hr]
    linarith
  have h2 := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at h2
  unfold height
  linarith

theorem two_step {x y z : ℕ} (hx : 1 < x)
    (h1 : 998 * L x ≤ 1000 * L y) (h2 : 998 * L y ≤ 1000 * L z)
    (h : fast x y ∨ fast y z) : 1005 * L x < 1000 * L z := by
  have := Lpos hx
  unfold fast at h
  rcases h with h|h <;> linarith

theorem price_pos (x y : ℕ) : 0 ≤ price x y := by
  unfold price fall
  positivity

def bonus (B : ℕ → Prop) (f : ℕ → ℕ) (x : ℕ) : ℝ :=
  if B x ∨ fast x (f x) then 0 else 169 / 100

theorem bonus_bounds (B : ℕ → Prop) (f : ℕ → ℕ) (x : ℕ) :
    0 ≤ bonus B f x ∧ bonus B f x ≤ 169 / 100 := by
  unfold bonus
  split <;> norm_num

theorem local_charge {x : ℕ} {B : ℕ → Prop} [DecidablePred B] {f : ℕ → ℕ}
    (hx : 1 < x) (hy : 1 < f x)
    (hstep : ¬ B x → ¬ fast x (f x) →
      998 * L x ≤ 1000 * L (f x) ∧ (B (f x) ∨ fast (f x) (f (f x)))) :
    1 ≤ (if B x then price x (f x) else 0) +
      (340 * height (f x) - bonus B f (f x)) - (340 * height x - bonus B f x) := by
  have hb := bonus_bounds B f x
  have hc := bonus_bounds B f (f x)
  by_cases h : B x
  · rw [ite_eq_left h, price, fall]
    linarith [le_max_right (0 : ℝ) (height x - height (f x))]
  rw [ite_eq_right h]
  by_cases ht : fast x (f x)
  · have hs := step_height hx hy (r := 1008/1000) (by norm_num)
      (by unfold fast at ht; linarith)
    linarith
  obtain ⟨h1,h2⟩ := hstep h ht
  have hs := step_height hx hy (r := 998/1000) (by norm_num) (by linarith)
  rw [bonus, ite_eq_left h2, bonus, ite_eq_right (not_or.mpr ⟨h,ht⟩)]
  linarith

theorem cyclic_charge {V : Finset ℕ} {f : ℕ → ℕ} (B : ℕ → Prop) [DecidablePred B]
    (hi : Set.InjOn f V) (hm : V.image f = V) (hx : ∀ x ∈ V, 1 < x)
    (hs : ∀ x ∈ V, ¬ B x → ¬ fast x (f x) →
        998 * L x ≤ 1000 * L (f x) ∧ (B (f x) ∨ fast (f x) (f (f x)))) :
    (V.card : ℝ) ≤ ∑ x ∈ V with B x, price x (f x) := by
  have hf (x : ℕ) (h : x ∈ V) : f x ∈ V := hm ▸ mem_image_of_mem f h
  let W (x : ℕ) := 340 * height x - bonus B f x
  have htot : (∑ x ∈ V, W (f x)) = ∑ x ∈ V, W x := by
    rw [← sum_image hi, hm]
  have hsum := sum_le_sum (s := V) (fun x h =>
    local_charge (hx x h) (hx _ (hf x h)) (hs x h))
  change (∑ _x ∈ V, (1 : ℝ)) ≤
    ∑ x ∈ V, ((if B x then price x (f x) else 0) + W (f x) - W x) at hsum
  rw [sum_sub_distrib, sum_add_distrib, htot, add_sub_cancel_right, ← sum_filter] at hsum
  simpa using hsum

theorem price_total (V : Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ V, price x (f x)) =
    3 * (V.card : ℝ) + 340 * ∑ x ∈ V, fall x (f x) := by
  simp only [price, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

end
end UpwardOrder.MD
#print axioms UpwardOrder.MD.two_step
#print axioms UpwardOrder.MD.cyclic_charge
#print axioms UpwardOrder.MD.price_total
