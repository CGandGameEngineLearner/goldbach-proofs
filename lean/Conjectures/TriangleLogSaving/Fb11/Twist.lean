import Conjectures.TriangleLogSaving.Fb11.Rect
import Conjectures.TriangleLogSaving.Fb11.Coef
import Conjectures.TriangleLogSaving.Fb11.Approx

noncomputable section
namespace FB11
open scoped Classical
open Filter Finset

namespace Twist

-- Each member of the band contributes a separate comparison between the
-- weighted prime sum and the prime sum with the argument rescaled by p.
private def diff {q : ℕ} (χ : DirichletCharacter ℂ q) (Y u p : ℕ) : ℂ :=
    (∑ x ∈ (Finset.Ioc (Y/4) u).filter Nat.Prime,
       χ (x : ZMod q) * (ratio p x : ℂ)) / (p:ℂ) -
    (∑ y ∈ (Finset.Ioc ((Y/4)/p) (u/p)).filter Nat.Prime,
       χ (p : ZMod q) * χ (y : ZMod q))

private theorem band_card {Y : ℕ} (hY : 1 ≤ Y) {b : ℝ} (hb : exponent b) :
    ((band Y b).card : ℝ) ≤ (Y:ℝ)^(1/2:ℝ) := by
  have h : (band Y b).card ≤ ⌊(Y:ℝ)^b⌋₊ := by
    unfold band
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  have hb' : b ≤ 1/2 := by
    rcases hb with rfl|rfl <;> norm_num
  exact (Nat.cast_le.mpr h).trans ((Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) hb'))

variable {q : ℕ}

private theorem prime_cost (χ : DirichletCharacter ℂ q) (Y u p : ℕ) :
    (∑ x ∈ Finset.Ioc (Y/4) u, χ (x : ZMod q) *
        ((if Nat.Prime x then ratio p x / p else 0 : ℝ) : ℂ)) =
      (∑ x ∈ (Finset.Ioc (Y/4) u).filter Nat.Prime,
         χ (x : ZMod q) * (ratio p x : ℂ)) / (p:ℂ) := by
  rw [sum_filter, sum_div]
  refine sum_congr rfl fun x _ => ?_
  split
  · push_cast
    ring
  · simp

private theorem mult_cost (χ : DirichletCharacter ℂ q) (Y u p : ℕ) (hp : 0 < p) :
    (∑ x ∈ Finset.Ioc (Y/4) u, χ (x : ZMod q) *
        ((if p ∣ x ∧ Nat.Prime (x / p) then 1 else 0 : ℝ) : ℂ)) =
      ∑ y ∈ (Finset.Ioc ((Y/4)/p) (u/p)).filter Nat.Prime,
         χ (p : ZMod q) * χ (y : ZMod q) := by
  let S := (Finset.Ioc (Y/4) u).filter fun x => p ∣ x ∧ Nat.Prime (x/p)
  have hh : (∑ x ∈ Finset.Ioc (Y/4) u, χ (x : ZMod q) *
        ((if p ∣ x ∧ Nat.Prime (x / p) then 1 else 0 : ℝ) : ℂ)) =
      ∑ x ∈ S, χ (x : ZMod q) := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  rw [hh]
  symm
  refine sum_bij (fun y _ => p*y) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hy
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm] at hl
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm] at hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩, dvd_mul_right _ _,
      by rwa [Nat.mul_div_cancel_left _ hp]⟩
  · intro y _ y' _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro x hx
    obtain ⟨hx,hd,hpri⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    refine ⟨x/p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hpri⟩,Nat.mul_div_cancel' hd⟩
    · rw [Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel hd]
      exact hl
    · exact Nat.div_le_div_right hu
  · intro y _
    rw [Nat.cast_mul, map_mul]

private theorem single_diff (χ : DirichletCharacter ℂ q) (Y u p : ℕ) (hp : 0 < p) :
    diff χ Y u p =
      ∑ x ∈ Finset.Ioc (Y/4) u, χ (x : ZMod q) *
        (((if x.Prime then ratio p x / p else 0) -
          (if p ∣ x ∧ Nat.Prime (x / p) then 1 else 0) : ℝ) : ℂ) := by
  unfold diff
  rw [← prime_cost, ← mult_cost χ Y u p hp, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sub,mul_sub]

private theorem total_diff (χ : DirichletCharacter ℂ q) (Y u : ℕ) (b : ℝ) :
    (∑ x ∈ Finset.Ioc (Y/4) u, χ (x : ZMod q) * (f Y b x : ℂ)) =
      ∑ p ∈ band Y b, diff χ Y u p := by
  trans ∑ p ∈ band Y b, ∑ x ∈ Finset.Ioc (Y/4) u, χ (x : ZMod q) *
        (((if x.Prime then ratio p x / p else 0) -
          (if p ∣ x ∧ Nat.Prime (x / p) then 1 else 0) : ℝ) : ℂ)
  · rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, ← Complex.ofReal_sum, sum_sub_distrib]
    unfold f amp semi
    by_cases hx : x.Prime <;> simp [hx]
  · refine sum_congr rfl fun p hp => ?_
    exact (single_diff χ Y u p (mem_filter.mp hp).2.pos).symm

theorem compare (χ : DirichletCharacter ℂ q) {Y u : ℕ} {b C : ℝ}
    (hY : 1 ≤ Y) (hb : exponent b) (hC : 0 < C)
    (h : ∀ p ∈ band Y b, ‖diff χ Y u p‖ ≤ C * (Y:ℝ)^(1/3:ℝ) * L Y ^ 4) :
    ‖∑ x ∈ Finset.Ioc (Y/4) u, χ (x : ZMod q) * (f Y b x : ℂ)‖ ≤
      C * (Y:ℝ)^(5/6:ℝ) * L Y ^ 4 := by
  have h0 : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y from hY)
  rw [total_diff χ Y u b]
  calc
    _ ≤ ∑ _p ∈ band Y b, C * (Y:ℝ)^(1/3:ℝ) * L Y ^ 4 :=
      norm_sum_le_of_le _ h
    _ = ((band Y b).card:ℝ) * (C * (Y:ℝ)^(1/3:ℝ) * L Y ^ 4) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (Y:ℝ)^(1/2:ℝ) * (C * (Y:ℝ)^(1/3:ℝ) * L Y ^ 4) :=
      mul_le_mul_of_nonneg_right (band_card hY hb) (by positivity)
    _ = C * (Y:ℝ)^(5/6:ℝ) * L Y ^ 4 := by
      rw [show (5/6:ℝ) = 1/2 + 1/3 by norm_num, Real.rpow_add h0]
      ring

end Twist

theorem major_F (hg : Grh) (b : ℝ) (hb : exponent b) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ∀ q : ℕ, 1 ≤ q → q ≤ K X →
      ∀ (a : ℤ) (β : ℝ), |β| ≤ (L X)^40 / X →
        ‖F Y b ((a:ℝ)/(q:ℝ) + β)‖ ≤ X / (L X)^100 := by
  obtain ⟨C,hC,hr⟩ := rect_prime hg b hb
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop Y₀,
    coef_small b hb, coef_transfer b hb, approx_F b hb C hC] with X hX hXY hsmall htrans happ
  intro Y hvalid q hq hqK a β hβ
  have : NeZero q := ⟨by omega⟩
  apply happ Y hvalid q hq hqK a β hβ
  intro u hu
  apply htrans Y hvalid q hq hqK a u hu _ (by positivity)
  intro χ
  apply Twist.compare χ (hX.trans hvalid.1) hb hC
  intro p hp
  exact hY₀ Y (hXY.trans hvalid.1) p hp u hu q χ (hsmall Y hvalid q hq hqK p hp)

end FB11
end
