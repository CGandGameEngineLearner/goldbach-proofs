import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical BigOperators ComplexConjugate

noncomputable section
namespace EG05.Fourier

variable {L : ℕ} [NeZero L]

def wave (t : ZMod L) (n : ℤ) := ZMod.stdAddChar ((n:ZMod L)*t)

@[simp] lemma wave_zero (t : ZMod L) : wave t 0 = 1 := by simp [wave]
@[simp] lemma zero_wave (x : ℤ) : wave (0 : ZMod L) x = 1 := by simp [wave]
@[simp] lemma norm_wave (t : ZMod L) (x : ℤ) : ‖wave t x‖ = 1 := by
  rw [wave, ZMod.stdAddChar_apply, Circle.norm_coe]

lemma wave_add (t : ZMod L) (x y : ℤ) : wave t (x+y) = wave t x * wave t y := by
  simp only [wave,Int.cast_add,add_mul,AddChar.map_add_eq_mul]

lemma add_wave (t u : ZMod L) (x : ℤ) : wave (t+u) x = wave t x * wave u x := by
  simp only [wave,mul_add,AddChar.map_add_eq_mul]

lemma wave_neg (t : ZMod L) (x : ℤ) : wave t (-x) = conj (wave t x) := by
  have he : wave t (-x) * wave t x = 1 := by rw [← wave_add, neg_add_cancel, wave_zero]
  have hne : wave t x ≠ 0 := norm_pos_iff.mp (by simp)
  apply mul_right_cancel₀ hne
  rw [he,Complex.conj_mul',norm_wave]
  norm_num

lemma wave_sub (t : ZMod L) (x y : ℤ) : wave t (x-y) = wave t x * conj (wave t y) := by
  rw [sub_eq_add_neg,wave_add,wave_neg]

lemma scale_wave (t : ZMod L) (m n : ℤ) : wave ((m:ZMod L)*t) n = wave t (m*n) := by
  unfold wave
  rw [Int.cast_mul,mul_left_comm,mul_assoc]

lemma avg_wave (x : ℤ) :
    (𝔼 t : ZMod L, wave t x) = if (x : ZMod L) = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  split_ifs with h
  · simp [wave,h,ZMod.card]
  · have e : (∑ t : ZMod L, wave t x) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L h)
    rw [e,zero_div]

lemma avg_wave_short {x : ℤ} (hx : x.natAbs < L) :
    (𝔼 t : ZMod L, wave t x) = if x = 0 then 1 else 0 := by
  rw [avg_wave]
  have e : (L:ℤ) ∣ x ↔ x = 0 := ⟨fun h =>
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hx), fun h => h ▸ dvd_zero _⟩
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,e]

variable {ι : Type*}

def poly (S : Finset ι) (a : ι → ℤ) (w : ι → ℂ) (t : ZMod L) :=
  ∑ i ∈ S, w i * wave t (a i)

lemma poly_sq (S : Finset ι) (a : ι → ℤ) (w : ι → ℂ) (t : ZMod L) :
    ((‖poly S a w t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (conj (w i) * w j) * wave t (a j-a i) := by
  rw [Complex.ofReal_pow,← Complex.conj_mul',poly,map_sum,sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul,wave_sub]; ring

lemma parseval (S : Finset ι) (a : ι → ℤ) (w : ι → ℂ)
    (hi : Set.InjOn (fun i => (a i : ZMod L)) ↑S) :
    (𝔼 t : ZMod L, ‖poly S a w t‖ ^ 2) = ∑ i ∈ S, ‖w i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,← Fintype.expect_eq_sum_div_card, Complex.ofReal_sum]
  simp_rw [poly_sq]
  rw [expect_sum_comm]
  refine sum_congr rfl fun i h => ?_
  rw [expect_sum_comm,sum_eq_single_of_mem i h]
  · simp [Complex.conj_mul']
  · intro j hj hne
    have hn : (a j : ZMod L) ≠ (a i : ZMod L) := fun h' => hne (hi hj h h')
    rw [← mul_expect, avg_wave,Int.cast_sub,ite_eq_right (sub_ne_zero.mpr hn),mul_zero]

lemma parseval_short (S : Finset ι) (a : ι → ℤ) (w : ι → ℂ)
    (hi : Set.InjOn a ↑S) (hb : ∀ i ∈ S, ∀ j ∈ S, (a i-a j).natAbs < L) :
    (𝔼 t : ZMod L, ‖poly S a w t‖ ^ 2) = ∑ i ∈ S, ‖w i‖ ^ 2 := by
  apply parseval
  intro i h j h' e
  have hz : ((a i-a j : ℤ) : ZMod L) = 0 := by
    rw [Int.cast_sub,sub_eq_zero]; exact e
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  exact hi h h' (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by simpa using hb i h j h')))

lemma norm_poly_le (S : Finset ι) (a : ι → ℤ) (w : ι → ℂ) (t : ZMod L) :
    ‖poly S a w t‖ ≤ ∑ i ∈ S, ‖w i‖ :=
  (norm_sum_le _ _).trans (by simp)

lemma average_surj {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (u : G →+ H) (hu : Function.Surjective u) (f : H → ℂ) :
    (𝔼 x, f (u x)) = 𝔼 y, f y := by
  have h (y : H) : (𝔼 x, f (y+u x)) = 𝔼 x, f (u x) := by
    obtain ⟨z,rfl⟩ := hu y
    simp_rw [← map_add]
    exact Fintype.expect_equiv (Equiv.addLeft z) _ _ fun x => rfl
  calc
    _ = 𝔼 y : H, 𝔼 x : G, f (y+u x) := by simp_rw [h]; simp
    _ = _ := by
      rw [expect_comm]
      have hh (x : G) : (𝔼 y : H, f (y+u x)) = 𝔼 y, f y :=
        Fintype.expect_equiv (Equiv.addRight (u x)) _ _ fun y => rfl
      simp_rw [hh]
      simp

variable {K : ℕ} [NeZero K]

def reduce (t : ZMod (K*L)) : ZMod L := ZMod.castHom (dvd_mul_left L K) (ZMod L) t

lemma reduce_wave (t : ZMod (K*L)) (n : ℤ) :
    wave (reduce t) n = wave t (K*n) := by
  obtain ⟨a,rfl⟩ : ∃ a : ℤ, (a : ZMod (K*L)) = t := ⟨t.valMinAbs,ZMod.coe_valMinAbs _⟩
  have h : reduce (a : ZMod (K*L)) = (a : ZMod L) := by rw [reduce, map_intCast]
  rw [h,wave,wave,← Int.cast_mul,← Int.cast_mul,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hK : (K:ℂ) ≠ 0 := NeZero.ne _
  have hL : (L:ℂ) ≠ 0 := NeZero.ne _
  field_simp

lemma average_reduce (f : ZMod L → ℂ) :
    (𝔼 t : ZMod (K*L), f (reduce t)) = 𝔼 y, f y := by
  let u := ZMod.castHom (dvd_mul_left L K) (ZMod L)
  apply average_surj u.toAddMonoidHom _ f
  intro y
  refine ⟨(y.valMinAbs : ZMod (K*L)),?_⟩
  change u _ = y
  rw [map_intCast,ZMod.coe_valMinAbs]

end EG05.Fourier
end
