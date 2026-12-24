import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring




set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem Conjectures.GaussianBeal.SplitFive : (by
  classical
  exact ∀ a b c : GaussianInt, ∀ n : ℕ, ∀ e : ℤ,
    (n = 17 ∨ n = 19) →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 5 = c ^ n →
    25 ∣ e ^ 2 + 1 →
    let f := fun z : GaussianInt => z.re + e * z.im
    (5 ∣ f a → 25 ∣ (f c) ^ 4 - 1) ∧
    (5 ∣ f c → 25 ∣ (f a) ^ 4 - 1)) := by
  intro a b c n e hn _ hac _ he he25 f
  have he0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e^2+1) 25).mpr he25
  push_cast at he0
  have he2 : (e : ZMod 25)^2 = -1 := eq_neg_of_add_eq_zero_left he0
  let F : GaussianInt →+* ZMod 25 :=
    Zsqrtd.lift (d := -1) ⟨(e : ZMod 25), by
      rw [← sq, he2, Int.cast_neg, Int.cast_one]⟩
  have cast (x : GaussianInt) : ((f x : ℤ) : ZMod 25) = F x := by
    change ((x.re + e * x.im : ℤ) : ZMod 25) = (x.re : ZMod 25) + x.im * e
    rw [Int.cast_add, Int.cast_mul, mul_comm (e : ZMod 25)]
  have h := congrArg F he
  rw [map_add, map_pow, map_pow, map_pow] at h
  have div5 (x) (hx : 5 ∣ f x) : 5 * F x = 0 := by
    rw [← cast]
    obtain ⟨k,hk⟩ := hx
    rw [hk, Int.cast_mul, ← mul_assoc]
    have h0 : (5 : ZMod 25) * ((5 : ℤ) : ZMod 25) = 0 := by decide
    rw [h0, zero_mul]
  have div25 (x) (hx : (F x)^4 = 1) : 25 ∣ (f x)^4 - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp
    rw [Int.cast_sub, Int.cast_pow, cast, hx, Int.cast_one, sub_self]
  have diff : 5 * F a = 0 → 5 * F c ≠ 0 := by
    intro ha hc
    obtain ⟨u,v,hv⟩ := hac
    have hh := congrArg F hv
    rw [map_add, map_mul, map_mul, map_one] at hh
    have h5 : (5 : ZMod 25) ≠ 0 := by decide
    apply h5
    calc
      _ = F u * (5 * F a) + F v * (5 * F c) := by
        calc
          _ = 5 * (F u * F a + F v * F c) := by rw [hh, mul_one]
          _ = _ := by ring
      _ = 0 := by rw [ha,hc,mul_zero,mul_zero,add_zero]
  have zero : ∀ x : ZMod 25, 5*x = 0 → x^3 = 0 ∧ x^17 = 0 ∧ x^19 = 0 := by decide
  have ones : ∀ x : ZMod 25, 5*x ≠ 0 → ((x^3)^4 = 1 ∨ (x^17)^4 = 1 ∨ (x^19)^4 = 1) → x^4 = 1 := by decide
  have fifth : ∀ x : ZMod 25, (x^5)^4 = 0 ∨ (x^5)^4 = 1 := by decide
  have nonzero : ∀ x : ZMod 25, 5*x ≠ 0 → (x^3)^4 ≠ 0 ∧ (x^17)^4 ≠ 0 ∧ (x^19)^4 ≠ 0 := by decide
  constructor
  · intro hd
    have ha := div5 a hd
    rw [(zero _ ha).1, zero_add] at h
    apply div25
    apply ones _ (diff ha)
    have ht := fifth (F b)
    rw [h] at ht
    have hz := nonzero _ (diff ha)
    rcases hn with rfl | rfl
    · exact Or.inr (Or.inl (ht.resolve_left hz.2.1))
    · exact Or.inr (Or.inr (ht.resolve_left hz.2.2))
  · intro hd
    have hc := div5 c hd
    have ha : 5 * F a ≠ 0 := fun h0 => diff h0 hc
    have hz : F c ^ n = 0 := by
      rcases hn with rfl | rfl
      · exact (zero _ hc).2.1
      · exact (zero _ hc).2.2
    rw [hz] at h
    apply div25
    apply ones _ ha
    left
    have ht := fifth (F b)
    have eq : (F a ^ 3)^4 = (F b ^ 5)^4 := by rw [eq_neg_of_add_eq_zero_left h]; ring
    rw [← eq] at ht
    exact ht.resolve_left (nonzero _ ha).1

