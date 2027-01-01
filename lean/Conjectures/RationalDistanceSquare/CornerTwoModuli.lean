import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Push

private instance sqDec11 (x : ZMod 11) : Decidable (IsSquare x) :=
  inferInstanceAs (Decidable (∃ z : ZMod 11, x = z * z))
private theorem chk11 : ∀ P Q : ZMod 11,
    let b := Q^2 - 4*P^2
    let c := 4*Q^2-P^2
    let t := b+c-4*P*Q
    IsSquare (t^2+b^2) → IsSquare (t^2+c^2) → Q^2 - P^2 = 0 := by decide +kernel

private instance sqDec19 (x : ZMod 19) : Decidable (IsSquare x) :=
  inferInstanceAs (Decidable (∃ z : ZMod 19, x = z * z))
private theorem chk19 : ∀ P Q : ZMod 19,
    let b := Q^2 - 4*P^2
    let c := 4*Q^2-P^2
    let t := b+c-4*P*Q
    IsSquare (t^2+b^2) → IsSquare (t^2+c^2) → Q^2 - P^2 = 0 := by decide +kernel

theorem Conjectures.RationalDistanceSquare.CornerTwoModuli : (by
  classical
  exact ∀ P Q b c t : ℤ, b = Q ^ 2 - 4 * P ^ 2 → c = 4 * Q ^ 2 - P ^ 2 → t = b + c - 4 * P * Q →
    IsSquare (t ^ 2 + b ^ 2) → IsSquare (t ^ 2 + c ^ 2) → 209 ∣ Q ^ 2 - P ^ 2) := by
  intro P Q b c t hb hc ht ha hd
  subst t b c
  have hh11 : (11:ℤ) ∣ Q^2-P^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    have x := ha.map (Int.castRingHom (ZMod 11))
    have y := hd.map (Int.castRingHom (ZMod 11))
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at x y ⊢
    exact chk11 _ _ x y
  have hh19 : (19:ℤ) ∣ Q^2-P^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mp
    have x := ha.map (Int.castRingHom (ZMod 19))
    have y := hd.map (Int.castRingHom (ZMod 19))
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at x y ⊢
    exact chk19 _ _ x y
  obtain ⟨u,hu⟩ := hh11
  obtain ⟨v,hv⟩ := hh19
  omega
