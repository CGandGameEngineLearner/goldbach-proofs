import Conjectures.Collatz.BasinAnchor.Labels

open Finset
noncomputable section
namespace AnchorFusion

/-- The two continuations at each initial segment are exactly the two scalar
branches. A tied count is sorted again by endpoint. -/
lemma ordered_step (a k x y : ℕ) (h : k = 0 → x ≤ y) :
    encode (advance (a,x)) (advance (a+k,y)) =
      if x % 2 = 0 then left ⟨k,dev k x y⟩ else right ⟨k,dev k x y⟩ := by
  by_cases hx : x % 2 = 0
  · by_cases hy : y % 2 = 0
    · have e := (dev_parity k x y).mpr (hx.trans hy.symm)
      have h' : k = 0 → T x ≤ T y := fun hk => by
        have := h hk
        have f := T_even hx
        have g := T_even hy
        omega
      have z : dev k (T x) (T y) = dev k x y / 2 := by
        apply half_dev
        unfold dev
        linear_combination T_even hy - (3:ℤ)^k * T_even hx
      simp only [advance,hx,hy,Nat.add_zero,ite_true,left,e,encode_raw a k _ _ h',z]
    · have hy' : y % 2 = 1 := by omega
      have e : dev k x y % 2 ≠ 0 := fun hm => hy (((dev_parity _ _ _).mp hm).symm.trans hx)
      have z : dev (k+1) (T x) (T y) = (3 * dev k x y+1) / 2 := by
        apply half_dev
        unfold dev
        rw [pow_succ]
        linear_combination T_odd hy' - 3*(3:ℤ)^k * T_even hx
      simp only [advance,hx,hy',Nat.add_zero,ite_true,left,e,ite_false, Nat.add_assoc,
        encode_raw a (k+1) (T x) (T y) (by omega),z]
  · have hx' : x % 2 = 1 := by omega
    by_cases hy : y % 2 = 0
    · have e : dev k x y % 2 ≠ 0 := fun hm => hx (((dev_parity _ _ _).mp hm).trans hy)
      cases k with
      | zero =>
        have z : dev 1 (T y) (T x) = (1-3*dev 0 x y) / 2 := by
          apply half_dev
          unfold dev
          rw [pow_one,pow_zero]
          linear_combination T_odd hx' - 3 * T_even hy
        simp only [advance,hx',hy,Nat.add_zero,right,e,ite_false,ite_true,one_ne_zero]
        rw [encode_symm,encode_raw _ _ _ _ (by omega),z]
      | succ k =>
        have z : dev k (T x) (T y) = (dev (k+1) x y - (3:ℤ)^k) / 2 := by
          apply half_dev
          unfold dev
          rw [pow_succ]
          linear_combination T_even hy - (3:ℤ)^k * T_odd hx'
        simp only [advance,hx',hy,Nat.add_zero,right,e,ite_false,Nat.succ_ne_zero,
          Nat.add_sub_cancel,one_ne_zero]
        rw [show a+(k+1) = (a+1)+k by omega,encode_eq,z]
    · have hy' : y % 2 = 1 := by omega
      have e := (dev_parity k x y).mpr (hx'.trans hy'.symm)
      have h' : k = 0 → T x ≤ T y := fun hk => by
        have := h hk
        have f := T_odd hx'
        have g := T_odd hy'
        omega
      have z : dev k (T x) (T y) = (3*dev k x y + 1 - 3^k) / 2 := by
        apply half_dev
        unfold dev
        linear_combination T_odd hy' - (3:ℤ)^k * T_odd hx'
      simp only [advance,hx',hy',right,e,ite_true,ite_false,one_ne_zero]
      rw [show a+k+1 = (a+1)+k by omega,encode_raw _ _ _ _ h',z]

lemma ordered_lift (f : St → ℝ) (a k x y : ℕ) (h : k = 0 → x ≤ y) :
    f (encode (advance (a,x)) (advance (a+k,y))) +
      f (encode (advance (high (a,x))) (advance (high (a+k,y)))) =
      2 * av f (encode (a,x) (a+k,y)) := by
  have h' : k = 0 → x + 3^a ≤ y + 3^(a+k) := by
    intro hk
    rw [hk,Nat.add_zero]
    exact Nat.add_le_add_right (h hk) _
  unfold high
  rw [ordered_step a k x y h, ordered_step a k _ _ h',dev_high,encode_raw _ _ _ _ h,av]
  have hp : (3:ℕ)^a % 2 = 1 := by exact_mod_cast three_rem a
  split_ifs <;> first | omega | ring

lemma two_lifts (f : St → ℝ) (p q : Lab) :
    f (encode (advance p) (advance q)) +
      f (encode (advance (high p)) (advance (high q))) = 2 * av f (encode p q) := by
  have hs (a b x y : ℕ) (h : a ≤ b) (t : a = b → x ≤ y) :
      f (encode (advance (a,x)) (advance (b,y))) +
        f (encode (advance (high (a,x))) (advance (high (b,y)))) =
        2 * av f (encode (a,x) (b,y)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ordered_lift f a k x y (fun e => t (by omega))
  rcases p with ⟨a,x⟩
  rcases q with ⟨b,y⟩
  by_cases h : a < b ∨ a = b ∧ x ≤ y
  · exact hs a b x y (by omega) (by omega)
  · rw [encode_symm (advance _),encode_symm (advance (high _)),encode_symm (a,x)]
    exact hs b a y x (by omega) (by omega)

end AnchorFusion
end
