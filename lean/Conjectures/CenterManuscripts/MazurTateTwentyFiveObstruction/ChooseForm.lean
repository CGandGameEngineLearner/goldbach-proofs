import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.QuinticForm

namespace M25

def valid (x y : ℤ) : Prop :=
  |y| < |x| ∧ IsCoprime x y ∧ ¬5 ∣ x ∧ ¬5 ∣ y ∧
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p (form x y)

theorem order_form {x y : ℤ} (hc : IsCoprime x y) (hx : ¬5 ∣ x) (hy : ¬5 ∣ y)
    (hne : |x| ≠ |y|)
    (hv : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p (form x y)) :
    ∃ u v : ℤ, valid u v := by
  rcases hne.lt_or_gt with h|h
  · have he : form x y = form y x := by unfold form;ring
    rw [he] at hv
    exact ⟨y,x,h,hc.symm,hy,hx,hv⟩
  exact ⟨x,y,h,hc,hx,hy,hv⟩

theorem choose_form {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : IsCoprime a b)
    (hv : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 →
      5 ∣ padicValInt p (form (a+b) b) ∧ 5 ∣ padicValInt p (form a (a-b))) :
    ∃ x y : ℤ, valid x y := by
  have h5 : ¬(5 ∣ a ∧ 5 ∣ b) := by
    rintro ⟨h1,h2⟩
    have hu := hc.isUnit_of_dvd' h1 h2
    norm_num [Int.isUnit_iff] at hu
  have h2 : ¬5 ∣ a ∨ (¬ 5 ∣ a+b ∧ ¬5 ∣ b ∧ |a+b| ≠ |b|) := by
    by_cases h : 5 ∣ a
    · right
      have hb5 : ¬5 ∣ b := fun hb' => h5 ⟨h,hb'⟩
      refine ⟨fun ha' => hb5 (by convert dvd_sub ha' h using 1; ring),hb5,?_⟩
      intro he
      rcases abs_eq_abs.mp he with he|he
      · omega
      have he2 : 5 ∣ 2*b := by rw [show 2*b= -a by omega];exact dvd_neg.mpr h
      exact hb5 (((show Prime (5:ℤ) by norm_num).dvd_or_dvd he2).resolve_left (by decide))
    · exact Or.inl h
  have h3 : ¬5 ∣ a-b ∨ (¬ 5 ∣ a+b ∧ ¬5 ∣ b ∧ |a+b| ≠ |b|) := by
    by_cases h : 5 ∣ a-b
    · right
      have hb5 : ¬5 ∣ b := fun hb' => h5 ⟨by convert dvd_add h hb' using 1; ring,hb'⟩
      have hp : Prime (5:ℤ) := by norm_num
      refine ⟨?_,hb5,?_⟩
      · intro he
        have he2 : 5 ∣ 2*b := by convert dvd_sub he h using 1; ring
        exact hb5 ((hp.dvd_or_dvd he2).resolve_left (by decide))
      · intro he
        rcases abs_eq_abs.mp he with he|he
        · omega
        have he3 : 5 ∣ 3*b := by rw [show 3*b= -(a-b) by omega];exact dvd_neg.mpr h
        exact hb5 ((hp.dvd_or_dvd he3).resolve_left (by decide))
    · exact Or.inl h
  have h4 : |a| ≠ |a-b| ∨ (¬ 5 ∣ a+b ∧ ¬5 ∣ b ∧ |a+b| ≠ |b|) := by
    by_cases h : |a| = |a-b|
    · right
      have he : b=2*a := by rcases abs_eq_abs.mp h with h|h <;> omega
      have ha5 : ¬5 ∣ a := fun ha' => h5 ⟨ha',by rw [he];exact dvd_mul_of_dvd_right ha' 2⟩
      have hp : Prime (5:ℤ) := by norm_num
      refine ⟨?_,?_,?_⟩
      · rw [show a+b=3*a by omega]
        exact fun h' => ha5 ((hp.dvd_or_dvd h').resolve_left (by decide))
      · rw [he]
        exact fun h' => ha5 ((hp.dvd_or_dvd h').resolve_left (by decide))
      · intro he'
        rcases abs_eq_abs.mp he' with h'|h' <;> omega
    · exact Or.inl h
  have h : (¬5 ∣ a+b) ∧ (¬5 ∣ b) ∧ |a+b| ≠ |b| ∨
      (¬5 ∣ a) ∧ (¬5 ∣ a-b) ∧ |a| ≠ |a-b| := by tauto
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · have hc' : IsCoprime (a+b) b := by simpa using hc.add_mul_left_left 1
    exact order_form hc' h1 h2 h3 (fun p _ hp => (hv p hp).1)
  · have hc' : IsCoprime a (a-b) := by
      rw [sub_eq_add_neg,add_comm]
      simpa using (hc.neg_right.symm.add_mul_left_left 1).symm
    exact order_form hc' h1 h2 h3 (fun p _ hp => (hv p hp).2)

end M25
