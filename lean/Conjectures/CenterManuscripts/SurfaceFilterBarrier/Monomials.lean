import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Lead

namespace SFB
noncomputable section

variable {t z x y X Y : ℤ} {a b c d m : ℕ}

lemma more {u v g : ℤ} (hx : 0 < x) (hg : g < x) (h : a < b)
    (hu : 0 < u) (hv : u ≤ v) : x^a*u*g < x^b*v := by
  have h1 : 1 ≤ x := by omega
  calc
    _ < x^a*u*x := mul_lt_mul_of_pos_left hg (by positivity)
    _ = x^(a+1)*u := by rw [pow_succ]; ring
    _ ≤ x^b*v := mul_le_mul (pow_le_pow_right₀ h1 h) hv hu.le (by positivity)

lemma cross (hx : 0 < x) (hy : 0 < y) (hX : 0 < X) (hY : 0 < Y)
    (ha : c ≤ a) (hb : b ≤ d) {r s : ℤ}
    (h : Apart r s (x^(a-c)) (y^(d-b)) (X^(a-c)) (Y^(d-b))) :
    Apart r s (x^a*y^b) (x^c*y^d) (X^a*Y^b) (X^c*Y^d) := by
  have hf {p q r : ℤ} (hp : 0 < p) (hq : 0 < q) (hh : p^(a-c)*r < q^(d-b)) :
      p^a*q^b*r < p^c*q^d := by
    have u := mul_lt_mul_of_pos_left hh (show 0 < p^c*q^b by positivity)
    rw [show p^c*q^b*(p^(a-c)*r) = p^c*p^(a-c)*q^b*r by ring,← pow_add,Nat.add_sub_of_le ha,
      mul_assoc (p^c) (q^b),← pow_add,Nat.add_sub_of_le hb] at u
    exact u
  have hf' {p q r : ℤ} (hp : 0 < p) (hq : 0 < q) (hh : q^(d-b)*r < p^(a-c)) :
      p^c*q^d*r < p^a*q^b := by
    have u := mul_lt_mul_of_pos_left hh (show 0 < p^c*q^b by positivity)
    rw [← mul_assoc,mul_assoc (p^c) (q^b),← pow_add,Nat.add_sub_of_le hb,
        show p^c*q^b*p^(a-c) = p^c*p^(a-c)*q^b by ring,← pow_add,Nat.add_sub_of_le ha] at u
    exact u
  exact h.imp (fun hh => ⟨hf hx hy hh.1,hf hX hY hh.2⟩) (fun hh => ⟨hf' hx hy hh.1,hf' hX hY hh.2⟩)

def val (t x y : ℤ) (i : Mono) := x^i.2.1*y^i.2.2*t^i.1
def Control (m : ℕ) (i : Mono) := i.1 ≤ m ∧ i.2.1 ≤ m ∧ i.2.2 ≤ m
def Split (m : ℕ) (t z x y X Y : ℤ) := ∀ a b : ℕ, a+b ≤ 2*m → 0 < a+b →
  Apart (t^(m+1)) (z^(m+1)) (x^a) (y^b) (X^a) (Y^b)

lemma mixed (hx : 0 < x) (hy : 0 < y) (hX : 0 < X) (hY : 0 < Y)
    (ht : 1 ≤ t) (h : Split m t z x y X Y) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (hn : a ≠ c ∨ b ≠ d) :
    Apart (t^(m+1)) (z^(m+1)) (x^a*y^b) (x^c*y^d) (X^a*Y^b) (X^c*Y^d) := by
  by_cases h1 : c ≤ a ∧ b ≤ d
  · exact cross hx hy hX hY h1.1 h1.2 (h _ _ (by omega) (by omega))
  by_cases h2 : a ≤ c ∧ d ≤ b
  · exact (cross hx hy hX hY h2.1 h2.2 (h _ _ (by omega) (by omega))).flip
  have hx' : t^(m+1) < x ∧ z^(m+1) < X := by
    rcases h 1 0 (by omega) (by omega) with e|e
    · simp at e
      have := one_le_pow₀ (show 1 ≤ t by omega) (n := m+1)
      nlinarith
    · simpa using e
  have hx1 : 1 ≤ y := by omega
  have hx2 : 1 ≤ Y := by omega
  rcases lt_or_ge a c with e|e
  · exact Or.inl ⟨more hx hx'.1 e (by positivity) (pow_le_pow_right₀ hx1 (by omega)),
      more hX hx'.2 e (by positivity) (pow_le_pow_right₀ hx2 (by omega))⟩
  · exact Or.inr ⟨more hx hx'.1 (by omega) (by positivity) (pow_le_pow_right₀ hx1 (by omega)),
      more hX hx'.2 (by omega) (by positivity) (pow_le_pow_right₀ hx2 (by omega))⟩

lemma timesT (ht : (m:ℤ) < t) (ha : a ≤ m) (hx : 0 < x) (hy : 0 < y)
    (hh : x*t^(m+1) < y) : x*t^a*m < y*t^b := by
  have h1 : 1 ≤ t := by omega
  apply lt_of_lt_of_le _ (le_mul_of_one_le_right hy.le (one_le_pow₀ h1))
  apply lt_of_le_of_lt _ hh
  rw [mul_assoc,pow_succ]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ h1 ha) ht.le
    (by positivity) (by positivity)) hx.le

lemma val_apart (ht : (m:ℤ) < t) (hz : (m:ℤ) < z) (hx : 0 < x) (hy : 0 < y)
    (hX : 0 < X) (hY : 0 < Y) (h : Split m t z x y X Y)
    (i j : Mono) (hi : Control m i) (hj : Control m j) (hne : i ≠ j) :
    Apart m m (val t x y i) (val t x y j) (val z X Y i) (val z X Y j) := by
  obtain ⟨a,b,c⟩ := i
  obtain ⟨d,e,f⟩ := j
  change a ≤ m ∧ b ≤ m ∧ c ≤ m at hi
  change d ≤ m ∧ e ≤ m ∧ f ≤ m at hj
  simp only [val]
  have ht' : 0 < t := by omega
  have hz' : 0 < z := by omega
  by_cases he : b ≠ e ∨ c ≠ f
  · rcases mixed hx hy hX hY (by omega) h hi.2.1 hi.2.2 hj.2.1 hj.2.2 he with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inl ⟨timesT ht hi.1 (by positivity) (by positivity) u,
        timesT hz hi.1 (by positivity) (by positivity) v⟩
    · exact Or.inr ⟨timesT ht hj.1 (by positivity) (by positivity) u,
        timesT hz hj.1 (by positivity) (by positivity) v⟩
  push Not at he
  obtain ⟨rfl,rfl⟩ := he
  rw [mul_comm _ (t^a),mul_comm _ (t^d),mul_comm _ (z^a),mul_comm _ (z^d)]
  have had : a ≠ d := fun he => hne (by rw [he])
  rcases lt_or_gt_of_ne had with he|he
  · exact Or.inl ⟨more ht' ht he (by positivity) le_rfl,more hz' hz he (by positivity) le_rfl⟩
  exact Or.inr ⟨more ht' ht he (by positivity) le_rfl,more hz' hz he (by positivity) le_rfl⟩

end
end SFB

