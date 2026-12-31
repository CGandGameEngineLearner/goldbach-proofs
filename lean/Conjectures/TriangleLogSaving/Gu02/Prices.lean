import Conjectures.TriangleLogSaving.Gu02.World

namespace ShiftR

theorem prices (k h n m d e b : ℕ) (l t : ℝ) (w : Stage k h n m d e b) (g : FieldG k h n l t)
    (r s z u p q c : ℕ)
    (hr : 100000*(n:ℝ) ≤ t^100*((r:ℝ)+p)) (hs : 100000*(n:ℝ) ≤ t^150*((s:ℝ)+q))
    (hz : 100000*(n:ℝ) ≤ t^125*((z:ℝ)*h)) (hu : 100000*(n:ℝ) ≤ t^25*((u:ℝ)*h))
    (hp : (p:ℝ)*t^191 ≤ (h:ℝ)*n) (hq : (q:ℝ)*t^263 ≤ (h:ℝ)*n)
    (hc : (c:ℝ)*t^263 ≤ ((h^3:ℕ):ℝ)*n) :
    100*e*h ≤ r ∧ 1000*e ≤ s ∧ 100*d ≤ z ∧ 100*e*h ≤ u ∧ c ≤ e*h := by
  have ht : 1 ≤ t := le_trans (by norm_num) g.high
  have tp : 0 < t := by linarith
  have cr (i : ℕ) {x y : ℝ} (a : x*t^i ≤ y*t^i) : x ≤ y :=
    le_of_mul_le_mul_right a (pow_pos tp i)
  have cl (i : ℕ) {x y : ℝ} (a : t^i*x ≤ t^i*y) : x ≤ y :=
    le_of_mul_le_mul_left a (pow_pos tp i)
  have mono (i j : ℕ) (hij : i ≤ j) := pow_le_pow_right₀ ht hij
  have hn : (n:ℝ) = t^150 * e := by
    rw [w.ne', Nat.cast_mul, Nat.cast_pow, ← g.th, ← pow_mul]
  have he : (e:ℝ) = (h:ℝ)*d := by rw [w.eD, Nat.cast_mul]
  have pe : (p:ℝ) ≤ (e:ℝ)*h := by
    apply cr 150
    calc
      _ ≤ (p:ℝ)*t^191 := mul_le_mul_of_nonneg_left (mono 150 191 (by decide)) (by positivity)
      _ ≤ (h:ℝ)*n := hp
      _ = _ := by rw [hn]; ring
  have qe : (q:ℝ) ≤ e := by
    apply cr 200
    calc
      _ ≤ (q:ℝ)*t^263 := mul_le_mul_of_nonneg_left (mono 200 263 (by decide)) (by positivity)
      _ ≤ (h:ℝ)*n := hq
      _ = _ := by rw [hn, ← g.th]; ring
  have re : 100000*(e:ℝ)*h ≤ (r:ℝ)+p := by
    apply cl 100
    convert hr using 1
    rw [hn, ← g.th]
    ring
  have se : 100000*(e:ℝ) ≤ (s:ℝ)+q := by
    apply cl 150
    convert hs using 1
    rw [hn]
    ring
  have zd : 100000*(d:ℝ) ≤ z := by
    apply cr 175
    calc
      _ ≤ 100000*(d:ℝ)*t^200 :=
        mul_le_mul_of_nonneg_left (mono 175 200 (by decide)) (by positivity)
      _ = 100000*(n:ℝ) := by rw [hn, he, ← g.th]; ring
      _ ≤ _ := hz
      _ = _ := by rw [← g.th]; ring
  have ue : 100000*(e:ℝ)*h ≤ u := by
    apply cr 75
    calc
      _ ≤ 100000*(e:ℝ)*h*t^100 :=
        mul_le_mul_of_nonneg_left (mono 75 100 (by decide)) (by positivity)
      _ = 100000*(n:ℝ) := by rw [hn, ← g.th]; ring
      _ ≤ _ := hu
      _ = _ := by rw [← g.th]; ring
  have ce : (c:ℝ) ≤ (e:ℝ)*h := by
    apply cr 250
    calc
      _ ≤ (c:ℝ)*t^263 := mul_le_mul_of_nonneg_left (mono 250 263 (by decide)) (by positivity)
      _ ≤ _ := hc
      _ = _ := by rw [Nat.cast_pow, hn, ← g.th]; ring
  have eh : 0 ≤ (e:ℝ)*h := by positivity
  refine ⟨?_,?_,?_,?_,by exact_mod_cast ce⟩
  · exact_mod_cast (show 100*(e:ℝ)*h ≤ r by linarith only [pe,re,eh])
  · exact_mod_cast (show 1000*(e:ℝ) ≤ s by linarith only [qe,se,Nat.cast_nonneg (α := ℝ) e])
  · exact_mod_cast (show 100*(d:ℝ) ≤ z by linarith only [zd,Nat.cast_nonneg (α := ℝ) d])
  · exact_mod_cast (show 100*(e:ℝ)*h ≤ u by linarith only [ue,eh])

end ShiftR
