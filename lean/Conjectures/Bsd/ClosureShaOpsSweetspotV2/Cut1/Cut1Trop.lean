import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1TropCert

/- The ordered-field interface of openai/math, RankCircuits.Trop,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   The bounds below are proved directly from the W1 comparison relations. -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.Growth
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w : K}

theorem Much.neg_left (h : Much g x y) : Much g (-x) y :=
  (Grow.of_abs_le (show |-x| ≤ |x| by rw [abs_neg])).trans_much h

theorem Much.mul_bounded (h : Much g x y) (b : Grow g z 1) : Much g (x*z) y :=
  (show Grow g (x*z) x by simpa using (Grow.refl x).mul b).trans_much h

private theorem zero_small (g : K) : Much g 0 1 :=
  fun h => one_ne_zero h.eq_zero

private theorem cut_le {a b : K} (h : a ≤ b) (hb : 0 ≤ b) (s : Much g b 1) :
    Much g (max a 0) 1 :=
  (Grow.of_abs_le (by
    rw [abs_of_nonneg (le_max_right a 0), abs_of_nonneg hb]
    exact max_le h hb)).trans_much s

theorem AlmostLE.of_le (h : x ≤ y) : AlmostLE g x y :=
  cut_le (sub_nonpos.mpr h) le_rfl (zero_small g)

theorem AlmostLE.refl (x : K) : AlmostLE g x x := .of_le le_rfl

theorem AlmostLE.trans (h : AlmostLE g x y) (j : AlmostLE g y z) : AlmostLE g x z := by
  refine cut_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _)) (Much.add h j)
  calc x - z = (x - y) + (y - z) := by ring
       _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)

theorem AlmostLE.antisymm (h : AlmostLE g x y) (j : AlmostLE g y x) : AlmostEq g x y := by
  unfold AlmostEq
  rcases le_total y x with e | e
  · simpa only [AlmostLE, AlmostEq, max_eq_left (sub_nonneg.mpr e)] using h
  · rw [← neg_sub]
    exact Much.neg_left (by simpa only [AlmostLE, max_eq_left (sub_nonneg.mpr e)] using j)

theorem AlmostEq.refl (x : K) : AlmostEq g x x :=
  AlmostLE.antisymm (.refl x) (.refl x)

theorem AlmostEq.symm (h : AlmostEq g x y) : AlmostEq g y x := by
  unfold AlmostEq
  rw [← neg_sub]
  exact Much.neg_left h

theorem AlmostEq.trans (h : AlmostEq g x y) (j : AlmostEq g y z) : AlmostEq g x z := by
  unfold AlmostEq
  rw [show x - z = (x-y)+(y-z) by ring]
  exact Much.add h j

theorem AlmostEq.le (h : AlmostEq g x y) : AlmostLE g x y := by
  rcases le_total x y with e | e
  · exact .of_le e
  · unfold AlmostLE
    rw [max_eq_left (sub_nonneg.mpr e)]
    exact h

theorem AlmostLE.add (h : AlmostLE g x y) (j : AlmostLE g z w) :
    AlmostLE g (x+z) (y+w) := by
  refine cut_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _)) (Much.add h j)
  calc x+z-(y+w) = (x-y)+(z-w) := by ring
       _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)

theorem AlmostEq.add (h : AlmostEq g x y) (j : AlmostEq g z w) :
    AlmostEq g (x+z) (y+w) := by
  unfold AlmostEq
  rw [show x+z-(y+w) = (x-y)+(z-w) by ring]
  exact Much.add h j

theorem AlmostLE.mul_right_nonneg (h : AlmostLE g x y) (p : 0 ≤ z) (b : Grow g z 1) :
    AlmostLE g (x*z) (y*z) := by
  refine cut_le ?_ (mul_nonneg (le_max_right _ _) p) (Much.mul_bounded h b)
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) p

theorem AlmostLE.mul_left_nonneg (h : AlmostLE g x y) (p : 0 ≤ z) (b : Grow g z 1) :
    AlmostLE g (z*x) (z*y) := by
  rw [mul_comm z, mul_comm z]
  exact h.mul_right_nonneg p b

theorem AlmostEq.mul_right (h : AlmostEq g x y) (b : Grow g z 1) :
    AlmostEq g (x*z) (y*z) := by
  unfold AlmostEq
  rw [← sub_mul]
  exact Much.mul_bounded h b

theorem AlmostEq.mul_left (h : AlmostEq g x y) (b : Grow g z 1) :
    AlmostEq g (z*x) (z*y) := by
  rw [mul_comm z, mul_comm z]
  exact h.mul_right b

theorem AlmostEq.mul (h : AlmostEq g x y) (j : AlmostEq g z w) (a : Grow g x 1)
    (b : Grow g z 1) : AlmostEq g (x*z) (y*w) := by
  have ay : Grow g y 1 := by simpa using (Much.grow h.symm).add a
  exact (h.mul_right b).trans (j.mul_left ay)

theorem AlmostEq.pow (h : AlmostEq g x y) (a : Grow g x 1) (n : ℕ) :
    AlmostEq g (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h (by simpa using a.pow n) a

scoped instance : Trans (Grow g) (Grow g) (Grow g) := ⟨Grow.trans⟩
scoped instance : Trans (Grow g) (Much g) (Much g) := ⟨Grow.trans_much⟩
scoped instance : Trans (Much g) (Grow g) (Much g) := ⟨Much.trans_grow⟩
scoped instance : Trans (Much g) (Much g) (Much g) := ⟨Much.trans⟩

scoped instance : Trans (AlmostLE g) (AlmostLE g) (AlmostLE g) := ⟨AlmostLE.trans⟩
scoped instance : Trans (AlmostEq g) (AlmostEq g) (AlmostEq g) := ⟨AlmostEq.trans⟩
scoped instance : Trans (AlmostLE g) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => h.trans j.le⟩
scoped instance : Trans (AlmostEq g) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => h.le.trans j⟩

scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j⟩
scoped instance : Trans (AlmostLE g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.trans (.of_le j)⟩
scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j.le⟩
scoped instance : Trans (AlmostEq g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.le.trans (.of_le j)⟩

end Conjectures.Bsd.ShaAvArenaV2.Growth
