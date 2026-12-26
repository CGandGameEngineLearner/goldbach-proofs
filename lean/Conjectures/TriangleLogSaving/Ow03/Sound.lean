import Conjectures.TriangleLogSaving.Ow03.Fields

namespace OW03
open PairErasure Finset

private theorem sub_le_abs' (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

private theorem product_bound {a b c d : ℤ} (h : |a| < c) (g : |b| < d) :
    |a * b| ≤ c * d := by
  rw [abs_mul]
  exact mul_le_mul h.le g.le (abs_nonneg _) ((abs_nonneg _).trans h.le)

theorem det2_bound {X Y : Vec} {i j : ℕ} (hx : Small X) (hy : Small Y)
    (hi : i ∈ I) (hj : j ∈ I) : |det2 X Y i j| < 2^74 := by
  have a := product_bound (hx i hi) (hy j hj)
  have b := product_bound (hx j hj) (hy i hi)
  unfold det2
  exact lt_of_le_of_lt (sub_le_abs' _ _) (by omega)

theorem det3_bound {X Y Z : Vec} {i j k : ℕ} (hx : Small X) (hy : Small Y) (hz : Small Z)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) : |det3 X Y Z i j k| < 2^112 := by
  have a := product_bound (det2_bound hy hz hi hj) (hx k hk)
  have b := product_bound (det2_bound hx hz hi hj) (hy k hk)
  have c := product_bound (det2_bound hx hy hi hj) (hz k hk)
  unfold det3
  exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add_left (sub_le_abs' _ _) _)) (by omega)

theorem det4_bound {X Y Z W : Vec} {i j k e : ℕ}
    (hx : Small X) (hy : Small Y) (hz : Small Z) (hw : Small W)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (he : e ∈ I) :
    |det4 X Y Z W i j k e| < (half:ℤ) := by
  have a := product_bound (det3_bound hx hy hz hi hj hk) (hw e he)
  have b := product_bound (det3_bound hx hy hw hi hj hk) (hz e he)
  have c := product_bound (det3_bound hx hz hw hi hj hk) (hy e he)
  have d := product_bound (det3_bound hy hz hw hi hj hk) (hx e he)
  unfold det4 half
  exact lt_of_le_of_lt ((sub_le_abs' _ _).trans (add_le_add_left
    ((abs_add_le _ _).trans (add_le_add_left (sub_le_abs' _ _) _)) _)) (by omega)

private theorem pack3 (X Y Z : Vec) (i j : ℕ) (n : ℕ) :
    det2 Y Z i j * accum X n - det2 X Z i j * accum Y n + det2 X Y i j * accum Z n =
    accum (det3 X Y Z i j) n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    simp only [accum,← ih,det3]
    ring

private theorem pack4 (X Y Z W : Vec) (i j k : ℕ) (n : ℕ) :
    det3 X Y Z i j k * accum W n - det3 X Y W i j k * accum Z n +
    det3 X Z W i j k * accum Y n - det3 Y Z W i j k * accum X n =
    accum (det4 X Y Z W i j k) n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    simp only [accum,← ih,det4]
    ring

theorem mask3_sound {X Y Z : Vec} {i j e : ℕ}
    (hx : Small X) (hy : Small Y) (hz : Small Z)
    (hi : i ∈ I) (hj : j ∈ I) (he : e ∈ I)
    (ok : (mask3 X Y Z i j).testBit (slot e) = true) : det3 X Y Z i j e ≠ 0 := by
  unfold mask3 pack at ok
  rw [pack3] at ok
  exact flags_sound (X := det3 X Y Z i j) he
    (fun _ hf => lt_trans (det3_bound hx hy hz hi hj hf) (by decide)) ok

theorem mask4_sound {X Y Z W : Vec} {i j k e : ℕ}
    (hx : Small X) (hy : Small Y) (hz : Small Z) (hw : Small W)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (he : e ∈ I)
    (ok : (mask4 X Y Z W i j k).testBit (slot e) = true) : det4 X Y Z W i j k e ≠ 0 := by
  unfold mask4 pack at ok
  rw [pack4] at ok
  exact flags_sound (X := det4 X Y Z W i j k) he
    (fun _ hf => det4_bound hx hy hz hw hi hj hk hf) ok

end OW03
