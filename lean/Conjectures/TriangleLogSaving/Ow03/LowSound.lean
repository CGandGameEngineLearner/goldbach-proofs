import Conjectures.TriangleLogSaving.Ow03.LowCore

namespace OW03.Low
open PairErasure Finset OW02

/- The final orthogonality equation is strengthened by adding the probe.
   Its coefficients vanish at all three prescribed places. -/
def shift (b : ℕ) : Vec := fun i => fastR b i + p i

private def Narrow (X : Vec) : Prop := ∀ i ∈ I, |X i| ≤ 2^31

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma rows : ∀ b ∈ range 42, Narrow (fastR b) ∧ Narrow (shift b) := by
  unfold Narrow
  decide +kernel

private lemma small_shift {d : ℕ} (hd : d < 42) : Small (shift d) :=
  fun i hi => lt_of_le_of_lt ((rows d (mem_range.mpr hd)).2 _ hi) (by decide)

private lemma orth_shift {d : ℕ} (hd : d < 42) {v : ℕ → ℝ}
    (hw : obs (w d) v = 0) : ∑ i ∈ I, (shift d i : ℝ) * lin v i = 0 := by
  simp only [shift,Int.cast_add,add_mul,sum_add_distrib,orth_fastR hd hw,orth_p,zero_add]

set_option maxRecDepth 8192 in
private lemma first_small : ∀ i ∈ I, |base i| ≤ 2^29 := by decide +kernel

private lemma first_narrow : Narrow base :=
  fun i hi => le_trans (first_small i hi) (by decide)

private lemma times {a b u v : ℤ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a * b| ≤ u * v := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private lemma diff {a b u v : ℤ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a - b| ≤ u + v := by
  rw [sub_eq_add_neg]
  exact le_trans (abs_add_le _ _) (add_le_add ha (by simpa only [abs_neg] using hb))

private lemma plus {a b u v : ℤ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a + b| ≤ u + v := le_trans (abs_add_le _ _) (add_le_add ha hb)

private lemma bound2 {X Y : Vec} {i j : ℕ} (hx : Narrow X) (hy : Narrow Y)
    (hi : i ∈ I) (hj : j ∈ I) : |det2 X Y i j| ≤ 2^63 := by
  exact le_trans (diff (times (hx i hi) (hy j hj)) (times (hx j hj) (hy i hi))) (by decide)

private lemma bound3 {X Y Z : Vec} {i j k : ℕ} (hx : Narrow X) (hy : Narrow Y)
    (hz : Narrow Z) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) :
    |det3 X Y Z i j k| ≤ 2^96 := by
  exact le_trans (plus (diff
    (times (bound2 hy hz hi hj) (hx k hk))
    (times (bound2 hx hz hi hj) (hy k hk)))
    (times (bound2 hx hy hi hj) (hz k hk))) (by decide)

private lemma bounds {Y Z W : Vec} {i j k : ℕ}
    (hy : Narrow Y) (hz : Narrow Z) (hw : Narrow W)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) :
    ∀ e ∈ I, |base i * det4 base Y Z W i j k e| < (half : ℤ) := by
  intro e he
  have hb := first_narrow
  exact lt_of_le_of_lt (times (first_small i hi) (diff (plus (diff
    (times (bound3 hb hy hz hi hj hk) (hw e he))
    (times (bound3 hb hy hw hi hj hk) (hz e he)))
    (times (bound3 hb hz hw hi hj hk) (hy e he)))
    (times (bound3 hy hz hw hi hj hk) (hb e he)))) (by decide)

private lemma shift_eq (d : ℕ) : pack (shift d) = pack (fastR d) + pack p := by
  suffices h : ∀ n, accum (shift d) n = accum (fastR d) n + accum p n from h 181
  intro n
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    simp only [accum,shift,ih]
    ring

private lemma expand (X Y Z W : Vec) (i j k n : ℕ) :
    det3 X Y Z i j k * accum W n - det3 X Y W i j k * accum Z n +
      det3 X Z W i j k * accum Y n - det3 Y Z W i j k * accum X n =
      accum (det4 X Y Z W i j k) n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    simp only [accum, ← ih, det4]
    ring

private lemma scale (a : ℤ) (V : Vec) :
    a * pack V = pack (fun e => a * V e) := by
  suffices h : ∀ n, a * accum V n = accum (fun e => a * V e) n from h 181
  intro n
  induction n with
  | zero => simp [accum]
  | succ n ih => simp only [accum, mul_add, ih, mul_assoc]

set_option maxHeartbeats 1400000 in
private lemma mark_eq {i j k b c d : ℕ} (hb : b < 42) (hc : c < 42) (hd : d < 42)
    (pi : p i = 0) (pj : p j = 0) (pk : p k = 0) :
    mark i j k b c d =
      flags (pack (fun e => base i * det4 base (fastR b) (fastR c) (shift d) i j k e)) := by
  have H :
      det3 base (fastR b) (fastR c) i j k * pack (shift d) -
      det3 base (fastR b) (shift d) i j k * pack (fastR c) +
      det3 base (fastR c) (shift d) i j k * pack (fastR b) -
      det3 (fastR b) (fastR c) (shift d) i j k * pack base =
      pack (det4 base (fastR b) (fastR c) (shift d) i j k) :=
    expand _ _ _ _ _ _ _ 181
  unfold mark
  rw [← scale,← H,shift_eq]
  apply congrArg flags
  simp only [cross,out,line,fastPack_eq hb,fastPack_eq hc,fastPack_eq hd,
    det3,det2,shift,pi,pj,pk,add_zero]
  ring

set_option maxRecDepth 8192 in
private lemma places : ∀ t ∈ low, t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I ∧
    p t.1 = 0 ∧ p t.2.1 = 0 ∧ p t.2.2 = 0 := by decide +kernel

theorem sound {t : Trio} (ht : t ∈ low) (test : complete t = true)
    {e : ℕ} (he : e ∈ I) (out' : e ∉ ({t.1,t.2.1,t.2.2} : Finset ℕ))
    {b c d : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42) (g : good b c d = true)
    {v : ℕ → ℝ} (hb : obs (w b) v = 0) (hc : obs (w c) v = 0)
    (hd' : obs (w d) v = 0) : HasMinor v t e := by
  have cb := cd.trans hd
  have bb := bc.trans cb
  obtain ⟨hi,hj,hk,pi,pj,pk⟩ := places t ht
  refine ⟨base,fastR b,fastR c,shift d,small_base,small_fastR bb,small_fastR cb,
    small_shift hd,orth_base v,orth_fastR bb hb,orth_fastR cb hc,orth_shift hd hd',?_⟩
  have H := tested test bc cd hd g
  rw [mark_eq bb cb hd pi pj pk] at H
  simp only [mem_insert,mem_singleton,not_or] at out'
  have hh := tag_on he out'.1 out'.2.1 out'.2.2
  rw [← H] at hh
  have hz := flags_sound he (bounds (rows b (mem_range.mpr bb)).1
    (rows c (mem_range.mpr cb)).1 (rows d (mem_range.mpr hd)).2 hi hj hk) hh
  exact right_ne_zero_of_mul hz

end OW03.Low
