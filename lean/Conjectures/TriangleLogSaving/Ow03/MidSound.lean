import Conjectures.TriangleLogSaving.Ow03.MidNorm

namespace OW03.Mid
open PairErasure Finset

/- The two projected rows give a 2-by-2 minor. Its expansion equals
   the desired 4-by-4 determinant times the initial 2-by-2 pivot.
   Only the implication from a nonzero product is required. -/
private def wedge (i j k b c e : ℕ) : ℤ :=
  dir (minor i j b k) * dir (minor i j c k) *
  (minor i j b k * minor i j c e - minor i j c k * minor i j b e)

private theorem blend (a b d : ℤ) (X Y : Vec) :
    pack (fun e => d * (a * X e - b * Y e)) = d * (a * pack X - b * pack Y) := by
  suffices h : ∀ n, accum (fun e => d * (a * X e - b * Y e)) n =
      d * (a * accum X n - b * accum Y n) from h 181
  intro n
  induction n with
  | zero => simp [accum]
  | succ n ih => simp only [accum,ih]; ring

private theorem dir_abs (x : ℤ) : |dir x| = 1 := by
  unfold dir
  split <;> norm_num

private theorem wedge_bound {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (b c : ℕ) : ∀ e ∈ I, |wedge i j k b c e| < (half:ℤ) := by
  intro e he
  have mul (x y : ℕ) :
      |minor i j x k * minor i j y e| ≤ 2^76*2^76 := by
    rw [abs_mul]
    exact mul_le_mul (minor_bound hi hj x k hk).le (minor_bound hi hj y e he).le
      (abs_nonneg _) (by norm_num)
  unfold wedge half
  rw [abs_mul,abs_mul,dir_abs,dir_abs,one_mul,one_mul,sub_eq_add_neg]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_neg]
  exact lt_of_le_of_lt (add_le_add (mul b c) (mul c b)) (by decide)

private theorem signal_eq {i j k b c : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (hb : b < 42) (hc : c < 42) :
    signal i j k b c = flags (pack (wedge i j k b c)) := by
  let L := weight i j k b * oriented i j k c + tops + weight i j k c * tops
  let R := weight i j k c * oriented i j k b + weight i j k b * tops
  have e : (L:ℤ) - R = pack (wedge i j k b c) + tops := by
    dsimp only [L,R]
    push_cast
    rw [weight_eq,weight_eq,oriented_eq hi hj hc,oriented_eq hi hj hb]
    change _ = pack (fun e => wedge i j k b c e) + _
    simp only [wedge,blend]
    ring
  have eq : L - R = (pack (wedge i j k b c) + tops).toNat := by
    rw [← e,Int.toNat_sub',Int.toNat_natCast]
  change (((L-R) &&& lows)+lows) &&& tops = _
  rw [eq]
  rfl

set_option maxHeartbeats 2400000 in
private theorem pivot (X Y Z W : Vec) (i j k e : ℕ) :
    det3 X Y Z i j k * det3 X Y W i j e - det3 X Y W i j k * det3 X Y Z i j e =
      det2 X Y i j * det4 X Y Z W i j k e := by
  unfold det4 det3 det2
  ring

theorem signal_sound {i j k b c e : ℕ} (hb : b < 42) (hc : c < 42)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (he : e ∈ I)
    (ok : (signal i j k b c).testBit (slot e) = true) :
    det4 u p (fastR b) (fastR c) i j k e ≠ 0 := by
  rw [signal_eq hi hj hb hc] at ok
  have nz := flags_sound he (wedge_bound hi hj hk b c) ok
  intro h
  apply nz
  unfold wedge minor
  rw [pivot,h,mul_zero,mul_zero]

end OW03.Mid
