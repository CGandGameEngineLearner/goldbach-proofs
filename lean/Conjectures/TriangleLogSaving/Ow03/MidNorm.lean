import Conjectures.TriangleLogSaving.Ow03.MidBase

namespace OW03.Mid
open PairErasure Finset

set_option maxRecDepth 8192 in
private theorem norms : ∀ i ∈ I, |u i| < 2^29 ∧ |p i| < 2^11 := by decide +kernel

private theorem max_R (b i : ℕ) : |fastR b i| < 2^32 := by
  have limit (x : ℕ) : |(((x &&& 0xffffffff : ℕ) : ℤ) - 2147483648)| < (2:ℤ)^32 := by
    have hm : (x &&& 0xffffffff) ≤ 0xffffffff := Nat.and_le_right
    rw [abs_lt]
    omega
  exact limit _

private theorem twobound {a b c d A B : ℤ} (ha : |a| < A) (hb : |b| < B)
    (hc : |c| < A) (hd : |d| < B) : |a*b-c*d| ≤ 2*A*B := by
  have h₁ := mul_le_mul ha.le hb.le (abs_nonneg _) ((abs_nonneg _).trans ha.le)
  have h₂ := mul_le_mul hc.le hd.le (abs_nonneg _) ((abs_nonneg _).trans hc.le)
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_mul]
  linarith

theorem minor_bound {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (b : ℕ) :
    ∀ e ∈ I, |minor i j b e| < 2^76 := by
  intro e he
  have a : |det2 p (fastR b) i j| ≤ 2*2^11*2^32 :=
    twobound (norms i hi).2 (max_R b j) (norms j hj).2 (max_R b i)
  have c : |det2 u (fastR b) i j| ≤ 2*2^29*2^32 :=
    twobound (norms i hi).1 (max_R b j) (norms j hj).1 (max_R b i)
  have d : |det2 u p i j| ≤ 2*2^29*2^11 :=
    twobound (norms i hi).1 (norms j hj).2 (norms j hj).1 (norms i hi).2
  have x := mul_le_mul a (norms e he).1.le (abs_nonneg _) (by norm_num)
  have y := mul_le_mul c (norms e he).2.le (abs_nonneg _) (by norm_num)
  have z := mul_le_mul d (max_R b e).le (abs_nonneg _) (by norm_num)
  unfold minor det3
  rw [sub_eq_add_neg]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) ?_
  rw [abs_mul,abs_neg,abs_mul,abs_mul]
  omega

theorem packed_eq {b i j : ℕ} (hb : b < 42) : packed i j b = pack (minor i j b) := by
  unfold packed
  rw [fastPack_eq hb]
  suffices h : ∀ n : ℕ, det2 p (fastR b) i j * accum u n -
      det2 u (fastR b) i j * accum p n + det2 u p i j * accum (fastR b) n =
      accum (minor i j b) n from h 181
  intro n
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum,accum,accum,accum,← ih]
    unfold minor det3
    ring

private theorem pack_abs {V : Vec} (h : ∀ i ∈ I, |V i| < 2^76) : |pack V| ≤ (tops:ℤ) := by
  have top : (tops:ℤ) = accum (fun _ => (half:ℤ)) 181 := by decide +kernel
  rw [top]
  suffices hh : ∀ n ≤ 181, |accum V n| ≤ accum (fun _ => (half:ℤ)) n from hh 181 le_rfl
  intro n hn
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum,accum]
    refine (abs_add_le _ _).trans (add_le_add (ih (by omega)) ?_)
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ word n)]
    exact mul_le_mul_of_nonneg_right ((h n (mem_range.mpr hn)).le.trans (by decide)) (by positivity)

def dir (x : ℤ) : ℤ := if x < 0 then -1 else 1

theorem weight_eq (i j k b : ℕ) :
    (weight i j k b : ℤ) = dir (minor i j b k) * minor i j b k := by
  rw [weight,Int.natCast_natAbs]
  unfold dir
  split
  · rw [abs_of_neg (by assumption),neg_one_mul]
  · rw [abs_of_nonneg (by omega),one_mul]

theorem oriented_eq {i j k b : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hb : b < 42) :
    (oriented i j k b : ℤ) = tops + dir (minor i j b k) * pack (minor i j b) := by
  have h := abs_le.mp (pack_abs (minor_bound hi hj b))
  unfold oriented dir
  rw [packed_eq hb]
  split
  · rw [neg_one_mul,Int.toNat_of_nonneg (by omega)]
  · rw [one_mul,Int.toNat_of_nonneg (by omega)]

end OW03.Mid
