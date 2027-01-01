import Conjectures.TriangleLogSaving.Gz02.Cover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace GZ02
open Finset

abbrev B : ℕ := 131072

def pack (n : ℕ) (f : ℕ → ℕ) := ∑ k ∈ range (n+1), f k * B^k
def dig (x k : ℕ) := x / B^k % B
def Fits (n : ℕ) (f : ℕ → ℕ) := ∀ k ≤ n, f k < B

variable {n m i j x y : ℕ} {f g : ℕ → ℕ}

lemma powB (i : ℕ) : B^i = 2^(17*i) := by rw [pow_mul]; rfl

lemma pack_succ (n : ℕ) (f : ℕ → ℕ) :
    pack (n+1) f = f 0 + B * pack n (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', add_comm]
  simp only [pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

lemma pack_zero (f : ℕ → ℕ) : pack 0 f = f 0 := by simp [pack]

lemma dig_succ (x i : ℕ) : dig x (i+1) = dig (x/B) i := by
  simp only [dig, Nat.div_div_eq_div_mul, pow_succ']

lemma dig_pack (hf : Fits n f) (hi : i ≤ n) : dig (pack n f) i = f i := by
  induction n generalizing i f with
  | zero =>
    obtain rfl : i=0 := by omega
    simpa [pack_zero,dig] using Nat.mod_eq_of_lt (hf 0 (by omega))
  | succ n ih =>
    rw [pack_succ]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [dig_succ, Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt h0, zero_add]
      exact ih (f := fun i => f (i+1)) (fun k hk => hf _ (by omega)) (by omega)

lemma pack_lt (hf : Fits n f) : pack n f < B^(n+1) := by
  induction n generalizing f with
  | zero => rw [pack_zero, pow_one]; exact hf 0 le_rfl
  | succ n ih =>
    have h := ih (f := fun i => f (i+1)) (fun i hi => hf _ (by omega))
    have h0 := hf 0 (by omega)
    rw [pack_succ, pow_succ']
    unfold B at *
    omega

lemma pack_dig (h : x < B^(n+1)) : pack n (dig x) = x := by
  induction n generalizing x with
  | zero => simpa [pack_zero,dig] using Nat.mod_eq_of_lt (show x<B by simpa using h)
  | succ n ih =>
    rw [pack_succ]
    simp only [dig_succ]
    have hr : x/B < B^(n+1) := (Nat.div_lt_iff_lt_mul (by decide : 0<B)).mpr (by rwa [pow_succ] at h)
    rw [ih hr]
    simpa [dig, add_comm] using Nat.div_add_mod x B

lemma dig_ext (h : ∀ k, dig x k = dig y k) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hh := congrArg (fun w : ℕ => w.testBit (i % 17)) (h (i / 17))
  have hi : i % 17 < 17 := Nat.mod_lt _ (by decide)
  simp only [dig, show B = 2^17 by decide, ← pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, hi, decide_true, Bool.true_and, Nat.mod_add_div] at hh
  exact hh

lemma dig_large (hf : Fits n f) (h : n < i) : dig (pack n f) i = 0 := by
  have e := (pack_lt hf).trans_le (Nat.pow_le_pow_right (by decide : 0 < B) h)
  rw [dig, Nat.div_eq_of_lt e, Nat.zero_mod]

lemma digBit (x k i : ℕ) : (dig x k).testBit i = (decide (i < 17) && x.testBit (i + 17*k)) := by
  rw [dig, powB, show B = 2^17 by decide, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

lemma bit_land (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

lemma bit_lor (x y i : ℕ) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

lemma dig_land (x y k : ℕ) : dig (Nat.land x y) k = Nat.land (dig x k) (dig y k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [digBit, bit_land]
  cases decide (i < 17) <;> simp

lemma dig_lor (x y k : ℕ) : dig (Nat.lor x y) k = Nat.lor (dig x k) (dig y k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [digBit, bit_lor]
  cases decide (i < 17) <;> simp

lemma land_le (x y : ℕ) : Nat.land x y ≤ x := Nat.and_le_left
lemma land_le' (x y : ℕ) : Nat.land x y ≤ y := Nat.and_le_right

lemma lor_lt {x y : ℕ} (h : x<2^i) (h' : y<2^i) : Nat.lor x y < 2^i := by
  refine Nat.lt_pow_two_of_testBit _ (fun k hk => ?_)
  rw [bit_lor, Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hk)),
    Nat.testBit_eq_false_of_lt (h'.trans_le (Nat.pow_le_pow_right (by decide) hk))]
  rfl

lemma pack_eq (h : ∀ i ≤ n, f i = g i) : pack n f = pack n g := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Nat.le_of_lt_succ (mem_range.mp hk))]

lemma pack_land (hf : Fits n f) (hg : Fits n g) :
    Nat.land (pack n f) (pack n g) = pack n (fun k => Nat.land (f k) (g k)) := by
  have hk : Fits n (fun k => Nat.land (f k) (g k)) := fun k h => lt_of_le_of_lt (land_le _ _) (hf k h)
  apply dig_ext
  intro k
  rw [dig_land]
  by_cases h : k ≤ n
  · rw [dig_pack hf h, dig_pack hg h, dig_pack hk h]
  · rw [dig_large hf (by omega), dig_large hg (by omega), dig_large hk (by omega)]; rfl

lemma pack_lor (hf : Fits n f) (hg : Fits n g) :
    Nat.lor (pack n f) (pack n g) = pack n (fun k => Nat.lor (f k) (g k)) := by
  have hk : Fits n (fun k => Nat.lor (f k) (g k)) := fun k h =>
    lor_lt (i:=17) (hf k h) (hg k h)
  apply dig_ext
  intro k
  rw [dig_lor]
  by_cases h : k ≤ n
  · rw [dig_pack hf h, dig_pack hg h, dig_pack hk h]
  · rw [dig_large hf (by omega), dig_large hg (by omega), dig_large hk (by omega)]; rfl

lemma pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun k => f k + g k) := by
  simp only [pack, add_mul, sum_add_distrib]

lemma pack_sub (h : ∀ k ≤ n, g k ≤ f k) :
    pack n f - pack n g = pack n (fun k => f k - g k) := by
  unfold pack
  simp only [Nat.sub_mul]
  exact (sum_tsub_distrib _ (fun k hk => Nat.mul_le_mul_right _ (h k (Nat.le_of_lt_succ (mem_range.mp hk))))).symm

lemma pack_scale (n : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    pack n f * t = pack n (fun k => f k * t) := by
  simp only [pack, Finset.sum_mul, mul_right_comm _ _ t]

lemma unit_pack (n : ℕ) : unit n = pack n (fun _ => 1) := by
  have aux : B^(n+1) = 1 + 131071 * pack n (fun _ => 1) := by
    induction n with
    | zero => rw [pack_zero]; decide
    | succ n ih =>
      rw [pow_succ', pack_succ, ih]
      unfold B
      ring
  change (1 <<< (17*(n+1)) - 1) / 131071 = _
  rw [Nat.shiftLeft_eq, one_mul, ←powB, aux, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by decide)]

lemma unit_mul (n t : ℕ) : unit n * t = pack n (fun _ => t) := by
  simp only [unit_pack, pack_scale, one_mul]

lemma pack_mod (h : (∑ k ∈ range (n+1), f k) < 131071) :
    pack n f % 131071 = ∑ k ∈ range (n+1), f k := by
  rw [←Nat.mod_eq_of_lt h]
  have aux (n : ℕ) (f : ℕ → ℕ) :
      pack n f % 131071 = (∑ k ∈ range (n+1), f k) % 131071 := by
    induction n generalizing f with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack_succ, sum_range_succ', Nat.add_mod, Nat.mul_mod, ih]
      simp only [show B % 131071 = 1 by decide, one_mul, Nat.mod_mod]
      rw [add_comm, ←Nat.add_mod]
  exact aux n f

end GZ02

namespace GZ02
open Finset

def cv (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) :=
  ∑ i ∈ range (n+1), if i ≤ k ∧ k-i ≤ m then f i * g (k-i) else 0

variable {n m i j x y k : ℕ} {f g h l : ℕ → ℕ}

lemma cv_double (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    cv n m f g k = ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
      if i+j=k then f i * g j else 0 := by
  unfold cv
  apply sum_congr rfl
  intro i _
  by_cases hi : i ≤ k ∧ k-i ≤ m
  · rw [ite_eq_left hi, sum_eq_single (k-i), ite_eq_left (show i+(k-i)=k by omega)]
    · intro j _ hj; rw [ite_eq_right (by omega)]
    · simp [show k-i<m+1 by omega]
  · rw [ite_eq_right hi]
    symm
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    rw [ite_eq_right (by omega)]

lemma pack_mul (n m : ℕ) (f g : ℕ → ℕ) :
    pack n f * pack m g = pack (n+m) (cv n m f g) := by
  unfold pack
  simp only [cv_double, sum_mul, mul_sum]
  rw [sum_comm]
  nth_rw 2 [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s := range (n+m+1))]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hi hj
  rw [sum_eq_single (i+j)]
  · rw [ite_eq_left rfl, pow_add]
    ring
  · intro k _ hk
    rw [ite_eq_right (Ne.symm hk), zero_mul]
  · simp [show i+j<n+m+1 by omega]

lemma cv_le {a b : ℕ} (hf : ∀ i ≤ n, f i ≤ a) (hg : ∀ j ≤ m, g j ≤ b) (k : ℕ) :
    cv n m f g k ≤ (n+1)*(a*b) := by
  unfold cv
  have q : (n+1)*(a*b) = ∑ _i ∈ range (n+1), a*b := by simp
  rw [q]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  split
  · next h => exact Nat.mul_le_mul (hf _ (by omega)) (hg _ h.2)
  · exact Nat.zero_le _

lemma cv_mono (hf : ∀ i ≤ n, f i ≤ h i) (hg : ∀ j ≤ m, g j ≤ l j) (k : ℕ) :
    cv n m f g k ≤ cv n m h l k := by
  unfold cv
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  split
  · next h => exact Nat.mul_le_mul (hf _ (by omega)) (hg _ h.2)
  · exact le_rfl

lemma cv_tight (hf : ∀ i ≤ n, f i ≤ h i) (hg : ∀ j ≤ m, g j ≤ l j)
    (he : cv n m f g k = cv n m h l k) (hi : i≤n) (hj : j≤m) (hk : i+j=k) :
    f i * g j = h i * l j := by
  subst k
  rw [cv_double, cv_double] at he
  have mono (a b) (ha : a ∈ range (n+1)) (hb : b ∈ range (m+1)) :
     (if a+b=i+j then f a * g b else 0) ≤ (if a+b=i+j then h a * l b else 0) := by
    simp only [mem_range] at ha hb
    split
    · exact Nat.mul_le_mul (hf _ (by omega)) (hg _ (by omega))
    · exact le_rfl
  have h1 := (sum_eq_sum_iff_of_le (fun a ha => sum_le_sum (fun b hb => mono a b ha hb))).mp he
  have h2 := (sum_eq_sum_iff_of_le (fun b hb => mono i b (mem_range.mpr (by omega)) hb)).mp
    (h1 i (mem_range.mpr (by omega)))
  simpa using h2 j (mem_range.mpr (by omega))

lemma cv_comm (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) : cv n m f g k = cv m n g f k := by
  rw [cv_double, cv_double, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [add_comm j i, mul_comm (f j)]

lemma cv_pos (hpos : 0 < cv n m f g k) :
    ∃ i ≤ n, ∃ j ≤ m, i+j=k ∧ 0 < f i ∧ 0 < g j := by
  by_contra h
  suffices cv n m f g k = 0 by omega
  rw [cv_double]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  simp only [mem_range] at hi hj
  split
  · next e =>
      by_cases a : 0 < f i
      · have b : g j = 0 := by
          by_contra b
          exact h ⟨i, by omega, j, by omega, e, a, by omega⟩
        simp [b]
      · simp [show f i = 0 by omega]
  · rfl

lemma pack_land_any (hf : Fits n f) (y : ℕ) :
    Nat.land (pack n f) y = pack n (fun k => Nat.land (f k) (dig y k)) := by
  have hh : Fits n (fun k => Nat.land (f k) (dig y k)) := fun k hk =>
    lt_of_le_of_lt (land_le _ _) (hf k hk)
  apply dig_ext
  intro k
  rw [dig_land]
  by_cases hk : k ≤ n
  · rw [dig_pack hf hk, dig_pack hh hk]
  · rw [dig_large hf (by omega), dig_large hh (by omega)]
    exact Nat.zero_and _

lemma land_small (x : ℕ) (h : x < 65536) : Nat.land 65535 x = x := by
  change (2^16-1) &&& x = x
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

lemma land_hi (x : ℕ) (h : 65536 ≤ x) (hu : x < B) : Nat.land x 65536 = 65536 := by
  change x &&& 2^16 = 2^16
  rw [Nat.and_two_pow]
  have bit : x.testBit 16 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    unfold B at hu
    exact decide_eq_true (by omega)
  simp [bit]

lemma dig_shr (x n k : ℕ) : dig (Nat.shiftRight x (17*n)) k = dig x (n+k) := by
  change dig (x >>> (17*n)) k = _
  rw [Nat.shiftRight_eq_div_pow, ←powB, dig, dig, Nat.div_div_eq_div_mul, pow_add]

lemma hiBit (n x : ℕ) : Nat.land (unit n) (Nat.shiftRight x 16) =
    pack n (fun k => dig x k / 65536) := by
  rw [unit_pack, pack_land_any (fun _ _ => by decide)]
  apply pack_eq
  intro i _
  change 1 &&& dig (x >>> 16) i = _
  rw [Nat.and_comm]
  change dig (x >>> 16) i &&& (2^1-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, dig, dig, Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (by decide : 2^1 ∣ B), Nat.div_div_eq_div_mul,
    mul_comm, ←Nat.div_div_eq_div_mul]
  exact (Nat.mod_mul_right_div_self (x / B^i) 65536 2).symm

lemma nz_pack (hf : ∀ i ≤ n, f i ≤ 65535) :
    nz (unit n) (pack n f) = pack n (fun k => if f k = 0 then 0 else 1) := by
  unfold nz
  change Nat.land (unit n) (Nat.shiftRight (pack n f + unit n * 65535) 16) = _
  rw [hiBit, unit_mul, pack_add]
  apply pack_eq
  intro i hi
  rw [dig_pack (fun j hj => by have := hf j hj; unfold B; omega) hi]
  have := hf i hi
  split <;> omega

lemma take1_pack (hf : ∀ i ≤ n, f i ≤ 65535) (hy : y ≤ 65535) :
    take1 (unit n) (pack n f) y =
      pack n (fun i => if Nat.land (f i) y = 0 then 0 else 1) := by
  unfold take1
  change nz _ (Nat.land _ (unit n * y)) = _
  rw [unit_mul, pack_land (fun i hi => by have := hf i hi; unfold B; omega)
    (fun _ _ => by unfold B; omega)]
  exact nz_pack (fun i hi => (land_le _ _).trans (hf i hi))

lemma touch_pack (hn : n ≤ 120) (hf : ∀ i ≤ n, f i ≤ 1) (hg : ∀ i ≤ n+n, g i ≤ 1) :
    touch (unit n) (17*n) (pack (n+n) g) (pack n f) =
      pack n (fun k => if cv n (n+n) f g (n+k) = 0 then 0 else 1) := by
  have h1 (k : ℕ) : cv n (n+n) f g k < 65536 := by
    have := cv_le hf hg k
    omega
  have h2 : Fits (n+(n+n)) (cv n (n+n) f g) := fun k _ => by
    have := h1 k; unfold B; omega
  unfold touch
  change nz _ (Nat.land (unit n * 65535) (Nat.shiftRight (pack n f * pack (n+n) g) _)) = _
  rw [unit_mul, pack_mul, pack_land_any (fun _ _ => by decide)]
  have aux (k) (hk : k≤n) : Nat.land 65535
      (dig (Nat.shiftRight (pack (n+(n+n)) (cv n (n+n) f g)) (17*n)) k) =
      cv n (n+n) f g (n+k) := by
    rw [dig_shr, dig_pack h2 (by omega), land_small _ (h1 _)]
  rw [pack_eq aux]
  exact nz_pack (fun k _ => Nat.le_of_lt_succ (h1 _))

lemma pre_pack (hf : Fits n f) (k : ℕ) :
    pre (pack n f) k = pack n (fun i => if i<k then f i else 0) := by
  have hk : Fits n (fun i => if i<k then f i else 0) := by
    intro i hi
    dsimp
    split
    · exact hf _ hi
    · decide
  change (pack n f &&& (1 <<< (k * 17) - 1)) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  have e (x : ℕ) : (dig x (i/17)).testBit (i % 17) = x.testBit i := by
    rw [digBit, Nat.mod_add_div, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]
  rw [Nat.testBit_mod_two_pow, ←e, ←e (pack n _)]
  by_cases h : i / 17 ≤ n
  · rw [dig_pack hf h, dig_pack hk h]
    split
    · rw [decide_eq_true (by omega), Bool.true_and]
    · rw [decide_eq_false (by omega), Bool.false_and, Nat.zero_testBit]
  · rw [dig_large hf (by omega), dig_large hk (by omega)]
    simp

end GZ02

namespace GZ02

def col (f t : ℕ) := if f.testBit t then 1 else 0
abbrev A := col 0xff00
abbrev D := col 0xf0f0
abbrev U := col 0xcccc
abbrev V := col 0xaaaa

def flip (t : ℕ) := 8*D t + 4*A t + 2*V t + U t

def P (t : ℕ) : ℤ := A t - (U t : ℤ)
def Q (t : ℕ) : ℤ := D t - (U t : ℤ)
def C (t : ℕ) : ℤ := A t + (D t : ℤ) - U t - V t

def Twin (f g : ℕ) := ∀ t < 16, f.testBit t = g.testBit (flip t)
def Has (x k t : ℕ) := (dig x k).testBit t = true
def Keeps (n x : ℕ) (z : ℕ → ℕ) := ∀ k ≤ n, Has x k (z k)
def Sub (n x y : ℕ) := ∀ k ≤ n, ∀ t < 16, Has x k t → Has y k t

structure Grid (n x : ℕ) : Prop where
  bound : x < B^(n+1)
  small : ∀ k ≤ n, dig x k < 65536
  symm : ∀ k ≤ n, Twin (dig x k) (dig x (n-k))

variable {n m i j k t x y f g : ℕ} {z : ℕ → ℕ}

lemma col_le (f t : ℕ) : col f t ≤ 1 := by unfold col; split <;> decide

lemma flip_all (ht : t < 16) : flip t < 16 ∧ flip (flip t) = t ∧ A (flip t) = D t ∧
    D (flip t) = A t ∧ U (flip t) = V t ∧ V (flip t) = U t := by
  interval_cases t <;> decide

lemma flip_lt (ht : t < 16) : flip t<16 := (flip_all ht).1
lemma flip_flip (ht : t < 16) : flip (flip t)=t := (flip_all ht).2.1
lemma A_flip (ht : t < 16) : A (flip t)=D t := (flip_all ht).2.2.1
lemma D_flip (ht : t < 16) : D (flip t)=A t := (flip_all ht).2.2.2.1
lemma U_flip (ht : t < 16) : U (flip t)=V t := (flip_all ht).2.2.2.2.1
lemma V_flip (ht : t < 16) : V (flip t)=U t := (flip_all ht).2.2.2.2.2

lemma Twin.rev (h : Twin f g) : Twin g f := by
  intro t ht
  rw [h _ (flip_lt ht), flip_flip ht]

lemma Twin.flip_col (h : Twin f g) (ht : t<16) : col f t = col g (flip t) := by
  rw [col, col, h _ ht]

lemma twinA : Twin 0xff00 0xf0f0 := by intro t ht; interval_cases t <;> decide
lemma twinU : Twin 0xcccc 0xaaaa := by intro t ht; interval_cases t <;> decide
lemma twinNA : Twin 0xff 0xf0f := by intro t ht; interval_cases t <;> decide
lemma twinNU : Twin 0x3333 0x5555 := by intro t ht; interval_cases t <;> decide

lemma Grid.has_bound (h : Grid n x) (hk : k ≤ n) (ht : Has x k t) : t < 16 := by
  by_contra! e
  exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt
    ((h.small k hk).trans_le (Nat.pow_le_pow_right (by decide : 0<2) e))).symm.trans ht)

lemma Grid.has_flip (h : Grid n x) (hk : k ≤ n) (ht : t<16) :
    Has x k t ↔ Has x (n-k) (flip t) := by
  rw [Has, Has, h.symm k hk t ht]

lemma Grid.packed (h : Grid n x) : pack n (dig x) = x := pack_dig h.bound

lemma Grid.fit (h : Grid n x) : Fits n (dig x) := fun k hk =>
  (h.small k hk).trans (by decide : 65536<B)

lemma Keeps.ne (h : Keeps n x z) : x ≠ 0 := by
  intro e
  have := h 0 (by omega)
  simp [Has,dig,e] at this

lemma has_land (x y k t : ℕ) : Has (Nat.land x y) k t ↔ Has x k t ∧ Has y k t := by
  simp only [Has, dig_land, bit_land, Bool.and_eq_true]

lemma has_lor (x y k t : ℕ) : Has (Nat.lor x y) k t ↔ Has x k t ∨ Has y k t := by
  simp only [Has, dig_lor, bit_lor, Bool.or_eq_true]

lemma bit_cut (x y i : ℕ) : (cut x y).testBit i = (x.testBit i && !y.testBit i) := by
  change (x ^^^ Nat.land x y).testBit i = _
  rw [Nat.testBit_xor, bit_land]
  cases x.testBit i <;> cases y.testBit i <;> rfl

lemma dig_cut (x y k : ℕ) : dig (cut x y) k = cut (dig x k) (dig y k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [digBit, bit_cut]
  cases decide (i < 17) <;> simp

lemma has_cut (x y k t : ℕ) : Has (cut x y) k t ↔ Has x k t ∧ ¬ Has y k t := by
  simp [Has, dig_cut, bit_cut]

lemma cut_le (x y : ℕ) : cut x y ≤ x := by
  have : Nat.land x (cut x y) = cut x y := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bit_land, bit_cut]
    cases x.testBit i <;> rfl
  exact this ▸ (land_le x (cut x y))

lemma Grid.tighten (h : Grid n x) (hb : y ≤ x) (hs : ∀ i ≤ n, dig y i ≤ dig x i)
    (hτ : ∀ i ≤ n, ∀ t<16, Has y i t ↔ Has y (n-i) (flip t)) : Grid n y where
  bound := lt_of_le_of_lt hb h.bound
  small := fun i hi => lt_of_le_of_lt (hs i hi) (h.small i hi)
  symm := by
    intro i hi t ht
    exact Bool.eq_iff_iff.mpr (hτ i hi t ht)

lemma Grid.cut_ok (h : Grid n x) (symm : ∀ i ≤ n, ∀ t < 16, Has y i t ↔ Has y (n-i) (flip t)) :
    Grid n (cut x y) :=
  h.tighten (cut_le _ _) (fun i _ => by rw [dig_cut]; exact cut_le _ _) (by
    intro i hi t ht
    rw [has_cut, has_cut, symm i hi t ht, h.has_flip hi ht])

lemma Has.abs (ht : t < 17) : Has x k t ↔ x.testBit (t+17*k) = true := by
  simp [Has, digBit, ht]

lemma has_unit_mul (hk : k ≤ n) (hf : f < B) :
    Has (unit n * f) k t ↔ f.testBit t = true := by
  rw [Has, unit_mul, dig_pack (fun _ _ => hf) hk]

lemma has_shift (ht : t < 16) (hf : f < 65536) :
    Has (Nat.shiftLeft f (17*i)) k t ↔ i=k ∧ f.testBit t = true := by
  rw [Has.abs (by omega)]
  change (f <<< (17*i)).testBit _ = true ↔ _
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy i k with hi|hi|hi
  · have h : 16 ≤ t+17*k-17*i := by omega
    rw [Nat.testBit_eq_false_of_lt (hf.trans_le (Nat.pow_le_pow_right (by decide : 0<2) h))]
    simp [hi.ne]
  · subst i; simp
  · simp [show ¬ t+17*k≥17*i by omega, hi.ne']

lemma comp_mask (hf : f < 65536) : Nat.xor 65535 f < 65536 := by
  apply Nat.lt_pow_two_of_testBit (n:=16)
  intro i hi
  change (65535 ^^^ f).testBit i = _
  have hu := Nat.pow_le_pow_right (by decide : 0<2) hi
  rw [Nat.testBit_xor, Nat.testBit_eq_false_of_lt
    ((show 65535<2^16 by decide).trans_le hu), Nat.testBit_eq_false_of_lt (hf.trans_le hu)]
  rfl

lemma has_clip (hi : i≤n) (hk : k≤n) (ht : t<16) (hf : f<65536) (hg : g<65536) :
    Has (clip n i f g) k t ↔
      (i=k → f.testBit t=true) ∧ (n-i=k → g.testBit t=true) := by
  unfold clip
  change Has (cut (unit n * 65535) (Nat.lor (Nat.shiftLeft (Nat.xor 65535 f) (17*i))
    (Nat.shiftLeft (Nat.xor 65535 g) (17*(n-i))))) k t ↔ _
  rw [has_cut, has_lor, has_unit_mul hk (by decide), has_shift ht (comp_mask hf),
    has_shift ht (comp_mask hg)]
  have ht' : (65535:ℕ).testBit t = true := (Nat.testBit_two_pow_sub_one 16 t).trans (decide_eq_true ht)
  have bit (z : ℕ) : (Nat.xor 65535 z).testBit t = !z.testBit t := by
    change (65535 ^^^ z).testBit t = _
    rw [Nat.testBit_xor, ht']
    cases z.testBit t <;> rfl
  rw [bit,bit]
  simp [ht',not_or]
  <;> grind

lemma Grid.clip_ok (h : Grid n x) (hi : i≤n) (hf : f<65536) (hg : g<65536) (tw : Twin f g) :
    Grid n (Nat.land x (clip n i f g)) := by
  apply h.tighten (land_le _ _) (fun j _ => by rw [dig_land]; exact land_le _ _)
  intro k hk t ht
  rw [has_land, has_land, has_clip hi hk ht hf hg,
      has_clip hi (by omega : n-k≤n) (flip_lt ht) hf hg, h.has_flip hk ht,
      tw t ht, tw.rev t ht, show i=n-k ↔ n-i=k by omega, show n-i=n-k ↔ i=k by omega]
  exact and_congr_right' and_comm

lemma keep_clip (h : Keeps n x z) (hz : ∀ k ≤ n, z k < 16)
    (hs : ∀ k ≤ n, z (n-k) = flip (z k)) (hi : i≤n)
    (hf : f<65536) (hg : g<65536) (tw : Twin f g) (ht : f.testBit (z i)=true) :
    Keeps n (Nat.land x (clip n i f g)) z := by
  intro k hk
  rw [has_land, has_clip hi hk (hz _ hk) hf hg]
  refine ⟨h _ hk, ?_, ?_⟩
  · rintro rfl
    exact ht
  · rintro rfl
    rw [hs i hi, ←tw _ (hz _ hi)]
    exact ht

lemma valid_ne (h : Has x i t) (ht : t<16) (hf : f.testBit t=true) : valid x i f ≠ 0 := by
  intro e
  have h0 := congrArg (fun y : ℕ => y.testBit t) e
  have hr : (Nat.shiftRight x (Nat.mul i 17)).testBit t = true := by
    change (x >>> (i*17)).testBit t = true
    rw [Nat.testBit_shiftRight, mul_comm, add_comm]
    exact (Has.abs (by omega)).mp h
  simp only [valid, bit_land, hr, hf, Nat.zero_testBit] at h0
  contradiction

lemma lowbit_exists (hx : 0 < x) : ∃ t, x.testBit t = true ∧ cut x (x-1) = 2^t := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases ho : x % 2 = 1
    · refine ⟨0, by rw [Nat.testBit_eq_decide_div_mod_eq]; simp [ho], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [bit_cut]
      cases i with
      | zero =>
        simp only [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
        simp [ho, show (x-1) % 2 = 0 by omega]
      | succ i =>
        rw [Nat.testBit_succ, Nat.testBit_succ, show (x-1)/2 = x/2 by omega]
        rw [Nat.testBit_two_pow]
        simp
    · obtain ⟨i, hi, he⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨i+1, by rw [Nat.testBit_add_one]; exact hi, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro j
      rw [bit_cut, Nat.testBit_two_pow]
      cases j with
      | zero =>
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp [ho]
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, show (x-1)/2=x/2-1 by omega, ←bit_cut, he,
          Nat.testBit_two_pow]
        simp

end GZ02

namespace GZ02
open Finset

def size (n : ℕ) (f : ℕ → ℕ) := ∑ k ∈ range (n+1), f k
def Rev (n : ℕ) (f g : ℕ → ℕ) := ∀ k ≤ n, g (n-k) = f k
def Bits (n : ℕ) (f : ℕ → ℕ) := ∀ k ≤ n, f k ≤ 1
def LE (n : ℕ) (f g : ℕ → ℕ) := ∀ k ≤ n, f k ≤ g k
def rev (n : ℕ) (f : ℕ → ℕ) (k : ℕ) := f (n-k)

structure Trace (n m : ℕ) (z : ℕ → ℕ) : Prop where
  small : n ≤ 120
  bound : ∀ k ≤ n, z k < 16
  symm : ∀ k ≤ n, z (n-k) = flip (z k)
  cardA : m ≤ size n (A ∘ z)
  cardU : m ≤ size n (U ∘ z)
  corr : ∀ k, cv n n (A ∘ z) (D ∘ z) k = cv n n (U ∘ z) (V ∘ z) k

def high (x f k : ℕ) := if Nat.land (dig x k) f = 0 then 0 else 1
def lower (n m x f g : ℕ) (k : ℕ) :=
  if size n (high x f) = m then high x f k else 1 - high x g k

variable {n m x i k f g f' g' : ℕ} {z a b : ℕ → ℕ}

lemma Rev.symm (h : Rev n a b) : Rev n b a := by
  intro i hi
  rw [← h (n-i) (by omega), Nat.sub_sub_self hi]

lemma Rev.size_eq (h : Rev n a b) : size n a = size n b := by
  unfold size
  apply sum_bij' (fun i _ => n-i) (fun i _ => n-i)
  · intro i hi; simp only [mem_range] at *; omega
  · intro i hi; simp only [mem_range] at *; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi; exact (h i (by omega)).symm

lemma Trace.revA (w : Trace n m z) : Rev n (A ∘ z) (D ∘ z) := by
  intro i hi; simp only [Function.comp_apply, w.symm _ hi, D_flip (w.bound _ hi)]

lemma Trace.revU (w : Trace n m z) : Rev n (U ∘ z) (V ∘ z) := by
  intro i hi; simp only [Function.comp_apply, w.symm _ hi, V_flip (w.bound _ hi)]

lemma Trace.cardD (w : Trace n m z) : m ≤ size n (D ∘ z) := w.revA.size_eq ▸ w.cardA
lemma Trace.cardV (w : Trace n m z) : m ≤ size n (V ∘ z) := w.revU.size_eq ▸ w.cardU

lemma Bits.fit (h : Bits n a) : Fits n a :=
  fun i hi => (h i hi).trans_lt (by decide : 1<B)

lemma Bits.size_le (h : Bits n a) : size n a ≤ n+1 := by
  have e := Finset.sum_le_sum (s:=range (n+1)) (fun k hk => h k (Nat.le_of_lt_succ (mem_range.mp hk)))
  simpa [size] using e

lemma Bits.mod_eq (hn : n≤120) (h : Bits n a) : pack n a % 131071 = size n a :=
  pack_mod (h.size_le.trans_lt (by omega))

lemma LE.size_le (h : LE n a b) : size n a ≤ size n b :=
  sum_le_sum (fun k hk => h k (Nat.le_of_lt_succ (mem_range.mp hk)))

lemma LE.eq_of_size (h : LE n a b) (he : size n b ≤ size n a) (hk : k≤n) : a k = b k :=
  (sum_eq_sum_iff_of_le (s:=range (n+1))
    (fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi)))).mp
      (le_antisymm h.size_le he) k (mem_range.mpr (by omega))

lemma high_bit (n x f : ℕ) : Bits n (high x f) := by
  intro i _
  unfold high; split <;> decide

lemma high_iff (x f k : ℕ) : high x f k = 1 ↔ ∃ t, Has x k t ∧ f.testBit t = true := by
  unfold high
  split
  · next eq =>
      constructor
      · omega
      · rintro ⟨t, ht, hf⟩
        have e := congrArg (fun v : ℕ => v.testBit t) eq
        simp only [Has] at ht
        simp [ht, hf] at e
  · next h =>
      obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero h
      rw [bit_land, Bool.and_eq_true] at ht
      exact iff_of_true rfl ⟨t,ht⟩

lemma Grid.high_rev (h : Grid n x) (tw : Twin f g) : Rev n (high x f) (high x g) := by
  intro k hk
  have go {a b i} (e : Twin a b) (hi : i ≤ n) (ha : high x a i = 1) :
      high x b (n-i) = 1 := by
    obtain ⟨t, ht, hb⟩ := (high_iff _ _ _).mp ha
    have hu := h.has_bound hi ht
    exact (high_iff _ _ _).mpr ⟨flip t, (h.has_flip hi hu).mp ht, (e t hu).symm.trans hb⟩
  have h1 := go tw hk
  have h2 := go tw.rev (by omega : n-k≤n)
  rw [Nat.sub_sub_self hk] at h2
  have := high_bit n x f k hk
  have := high_bit n x g (n-k) (by omega)
  omega

lemma Grid.lower_rev (h : Grid n x) (tw : Twin f g) (tw' : Twin f' g') (m : ℕ) :
    Rev n (lower n m x f f') (lower n m x g g') := by
  intro k hk
  have hw := h.high_rev tw
  simp only [lower, hw.size_eq, hw k hk, h.high_rev tw' k hk]

lemma lower_bit (n m x f g : ℕ) : Bits n (lower n m x f g) := by
  intro i hi
  unfold lower
  split
  · exact high_bit n x f i hi
  · omega

lemma Keeps.hi (h : Keeps n x z) (f : ℕ) : LE n (col f ∘ z) (high x f) := by
  intro i hi
  simp only [Function.comp_apply, col]
  split
  · next e => exact ((high_iff _ _ _).mpr ⟨z i, h _ hi, e⟩).ge
  · exact Nat.zero_le _

def NegPair (f g : ℕ) := ∀ t < 16, g.testBit t = ! f.testBit t

lemma negA : NegPair 0xff00 0xff := by intro t ht; interval_cases t <;> decide
lemma negD : NegPair 0xf0f0 0xf0f := by intro t ht; interval_cases t <;> decide
lemma negU : NegPair 0xcccc 0x3333 := by intro t ht; interval_cases t <;> decide
lemma negV : NegPair 0xaaaa 0x5555 := by intro t ht; interval_cases t <;> decide

lemma Keeps.lo (h : Keeps n x z) (w : Trace n m z) (hf : NegPair f g)
    (hs : m≤size n (col f ∘ z)) : LE n (lower n m x f g) (col f ∘ z) := by
  intro i hi
  unfold lower
  split
  · next e => exact ((h.hi f).eq_of_size (e.le.trans hs) hi).ge
  · simp only [Function.comp_apply, col]
    split
    · omega
    · next he =>
        have hb : g.testBit (z i) = true := by simp [hf _ (w.bound i hi), he]
        rw [(high_iff _ _ _).mpr ⟨_,h _ hi,hb⟩]

lemma Grid.high_pack (h : Grid n x) (hf : f ≤ 65535) :
    take1 (unit n) x f = pack n (high x f) := by
  have e := take1_pack (fun i hi => Nat.le_of_lt_succ (h.small i hi)) hf
  rw [h.packed] at e
  exact e

lemma Grid.low_pack (h : Grid n x) (hn : n ≤ 120) (m f : ℕ) (hg : g ≤ 65535) :
    low (unit n) m x (pack n (high x f)) g = pack n (lower n m x f g) := by
  unfold low
  change (bif Nat.beq (pack n (high x f) % 131071) m then _ else unit n - take1 (unit n) x g) = _
  rw [Bits.mod_eq hn (high_bit n x f), h.high_pack hg, unit_pack, pack_sub (high_bit n x g)]
  by_cases e : size n (high x f) = m
  · simp [e]
    apply pack_eq
    intro i _
    simp [lower,e]
  · have e' : Nat.beq (size n (high x f)) m = false := by
      exact Bool.eq_false_iff.mpr (fun h => e (Nat.beq_eq.mp h))
    rw [e']
    apply pack_eq
    intro i _
    simp [lower,e]

end GZ02
