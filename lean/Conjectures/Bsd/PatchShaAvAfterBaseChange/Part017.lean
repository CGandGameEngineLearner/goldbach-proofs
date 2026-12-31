import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
-- SPDX-License-Identifier: Apache-2.0

-- Rules
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Money. Only elementary facts on inequalities
and real functions are included. https://www.apache.org/licenses/LICENSE-2.0
-/
namespace NFCertBc
noncomputable section
def scale (k : ℕ) (x : ℝ) : ℝ := k * x
def Pay (k : ℕ) (a b x : ℝ) : Prop := b = a + scale k x
theorem payLeaf (m k : ℕ) (x : ℝ) : Pay k (scale m x) (scale (Nat.add m k) x) x := by
  change ↑(m + k) * x = (m : ℝ) * x + (k : ℝ) * x
  rw [Nat.cast_add, add_mul]
theorem payZero (k : ℕ) (a : ℝ) : Pay k a a 0 := by simp [Pay, scale]
theorem payLeft (k : ℕ) (a b c x : ℝ) (h : Pay k a b x) : Pay k (a + c) (b + c) x := by
  unfold Pay at *
  rw [h, add_right_comm]
theorem payRight (k : ℕ) (a b c x : ℝ) (h : Pay k a b x) : Pay k (c + a) (c + b) x := by
  unfold Pay at *
  rw [h, add_assoc]
theorem payPlus (k : ℕ) (a b c x y : ℝ) (h : Pay k a b x) (g : Pay k b c y) :
    Pay k a c (x + y) := by
  unfold Pay scale at *
  rw [g, h, mul_add, add_assoc]
theorem payNeg (k : ℕ) (a b x : ℝ) (h : Pay k b a x) : Pay k a b (-x) := by
  unfold Pay scale at *
  rw [h, mul_neg, add_neg_cancel_right]
theorem payScale (k l : ℕ) (a b x : ℝ) (h : Pay (Nat.mul k l) a b x) : Pay k a b (scale l x) := by
  change b = a + ↑(k * l) * x at h
  rw [Nat.cast_mul, mul_assoc] at h
  exact h
theorem payLe (k : ℕ) (a b c x y : ℝ) (h : Pay k b a x) (g : Pay k b c y) (p : x ≤ y) : a ≤ c := by
  unfold Pay scale at h g
  rw [h, g]
  exact add_le_add_right (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)) _
theorem payLt (k : ℕ) (a b c x y : ℝ) (h : Pay k.succ b a x) (g : Pay k.succ b c y)
    (p : x < y) : a < c := by
  unfold Pay scale at h g
  rw [h, g]
  exact add_lt_add_right (mul_lt_mul_of_pos_left p (Nat.cast_pos.mpr (Nat.succ_pos _))) _
theorem stepLL (a b c : ℝ) : a ≤ b → b ≤ c → a ≤ c := le_trans
theorem stepLT (a b c : ℝ) : a ≤ b → b < c → a < c := lt_of_le_of_lt
theorem stepTL (a b c : ℝ) : a < b → b ≤ c → a < c := lt_of_lt_of_le
theorem stepTT (a b c : ℝ) : a < b → b < c → a < c := lt_trans
theorem weakenEq (x y : ℝ) : x = y → x ≤ y := le_of_eq
theorem flipEq (x y : ℝ) : x = y → y ≤ x := ge_of_eq
theorem crash (x : ℝ) : x < x → False := lt_irrefl x
end
end NFCertBc

namespace NFCertBc
theorem relax (a b : ℝ) : a < b → a ≤ b := le_of_lt
theorem refuteLe (a b : ℝ) : (a ≤ b → False) → b < a := lt_of_not_ge
theorem refuteLt (a b : ℝ) : (a < b → False) → b ≤ a := le_of_not_gt
theorem badPair (x y : ℝ) : x < y → y ≤ x → False := fun h => not_le.mpr h
theorem protectCut (p : Prop) (h : p) : p := h
end NFCertBc

namespace NFCertBc
namespace NormLemma
noncomputable section
def qp (a b : ℕ) : ℝ :=
  match a, b with
  | 0, 0 => 1
  | _, _ => (a.succ : ℝ) / b.succ
theorem qp_def (a b : ℕ) : qp a b = (a.succ : ℝ) / b.succ := by
  unfold qp
  split
  · simp
  · rfl
theorem qp_pos (a b : ℕ) : 0 < qp a b := by rw [qp_def]; positivity
theorem qp_nat (a : ℕ) : (a.succ : ℝ) = qp a 0 := by rw [qp_def]; simp
theorem qp_add (a b c d p q : ℕ)
    (ok : (((a.succ.mul d.succ).add (c.succ.mul b.succ)).mul q.succ).beq
      ((b.succ.mul d.succ).mul p.succ) = true) :
    qp a b + qp c d = qp p q := by
  have h : (((a.succ : ℝ) * d.succ + (c.succ : ℝ) * b.succ) * q.succ) =
      (b.succ : ℝ) * d.succ * p.succ := by
    exact_mod_cast Nat.eq_of_beq_eq_true ok
  rw [qp_def, qp_def, qp_def, div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h
theorem qp_mul (a b c d p q : ℕ)
    (ok : ((a.succ.mul c.succ).mul q.succ).beq ((b.succ.mul d.succ).mul p.succ) = true) :
    qp a b * qp c d = qp p q := by
  rw [qp_def, qp_def, qp_def, div_mul_div_comm,
    div_eq_div_iff (by positivity) (by positivity), mul_comm (p.succ : ℝ)]
  exact_mod_cast Nat.eq_of_beq_eq_true ok
theorem qp_inv (a b : ℕ) : (qp a b)⁻¹ = qp b a := by rw [qp_def, qp_def, inv_div]
def cPowStep (a n h : ℕ) : ℕ := (h.pow 256).mul (a.pow (n.mod 256))
def cPow (a n : ℕ) : ℕ := cPowStep a n
  (cPowStep a (n.div 256) (a.pow ((n.div 256).div 256)))
theorem cPowStep_eq (a n : ℕ) : cPowStep a n (a ^ (n.div 256)) = a ^ n := by
  change (a ^ (n / 256)) ^ 256 * a ^ (n % 256) = _
  rw [← pow_mul, ← pow_add, Nat.mul_comm, Nat.div_add_mod]
theorem cPow_eq (a n : ℕ) : cPow a n = a ^ n := by
  change cPowStep a n (cPowStep a (n.div 256) (a ^ ((n.div 256).div 256))) = _
  rw [cPowStep_eq, cPowStep_eq]
theorem qp_pow (a b n p q : ℕ)
    (ok : ((cPow a.succ n).beq p.succ && (cPow b.succ n).beq q.succ) = true) :
    qp a b ^ n = qp p q := by
  rw [cPow_eq, cPow_eq] at ok
  have h := Bool.and_eq_true_iff.mp ok
  have ha : a.succ ^ n = p.succ := Nat.eq_of_beq_eq_true h.1
  have hb : b.succ ^ n = q.succ := Nat.eq_of_beq_eq_true h.2
  rw [qp_def, qp_def, div_pow, ← Nat.cast_pow, ← Nat.cast_pow, ha, hb]
theorem rr (x : ℝ) : x = x := rfl
theorem tr (x y z : ℝ) : x = y → y = z → x = z := Eq.trans
theorem co (f : ℝ → ℝ) (x y : ℝ) : x = y → f x = f y := congrArg f
theorem co₂ (f : ℝ → ℝ → ℝ) (x y a b : ℝ) : x = y → a = b → f x a = f y b :=
  congrArg₂ f
theorem ne0 : -(0 : ℝ) = 0 := neg_zero
theorem nene (x : ℝ) : - -x = x := neg_neg x
theorem pl0 (x : ℝ) : x + 0 = x := add_zero x
theorem pl0' (x : ℝ) : 0 + x = x := zero_add x
theorem plcomm (x y : ℝ) : x + y = y + x := add_comm x y
theorem plboth (x y z : ℝ) : x + y = z → -x + -y = -z := by rintro rfl; ring
theorem plsub (x y z : ℝ) : z + y = x → x + -y = z := by rintro rfl; ring
theorem plsub' (x y z : ℝ) : x + z = y → x + -y = -z := by rintro rfl; ring
theorem plcancel (x : ℝ) : x + -x = 0 := add_neg_cancel _
theorem ti0 (x : ℝ) : x * 0 = 0 := mul_zero x
theorem ti0' (x : ℝ) : 0 * x = 0 := zero_mul x
theorem ti1 (x : ℝ) : x * 1 = x := mul_one x
theorem ti1' (x : ℝ) : 1 * x = x := one_mul x
theorem ticomm (x y : ℝ) : x * y = y * x := mul_comm x y
theorem tineg (x y : ℝ) : -x * y = -(x * y) := neg_mul _ _
theorem tineg' (x y : ℝ) : x * (-y) = -(x * y) := mul_neg _ _
theorem tiass (x y z : ℝ) : x * y * z = x * (y * z) := mul_assoc _ _ _
theorem tiass' (x y z : ℝ) : x * (y * z) = x * y * z := (mul_assoc _ _ _).symm
theorem iv0 : (0 : ℝ)⁻¹ = 0 := inv_zero
theorem iviv (x : ℝ) : x⁻¹⁻¹ = x := inv_inv _
theorem ivneg (x : ℝ) : (-x)⁻¹ = -x⁻¹ := inv_neg
theorem rpnat (x : ℝ) (n : ℕ) : x ^ qp n 0 = x ^ n.succ := by
  rw [← qp_nat, Real.rpow_natCast]
theorem rpnat' (x : ℝ) (n : ℕ) : x ^ (-qp n 0) = (x ^ n.succ)⁻¹ := by
  rw [← qp_nat, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow]
theorem poone (n : ℕ) : (1 : ℝ) ^ n = 1 := one_pow _
theorem po1 (x : ℝ) : x ^ (1 : ℕ) = x := pow_one _
theorem po0 (n : ℕ) : (0 : ℝ) ^ n.succ = 0 := zero_pow (Nat.succ_ne_zero n)
theorem ponegeven (x : ℝ) (k : ℕ) : (-x) ^ (k.add k) = x ^ (k.add k) :=
  (show Even (k.add k) from ⟨k, rfl⟩).neg_pow _
theorem ponegodd (x : ℝ) (k : ℕ) : (-x) ^ ((k.add k).succ) = -(x ^ ((k.add k).succ)) := by
  rw [pow_succ, pow_succ, ponegeven, mul_neg]
end
end NormLemma
end NFCertBc

namespace NFCertBc.Translate
theorem rsub (a b : ℝ) : a - b = a + -b := sub_eq_add_neg _ _
theorem rdiv (a b : ℝ) : a / b = a * b⁻¹ := div_eq_mul_inv _ _
theorem rpowN (a : ℝ) (b : ℕ) : a ^ b = a ^ (b : ℝ) := (Real.rpow_natCast _ _).symm
theorem rpowZ (a : ℝ) (b : ℤ) : a ^ b = a ^ (b : ℝ) := (Real.rpow_intCast _ _).symm
theorem rmin (a b : ℝ) : min a b = -max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
theorem rnorm (a : ℝ) : ‖a‖ = |a| := Real.norm_eq_abs _
theorem rdist (a b : ℝ) : dist a b = |a - b| := Real.dist_eq _ _
theorem rsmul (a b : ℝ) : a • b = a * b := rfl
theorem nsmul (a : ℕ) (b : ℝ) : a • b = a * b := nsmul_eq_mul _ _
theorem zsmul (a : ℤ) (b : ℝ) : a • b = a * b := zsmul_eq_mul _ _
theorem nsucc (a : ℕ) : (a.succ : ℝ) = a + 1 := Nat.cast_succ _
theorem nadd (a b : ℕ) : ((a + b : ℕ) : ℝ) = a + (b : ℝ) := Nat.cast_add _ _
theorem nsub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast h)
theorem nmul (a b : ℕ) : ((a * b : ℕ) : ℝ) = a * (b : ℝ) := Nat.cast_mul _ _
theorem npow (a b : ℕ) : ((a ^ b : ℕ) : ℝ) = (a : ℝ) ^ b := Nat.cast_pow _ _
theorem ndiv (a b : ℕ) : ((a / b : ℕ) : ℝ) = (⌊(a : ℝ) / b⌋ : ℝ) := by
  rw [Int.floor_div_natCast]
  rw [Int.floor_natCast, ← Int.natCast_ediv, Int.cast_natCast]
theorem nmod (a b : ℕ) :
    ((a % b : ℕ) : ℝ) = (a : ℝ) - b * ((a / b : ℕ) : ℝ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div a b
theorem nmin (a b : ℕ) : ((min a b : ℕ) : ℝ) = min (a : ℝ) b := by simp
theorem nmax (a b : ℕ) : ((max a b : ℕ) : ℝ) = max (a : ℝ) b := by simp
theorem toN (a : ℤ) : (a.toNat : ℝ) = max (a : ℝ) 0 := by exact_mod_cast Int.toNat_eq_max a
theorem nabs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by simp
theorem zadd (a b : ℤ) : ((a + b : ℤ) : ℝ) = a + (b : ℝ) := Int.cast_add _ _
theorem zsub (a b : ℤ) : ((a - b : ℤ) : ℝ) = a - (b : ℝ) := Int.cast_sub _ _
theorem zneg (a : ℤ) : ((-a : ℤ) : ℝ) = -(a : ℝ) := Int.cast_neg _
theorem zmul (a b : ℤ) : ((a * b : ℤ) : ℝ) = a * (b : ℝ) := Int.cast_mul _ _
theorem zpow (a : ℤ) (b : ℕ) : ((a ^ b : ℤ) : ℝ) = (a : ℝ) ^ b := Int.cast_pow _ _
theorem zmin (a b : ℤ) : ((min a b : ℤ) : ℝ) = min (a : ℝ) b := by simp
theorem zmax (a b : ℤ) : ((max a b : ℤ) : ℝ) = max (a : ℝ) b := by simp
theorem zabs (a : ℤ) : ((|a| : ℤ) : ℝ) = |(a : ℝ)| := by simp
theorem znat (a : ℕ) : ((a : ℤ) : ℝ) = (a : ℝ) := by simp
theorem zceil (a : ℝ) : (⌈a⌉ : ℝ) = -(⌊-a⌋ : ℝ) := by rw [Int.floor_neg, Int.cast_neg, neg_neg]
theorem nfloor (a : ℝ) : (⌊a⌋₊ : ℝ) = max (⌊a⌋ : ℝ) 0 := by
  rw [← toN, Int.floor_toNat]
theorem nceil (a : ℝ) : (⌈a⌉₊ : ℝ) = max (⌈a⌉ : ℝ) 0 := by
  rw [← toN, Int.ceil_toNat]
theorem sciT (a b : ℕ) : (OfScientific.ofScientific a true b : ℝ) = (a : ℝ) / 10 ^ b := by
  simp [NNRatCast.ofScientific_eq_ite]
theorem sciF (a b : ℕ) : (OfScientific.ofScientific a false b : ℝ) = (a : ℝ) * 10 ^ b := by
  simp [NNRatCast.ofScientific_eq_ite]
theorem nzero : ((0 : ℕ) : ℝ) = 0 := by simp
theorem nn (a : ℕ) (x : ℝ) (hx : (a : ℝ) = x) : 0 ≤ x := hx ▸ Nat.cast_nonneg _
theorem r_le (a b : ℝ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a ≤ b ↔ x ≤ y := by
  subst x y
  rfl
theorem r_lt (a b : ℝ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a < b ↔ x < y := by
  subst x y
  rfl
theorem r_eq (a b : ℝ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a = b ↔ x = y := by
  subst x y
  rfl
theorem n_le (a b : ℕ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a ≤ b ↔ x ≤ y := by
  subst x y
  simp
theorem n_lt (a b : ℕ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a < b ↔ x < y := by
  subst x y
  simp
theorem n_eq (a b : ℕ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a = b ↔ x = y := by
  subst x y
  simp
theorem n_gap (a b : ℕ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) (h : x < y) : x + 1 ≤ y := by
  subst x y
  have : a < b := by exact_mod_cast h
  have : a + 1 ≤ b := by omega
  exact_mod_cast this
theorem z_le (a b : ℤ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a ≤ b ↔ x ≤ y := by
  subst x y
  simp
theorem z_lt (a b : ℤ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a < b ↔ x < y := by
  subst x y
  simp
theorem z_eq (a b : ℤ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) : a = b ↔ x = y := by
  subst x y
  simp
theorem z_gap (a b : ℤ) (x y : ℝ)
    (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) (h : x < y) : x + 1 ≤ y := by
  subst x y
  have : a < b := by exact_mod_cast h
  have : a + 1 ≤ b := by omega
  exact_mod_cast this
theorem yes (p q : Prop) (e : p ↔ q) (h : p) : q := e.mp h
theorem no (p q : Prop) (e : p ↔ q) (h : ¬p) : ¬q := e.not.mp h
theorem nnpos (p : Prop) (h : ¬¬p) : p := not_not.mp h
theorem ne_lt (x y : ℝ) (h : ¬ x = y) (p : x ≤ y) : x < y := lt_of_le_of_ne p h
theorem ne_gt (x y : ℝ) (h : ¬ x = y) (p : y ≤ x) : y < x := lt_of_le_of_ne p (Ne.symm h)
def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z
theorem nWhole (a : ℕ) (x : ℝ) (e : (a : ℝ) = x) : Whole x :=
  ⟨a, by subst x; simp⟩
theorem zWhole (a : ℤ) (x : ℝ) (e : (a : ℝ) = x) : Whole x := ⟨a, e.symm⟩
theorem unitP (x : ℝ) (w : Whole x) (h : 0 < x) : 1 ≤ x := by
  obtain ⟨z, rfl⟩ := w
  have : 0 < z := by exact_mod_cast h
  exact_mod_cast show 1 ≤ z by omega
theorem unitN (x : ℝ) (w : Whole x) (h : x < 0) : x ≤ -1 := by
  obtain ⟨z, rfl⟩ := w
  have : z < 0 := by exact_mod_cast h
  exact_mod_cast show z ≤ -1 by omega
theorem twoP (x : ℝ) (w : Whole x) (h : 1 < x) : 1 + 1 ≤ x := by
  obtain ⟨z, rfl⟩ := w
  have : 1 < z := by exact_mod_cast h
  exact_mod_cast show 1 + 1 ≤ z by omega
theorem twoN (x : ℝ) (w : Whole x) (h : x < -1) : x ≤ -(1 + 1) := by
  obtain ⟨z, rfl⟩ := w
  have : z < -1 := by exact_mod_cast h
  exact_mod_cast show z ≤ -(1 + 1) by omega
end NFCertBc.Translate

namespace NFCertBc
theorem absurdLe (a b : ℝ) : a ≤ b → b < a → False := fun h => not_lt.mpr h
theorem absurdLt (a b : ℝ) : a < b → b ≤ a → False := fun h => not_le.mpr h
end NFCertBc

namespace NFCertBc.DB
open NormLemma
theorem qVal (a b : ℕ) :
    scale b.succ (qp a b) = scale a.succ 1 := by
  unfold scale
  rw [qp_def, mul_one, mul_div_cancel₀ _ (by positivity)]
theorem onePos : (0 : ℝ) < 1 := zero_lt_one
theorem zeroNN : (0 : ℝ) ≤ 0 := le_rfl
theorem negLe (x : ℝ) : x ≤ 0 → 0 ≤ -x := neg_nonneg.mpr
theorem negLt (x : ℝ) : x < 0 → 0 < -x := neg_pos.mpr
theorem negGe (x : ℝ) : 0 ≤ x → -x ≤ 0 := neg_nonpos.mpr
theorem negGt (x : ℝ) : 0 < x → -x < 0 := neg_neg_of_pos
theorem addNN (x y : ℝ) : 0 ≤ x → 0 ≤ y → 0 ≤ x + y := add_nonneg
theorem addPN (x y : ℝ) : 0 < x → 0 ≤ y → 0 < x + y := add_pos_of_pos_of_nonneg
theorem addNP (x y : ℝ) : 0 ≤ x → 0 < y → 0 < x + y := add_pos_of_nonneg_of_pos
theorem absA (x : ℝ) : x ≤ |x| := le_abs_self _
theorem absB (x : ℝ) : -x ≤ |x| := neg_le_abs _
theorem absC (x : ℝ) : 0 ≤ |x| := abs_nonneg _
theorem absPos (x : ℝ) : 0 ≤ x → |x| = x := abs_of_nonneg
theorem absNeg (x : ℝ) : x ≤ 0 → |x| = -x := abs_of_nonpos
theorem maxA (x y : ℝ) : x ≤ max x y := le_max_left _ _
theorem maxB (x y : ℝ) : y ≤ max x y := le_max_right _ _
theorem maxL (x y : ℝ) : y ≤ x → max x y = x := max_eq_left
theorem maxR (x y : ℝ) : x ≤ y → max x y = y := max_eq_right
theorem floorA (x : ℝ) : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
theorem floorB (x : ℝ) : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
theorem floorNN (x : ℝ) : 0 ≤ x → 0 ≤ (⌊x⌋ : ℝ) := by
  intro h; exact_mod_cast Int.floor_nonneg.mpr h
theorem logPosLe (x y : ℝ) : 0 < x → x ≤ y → Real.log x ≤ Real.log y := Real.log_le_log
theorem logPosLt (x y : ℝ) : 0 < x → x < y → Real.log x < Real.log y := Real.log_lt_log
end NFCertBc.DB

namespace NFCertBc.DB
open NormLemma
theorem mulNN (x y : ℝ) : 0 ≤ x → 0 ≤ y → 0 ≤ x * y := mul_nonneg
theorem mulBB (x y : ℝ) : x ≤ 0 → y ≤ 0 → 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos
theorem mulNB (x y : ℝ) : 0 ≤ x → y ≤ 0 → x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
theorem mulBN (x y : ℝ) : x ≤ 0 → 0 ≤ y → x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
theorem mulPP (x y : ℝ) : 0 < x → 0 < y → 0 < x * y := mul_pos
theorem mulMM (x y : ℝ) : x < 0 → y < 0 → 0 < x * y := mul_pos_of_neg_of_neg
theorem mulPM (x y : ℝ) : 0 < x → y < 0 → x * y < 0 := mul_neg_of_pos_of_neg
theorem mulMP (x y : ℝ) : x < 0 → 0 < y → x * y < 0 := mul_neg_of_neg_of_pos
theorem mulLogP (x y : ℝ) (p : 0 < x * y) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.log_mul (left_ne_zero_of_mul p.ne') (right_ne_zero_of_mul p.ne')
theorem mulLogM (x y : ℝ) (p : x * y < 0) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.log_mul (left_ne_zero_of_mul p.ne) (right_ne_zero_of_mul p.ne)
theorem square (x : ℝ) : 0 ≤ x * x := mul_self_nonneg _
structure Same (x y : ℝ) : Prop where
  nn : 0 ≤ x → 0 ≤ y
  pos : 0 < x → 0 < y
  np : x ≤ 0 → y ≤ 0
  neg : x < 0 → y < 0
theorem scaleSame (a b : ℕ) (x : ℝ) : Same x (qp a b * x) := by
  have p := qp_pos a b
  exact ⟨mul_nonneg p.le, mul_pos p, mul_nonpos_of_nonneg_of_nonpos p.le, mul_neg_of_pos_of_neg p⟩
theorem mulScale (a b : ℕ) (x : ℝ) :
    scale b.succ (qp a b * x) = scale a.succ x := by
  unfold scale
  rw [← mul_assoc, qp_def, mul_div_cancel₀ _ (by positivity)]
theorem invSame (x : ℝ) : Same x x⁻¹ :=
  ⟨inv_nonneg.mpr, inv_pos.mpr, inv_nonpos.mpr, inv_neg''.mpr⟩
theorem oddSame (x : ℝ) (k : ℕ) : Same x (x ^ (k.add k).succ) := by
  have o : Odd (k.add k).succ := ⟨k, by change k + k + 1 = _; rw [two_mul]⟩
  exact ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, o.pow_nonpos, o.pow_neg⟩
theorem evenNN (x : ℝ) (k : ℕ) : 0 ≤ x ^ (k.add k) :=
  (show Even (k.add k) from ⟨k, rfl⟩).pow_nonneg _
theorem evenPos (x : ℝ) (n : ℕ) (h : 0 < x) : 0 < x ^ n := pow_pos h _
theorem evenNeg (x : ℝ) (k : ℕ) (h : x < 0) : 0 < x ^ (k.add k) :=
  lt_of_le_of_ne (evenNN x k) (pow_ne_zero _ h.ne).symm
theorem powZero (x : ℝ) (k : ℕ) (h : 0 ≤ x) (g : x ≤ 0) : x ^ k.succ ≤ 0 := by
  rw [le_antisymm g h, zero_pow k.succ_ne_zero]
theorem powLog (x : ℝ) (n : ℕ) :
    Real.log (x ^ n) = scale n (Real.log x) := Real.log_pow _ _
theorem rpNN (x y : ℝ) (h : 0 ≤ x) : 0 ≤ x ^ y := Real.rpow_nonneg h _
theorem rpPos (x y : ℝ) (h : 0 < x) : 0 < x ^ y := Real.rpow_pos_of_pos h _
theorem rpZero (x y : ℝ) (h : 0 ≤ y) (g : y ≤ 0) : x ^ y = 1 := by
  rw [le_antisymm g h, Real.rpow_zero]
theorem rpZeroPos (x y : ℝ) (p : 0 < y) (h : 0 ≤ x) (g : x ≤ 0) :
    x ^ y ≤ 0 := by rw [le_antisymm g h, Real.zero_rpow p.ne']
theorem rpZeroNeg (x y : ℝ) (p : y < 0) (h : 0 ≤ x) (g : x ≤ 0) :
    x ^ y ≤ 0 := by rw [le_antisymm g h, Real.zero_rpow p.ne]
private theorem log_rp (x y : ℝ) (h : 0 ≤ x) : Real.log (x ^ y) = y * Real.log x := by
  rcases eq_or_lt_of_le h with h | h
  · subst x
    by_cases hy : y = 0
    · simp [hy]
    · simp [Real.zero_rpow hy]
  · exact Real.log_rpow h _
theorem rpLog (x y z : ℝ) (e : y * Real.log x = z) (h : 0 ≤ x) : Real.log (x ^ y) = z :=
  (log_rp x y h).trans e
theorem rpQ (x : ℝ) (a b : ℕ) (h : 0 ≤ x) :
    scale b.succ (Real.log (x ^ qp a b)) = scale a.succ (Real.log x) := by
  rw [log_rp x _ h, mulScale]
theorem rpM (x : ℝ) (a b : ℕ) (h : 0 ≤ x) :
    scale b.succ (Real.log (x ^ (-qp a b))) = scale a.succ (-Real.log x) := by
  rw [log_rp x _ h, neg_mul, ← mul_neg, mulScale]
theorem sqrtP (x : ℝ) : 0 < x → 0 < √x := Real.sqrt_pos.mpr
theorem sqrtB (x : ℝ) (h : x ≤ 0) : √x ≤ 0 := by rw [Real.sqrt_eq_zero_of_nonpos h]
theorem sqrtLog (x : ℝ) (h : 0 ≤ x) : scale 2 (Real.log (√x)) = Real.log x := by
  rw [← powLog, Real.sq_sqrt h]
theorem logZero (x : ℝ) (h : 0 ≤ x) (g : x ≤ 0) : Real.log x = 0 := by
  rw [le_antisymm g h, Real.log_zero]
end NFCertBc.DB

namespace NFCertBc
open NormLemma
theorem two_eq : qp 1 0 = 2 := by rw [qp_def]; norm_num
namespace LogConst
theorem lower :
    scale 6931 1 < scale 10000 (Real.log (qp 1 0)) := by
  rw [two_eq]; norm_num [scale]; linarith [Real.log_two_gt_d9]
theorem upper :
    scale 10000 (Real.log (qp 1 0)) < scale 6932 1 := by
  rw [two_eq]; norm_num [scale]; linarith [Real.log_two_lt_d9]
theorem ratLog (a b : ℕ) :
    Real.log (qp a b) = Real.log (qp a 0) + -Real.log (qp b 0) := by
  rw [← qp_nat, ← qp_nat, qp_def, Real.log_div (by positivity) (by positivity), sub_eq_add_neg]
theorem splitLog (n d k r : ℕ)
    (ok : (((cPow d.succ k).mul r.succ).beq n.succ) = true) :
    Real.log (qp n 0) = scale k (Real.log (qp d 0)) + Real.log (qp r 0) := by
  rw [cPow_eq] at ok
  have h : (n.succ : ℝ) = (d.succ : ℝ) ^ k * r.succ := by
    exact_mod_cast (Nat.eq_of_beq_eq_true ok).symm
  rw [← qp_nat, ← qp_nat, ← qp_nat, h, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rfl
theorem powBound (a b i j : ℕ) (ok : ((cPow a.succ i).ble (cPow b.succ j)) = true) :
    scale i (Real.log (qp a 0)) ≤ scale j (Real.log (qp b 0)) := by
  rw [cPow_eq, cPow_eq] at ok
  rw [← qp_nat, ← qp_nat, scale, scale, ← Real.log_pow, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (Nat.le_of_ble_eq_true ok)
end LogConst
end NFCertBc

namespace NFCertBc
open NormLemma
namespace Bridge
structure Rate (p : Prop) (x l : ℝ) : Prop where
  pos : p ↔ 0 < x
  price : 0 < x → Real.log x = l
theorem right (x : ℝ) : Rate (0 < x) x (Real.log x) :=
  ⟨.rfl, fun _ => rfl⟩
theorem left (x : ℝ) : Rate (x < 0) (-x) (Real.log x) :=
  ⟨neg_pos.symm, fun _ => Real.log_neg_eq_log _⟩
theorem dyadic_log (k : ℕ) :
    Real.log (2 ^ k) = scale k (Real.log (qp 1 0)) := by
  rw [two_eq]; exact Real.log_pow _ _
theorem dyadic_scale (k : ℕ) (x : ℝ) : scale (cPow 2 k) x = 2 ^ k * x := by
  simp [scale, cPow_eq]
theorem dyadic (p : Prop) (x l : ℝ) (h : Rate p x l) (k : ℕ) :
    Rate p (scale (cPow 2 k) x) (scale k (Real.log (qp 1 0)) + l) := by
  rw [dyadic_scale]
  have e := mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ k) (b := x)
  refine ⟨h.pos.trans e.symm, fun hx => ?_⟩
  rw [Real.log_mul (by positivity) (e.mp hx).ne', dyadic_log, h.price (e.mp hx)]
theorem cmpLe (p : Prop) (x l : ℝ) (h : Rate p x l)
    (q : Prop) (y m : ℝ) (g : Rate q y m) (hp : p) (e : x ≤ y) : l ≤ m := by
  have hx := h.pos.mp hp
  rw [← h.price hx, ← g.price (hx.trans_le e)]
  exact Real.log_le_log hx e
theorem cmpLt (p : Prop) (x l : ℝ) (h : Rate p x l)
    (q : Prop) (y m : ℝ) (g : Rate q y m) (hp : p) (e : x < y) : l < m := by
  have hx := h.pos.mp hp
  rw [← h.price hx, ← g.price (hx.trans e)]
  exact Real.log_lt_log hx e
theorem pay (p : Prop) (x l : ℝ) (h : Rate p x l)
    (q : Prop) (y m : ℝ) (g : Rate q y m) (hp : p) (e : x ≤ y) : q :=
  g.pos.mpr ((h.pos.mp hp).trans_le e)
theorem tangent (p : Prop) (x l : ℝ) (h : Rate p x l) (k : ℕ) (hp : p) :
    scale (cPow 2 k) (l + 1 + -scale k (Real.log (qp 1 0))) ≤ x := by
  have hx := h.pos.mp hp
  rw [dyadic_scale, ← dyadic_log, ← h.price hx]
  have hy : (0 : ℝ) < 2 ^ k := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at h
  linarith
end Bridge
end NFCertBc

namespace NFCertBc.Lift
theorem plus (m a b x y : ℝ) (p : m * a = x) (q : m * b = y) : m * (a + b) = x + y := by
  rw [mul_add, p, q]
theorem neg (m a x : ℝ) (p : m * a = x) : m * (-a) = -x := by rw [mul_neg, p]
theorem times (m : ℝ) (k : ℕ) (a x : ℝ) (p : m * a = x) :
    m * (scale k a) = scale k x := by
  unfold scale
  rw [mul_left_comm, p]
section
variable (m a b x y : ℝ) (p : m * a = x) (q : m * b = y)
include p q
theorem equal : a = b → x = y := by subst x y; rintro rfl; rfl
theorem le : a ≤ b → 0 ≤ m → x ≤ y := by
  subst x y
  exact fun h hm => mul_le_mul_of_nonneg_left h hm
theorem le' : a ≤ b → m ≤ 0 → y ≤ x := by
  subst x y
  exact fun h hm => mul_le_mul_of_nonpos_left h hm
theorem lt : a < b → 0 < m → x < y := by
  subst x y
  exact fun h hm => mul_lt_mul_of_pos_left h hm
theorem lt' : a < b → m < 0 → y < x := by
  subst x y
  exact fun h hm => mul_lt_mul_of_neg_left h hm
end
end NFCertBc.Lift

namespace NFCertBc.Expand
theorem cancelP (x y : ℝ) (p : x * x⁻¹ = y) (h : 0 < x) : y = 1 := by
  rw [← p, mul_inv_cancel₀ h.ne']
theorem cancelN (x y : ℝ) (p : x * x⁻¹ = y) (h : x < 0) : y = 1 := by
  rw [← p, mul_inv_cancel₀ h.ne]
theorem imul (x y z : ℝ) (p : x⁻¹ * y⁻¹ = z) : (x * y)⁻¹ = z := by rw [← p, mul_inv]
theorem ipow (x : ℝ) (n : ℕ) (z : ℝ) (p : (x⁻¹) ^ n = z) : (x ^ n)⁻¹ = z :=
  (inv_pow _ _).symm.trans p
theorem pp (x : ℝ) (n : ℕ) (z : ℝ) (p : x ^ n * x = z) : x ^ n.succ = z :=
  (pow_succ x n).trans p
end NFCertBc.Expand
end
