import Conjectures.TriangleLogSaving.Ow03.Pack

namespace OW03
open PairErasure Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem bitfacts : ∀ e ∈ I,
    tops.testBit (slot e) = true ∧
    half &&& ((lows % word (e+1)) / word e) = 0 ∧
    lows % word e + lows % word (e+1) < 2^slot e := by decide +kernel

theorem tag_on {i j k e : ℕ} (he : e ∈ I) (ei : e ≠ i) (ej : e ≠ j) (ek : e ≠ k) :
    (tags i j k).testBit (slot e) = true := by
  have s : ∀ a : ℕ, e ≠ a → slot a ≠ slot e := by unfold slot; omega
  rw [tags,Nat.testBit_xor,(bitfacts e he).1,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_two_pow_of_ne (s _ ei),Nat.testBit_two_pow_of_ne (s _ ej),
    Nat.testBit_two_pow_of_ne (s _ ek)]
  rfl

private theorem word_pos (n : ℕ) : 0 < word n := Nat.two_pow_pos _

private theorem div_and (x y n : ℕ) :
    (x &&& y) / word n = (x / word n) &&& (y / word n) := Nat.and_div_two_pow

private theorem rem_and (x y n : ℕ) :
    (x &&& y) % word n = (x % word n) &&& (y % word n) := Nat.and_mod_two_pow

private theorem flag_zero {e x : ℕ} (he : e ∈ I)
    (h : x % word (e+1) / word e = half) :
    ((((x &&& lows) + lows) &&& tops).testBit (slot e)) = false := by
  have hx : ((x &&& lows) % word (e+1)) / word e = 0 := by
    rw [rem_and,div_and,h,(bitfacts e he).2.1]
  have lt : (x &&& lows) % word (e+1) < word e :=
    (Nat.div_lt_iff_lt_mul (word_pos e)).mp (by rw [hx]; decide) |>.trans_eq (one_mul _)
  have le : (x &&& lows) % word (e+1) ≤ lows % word e := by
    rw [← Nat.mod_eq_of_lt lt,Nat.mod_mod_of_dvd _ (show word e ∣ word (e+1) from
      pow_dvd_pow 2 (Nat.mul_le_mul_left 160 (Nat.le_succ e))),rem_and]
    exact Nat.and_le_right
  have lt' : ((x &&& lows) + lows) % word (e+1) < 2^slot e := by
    rw [Nat.add_mod]
    exact lt_of_le_of_lt (Nat.mod_le _ _)
      (lt_of_le_of_lt (Nat.add_le_add_right le _) (bitfacts e he).2.2)
  have b := Nat.testBit_lt_two_pow lt'
  have hslot : slot e < 160*(e+1) := by unfold slot; omega
  rw [word,Nat.testBit_mod_two_pow,decide_eq_true hslot,Bool.true_and] at b
  rw [Nat.testBit_and,b,Bool.false_and]

private theorem word_succ (n : ℕ) : word (n+1) = (2*half)*word n := by
  rw [word,word,Nat.mul_succ,pow_add,mul_comm]
  exact congrArg (· * (2:ℕ)^(160*n)) (by decide : 2^160 = 2 * half)

private theorem limits {X : Vec} (h : ∀ i ∈ I, 0 ≤ X i ∧ X i < 2*(half:ℤ)) :
    ∀ n ≤ 181, 0 ≤ accum X n ∧ accum X n < (word n : ℤ) := by
  intro n hn
  induction n with
  | zero => simp [accum,word]
  | succ n ih =>
    have h₀ := ih (by omega)
    have h₁ := h n (mem_range.mpr hn)
    have h₂ : (0:ℤ) < word n := by exact_mod_cast word_pos n
    rw [accum,word_succ]
    push_cast
    constructor
    · exact add_nonneg h₀.1 (mul_nonneg h₁.1 h₂.le)
    · have hh : X n + 1 ≤ 2*(half:ℤ) := by omega
      linarith only [h₀.2,mul_le_mul_of_nonneg_right hh h₂.le]

private theorem rem_accum {X : Vec} (h : ∀ i ∈ I, 0 ≤ X i ∧ X i < 2*(half:ℤ))
    {k : ℕ} (hk : k ≤ 181) {n : ℕ} (hn : k ≤ n) :
    accum X n % (word k : ℤ) = accum X k := by
  induction n,hn using Nat.le_induction with
  | base => exact Int.emod_eq_of_lt (limits h k hk).1 (limits h k hk).2
  | succ n hn ih =>
    have hd : (word k : ℤ) ∣ (word n : ℤ) := by
      exact_mod_cast (show word k ∣ word n from pow_dvd_pow 2 (Nat.mul_le_mul_left _ hn))
    obtain ⟨r,hr⟩ := hd
    rw [accum,hr,mul_left_comm (X n),Int.add_mul_emod_self_left,ih]

private theorem shift_half (X : Vec) :
    pack X + (tops : ℤ) = pack (fun i => X i + (half : ℤ)) := by
  have const : (tops : ℤ) = pack (fun _ => (half : ℤ)) := by decide +kernel
  rw [const]
  suffices h : ∀ n : ℕ, accum X n + accum (fun _ => (half:ℤ)) n =
      accum (fun i => X i + (half:ℤ)) n from h 181
  intro n
  induction n with
  | zero => simp [accum]
  | succ n ih => simp only [accum,← ih]; ring

theorem flags_sound {X : Vec} {e : ℕ} (he : e ∈ I) (hx : ∀ i ∈ I, |X i| < (half:ℤ))
    (ok : (flags (pack X)).testBit (slot e) = true) : X e ≠ 0 := by
  intro zero
  let Y : Vec := fun i => X i + (half : ℤ)
  have hy : ∀ i ∈ I, 0 ≤ Y i ∧ Y i < 2*(half:ℤ) := by
    intro i hi
    have := abs_lt.mp (hx i hi)
    dsimp [Y]
    omega
  have he' : e < 181 := mem_range.mp he
  have r : (pack Y).toNat % word (e+1) = (accum Y (e+1)).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,pack,Int.toNat_of_nonneg (limits hy 181 le_rfl).1,
      rem_accum hy he' he',Int.toNat_of_nonneg (limits hy _ he').1]
  have step : (accum Y (e+1)).toNat = (accum Y e).toNat + half * word e := by
    rw [accum,show Y e = (half:ℤ) by simp [Y,zero]]
    have := (limits hy e he'.le).1
    rw [Int.toNat_add this (by positivity),← Nat.cast_mul,Int.toNat_natCast]
  have low : (accum Y e).toNat < word e := by
    have := limits hy e he'.le
    omega
  unfold flags at ok
  rw [shift_half] at ok
  have ff : (pack Y).toNat % word (e+1) / word e = half := by
    rw [r,step,Nat.add_mul_div_right _ _ (word_pos e),Nat.div_eq_of_lt low,zero_add]
  exact Bool.false_ne_true ((flag_zero he ff).symm.trans ok)

end OW03
