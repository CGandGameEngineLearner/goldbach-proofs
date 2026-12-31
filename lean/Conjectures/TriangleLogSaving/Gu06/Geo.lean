import Conjectures.TriangleLogSaving.Gu06.Defs
import Conjectures.TriangleLogSaving.Gu03

-- Uses the dyadic modulus estimate SiftU3.mLevel from Gu03 by kamyururi.
open Finset
namespace RoughH

private lemma geoBounds (n : ℕ) (hn : 1024 ≤ n) (t : ℝ) (ht : 1024 ≤ t)
    (he : t^24 = Real.log n) :
    0 < modH n ∧ 8*t^12*modH n ≤ (n:ℝ) ∧ (n:ℝ) ≤ 32*t^12*modH n := by
  have ht1 : 1 ≤ t := by linarith
  have ht12 : 1 ≤ t^12 := one_le_pow₀ ht1
  have hl : 1 ≤ Real.log n := he ▸ one_le_pow₀ ht1
  have sq : Real.sqrt (Real.log n) = t^12 := by
    rw [← he, show 24 = 12*2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
  obtain ⟨hm, _, hu⟩ := SiftU3.mLevel n hn hl
  change 0 < modH n at hm
  change n ≤ ⌈8 * Real.sqrt (Real.log n)⌉₊ * (2 * modH n) at hu
  refine ⟨hm, ?_, ?_⟩
  · unfold modH
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup (range (n+1)) (nonempty_range_iff.mpr (by omega))
      (fun j : ℕ => if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt (Real.log n)) then (2:ℕ)^j else 0)
    rw [hi]
    split
    next h =>
      rw [sq] at h
      push_cast
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp h
    next => simp
  · rw [sq] at hu
    have hcast : (n:ℝ) ≤ (⌈8*t^12⌉₊:ℝ) * (2 * modH n) := by exact_mod_cast hu
    refine hcast.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*t^12)]

private lemma geoLower (n m : ℕ) (hm : 0 < m) (w : ℝ) (hw : 1024 ≤ w)
    (hn : 8*w*m ≤ (n:ℝ)) :
    w ≤ 64*((↑(n/(36*m) - n/(48*m) : ℕ)):ℝ) := by
  let a := n/(48*m)
  let b := n/(36*m)
  have ha : (a:ℝ)*(48*m) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (48*m)
  have hb : (n:ℝ) < ((b:ℝ)+1)*(36*m) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < 36*m)).mp
      (Nat.lt_succ_self (n/(36*m)))
  have hc : (b:ℝ) ≤ ((↑(b-a):ℝ)) + a := by exact_mod_cast (by omega : b ≤ b-a+a)
  change w ≤ 64*((↑(b-a):ℝ))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
  linarith only [ha, hb, hn, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg m)]

theorem geo (n : ℕ) (hn : 1024 ≤ n) (t : ℝ) (ht : 1024 ≤ t) (he : t^24 = Real.log n) :
    let m := modH n
    0 < m ∧ ∃ H J : Finset ℕ,
    (∀ d ∈ H, 6*m ∣ d ∧ n < 8*d ∧ 6*d ≤ n) ∧
    (∀ j ∈ J, 0 < j ∧ 32*j ≤ n) ∧
    (∀ x y : ℕ, n ≤ 4*x → 32*y ≤ 9*n → x < y → x % m = y % m → y-x ∈ J) ∧
    t^12 ≤ 64*(H.card:ℝ) ∧ (H.card:ℝ) ≤ 32*t^12 ∧ (J.card:ℝ) ≤ 32*t^12 := by
  intro m
  obtain ⟨hm,hlo,hhi⟩ := geoBounds n hn t ht he
  change 0 < m at hm
  change (n:ℝ) ≤ 32*t^12*m at hhi
  have hup : (↑(n/m):ℝ) ≤ 32*t^12 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self n m) hhi
  refine ⟨hm, (Ioc (n/(48*m)) (n/(36*m))).image (6*m * ·),
    (Ioc 0 (n/(32*m))).image (m * ·), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    refine ⟨dvd_mul_right _ _, ?_, ?_⟩
    · rw [show 8*(6*m*i) = i*(48*m) by ring]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mp ha
    · rw [show 6*(6*m*i) = i*(36*m) by ring]
      exact (Nat.le_div_iff_mul_le (by positivity)).mp hb
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    refine ⟨by positivity, ?_⟩
    rw [show 32*(m*i) = i*(32*m) by ring]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp hb
  · intro x y hx hy hxy hr
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hxy.le).mp (show x ≡ y [MOD m] from hr)
    refine mem_image.mpr ⟨i, mem_Ioc.mpr ⟨?_, ?_⟩, hi.symm⟩
    · by_contra! h
      have : i = 0 := by omega
      rw [this, mul_zero] at hi
      omega
    · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [show i*(32*m) = 32*(m*i) by ring, ← hi]
      omega
  · rw [card_image_of_injective _ (mul_right_injective₀ (by positivity : 6*m ≠ 0)),
      Nat.card_Ioc]
    exact geoLower n m hm _ (ht.trans (le_self_pow₀ (by linarith : 1 ≤ t) (by decide))) hlo
  · refine le_trans ?_ hup
    apply Nat.cast_le.mpr
    refine card_image_le.trans ?_
    rw [Nat.card_Ioc]
    exact (Nat.sub_le _ _).trans (Nat.div_le_div_left (by omega) hm)
  · refine le_trans ?_ hup
    apply Nat.cast_le.mpr
    refine card_image_le.trans ?_
    rw [Nat.card_Ioc, Nat.sub_zero]
    exact Nat.div_le_div_left (by omega) hm

end RoughH
