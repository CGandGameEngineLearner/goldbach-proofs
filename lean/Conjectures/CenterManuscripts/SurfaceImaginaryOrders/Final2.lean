import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.Final

/-!
Integer completeness along the substitution, the digit contradiction, and the theorem.
-/

namespace SIO

open SurfaceCore SurfaceDigitLength

lemma Tc_intZ (C' rr : ℕ) (e b : ℕ) (n : ℤ) :
    Tc C' rr e b (n : ℂ) = ((Tz C' rr e b n : ℤ) : ℂ) := by
  simp [Tc, Tz]

lemma Tz_base_ge (e b : ℕ) (s : ℤ) : (1 : ℤ) ≤ (2 + e + b) + (2 + e + b) ^ 2 * (2 * s + 1) ^ 2 := by
  have : (0 : ℤ) ≤ (2 + e + b) ^ 2 * (2 * s + 1) ^ 2 := by positivity
  have : (0 : ℤ) ≤ (e : ℤ) + b := by positivity
  linarith

lemma Tz_ge_C (C' rr : ℕ) (e b : ℕ) (s : ℤ) : (C' : ℤ) ≤ Tz C' rr e b s := by
  unfold Tz
  have h1 := one_le_pow₀ (n := rr) (Tz_base_ge e b s)
  have : (0 : ℤ) ≤ C' := by positivity
  nlinarith

lemma Tz_mono (C' rr : ℕ) (e b : ℕ) (s : ℕ) :
    Tz C' rr e b (s : ℤ) ≤ Tz C' rr e b ((s + 1 : ℕ) : ℤ) := by
  unfold Tz
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (le_trans zero_le_one (Tz_base_ge e b s))
  have h0 : (0 : ℤ) ≤ (2 + e + b) ^ 2 := by positivity
  have hs : (0 : ℤ) ≤ s := by positivity
  have h1 : (2 * (s : ℤ) + 1) ^ 2 ≤ (2 * ((s + 1 : ℕ) : ℤ) + 1) ^ 2 := by
    push_cast; nlinarith
  nlinarith

lemma Tz_le (C' rr : ℕ) (e b : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    Tz C' rr e b ((n - 1 : ℕ) : ℤ) ≤ ((C' : ℤ) * (5 * (2 + e + b) ^ 2) ^ rr) * (n : ℤ) ^ (2 * rr) := by
  unfold Tz
  set h : ℤ := 2 + e + b with hh
  have h1 : 1 ≤ h := by
    have h0 : (0 : ℤ) ≤ (e : ℤ) + b := by positivity
    linarith
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have e1 : (2 * ((n - 1 : ℕ) : ℤ) + 1) = 2 * n - 1 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [e1]
  have hb : h + h ^ 2 * (2 * n - 1) ^ 2 ≤ 5 * h ^ 2 * (n : ℤ) ^ 2 := by
    have a1 : (2 * (n : ℤ) - 1) ^ 2 ≤ 4 * (n : ℤ) ^ 2 := by nlinarith
    have a2 : h ≤ h ^ 2 * (n : ℤ) ^ 2 := by nlinarith
    have a3 : h ^ 2 * (2 * (n : ℤ) - 1) ^ 2 ≤ h ^ 2 * (4 * (n : ℤ) ^ 2) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    nlinarith
  have hb0 : 0 ≤ h + h ^ 2 * (2 * (n : ℤ) - 1) ^ 2 := by positivity
  have := pow_le_pow_left₀ hb0 hb rr
  have e2 : (5 * h ^ 2 * (n : ℤ) ^ 2) ^ rr = (5 * h ^ 2) ^ rr * (n : ℤ) ^ (2 * rr) := by
    rw [mul_pow, ← pow_mul, mul_comm 2 rr]
  rw [e2] at this
  have hC : (0 : ℤ) ≤ C' := by positivity
  calc (C' : ℤ) * (h + h ^ 2 * (2 * n - 1) ^ 2) ^ rr
      ≤ (C' : ℤ) * ((5 * h ^ 2) ^ rr * (n : ℤ) ^ (2 * rr)) := mul_le_mul_of_nonneg_left this hC
    _ = _ := by ring

/-- Completeness of the digit test along the substitution. -/
lemma complete_exists {P : MvPolynomial (Fin 3) A2} {T0 C' rr : ℕ} (hT0C : T0 ≤ C')
    (e b : ℕ) (hb : 2 ≤ b)
    (hcomp : ∀ M : ℕ, ∃ (X Y Z : ℤ → ℤ) (c k : ℕ), ∀ T : ℤ, (T0 : ℤ) ≤ T →
      evP P T e (X T) (Y T) (Z T) = 0 ∧ T ^ M ≤ Z T ∧ Z T ≤ Z (T + 1) ∧
        Z T ≤ (c : ℤ) * T ^ k) :
    ∃ x y z : ℤ, evP P (Tz C' rr e b (dig b z : ℤ)) e x y z = 0 := by
  obtain ⟨X, Y, Z, c, k, hall⟩ := hcomp 0
  let Ts : ℕ → ℤ := fun s => Tz C' rr e b (s : ℤ)
  have hbz : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hTs0 : ∀ s, (T0 : ℤ) ≤ Ts s := by
    intro s
    have := Tz_ge_C C' rr e b (s : ℤ)
    have : (T0 : ℤ) ≤ C' := by exact_mod_cast hT0C
    simp only [Ts]; linarith
  have hZmono := mono_of_succ (fun T hT => (hall T hT).2.2.1)
  have hZpos : ∀ s, 0 < Z (Ts s) := by
    intro s
    have h1 := (hall (Ts s) (hTs0 s)).2.1
    simp only [pow_zero] at h1
    linarith
  let g : ℕ → ℕ := fun s => dig b (Z (Ts s))
  have hgmono : ∀ s, g s ≤ g (s + 1) := by
    intro s
    apply dig_mono (hZpos s)
    apply hZmono _ _ (hTs0 s)
    exact Tz_mono C' rr e b s
  have hg0 : 0 < g 0 := by
    simp only [g]
    rw [dig_of_pos (hZpos 0)]
    omega
  have hev : ∃ s, g s < s := by
    set B1 : ℤ := (C' : ℤ) * (5 * (2 + e + b) ^ 2) ^ rr with hB1
    have hB1nn : (0 : ℤ) ≤ B1 := by positivity
    obtain ⟨n, hn2, hn⟩ := exists_mul_pow_lt_two_pow (4 * c * (B1.toNat) ^ k) (2 * rr * k)
    refine ⟨n - 1, ?_⟩
    have hB1t : ((B1.toNat : ℕ) : ℤ) = B1 := Int.toNat_of_nonneg hB1nn
    have hnZ : ((4 * c * (B1.toNat) ^ k * n ^ (2 * rr * k) : ℕ) : ℤ) < ((2 ^ n : ℕ) : ℤ) := by
      exact_mod_cast hn
    push_cast at hnZ
    rw [hB1t] at hnZ
    have hTsle : Ts (n - 1) ≤ B1 * (n : ℤ) ^ (2 * rr) := Tz_le C' rr e b n (by omega)
    have hTsnn : (0 : ℤ) ≤ Ts (n - 1) := by
      have := hTs0 (n - 1); have : (0 : ℤ) ≤ T0 := by positivity
      linarith
    have hZle : Z (Ts (n - 1)) ≤ (c : ℤ) * (B1 ^ k * (n : ℤ) ^ (2 * rr * k)) := by
      have h1 := (hall (Ts (n - 1)) (hTs0 (n - 1))).2.2.2
      have h2 : Ts (n - 1) ^ k ≤ (B1 * (n : ℤ) ^ (2 * rr)) ^ k :=
        pow_le_pow_left₀ hTsnn hTsle k
      have h3 : (B1 * (n : ℤ) ^ (2 * rr)) ^ k = B1 ^ k * (n : ℤ) ^ (2 * rr * k) := by
        rw [mul_pow, ← pow_mul]
      have hc : (0 : ℤ) ≤ c := by positivity
      calc Z (Ts (n - 1)) ≤ (c : ℤ) * Ts (n - 1) ^ k := h1
        _ ≤ (c : ℤ) * (B1 * (n : ℤ) ^ (2 * rr)) ^ k := mul_le_mul_of_nonneg_left h2 hc
        _ = (c : ℤ) * (B1 ^ k * (n : ℤ) ^ (2 * rr * k)) := by rw [h3]
    have h2n : (2 : ℤ) ^ n = 4 * 2 ^ (n - 2) := by
      have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]; ring
    have hlt : Z (Ts (n - 1)) < (b : ℤ) ^ (n - 2) := by
      have h1 : (2 : ℤ) ^ (n - 2) ≤ (b : ℤ) ^ (n - 2) := pow_le_pow_left₀ (by norm_num) hbz _
      have h3 : (c : ℤ) * (B1 ^ k * (n : ℤ) ^ (2 * rr * k)) < 2 ^ (n - 2) := by
        rw [h2n] at hnZ
        nlinarith
      linarith
    have := dig_le_of_lt_pow (hZpos (n - 1)) hlt
    show dig b (Z (Ts (n - 1))) < n - 1
    omega
  obtain ⟨s, hs⟩ := crossing g hgmono hg0 hev
  refine ⟨X (Ts s), Y (Ts s), Z (Ts s), ?_⟩
  have hs' : dig b (Z (Ts s)) = s := hs
  rw [hs']
  exact (hall (Ts s) (hTs0 s)).1

/-- The digit contradiction. -/
lemma digit_contra {Tn x0 bR m : ℝ} {C C2 r rr n t e C' : ℕ} (hrr : r ≤ rr) (hbT : bR ≤ Tn)
    (hb1 : 1 ≤ bR) (hT1 : 1 < Tn) (hx0 : 0 ≤ x0) (ht : (t : ℝ) ≤ x0)
    (hTlow : (C' : ℝ) * ((1 + e + x0) / 4) ^ rr ≤ Tn)
    (hC' : (C : ℝ) * (1 + C2) ^ rr * 4 ^ rr < C')
    (h1 : Tn ≤ (C : ℝ) * (1 + e + n) ^ r) (h2 : Tn ^ n ≤ Tn ^ C2 * m) (hm : m ≤ bR ^ t) : False := by
  have hTt : bR ^ t ≤ Tn ^ t := pow_le_pow_left₀ (by linarith) hbT t
  have h3 : Tn ^ n ≤ Tn ^ (C2 + t) := by
    rw [pow_add]
    have : 0 ≤ Tn ^ C2 := by positivity
    calc Tn ^ n ≤ Tn ^ C2 * m := h2
      _ ≤ Tn ^ C2 * Tn ^ t := mul_le_mul_of_nonneg_left (hm.trans hTt) this
  have hn : n ≤ C2 + t := (pow_le_pow_iff_right₀ hT1).mp h3
  have hnr : (n : ℝ) ≤ C2 + x0 := by
    have : (n : ℝ) ≤ (C2 : ℝ) + t := by exact_mod_cast hn
    linarith
  set Xb : ℝ := 1 + e + x0 with hXb
  have he0 : (0 : ℝ) ≤ e := by positivity
  have hX1 : 1 ≤ Xb := by rw [hXb]; linarith
  have hC20 : (0 : ℝ) ≤ C2 := by positivity
  have hbase : (1 : ℝ) + e + n ≤ (1 + C2) * Xb := by rw [hXb]; nlinarith
  have hbase1 : (1 : ℝ) ≤ (1 + C2) * Xb := by nlinarith
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have k1 : (1 + e + n : ℝ) ^ r ≤ ((1 + C2) * Xb) ^ r :=
    pow_le_pow_left₀ (by positivity) hbase r
  have k2 : ((1 + C2) * Xb) ^ r ≤ ((1 + C2) * Xb) ^ rr := pow_le_pow_right₀ hbase1 hrr
  have k3 : Tn ≤ (C : ℝ) * (1 + C2) ^ rr * Xb ^ rr := by
    calc Tn ≤ (C : ℝ) * (1 + e + n) ^ r := h1
      _ ≤ (C : ℝ) * ((1 + C2) * Xb) ^ rr := mul_le_mul_of_nonneg_left (k1.trans k2) hC0
      _ = _ := by rw [mul_pow]; ring
  have hXr : 0 < Xb ^ rr := by positivity
  have k4 : (C' : ℝ) * (Xb / 4) ^ rr = (C' : ℝ) / 4 ^ rr * Xb ^ rr := by
    rw [div_pow]; ring
  have k5 : (C : ℝ) * (1 + C2) ^ rr < (C' : ℝ) / 4 ^ rr := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have k6 : (C : ℝ) * (1 + C2) ^ rr * Xb ^ rr < (C' : ℝ) / 4 ^ rr * Xb ^ rr :=
    mul_lt_mul_of_pos_right k5 hXr
  rw [k4] at hTlow
  linarith

end SIO
