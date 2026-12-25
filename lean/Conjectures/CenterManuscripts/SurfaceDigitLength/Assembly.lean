import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.Core

/-!
Completeness of the digit test (crossing argument) and the assembly
`DigitCore → Target`.
-/

namespace SurfaceDigitLength

open MvPolynomial

lemma Tv_mono (C' r e b : ℕ) (s : ℕ) : Tv C' r e b (s : ℤ) ≤ Tv C' r e b ((s + 1 : ℕ) : ℤ) := by
  unfold Tv
  have h1 : (1 + (e : ℤ) + (s : ℤ) ^ 2) ≤ 1 + (e : ℤ) + ((s + 1 : ℕ) : ℤ) ^ 2 := by
    push_cast; nlinarith [(Nat.cast_nonneg s : (0 : ℤ) ≤ s)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 r
  have h3 : (0 : ℤ) ≤ (C' : ℤ) := by positivity
  nlinarith

lemma Tv_le (C' r e b : ℕ) (s : ℕ) :
    Tv C' r e b (s : ℤ) ≤ ((b : ℤ) + C' * (1 + (e : ℤ)) ^ r) * ((s : ℤ) + 1) ^ (2 * r) := by
  unfold Tv
  have hs : (0 : ℤ) ≤ s := by positivity
  have he : (0 : ℤ) ≤ e := by positivity
  have h1 : (1 + (e : ℤ) + (s : ℤ) ^ 2) ≤ (1 + (e : ℤ)) * ((s : ℤ) + 1) ^ 2 := by nlinarith
  have h2 : (1 + (e : ℤ) + (s : ℤ) ^ 2) ^ r ≤ (1 + (e : ℤ)) ^ r * ((s : ℤ) + 1) ^ (2 * r) := by
    calc (1 + (e : ℤ) + (s : ℤ) ^ 2) ^ r ≤ ((1 + (e : ℤ)) * ((s : ℤ) + 1) ^ 2) ^ r :=
          pow_le_pow_left₀ (by positivity) h1 r
      _ = (1 + (e : ℤ)) ^ r * ((s : ℤ) + 1) ^ (2 * r) := by rw [mul_pow, pow_mul]
  have h3 : (1 : ℤ) ≤ ((s : ℤ) + 1) ^ (2 * r) := one_le_pow₀ (by linarith)
  have hb : (0 : ℤ) ≤ b := by positivity
  have hC : (0 : ℤ) ≤ (C' : ℤ) := by positivity
  have h4 : (C' : ℤ) * (1 + (e : ℤ) + (s : ℤ) ^ 2) ^ r ≤
      (C' : ℤ) * ((1 + (e : ℤ)) ^ r * ((s : ℤ) + 1) ^ (2 * r)) :=
    mul_le_mul_of_nonneg_left h2 hC
  nlinarith

/-- Monotonicity on integers `≥ T0` propagates to any pair of integers. -/
lemma mono_of_succ {Z : ℤ → ℤ} {T0 : ℤ} (h : ∀ T, T0 ≤ T → Z T ≤ Z (T + 1)) :
    ∀ T T', T0 ≤ T → T ≤ T' → Z T ≤ Z T' := by
  intro T T' hT hTT'
  have key : ∀ j : ℕ, Z T ≤ Z (T + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := h (T + j) (by omega)
      have h2 : T + ((j + 1 : ℕ) : ℤ) = T + j + 1 := by push_cast; ring
      rw [h2]
      exact ih.trans h1
  have := key (T' - T).toNat
  have h3 : T + ((T' - T).toNat : ℤ) = T' := by omega
  rwa [h3] at this

/-- Completeness of the digit test: exact words give solutions at `t = dig b z` with
arbitrarily large digit length. -/
lemma complete_digit {P : MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℤ)} {T0 C' r : ℕ}
    (hC' : T0 ≤ C') (e b : ℕ) (hb : 2 ≤ b)
    (hcomp : ∀ M : ℕ, ∃ (X Y Z : ℤ → ℤ) (c k : ℕ), ∀ T : ℤ, (T0 : ℤ) ≤ T →
      evP P T e (X T) (Y T) (Z T) = 0 ∧ T ^ M ≤ Z T ∧ Z T ≤ Z (T + 1) ∧
        Z T ≤ (c : ℤ) * T ^ k)
    (hT0 : 2 ≤ T0) (N : ℕ) :
    ∃ x y z : ℤ, N ≤ dig b z ∧ evP P (Tv C' r e b (dig b z : ℤ)) e x y z = 0 := by
  obtain ⟨X, Y, Z, c, k, hall⟩ := hcomp N
  let Ts : ℕ → ℤ := fun s => Tv C' r e b (s : ℤ)
  have hbz : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hTs0 : ∀ s, (T0 : ℤ) ≤ Ts s := by
    intro s
    have := Tv_ge C' r e b (s : ℤ)
    have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'
    simp only [Ts]
    linarith
  have hbTs : ∀ s, (b : ℤ) ≤ Ts s := by
    intro s
    have := Tv_ge C' r e b (s : ℤ)
    have : (0 : ℤ) ≤ C' := by positivity
    simp only [Ts]
    linarith
  have hZmono := mono_of_succ (fun T hT => (hall T hT).2.2.1)
  have hZpos : ∀ s, 0 < Z (Ts s) := by
    intro s
    have h1 := (hall (Ts s) (hTs0 s)).2.1
    have h2 : (0 : ℤ) < Ts s := by have := hbTs s; linarith
    have h3 : (0 : ℤ) < Ts s ^ N := pow_pos h2 N
    linarith
  let g : ℕ → ℕ := fun s => dig b (Z (Ts s))
  have hgmono : ∀ s, g s ≤ g (s + 1) := by
    intro s
    apply dig_mono (hZpos s)
    apply hZmono _ _ (hTs0 s)
    exact Tv_mono C' r e b s
  have hg0 : 0 < g 0 := by
    simp only [g]
    rw [dig_of_pos (hZpos 0)]
    omega
  have hev : ∃ s, g s < s := by
    set B1 : ℤ := (b : ℤ) + C' * (1 + (e : ℤ)) ^ r with hB1
    have hB1nn : (0 : ℤ) ≤ B1 := by positivity
    obtain ⟨n, hn2, hn⟩ := exists_mul_pow_lt_two_pow (4 * c * (B1.toNat) ^ k) (2 * r * k)
    refine ⟨n - 1, ?_⟩
    have hB1t : ((B1.toNat : ℕ) : ℤ) = B1 := Int.toNat_of_nonneg hB1nn
    have hnZ : ((4 * c * (B1.toNat) ^ k * n ^ (2 * r * k) : ℕ) : ℤ) < ((2 ^ n : ℕ) : ℤ) := by
      exact_mod_cast hn
    push_cast at hnZ
    rw [hB1t] at hnZ
    have hs1 : (((n - 1 : ℕ) : ℤ) + 1) = (n : ℤ) := by
      have : 1 ≤ n := by omega
      push_cast [this]; ring
    have hTsle : Ts (n - 1) ≤ B1 * (n : ℤ) ^ (2 * r) := by
      have := Tv_le C' r e b (n - 1)
      rw [hs1] at this
      exact this
    have hTsnn : (0 : ℤ) ≤ Ts (n - 1) := by have := hbTs (n - 1); linarith
    have hZle : Z (Ts (n - 1)) ≤ (c : ℤ) * (B1 ^ k * (n : ℤ) ^ (2 * r * k)) := by
      have h1 := (hall (Ts (n - 1)) (hTs0 (n - 1))).2.2.2
      have h2 : Ts (n - 1) ^ k ≤ (B1 * (n : ℤ) ^ (2 * r)) ^ k :=
        pow_le_pow_left₀ hTsnn hTsle k
      have h3 : (B1 * (n : ℤ) ^ (2 * r)) ^ k = B1 ^ k * (n : ℤ) ^ (2 * r * k) := by
        rw [mul_pow, ← pow_mul]
      have hc : (0 : ℤ) ≤ c := by positivity
      calc Z (Ts (n - 1)) ≤ (c : ℤ) * Ts (n - 1) ^ k := h1
        _ ≤ (c : ℤ) * (B1 * (n : ℤ) ^ (2 * r)) ^ k := mul_le_mul_of_nonneg_left h2 hc
        _ = (c : ℤ) * (B1 ^ k * (n : ℤ) ^ (2 * r * k)) := by rw [h3]
    have h2n : (2 : ℤ) ^ n = 4 * 2 ^ (n - 2) := by
      have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]; ring
    have hlt : Z (Ts (n - 1)) < (b : ℤ) ^ (n - 2) := by
      have h1 : (2 : ℤ) ^ (n - 2) ≤ (b : ℤ) ^ (n - 2) := pow_le_pow_left₀ (by norm_num) hbz _
      have h3 : (c : ℤ) * (B1 ^ k * (n : ℤ) ^ (2 * r * k)) < 2 ^ (n - 2) := by
        rw [h2n] at hnZ
        nlinarith
      linarith
    have := dig_le_of_lt_pow (hZpos (n - 1)) hlt
    show dig b (Z (Ts (n - 1))) < n - 1
    omega
  obtain ⟨s, hs⟩ := crossing g hgmono hg0 hev
  refine ⟨X (Ts s), Y (Ts s), Z (Ts s), ?_, ?_⟩
  · have hs' : dig b (Z (Ts s)) = s := hs
    rw [hs']
    have h1 := (hall (Ts s) (hTs0 s)).2.1
    have h2 : (b : ℤ) ^ N ≤ Ts s ^ N := pow_le_pow_left₀ (by positivity) (hbTs s) N
    have h3 := lt_pow_dig hb (hZpos s)
    rw [hs'] at h3
    have h4 : (b : ℤ) ^ N < (b : ℤ) ^ s := by linarith
    have h5 := (pow_lt_pow_iff_right₀ (by linarith : (1 : ℤ) < b)).mp h4
    omega
  · have hs' : dig b (Z (Ts s)) = s := hs
    rw [hs']
    exact (hall (Ts s) (hTs0 s)).1

/-- The task follows from `DigitCore` for every r.e. complete set. -/
theorem target_of_core
    (h : ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) →
      DigitCore W) : Target := by
  intro W hW
  obtain ⟨P, T0, C, r, C2, hdeg, hT0, hsound, hcomp⟩ := h W hW
  refine ⟨MvPolynomial.map (phi (C * (C2 + 1) ^ r + T0) r) P, ?_, ?_⟩
  · rw [totalDegree_map_phi]; exact hdeg
  intro e b hb
  have hf : ∀ t x y z : ℤ,
      (MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ), (b : ℤ), t]) ![x, y, z]
        (MvPolynomial.map (phi (C * (C2 + 1) ^ r + T0) r) P) = 0) ↔
        evP P (Tv (C * (C2 + 1) ^ r + T0) r e b t) e x y z = 0 := by
    intro t x y z
    rw [eval_map_phi]
  have hd : ∀ z : ℤ, (if z = 0 then 0 else Nat.log b z.natAbs + 1) = dig b z := fun z => rfl
  have sound := sound_digit hsound hT0 e b hb
  have comp : W e → ∀ N : ℕ, ∃ x y z : ℤ, N ≤ dig b z ∧
      evP P (Tv (C * (C2 + 1) ^ r + T0) r e b (dig b z : ℤ)) e x y z = 0 :=
    fun hw N => complete_digit (by omega) e b hb (hcomp e hw) hT0 N
  simp only [hf, hd]
  refine ⟨⟨fun hw => ?_, fun ⟨x, y, z, hz⟩ => ?_⟩, ⟨fun hw => ?_, fun ⟨t, x, y, z, hdz, hz⟩ => ?_⟩,
    fun hw N => comp hw N⟩
  · obtain ⟨x, y, z, -, hz⟩ := comp hw 0
    exact ⟨x, y, z, hz⟩
  · exact sound _ x y z (by simp) hz
  · obtain ⟨x, y, z, -, hz⟩ := comp hw 0
    exact ⟨_, x, y, z, by simp, hz⟩
  · exact sound t x y z hdz hz

end SurfaceDigitLength
