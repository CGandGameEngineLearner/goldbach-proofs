import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.Subst

/-!
Assembly of the task statement (manuscript Thm 3.7, first part).
-/

namespace SIO

open SurfaceCore SurfaceDigitLength

/-- The task statement body, verbatim. -/
def Target : Prop :=
  ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let ord := fun (A : Subring ℂ) => ∃ ω : ℂ, ω.im ≠ 0 ∧ IsIntegral ℤ ω ∧ ∃ a b : ℤ, ω^2+a*ω+b=0 ∧ ∀ z : ℂ, (z ∈ A ↔ ∃ x y : ℤ, z = x+y*ω); let Z := fun (e b : ℕ) (v : Fin 4 → ℂ) => MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0]) ![v 1,v 2,v 3] G = 0; let len := fun (b : ℕ) (z : ℂ) (t : ℕ) => (z=0 ∧ t=0) ∨ (0<t ∧ (b:ℝ)^(t-1) ≤ ‖z‖ ∧ ‖z‖ < (b:ℝ)^t); ∀ e b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, ord A → (W e ↔ ∃ v : (Fin 4 → ℂ), (∀ i, v i ∈ A) ∧ Z e b v ∧ ∃ t : ℕ, v 0 = t ∧ len b (v 3) t) ∧ ∀ v : Fin 4 → ℂ, (∀ i, v i ∈ A) → Z e b v → ((∃ t : ℕ, len b (v 3) t ∧ (t:ℝ) ≤ ‖v 0‖) → W e) ∧ ((∃ n : ℤ, v 0 = n) → ∀ i, ∃ n : ℤ, v i = n)

section

variable {q : Qd} {A : Subring ℂ} (hm : ∀ z : ℂ, z ∈ A ↔ ∃ x y : ℤ, z = x + y * q.ω)
include hm

lemma memA_O {z : ℂ} (hz : z ∈ A) : IsO q z := by
  obtain ⟨x, y, rfl⟩ := (hm z).mp hz
  exact (IsO.intCast x).add ((IsO.intCast y).mul IsO.ω)

lemma memA_int {z : ℂ} (hz : z ∈ A) (him : z.im = 0) : ∃ n : ℤ, z = n := by
  obtain ⟨x, y, rfl⟩ := (hm z).mp hz
  have h1 : (y : ℝ) * q.ω.im = 0 := by simpa using him
  have hy : (y : ℝ) = 0 := (mul_eq_zero.mp h1).resolve_right q.him
  have : y = 0 := by exact_mod_cast hy
  exact ⟨x, by simp [this]⟩

lemma int_memA (n : ℤ) : (n : ℂ) ∈ A := (hm _).mpr ⟨n, 0, by simp⟩

lemma two_mul_add_one_ne {z : ℂ} (hz : z ∈ A) : 2 * z + 1 ≠ 0 := by
  obtain ⟨x, y, rfl⟩ := (hm _).mp hz
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  have hy : (y : ℝ) = 0 := by
    rcases h1 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 q.him
  have hy' : y = 0 := by exact_mod_cast hy
  rw [hy'] at h2
  simp at h2
  have : (2 * x + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (x : ℝ) + 1) = 0)
  omega

end

lemma len_of_dig (b : ℕ) (hb : 2 ≤ b) (z : ℤ) :
    ((z : ℂ) = 0 ∧ dig b z = 0) ∨ (0 < dig b z ∧ (b : ℝ) ^ (dig b z - 1) ≤ ‖(z : ℂ)‖ ∧
      ‖(z : ℂ)‖ < (b : ℝ) ^ dig b z) := by
  by_cases h0 : z = 0
  · left; simp [h0, dig]
  · right
    have hn : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
      rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    have hd : dig b z = Nat.log b z.natAbs + 1 := by simp [dig, h0]
    rw [hd, hn]
    have hz : z.natAbs ≠ 0 := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel]; exact_mod_cast Nat.pow_log_le_self b hz
    · exact_mod_cast Nat.lt_pow_succ_log_self (by omega) z.natAbs

lemma max_le_of_len (b : ℕ) (hb : 2 ≤ b) {z : ℂ} {t : ℕ}
    (h : (z = 0 ∧ t = 0) ∨ (0 < t ∧ (b : ℝ) ^ (t - 1) ≤ ‖z‖ ∧ ‖z‖ < (b : ℝ) ^ t)) :
    max 1 ‖z‖ ≤ (b : ℝ) ^ t := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  rcases h with ⟨rfl, rfl⟩ | ⟨_, _, h2⟩
  · simp
  · exact max_le (one_le_pow₀ hb1) h2.le

/-- Lower bounds for `T` on an imaginary quadratic order. -/
lemma Tc_lower {q : Qd} (C' rr : ℕ) (hC : 1 ≤ C') (hr : 1 ≤ rr) (e b : ℕ) {t : ℂ}
    (ht : IsO q t) (hu : 2 * t + 1 ≠ 0) :
    (2 + e + b : ℝ) ≤ ‖Tc C' rr e b t‖ ∧
      (C' : ℝ) * ((1 + e + ‖t‖) / 4) ^ rr ≤ ‖Tc C' rr e b t‖ ∧ (C' : ℝ) ≤ ‖Tc C' rr e b t‖ := by
  set hR : ℝ := 2 + e + b with hhR
  have hR2 : 2 ≤ hR := by
    rw [hhR]; have : (0 : ℝ) ≤ e := by positivity
    have : (0 : ℝ) ≤ b := by positivity
    linarith
  have huO : IsO q (2 * t + 1) := ((IsO.natCast 2).mul ht).add IsO.one |> fun h => by simpa using h
  have hu1 : 1 ≤ ‖2 * t + 1‖ := huO.one_le_norm hu
  have hu2 : (1 + ‖t‖) / 2 ≤ ‖2 * t + 1‖ := by
    have h1 : ‖2 * t‖ ≤ ‖2 * t + 1‖ + ‖(1 : ℂ)‖ := by
      have := norm_sub_le (2 * t + 1) 1; simpa using this
    rw [norm_mul, norm_one] at h1
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this] at h1
    by_cases h : 1 ≤ ‖t‖
    · linarith
    · push Not at h; linarith
  set Q : ℂ := (2 + e + b) + (2 + (e : ℂ) + b) ^ 2 * (2 * t + 1) ^ 2 with hQ
  have hhc : ‖(2 + (e : ℂ) + b)‖ = hR := by
    rw [hhR]
    have : (2 + (e : ℂ) + b) = ((2 + e + b : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hQ1 : hR ^ 2 * ‖2 * t + 1‖ ^ 2 - hR ≤ ‖Q‖ := by
    have := norm_add_le ((2 + (e : ℂ) + b) ^ 2 * (2 * t + 1) ^ 2 - Q) Q
    have e1 : (2 + (e : ℂ) + b) ^ 2 * (2 * t + 1) ^ 2 - Q = -(2 + (e : ℂ) + b) := by rw [hQ]; ring
    rw [sub_add_cancel, e1, norm_neg, norm_mul, norm_pow, norm_pow, hhc] at this
    linarith
  have hQ2 : hR ^ 2 * ‖2 * t + 1‖ ^ 2 / 2 ≤ ‖Q‖ := by
    have : 2 ≤ hR * ‖2 * t + 1‖ ^ 2 := by nlinarith
    nlinarith
  have hQh : hR ≤ ‖Q‖ := by
    have h1 : hR ^ 2 ≤ hR ^ 2 * ‖2 * t + 1‖ ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu1)
    have h2 : hR ≤ hR ^ 2 / 2 := by nlinarith
    linarith
  have hQb : (1 + e + ‖t‖) / 4 ≤ ‖Q‖ := by
    have h1 : 1 ≤ hR * ‖2 * t + 1‖ := by nlinarith
    have h2 : hR * ‖2 * t + 1‖ / 2 ≤ ‖Q‖ := by nlinarith
    have h3 : (1 + e : ℝ) ≤ hR := by rw [hhR]; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    have h4 : (1 + e + ‖t‖) / 2 ≤ hR * ‖2 * t + 1‖ := by
      have := norm_nonneg t
      have h5 : (1 + e : ℝ) * ((1 + ‖t‖) / 2) ≤ hR * ‖2 * t + 1‖ :=
        mul_le_mul h3 hu2 (by positivity) (by linarith)
      have h6 : (1 + e + ‖t‖) / 2 ≤ (1 + e : ℝ) * ((1 + ‖t‖) / 2) := by
        have : (0 : ℝ) ≤ e := by positivity
        nlinarith
      linarith
    linarith
  have hTn : ‖Tc C' rr e b t‖ = (C' : ℝ) * ‖Q‖ ^ rr := by
    rw [Tc, norm_mul, norm_pow, Complex.norm_natCast]
  have hC1 : (1 : ℝ) ≤ C' := by exact_mod_cast hC
  have hQ1' : 1 ≤ ‖Q‖ := by linarith
  have hQr : ‖Q‖ ≤ ‖Q‖ ^ rr := le_self_pow₀ hQ1' (by omega)
  have hQr1 : 1 ≤ ‖Q‖ ^ rr := one_le_pow₀ hQ1'
  refine ⟨?_, ?_, ?_⟩
  · rw [hTn]; nlinarith
  · rw [hTn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQb rr) (by positivity)
  · rw [hTn]; nlinarith

end SIO
