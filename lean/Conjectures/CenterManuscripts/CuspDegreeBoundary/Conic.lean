import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.QuadConst

/-! Case analysis for equations of degree at most two over a subring A of Q(S),
assuming four abstract properties of A (constants, split tori, anisotropic tori, parabolas). -/

namespace CDB
noncomputable section

abbrev RF := RatFunc ℚ

structure Good (A : Subalgebra ℤ RF) : Prop where
  const : ∀ q : ℚ, (q : RF) ∈ A → ∃ k : ℤ, q = k
  torus : ∀ u v : RF, u ∈ A → v ∈ A → ∀ c : ℤ, c ≠ 0 → u * v = c → ∃ r : ℚ, u = r
  aniso : ∀ P Y : RF, P ∈ A → Y ∈ A → ∀ D N : ℤ, ¬ IsSquare D → N ≠ 0 →
    Y ^ 2 - D * P ^ 2 = N → (∃ r : ℚ, P = r) ∧ ∃ r : ℚ, Y = r
  para : ∀ t s1 s2 : RF, t ∈ A → s1 ∈ A → s2 ∈ A → ∀ M : ℤ, M ≠ 0 →
    ∀ a1 b1 c1 a2 b2 c2 : ℤ, (a1 : RF) * t ^ 2 + b1 * t + c1 = M * s1 →
    (a2 : RF) * t ^ 2 + b2 * t + c2 = M * s2 →
    ∃ z : ℤ, M ∣ a1 * z ^ 2 + b1 * z + c1 ∧ M ∣ a2 * z ^ 2 + b2 * z + c2

variable (A : Subalgebra ℤ RF)

theorem sq_const' (w : RF) (q : ℚ) (h : w ^ 2 = (q : RF)) : ∃ a : ℚ, w = (a : RF) := by
  obtain ⟨a, ha⟩ := sq_const w q (by rw [h, eq_ratCast])
  exact ⟨a, by rw [ha, eq_ratCast]⟩

theorem memL {x y : RF} (hx : x ∈ A) (hy : y ∈ A) (α β γ : ℤ) :
    (α : RF) * x + β * y + γ ∈ A :=
  A.add_mem (A.add_mem (A.mul_mem (intCast_mem A α) hx) (A.mul_mem (intCast_mem A β) hy))
    (intCast_mem A γ)

theorem memL1 {y : RF} (hy : y ∈ A) (β γ : ℤ) : (β : RF) * y + γ ∈ A :=
  A.add_mem (A.mul_mem (intCast_mem A β) hy) (intCast_mem A γ)

theorem lin (hA : Good A) {x y : RF} (hx : x ∈ A) (hy : y ∈ A) (d e g : ℤ)
    (h : (d : RF) * x + e * y + g = 0) : ∃ u v : ℤ, d * u + e * v + g = 0 := by
  by_cases hde : d = 0 ∧ e = 0
  · obtain ⟨rfl, rfl⟩ := hde
    refine ⟨0, 0, ?_⟩
    have h1 : (g : RF) = 0 := by simpa using h
    have h2 : g = 0 := by exact_mod_cast h1
    simp [h2]
  · have hk : (Int.gcd d e : ℤ) ≠ 0 := by
      intro h0
      apply hde
      exact Int.gcd_eq_zero_iff.mp (by exact_mod_cast h0)
    obtain ⟨d', hd'⟩ := Int.gcd_dvd_left d e
    obtain ⟨e', he'⟩ := Int.gcd_dvd_right d e
    obtain ⟨k, hkk⟩ : ∃ k : ℤ, k = (Int.gcd d e : ℤ) := ⟨_, rfl⟩
    rw [← hkk] at hd' he' hk
    have hz := memL A hx hy d' e' 0
    have hkR : (k : RF) ≠ 0 := by exact_mod_cast hk
    have hdR : (d : RF) = (k : RF) * d' := by rw [hd']; push_cast; ring
    have heR : (e : RF) = (k : RF) * e' := by rw [he']; push_cast; ring
    have hkz : (k : RF) * ((d' : RF) * x + e' * y + ((0 : ℤ) : RF)) = -g := by
      push_cast
      linear_combination h - x * hdR - y * heR
    have hzq : (d' : RF) * x + e' * y + ((0 : ℤ) : RF) =
        ((-(g : ℚ) / (k : ℚ) : ℚ) : RF) := by
      rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hkR]
      linear_combination hkz
    rw [hzq] at hz
    obtain ⟨n, hn⟩ := hA.const _ hz
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have hg : g = -(k * n) := by
      have h3 : -(g : ℚ) = (n : ℚ) * (k : ℚ) := by
        rw [← hn]; field_simp
      have h4 : -g = n * k := by exact_mod_cast h3
      linear_combination -h4
    refine ⟨n * Int.gcdA d e, n * Int.gcdB d e, ?_⟩
    have hb := Int.gcd_eq_gcd_ab d e
    rw [hg, hkk]
    linear_combination (-n) * hb

theorem const_sol (hA : Good A) {x y : RF} (hx : x ∈ A) (hy : y ∈ A) (a b c d e g : ℤ)
    (rx ry : ℚ) (ex : x = rx) (ey : y = ry)
    (h : (a : RF) * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + g = 0) :
    ∃ u v : ℤ, a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + g = 0 := by
  rw [ex] at hx
  rw [ey] at hy
  obtain ⟨u, hu⟩ := hA.const rx hx
  obtain ⟨v, hv⟩ := hA.const ry hy
  refine ⟨u, v, ?_⟩
  rw [ex, ey, hu, hv] at h
  push_cast at h
  exact_mod_cast h

theorem xy_of_PY {x y P Y : RF} (a b d Δ E : ℤ) (ha : a ≠ 0) (hΔ : Δ ≠ 0)
    (hP : P = 2 * (a : RF) * x + b * y + d) (hY : Y = (Δ : RF) * y - E) (p q : ℚ)
    (hp : P = (p : RF)) (hq : Y = (q : RF)) :
    x = (((p - b * ((q + E) / Δ) - d) / (2 * a) : ℚ) : RF) ∧ y = (((q + E) / Δ : ℚ) : RF) := by
  have haR : (a : RF) ≠ 0 := by exact_mod_cast ha
  have hΔR : (Δ : RF) ≠ 0 := by exact_mod_cast hΔ
  have hy : y = (((q + E) / Δ : ℚ) : RF) := by
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hΔR]
    linear_combination -(hq.symm.trans hY)
  refine ⟨?_, hy⟩
  have h2a : (2 * (a : RF)) ≠ 0 := mul_ne_zero two_ne_zero haR
  rw [show ((((p - b * ((q + E) / Δ) - d) / (2 * a)) : ℚ) : RF) =
      ((p : RF) - b * (((q + E) / Δ : ℚ) : RF) - d) / (2 * a) by push_cast; ring]
  rw [← hy, eq_div_iff h2a]
  linear_combination -(hp.symm.trans hP)

theorem main_a (hA : Good A) {x y : RF} (hx : x ∈ A) (hy : y ∈ A) (a b c d e g : ℤ)
    (ha : a ≠ 0)
    (h : (a : RF) * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + g = 0) :
    ∃ u v : ℤ, a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + g = 0 := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℤ, Δ = b ^ 2 - 4 * a * c := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = 2 * a * e - b * d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = 4 * a * g - d ^ 2 := ⟨_, rfl⟩
  have key : ∀ u v : ℤ, 4 * a * (a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + g) =
      (2 * a * u + b * v + d) ^ 2 - Δ * v ^ 2 + 2 * E * v + K := by
    intro u v; rw [hΔ, hE, hK]; ring
  have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hΔR : (Δ : RF) = (b : RF) ^ 2 - 4 * a * c := by rw [hΔ]; push_cast; ring
  have hER : (E : RF) = 2 * (a : RF) * e - b * d := by rw [hE]; push_cast; ring
  have hKR : (K : RF) = 4 * (a : RF) * g - d ^ 2 := by rw [hK]; push_cast; ring
  obtain ⟨P, hP⟩ : ∃ P : RF, P = 2 * (a : RF) * x + b * y + d := ⟨_, rfl⟩
  have hPA : P ∈ A := by
    have := memL A hx hy (2 * a) b d
    push_cast at this
    rw [hP]; exact this
  have star : P ^ 2 - (Δ : RF) * y ^ 2 + 2 * (E : RF) * y + K = 0 := by
    rw [hP]
    linear_combination (4 * (a : RF)) * h - y ^ 2 * hΔR + 2 * y * hER + hKR
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, Int.cast_zero] at star
    by_cases hE0 : E = 0
    · rw [hE0, Int.cast_zero] at star
      have hsq : P ^ 2 = (((-K : ℤ) : ℚ) : RF) := by push_cast; linear_combination star
      obtain ⟨r, hr⟩ := sq_const' P _ hsq
      rw [hr] at hPA
      obtain ⟨p0, hp0⟩ := hA.const r hPA
      have hPp : P = (p0 : RF) := by rw [hr, hp0]; push_cast; rfl
      obtain ⟨u, v, huv⟩ := lin A hA hx hy (2 * a) b (d - p0) (by
        push_cast
        linear_combination (hPp.symm.trans hP).symm)
      have hp0K : p0 ^ 2 = -K := by
        have h5 : (p0 : RF) ^ 2 = -(K : RF) := by rw [← hPp]; linear_combination star
        exact_mod_cast h5
      refine ⟨u, v, ?_⟩
      have h6 : 4 * a * (a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + g) = 0 := by
        rw [key, hΔ0, hE0]
        have e1 : 2 * a * u + b * v + d = p0 := by linear_combination huv
        rw [e1]; linear_combination hp0K
      exact (mul_eq_zero.mp h6).resolve_left h4a
    · have hM : 4 * a * E ≠ 0 := mul_ne_zero h4a hE0
      obtain ⟨z, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hA.para P (-y) x hPA (A.neg_mem hy) hx (4 * a * E) hM
        (2 * a) 0 (2 * a * K) b (2 * E) (b * K - 2 * E * d)
        (by push_cast; linear_combination (2 * (a : RF)) * star)
        (by push_cast; linear_combination (b : RF) * star + 2 * (E : RF) * hP)
      have h2a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
      have e1 : 2 * E * k1 = z ^ 2 + K := by
        apply mul_left_cancel₀ h2a
        linear_combination -hk1
      have e2 : 2 * a * k2 = b * k1 + z - d := by
        apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero) hE0)
        linear_combination -hk2 - b * e1
      refine ⟨k2, -k1, ?_⟩
      have h6 : 4 * a * (a * k2 ^ 2 + b * k2 * (-k1) + c * (-k1) ^ 2 + d * k2 + e * (-k1) + g)
          = 0 := by
        rw [key, hΔ0]
        have e3 : 2 * a * k2 + b * (-k1) + d = z := by linear_combination e2
        rw [e3]; linear_combination -e1
      exact (mul_eq_zero.mp h6).resolve_left h4a
  · have key2 : ∀ u v : ℤ,
        Δ * (4 * a * (a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + g)) =
        Δ * (2 * a * u + b * v + d) ^ 2 - (Δ * v - E) ^ 2 + (E ^ 2 + Δ * K) := by
      intro u v; rw [key]; ring
    have hΔ4a : Δ * (4 * a) ≠ 0 := mul_ne_zero hΔ0 h4a
    obtain ⟨Y, hY⟩ : ∃ Y : RF, Y = (Δ : RF) * y - E := ⟨_, rfl⟩
    have hYA : Y ∈ A := by
      have := memL1 A hy Δ (-E)
      push_cast at this
      rw [hY, sub_eq_add_neg]; exact this
    have star2 : Y ^ 2 - (Δ : RF) * P ^ 2 = ((E ^ 2 + Δ * K : ℤ) : RF) := by
      push_cast
      linear_combination (Y + (Δ : RF) * y - E) * hY - (Δ : RF) * star
    by_cases hN : E ^ 2 + Δ * K = 0
    · rw [hN, Int.cast_zero] at star2
      by_cases hsq : IsSquare Δ
      · obtain ⟨δ, hδ⟩ := hsq
        have hδR : (Δ : RF) = (δ : RF) * δ := by rw [hδ]; push_cast; ring
        have hprod : (Y - (δ : RF) * P) * (Y + (δ : RF) * P) = 0 := by
          linear_combination star2 + P ^ 2 * hδR
        have fin : ∀ σ : ℤ, (σ = δ ∨ σ = -δ) → Y - (σ : RF) * P = 0 →
            ∃ u v : ℤ, a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + g = 0 := by
          intro σ hσ h1
          have hσ2 : σ * σ = Δ := by rcases hσ with rfl | rfl <;> rw [hδ] <;> ring
          obtain ⟨u, v, huv⟩ := lin A hA hx hy (-(2 * a * σ)) (Δ - σ * b) (-E - σ * d) (by
            push_cast
            linear_combination h1 - hY + (σ : RF) * hP)
          refine ⟨u, v, ?_⟩
          have h6 : Δ * (4 * a) * (a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + g)
              = 0 := by
            rw [mul_assoc, key2, hN]
            have e1 : Δ * v - E = σ * (2 * a * u + b * v + d) := by linear_combination huv
            rw [e1]
            linear_combination (-(2 * a * u + b * v + d) ^ 2) * hσ2
          exact (mul_eq_zero.mp h6).resolve_left hΔ4a
        rcases mul_eq_zero.mp hprod with h1 | h1
        · exact fin δ (Or.inl rfl) h1
        · exact fin (-δ) (Or.inr rfl) (by push_cast; linear_combination h1)
      · have hP0 : P = 0 := by
          by_contra hP0
          have h7 : (Y / P) ^ 2 = (((Δ : ℚ)) : RF) := by
            push_cast
            field_simp
            linear_combination star2
          obtain ⟨r, hr⟩ := sq_const' _ _ h7
          apply hsq
          have h8 : ((r ^ 2 : ℚ) : RF) = (((Δ : ℚ)) : RF) := by rw [Rat.cast_pow, ← hr]; exact h7
          have h9 : r ^ 2 = (Δ : ℚ) := by exact_mod_cast h8
          exact Rat.isSquare_intCast_iff.mp ⟨r, by rw [← h9]; ring⟩
        have hY0 : Y = 0 := by
          rw [hP0] at star2
          exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linear_combination star2)
        obtain ⟨ex, ey⟩ := xy_of_PY a b d Δ E ha hΔ0 hP hY 0 0 (by rw [hP0]; simp)
          (by rw [hY0]; simp)
        exact const_sol A hA hx hy a b c d e g _ _ ex ey h
    · by_cases hsq : IsSquare Δ
      · obtain ⟨δ, hδ⟩ := hsq
        have hδ0 : δ ≠ 0 := by rintro rfl; apply hΔ0; rw [hδ]; ring
        have hδR : (Δ : RF) = (δ : RF) * δ := by rw [hδ]; push_cast; ring
        have hprod : (Y - (δ : RF) * P) * (Y + (δ : RF) * P) =
            ((E ^ 2 + Δ * K : ℤ) : RF) := by
          rw [← star2]; linear_combination P ^ 2 * hδR
        obtain ⟨r1, hr1⟩ := hA.torus _ _ (A.sub_mem hYA (A.mul_mem (intCast_mem A δ) hPA))
          (A.add_mem hYA (A.mul_mem (intCast_mem A δ) hPA)) _ hN hprod
        have hNR : ((E ^ 2 + Δ * K : ℤ) : RF) ≠ 0 := by exact_mod_cast hN
        have hr1ne : (r1 : RF) ≠ 0 := by
          intro h0; rw [hr1, h0, zero_mul] at hprod; exact hNR hprod.symm
        have hr2 : Y + (δ : RF) * P = (((((E ^ 2 + Δ * K : ℤ) : ℚ) / r1 : ℚ)) : RF) := by
          rw [Rat.cast_div, Rat.cast_intCast]
          field_simp
          rw [← hr1]
          linear_combination hprod
        have hδR0 : (δ : RF) ≠ 0 := by exact_mod_cast hδ0
        obtain ⟨ex, ey⟩ := xy_of_PY a b d Δ E ha hΔ0 hP hY
          (((((E ^ 2 + Δ * K : ℤ) : ℚ) / r1) - r1) / (2 * δ))
          ((r1 + (((E ^ 2 + Δ * K : ℤ) : ℚ) / r1)) / 2)
          (by
            rw [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast]
            rw [← hr2, ← hr1]
            field_simp
            ring)
          (by
            rw [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
            rw [← hr2, ← hr1]
            ring)
        exact const_sol A hA hx hy a b c d e g _ _ ex ey h
      · obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hA.aniso P Y hPA hYA Δ _ hsq hN star2
        obtain ⟨ex, ey⟩ := xy_of_PY a b d Δ E ha hΔ0 hP hY p q hp hq
        exact const_sol A hA hx hy a b c d e g _ _ ex ey h

theorem conic (hA : Good A) {x y : RF} (hx : x ∈ A) (hy : y ∈ A) (a b c d e g : ℤ)
    (h : (a : RF) * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + g = 0) :
    ∃ u v : ℤ, a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + g = 0 := by
  by_cases ha : a ≠ 0
  · exact main_a A hA hx hy a b c d e g ha h
  push Not at ha; subst ha
  by_cases hc : c ≠ 0
  · obtain ⟨u, v, huv⟩ := main_a A hA hy hx c b 0 e d g hc
      (by push_cast at h ⊢; linear_combination h)
    exact ⟨v, u, by linear_combination huv⟩
  push Not at hc; subst hc
  by_cases hb : b ≠ 0
  · obtain ⟨u, v, huv⟩ := main_a A hA hy (A.sub_mem hx hy) b b 0 (d + e) d g hb
      (by push_cast at h ⊢; linear_combination h)
    exact ⟨v + u, u, by linear_combination huv⟩
  push Not at hb; subst hb
  obtain ⟨u, v, huv⟩ := lin A hA hx hy d e g (by push_cast at h; linear_combination h)
  exact ⟨u, v, by linear_combination huv⟩

end
end CDB
