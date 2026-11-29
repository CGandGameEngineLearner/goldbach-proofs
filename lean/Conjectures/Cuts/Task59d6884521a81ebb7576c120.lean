import Mathlib

open scoped BigOperators ComplexConjugate

/-!
# L-goldbach-cut-59d6884521a81ebb7576c120

The imaginary part of the arc-band integral vanishes identically, so the `o(n)` claim holds
with `N = 0`.

Two symmetries do the work.

* The integrand `g n t = (sum over k <= n of Lam k * e(k t))^2 * e(-n t)` satisfies
  `conj (g n t) = g n (1 - t)`: complex conjugation reflects `e(u)` to `e(-u)`, and the
  shift `t ↦ 1 - t` differs from `t ↦ -t` by the integer `1`, which the additive character
  kills (`E_add_int`).
* Each arc set is a union of intervals around reduced fractions `a / q`, and `a / q` reflects
  to `(q - a) / q`, again reduced (`arcSet_one_sub_mem`). So the band `A \ B` is invariant
  under `t ↦ 1 - t`.

Hence the indicator times `g` satisfies `h (1 - t) = conj (h t)`, the substitution `t ↦ 1 - t`
on `[0, 1]` shows `∫ h = conj (∫ h)`, and the integral is real. No estimate on primes is used.
-/


namespace Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux

/-- The additive character `t ↦ exp(2 π i t)`. -/
noncomputable def E (t : ℝ) : ℂ := Complex.exp ((↑((2 : ℝ) * Real.pi * t) : ℂ) * Complex.I)

/-- The prime logarithm weight. -/
noncomputable def Lam (k : ℕ) : ℝ := if Nat.Prime k then Real.log (↑k : ℝ) else 0

/-- The prime exponential sum of length `n`. -/
noncomputable def S (n : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Finset.range (n + 1), (↑(Lam k) : ℂ) * E ((↑k : ℝ) * t)

/-- The squared prime exponential sum against the reflected character. -/
noncomputable def G (n : ℕ) (t : ℝ) : ℂ := S n t ^ (2 : ℕ) * E (-(↑n : ℝ) * t)

/-- The union of the arcs of width `c / (q n)` around the reduced fractions `a / q`, `q ≤ M`. -/
def arcSet (M c n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ M ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑c : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}

lemma E_add_int (u : ℝ) (m : ℤ) : E (u + (m : ℝ)) = E u := by
  unfold E
  have h : (↑((2 : ℝ) * Real.pi * (u + (m : ℝ))) : ℂ) * Complex.I =
      (↑((2 : ℝ) * Real.pi * u) : ℂ) * Complex.I + (m : ℂ) * (2 * (↑Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma conj_E (t : ℝ) : conj (E t) = E (-t) := by
  unfold E
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma conj_S (n : ℕ) (t : ℝ) : conj (S n t) = S n (1 - t) := by
  unfold S
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hE : E (-((↑k : ℝ) * t)) = E ((↑k : ℝ) * (1 - t)) := by
    have h : (↑k : ℝ) * (1 - t) = -((↑k : ℝ) * t) + ((k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [h, E_add_int]
  rw [map_mul, Complex.conj_ofReal, conj_E, hE]

lemma conj_G (n : ℕ) (t : ℝ) : conj (G n t) = G n (1 - t) := by
  unfold G
  have hE : E (-(-(↑n : ℝ) * t)) = E (-(↑n : ℝ) * (1 - t)) := by
    have h : -(↑n : ℝ) * (1 - t) = -(-(↑n : ℝ) * t) + ((-(n : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [h, E_add_int]
  rw [map_mul, map_pow, conj_S, conj_E, hE]

lemma arc_dist {c n q a : ℕ} {t : ℝ} (hq1 : 1 ≤ q) (haq : a ≤ q)
    (hdist : |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑c : ℝ) / ((↑q : ℝ) * (↑n : ℝ))) :
    |(1 - t) - (↑(q - a) : ℝ) / (↑q : ℝ)| ≤ (↑c : ℝ) / ((↑q : ℝ) * (↑n : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hq1)
  rw [Nat.cast_sub haq]
  have h : (1 - t) - ((q : ℝ) - (a : ℝ)) / (q : ℝ) = -(t - (a : ℝ) / (q : ℝ)) := by
    field_simp [hq0]
    ring
  rw [h, abs_neg]
  exact hdist

lemma arcSet_one_sub_mem {M c n : ℕ} {t : ℝ} (h : t ∈ arcSet M c n) : 1 - t ∈ arcSet M c n := by
  rcases h with ⟨q, a, hq1, hqM, haq, hcop, hdist⟩
  have h1 : (q - a).Coprime a := ((Nat.coprime_sub_self_right haq).mpr hcop).symm
  have h2 : (q - a).Coprime (a + (q - a)) := Nat.coprime_add_self_right.mpr h1
  have h3 : (q - a).Coprime q := by
    rw [Nat.add_sub_of_le haq] at h2
    exact h2
  exact ⟨q, q - a, hq1, hqM, Nat.sub_le q a, h3, arc_dist hq1 haq hdist⟩

lemma arcSet_mem_iff (M c n : ℕ) (t : ℝ) : t ∈ arcSet M c n ↔ 1 - t ∈ arcSet M c n :=
  ⟨fun h => arcSet_one_sub_mem h, fun h => by
    have h' := arcSet_one_sub_mem h
    rwa [sub_sub_cancel] at h'⟩

lemma im_integral_indicator_eq_zero (A B : Set ℝ) (g : ℝ → ℂ)
    (hA : ∀ t : ℝ, t ∈ A ↔ 1 - t ∈ A) (hB : ∀ t : ℝ, t ∈ B ↔ 1 - t ∈ B)
    (hg : ∀ t : ℝ, conj (g t) = g (1 - t)) :
    (∫ t in (0 : ℝ)..1, (A \ B).indicator g t).im = 0 := by
  have hconj : ∀ t : ℝ, (A \ B).indicator g (1 - t) = conj ((A \ B).indicator g t) := by
    intro t
    by_cases ht : t ∈ A \ B
    · have h1 : 1 - t ∈ A \ B := ⟨(hA t).mp ht.1, fun hb => ht.2 ((hB t).mpr hb)⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem ht, hg t]
    · have h1 : 1 - t ∉ A \ B := fun hmem =>
        ht ⟨(hA t).mpr hmem.1, fun hb => hmem.2 ((hB t).mp hb)⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem ht, map_zero]
  have hI : (∫ t in (0 : ℝ)..1, (A \ B).indicator g t) =
      conj (∫ t in (0 : ℝ)..1, (A \ B).indicator g t) := by
    calc (∫ t in (0 : ℝ)..1, (A \ B).indicator g t)
        = ∫ t in (0 : ℝ)..1, (A \ B).indicator g (1 - t) := by
          rw [intervalIntegral.integral_comp_sub_left (f := fun y => (A \ B).indicator g y)
            (a := 0) (b := 1) (d := 1)]
          norm_num
      _ = ∫ t in (0 : ℝ)..1, conj ((A \ B).indicator g t) := by
          simp_rw [hconj]
      _ = conj (∫ t in (0 : ℝ)..1, (A \ B).indicator g t) :=
          intervalIntegral.intervalIntegral_conj (f := fun y => (A \ B).indicator g y)
  exact Complex.conj_eq_iff_im.mp hI.symm

end Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux

theorem Conjectures.Cuts.Task59d6884521a81ebb7576c120 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊√(↑x9 : ℝ) / (↑(Nat.log (2 : ℕ) (x9 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x9 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑((256 : ℕ) * x9 x10 * x4 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → |(∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x10 x14 \ x8 x14).indicator (x5 x14) x17).im| ≤ x11 * (↑x14 : ℝ) / (2 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 hx11
  refine ⟨0, fun x14 _ _ => ?_⟩
  have hG : x5 x14 = Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.G x14 := rfl
  have h8 : x8 x14 = Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.arcSet
      (x6 x14) (x7 x14) x14 := rfl
  have h10 : x10 x14 = Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.arcSet
      (x9 x14) ((256 : ℕ) * x9 x14 * x4 x14) x14 := rfl
  rw [hG, h8, h10]
  have him : (∫ t in (0 : ℝ)..1,
      (Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.arcSet (x9 x14)
          ((256 : ℕ) * x9 x14 * x4 x14) x14 \
        Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.arcSet (x6 x14) (x7 x14) x14).indicator
        (Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.G x14) t).im = 0 :=
    Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.im_integral_indicator_eq_zero _ _ _
      (Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.arcSet_mem_iff _ _ _)
      (Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.arcSet_mem_iff _ _ _)
      (Conjectures.Cuts.Task59d6884521a81ebb7576c120_aux.conj_G x14)
  rw [him]
  have hnn : (0 : ℝ) ≤ x11 * (↑x14 : ℝ) / 2 := by positivity
  simpa using hnn
