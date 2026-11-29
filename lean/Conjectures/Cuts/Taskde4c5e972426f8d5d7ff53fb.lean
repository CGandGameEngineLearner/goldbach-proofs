import Mathlib

/-!
Reflection symmetry of the minor-arc fourth moment (premise 1/2 of the cut of
`L-goldbach-cut-0d216ac305b48f09fe95bd67`).

The smoothed prime exponential sum `x3` has real coefficients, so it is Hermitian:
`x3 (1 - t) = conj (x3 t)` on `AddCircle 1`, hence `‖x3 (1 - t)‖ = ‖x3 t‖`.  The rational
arc set `x4` is invariant under `t ↦ 1 - t` (the centre `a / q` is sent to `(q - a) / q`, which
stays a reduced fraction).  Therefore the integrand `1_{x4ᶜ} ‖x3‖ ^ 4` is symmetric about
`1 / 2`, and the interval integral over `[0,1]` is twice the one over `[0,1/2]`.

The measurability/indicator plumbing follows the accepted
`Conjectures.Cuts.Cut90177f1f8f2af69673ae6bfc` (arc measurability and
`IntegrableOn.indicator`), the additive-character conjugation is the standard
`fourier_neg'` of Mathlib.
-/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace Conjectures.Cuts.Taskde4c5e972426f8d5d7ff53fb_aux

/-- Subtracting an integer from the modulus keeps the fraction reduced. -/
lemma coprime_natAbs_sub (q : ℕ) (a : ℤ) (h : a.natAbs.Coprime q) :
    ((q : ℤ) - a).natAbs.Coprime q := by
  unfold Nat.Coprime at h ⊢
  have hd : Nat.gcd ((q : ℤ) - a).natAbs q ∣ Nat.gcd a.natAbs q := by
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : ((Nat.gcd ((q : ℤ) - a).natAbs q : ℕ) : ℤ) ∣ ((q : ℤ) - a) :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have h2 : ((Nat.gcd ((q : ℤ) - a).natAbs q : ℕ) : ℤ) ∣ (q : ℤ) :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.mp (by simpa using dvd_sub h2 h1)
  rw [h] at hd
  exact Nat.dvd_one.mp hd

/-- The additive characters are Hermitian: `e(n(1 - t)) = conj (e(n t))`. -/
lemma fourier_one_sub (n : ℤ) (t : ℝ) :
    (fourier n : AddCircle (1 : ℝ) → ℂ) ((1 - t : ℝ) : AddCircle (1 : ℝ)) =
      conj ((fourier n : AddCircle (1 : ℝ) → ℂ) (t : AddCircle (1 : ℝ))) := by
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
  have h1 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((1 - t : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) -
        (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((t : ℝ) : ℂ) / ((1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h1, sub_eq_add_neg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  congr 1
  simp only [map_div₀, map_mul, map_intCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Reflecting an arc of centre `a / q` about `1 / 2` gives the arc of centre `(q - a) / q`. -/
lemma reflect_arc {δ : ℝ} {q : ℕ} {a : ℤ} {s : ℝ} (hq : 1 ≤ q)
    (hcop : a.natAbs.Coprime q)
    (hs : s ∈ Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ)) :
    (1 - s) ∈ Set.Icc ((↑((q : ℤ) - a) : ℝ) / (q : ℝ) - δ)
        ((↑((q : ℤ) - a) : ℝ) / (q : ℝ) + δ) ∧ ((q : ℤ) - a).natAbs.Coprime q := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have key : (1 : ℝ) - (a : ℝ) / (q : ℝ) = (↑((q : ℤ) - a) : ℝ) / (q : ℝ) := by
    rw [Int.cast_sub, Int.cast_natCast]
    field_simp [hq0]
  refine ⟨⟨?_, ?_⟩, coprime_natAbs_sub q a hcop⟩
  · linarith [hs.2, key]
  · linarith [hs.1, key]

/-- A function symmetric about `1 / 2` integrates to twice its half-interval integral. -/
lemma half_interval_of_symm {g : ℝ → ℝ} (hsym : ∀ t : ℝ, g (1 - t) = g t)
    (h1 : IntervalIntegrable g volume 0 (1 / 2 : ℝ))
    (h2 : IntervalIntegrable g volume (1 / 2 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, g t) = 2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t) := by
  have hadj : (∫ t in (0 : ℝ)..1, g t) =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t) + (∫ t in (1 / 2 : ℝ)..1, g t) :=
    (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hsub : (∫ t in (1 / 2 : ℝ)..1, g t) = (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g (1 - t)) := by
    have h := intervalIntegral.integral_comp_sub_left (f := g) (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) 1
    have h' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h'' : (1 : ℝ) - 0 = 1 := by norm_num
    rw [h', h''] at h
    exact h.symm
  have hcongr : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g (1 - t)) = (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t) := by
    refine intervalIntegral.integral_congr fun t _ => hsym t
  linarith

/-- The rational arc set is a countable union of intervals, hence measurable. -/
lemma measurable_arcs (X : ℕ) (k : ℝ) :
    MeasurableSet {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ k ∧
      a.natAbs.Coprime q ∧
      t ∈ Set.Icc ((a : ℝ) / (q : ℝ) - (X : ℝ) ^ k / ((q : ℝ) * (X : ℝ)))
        ((a : ℝ) / (q : ℝ) + (X : ℝ) ^ k / ((q : ℝ) * (X : ℝ)))} := by
  classical
  have hset : {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ k ∧
      a.natAbs.Coprime q ∧
      t ∈ Set.Icc ((a : ℝ) / (q : ℝ) - (X : ℝ) ^ k / ((q : ℝ) * (X : ℝ)))
        ((a : ℝ) / (q : ℝ) + (X : ℝ) ^ k / ((q : ℝ) * (X : ℝ)))} =
      ⋃ (q : ℕ) (a : ℤ), if (1 : ℕ) ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ k ∧ a.natAbs.Coprime q then
        Set.Icc ((a : ℝ) / (q : ℝ) - (X : ℝ) ^ k / ((q : ℝ) * (X : ℝ)))
          ((a : ℝ) / (q : ℝ) + (X : ℝ) ^ k / ((q : ℝ) * (X : ℝ))) else ∅ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, a, h1, h2, h3, ht⟩
      refine ⟨q, a, ?_⟩
      rw [if_pos ⟨h1, h2, h3⟩]
      exact ht
    · rintro ⟨q, a, ht⟩
      by_cases hp : (1 : ℕ) ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ k ∧ a.natAbs.Coprime q
      · rw [if_pos hp] at ht
        exact ⟨q, a, hp.1, hp.2.1, hp.2.2, ht⟩
      · rw [if_neg hp] at ht
        exact absurd ht (Set.notMem_empty t)
  rw [hset]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  split_ifs
  · exact measurableSet_Icc
  · exact MeasurableSet.empty

end Conjectures.Cuts.Taskde4c5e972426f8d5d7ff53fb_aux

theorem Conjectures.Cuts.Taskde4c5e972426f8d5d7ff53fb :
    ∀ (x1 : ℝ) (x2 : ℕ),   have x3 : ℝ → ℂ := fun (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (↑(Real.log (↑x4 : ℝ) * (((16 : ℝ) * ((↑x4 : ℝ) / (↑x2 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x4 : ℝ) / (↑x2 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x4 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x3 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ));   have x4 : Set ℝ := {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℤ), (1 : ℕ) ≤ x5 ∧ (↑x5 : ℝ) ≤ (↑x2 : ℝ) ^ x1 ∧ x6.natAbs.Coprime x5 ∧ x4 ∈ Set.Icc ((↑x6 : ℝ) / (↑x5 : ℝ) - (↑x2 : ℝ) ^ x1 / ((↑x5 : ℝ) * (↑x2 : ℝ))) ((↑x6 : ℝ) / (↑x5 : ℝ) + (↑x2 : ℝ) ^ x1 / ((↑x5 : ℝ) * (↑x2 : ℝ)))};   intervalIntegral (x4ᶜ.indicator fun (x5 : ℝ) => ‖x3 x5‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume = (2 : ℝ) * intervalIntegral (x4ᶜ.indicator fun (x5 : ℝ) => ‖x3 x5‖ ^ (4 : ℕ)) (0 : ℝ) (1 / 2 : ℝ) MeasureTheory.MeasureSpace.volume := by
  intro x1 x2 x3 x4
  have hcont : Continuous x3 := by
    dsimp only [x3]
    refine continuous_finsetSum _ fun p _ => ?_
    exact continuous_const.mul ((fourier (p : ℤ)).continuous.comp (AddCircle.continuous_mk' 1))
  have hmeas : MeasurableSet x4 := by
    dsimp only [x4]
    exact Conjectures.Cuts.Taskde4c5e972426f8d5d7ff53fb_aux.measurable_arcs x2 x1
  have hnorm : ∀ t : ℝ, ‖x3 (1 - t)‖ = ‖x3 t‖ := by
    intro t
    have hx : x3 (1 - t) = conj (x3 t) := by
      dsimp only [x3]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, Complex.conj_ofReal,
        Conjectures.Cuts.Taskde4c5e972426f8d5d7ff53fb_aux.fourier_one_sub]
    rw [hx, Complex.norm_conj]
  have hmem : ∀ t : ℝ, (1 - t) ∈ x4 ↔ t ∈ x4 := by
    intro t
    dsimp only [x4]
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, a, h1, h2, h3, ht⟩
      obtain ⟨hI, hcop⟩ := Conjectures.Cuts.Taskde4c5e972426f8d5d7ff53fb_aux.reflect_arc h1 h3 ht
      refine ⟨q, (q : ℤ) - a, h1, h2, hcop, ?_⟩
      simpa using hI
    · rintro ⟨q, a, h1, h2, h3, ht⟩
      obtain ⟨hI, hcop⟩ := Conjectures.Cuts.Taskde4c5e972426f8d5d7ff53fb_aux.reflect_arc h1 h3 ht
      exact ⟨q, (q : ℤ) - a, h1, h2, hcop, hI⟩
  have hsym : ∀ t : ℝ, (x4ᶜ.indicator fun s : ℝ => ‖x3 s‖ ^ (4 : ℕ)) (1 - t) =
      (x4ᶜ.indicator fun s : ℝ => ‖x3 s‖ ^ (4 : ℕ)) t := by
    intro t
    by_cases h : (1 - t) ∈ x4
    · have h' : t ∈ x4 := (hmem t).mp h
      have h1 : (1 - t) ∉ x4ᶜ := by simp [h]
      have h2 : t ∉ x4ᶜ := by simp [h']
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h' : t ∉ x4 := fun ht => h ((hmem t).mpr ht)
      have h1 : (1 - t) ∈ x4ᶜ := by simp [h]
      have h2 : t ∈ x4ᶜ := by simp [h']
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hnorm]
  have hg : Continuous (fun t : ℝ => ‖x3 t‖ ^ (4 : ℕ)) := hcont.norm.pow 4
  have hi : ∀ a b : ℝ, IntervalIntegrable (x4ᶜ.indicator fun t : ℝ => ‖x3 t‖ ^ (4 : ℕ))
      volume a b := by
    intro a b
    exact ⟨(hg.intervalIntegrable a b).1.indicator hmeas.compl,
      (hg.intervalIntegrable a b).2.indicator hmeas.compl⟩
  exact Conjectures.Cuts.Taskde4c5e972426f8d5d7ff53fb_aux.half_interval_of_symm hsym
    (hi 0 (1 / 2)) (hi (1 / 2) 1)
