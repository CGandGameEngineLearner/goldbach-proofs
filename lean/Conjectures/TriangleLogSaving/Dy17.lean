import Mathlib
import Conjectures.TriangleLogSaving.Dy17.Estimate

/- The two vanishing conditions allow a second divisor switch. A piecewise
quadratic cutoff produces two small prime factors in the expansion, whose
reciprocal masses are controlled by an injective multiplication argument.
The estimate is uniform in h, with saving (log X)^(-1/3); no parity
restriction on the support of h is needed. -/
open DYSeparation

theorem Conjectures.TriangleLogSaving.Dy17 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ θ : ℝ, 2/3 < θ → θ ≤ 1 →
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let L := Real.log (X : ℝ)
let I := Finset.Icc (3*X/8) (5*X/8)
let t := fun p : ℕ => Real.log (p : ℝ)/L
let R := fun m : ℕ => ∑ p ∈ m.primeFactors.filter (fun p => X < p^2), t p
let lam := fun m : ℕ => (-1 : ℝ)^m.primeFactorsList.length
let D : ℕ := ⌊(X : ℝ)^θ⌋₊
∀ h : ℕ → ℝ, (∀ m ∈ I, |h m| ≤ 1 ∧ (Even m → h m = 0)) →
(∀ d ∈ Finset.Icc 1 D,
  (∑ m ∈ I.filter (fun m => d ∣ m), h m) = 0 ∧
  (∑ m ∈ I.filter (fun m => d ∣ m), h m * lam m) = 0) →
|∑ m ∈ I, h m * (R m)^2| ≤ ε*(X : ℝ)) := by
  intro θ ht ht' ε hε
  obtain ⟨w⟩ := window_exists ht
  obtain ⟨K,hK,hlarge⟩ := large_k (le_max_left 1 (costCoeff w / ε))
  refine ⟨K,hK,?_⟩
  intro k hk X L I t R lam D h hb hh
  obtain ⟨u,hu,hL⟩ := hlarge k hk
  have hu1 := (le_max_left ..).trans hu
  have hu0 : 0 < u := by linarith
  have hl : 0 < lg X := by rw [show lg X = u^3 from hL]; positivity
  have hx : 0 < X := pow_pos (by decide) k
  have hi {m : ℕ} (hm : m ∈ I) : 3*X/8 ≤ m ∧ m ≤ 5*X/8 := Finset.mem_Icc.mp hm
  have hx' : 4096 ≤ X :=
    show 2^12 ≤ 2^k from Nat.pow_le_pow_right (by decide) (hK.trans hk)
  have hs : Tests X θ I h := by
    refine ⟨ht, ht', hl, ?_, ?_, fun m hm => (hb m hm).1, ?_⟩
    · intro m hm
      have := hi hm
      exact Finset.mem_Icc.mpr (by omega)
    · intro m hm
      have := hi hm
      omega
    · intro d hd hD
      have he : (d:ℝ) ≤ (X:ℝ)^θ :=
        (Real.le_rpow_iff_log_le (by positivity) (by positivity)).mpr ((div_le_iff₀ hl).mp hD)
      obtain ⟨ha,hc⟩ := hh d (Finset.mem_Icc.mpr ⟨hd,Nat.le_floor he⟩)
      constructor
      · convert ha using 1
        congr!
      · have hu' : (∑ m ∈ I.filter (fun m => d ∣ m), h m * lam m) = 0 := by
          convert hc using 1
          congr!
        refine (Finset.sum_congr rfl fun m hm => ?_).trans hu'
        have hi' := hi (Finset.mem_filter.mp hm).1
        rw [li_apply (by omega : m ≠ 0)]
  have hR : R = probe X := by
    funext m
    dsimp only [R, probe, large, t, L, normL, lg]
    congr!
  rw [hR]
  refine (central_estimate hs w hu1 hL).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg X))
  rw [div_le_iff₀ hu0, mul_comm ε]
  exact (div_le_iff₀ hε).mp ((le_max_right ..).trans hu)
