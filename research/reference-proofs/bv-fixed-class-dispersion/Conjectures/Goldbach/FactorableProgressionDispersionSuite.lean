import Mathlib

/-!
Complete Factorable-Modulus Fixed-Residue-Class Bombieri-Vinogradov Dispersion Suite:
1. Exact two-stage modulus telescoping between q = r * s and the short base modulus r.
2. Double Cauchy-Schwarz elimination of general outer arithmetic weights.
3. Linnik W2 - 2 * W1 + W0 quadratic dispersion expansion.
4. Fixed-class CRT congruence lock and unique residue fiber characterization.
5. Pairwise-coprime off-diagonal main-term cancellation and uniform |sawRem| <= 4 bound.
6. End-to-end L1 fixed-residue-class Bombieri-Vinogradov dispersion master inequality.
7. Short-modulus rBase Moebius sieve uncoupling and (1 + log Y)^4 divisor-totient transfer.
8. General non-coprime / diagonal pairKernel and diagNonCopEnergy explicit upper bounds.
9. Exact mod-(r * s1 * s2) finite-Fourier Kloosterman/Ramanujan expansion of sawRem,
   degenerate-frequency vanishing (s1 | h or s2 | h), and geometric kernel L1 bound.
-/

namespace DispersionFixedClass

noncomputable section

open Finset

def progSum (X M : ℕ) (α β : ℕ → ℝ) (q c : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M,
    ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => (m * k) % q = c % q), α m * β k

def copMean (X M : ℕ) (α β : ℕ → ℝ) (q : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 M,
    ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => Nat.Coprime (m * k) q), α m * β k) /
    (Nat.totient q : ℝ)

def pTerm (X : ℕ) (β : ℕ → ℝ) (r s c m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => (m * k) % (r * s) = c % (r * s)), β k

def qTerm (X : ℕ) (β : ℕ → ℝ) (r s c m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => Nat.Coprime k s ∧ (m * k) % r = c % r), β k

def sFiber (X : ℕ) (β : ℕ → ℝ) (r s c m : ℕ) : ℝ :=
  pTerm X β r s c m - qTerm X β r s c m / (Nat.totient s : ℝ)

def sDisp (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s)), α m * sFiber X β r s c m

def rBase (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ) : ℝ :=
  ((∑ m ∈ Finset.Icc 1 M,
      ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => Nat.Coprime (m * k) s ∧ (m * k) % r = c % r),
        α m * β k) -
    (∑ m ∈ Finset.Icc 1 M,
      ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => Nat.Coprime (m * k) (r * s)),
        α m * β k) / (Nat.totient r : ℝ)) / (Nat.totient s : ℝ)

def dispEnergy (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ r ∈ R, ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m r),
    (∑ s ∈ (S r).filter (fun s => Nat.Coprime m s), lam r s * sFiber X β r s c m) ^ 2

def linnikW2 (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ S r, lam r s₁ * lam r s₂ *
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s₁ * s₂)),
      pTerm X β r s₁ c m * pTerm X β r s₂ c m

def linnikW1 (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ S r, (lam r s₁ * lam r s₂ / (Nat.totient s₂ : ℝ)) *
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s₁ * s₂)),
      pTerm X β r s₁ c m * qTerm X β r s₂ c m

def linnikW0 (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ S r,
    (lam r s₁ * lam r s₂ / ((Nat.totient s₁ : ℝ) * (Nat.totient s₂ : ℝ))) *
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s₁ * s₂)),
      qTerm X β r s₁ c m * qTerm X β r s₂ c m

def w2Fiber (N₀ r s₁ s₂ c k₁ k₂ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N₀).filter (fun m =>
    Nat.Coprime m (r * s₁ * s₂) ∧
    (m * k₁) % (r * s₁) = c % (r * s₁) ∧
    (m * k₂) % (r * s₂) = c % (r * s₂))

def f10Fiber (N₀ r s₁ s₂ c k₁ k₂ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N₀).filter (fun m =>
    Nat.Coprime m (r * s₁ * s₂) ∧
    (m * k₁) % (r * s₁) = c % (r * s₁) ∧
    Nat.Coprime k₂ s₂ ∧
    (m * k₂) % r = c % r)

def f01Fiber (N₀ r s₁ s₂ c k₁ k₂ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N₀).filter (fun m =>
    Nat.Coprime m (r * s₁ * s₂) ∧
    Nat.Coprime k₁ s₁ ∧
    (m * k₁) % r = c % r ∧
    (m * k₂) % (r * s₂) = c % (r * s₂))

def f00Fiber (N₀ r s₁ s₂ c k₁ k₂ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N₀).filter (fun m =>
    Nat.Coprime m (r * s₁ * s₂) ∧
    Nat.Coprime k₁ s₁ ∧
    (m * k₁) % r = c % r ∧
    Nat.Coprime k₂ s₂ ∧
    (m * k₂) % r = c % r)

def sawRem (N₀ r s₁ s₂ c k₁ k₂ : ℕ) : ℝ :=
  ((w2Fiber N₀ r s₁ s₂ c k₁ k₂).card : ℝ) -
  ((f10Fiber N₀ r s₁ s₂ c k₁ k₂).card : ℝ) / (Nat.totient s₂ : ℝ) -
  ((f01Fiber N₀ r s₁ s₂ c k₁ k₂).card : ℝ) / (Nat.totient s₁ : ℝ) +
  ((f00Fiber N₀ r s₁ s₂ c k₁ k₂).card : ℝ) / ((Nat.totient s₁ : ℝ) * (Nat.totient s₂ : ℝ))

def pairKernel (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s₁ * s₂)),
    sFiber X β r s₁ c m * sFiber X β r s₂ c m

def offDiagBound (X : ℕ) (β : ℕ → ℝ) (r s₁ s₂ : ℕ) : ℝ :=
  (4 : ℝ) * ∑ k₁ ∈ (Finset.Icc 1 X).filter (fun k₁ => Nat.Coprime k₁ (r * s₁)),
    ∑ k₂ ∈ (Finset.Icc 1 X).filter (fun k₂ => Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r),
      |β k₁| * |β k₂|

def offDiagTotal (X : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ (S r).filter (fun s₂ => Nat.Coprime s₁ s₂),
    offDiagBound X β r s₁ s₂

def diagNonCopEnergy (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (β : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ (S r).filter (fun s₂ => ¬ Nat.Coprime s₁ s₂),
    |pairKernel X M β r s₁ s₂ c|

def rDivDiscrepancy (X M : ℕ) (α β : ℕ → ℝ) (r d c : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 M,
    ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => d ∣ m * k ∧ (m * k) % r = c % r),
      α m * β k) -
  (∑ m ∈ Finset.Icc 1 M,
    ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => d ∣ m * k ∧ Nat.Coprime (m * k) r),
      α m * β k) / (Nat.totient r : ℝ)

def genPairEnv (N₀ r s₁ s₂ : ℕ) : ℝ :=
  (2 : ℝ) * (N₀ : ℝ) / ((r * Nat.lcm s₁ s₂ : ℕ) : ℝ) +
  (N₀ : ℝ) / ((r * s₁ * Nat.totient s₂ : ℕ) : ℝ) +
  (N₀ : ℝ) / ((r * s₂ * Nat.totient s₁ : ℕ) : ℝ) + (4 : ℝ)

def genKernelBound (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ : ℕ) : ℝ :=
  ∑ k₁ ∈ (Finset.Icc 1 X).filter (fun k₁ => Nat.Coprime k₁ (r * s₁)),
    ∑ k₂ ∈ (Finset.Icc 1 X).filter (fun k₂ => Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r),
      |β k₁| * |β k₂| * genPairEnv (min M (min (X / k₁) (X / k₂))) r s₁ s₂

def eMod (Q n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (n : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I)

def wHat (r s₁ s₂ c k₁ k₂ h : ℕ) : ℂ :=
  ∑ b ∈ Finset.range (r * s₁ * s₂),
    (if (b * k₁) % r = c % r then (1 : ℂ) else 0) *
    ((if (b * k₁) % s₁ = c % s₁ then (1 : ℂ) else 0) -
      (if Nat.Coprime b s₁ then (1 : ℂ) else 0) / (Nat.totient s₁ : ℂ)) *
    ((if (b * k₂) % s₂ = c % s₂ then (1 : ℂ) else 0) -
      (if Nat.Coprime b s₂ then (1 : ℂ) else 0) / (Nat.totient s₂ : ℂ)) *
    star (eMod (r * s₁ * s₂) (h * b))

end

end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section
open Finset

theorem factorable_progression_telescope
    (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : Nat.Coprime r s) (hc : Nat.Coprime c (r * s)) :
    progSum X M α β (r * s) c - copMean X M α β (r * s) =
      sDisp X M α β r s c + rBase X M α β r s c := by
  have hcr := (Nat.coprime_mul_iff_right.mp hc).1
  have hp : progSum X M α β (r * s) c =
      ∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m (r * s)),
        α m * pTerm X β r s c m := by
    rw [progSum, sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases hm : Nat.Coprime m (r * s)
    · simp only [ite_eq_left hm, pTerm, mul_sum]
    · rw [ite_eq_right hm]
      apply sum_eq_zero
      intro k hk
      have h : Nat.ModEq (r * s) (m * k) c := (mem_filter.mp hk).2
      have hmk : Nat.Coprime (m * k) (r * s) := h.gcd_eq.trans hc
      exact (hm (Nat.coprime_mul_iff_left.mp hmk).1).elim
  have hq : (∑ m ∈ Icc 1 M,
      ∑ k ∈ (Icc 1 (X / m)).filter
        (fun k => Nat.Coprime (m * k) s ∧ (m * k) % r = c % r), α m * β k) =
      ∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m (r * s)),
        α m * qTerm X β r s c m := by
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases hm : Nat.Coprime m (r * s)
    · rw [ite_eq_left hm]
      have hms : Nat.Coprime m s := (Nat.coprime_mul_iff_right.mp hm).2
      rw [qTerm, mul_sum]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [mem_filter]
      constructor
      · rintro ⟨hk, hmk, hmod⟩
        exact ⟨hk, (Nat.coprime_mul_iff_left.mp hmk).2, hmod⟩
      · rintro ⟨hk, hks, hmod⟩
        exact ⟨hk, Nat.coprime_mul_iff_left.mpr ⟨hms, hks⟩, hmod⟩
    · rw [ite_eq_right hm]
      apply sum_eq_zero
      intro k hk
      obtain ⟨hms, hmod⟩ := (mem_filter.mp hk).2
      have h : Nat.ModEq r (m * k) c := hmod
      have hmk : Nat.Coprime (m * k) r := h.gcd_eq.trans hcr
      exact (hm (Nat.coprime_mul_iff_right.mpr
        ⟨(Nat.coprime_mul_iff_left.mp hmk).1, (Nat.coprime_mul_iff_left.mp hms).1⟩)).elim
  have hd : sDisp X M α β r s c =
      progSum X M α β (r * s) c -
        (∑ m ∈ Icc 1 M,
          ∑ k ∈ (Icc 1 (X / m)).filter
            (fun k => Nat.Coprime (m * k) s ∧ (m * k) % r = c % r), α m * β k) /
              (Nat.totient s : ℝ) := by
    rw [hp, hq]
    simp only [sDisp, sFiber, mul_sub, sum_sub_distrib, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [hd, copMean, rBase, Nat.totient_mul hrs, Nat.cast_mul]
  have hφr : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr).ne'
  have hφs : (Nat.totient s : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs).ne'
  field_simp
  ring

end
end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section
open Finset

theorem sDispersion_sq_le_dispersionEnergy
    (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (lam : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (c : ℕ) :
    (∑ r ∈ R, ∑ s ∈ S r, lam r s * sDisp X M α β r s c) ^ 2 ≤
      ((R.card : ℝ) * ∑ m ∈ Finset.Icc 1 M, α m ^ 2) * dispEnergy X M R S lam β c := by
  let F (r m : ℕ) : ℝ :=
    ∑ s ∈ (S r).filter (fun s => Nat.Coprime m s), lam r s * sFiber X β r s c m
  let T (r : ℕ) : ℝ :=
    ∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m r), α m * F r m
  let E (r : ℕ) : ℝ :=
    ∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m r), F r m ^ 2
  let A : ℝ := ∑ m ∈ Icc 1 M, α m ^ 2
  have hswap (r : ℕ) : (∑ s ∈ S r, lam r s * sDisp X M α β r s c) = T r := by
    simp only [T, F, sDisp, sum_filter, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    by_cases hm : Nat.Coprime m r
    · rw [ite_eq_left hm]
      apply sum_congr rfl
      intro s _
      by_cases hs : Nat.Coprime m s
      · have hms : Nat.Coprime m (r * s) := Nat.coprime_mul_iff_right.mpr ⟨hm, hs⟩
        rw [ite_eq_left hms, ite_eq_left hs]
        ring
      · have hms : ¬ Nat.Coprime m (r * s) := fun h => hs (Nat.coprime_mul_iff_right.mp h).2
        rw [ite_eq_right hms, ite_eq_right hs, mul_zero, mul_zero]
    · rw [ite_eq_right hm]
      apply sum_eq_zero
      intro s _
      have hms : ¬ Nat.Coprime m (r * s) := fun h => hm (Nat.coprime_mul_iff_right.mp h).1
      rw [ite_eq_right hms, mul_zero]
  have hcs (r : ℕ) : T r ^ 2 ≤ A * E r := by
    have hα : (∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m r), α m ^ 2) ≤ A :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => sq_nonneg (α m))
    exact (sum_mul_sq_le_sq_mul_sq _ α (F r)).trans
      (mul_le_mul_of_nonneg_right hα (sum_nonneg fun m _ => sq_nonneg (F r m)))
  simp_rw [hswap]
  calc
    (∑ r ∈ R, T r) ^ 2 ≤ (R.card : ℝ) * ∑ r ∈ R, T r ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (R.card : ℝ) * ∑ r ∈ R, A * E r :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hcs r) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← mul_sum, ← mul_assoc]
      rfl

end
end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section
open Finset

private theorem we_sum_pair (M r : ℕ) (T : Finset ℕ)
    (u v : ℕ → ℝ) (f g : ℕ → ℕ → ℝ) :
    (∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m r),
      (∑ s ∈ T.filter (fun s => Nat.Coprime m s), u s * f s m) *
        (∑ t ∈ T.filter (fun t => Nat.Coprime m t), v t * g t m)) =
      ∑ s ∈ T, ∑ t ∈ T, u s * v t *
        ∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m (r * s * t)), f s m * g t m := by
  calc
    _ = ∑ m ∈ Icc 1 M, ∑ s ∈ T, ∑ t ∈ T,
        if Nat.Coprime m (r * s * t) then (u s * f s m) * (v t * g t m) else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      by_cases hm : Nat.Coprime m r
      · rw [ite_eq_left hm, sum_mul_sum]
        simp only [sum_filter]
        apply sum_congr rfl
        intro s _
        by_cases hs : Nat.Coprime m s
        · rw [ite_eq_left hs]
          have hms : Nat.Coprime m (r * s) := Nat.coprime_mul_iff_right.mpr ⟨hm, hs⟩
          apply sum_congr rfl
          intro t _
          by_cases ht : Nat.Coprime m t
          · rw [ite_eq_left ht, ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨hms, ht⟩)]
          · have h : ¬ Nat.Coprime m (r * s * t) := fun hc => ht (Nat.coprime_mul_iff_right.mp hc).2
            rw [ite_eq_right ht, ite_eq_right h]
        · rw [ite_eq_right hs]
          symm
          apply sum_eq_zero
          intro t _
          have h : ¬ Nat.Coprime m (r * s * t) := fun hc =>
            hs (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hc).1).2
          rw [ite_eq_right h]
      · simp [hm, Nat.coprime_mul_iff_right]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← sum_filter, mul_sum]
      apply sum_congr rfl
      intro m _
      ring

theorem dispersionEnergy_eq_linnik_triple
    (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) :
    dispEnergy X M R S lam β c =
      linnikW2 X M R S lam β c - 2 * linnikW1 X M R S lam β c + linnikW0 X M R S lam β c := by
  let d (r s : ℕ) : ℝ := lam r s / (Nat.totient s : ℝ)
  let P (r m : ℕ) : ℝ :=
    ∑ s ∈ (S r).filter (fun s => Nat.Coprime m s), lam r s * pTerm X β r s c m
  let Q (r m : ℕ) : ℝ :=
    ∑ s ∈ (S r).filter (fun s => Nat.Coprime m s), d r s * qTerm X β r s c m
  have hsplit (r m : ℕ) :
      (∑ s ∈ (S r).filter (fun s => Nat.Coprime m s), lam r s * sFiber X β r s c m) =
        P r m - Q r m := by
    simp only [sFiber, mul_sub, sum_sub_distrib, P, Q]
    congr 1
    apply sum_congr rfl
    intro s _
    dsimp only [d]
    ring
  have h2 : (∑ r ∈ R, ∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m r), P r m * P r m) =
      linnikW2 X M R S lam β c := by
    simp only [P, linnikW2, we_sum_pair]
  have h1 : (∑ r ∈ R, ∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m r), P r m * Q r m) =
      linnikW1 X M R S lam β c := by
    simp only [P, Q, linnikW1, we_sum_pair, d, mul_div_assoc]
  have h0 : (∑ r ∈ R, ∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m r), Q r m * Q r m) =
      linnikW0 X M R S lam β c := by
    simp only [Q, linnikW0, we_sum_pair, d, div_mul_div_comm]
  rw [← h2, ← h1, ← h0]
  simp only [dispEnergy, hsplit, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun m _ => ?_
  ring

end
end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section
open Finset

private theorem crt_mul_solution {q k : ℕ} (c : ℕ) (hk : Nat.Coprime k q) :
    ∃ a : ℕ, Nat.ModEq q (a * k) c := by
  let u := ((k : ZMod q)⁻¹).val
  have hu : Nat.ModEq q (u * k) 1 := by
    apply (ZMod.natCast_eq_natCast_iff _ 1 q).mp
    simpa only [Nat.cast_mul, Nat.cast_one] using ZMod.val_inv_mul hk
  refine ⟨c * u, ?_⟩
  simpa only [mul_assoc, mul_one] using hu.mul_left c

private theorem crt_count_residue {Q a : ℕ} (N : ℕ) (hQ : 0 < Q) (ha : a < Q) :
    |(((Icc 1 N).filter (fun m => m % Q = a)).card : ℝ) - (N : ℝ) / (Q : ℝ)| ≤ 1 := by
  let d := (Q - a) % Q
  have hd : d < Q := Nat.mod_lt _ hQ
  have ha0 : Nat.ModEq Q (a + d) 0 := by
    calc
      a + d ≡ a + (Q - a) [MOD Q] := (Nat.mod_modEq _ _).add_left a
      _ = Q := by omega
      _ ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl Q)
  have hshift (m : ℕ) : m % Q = a ↔ Q ∣ m + d := by
    have hmod : m % Q = a ↔ Nat.ModEq Q m a := by
      change m % Q = a ↔ m % Q = a % Q
      rw [Nat.mod_eq_of_lt ha]
    constructor
    · intro hm
      exact Nat.modEq_zero_iff_dvd.mp (((hmod.mp hm).add_right d).trans ha0)
    · intro hm
      exact hmod.mpr (((Nat.modEq_zero_iff_dvd.mpr hm).trans ha0.symm).add_right_cancel' d)
  have hcard : ((Icc 1 N).filter (fun m => m % Q = a)).card = (N + d) / Q := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine card_bij (fun m _ => m + d) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm, hres⟩ := mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, (hshift m).mp hres⟩
    · intro m _ n _ hmn
      omega
    · intro n hn
      obtain ⟨hn, hdiv⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
      have hqn := Nat.le_of_dvd hlo hdiv
      have heq : n - d + d = n := by omega
      refine ⟨n - d, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, heq⟩
      exact (hshift (n - d)).mpr (heq.symm ▸ hdiv)
  let L := (N + d) / Q
  have hlo : Q * L ≤ N + d := Nat.mul_div_le _ _
  have hhi : N + d < Q * L + Q := by
    have hrem := Nat.mod_lt (N + d) hQ
    have hdecomp : (N + d) % Q + Q * L = N + d := Nat.mod_add_div _ _
    omega
  have hupper : Q * L ≤ N + Q := by omega
  have hlower : N ≤ Q * (L + 1) := by rw [Nat.mul_succ]; omega
  rw [hcard]
  change |(L : ℝ) - (N : ℝ) / (Q : ℝ)| ≤ 1
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hupper' : (Q : ℝ) * (L : ℝ) ≤ (N : ℝ) + (Q : ℝ) := by exact_mod_cast hupper
  have hlower' : (N : ℝ) ≤ (Q : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast hlower
  rw [abs_le]
  constructor
  · have h : (N : ℝ) / (Q : ℝ) ≤ (L : ℝ) + 1 :=
      (div_le_iff₀ hQr).mpr (by simpa only [mul_comm] using hlower')
    linarith only [h]
  · have h : (L : ℝ) - 1 ≤ (N : ℝ) / (Q : ℝ) :=
      (le_div_iff₀ hQr).mpr (by linarith only [hupper'])
    linarith only [h]

theorem fixed_class_crt_unique_fiber
    (N₀ r s₁ s₂ c k₁ k₂ : ℕ)
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs₁ : Nat.Coprime r s₁) (hrs₂ : Nat.Coprime r s₂) (hs₁s₂ : Nat.Coprime s₁ s₂)
    (hc : Nat.Coprime c (r * s₁ * s₂)) :
    (¬ (Nat.Coprime k₁ (r * s₁) ∧ Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r) →
      (w2Fiber N₀ r s₁ s₂ c k₁ k₂).card = 0) ∧
    (Nat.Coprime k₁ (r * s₁) ∧ Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r →
      ∃ a₀ < r * s₁ * s₂, Nat.Coprime a₀ (r * s₁ * s₂) ∧
        w2Fiber N₀ r s₁ s₂ c k₁ k₂ =
          (Finset.Icc 1 N₀).filter (fun m => m % (r * s₁ * s₂) = a₀) ∧
        |((w2Fiber N₀ r s₁ s₂ c k₁ k₂).card : ℝ) - (N₀ : ℝ) / ((r * s₁ * s₂ : ℕ) : ℝ)| ≤ 1) := by
  let q₁ := r * s₁
  let q₂ := r * s₂
  let Q := q₁ * s₂
  have hd₁ : q₁ ∣ Q := dvd_mul_right _ _
  have hd₂ : q₂ ∣ Q := ⟨s₁, by dsimp only [q₁, q₂, Q]; ac_rfl⟩
  have hc₁ : Nat.Coprime c q₁ := hc.coprime_dvd_right hd₁
  have hc₂ : Nat.Coprime c q₂ := hc.coprime_dvd_right hd₂
  have hrd₁ : r ∣ q₁ := by
    change r ∣ r * s₁
    rw [← hrs₁.lcm_eq_mul]
    exact Nat.dvd_lcm_left r s₁
  have hrd₂ : r ∣ q₂ := dvd_mul_right _ _
  constructor
  · intro hbad
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    rcases mem_filter.mp hm with ⟨_, hmQ, hm₁, hm₂⟩
    have hm₁' : Nat.ModEq q₁ (m * k₁) c := hm₁
    have hm₂' : Nat.ModEq q₂ (m * k₂) c := hm₂
    have hmr : Nat.Coprime m r := hmQ.coprime_dvd_right (hrd₁.trans hd₁)
    exact hbad ⟨(Nat.coprime_mul_iff_left.mp (hm₁'.gcd_eq.trans hc₁)).2,
      (Nat.coprime_mul_iff_left.mp (hm₂'.gcd_eq.trans hc₂)).2,
      Nat.ModEq.cancel_left_of_coprime hmr.symm ((hm₁'.of_dvd hrd₁).trans (hm₂'.of_dvd hrd₂).symm)⟩
  · rintro ⟨hk₁, hk₂, hk⟩
    have hks : Nat.Coprime k₂ s₂ := (Nat.coprime_mul_iff_right.mp hk₂).2
    have hkr : Nat.ModEq r k₁ k₂ := hk
    obtain ⟨a₁, ha₁⟩ := crt_mul_solution c hk₁
    obtain ⟨a₂, ha₂⟩ := crt_mul_solution c hks
    have hcop : Nat.Coprime q₁ s₂ := Nat.coprime_mul_iff_left.mpr ⟨hrs₂, hs₁s₂⟩
    let a₀ : ℕ := Nat.chineseRemainder hcop a₁ a₂
    have ha₀ : a₀ < Q :=
      Nat.chineseRemainder_lt_mul hcop a₁ a₂ (mul_pos hr hs₁).ne' hs₂.ne'
    have h1 : Nat.ModEq q₁ (a₀ * k₁) c :=
      (((Nat.chineseRemainder hcop a₁ a₂).property.1).mul_right k₁).trans ha₁
    have h2s : Nat.ModEq s₂ (a₀ * k₂) c :=
      (((Nat.chineseRemainder hcop a₁ a₂).property.2).mul_right k₂).trans ha₂
    have h2r : Nat.ModEq r (a₀ * k₂) c := (hkr.mul_left a₀).symm.trans (h1.of_dvd hrd₁)
    have h2 : Nat.ModEq q₂ (a₀ * k₂) c :=
      (Nat.modEq_and_modEq_iff_modEq_mul hrs₂).mp ⟨h2r, h2s⟩
    have hac : Nat.Coprime a₀ Q := Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_mul_iff_left.mp (h1.gcd_eq.trans hc₁)).1,
        (Nat.coprime_mul_iff_left.mp (h2s.gcd_eq.trans (Nat.coprime_mul_iff_right.mp hc).2)).1⟩
    have hfiber : w2Fiber N₀ r s₁ s₂ c k₁ k₂ = (Icc 1 N₀).filter (fun m => m % Q = a₀) := by
      ext m
      simp only [w2Fiber, mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨_, hm₁, hm₂⟩
        have hm₁' : Nat.ModEq q₁ (m * k₁) c := hm₁
        have hm₂' : Nat.ModEq q₂ (m * k₂) c := hm₂
        have hms : Nat.ModEq s₂ (m * k₂) c := hm₂'.of_dvd (dvd_mul_left _ _)
        have hmQ : Nat.ModEq Q m a₀ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨Nat.ModEq.cancel_right_of_coprime hk₁.symm (hm₁'.trans h1.symm),
            Nat.ModEq.cancel_right_of_coprime hks.symm (hms.trans h2s.symm)⟩
        exact (show m % Q = a₀ % Q from hmQ).trans (Nat.mod_eq_of_lt ha₀)
      · intro hm
        have hmQ : Nat.ModEq Q m a₀ := hm.trans (Nat.mod_eq_of_lt ha₀).symm
        exact ⟨hmQ.gcd_eq.trans hac, ((hmQ.of_dvd hd₁).mul_right k₁).trans h1,
          ((hmQ.of_dvd hd₂).mul_right k₂).trans h2⟩
    refine ⟨a₀, ha₀, hac, hfiber, ?_⟩
    rw [hfiber]
    exact crt_count_residue N₀ (mul_pos (mul_pos hr hs₁) hs₂) ha₀

end
end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section
open Finset

private theorem od_lifted_totient_avg (N q u a : ℕ)
    (hq : 0 < q) (hu : 0 < u) (hqu : Nat.Coprime q u) (ha : a < q) :
    |(((Icc 1 N).filter (fun m => m % q = a ∧ Nat.Coprime m u)).card : ℝ) /
      (Nat.totient u : ℝ) - (N : ℝ) / ((q * u : ℕ) : ℝ)| ≤ 1 := by
  let A := (Icc 1 N).filter (fun m => m % q = a ∧ Nat.Coprime m u)
  let V := (range u).filter (fun v => u.Coprime v)
  let F (v : ℕ) := A.filter (fun m => m % u = v)
  let t : ℝ := (N : ℝ) / ((q * u : ℕ) : ℝ)
  have hmaps : (A : Set ℕ).MapsTo (fun m => m % u) V := by
    intro m hm
    have hmu : Nat.Coprime m u := (mem_filter.mp hm).2.2
    have hmod : Nat.Coprime (m % u) u := (Nat.mod_modEq m u).gcd_eq.trans hmu
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m hu), hmod.symm⟩
  have hcard : (A.card : ℝ) = ∑ v ∈ V, ((F v).card : ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise hmaps)
  have hcount (v : ℕ) (hv : v ∈ V) : |((F v).card : ℝ) - t| ≤ 1 := by
    obtain ⟨hvlt, hvc⟩ := mem_filter.mp hv
    have hvlt := mem_range.mp hvlt
    let b : ℕ := Nat.chineseRemainder hqu a v
    have hblt : b < q * u := Nat.chineseRemainder_lt_mul hqu a v hq.ne' hu.ne'
    have hbq : b % q = a :=
      (show b % q = a % q from (Nat.chineseRemainder hqu a v).property.1).trans (Nat.mod_eq_of_lt ha)
    have hbu : b % u = v :=
      (show b % u = v % u from (Nat.chineseRemainder hqu a v).property.2).trans (Nat.mod_eq_of_lt hvlt)
    have hF : F v = (Icc 1 N).filter (fun m => m % (q * u) = b) := by
      ext m
      simp only [F, A, mem_filter]
      constructor
      · rintro ⟨⟨hm, hmq, _⟩, hmu⟩
        have hmb : Nat.ModEq (q * u) m b := (Nat.modEq_and_modEq_iff_modEq_mul hqu).mp
          ⟨hmq.trans hbq.symm, hmu.trans hbu.symm⟩
        exact ⟨hm, (show m % (q * u) = b % (q * u) from hmb).trans (Nat.mod_eq_of_lt hblt)⟩
      · rintro ⟨hm, hres⟩
        have hmb : Nat.ModEq (q * u) m b := hres.trans (Nat.mod_eq_of_lt hblt).symm
        obtain ⟨hmq, hmu⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hqu).mpr hmb
        have hresu : m % u = v := (show m % u = b % u from hmu).trans hbu
        have hcop : Nat.Coprime m u :=
          (Nat.mod_modEq m u).gcd_eq.symm.trans (hresu.symm ▸ hvc.symm)
        exact ⟨⟨hm, (show m % q = b % q from hmq).trans hbq, hcop⟩, hresu⟩
    rw [hF]
    exact crt_count_residue N (mul_pos hq hu) hblt
  have hφ : 0 < (Nat.totient u : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hu
  have hV : V.card = Nat.totient u := (Nat.totient_eq_card_coprime u).symm
  have hsum : (∑ v ∈ V, (((F v).card : ℝ) - t)) = (A.card : ℝ) - (Nat.totient u : ℝ) * t := by
    rw [sum_sub_distrib, ← hcard, sum_const, nsmul_eq_mul, hV]
  have havg : (A.card : ℝ) / (Nat.totient u : ℝ) - t =
      (∑ v ∈ V, (((F v).card : ℝ) - t)) / (Nat.totient u : ℝ) := by
    rw [hsum]
    apply (eq_div_iff hφ.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hφ.ne']
    ring
  change |(A.card : ℝ) / (Nat.totient u : ℝ) - t| ≤ 1
  rw [havg, abs_div, abs_of_pos hφ]
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ ∑ v ∈ V, |((F v).card : ℝ) - t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ V, (1 : ℝ) := sum_le_sum fun v hv => hcount v hv
    _ = 1 * (Nat.totient u : ℝ) := by simp [nsmul_eq_mul, hV]

private theorem od_base_conditions {r s c m k : ℕ} (hc : Nat.Coprime c (r * s))
    (h : Nat.ModEq (r * s) (m * k) c) : Nat.Coprime k s ∧ Nat.ModEq r (m * k) c :=
  ⟨(Nat.coprime_mul_iff_left.mp (h.gcd_eq.trans hc)).2.coprime_dvd_right (dvd_mul_left _ _),
    h.of_dvd (dvd_mul_right _ _)⟩

private theorem od_f00_empty_of_bad {N r s₁ s₂ c k₁ k₂ : ℕ} (hc : Nat.Coprime c r)
    (hbad : ¬ (Nat.Coprime k₁ (r * s₁) ∧ Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r)) :
    f00Fiber N r s₁ s₂ c k₁ k₂ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro m hm
  rcases mem_filter.mp hm with ⟨_, hm, hk₁s, h₁, hk₂s, h₂⟩
  have h₁ : Nat.ModEq r (m * k₁) c := h₁
  have h₂ : Nat.ModEq r (m * k₂) c := h₂
  have hm₀ : Nat.Coprime m r := (Nat.coprime_mul_iff_left.mp (h₁.gcd_eq.trans hc)).1
  have hk₁r : Nat.Coprime k₁ r := (Nat.coprime_mul_iff_left.mp (h₁.gcd_eq.trans hc)).2
  have hk₂r : Nat.Coprime k₂ r := (Nat.coprime_mul_iff_left.mp (h₂.gcd_eq.trans hc)).2
  exact hbad ⟨Nat.coprime_mul_iff_right.mpr ⟨hk₁r, hk₁s⟩,
    Nat.coprime_mul_iff_right.mpr ⟨hk₂r, hk₂s⟩,
    Nat.ModEq.cancel_left_of_coprime hm₀.symm (h₁.trans h₂.symm)⟩

private theorem od_sawRem_zero {N r s₁ s₂ c k₁ k₂ : ℕ} (hc : Nat.Coprime c (r * s₁ * s₂))
    (hbad : ¬ (Nat.Coprime k₁ (r * s₁) ∧ Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r)) :
    sawRem N r s₁ s₂ c k₁ k₂ = 0 := by
  have hc₀ := Nat.coprime_mul_iff_right.mp hc
  have hc₁ := Nat.coprime_mul_iff_right.mp hc₀.1
  have hc₂ : Nat.Coprime c (r * s₂) := Nat.coprime_mul_iff_right.mpr ⟨hc₁.1, hc₀.2⟩
  have h00 := od_f00_empty_of_bad (N := N) hc₁.1 hbad
  have h2 : w2Fiber N r s₁ s₂ c k₁ k₂ ⊆ f00Fiber N r s₁ s₂ c k₁ k₂ := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hm, hcop, h₁, h₂⟩
    obtain ⟨hk₁, h₁⟩ := od_base_conditions hc₀.1 h₁
    obtain ⟨hk₂, h₂⟩ := od_base_conditions hc₂ h₂
    exact mem_filter.mpr ⟨hm, hcop, hk₁, h₁, hk₂, h₂⟩
  have h10 : f10Fiber N r s₁ s₂ c k₁ k₂ ⊆ f00Fiber N r s₁ s₂ c k₁ k₂ := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hm, hcop, h₁, hk₂, h₂⟩
    obtain ⟨hk₁, h₁⟩ := od_base_conditions hc₀.1 h₁
    exact mem_filter.mpr ⟨hm, hcop, hk₁, h₁, hk₂, h₂⟩
  have h01 : f01Fiber N r s₁ s₂ c k₁ k₂ ⊆ f00Fiber N r s₁ s₂ c k₁ k₂ := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hm, hcop, hk₁, h₁, h₂⟩
    obtain ⟨hk₂, h₂⟩ := od_base_conditions hc₂ h₂
    exact mem_filter.mpr ⟨hm, hcop, hk₁, h₁, hk₂, h₂⟩
  rw [h00] at h2 h10 h01
  simp [sawRem, h00, subset_empty.mp h2, subset_empty.mp h10, subset_empty.mp h01]

private theorem od_mul_class {q k c : ℕ} (hq : 0 < q) (hk : Nat.Coprime k q) :
    ∃ a < q, ∀ m, m % q = a ↔ Nat.ModEq q (m * k) c := by
  obtain ⟨b, hb⟩ := crt_mul_solution c hk
  refine ⟨b % q, Nat.mod_lt _ hq, fun m => ?_⟩
  change Nat.ModEq q m b ↔ Nat.ModEq q (m * k) c
  exact ⟨fun h => (h.mul_right k).trans hb,
    fun h => Nat.ModEq.cancel_right_of_coprime hk.symm (h.trans hb.symm)⟩

private theorem od_f10_error {N r s₁ s₂ c k₁ k₂ : ℕ}
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hrs₂ : Nat.Coprime r s₂)
    (hs₁s₂ : Nat.Coprime s₁ s₂) (hc : Nat.Coprime c (r * s₁))
    (hk₁ : Nat.Coprime k₁ (r * s₁)) (hk₂ : Nat.Coprime k₂ (r * s₂))
    (hk : Nat.ModEq r k₁ k₂) :
    |((f10Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) / (Nat.totient s₂ : ℝ) -
      (N : ℝ) / ((r * s₁ * s₂ : ℕ) : ℝ)| ≤ 1 := by
  obtain ⟨a, ha, hclass⟩ := od_mul_class (mul_pos hr hs₁) hk₁
  have hFiber : f10Fiber N r s₁ s₂ c k₁ k₂ =
      (Icc 1 N).filter (fun m => m % (r * s₁) = a ∧ Nat.Coprime m s₂) := by
    ext m
    simp only [f10Fiber, mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hm, h₁, _, _⟩
      exact ⟨(hclass m).mpr h₁, (Nat.coprime_mul_iff_right.mp hm).2⟩
    · rintro ⟨hm, hms₂⟩
      have h₁ := (hclass m).mp hm
      have hms₁ := (Nat.coprime_mul_iff_left.mp (h₁.gcd_eq.trans hc)).1
      exact ⟨Nat.coprime_mul_iff_right.mpr ⟨hms₁, hms₂⟩, h₁,
        (Nat.coprime_mul_iff_right.mp hk₂).2,
        (hk.mul_left m).symm.trans (h₁.of_dvd (dvd_mul_right _ _))⟩
  rw [hFiber]
  exact od_lifted_totient_avg N (r * s₁) s₂ a (mul_pos hr hs₁) hs₂
    (Nat.coprime_mul_iff_left.mpr ⟨hrs₂, hs₁s₂⟩) ha

private theorem od_f00_error {N r s₁ s₂ c k₁ k₂ : ℕ}
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hrs₁ : Nat.Coprime r s₁)
    (hrs₂ : Nat.Coprime r s₂) (hs₁s₂ : Nat.Coprime s₁ s₂) (hc : Nat.Coprime c r)
    (hk₁ : Nat.Coprime k₁ (r * s₁)) (hk₂ : Nat.Coprime k₂ (r * s₂))
    (hk : Nat.ModEq r k₁ k₂) :
    |((f00Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) /
        ((Nat.totient s₁ : ℝ) * (Nat.totient s₂ : ℝ)) -
      (N : ℝ) / ((r * s₁ * s₂ : ℕ) : ℝ)| ≤ 1 := by
  obtain ⟨hk₁r, hk₁s⟩ := Nat.coprime_mul_iff_right.mp hk₁
  obtain ⟨a, ha, hclass⟩ := od_mul_class hr hk₁r
  have hFiber : f00Fiber N r s₁ s₂ c k₁ k₂ =
      (Icc 1 N).filter (fun m => m % r = a ∧ Nat.Coprime m (s₁ * s₂)) := by
    ext m
    simp only [f00Fiber, mem_filter, Nat.coprime_mul_iff_right]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨⟨⟨_, hms₁⟩, hms₂⟩, _, h₁, _, _⟩
      exact ⟨(hclass m).mpr h₁, hms₁, hms₂⟩
    · rintro ⟨hm, hms₁, hms₂⟩
      have h₁ := (hclass m).mp hm
      have hmr := (Nat.coprime_mul_iff_left.mp (h₁.gcd_eq.trans hc)).1
      exact ⟨⟨⟨hmr, hms₁⟩, hms₂⟩, hk₁s, h₁,
        (Nat.coprime_mul_iff_right.mp hk₂).2, (hk.mul_left m).symm.trans h₁⟩
  rw [hFiber, ← Nat.cast_mul, ← Nat.totient_mul hs₁s₂, mul_assoc r s₁ s₂]
  exact od_lifted_totient_avg N r (s₁ * s₂) a hr (mul_pos hs₁ hs₂)
    (Nat.coprime_mul_iff_right.mpr ⟨hrs₁, hrs₂⟩) ha

private theorem od_sawRem_abs {N r s₁ s₂ c k₁ k₂ : ℕ}
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs₁ : Nat.Coprime r s₁) (hrs₂ : Nat.Coprime r s₂) (hs₁s₂ : Nat.Coprime s₁ s₂)
    (hc : Nat.Coprime c (r * s₁ * s₂)) : |sawRem N r s₁ s₂ c k₁ k₂| ≤ 4 := by
  by_cases h : Nat.Coprime k₁ (r * s₁) ∧ Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r
  · obtain ⟨_, _, _, _, h2⟩ := (fixed_class_crt_unique_fiber N r s₁ s₂ c k₁ k₂
      hr hs₁ hs₂ hrs₁ hrs₂ hs₁s₂ hc).2 h
    obtain ⟨hk₁, hk₂, hk⟩ := h
    have hk : Nat.ModEq r k₁ k₂ := hk
    obtain ⟨hc₁, hcs₂⟩ := Nat.coprime_mul_iff_right.mp hc
    have hcr := (Nat.coprime_mul_iff_right.mp hc₁).1
    have hc₂ : Nat.Coprime c (r * s₂) := Nat.coprime_mul_iff_right.mpr ⟨hcr, hcs₂⟩
    have h10 := od_f10_error (N := N) hr hs₁ hs₂ hrs₂ hs₁s₂ hc₁ hk₁ hk₂ hk
    have h00 := od_f00_error (N := N) hr hs₁ hs₂ hrs₁ hrs₂ hs₁s₂ hcr hk₁ hk₂ hk
    have hswap : f10Fiber N r s₂ s₁ c k₂ k₁ = f01Fiber N r s₁ s₂ c k₁ k₂ := by
      ext m
      simp only [f10Fiber, f01Fiber, mem_filter, Nat.coprime_mul_iff_right]
      tauto
    have h01 := od_f10_error (N := N) hr hs₂ hs₁ hrs₁ hs₁s₂.symm hc₂ hk₂ hk₁ hk.symm
    rw [hswap, mul_right_comm r s₂ s₁] at h01
    rw [abs_le] at h2 h10 h01 h00 ⊢
    unfold sawRem
    exact ⟨by linarith only [h2.1, h10.2, h01.2, h00.1],
      by linarith only [h2.2, h10.1, h01.1, h00.2]⟩
  · rw [od_sawRem_zero hc h, abs_zero]
    norm_num

private theorem od_extend_filter {X m : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (Icc 1 (X / m)).filter P = (Icc 1 X).filter (fun k => k ≤ X / m ∧ P k) := by
  ext k
  simp only [mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨hlo, hhi⟩, hp⟩ => ⟨⟨hlo, hhi.trans (Nat.div_le_self X m)⟩, hhi, hp⟩,
    fun ⟨⟨hlo, _⟩, hhi, hp⟩ => ⟨⟨hlo, hhi⟩, hp⟩⟩

private theorem od_sum_pair (X M : ℕ) (β : ℕ → ℝ) (H : ℕ → Prop) (P Q : ℕ → ℕ → Prop)
    [DecidablePred H] [∀ m, DecidablePred (P m)] [∀ m, DecidablePred (Q m)] :
    (∑ m ∈ (Icc 1 M).filter H,
      (∑ k ∈ (Icc 1 (X / m)).filter (P m), β k) *
        (∑ k ∈ (Icc 1 (X / m)).filter (Q m), β k)) =
      ∑ k₁ ∈ Icc 1 X, ∑ k₂ ∈ Icc 1 X, β k₁ * β k₂ *
        (((Icc 1 (min M (min (X / k₁) (X / k₂)))).filter
          (fun m => H m ∧ P m k₁ ∧ Q m k₂)).card : ℝ) := by
  let T := (Icc 1 M).filter H
  let K := Icc 1 X
  calc
    _ = ∑ m ∈ T, ∑ k₁ ∈ K, ∑ k₂ ∈ K,
          if (k₁ ≤ X / m ∧ P m k₁) ∧ (k₂ ≤ X / m ∧ Q m k₂) then β k₁ * β k₂ else 0 := by
      apply sum_congr rfl
      intro m _
      rw [od_extend_filter (P m), od_extend_filter (Q m), sum_mul_sum]
      simp only [sum_filter]
      refine sum_congr rfl fun k₁ _ => ?_
      by_cases h₁ : k₁ ≤ X / m ∧ P m k₁
      · rw [ite_eq_left h₁]
        exact sum_congr rfl fun k₂ _ => by simp [h₁]
      · rw [ite_eq_right h₁]
        symm
        exact sum_eq_zero fun k₂ _ => by simp [h₁]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k₁ hk₁ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k₂ hk₂ => ?_
      have hT : T.filter (fun m => (k₁ ≤ X / m ∧ P m k₁) ∧ (k₂ ≤ X / m ∧ Q m k₂)) =
          (Icc 1 (min M (min (X / k₁) (X / k₂)))).filter (fun m => H m ∧ P m k₁ ∧ Q m k₂) := by
        ext m
        simp only [T, mem_filter, mem_Icc, le_min_iff]
        have hk₁pos : 0 < k₁ := (mem_Icc.mp hk₁).1
        have hk₂pos : 0 < k₂ := (mem_Icc.mp hk₂).1
        by_cases hm : 1 ≤ m
        · have hmpos : 0 < m := hm
          have hdiv (k : ℕ) (hk : 0 < k) : k ≤ X / m ↔ m ≤ X / k := by
            rw [Nat.le_div_iff_mul_le hmpos, Nat.le_div_iff_mul_le hk, mul_comm k m]
          simp only [hdiv k₁ hk₁pos, hdiv k₂ hk₂pos]
          tauto
        · simp [hm]
      rw [← sum_filter, hT, sum_const, nsmul_eq_mul, mul_comm _ (β k₁ * β k₂)]

private theorem od_pairKernel_all (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ) :
    pairKernel X M β r s₁ s₂ c =
      ∑ k₁ ∈ Icc 1 X, ∑ k₂ ∈ Icc 1 X,
        β k₁ * β k₂ * sawRem (min M (min (X / k₁) (X / k₂))) r s₁ s₂ c k₁ k₂ := by
  have hprod (m : ℕ) : sFiber X β r s₁ c m * sFiber X β r s₂ c m =
      pTerm X β r s₁ c m * pTerm X β r s₂ c m -
      pTerm X β r s₁ c m * qTerm X β r s₂ c m / (Nat.totient s₂ : ℝ) -
      qTerm X β r s₁ c m * pTerm X β r s₂ c m / (Nat.totient s₁ : ℝ) +
      qTerm X β r s₁ c m * qTerm X β r s₂ c m /
        ((Nat.totient s₁ : ℝ) * (Nat.totient s₂ : ℝ)) := by
    unfold sFiber
    ring
  simp only [pairKernel, hprod, sum_add_distrib, sum_sub_distrib, ← sum_div,
    pTerm, qTerm, od_sum_pair]
  simp only [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k₁ _ => sum_congr rfl fun k₂ _ => ?_
  unfold sawRem w2Fiber f10Fiber f01Fiber f00Fiber
  simp only [and_assoc]
  ring

theorem pairKernel_offdiag_cancellation
    (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ)
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs₁ : Nat.Coprime r s₁) (hrs₂ : Nat.Coprime r s₂) (hs₁s₂ : Nat.Coprime s₁ s₂)
    (hc : Nat.Coprime c (r * s₁ * s₂)) :
    pairKernel X M β r s₁ s₂ c =
      ∑ k₁ ∈ (Finset.Icc 1 X).filter (fun k₁ => Nat.Coprime k₁ (r * s₁)),
        ∑ k₂ ∈ (Finset.Icc 1 X).filter (fun k₂ => Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r),
          β k₁ * β k₂ * sawRem (min M (min (X / k₁) (X / k₂))) r s₁ s₂ c k₁ k₂ ∧
    (∀ N₀ k₁ k₂ : ℕ, |sawRem N₀ r s₁ s₂ c k₁ k₂| ≤ 4) ∧
    |pairKernel X M β r s₁ s₂ c| ≤ offDiagBound X β r s₁ s₂ := by
  let K₁ := (Icc 1 X).filter (fun k₁ => Nat.Coprime k₁ (r * s₁))
  let K₂ (k₁ : ℕ) := (Icc 1 X).filter (fun k₂ => Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r)
  let E (k₁ k₂ : ℕ) := sawRem (min M (min (X / k₁) (X / k₂))) r s₁ s₂ c k₁ k₂
  have hEq : pairKernel X M β r s₁ s₂ c = ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂ k₁, β k₁ * β k₂ * E k₁ k₂ := by
    rw [od_pairKernel_all]
    calc
      _ = ∑ k₁ ∈ K₁, ∑ k₂ ∈ Icc 1 X, β k₁ * β k₂ * E k₁ k₂ := by
        symm
        refine sum_subset (filter_subset _ _) fun k₁ hk₁ hnot => sum_eq_zero fun k₂ _ => ?_
        have hbad : ¬ (Nat.Coprime k₁ (r * s₁) ∧ Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r) :=
          fun h => hnot (mem_filter.mpr ⟨hk₁, h.1⟩)
        simp only [E, od_sawRem_zero hc hbad, mul_zero]
      _ = _ := by
        refine sum_congr rfl fun k₁ _ => ?_
        symm
        refine sum_subset (filter_subset _ _) fun k₂ hk₂ hnot => ?_
        have hbad : ¬ (Nat.Coprime k₁ (r * s₁) ∧ Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r) :=
          fun h => hnot (mem_filter.mpr ⟨hk₂, h.2⟩)
        simp only [E, od_sawRem_zero hc hbad, mul_zero]
  have hAbs (N₀ k₁ k₂ : ℕ) : |sawRem N₀ r s₁ s₂ c k₁ k₂| ≤ 4 :=
    od_sawRem_abs hr hs₁ hs₂ hrs₁ hrs₂ hs₁s₂ hc
  refine ⟨hEq, hAbs, ?_⟩
  rw [hEq]
  change _ ≤ 4 * ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂ k₁, |β k₁| * |β k₂|
  simp only [mul_sum]
  calc
    _ ≤ ∑ k₁ ∈ K₁, |∑ k₂ ∈ K₂ k₁, β k₁ * β k₂ * E k₁ k₂| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine sum_le_sum fun k₁ _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k₂ _ => ?_)
      rw [abs_mul, abs_mul, mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hAbs _ _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end
end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section
open Finset

private theorem mb_energy_le (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) (hlam : ∀ r s, |lam r s| = 1)
    (hvalid : ∀ r ∈ R, ∀ s ∈ S r, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ Nat.Coprime c (r * s)) :
    dispEnergy X M R S lam β c ≤ offDiagTotal X R S β + diagNonCopEnergy X M R S β c := by
  have henergy : dispEnergy X M R S lam β c =
      ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ S r,
        lam r s₁ * lam r s₂ * pairKernel X M β r s₁ s₂ c := by
    simp only [dispEnergy, pow_two, we_sum_pair, pairKernel]
  have hkernel (r s₁ s₂ : ℕ) : lam r s₁ * lam r s₂ * pairKernel X M β r s₁ s₂ c ≤
      |pairKernel X M β r s₁ s₂ c| := by
    simpa only [abs_mul, hlam, one_mul] using
      le_abs_self (lam r s₁ * lam r s₂ * pairKernel X M β r s₁ s₂ c)
  rw [henergy]
  simp only [offDiagTotal, diagNonCopEnergy, ← sum_add_distrib]
  refine sum_le_sum fun r hr => sum_le_sum fun s₁ hs₁ => ?_
  rw [← sum_filter_add_sum_filter_not (S r) (fun s₂ => Nat.Coprime s₁ s₂)]
  apply add_le_add
  · refine sum_le_sum fun s₂ hs₂ => (hkernel r s₁ s₂).trans ?_
    obtain ⟨hs₂, hs₁s₂⟩ := mem_filter.mp hs₂
    obtain ⟨hrpos, hs₁pos, hrs₁, hc₁⟩ := hvalid r hr s₁ hs₁
    obtain ⟨_, hs₂pos, hrs₂, hc₂⟩ := hvalid r hr s₂ hs₂
    have hc : Nat.Coprime c (r * s₁ * s₂) :=
      Nat.coprime_mul_iff_right.mpr ⟨hc₁, (Nat.coprime_mul_iff_right.mp hc₂).2⟩
    exact (pairKernel_offdiag_cancellation X M β r s₁ s₂ c
      hrpos hs₁pos hs₂pos hrs₁ hrs₂ hs₁s₂ hc).2.2
  · exact sum_le_sum fun s₂ _ => hkernel r s₁ s₂

theorem l1_fixed_class_dispersion_master_bound
    (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (α β : ℕ → ℝ) (c : ℕ)
    (hvalid : ∀ r ∈ R, ∀ s ∈ S r, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ Nat.Coprime c (r * s)) :
    (∑ r ∈ R, ∑ s ∈ S r, |progSum X M α β (r * s) c - copMean X M α β (r * s)|) ≤
      Real.sqrt (((R.card : ℝ) * ∑ m ∈ Finset.Icc 1 M, α m ^ 2) *
        (offDiagTotal X R S β + diagNonCopEnergy X M R S β c)) +
      ∑ r ∈ R, ∑ s ∈ S r, |rBase X M α β r s c| := by
  let lam (r s : ℕ) : ℝ := if 0 ≤ sDisp X M α β r s c then 1 else -1
  have hlam (r s : ℕ) : |lam r s| = 1 := by
    by_cases h : 0 ≤ sDisp X M α β r s c <;> simp [lam, h]
  have hsign (r s : ℕ) : lam r s * sDisp X M α β r s c = |sDisp X M α β r s c| := by
    by_cases h : 0 ≤ sDisp X M α β r s c
    · simp [lam, h, abs_of_nonneg h]
    · simp [lam, h, abs_of_neg (lt_of_not_ge h)]
  have hcs := sDispersion_sq_le_dispersionEnergy X M R S lam α β c
  simp only [hsign] at hcs
  have hweight : 0 ≤ (R.card : ℝ) * ∑ m ∈ Icc 1 M, α m ^ 2 := by positivity
  have hsqrt : (∑ r ∈ R, ∑ s ∈ S r, |sDisp X M α β r s c|) ≤
      Real.sqrt (((R.card : ℝ) * ∑ m ∈ Icc 1 M, α m ^ 2) *
        (offDiagTotal X R S β + diagNonCopEnergy X M R S β c)) :=
    Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left
      (mb_energy_le X M R S lam β c hlam hvalid) hweight))
  calc
    _ ≤ ∑ r ∈ R, ∑ s ∈ S r, (|sDisp X M α β r s c| + |rBase X M α β r s c|) := by
      refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
      obtain ⟨hrpos, hspos, hrs, hc⟩ := hvalid r hr s hs
      rw [factorable_progression_telescope X M α β r s c hrpos hspos hrs hc]
      exact abs_add_le _ _
    _ ≤ _ := by
      simp only [sum_add_distrib]
      exact add_le_add hsqrt le_rfl

end
end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section
open Finset

private theorem rb_moebius_indicator (n s : ℕ) (hs : 0 < s) :
    (∑ d ∈ s.divisors.filter (fun d => d ∣ n), (ArithmeticFunction.moebius d : ℝ)) =
      if Nat.Coprime n s then 1 else 0 := by
  have hg : (n.gcd s).divisors = s.divisors.filter (fun d => d ∣ n) := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hs.ne',
      (Nat.gcd_pos_of_pos_right n hs).ne', and_comm]
  have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta (n.gcd s)
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply, hg] at h
  by_cases hc : Nat.Coprime n s
  · rw [ite_eq_left hc.gcd_eq_one] at h
    rw [ite_eq_left hc]
    exact_mod_cast h
  · rw [ite_eq_right hc] at h ⊢
    exact_mod_cast h

private theorem rb_swap_sieve (X M s : ℕ) (α β : ℕ → ℝ) (P : ℕ → Prop)
    [DecidablePred P] (hs : 0 < s) :
    (∑ m ∈ Icc 1 M, ∑ k ∈ (Icc 1 (X / m)).filter
      (fun k => Nat.Coprime (m * k) s ∧ P (m * k)), α m * β k) =
      ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ Icc 1 M, ∑ k ∈ (Icc 1 (X / m)).filter
          (fun k => d ∣ m * k ∧ P (m * k)), α m * β k := by
  simp only [mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases hp : P (m * k)
  · simp only [hp, and_true, mul_ite, mul_zero, ← sum_filter, ← sum_mul]
    rw [rb_moebius_indicator _ _ hs]
    split_ifs <;> simp
  · simp [hp]

private theorem rb_uncouple (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ) (hs : 0 < s) :
    rBase X M α β r s c =
      (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ) *
        rDivDiscrepancy X M α β r d c) / (s.totient : ℝ) := by
  unfold rBase rDivDiscrepancy
  simp only [Nat.coprime_mul_iff_right]
  have hfilter (m : ℕ) :
      (Icc 1 (X / m)).filter (fun k => (m * k).Coprime r ∧ (m * k).Coprime s) =
      (Icc 1 (X / m)).filter (fun k => (m * k).Coprime s ∧ (m * k).Coprime r) := by
    simp only [and_comm]
  simp_rw [hfilter]
  rw [rb_swap_sieve X M s α β (fun n => n % r = c % r) hs,
    rb_swap_sieve X M s α β (fun n => n.Coprime r) hs]
  simp only [mul_sub, mul_div_assoc, sum_sub_distrib, sum_div]

private theorem rb_card_divisors_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have heq : (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) = (a * b).divisors := by
    ext d
    constructor
    · rintro hd
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      exact Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hx).1 (Nat.mem_divisors.mp hy).1, mul_ne_zero ha hb⟩
    · intro hd
      obtain ⟨x, y, hx, hy, hxy⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
      exact mem_image.mpr ⟨(x, y),
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx, ha⟩, Nat.mem_divisors.mpr ⟨hy, hb⟩⟩, hxy.symm⟩
  rw [← heq, ← card_product]
  exact card_image_le

private theorem rb_sum_products (Y : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 Y, ∑ p ∈ n.divisorsAntidiagonal, f p.1 * f p.2) ≤
      (∑ n ∈ Icc 1 Y, f n) ^ 2 := by
  let T := Icc 1 Y
  let g (p : ℕ × ℕ) := p.1 * p.2
  have hfilter (n : ℕ) (hn : n ∈ T) :
      (T ×ˢ T).filter (fun p => g p = n) = n.divisorsAntidiagonal := by
    obtain ⟨hn₁, hnY⟩ := mem_Icc.mp hn
    ext p
    simp only [mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal, g, T]
    constructor
    · exact fun h => ⟨h.2, by omega⟩
    · rintro ⟨h, _⟩
      have hp₁ : p.1 ∣ n := ⟨p.2, h.symm⟩
      have hp₂ : p.2 ∣ n := ⟨p.1, h.symm.trans (mul_comm _ _)⟩
      have hnpos : 0 < n := hn₁
      refine ⟨⟨⟨?_, (Nat.le_of_dvd hnpos hp₁).trans hnY⟩,
        ⟨?_, (Nat.le_of_dvd hnpos hp₂).trans hnY⟩⟩, h⟩
      · exact Nat.pos_of_ne_zero (left_ne_zero_of_mul (h.symm ▸ (show n ≠ 0 by omega)))
      · exact Nat.pos_of_ne_zero (right_ne_zero_of_mul (h.symm ▸ (show n ≠ 0 by omega)))
  calc
    _ = ∑ n ∈ T, ∑ p ∈ (T ×ˢ T).filter (fun p => g p = n), f p.1 * f p.2 :=
      sum_congr rfl fun n hn => by rw [hfilter n hn]
    _ = ∑ p ∈ (T ×ˢ T).filter (fun p => g p ∈ T), f p.1 * f p.2 :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ ∑ p ∈ T ×ˢ T, f p.1 * f p.2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => mul_nonneg (hf _) (hf _)
    _ = _ := by rw [pow_two, sum_product, ← sum_mul_sum]

private theorem rb_anti_card (s : ℕ) : s.divisorsAntidiagonal.card = s.divisors.card := by
  rw [← Nat.map_div_right_divisors, card_map]

private theorem rb_divisor_totient_point (s : ℕ) (hs : 0 < s) :
    (s.divisors.card : ℝ) / (s.totient : ℝ) ≤
      ∑ p ∈ s.divisorsAntidiagonal, (p.1.divisors.card : ℝ) / (p.1 : ℝ) * ((p.2.divisors.card : ℝ) / (p.2 : ℝ)) := by
  let f (n : ℕ) := (n.divisors.card : ℝ) / (n : ℝ)
  have hφ := Nat.totient_pos.mpr hs
  have hsφ : (s : ℝ) ≤ (s.divisors.card : ℝ) * (s.totient : ℝ) := by
    exact_mod_cast (calc
      s = ∑ d ∈ s.divisors, d.totient := (Nat.sum_totient s).symm
      _ ≤ ∑ _d ∈ s.divisors, s.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
      _ = s.divisors.card * s.totient := by simp)
  have hrec : 1 / (s.totient : ℝ) ≤ f s := by
    dsimp [f]
    exact (div_le_div_iff₀ (by exact_mod_cast hφ) (by exact_mod_cast hs)).mpr
      (by simpa only [one_mul] using hsφ)
  calc
    _ ≤ (s.divisors.card : ℝ) * f s := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrec (by positivity : 0 ≤ (s.divisors.card : ℝ))
    _ = ∑ _p ∈ s.divisorsAntidiagonal, f s := by simp [nsmul_eq_mul, rb_anti_card]
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp₁, hp₂⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hprod' : (p.1 : ℝ) * (p.2 : ℝ) = (s : ℝ) := by exact_mod_cast hprod
      have hcard := rb_card_divisors_mul _ _ hp₁ hp₂
      rw [hprod] at hcard
      dsimp [f]
      rw [div_mul_div_comm, hprod']
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem rb_expand_divisor_ratio (s : ℕ) : (s.divisors.card : ℝ) / (s : ℝ) =
    ∑ p ∈ s.divisorsAntidiagonal, (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹ := by
  calc
    _ = ∑ _p ∈ s.divisorsAntidiagonal, (s : ℝ)⁻¹ := by
      rw [sum_const, nsmul_eq_mul, rb_anti_card, div_eq_mul_inv]
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      have hprod : (p.1 : ℝ) * (p.2 : ℝ) = (s : ℝ) := by
        exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [← mul_inv, hprod]

private theorem rb_divisor_totient_bound (Y : ℕ) :
    (∑ s ∈ Icc 1 Y, (s.divisors.card : ℝ) / (s.totient : ℝ)) ≤
      (1 + Real.log (Y : ℝ)) ^ 4 := by
  let f (n : ℕ) := (n.divisors.card : ℝ) / (n : ℝ)
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hH : (∑ n ∈ Icc 1 Y, (n : ℝ)⁻¹) ≤ 1 + Real.log (Y : ℝ) := by
    have h := harmonic_le_one_add_log Y
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simpa only [Rat.cast_inv, Rat.cast_natCast] using h
  have hH₀ : 0 ≤ ∑ n ∈ Icc 1 Y, (n : ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  have hf₀ : 0 ≤ ∑ n ∈ Icc 1 Y, f n := sum_nonneg fun n _ => hf n
  have hsum : (∑ n ∈ Icc 1 Y, f n) ≤ (1 + Real.log (Y : ℝ)) ^ 2 := calc
    _ = ∑ n ∈ Icc 1 Y, ∑ p ∈ n.divisorsAntidiagonal, (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹ :=
      sum_congr rfl fun n _ => rb_expand_divisor_ratio n
    _ ≤ (∑ n ∈ Icc 1 Y, (n : ℝ)⁻¹) ^ 2 :=
      rb_sum_products Y (fun n => (n : ℝ)⁻¹) fun _ => by positivity
    _ ≤ _ := pow_le_pow_left₀ hH₀ hH 2
  calc
    _ ≤ ∑ s ∈ Icc 1 Y, ∑ p ∈ s.divisorsAntidiagonal, f p.1 * f p.2 :=
      sum_le_sum fun s hs => rb_divisor_totient_point s (mem_Icc.mp hs).1
    _ ≤ (∑ s ∈ Icc 1 Y, f s) ^ 2 := rb_sum_products Y f hf
    _ ≤ ((1 + Real.log (Y : ℝ)) ^ 2) ^ 2 := pow_le_pow_left₀ hf₀ hsum 2
    _ = _ := (pow_mul _ 2 2).symm

private theorem rb_transfer (X M Y : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (α β : ℕ → ℝ) (B : ℕ → ℝ) (c : ℕ)
    (hB : ∀ r ∈ R, 0 ≤ B r ∧ S r ⊆ Icc 1 Y ∧
      ∀ s ∈ S r, ∀ d ∈ s.divisors, |rDivDiscrepancy X M α β r d c| ≤ B r) :
    (∑ r ∈ R, ∑ s ∈ S r, |rBase X M α β r s c|) ≤
      (1 + Real.log (Y : ℝ)) ^ 4 * ∑ r ∈ R, B r := by
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hBr, hS, hdisc⟩ := hB r hr
  have hpoint (s : ℕ) (hs : s ∈ S r) :
      |rBase X M α β r s c| ≤ ((s.divisors.card : ℝ) / (s.totient : ℝ)) * B r := by
    have hpos : 0 < s := (mem_Icc.mp (hS hs)).1
    rw [rb_uncouple X M α β r s c hpos, abs_div,
      abs_of_nonneg (Nat.cast_nonneg s.totient : (0 : ℝ) ≤ _), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ d ∈ s.divisors, |(ArithmeticFunction.moebius d : ℝ) * rDivDiscrepancy X M α β r d c| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ s.divisors, B r := by
        refine sum_le_sum fun d hd => ?_
        have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans
          (by simpa only [one_mul] using hdisc s hs d hd)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ∑ s ∈ S r, (s.divisors.card : ℝ) / (s.totient : ℝ) * B r := sum_le_sum hpoint
    _ ≤ ∑ s ∈ Icc 1 Y, (s.divisors.card : ℝ) / (s.totient : ℝ) * B r :=
      sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (rb_divisor_totient_bound Y) hBr

theorem rBase_moebius_uncoupling_and_transfer :
    (∀ (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ), 0 < s →
      rBase X M α β r s c =
        (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ) *
          rDivDiscrepancy X M α β r d c) / (Nat.totient s : ℝ)) ∧
    (∀ Y : ℕ,
      (∑ s ∈ Finset.Icc 1 Y, (s.divisors.card : ℝ) / (Nat.totient s : ℝ)) ≤
        (1 + Real.log (Y : ℝ)) ^ 4) ∧
    (∀ (X M Y : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (α β : ℕ → ℝ) (B : ℕ → ℝ) (c : ℕ),
      (∀ r ∈ R, 0 ≤ B r ∧ S r ⊆ Finset.Icc 1 Y ∧
        ∀ s ∈ S r, ∀ d ∈ s.divisors, |rDivDiscrepancy X M α β r d c| ≤ B r) →
      (∑ r ∈ R, ∑ s ∈ S r, |rBase X M α β r s c|) ≤
        (1 + Real.log (Y : ℝ)) ^ 4 * ∑ r ∈ R, B r) :=
  ⟨rb_uncouple, rb_divisor_totient_bound, rb_transfer⟩

end
end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section
open Finset

private theorem dg_totient_lcm_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a.lcm b).totient ≤ a.totient * b.totient := by
  let U (q : ℕ) := (range q).filter (fun m => q.Coprime m)
  have hU (q : ℕ) : q.totient = (U q).card := Nat.totient_eq_card_coprime q
  rw [hU, hU a, hU b, ← card_product]
  refine card_le_card_of_injOn (fun m => (m % a, m % b)) ?_ ?_
  · intro m hm
    have hcop : (a.lcm b).Coprime m := (mem_filter.mp hm).2
    have hunit (q : ℕ) (hq : 0 < q) (hd : q ∣ a.lcm b) : m % q ∈ U q :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
        (show (m % q).Coprime q from
          (Nat.mod_modEq m q).gcd_eq.trans (hcop.symm.coprime_dvd_right hd)).symm⟩
    exact mem_product.mpr ⟨hunit a ha (Nat.dvd_lcm_left _ _), hunit b hb (Nat.dvd_lcm_right _ _)⟩
  · intro m hm n hn h
    have hlcm : Nat.ModEq (a.lcm b) m n := Nat.modEq_and_modEq_iff_modEq_lcm.mp
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    exact hlcm.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hm).1) (mem_range.mp (mem_filter.mp hn).1)

private theorem dg_w2_upper {N r s₁ s₂ c k₁ k₂ : ℕ}
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hk₁ : Nat.Coprime k₁ (r * s₁)) (hk₂ : Nat.Coprime k₂ (r * s₂)) :
    ((w2Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) ≤ (N : ℝ) / ((r * s₁.lcm s₂ : ℕ) : ℝ) + 1 := by
  let F := w2Fiber N r s₁ s₂ c k₁ k₂
  let L := r * s₁.lcm s₂
  have hL : 0 < L := mul_pos hr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hs₁.ne' hs₂.ne'))
  by_cases hF : F.Nonempty
  · obtain ⟨b, hb⟩ := hF
    obtain ⟨_, _, hb₁, hb₂⟩ := mem_filter.mp hb
    have hsub : F ⊆ (Icc 1 N).filter (fun m => m % L = b % L) := by
      intro m hm
      obtain ⟨hm, _, hm₁, hm₂⟩ := mem_filter.mp hm
      have h₁ : Nat.ModEq (r * s₁) m b := Nat.ModEq.cancel_right_of_coprime hk₁.symm (hm₁.trans hb₁.symm)
      have h₂ : Nat.ModEq (r * s₂) m b := Nat.ModEq.cancel_right_of_coprime hk₂.symm (hm₂.trans hb₂.symm)
      have hmod := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨h₁, h₂⟩
      rw [Nat.lcm_mul_left] at hmod
      exact mem_filter.mpr ⟨hm, hmod⟩
    have hcard := (abs_le.mp (crt_count_residue N hL (Nat.mod_lt b hL))).2
    have hle : (F.card : ℝ) ≤ (((Icc 1 N).filter (fun m => m % L = b % L)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    change (F.card : ℝ) ≤ (N : ℝ) / (L : ℝ) + 1
    linarith only [hle, hcard]
  · change (F.card : ℝ) ≤ (N : ℝ) / (L : ℝ) + 1
    rw [not_nonempty_iff_eq_empty.mp hF, card_empty, Nat.cast_zero]
    positivity

private theorem dg_f10_upper {N r s₁ s₂ c k₁ k₂ : ℕ}
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hk₁ : Nat.Coprime k₁ (r * s₁)) :
    ((f10Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) / (s₂.totient : ℝ) ≤
      (N : ℝ) / ((r * s₁ * s₂.totient : ℕ) : ℝ) + 1 := by
  have hq := mul_pos hr hs₁
  obtain ⟨a, ha, hclass⟩ := od_mul_class hq hk₁ (c := c)
  have hsub : f10Fiber N r s₁ s₂ c k₁ k₂ ⊆ (Icc 1 N).filter (fun m => m % (r * s₁) = a) := by
    intro m hm
    obtain ⟨hm, _, h₁, _, _⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm, (hclass m).mpr h₁⟩
  have hcard := (abs_le.mp (crt_count_residue N hq ha)).2
  have hbound : ((f10Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) ≤ (N : ℝ) / ((r * s₁ : ℕ) : ℝ) + 1 := by
    have hle : ((f10Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) ≤
        (((Icc 1 N).filter (fun m => m % (r * s₁) = a)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    linarith only [hle, hcard]
  have hφ : (1 : ℝ) ≤ (s₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hs₂
  have hrec : (1 : ℝ) / (s₂.totient : ℝ) ≤ 1 := (div_le_one (by linarith only [hφ])).mpr hφ
  calc
    _ ≤ ((N : ℝ) / ((r * s₁ : ℕ) : ℝ) + 1) / (s₂.totient : ℝ) :=
      div_le_div_of_nonneg_right hbound (by positivity)
    _ ≤ _ := by
      rw [add_div, div_div, ← Nat.cast_mul]
      exact add_le_add_right hrec _

private theorem dg_f00_upper {N r s₁ s₂ c k₁ k₂ : ℕ}
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hrs₁ : Nat.Coprime r s₁)
    (hrs₂ : Nat.Coprime r s₂) (hc : Nat.Coprime c r)
    (hk₁ : Nat.Coprime k₁ (r * s₁)) (hk₂ : Nat.Coprime k₂ (r * s₂)) (hk : Nat.ModEq r k₁ k₂) :
    ((f00Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) / ((s₁.totient : ℝ) * (s₂.totient : ℝ)) ≤
      (N : ℝ) / ((r * s₁.lcm s₂ : ℕ) : ℝ) + 1 := by
  let u := s₁.lcm s₂
  have hu : 0 < u := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hs₁.ne' hs₂.ne')
  have hru : r.Coprime u := (hrs₁.mul_right hrs₂).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  obtain ⟨hk₁r, hk₁s⟩ := Nat.coprime_mul_iff_right.mp hk₁
  obtain ⟨a, ha, hclass⟩ := od_mul_class hr hk₁r (c := c)
  have hFiber : f00Fiber N r s₁ s₂ c k₁ k₂ =
      (Icc 1 N).filter (fun m => m % r = a ∧ Nat.Coprime m u) := by
    ext m
    simp only [f00Fiber, mem_filter, Nat.coprime_mul_iff_right]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨⟨⟨_, hms₁⟩, hms₂⟩, _, h₁, _, _⟩
      exact ⟨(hclass m).mpr h₁,
        (hms₁.mul_right hms₂).coprime_dvd_right (Nat.lcm_dvd_mul _ _)⟩
    · rintro ⟨hm, hmu⟩
      have h₁ := (hclass m).mp hm
      have hmr := (Nat.coprime_mul_iff_left.mp (h₁.gcd_eq.trans hc)).1
      exact ⟨⟨⟨hmr, hmu.coprime_dvd_right (Nat.dvd_lcm_left _ _)⟩,
        hmu.coprime_dvd_right (Nat.dvd_lcm_right _ _)⟩, hk₁s, h₁,
        (Nat.coprime_mul_iff_right.mp hk₂).2, (hk.mul_left m).symm.trans h₁⟩
  have hφ : (0 : ℝ) < (u.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hu
  have hle : (u.totient : ℝ) ≤ (s₁.totient : ℝ) * (s₂.totient : ℝ) := by
    exact_mod_cast dg_totient_lcm_le s₁ s₂ hs₁ hs₂
  rw [hFiber]
  refine (div_le_div_of_nonneg_left (by positivity) hφ hle).trans ?_
  have h := (abs_le.mp (od_lifted_totient_avg N r u a hr hu hru ha)).2
  change _ ≤ (N : ℝ) / ((r * u : ℕ) : ℝ) + 1
  linarith only [h]

private theorem dg_sawRem_bound {N r s₁ s₂ c k₁ k₂ : ℕ}
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hrs₁ : Nat.Coprime r s₁)
    (hrs₂ : Nat.Coprime r s₂) (hc : Nat.Coprime c (r * s₁ * s₂)) :
    |sawRem N r s₁ s₂ c k₁ k₂| ≤ genPairEnv N r s₁ s₂ := by
  by_cases h : Nat.Coprime k₁ (r * s₁) ∧ Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r
  · obtain ⟨hk₁, hk₂, hk⟩ := h
    have hcr := ((Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hc).1)).1
    have h2 := dg_w2_upper (N := N) (c := c) hr hs₁ hs₂ hk₁ hk₂
    have h10 := dg_f10_upper (N := N) (c := c) (k₂ := k₂) hr hs₁ hs₂ hk₁
    have h01 := dg_f10_upper (N := N) (c := c) (k₂ := k₁) hr hs₂ hs₁ hk₂
    have hswap : f10Fiber N r s₂ s₁ c k₂ k₁ = f01Fiber N r s₁ s₂ c k₁ k₂ := by
      ext m
      simp only [f10Fiber, f01Fiber, mem_filter, Nat.coprime_mul_iff_right]
      tauto
    rw [hswap] at h01
    have h00 := dg_f00_upper (N := N) hr hs₁ hs₂ hrs₁ hrs₂ hcr hk₁ hk₂ hk
    have h2n : 0 ≤ ((w2Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) := by positivity
    have h10n : 0 ≤ ((f10Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) / (s₂.totient : ℝ) := by positivity
    have h01n : 0 ≤ ((f01Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) / (s₁.totient : ℝ) := by positivity
    have h00n : 0 ≤ ((f00Fiber N r s₁ s₂ c k₁ k₂).card : ℝ) /
        ((s₁.totient : ℝ) * (s₂.totient : ℝ)) := by positivity
    rw [abs_le]
    unfold sawRem genPairEnv
    rw [mul_div_assoc]
    constructor
    · linarith only [h10, h01, h2n, h00n, (by positivity : 0 ≤ (N : ℝ) / ((r * s₁.lcm s₂ : ℕ) : ℝ))]
    · linarith only [h2, h10n, h01n, h00, (by positivity : 0 ≤ (N : ℝ) / ((r * s₁ * s₂.totient : ℕ) : ℝ)),
        (by positivity : 0 ≤ (N : ℝ) / ((r * s₂ * s₁.totient : ℕ) : ℝ))]
  · rw [od_sawRem_zero hc h, abs_zero]
    unfold genPairEnv
    positivity

private theorem dg_kernel_bound (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ)
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs₁ : Nat.Coprime r s₁) (hrs₂ : Nat.Coprime r s₂) (hc : Nat.Coprime c (r * s₁ * s₂)) :
    |pairKernel X M β r s₁ s₂ c| ≤ genKernelBound X M β r s₁ s₂ := by
  rw [od_pairKernel_all]
  unfold genKernelBound
  calc
    _ ≤ ∑ k₁ ∈ Icc 1 X, ∑ k₂ ∈ Icc 1 X,
        |β k₁ * β k₂ * sawRem (min M (min (X / k₁) (X / k₂))) r s₁ s₂ c k₁ k₂| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      simp only [sum_filter]
      refine sum_le_sum fun k₁ _ => ?_
      by_cases h₁ : Nat.Coprime k₁ (r * s₁)
      · rw [ite_eq_left h₁]
        refine sum_le_sum fun k₂ _ => ?_
        by_cases h₂ : Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r
        · rw [ite_eq_left h₂, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (dg_sawRem_bound hr hs₁ hs₂ hrs₁ hrs₂ hc) (by positivity)
        · simp [h₂, od_sawRem_zero hc (fun h => h₂ h.2)]
      · simp [h₁, od_sawRem_zero hc (fun h => h₁ h.1)]

theorem pairKernel_general_and_diagonal_bound :
    (∀ (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ),
      0 < r → 0 < s₁ → 0 < s₂ →
      Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime c (r * s₁ * s₂) →
      ((∀ N₀ k₁ k₂ : ℕ, |sawRem N₀ r s₁ s₂ c k₁ k₂| ≤ genPairEnv N₀ r s₁ s₂) ∧
       |pairKernel X M β r s₁ s₂ c| ≤ genKernelBound X M β r s₁ s₂)) ∧
    (∀ (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (β : ℕ → ℝ) (c : ℕ),
      (∀ r ∈ R, ∀ s ∈ S r, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ Nat.Coprime c (r * s)) →
      diagNonCopEnergy X M R S β c ≤
        ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ (S r).filter (fun s₂ => ¬ Nat.Coprime s₁ s₂),
          genKernelBound X M β r s₁ s₂) := by
  constructor
  · intro X M β r s₁ s₂ c hr hs₁ hs₂ hrs₁ hrs₂ hc
    exact ⟨fun _ _ _ => dg_sawRem_bound hr hs₁ hs₂ hrs₁ hrs₂ hc,
      dg_kernel_bound X M β r s₁ s₂ c hr hs₁ hs₂ hrs₁ hrs₂ hc⟩
  · intro X M R S β c h
    unfold diagNonCopEnergy
    refine sum_le_sum fun r hr => sum_le_sum fun s₁ hm₁ => sum_le_sum fun s₂ hm₂ => ?_
    obtain ⟨hr₀, hs₁, hrs₁, hc₁⟩ := h r hr s₁ hm₁
    obtain ⟨_, hs₂, hrs₂, hc₂⟩ := h r hr s₂ (mem_filter.mp hm₂).1
    exact dg_kernel_bound X M β r s₁ s₂ c hr₀ hs₁ hs₂ hrs₁ hrs₂
      (Nat.coprime_mul_iff_right.mpr ⟨hc₁, (Nat.coprime_mul_iff_right.mp hc₂).2⟩)

end
end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section
open Finset

private def sf_ind (P : Prop) [Decidable P] : ℂ := if P then 1 else 0

private def sf_centered (s c k b : ℕ) : ℂ :=
  sf_ind ((b * k) % s = c % s) - sf_ind (Nat.Coprime b s) / (s.totient : ℂ)

private def sf_weight (r s₁ s₂ c k₁ k₂ b : ℕ) : ℂ :=
  sf_ind ((b * k₁) % r = c % r) * sf_centered s₁ c k₁ b * sf_centered s₂ c k₂ b

private theorem sf_eMod_char (Q : ℕ) [NeZero Q] (n : ℕ) :
    eMod Q n = ZMod.stdAddChar (n : ZMod Q) := by
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold eMod
  push_cast
  congr 1
  ring

private theorem sf_eMod_modEq {Q a b : ℕ} (hQ : 0 < Q) (h : Nat.ModEq Q a b) :
    eMod Q a = eMod Q b := by
  let : NeZero Q := ⟨hQ.ne'⟩
  rw [sf_eMod_char Q a, sf_eMod_char Q b, (ZMod.natCast_eq_natCast_iff a b Q).mpr h]

private theorem sf_cancel_phase {q u t b : ℕ} (hu : 0 < u) :
    eMod (q * u) (u * t * b) = eMod q (t * b) := by
  unfold eMod
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [Nat.cast_mul]
  congr 2
  by_cases hq : q = 0
  · simp [hq]
  · have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    field_simp

private theorem sf_sum_crt {q u : ℕ} (hq : 0 < q) (hu : 0 < u) (hqu : Nat.Coprime q u)
    (F G : ℕ → ℂ) :
    (∑ b ∈ range (q * u), F (b % q) * G (b % u)) =
      (∑ x ∈ range q, F x) * (∑ y ∈ range u, G y) := by
  rw [sum_mul_sum, ← sum_product (range q) (range u) (fun p => F p.1 * G p.2)]
  refine sum_nbij (fun b => (b % q, b % u))
    (fun b _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt b hq), mem_range.mpr (Nat.mod_lt b hu)⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    have h : Nat.ModEq (q * u) a b := (Nat.modEq_and_modEq_iff_modEq_mul hqu).mp
      ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
    exact h.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    let b : ℕ := Nat.chineseRemainder hqu x y
    refine ⟨b, mem_range.mpr (Nat.chineseRemainder_lt_mul hqu x y hq.ne' hu.ne'), Prod.ext ?_ ?_⟩
    · exact (show b % q = x % q from (Nat.chineseRemainder hqu x y).property.1).trans
        (Nat.mod_eq_of_lt (mem_range.mp hx))
    · exact (show b % u = y % u from (Nat.chineseRemainder hqu x y).property.2).trans
        (Nat.mod_eq_of_lt (mem_range.mp hy))

private theorem sf_sum_ind (T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ m ∈ T, sf_ind (P m)) = ((T.filter P).card : ℂ) := by
  simp only [sf_ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem sf_centered_sum {s c k : ℕ} (hs : 0 < s) (hk : k.Coprime s) :
    (∑ b ∈ range s, sf_centered s c k b) = 0 := by
  obtain ⟨a, ha, hclass⟩ := od_mul_class hs hk (c := c)
  have hsol : (range s).filter (fun b => (b * k) % s = c % s) = {a} := by
    ext b
    simp only [mem_filter, mem_range, mem_singleton]
    change b < s ∧ Nat.ModEq s (b * k) c ↔ b = a
    rw [← hclass b]
    exact ⟨fun h => (Nat.mod_eq_of_lt h.1).symm.trans h.2,
      fun h => h.symm ▸ ⟨ha, Nat.mod_eq_of_lt ha⟩⟩
  have hcop : (range s).filter (fun b => b.Coprime s) = (range s).filter (fun b => s.Coprime b) := by
    ext b
    simp only [mem_filter, Nat.coprime_comm (n := s)]
  have hφ : (s.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs).ne'
  simp only [sf_centered, sum_sub_distrib, ← sum_div, sf_sum_ind, hsol, card_singleton, Nat.cast_one,
    hcop, ← Nat.totient_eq_card_coprime, div_self hφ, sub_self]

private theorem sf_ind_class {q a b k c : ℕ} (h : Nat.ModEq q a b) :
    sf_ind ((a * k) % q = c % q) = sf_ind ((b * k) % q = c % q) := by
  rw [show (a * k) % q = (b * k) % q from h.mul_right k]

private theorem sf_centered_modEq {s c k a b : ℕ} (h : Nat.ModEq s a b) :
    sf_centered s c k a = sf_centered s c k b := by
  unfold sf_centered
  rw [sf_ind_class h]
  have hcop : a.Coprime s ↔ b.Coprime s := by change a.gcd s = 1 ↔ b.gcd s = 1; rw [h.gcd_eq]
  simp only [sf_ind, hcop]

private theorem sf_sum_centered_crt {q u h c k : ℕ}
    (hq : 0 < q) (hu : 0 < u) (hqu : q.Coprime u) (hk : k.Coprime u) (hh : u ∣ h)
    (F : ℕ → ℂ) :
    (∑ b ∈ range (q * u), F (b % q) * sf_centered u c k b * star (eMod (q * u) (h * b))) = 0 := by
  obtain ⟨t, rfl⟩ := hh
  calc
    _ = ∑ b ∈ range (q * u),
        (F (b % q) * star (eMod q (t * (b % q)))) * sf_centered u c k (b % u) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sf_cancel_phase hu, sf_eMod_modEq hq ((Nat.mod_modEq b q).mul_left t),
        sf_centered_modEq (c := c) (k := k) (Nat.mod_modEq b u)]
      ring
    _ = _ := by
      rw [sf_sum_crt hq hu hqu (fun x => F x * star (eMod q (t * x))) (sf_centered u c k),
        sf_centered_sum hu hk, mul_zero]

private theorem sf_vanish (r s₁ s₂ c k₁ k₂ h : ℕ)
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs₁ : r.Coprime s₁) (hrs₂ : r.Coprime s₂) (hss : s₁.Coprime s₂)
    (hk₁ : k₁.Coprime (r * s₁)) (hk₂ : k₂.Coprime (r * s₂))
    (hh : s₁ ∣ h ∨ s₂ ∣ h) : wHat r s₁ s₂ c k₁ k₂ h = 0 := by
  change (∑ b ∈ range (r * s₁ * s₂), sf_weight r s₁ s₂ c k₁ k₂ b *
    star (eMod (r * s₁ * s₂) (h * b))) = 0
  rcases hh with hh | hh
  · rw [mul_right_comm r s₁ s₂]
    refine Eq.trans (sum_congr rfl fun b _ => ?_)
      (sf_sum_centered_crt (c := c) (mul_pos hr hs₂) hs₁ (hrs₁.mul_left hss.symm)
        (Nat.coprime_mul_iff_right.mp hk₁).2 hh
        (fun x => sf_ind ((x * k₁) % r = c % r) * sf_centered s₂ c k₂ x))
    have hb := Nat.mod_modEq b (r * s₂)
    unfold sf_weight
    dsimp
    rw [sf_ind_class (hb.of_dvd (dvd_mul_right r s₂)),
      sf_centered_modEq (c := c) (k := k₂) (hb.of_dvd (dvd_mul_left s₂ r))]
    ring
  · refine Eq.trans (sum_congr rfl fun b _ => ?_)
      (sf_sum_centered_crt (c := c) (mul_pos hr hs₁) hs₂ (hrs₂.mul_left hss)
        (Nat.coprime_mul_iff_right.mp hk₂).2 hh
        (fun x => sf_ind ((x * k₁) % r = c % r) * sf_centered s₁ c k₁ x))
    have hb := Nat.mod_modEq b (r * s₁)
    unfold sf_weight
    dsimp
    rw [sf_ind_class (hb.of_dvd (dvd_mul_right r s₁)),
      sf_centered_modEq (c := c) (k := k₁) (hb.of_dvd (dvd_mul_left s₁ r))]

private theorem sf_char_star (Q : ℕ) [NeZero Q] (x : ZMod Q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm

private theorem sf_orthogonal {Q m b : ℕ} (hQ : 0 < Q) (hb : b < Q) :
    (∑ h ∈ range Q, eMod Q (h * m) * star (eMod Q (h * b))) =
      if m % Q = b then (Q : ℂ) else 0 := by
  let : NeZero Q := ⟨hQ.ne'⟩
  let t : ZMod Q := (m : ZMod Q) - (b : ZMod Q)
  have ht : t = 0 ↔ m % Q = b := by
    rw [show t = 0 ↔ (m : ZMod Q) = (b : ZMod Q) from sub_eq_zero,
      ZMod.natCast_eq_natCast_iff]
    change m % Q = b % Q ↔ _
    rw [Nat.mod_eq_of_lt hb]
  calc
    _ = ∑ x : ZMod Q, ZMod.stdAddChar (t * x) := by
      refine sum_nbij' (fun h : ℕ => (h : ZMod Q)) ZMod.val
        (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt)
        (fun h hh => ZMod.val_natCast_of_lt (mem_range.mp hh))
        (fun x _ => ZMod.natCast_zmod_val x) ?_
      intro h _
      rw [sf_eMod_char Q (h * m), sf_eMod_char Q (h * b), sf_char_star, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      dsimp [t]
      ring
    _ = _ := by
      by_cases hz : t = 0
      · rw [ite_eq_left (ht.mp hz)]
        simp [hz, ZMod.card, nsmul_eq_mul]
      · rw [ite_eq_right (fun hm => hz (ht.mpr hm))]
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q hz)

private theorem sf_invert {Q : ℕ} (hQ : 0 < Q) (W : ℕ → ℂ) (m : ℕ) :
    W (m % Q) = (1 / (Q : ℂ)) *
      ∑ h ∈ range Q, eMod Q (h * m) * ∑ b ∈ range Q, W b * star (eMod Q (h * b)) := by
  have hm : m % Q ∈ range Q := mem_range.mpr (Nat.mod_lt _ hQ)
  have hsum :
      (∑ h ∈ range Q, eMod Q (h * m) * ∑ b ∈ range Q, W b * star (eMod Q (h * b))) =
        W (m % Q) * (Q : ℂ) := calc
    _ = ∑ b ∈ range Q, W b * ∑ h ∈ range Q, eMod Q (h * m) * star (eMod Q (h * b)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      calc
        _ = ∑ b ∈ range Q, if m % Q = b then W b * (Q : ℂ) else 0 := by
          refine sum_congr rfl fun b hb => ?_
          rw [sf_orthogonal hQ (mem_range.mp hb), mul_ite, mul_zero]
        _ = _ := by rw [sum_ite_eq, ite_eq_left hm]
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [hsum]
  field_simp

private theorem sf_ind_and (P Q : Prop) [Decidable P] [Decidable Q] :
    sf_ind (P ∧ Q) = sf_ind P * sf_ind Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [sf_ind, hp, hq]

set_option maxHeartbeats 800000 in
private theorem sf_sum_weight (N r s₁ s₂ c k₁ k₂ : ℕ)
    (hrs₁ : r.Coprime s₁) (hrs₂ : r.Coprime s₂)
    (hc : c.Coprime (r * s₁ * s₂))
    (hk₁ : k₁.Coprime (r * s₁)) (hk₂ : k₂.Coprime (r * s₂)) (hk : Nat.ModEq r k₁ k₂) :
    (∑ m ∈ Icc 1 N, sf_weight r s₁ s₂ c k₁ k₂ m) = (sawRem N r s₁ s₂ c k₁ k₂ : ℂ) := by
  let A (m : ℕ) := Nat.ModEq r (m * k₁) c
  let B (m : ℕ) := Nat.ModEq s₁ (m * k₁) c
  let C (m : ℕ) := Nat.ModEq s₂ (m * k₂) c
  let U (m : ℕ) := m.Coprime s₁
  let V (m : ℕ) := m.Coprime s₂
  let W₂ (m : ℕ) := m.Coprime (r * s₁ * s₂) ∧
    Nat.ModEq (r * s₁) (m * k₁) c ∧ Nat.ModEq (r * s₂) (m * k₂) c
  let F₁₀ (m : ℕ) := m.Coprime (r * s₁ * s₂) ∧
    Nat.ModEq (r * s₁) (m * k₁) c ∧ k₂.Coprime s₂ ∧ Nat.ModEq r (m * k₂) c
  let F₀₁ (m : ℕ) := m.Coprime (r * s₁ * s₂) ∧
    k₁.Coprime s₁ ∧ Nat.ModEq r (m * k₁) c ∧ Nat.ModEq (r * s₂) (m * k₂) c
  let F₀₀ (m : ℕ) := m.Coprime (r * s₁ * s₂) ∧
    k₁.Coprime s₁ ∧ Nat.ModEq r (m * k₁) c ∧ k₂.Coprime s₂ ∧ Nat.ModEq r (m * k₂) c
  classical
  have hcop := Nat.coprime_mul_iff_right.mp hc
  have hcop' := Nat.coprime_mul_iff_right.mp hcop.1
  have hk₁s := (Nat.coprime_mul_iff_right.mp hk₁).2
  have hk₂s := (Nat.coprime_mul_iff_right.mp hk₂).2
  have hpoint (m : ℕ) : sf_weight r s₁ s₂ c k₁ k₂ m =
      sf_ind (W₂ m) - sf_ind (F₁₀ m) / (s₂.totient : ℂ) -
      sf_ind (F₀₁ m) / (s₁.totient : ℂ) +
      sf_ind (F₀₀ m) / ((s₁.totient : ℂ) * (s₂.totient : ℂ)) := by
    have hA : A m → m.Coprime r := fun h =>
      (Nat.coprime_mul_iff_left.mp (h.gcd_eq.trans hcop'.1)).1
    have hB : B m → U m := fun h =>
      (Nat.coprime_mul_iff_left.mp (h.gcd_eq.trans hcop'.2)).1
    have hC : C m → V m := fun h =>
      (Nat.coprime_mul_iff_left.mp (h.gcd_eq.trans hcop.2)).1
    have hsync : Nat.ModEq r (m * k₂) c ↔ A m :=
      ⟨fun h => (hk.mul_left m).trans h, fun h => (hk.mul_left m).symm.trans h⟩
    have hW₂ : W₂ m = (A m ∧ B m ∧ C m) := by
      apply propext
      simp only [W₂, Nat.coprime_mul_iff_right, ← Nat.modEq_and_modEq_iff_modEq_mul hrs₁,
        ← Nat.modEq_and_modEq_iff_modEq_mul hrs₂, hsync]
      change (((m.Coprime r ∧ U m) ∧ V m) ∧ (A m ∧ B m) ∧ (A m ∧ C m)) ↔ _
      exact ⟨fun h => ⟨h.2.1.1, h.2.1.2, h.2.2.2⟩,
        fun ⟨a, b, c₀⟩ => ⟨⟨⟨hA a, hB b⟩, hC c₀⟩, ⟨a, b⟩, a, c₀⟩⟩
    have hF₁₀ : F₁₀ m = (A m ∧ B m ∧ V m) := by
      apply propext
      simp only [F₁₀, Nat.coprime_mul_iff_right, ← Nat.modEq_and_modEq_iff_modEq_mul hrs₁, hsync]
      change (((m.Coprime r ∧ U m) ∧ V m) ∧ (A m ∧ B m) ∧ k₂.Coprime s₂ ∧ A m) ↔ _
      exact ⟨fun h => ⟨h.2.1.1, h.2.1.2, h.1.2⟩,
        fun ⟨a, b, v⟩ => ⟨⟨⟨hA a, hB b⟩, v⟩, ⟨a, b⟩, hk₂s, a⟩⟩
    have hF₀₁ : F₀₁ m = (A m ∧ U m ∧ C m) := by
      apply propext
      simp only [F₀₁, Nat.coprime_mul_iff_right, ← Nat.modEq_and_modEq_iff_modEq_mul hrs₂, hsync]
      change (((m.Coprime r ∧ U m) ∧ V m) ∧ k₁.Coprime s₁ ∧ A m ∧ (A m ∧ C m)) ↔ _
      exact ⟨fun h => ⟨h.2.2.1, h.1.1.2, h.2.2.2.2⟩,
        fun ⟨a, u, c₀⟩ => ⟨⟨⟨hA a, u⟩, hC c₀⟩, hk₁s, a, a, c₀⟩⟩
    have hF₀₀ : F₀₀ m = (A m ∧ U m ∧ V m) := by
      apply propext
      simp only [F₀₀, Nat.coprime_mul_iff_right, hsync]
      change (((m.Coprime r ∧ U m) ∧ V m) ∧ k₁.Coprime s₁ ∧ A m ∧ k₂.Coprime s₂ ∧ A m) ↔ _
      exact ⟨fun h => ⟨h.2.2.1, h.1.1.2, h.1.2⟩,
        fun ⟨a, u, v⟩ => ⟨⟨⟨hA a, u⟩, v⟩, hk₁s, a, hk₂s, a⟩⟩
    change sf_ind (A m) *
      (sf_ind (B m) - sf_ind (U m) / (s₁.totient : ℂ)) *
      (sf_ind (C m) - sf_ind (V m) / (s₂.totient : ℂ)) = _
    simp only [hW₂, hF₁₀, hF₀₁, hF₀₀, sf_ind_and]
    ring
  rw [sum_congr rfl (fun m _ => hpoint m)]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, sf_sum_ind, sawRem,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  rfl

private theorem sf_weight_periodic (r s₁ s₂ c k₁ k₂ m : ℕ) :
    sf_weight r s₁ s₂ c k₁ k₂ (m % (r * s₁ * s₂)) = sf_weight r s₁ s₂ c k₁ k₂ m := by
  have h := Nat.mod_modEq m (r * s₁ * s₂)
  have hd₁ : s₁ ∣ r * s₁ * s₂ := dvd_trans (dvd_mul_left s₁ r) (dvd_mul_right _ _)
  have hdr : r ∣ r * s₁ * s₂ := dvd_trans (dvd_mul_right r s₁) (dvd_mul_right _ _)
  unfold sf_weight
  rw [sf_ind_class (h.of_dvd hdr), sf_centered_modEq (h.of_dvd hd₁),
    sf_centered_modEq (h.of_dvd (dvd_mul_left s₂ (r * s₁)))]

private theorem sf_fourier_formula (N r s₁ s₂ c k₁ k₂ : ℕ)
    (hr : 0 < r) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs₁ : r.Coprime s₁) (hrs₂ : r.Coprime s₂) (hss : s₁.Coprime s₂)
    (hc : c.Coprime (r * s₁ * s₂))
    (hk₁ : k₁.Coprime (r * s₁)) (hk₂ : k₂.Coprime (r * s₂)) (hk : Nat.ModEq r k₁ k₂) :
    (sawRem N r s₁ s₂ c k₁ k₂ : ℂ) =
      (1 / ((r * s₁ * s₂ : ℕ) : ℂ)) *
        ∑ h ∈ (Ico 1 (r * s₁ * s₂)).filter (fun h => ¬ (s₁ ∣ h) ∧ ¬ (s₂ ∣ h)),
          (∑ m ∈ Icc 1 N, eMod (r * s₁ * s₂) (h * m)) * wHat r s₁ s₂ c k₁ k₂ h := by
  let Q := r * s₁ * s₂
  let W := sf_weight r s₁ s₂ c k₁ k₂
  let H := wHat r s₁ s₂ c k₁ k₂
  have hQ : 0 < Q := mul_pos (mul_pos hr hs₁) hs₂
  have hpoint (m : ℕ) : W m = (1 / (Q : ℂ)) * ∑ h ∈ range Q, eMod Q (h * m) * H h := by
    exact (sf_weight_periodic r s₁ s₂ c k₁ k₂ m).symm.trans (sf_invert hQ W m)
  rw [← sf_sum_weight N r s₁ s₂ c k₁ k₂ hrs₁ hrs₂ hc hk₁ hk₂ hk]
  change (∑ m ∈ Icc 1 N, W m) = (1 / (Q : ℂ)) * _
  simp only [hpoint, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [← sum_mul]
  symm
  refine sum_subset (fun h hh => mem_range.mpr (mem_Ico.mp (mem_filter.mp hh).1).2) ?_
  intro h hh hnot
  have hdiv : s₁ ∣ h ∨ s₂ ∣ h := by
    by_contra hbad
    push Not at hbad
    have hh₀ : 1 ≤ h := by
      by_contra! hlt
      have hz : h = 0 := by omega
      exact hbad.1 (hz ▸ dvd_zero _)
    exact hnot (mem_filter.mpr ⟨mem_Ico.mpr ⟨hh₀, mem_range.mp hh⟩, hbad⟩)
  rw [sf_vanish r s₁ s₂ c k₁ k₂ h hr hs₁ hs₂ hrs₁ hrs₂ hss hk₁ hk₂ hdiv, mul_zero]

private theorem sf_chord_lower {Q h : ℕ} (hh₀ : 0 < h) (hhQ : h < Q) :
    2 * ((min h (Q - h) : ℕ) : ℝ) / (Q : ℝ) ≤ ‖eMod Q h - 1‖ := by
  let d := min h (Q - h)
  let x := Real.pi * (h : ℝ) / (Q : ℝ)
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hh₀.trans hhQ
  have hcast : ((Q - h : ℕ) : ℝ) = (Q : ℝ) - (h : ℝ) := Nat.cast_sub hhQ.le
  have hd : 2 * d ≤ Q := by dsimp [d]; omega
  have hd' : 2 * (d : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hd
  have hx : Real.pi * (d : ℝ) / (Q : ℝ) ≤ Real.pi / 2 := by
    apply (div_le_iff₀ hQr).mpr
    calc
      _ ≤ Real.pi * ((Q : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith only [hd']) Real.pi_pos.le
      _ = _ := by ring
  have hsin : Real.sin (Real.pi * (d : ℝ) / (Q : ℝ)) = Real.sin x := by
    rcases le_total h (Q - h) with hle | hle
    · rw [show d = h from min_eq_left hle]
    · rw [show d = Q - h from min_eq_right hle, hcast]
      have heq : Real.pi * ((Q : ℝ) - (h : ℝ)) / (Q : ℝ) = Real.pi - x := by
        dsimp [x]
        field_simp
      rw [heq, Real.sin_pi_sub]
  have hchord := mul_abs_sin_le_norm_circleMap_zero_sub 1
    (2 * Real.pi * (h : ℝ) / (Q : ℝ)) (1 : ℂ)
  rw [one_mul, Complex.arg_one, sub_zero, circleMap_zero, Complex.ofReal_one, one_mul] at hchord
  have hhalf : (2 * Real.pi * (h : ℝ) / (Q : ℝ)) / 2 = x := by dsimp [x]; ring
  rw [hhalf] at hchord
  change 2 * (d : ℝ) / (Q : ℝ) ≤ _
  calc
    _ = 2 / Real.pi * (Real.pi * (d : ℝ) / (Q : ℝ)) := by
      field_simp [Real.pi_ne_zero]
    _ ≤ Real.sin (Real.pi * (d : ℝ) / (Q : ℝ)) := Real.mul_le_sin (by positivity) hx
    _ ≤ |Real.sin x| := by rw [hsin]; exact le_abs_self _
    _ ≤ _ := hchord

private theorem sf_geom_bound {Q h : ℕ} (N : ℕ) (hh₀ : 0 < h) (hhQ : h < Q) :
    ‖∑ m ∈ Icc 1 N, eMod Q (h * m)‖ ≤ (Q : ℝ) * ((min h (Q - h) : ℕ) : ℝ)⁻¹ := by
  let z := eMod Q h
  let d := min h (Q - h)
  have hd : 0 < d := by dsimp [d]; omega
  have hdn : 0 < (d : ℝ) := by exact_mod_cast hd
  have hQn : 0 < (Q : ℝ) := by exact_mod_cast hh₀.trans hhQ
  have hsmall : 0 < 2 * (d : ℝ) / (Q : ℝ) := by positivity
  have hchord : 2 * (d : ℝ) / (Q : ℝ) ≤ ‖z - 1‖ := sf_chord_lower hh₀ hhQ
  have hnorm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz : z ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at hchord
    exact hsmall.not_ge hchord
  have hp (m : ℕ) : eMod Q (h * m) = z ^ m := by
    unfold z eMod
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [← Ico_add_one_right_eq_Icc]
  simp only [hp]
  rw [geom_sum_Ico (m := 1) (n := N + 1) hz (Nat.succ_pos N), pow_one, norm_div]
  have hnum : ‖z ^ (N + 1) - z‖ ≤ 2 := by
    calc
      _ ≤ ‖z ^ (N + 1)‖ + ‖z‖ := norm_sub_le _ _
      _ = _ := by rw [norm_pow, hnorm, one_pow]; norm_num
  calc
    _ ≤ 2 / ‖z - 1‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 2 / (2 * (d : ℝ) / (Q : ℝ)) := div_le_div_of_nonneg_left (by norm_num) hsmall hchord
    _ = (Q : ℝ) * (d : ℝ)⁻¹ := by field_simp

private theorem sf_geometric_l1 (Q N : ℕ) (_hQ : 0 < Q) :
    (∑ h ∈ Ico 1 Q, ‖∑ m ∈ Icc 1 N, eMod Q (h * m)‖) ≤
      2 * (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
  let H := ∑ h ∈ Ico 1 Q, (h : ℝ)⁻¹
  have hreflect : (∑ h ∈ Ico 1 Q, ((Q - h : ℕ) : ℝ)⁻¹) = H := by
    refine sum_nbij' (fun h => Q - h) (fun h => Q - h) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro h hh
      obtain ⟨h₀, hQ⟩ := mem_Ico.mp hh
      first | exact mem_Ico.mpr ⟨by omega, by omega⟩ | omega
  have hH : H ≤ 1 + Real.log (Q : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg (t := Icc 1 Q) ?_ ?_).trans ?_
    · intro h hh
      exact mem_Icc.mpr ⟨(mem_Ico.mp hh).1, (mem_Ico.mp hh).2.le⟩
    · intro h _ _
      positivity
    · have hb := harmonic_le_one_add_log Q
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hb
      simpa only [Rat.cast_inv, Rat.cast_natCast] using hb
  calc
    _ ≤ ∑ h ∈ Ico 1 Q, (Q : ℝ) * ((h : ℝ)⁻¹ + ((Q - h : ℕ) : ℝ)⁻¹) := by
      refine sum_le_sum fun h hh => ?_
      obtain ⟨h₀, hQ⟩ := mem_Ico.mp hh
      refine (sf_geom_bound N h₀ hQ).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Q))
      rcases le_total h (Q - h) with hle | hle
      · rw [min_eq_left hle]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right hle]
        exact le_add_of_nonneg_left (by positivity)
    _ = 2 * (Q : ℝ) * H := by rw [← mul_sum, sum_add_distrib, hreflect]; change (Q : ℝ) * (H + H) = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hH (by positivity)

theorem sawRem_fourier_kloosterman_expansion :
    (∀ (r s₁ s₂ c k₁ k₂ h : ℕ),
      0 < r → 0 < s₁ → 0 < s₂ →
      Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime s₁ s₂ →
      Nat.Coprime k₁ (r * s₁) → Nat.Coprime k₂ (r * s₂) →
      (s₁ ∣ h ∨ s₂ ∣ h) →
      wHat r s₁ s₂ c k₁ k₂ h = 0) ∧
    (∀ (N₀ r s₁ s₂ c k₁ k₂ : ℕ),
      0 < r → 0 < s₁ → 0 < s₂ →
      Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime s₁ s₂ →
      Nat.Coprime c (r * s₁ * s₂) →
      Nat.Coprime k₁ (r * s₁) → Nat.Coprime k₂ (r * s₂) → k₁ % r = k₂ % r →
      ((sawRem N₀ r s₁ s₂ c k₁ k₂ : ℂ) =
        ((1 : ℂ) / ((r * s₁ * s₂ : ℕ) : ℂ)) *
          ∑ h ∈ (Finset.Ico 1 (r * s₁ * s₂)).filter (fun h => ¬ (s₁ ∣ h) ∧ ¬ (s₂ ∣ h)),
            (∑ m ∈ Finset.Icc 1 N₀, eMod (r * s₁ * s₂) (h * m)) *
              wHat r s₁ s₂ c k₁ k₂ h)) ∧
    (∀ Q N₀ : ℕ, 0 < Q →
      (∑ h ∈ Finset.Ico 1 Q, ‖∑ m ∈ Finset.Icc 1 N₀, eMod Q (h * m)‖) ≤
        (2 : ℝ) * (Q : ℝ) * (1 + Real.log (Q : ℝ))) :=
  ⟨sf_vanish, sf_fourier_formula, sf_geometric_l1⟩

end
end DispersionFixedClass

namespace DispersionFixedClass
noncomputable section

theorem main_full_dispersion_suite :
    (∀ (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ), 0 < r → 0 < s → Nat.Coprime r s → Nat.Coprime c (r * s) →
      progSum X M α β (r * s) c - copMean X M α β (r * s) = sDisp X M α β r s c + rBase X M α β r s c) ∧
    (∀ (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (c : ℕ),
      (∑ r ∈ R, ∑ s ∈ S r, lam r s * sDisp X M α β r s c) ^ 2 ≤
        ((R.card : ℝ) * ∑ m ∈ Finset.Icc 1 M, α m ^ 2) * dispEnergy X M R S lam β c) ∧
    (∀ (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ),
      dispEnergy X M R S lam β c = linnikW2 X M R S lam β c - 2 * linnikW1 X M R S lam β c + linnikW0 X M R S lam β c) ∧
    (∀ (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ), 0 < r → 0 < s₁ → 0 < s₂ →
      Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime s₁ s₂ → Nat.Coprime c (r * s₁ * s₂) →
      (pairKernel X M β r s₁ s₂ c =
        ∑ k₁ ∈ (Finset.Icc 1 X).filter (fun k₁ => Nat.Coprime k₁ (r * s₁)),
          ∑ k₂ ∈ (Finset.Icc 1 X).filter (fun k₂ => Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r),
            β k₁ * β k₂ * sawRem (min M (min (X / k₁) (X / k₂))) r s₁ s₂ c k₁ k₂ ∧
       (∀ N₀ k₁ k₂ : ℕ, |sawRem N₀ r s₁ s₂ c k₁ k₂| ≤ 4) ∧
       |pairKernel X M β r s₁ s₂ c| ≤ offDiagBound X β r s₁ s₂)) ∧
    (∀ (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (α β : ℕ → ℝ) (c : ℕ),
      (∀ r ∈ R, ∀ s ∈ S r, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ Nat.Coprime c (r * s)) →
      (∑ r ∈ R, ∑ s ∈ S r, |progSum X M α β (r * s) c - copMean X M α β (r * s)|) ≤
        Real.sqrt (((R.card : ℝ) * ∑ m ∈ Finset.Icc 1 M, α m ^ 2) *
          (offDiagTotal X R S β + diagNonCopEnergy X M R S β c)) +
        ∑ r ∈ R, ∑ s ∈ S r, |rBase X M α β r s c|) ∧
    ((∀ (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ), 0 < s →
      rBase X M α β r s c =
        (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ) *
          rDivDiscrepancy X M α β r d c) / (Nat.totient s : ℝ)) ∧
     (∀ Y : ℕ,
      (∑ s ∈ Finset.Icc 1 Y, (s.divisors.card : ℝ) / (Nat.totient s : ℝ)) ≤
        (1 + Real.log (Y : ℝ)) ^ 4) ∧
     (∀ (X M Y : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (α β : ℕ → ℝ) (B : ℕ → ℝ) (c : ℕ),
      (∀ r ∈ R, 0 ≤ B r ∧ S r ⊆ Finset.Icc 1 Y ∧
        ∀ s ∈ S r, ∀ d ∈ s.divisors, |rDivDiscrepancy X M α β r d c| ≤ B r) →
      (∑ r ∈ R, ∑ s ∈ S r, |rBase X M α β r s c|) ≤
        (1 + Real.log (Y : ℝ)) ^ 4 * ∑ r ∈ R, B r)) ∧
    ((∀ (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ),
      0 < r → 0 < s₁ → 0 < s₂ →
      Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime c (r * s₁ * s₂) →
      ((∀ N₀ k₁ k₂ : ℕ, |sawRem N₀ r s₁ s₂ c k₁ k₂| ≤ genPairEnv N₀ r s₁ s₂) ∧
       |pairKernel X M β r s₁ s₂ c| ≤ genKernelBound X M β r s₁ s₂)) ∧
     (∀ (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (β : ℕ → ℝ) (c : ℕ),
      (∀ r ∈ R, ∀ s ∈ S r, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ Nat.Coprime c (r * s)) →
      diagNonCopEnergy X M R S β c ≤
        ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ (S r).filter (fun s₂ => ¬ Nat.Coprime s₁ s₂),
          genKernelBound X M β r s₁ s₂)) ∧
    ((∀ (r s₁ s₂ c k₁ k₂ h : ℕ),
      0 < r → 0 < s₁ → 0 < s₂ →
      Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime s₁ s₂ →
      Nat.Coprime k₁ (r * s₁) → Nat.Coprime k₂ (r * s₂) →
      (s₁ ∣ h ∨ s₂ ∣ h) →
      wHat r s₁ s₂ c k₁ k₂ h = 0) ∧
     (∀ (N₀ r s₁ s₂ c k₁ k₂ : ℕ),
      0 < r → 0 < s₁ → 0 < s₂ →
      Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime s₁ s₂ →
      Nat.Coprime c (r * s₁ * s₂) →
      Nat.Coprime k₁ (r * s₁) → Nat.Coprime k₂ (r * s₂) → k₁ % r = k₂ % r →
      ((sawRem N₀ r s₁ s₂ c k₁ k₂ : ℂ) =
        ((1 : ℂ) / ((r * s₁ * s₂ : ℕ) : ℂ)) *
          ∑ h ∈ (Finset.Ico 1 (r * s₁ * s₂)).filter (fun h => ¬ (s₁ ∣ h) ∧ ¬ (s₂ ∣ h)),
            (∑ m ∈ Finset.Icc 1 N₀, eMod (r * s₁ * s₂) (h * m)) *
              wHat r s₁ s₂ c k₁ k₂ h)) ∧
     (∀ Q N₀ : ℕ, 0 < Q →
      (∑ h ∈ Finset.Ico 1 Q, ‖∑ m ∈ Finset.Icc 1 N₀, eMod Q (h * m)‖) ≤
        (2 : ℝ) * (Q : ℝ) * (1 + Real.log (Q : ℝ)))) :=
  ⟨factorable_progression_telescope,
   sDispersion_sq_le_dispersionEnergy,
   dispersionEnergy_eq_linnik_triple,
   pairKernel_offdiag_cancellation,
   l1_fixed_class_dispersion_master_bound,
   rBase_moebius_uncoupling_and_transfer,
   pairKernel_general_and_diagonal_bound,
   sawRem_fourier_kloosterman_expansion⟩

end
end DispersionFixedClass

theorem Conjectures.Goldbach.FactorableProgressionDispersionSuite : (let progSum := fun (X M : ℕ) (α β : ℕ → ℝ) (q c : ℕ) => ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => (m * k) % q = c % q), α m * β k; let copMean := fun (X M : ℕ) (α β : ℕ → ℝ) (q : ℕ) => (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => Nat.Coprime (m * k) q), α m * β k) / (Nat.totient q : ℝ); let pTerm := fun (X : ℕ) (β : ℕ → ℝ) (r s c m : ℕ) => ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => (m * k) % (r * s) = c % (r * s)), β k; let qTerm := fun (X : ℕ) (β : ℕ → ℝ) (r s c m : ℕ) => ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => Nat.Coprime k s ∧ (m * k) % r = c % r), β k; let sFiber := fun (X : ℕ) (β : ℕ → ℝ) (r s c m : ℕ) => pTerm X β r s c m - qTerm X β r s c m / (Nat.totient s : ℝ); let sDisp := fun (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ) => ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s)), α m * sFiber X β r s c m; let rBase := fun (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ) => ((∑ m ∈ Finset.Icc 1 M, ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => Nat.Coprime (m * k) s ∧ (m * k) % r = c % r), α m * β k) - (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => Nat.Coprime (m * k) (r * s)), α m * β k) / (Nat.totient r : ℝ)) / (Nat.totient s : ℝ); let dispEnergy := fun (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) => ∑ r ∈ R, ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m r), (∑ s ∈ (S r).filter (fun s => Nat.Coprime m s), lam r s * sFiber X β r s c m) ^ 2; let linnikW2 := fun (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) => ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ S r, lam r s₁ * lam r s₂ * ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s₁ * s₂)), pTerm X β r s₁ c m * pTerm X β r s₂ c m; let linnikW1 := fun (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) => ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ S r, (lam r s₁ * lam r s₂ / (Nat.totient s₂ : ℝ)) * ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s₁ * s₂)), pTerm X β r s₁ c m * qTerm X β r s₂ c m; let linnikW0 := fun (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ) => ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ S r, (lam r s₁ * lam r s₂ / ((Nat.totient s₁ : ℝ) * (Nat.totient s₂ : ℝ))) * ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s₁ * s₂)), qTerm X β r s₁ c m * qTerm X β r s₂ c m; let w2Fiber := fun (N₀ r s₁ s₂ c k₁ k₂ : ℕ) => (Finset.Icc 1 N₀).filter (fun m => Nat.Coprime m (r * s₁ * s₂) ∧ (m * k₁) % (r * s₁) = c % (r * s₁) ∧ (m * k₂) % (r * s₂) = c % (r * s₂)); let f10Fiber := fun (N₀ r s₁ s₂ c k₁ k₂ : ℕ) => (Finset.Icc 1 N₀).filter (fun m => Nat.Coprime m (r * s₁ * s₂) ∧ (m * k₁) % (r * s₁) = c % (r * s₁) ∧ Nat.Coprime k₂ s₂ ∧ (m * k₂) % r = c % r); let f01Fiber := fun (N₀ r s₁ s₂ c k₁ k₂ : ℕ) => (Finset.Icc 1 N₀).filter (fun m => Nat.Coprime m (r * s₁ * s₂) ∧ Nat.Coprime k₁ s₁ ∧ (m * k₁) % r = c % r ∧ (m * k₂) % (r * s₂) = c % (r * s₂)); let f00Fiber := fun (N₀ r s₁ s₂ c k₁ k₂ : ℕ) => (Finset.Icc 1 N₀).filter (fun m => Nat.Coprime m (r * s₁ * s₂) ∧ Nat.Coprime k₁ s₁ ∧ (m * k₁) % r = c % r ∧ Nat.Coprime k₂ s₂ ∧ (m * k₂) % r = c % r); let sawRem := fun (N₀ r s₁ s₂ c k₁ k₂ : ℕ) => ((w2Fiber N₀ r s₁ s₂ c k₁ k₂).card : ℝ) - ((f10Fiber N₀ r s₁ s₂ c k₁ k₂).card : ℝ) / (Nat.totient s₂ : ℝ) - ((f01Fiber N₀ r s₁ s₂ c k₁ k₂).card : ℝ) / (Nat.totient s₁ : ℝ) + ((f00Fiber N₀ r s₁ s₂ c k₁ k₂).card : ℝ) / ((Nat.totient s₁ : ℝ) * (Nat.totient s₂ : ℝ)); let pairKernel := fun (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ) => ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m (r * s₁ * s₂)), sFiber X β r s₁ c m * sFiber X β r s₂ c m; let offDiagBound := fun (X : ℕ) (β : ℕ → ℝ) (r s₁ s₂ : ℕ) => (4 : ℝ) * ∑ k₁ ∈ (Finset.Icc 1 X).filter (fun k₁ => Nat.Coprime k₁ (r * s₁)), ∑ k₂ ∈ (Finset.Icc 1 X).filter (fun k₂ => Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r), |β k₁| * |β k₂|; let offDiagTotal := fun (X : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (β : ℕ → ℝ) => ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ (S r).filter (fun s₂ => Nat.Coprime s₁ s₂), offDiagBound X β r s₁ s₂; let diagNonCopEnergy := fun (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (β : ℕ → ℝ) (c : ℕ) => ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ (S r).filter (fun s₂ => ¬ Nat.Coprime s₁ s₂), |pairKernel X M β r s₁ s₂ c|; let rDivDiscrepancy := fun (X M : ℕ) (α β : ℕ → ℝ) (r d c : ℕ) => (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => d ∣ m * k ∧ (m * k) % r = c % r), α m * β k) - (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => d ∣ m * k ∧ Nat.Coprime (m * k) r), α m * β k) / (Nat.totient r : ℝ); let genPairEnv := fun (N₀ r s₁ s₂ : ℕ) => (2 : ℝ) * (N₀ : ℝ) / ((r * Nat.lcm s₁ s₂ : ℕ) : ℝ) + (N₀ : ℝ) / ((r * s₁ * Nat.totient s₂ : ℕ) : ℝ) + (N₀ : ℝ) / ((r * s₂ * Nat.totient s₁ : ℕ) : ℝ) + (4 : ℝ); let genKernelBound := fun (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ : ℕ) => ∑ k₁ ∈ (Finset.Icc 1 X).filter (fun k₁ => Nat.Coprime k₁ (r * s₁)), ∑ k₂ ∈ (Finset.Icc 1 X).filter (fun k₂ => Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r), |β k₁| * |β k₂| * genPairEnv (min M (min (X / k₁) (X / k₂))) r s₁ s₂; let eMod := fun (Q n : ℕ) => Complex.exp (((2 * Real.pi * (n : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I); let wHat := fun (r s₁ s₂ c k₁ k₂ h : ℕ) => ∑ b ∈ Finset.range (r * s₁ * s₂), (if (b * k₁) % r = c % r then (1 : ℂ) else 0) * ((if (b * k₁) % s₁ = c % s₁ then (1 : ℂ) else 0) - (if Nat.Coprime b s₁ then (1 : ℂ) else 0) / (Nat.totient s₁ : ℂ)) * ((if (b * k₂) % s₂ = c % s₂ then (1 : ℂ) else 0) - (if Nat.Coprime b s₂ then (1 : ℂ) else 0) / (Nat.totient s₂ : ℂ)) * star (eMod (r * s₁ * s₂) (h * b)); (∀ (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ), 0 < r → 0 < s → Nat.Coprime r s → Nat.Coprime c (r * s) → progSum X M α β (r * s) c - copMean X M α β (r * s) = sDisp X M α β r s c + rBase X M α β r s c) ∧ (∀ (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (c : ℕ), (∑ r ∈ R, ∑ s ∈ S r, lam r s * sDisp X M α β r s c) ^ 2 ≤ ((R.card : ℝ) * ∑ m ∈ Finset.Icc 1 M, α m ^ 2) * dispEnergy X M R S lam β c) ∧ (∀ (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (c : ℕ), dispEnergy X M R S lam β c = linnikW2 X M R S lam β c - 2 * linnikW1 X M R S lam β c + linnikW0 X M R S lam β c) ∧ (∀ (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ), 0 < r → 0 < s₁ → 0 < s₂ → Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime s₁ s₂ → Nat.Coprime c (r * s₁ * s₂) → (pairKernel X M β r s₁ s₂ c = ∑ k₁ ∈ (Finset.Icc 1 X).filter (fun k₁ => Nat.Coprime k₁ (r * s₁)), ∑ k₂ ∈ (Finset.Icc 1 X).filter (fun k₂ => Nat.Coprime k₂ (r * s₂) ∧ k₁ % r = k₂ % r), β k₁ * β k₂ * sawRem (min M (min (X / k₁) (X / k₂))) r s₁ s₂ c k₁ k₂ ∧ (∀ N₀ k₁ k₂ : ℕ, |sawRem N₀ r s₁ s₂ c k₁ k₂| ≤ 4) ∧ |pairKernel X M β r s₁ s₂ c| ≤ offDiagBound X β r s₁ s₂)) ∧ (∀ (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (α β : ℕ → ℝ) (c : ℕ), (∀ r ∈ R, ∀ s ∈ S r, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ Nat.Coprime c (r * s)) → (∑ r ∈ R, ∑ s ∈ S r, |progSum X M α β (r * s) c - copMean X M α β (r * s)|) ≤ Real.sqrt (((R.card : ℝ) * ∑ m ∈ Finset.Icc 1 M, α m ^ 2) * (offDiagTotal X R S β + diagNonCopEnergy X M R S β c)) + ∑ r ∈ R, ∑ s ∈ S r, |rBase X M α β r s c|) ∧ ((∀ (X M : ℕ) (α β : ℕ → ℝ) (r s c : ℕ), 0 < s → rBase X M α β r s c = (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ) * rDivDiscrepancy X M α β r d c) / (Nat.totient s : ℝ)) ∧ (∀ Y : ℕ, (∑ s ∈ Finset.Icc 1 Y, (s.divisors.card : ℝ) / (Nat.totient s : ℝ)) ≤ (1 + Real.log (Y : ℝ)) ^ 4) ∧ (∀ (X M Y : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (α β : ℕ → ℝ) (B : ℕ → ℝ) (c : ℕ), (∀ r ∈ R, 0 ≤ B r ∧ S r ⊆ Finset.Icc 1 Y ∧ ∀ s ∈ S r, ∀ d ∈ s.divisors, |rDivDiscrepancy X M α β r d c| ≤ B r) → (∑ r ∈ R, ∑ s ∈ S r, |rBase X M α β r s c|) ≤ (1 + Real.log (Y : ℝ)) ^ 4 * ∑ r ∈ R, B r)) ∧ ((∀ (X M : ℕ) (β : ℕ → ℝ) (r s₁ s₂ c : ℕ), 0 < r → 0 < s₁ → 0 < s₂ → Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime c (r * s₁ * s₂) → ((∀ N₀ k₁ k₂ : ℕ, |sawRem N₀ r s₁ s₂ c k₁ k₂| ≤ genPairEnv N₀ r s₁ s₂) ∧ |pairKernel X M β r s₁ s₂ c| ≤ genKernelBound X M β r s₁ s₂)) ∧ (∀ (X M : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (β : ℕ → ℝ) (c : ℕ), (∀ r ∈ R, ∀ s ∈ S r, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ Nat.Coprime c (r * s)) → diagNonCopEnergy X M R S β c ≤ ∑ r ∈ R, ∑ s₁ ∈ S r, ∑ s₂ ∈ (S r).filter (fun s₂ => ¬ Nat.Coprime s₁ s₂), genKernelBound X M β r s₁ s₂)) ∧ ((∀ (r s₁ s₂ c k₁ k₂ h : ℕ), 0 < r → 0 < s₁ → 0 < s₂ → Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime s₁ s₂ → Nat.Coprime k₁ (r * s₁) → Nat.Coprime k₂ (r * s₂) → (s₁ ∣ h ∨ s₂ ∣ h) → wHat r s₁ s₂ c k₁ k₂ h = 0) ∧ (∀ (N₀ r s₁ s₂ c k₁ k₂ : ℕ), 0 < r → 0 < s₁ → 0 < s₂ → Nat.Coprime r s₁ → Nat.Coprime r s₂ → Nat.Coprime s₁ s₂ → Nat.Coprime c (r * s₁ * s₂) → Nat.Coprime k₁ (r * s₁) → Nat.Coprime k₂ (r * s₂) → k₁ % r = k₂ % r → ((sawRem N₀ r s₁ s₂ c k₁ k₂ : ℂ) = ((1 : ℂ) / ((r * s₁ * s₂ : ℕ) : ℂ)) * ∑ h ∈ (Finset.Ico 1 (r * s₁ * s₂)).filter (fun h => ¬ (s₁ ∣ h) ∧ ¬ (s₂ ∣ h)), (∑ m ∈ Finset.Icc 1 N₀, eMod (r * s₁ * s₂) (h * m)) * wHat r s₁ s₂ c k₁ k₂ h)) ∧ (∀ Q N₀ : ℕ, 0 < Q → (∑ h ∈ Finset.Ico 1 Q, ‖∑ m ∈ Finset.Icc 1 N₀, eMod Q (h * m)‖) ≤ (2 : ℝ) * (Q : ℝ) * (1 + Real.log (Q : ℝ))))) := by
  exact DispersionFixedClass.main_full_dispersion_suite
