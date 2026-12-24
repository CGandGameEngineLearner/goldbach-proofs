import Mathlib
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.Defs

/-
MIT License

Copyright (c) 2026 David Silver

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: David H. Silver, The lonely runner conjecture holds for up to twenty runners:
proofs, subproblems, barriers, and formalizations, MIT repository
https://github.com/silverdavi/lonely-runner
pinned commit fd974da2ae3005e88234f4a756561be865078f41.
This is an attributed adaptation of the unconditional k<=6 moving-runner
proof, not a new mathematical bound. The original library uses prior mathematical
results and finite-case methods of the lonely runner literature; see its source
and cited works. The proof of seven total runners is originally due to J. Barajas
and O. Serra, Electronic Journal of Combinatorics 15(1), R48 (2008),
doi:10.37236/772. Upstream formal certificate design and exact arithmetic
proof are by David Silver. This submission only adapts those permitted
sources to the requested presentation and proves the representation/time shift.
Port modifications: ordinary imports, distinct namespace, scoped resource
settings, one true prime proof per module, and splitting large certificate
trees into named constructor subtrees. All original tree expressions
are restored byte-identically when the named subtrees are substituted,
and every original prime checker remains fully verified in the kernel.
The original MIT permission and disclaimer are retained here; punctuation
in the prose quotation marks is typeset. No endorsement is asserted.
-/

namespace LRSevenPort.LonelyRunner

 
theorem glue (K : ℕ) (B : ℝ) (D : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D)
    (hprod : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < B)
    (hD : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → D ∣ ∏ i, v i)
    (hq : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P, q ∣ ∏ i, v i)
    (hnum : B ≤ Real.log (D : ℝ) + ∑ q ∈ P, Real.log (q : ℝ)) :
    ∀ v : Fin K → ℕ, IsCounterexample v → ¬ IsPrimitive v := by
  intro v hv hprim
  have hNpos : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hv.1 i)
  have hDdvd : D ∣ ∏ i, v i := hD v hv hprim
  have hD0 : D ≠ 0 := by
    intro h
    rw [h] at hDdvd
    exact hNpos.ne' (Nat.eq_zero_of_zero_dvd hDdvd)
  
  have hPdvd : (∏ q ∈ P, q) ∣ ∏ i, v i :=
    Finset.prod_primes_dvd _ (fun q hq' => (hP q hq').1.prime)
      (fun q hq' => hq v hv hprim q hq')
  
  have hcop : Nat.Coprime D (∏ q ∈ P, q) := by
    refine Finset.prod_induction (fun q => q) (Nat.Coprime D) ?_ ?_ ?_
    · intro a b ha hb
      exact Nat.Coprime.mul_right ha hb
    · exact Nat.coprime_one_right D
    · intro q hq'
      exact ((Nat.Prime.coprime_iff_not_dvd (hP q hq').1).mpr (hP q hq').2).symm
  have hle : D * ∏ q ∈ P, q ≤ ∏ i, v i :=
    Nat.le_of_dvd hNpos (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hDdvd hPdvd)
  
  have hPne : ∀ q ∈ P, (q : ℝ) ≠ 0 := fun q hq' => by
    exact_mod_cast (hP q hq').1.pos.ne'
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
  have hlog : Real.log (D : ℝ) + ∑ q ∈ P, Real.log (q : ℝ)
      = Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_mul hDne (Finset.prod_ne_zero_iff.mpr hPne), Real.log_prod]
    exact hPne
  have hposL : (0 : ℝ) < ((D * ∏ q ∈ P, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hD0)
      (Finset.prod_pos (fun q hq' => (hP q hq').1.pos))
  have hleR : ((D * ∏ q ∈ P, q : ℕ) : ℝ) ≤ ((∏ i, v i : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hmono : Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) ≤ Real.log ((∏ i, v i : ℕ) : ℝ) :=
    Real.log_le_log hposL hleR
  have hcast : ((∏ i, v i : ℕ) : ℝ) = ∏ i, (v i : ℝ) := Nat.cast_prod _ _
  rw [hcast] at hmono
  have hlt := hprod v hv hprim
  linarith

 
theorem exists_primitive_counterexample {K : ℕ} (v : Fin K → ℕ) (hv : IsCounterexample v) :
    ∃ v' : Fin K → ℕ, IsCounterexample v' ∧ IsPrimitive v' := by
  obtain ⟨g, hg⟩ : ∃ g, g = Finset.univ.gcd v := ⟨_, rfl⟩
  have hgdvd : ∀ i, g ∣ v i := fun i => by
    rw [hg]; exact Finset.gcd_dvd (Finset.mem_univ i)
  have hg0 : g ≠ 0 := by
    intro h0
    apply hv.2
    refine ⟨0, fun i => ?_⟩
    have h := hgdvd i
    rw [h0] at h
    exact absurd (Nat.eq_zero_of_zero_dvd h) (hv.1 i).ne'
  have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
  refine ⟨fun i => v i / g,
    ⟨fun i => Nat.div_pos (Nat.le_of_dvd (hv.1 i) (hgdvd i)) hgpos, ?_⟩, ?_⟩
  · 
    rintro ⟨t, ht⟩
    apply hv.2
    refine ⟨t / g, fun i => ?_⟩
    have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
    have e : t / (g : ℝ) * (v i : ℝ) = t * ((v i / g : ℕ) : ℝ) := by
      rw [Nat.cast_div (hgdvd i) hgr]
      ring
    rw [e]
    exact ht i
  · 
    intro n hn
    have hdiv : n * g ∣ Finset.univ.gcd v := by
      apply Finset.dvd_gcd
      intro i _
      have h1 : n * g ∣ (v i / g) * g := Nat.mul_dvd_mul (hn i) (dvd_refl g)
      rwa [Nat.div_mul_cancel (hgdvd i)] at h1
    rw [← hg] at hdiv
    have h1 : n * g ≤ 1 * g := by
      rw [one_mul]; exact Nat.le_of_dvd hgpos hdiv
    have h2 : n ≤ 1 := Nat.le_of_mul_le_mul_right h1 hgpos
    have h3 : n ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdiv
      exact hg0 (Nat.eq_zero_of_zero_dvd hdiv)
    omega

 
theorem lrc_of_no_primitive_counterexample (K : ℕ)
    (h : ∀ v : Fin K → ℕ, IsCounterexample v → ¬ IsPrimitive v) : LRC K := by
  intro s hs hpos
  by_contra hcon
  have hmem : ∀ i, s.orderEmbOfFin hs i ∈ s := fun i => Finset.orderEmbOfFin_mem s hs i
  have hcex : IsCounterexample (fun i => s.orderEmbOfFin hs i) := by
    refine ⟨fun i => hpos _ (hmem i), fun hLR => hcon ?_⟩
    obtain ⟨t, ht⟩ := hLR
    refine ⟨t, fun a ha => ?_⟩
    have hrange : a ∈ Set.range (s.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ha
    obtain ⟨i, rfl⟩ := hrange
    exact ht i
  obtain ⟨v', hv', hprim⟩ := exists_primitive_counterexample _ hcex
  exact h v' hv' hprim

 
theorem lrc_of_glue (K : ℕ) (B : ℝ) (D : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D)
    (hprod : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < B)
    (hD : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → D ∣ ∏ i, v i)
    (hq : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P, q ∣ ∏ i, v i)
    (hnum : B ≤ Real.log (D : ℝ) + ∑ q ∈ P, Real.log (q : ℝ)) :
    LRC K :=
  lrc_of_no_primitive_counterexample K (glue K B D P hP hprod hD hq hnum)

end LRSevenPort.LonelyRunner
