import Mathlib
import Conjectures.Goldbach.StrictFiberCarrier

open Finset MobiusActualBVCarrier MobiusWeightedFiberReduction

theorem Conjectures.Goldbach.ShortSourceCarrierReorder : (∀ (N : ℕ) (E : Finset ℕ) (D : ℕ),
  E ⊆ (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N) →
  let h : ℝ → ℝ := fun x => (-1633/192 : ℝ)*x + (4805/192 : ℝ)*x^2 + (-733/24 : ℝ)*x^3 + (625/48 : ℝ)*x^4
  let centralPrimes : Finset ℕ := ((Finset.range N).filter Nat.Prime).filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
  let strictFiberOf : ℕ → Finset ℕ := fun s => (centralPrimes.filter (fun p => (N-p).minFac = s)).filter (fun p => ¬ s ∣ (N-p)/s)
  let quotientDivisorTerm : ℕ → ℕ → ℝ := fun b d => (ArithmeticFunction.moebius d : ℝ) * h (Real.log (((b / d : ℕ) : ℝ)) / Real.log (b : ℝ))
  let sourceAPTerm : ℕ → ℕ → ℕ → ℝ := fun s d q => if s*d ∣ N-q then quotientDivisorTerm ((N-q)/s) d else 0
  let shortSourceContribution : ℕ → ℕ → ℝ := fun s d => if s*d ≤ D then ∑ q ∈ strictFiberOf s, sourceAPTerm s d q else 0
  let shortSourceTotal : ℝ := ∑ s ∈ E, ∑ d ∈ Finset.range (N+1), shortSourceContribution s d
  let actualModuli : Finset ℕ := E.biUnion fun s => (strictFiberOf s).biUnion fun q => (((N-q)/s).divisors.image (fun d => s*d))
  let boundedModuli : Finset ℕ := actualModuli.filter (fun k => k ≤ D)
  let strictAPHitSet : ℕ → ℕ → Finset ℕ := fun s d => (centralPrimes.filter (fun q => s*d ∣ N-q)).filter (fun q => q ∈ strictFiberOf s)
  let boundedCarrierStrictTargetTotal : ℝ := ∑ k ∈ boundedModuli, ∑ q ∈ strictAPHitSet k.minFac (k/k.minFac), quotientDivisorTerm ((N-q)/k.minFac) (k/k.minFac)
  shortSourceTotal = boundedCarrierStrictTargetTotal) := by
  intro N E D hE h C F term ap part total actual bounded hit target
  let recover := fun k : ℕ => (k.minFac,k/k.minFac)
  have inv (k : ℕ) : (recover k).1 * (recover k).2 = k :=
    Nat.mul_div_cancel' (Nat.minFac_dvd k)
  have recov {s q d : ℕ} (hs : s ∈ E) (hq : q ∈ F s)
      (hd : d ∈ ((N-q)/s).divisors) : recover (s*d) = (s,d) := by
    have hp := (mem_filter.mp (hE hs)).2.1
    unfold recover
    rw [actual_modulus_minFac (hE hs) hq hd,Nat.mul_div_cancel_left d hp.pos]
  change (∑ s ∈ E, ∑ d ∈ range (N+1), part s d) = _
  rw [← sum_product']
  symm
  apply sum_of_injOn recover
  · intro k _ l _ he
    exact (inv k).symm.trans ((congrArg (fun x : ℕ × ℕ => x.1*x.2) he).trans (inv l))
  · intro k hk
    obtain ⟨s,hs,q,hq,d,hd,rfl⟩ := mem_actualModuli.mp (mem_filter.mp hk).1
    rw [recov hs hq hd]
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1
    have := Nat.div_le_self (N-q) s
    exact mem_product.mpr ⟨hs,mem_range.mpr (by omega)⟩
  · rintro ⟨s,d⟩ hsd hmiss
    have hs := (mem_product.mp hsd).1
    change part s d = 0
    unfold part
    split
    · next hle =>
        apply sum_eq_zero
        intro q hq
        unfold ap
        split
        · next hd =>
            have hm := (mem_filter.mp (mem_filter.mp hq).1).2
            have hf := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).2.2.2
            have hv : s ∣ N-q := hm ▸ Nat.minFac_dvd (N-q)
            have hd' : d ∈ ((N-q)/s).divisors := Nat.mem_divisors.mpr
              ⟨(Nat.dvd_div_iff_mul_dvd hv).mpr hd,
              (Nat.div_pos (Nat.le_of_dvd (by omega) hv)
                (mem_filter.mp (hE hs)).2.1.pos).ne'⟩
            exact False.elim (hmiss ⟨s*d,mem_filter.mpr ⟨mem_actualModuli.mpr
              ⟨s,hs,q,hq,d,hd',rfl⟩,hle⟩,recov hs hq hd'⟩)
        · rfl
    · rfl
  · intro k hk
    have hle : k ≤ D := (mem_filter.mp hk).2
    change _ = part k.minFac (k/k.minFac)
    unfold part
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd k), ite_eq_left hle]
    have hh (s d : ℕ) : hit s d = (F s).filter (fun q => s*d ∣ N-q) := by
      ext q
      simp only [hit,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h =>
        ⟨⟨(mem_filter.mp (mem_filter.mp h.1).1).1,h.2⟩,h.1⟩⟩
    rw [hh,sum_filter]
