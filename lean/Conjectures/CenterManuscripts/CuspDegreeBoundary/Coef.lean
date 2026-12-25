import Mathlib

/-! Expansion of a polynomial in two variables of total degree at most two. -/

open MvPolynomial

namespace CDB
noncomputable section

def mono (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

def cf (f : MvPolynomial (Fin 2) ℤ) (i j : ℕ) : ℤ := f.coeff (mono i j)

theorem mono_apply0 (i j : ℕ) : mono i j 0 = i := by simp [mono]

theorem mono_apply1 (i j : ℕ) : mono i j 1 = j := by simp [mono]

theorem mono_eq (s : Fin 2 →₀ ℕ) : s = mono (s 0) (s 1) := by
  ext k; fin_cases k <;> simp [mono]

def pairs : Finset (ℕ × ℕ) := {(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)}

theorem mono_inj : Set.InjOn (fun p : ℕ × ℕ => mono p.1 p.2) (pairs : Set (ℕ × ℕ)) := by
  intro p _ q _ h
  have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
  have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
  simp only [mono_apply0, mono_apply1] at h0 h1
  exact Prod.ext h0 h1

theorem supp_sub (f : MvPolynomial (Fin 2) ℤ) (hf : f.totalDegree ≤ 2) :
    f.support ⊆ pairs.image (fun p : ℕ × ℕ => mono p.1 p.2) := by
  intro s hs
  have h := (le_totalDegree hs).trans hf
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  rw [Finset.mem_image]
  refine ⟨(s 0, s 1), ?_, (mono_eq s).symm⟩
  have a0 : s 0 ≤ 2 := by omega
  have a1 : s 1 ≤ 2 := by omega
  interval_cases h0 : s 0 <;> interval_cases h1 : s 1 <;> simp_all [pairs]

theorem eval₂_deg2 {R : Type*} [CommRing R] (g : ℤ →+* R) (f : MvPolynomial (Fin 2) ℤ)
    (hf : f.totalDegree ≤ 2) (x y : R) :
    eval₂ g ![x, y] f = g (cf f 2 0) * x ^ 2 + g (cf f 1 1) * x * y + g (cf f 0 2) * y ^ 2 +
      g (cf f 1 0) * x + g (cf f 0 1) * y + g (cf f 0 0) := by
  rw [eval₂_eq', Finset.sum_subset (supp_sub f hf)]
  · rw [Finset.sum_image mono_inj]
    simp [pairs, cf, Fin.prod_univ_two, mono_apply0, mono_apply1]
    ring
  · intro s _ hs
    rw [notMem_support_iff.mp hs, map_zero, zero_mul]

theorem aeval_deg2 {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) ℤ)
    (hf : f.totalDegree ≤ 2) (x y : R) :
    aeval ![x, y] f = (cf f 2 0 : R) * x ^ 2 + (cf f 1 1 : R) * x * y + (cf f 0 2 : R) * y ^ 2 +
      (cf f 1 0 : R) * x + (cf f 0 1 : R) * y + (cf f 0 0 : R) := by
  rw [aeval_def, eval₂_deg2 _ f hf]
  simp only [eq_intCast]

theorem eval_deg2 (f : MvPolynomial (Fin 2) ℤ) (hf : f.totalDegree ≤ 2) (x y : ℤ) :
    eval ![x, y] f = cf f 2 0 * x ^ 2 + cf f 1 1 * x * y + cf f 0 2 * y ^ 2 +
      cf f 1 0 * x + cf f 0 1 * y + cf f 0 0 := by
  have h := eval₂_deg2 (RingHom.id ℤ) f hf x y
  simpa using h

end
end CDB
