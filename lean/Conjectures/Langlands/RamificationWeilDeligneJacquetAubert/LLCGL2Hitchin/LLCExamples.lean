
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCLocalFactors
import Mathlib.RingTheory.RootsOfUnity.Complex


/-! Concrete complex depth-zero parameters and Euler polynomials. -/


noncomputable section
namespace LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
open Polynomial Fintype

variable {q : ℕ} {K : Type*} [Field K]

/-- The equal pair is irreducible as a principal-series label. -/
def equalPrincipal (b : Scale q K) : Principal b := by
  refine ⟨s(1, 1), fun x hx => ?_⟩
  have e := (boundary_iff b 1 1).mp ⟨x, hx⟩
  have ht : (1 : Tame q K) = ur (b.t ^ 2) := by simpa using e
  have h₁ : (1 : Kˣ) = b.t ^ 2 := congrArg Prod.fst ht
  exact b.sep (by rw [← h₁, one_mul])

def scale (q : ℕ) (h : 1 < q) : Scale q ℂ := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  let t : ℂˣ := Units.mk0 (Real.sqrt q : ℂ) (by
    exact_mod_cast (Real.sqrt_pos.mpr hp).ne')
  have hs : t.val ^ 2 = (q : ℂ) := by
    change (Real.sqrt q : ℂ) ^ 2 = _
    exact_mod_cast Real.sq_sqrt hp.le
  refine ⟨t, hs, fun he => ?_⟩
  have h₁ := congrArg Units.val he
  rw [Units.val_mul, Units.val_pow_eq_pow_val, hs, Units.val_one] at h₁
  have h₂ : q * q = 1 := by exact_mod_cast h₁
  exact (Nat.ne_of_gt (one_lt_mul_of_lt_of_le h h.le)) h₂

/-- The eigenvalue exp(2πi/(q²−1)) is never fixed by Frobenius. -/
def primitiveOrbit (q : ℕ) (h : 1 < q) : Orbit q ℂ := by
  have hq : q < q * q - 1 := by
    have h₂ : 2 * q ≤ q * q := Nat.mul_le_mul_right q h
    omega
  have hn : q * q - 1 ≠ 0 := by omega
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (↑(q * q - 1 : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (q * q - 1) := Complex.isPrimitiveRoot_exp _ hn
  let x : ℂˣ := Units.mk0 ζ (hζ.ne_zero hn)
  refine orbit x ?_ ?_
  · apply Units.ext
    rw [← pow_mul, Units.val_pow_eq_pow_val]
    change ζ ^ (q * q) = ζ
    calc
      _ = ζ ^ (q * q - 1 + 1) := by congr 1; omega
      _ = ζ := by rw [pow_succ, hζ.pow_eq_one, one_mul]
  · intro e
    have he : ζ ^ q = ζ ^ 1 := by
      rw [pow_one]
      exact (Units.val_pow_eq_pow_val x q).symm.trans (congrArg Units.val e)
    exact h.ne' (hζ.pow_inj hq (lt_trans h hq) he)

theorem formulas (b : Scale q K) (G : GaussData q K) (hg : G.wild = 0) (o : Orbit q K) :
    labelLInv G (.principal (equalPrincipal b)) = (1 - X) ^ 2 ∧
    labelEpsilon G (.principal (equalPrincipal b)) = 1 ∧
    labelLInv G (.steinberg (b := b) 1) = 1 - C (b.t⁻¹).val * X ∧
    labelEpsilon G (.steinberg (b := b) 1) = -C b.t.val * X ∧
    labelLInv G (.cuspidal (b := b) (1, o)) = 1 ∧
    labelEpsilon G (.cuspidal (b := b) (1, o)) = -C (G.extension o) * X ^ 2 := by
  have hc : conductor G 1 = 0 := by simp [conductor, hg]
  change euler G 1 * euler G 1 = _ ∧ tate G 1 * tate G 1 = _ ∧ _
  simp [labelLInv, labelEpsilon, euler, tate, ur, hc, extConductor, hg, sq]

theorem allFamilies (b : Scale q K) (G : GaussData q K) (π : Label b) (a : Tame q K) :
    (parameterEquiv b).symm ((correspond π).twist a) = π.twist a ∧
    central (π.twist a) = determinant ((correspond π).twist a) ∧
    labelLInv G (π.twist a) = arithmeticLInv b G ((correspond π).twist a) ∧
    labelEpsilon G (π.twist a) = arithmeticEpsilon b G ((correspond π).twist a) := by
  refine ⟨?_, ?_, match_twisted G π a⟩
  · rw [← correspond_twist]
    exact (parameterEquiv b).symm_apply_apply _
  · rw [← correspond_twist, determinant_central]

end LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
