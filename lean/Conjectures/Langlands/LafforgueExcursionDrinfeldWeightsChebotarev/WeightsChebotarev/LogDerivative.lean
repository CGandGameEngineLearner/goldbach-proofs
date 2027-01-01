
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring


/-! Formal zeta functions. The logarithmic derivative determines a unit
with constant coefficient one, with no convergence assumptions. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Artin
open PowerSeries
abbrev Series := ℂ⟦X⟧ˣ

def ghost (f : Series) (n : ℕ) : ℂ :=
  coeff n (X * (derivative (f.val) * (f⁻¹).val))

theorem ghost_one (n : ℕ) : ghost 1 n = 0 := by simp [ghost]

theorem ghost_mul (f g : Series) (n : ℕ) : ghost (f*g) n = ghost f n + ghost g n := by
  have he : derivative ((f*g).val) * ((f*g)⁻¹).val =
      derivative f.val * (f⁻¹).val + derivative g.val * (g⁻¹).val := by
    rw [Units.val_mul, Derivation.leibniz, mul_inv_rev, Units.val_mul, smul_eq_mul, smul_eq_mul]
    calc
      _ = derivative f.val * (f⁻¹).val * (g.val * (g⁻¹).val) +
          derivative g.val * (g⁻¹).val * (f.val * (f⁻¹).val) := by ring
      _ = _ := by simp
  unfold ghost
  rw [he, mul_add, map_add]

theorem ghost_inv (f : Series) (n : ℕ) : ghost f⁻¹ n = -ghost f n := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ghost_mul, inv_mul_cancel, ghost_one]

theorem ghost_pow (f : Series) (d n : ℕ) : ghost (f ^ d) n = d * ghost f n := by
  induction d with
  | zero => simp [ghost_one]
  | succ d ih => rw [pow_succ, ghost_mul, ih, Nat.cast_succ, add_mul, one_mul]

theorem ghost_prod {ι : Type*} (s : Finset ι) (F : ι → Series) (n : ℕ) :
    ghost (∏ i ∈ s, F i) n = ∑ i ∈ s, ghost (F i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ghost_one]
  | @insert a s ha ih => rw [Finset.prod_insert ha, ghost_mul, ih, Finset.sum_insert ha]

theorem constant_ghost {f : Series} (h : ∀ n : ℕ, 0 < n → ghost f n = 0) :
    derivative f.val = 0 := by
  have he : derivative f.val * (f⁻¹).val = 0 := by
    ext n
    simpa only [ghost, coeff_succ_X_mul, map_zero] using h (n+1) (Nat.succ_pos _)
  simpa [mul_assoc] using congrArg (· * f.val) he

theorem ghost_ext {f g : Series} (h₀ : constantCoeff f.val = constantCoeff g.val)
    (h : ∀ n : ℕ, 0 < n → ghost f n = ghost g n) : f = g := by
  apply mul_inv_eq_one.mp
  apply Units.ext
  apply derivative.ext
  · rw [constant_ghost (fun n hn => by rw [ghost_mul, ghost_inv, h n hn, add_neg_cancel]),
      Units.val_one, derivative_one]
  rw [Units.val_mul, map_mul, h₀, ← map_mul, Units.mul_inv, Units.val_one]

theorem geometric (α : ℂ) :
    (1 - C α * X) * mk (fun n => α ^ n) = 1 := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_C_mul, coeff_succ_X_mul, pow_succ']

def factor (α : ℂ) : Series := Units.mkOfMulEqOne _ _ (geometric α)

@[simp] theorem factor_const (α : ℂ) : constantCoeff (factor α).val = 1 := by
  change constantCoeff (1 - C α * X) = 1
  simp

theorem ghost_factor (α : ℂ) {n : ℕ} (hn : 0 < n) : ghost (factor α) n = -(α ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
    change coeff (n+1) (X * (derivative (1-C α*X) * mk (fun i => α ^ i))) = _
    rw [coeff_succ_X_mul, map_sub, derivative_one, derivative_C_mul_X, zero_sub,
      neg_mul, map_neg, coeff_C_mul, coeff_mk, pow_succ']

/-- Signed factorization. A denominator contributes positively. -/
def rationalL {r p : ℕ} (roots : Fin r → ℂ) (poles : Fin p → ℂ) : Series :=
  (∏ a, factor (roots a)) * (∏ b, factor (poles b))⁻¹

theorem rational_const {r p : ℕ} (roots : Fin r → ℂ) (poles : Fin p → ℂ) :
    constantCoeff (rationalL roots poles).val = 1 := by
  have h (d : ℕ) (w : Fin d → ℂ) : constantCoeff (∏ a, factor (w a)).val = 1 := by
    change constantCoeff ((Units.coeHom ℂ⟦X⟧) (∏ a, factor (w a))) = 1
    simp [map_prod]
  unfold rationalL
  rw [Units.val_mul, map_mul, h, one_mul]
  have e := congrArg constantCoeff (Units.mul_inv (∏ a, factor (poles a)))
  rwa [map_mul, h, one_mul, map_one] at e

theorem powerSums {r p : ℕ} (roots : Fin r → ℂ) (poles : Fin p → ℂ)
    {n : ℕ} (hn : 0 < n) :
    ghost (rationalL roots poles) n = (∑ b, poles b ^ n) - ∑ a, roots a ^ n := by
  rw [rationalL, ghost_mul, ghost_inv, ghost_prod, ghost_prod]
  simp only [ghost_factor _ hn, Finset.sum_neg_distrib, neg_neg]
  ring
end LanglandsGaloisGeo.WeightsChebotarev.Artin
