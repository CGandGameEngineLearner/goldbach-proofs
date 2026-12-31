-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.UnramifiedCharacters
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement

open Complex MeasureTheory Filter Matrix
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open QuaternionForms.WeilReal (phase pos)
open Automorphic (IsChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Conv
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.ClassicalNewforms.X
variable {p : Nat.Primes} {d : ℕ} {F G : LG p → ℂ} {β : Multiset ℂ}

theorem unram (hF : IsChar d F) (h : Means F β) (c : β.card = d) : Semi F β ∧ ∀ z ∈ β, ‖z‖ = 1 := by
  let n : ℂ → ℕ := fun z => ⌊-2 * Real.logb (p : ℕ) ‖z‖⌋₊
  have e : ∀ γ : Multiset ℂ, (γ.map (sp (p : ℕ) 0 1)).sum = (γ.card + (γ.map n).sum : ℕ) := fun γ => by
    induction γ using Multiset.induction_on with
    | empty => simp
    | cons a γ ih =>
      have : sp (p : ℕ) 0 1 a = n a + 1 := by simp [sp, spinChar, n]
      rw [Multiset.map_cons, Multiset.sum_cons, ih, this]; simp; ring
  have l := norm_integral_le_of_norm_le_const (μ := prob (WeilGroup.inertia p)) (Eventually.of_forall fun τ => hF.norm_le (τ, 1))
  rw [Mass.zero hF h 1, e, c, Complex.norm_natCast, probReal_univ, mul_one, Nat.cast_le] at l
  have z : (β.map n).sum = 0 := by omega
  refine ⟨(s_semi p d F β hF).1.2 ⟨h, by rw [e, z, c, add_zero]⟩, fun x m => ?_⟩
  obtain ⟨k, hk⟩ := h.1 x m
  have := Multiset.sum_eq_zero_iff.1 z _ (Multiset.mem_map_of_mem n m)
  have h1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  simp only [n] at this
  rw [hk, Real.logb_rpow (by linarith) h1.ne', show -2 * (-(k : ℝ) / 2) = k by ring, Nat.floor_natCast] at this
  simp [hk, this]

theorem good {x : ℂ} (hG : IsChar 1 G) (g : Means G {x}) (h : Means F β) :
    Means (G * F) (β.map (x * ·)) ∧ swanIntegral (WeilGroup.inertia p) (G * F) = swanIntegral (WeilGroup.inertia p) F := by
  obtain ⟨s, n⟩ := unram hG g rfl
  have n := n x (by simp)
  refine ⟨⟨fun z m => ?_, fun y k e => ?_⟩, ?_⟩
  · obtain ⟨z, m', rfl⟩ := Multiset.mem_map.1 m
    simpa [n] using h.1 z m'
  · rw [mean_mul (Semi.coset s y e), s.2 y k e, h.2 y k e, Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 2; ext z
    simp [sp, n, spinChar_zero, mul_div_assoc, mul_pow, mul_assoc]
  · rw [swan_eq_mul_of_inertia (G := F) 1 fun τ m => by simpa [hG.map_one] using congrArg (· * F (τ, 1)) (Semi.coset s 1 (n := 0) rfl τ m), one_mul]

theorem bad (hF : IsChar d F) (s : Semi F β) (g : Means G 0) :
    Means (G * F) 0 ∧ swanIntegral (WeilGroup.inertia p) (G * F) = d * swanIntegral (WeilGroup.inertia p) G := by
  rw [mul_comm G]
  refine ⟨⟨g.1, fun y k e => ?_⟩, swan_eq_mul_of_inertia _ fun τ m => ?_⟩
  · rw [mean_mul (Semi.coset s y e), g.2 y k e]; simp
  · simpa [hF.map_one] using congrArg (· * G (τ, 1)) (Semi.coset s 1 (n := 0) rfl τ m)

theorem prod_fact {N : ℕ} (h : N ≠ 0) : ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (N.factorization p : ℝ) = N := by
  simp only [Real.rpow_natCast]
  refine (finprod_subtype_eq_finprod_cond (f := fun p : ℕ => (p : ℝ) ^ N.factorization p) Nat.Prime).trans ?_
  rw [finprod_cond_eq_prod_of_cond_iff _ (t := N.primeFactors) fun {x} m => ⟨fun _ => Finsupp.mem_support_iff.2 fun z => m (by rw [z, pow_zero]), Nat.prime_of_mem_primeFactors⟩]
  exact_mod_cast Nat.prod_factorization_pow_eq_self h

end GeneralLinearForms.ClassicalNewforms.Conv
