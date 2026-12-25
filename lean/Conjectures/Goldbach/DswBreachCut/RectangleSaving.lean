import Conjectures.Goldbach.DswBreachCut.Saving

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Types
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}

open OddTwin.AsymmetricRough
variable {α β : Multiset ℕ} {P U : F[X]}


variable {ε x X₀ y Y₁ : ℝ}

def targetScale (n y : ℕ) (h : F[X]) (ε : ℝ) :=
  ε * (Fintype.card F:ℝ)^n * ((y:ℝ)+1)^2 * dswDensity F y h / (n:ℝ)^2

lemma budget_saving (F : Type) [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F)
    (he : 0 < ε) (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ y ≤ n, ∀ h : F[X], errBudget F n η ≤ targetScale n y h ε := by
  have hq' : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  filter_upwards [exp_saving hq'
    (by positivity : 0 < ε * (1/3:ℝ)^(Fintype.card F+3)) hp,eventually_ge_atTop 1] with n hb hn
  intro y hy h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd := hb.trans (mul_le_mul_of_nonneg_left (density_cost hq hy h) he.le)
  have hc := mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ (Fintype.card F:ℝ)^n)
  unfold targetScale errBudget errorScale
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n+1)
  exact le_trans (le_of_eq (by ring)) (le_trans hc (le_of_eq (by ring)))

lemma interval_le (n : ℕ) (x X₀ : ℝ) : ((interval n x X₀).card:ℝ) ≤ n+1 := by
  exact_mod_cast ((card_filter_le _ _).trans_eq (card_range (n+1)) :
    (interval n x X₀).card ≤ n+1)

def errors (n : ℕ) (x X₀ y Y₁ η : ℝ) (h : F[X])
    (b : ∀ u v : ℕ, Weights F n u v) :=
  ∑ v ∈ interval n y Y₁, ∑ u ∈ interval n x X₀,
    ‖discrepancy h n u v (level η n) (b u v)‖

theorem rectangle_errors (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    (hq : 3 ≤ Fintype.card F) (h₁ : X₀ < y) (h₂ : 5*Y₁+2*X₀ < 3)
    (h₃ : 14*x+8*y > 9) (h₄ : x+6*y > 3) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ y₀ ≤ n, ∀ {h : F[X]} {a : F},
        a ≠ 0 → h ≠ 0 → h-C (1-a)*X^n ∈ dswV F n →
        ∀ b : ∀ u v : ℕ, Weights F n u v,
          errors n x X₀ y Y₁ η h b ≤ targetScale n y₀ h ε := by
  obtain ⟨η,hη,hr⟩ := all_regions (margin_pos h₁ h₂ h₃ h₄)
  refine ⟨η,hη,fun ε he => ?_⟩
  filter_upwards [hr,discrepancy_le F ho hη,budget_saving F hq he hη] with n hp hd hb
  intro y₀ hy h a ha hh hs b
  apply le_trans _ (hb y₀ hy h)
  have hz := scale_nn F n η
  have hc := cost_nn n
  have hn : 0 ≤ perSlice n := by unfold perSlice;positivity
  rw [errBudget,pow_two,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (interval_le n y Y₁) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun v hv => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (interval_le n x X₀) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun u hu =>
    hd (hp v hv u hu) (Nat.le_ceil _) ha hh hs (b u v)


end DswBreach.Types
