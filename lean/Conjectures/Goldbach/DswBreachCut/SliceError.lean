import Conjectures.Goldbach.DswBreachCut.SliceRegion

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


open DswBreach.Affine (cutoff)

def perSlice (n : ℕ) := ((n:ℝ)+1)^2 * (resCost n+2*(n+1:ℝ))
def errBudget (F : Type) [Fintype F] (n : ℕ) (η : ℝ) :=
  ((n:ℝ)+1)^2 * (perSlice n * errorScale F n η)

structure Weights (F : Type) [Field F] (n u v : ℕ) where
  g : F[X] → F[X] → M F (n-v) → ℂ
  f : ℕ → F[X] → F[X] → M F u × M F (n-v) → ℂ
  hg : ∀ W T A, ‖g W T A‖ ≤ 1
  hf : ∀ z W T i, ‖f z W T i‖ ≤ 1

def discrepancy (h : F[X]) (n u v E : ℕ) (b : Weights F n u v) :=
  residualBox n u v E h b.g +
    2 * ∑ z ∈ Icc (cutoff n v E) (boundary n u v), smoothBox n u v E z h (b.f z)

lemma short_card (p : Region n u v (2*E)) :
    ((Icc (cutoff n v E) (boundary n u v)).card : ℝ) ≤ n+1 := by
  have ht := (bounds p).1
  have hc : (Icc (cutoff n v E) (boundary n u v)).card ≤ n+1 := by
    rw [Nat.card_Icc]
    omega
  exact_mod_cast hc

lemma scale_nn (F : Type) [Fintype F] (n : ℕ) (η : ℝ) : 0 ≤ errorScale F n η := by
  unfold errorScale
  positivity

lemma cost_nn (n : ℕ) : 0 ≤ resCost n := by
  unfold resCost
  positivity

theorem discrepancy_le (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v E : ℕ} {h : F[X]} {a : F},
      Region n u v (2*E) → η*n ≤ E → a ≠ 0 → h ≠ 0 → h-C (1-a)*X^n ∈ dswV F n →
      ∀ b : Weights F n u v, ‖discrepancy h n u v E b‖ ≤ perSlice n * errorScale F n η := by
  filter_upwards [residualBox_le F ho hη,smoothBox_le F ho hη] with n hres hsm
  intro u v E h a p he ha hh hs b
  have hn : (E:ℝ)+1 ≤ n+1 := by
    obtain ⟨h1,h2,h3,h4,h5⟩ := p
    exact_mod_cast (show E+1 ≤ n+1 by omega)
  have hq := scale_nn F n η
  have hr := cost_nn n
  have hb := (hres p he ha hh hs b.g b.hg).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2) (by positivity))
  rw [discrepancy]
  apply (norm_add_le ..).trans
  rw [norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  have hw : ‖∑ z ∈ Icc (cutoff n v E) (boundary n u v), smoothBox n u v E z h (b.f z)‖ ≤
      (n+1:ℝ) * (((n:ℝ)+1)^2 * errorScale F n η) := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (short_card p) (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨hx,hy⟩ := mem_Icc.mp hz
    exact (hsm p hx hy he ha hh hs (b.f z) (b.hf z)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2) hq)
  apply (add_le_add hb (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))).trans
  unfold perSlice
  exact le_of_eq (by ring)


end DswBreach.Types
