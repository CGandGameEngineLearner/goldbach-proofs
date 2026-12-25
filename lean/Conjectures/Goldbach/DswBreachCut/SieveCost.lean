import Conjectures.Goldbach.DswBreachCut.Smooth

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

def errorScale (F : Type) [Fintype F] (n : ℕ) (η : ℝ) :=
  (Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^n

def adjust (F : Type) [Fintype F] (H : ℕ) (x : ℂ) :=
  x / (Fintype.card F:ℂ)^H

lemma adjust_le {x : ℂ} {C₀ : ℝ} (F : Type) [Field F] [Fintype F]
    (he : k+(w+l)=n+H)
    (hx : ‖x‖ ≤ C₀*((Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^k)) :
    (Fintype.card F:ℝ)^(w+l) * ‖adjust F H x‖ ≤ C₀ * errorScale F n η := by
  have hq : 0 < (Fintype.card F:ℝ) := by positivity
  rw [adjust,norm_div,norm_pow,Complex.norm_natCast,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hx (by positivity)).trans
  unfold errorScale
  rw [mul_comm ((Fintype.card F:ℝ)^(w+l)),mul_assoc,mul_assoc,← pow_add,he,pow_add]
  exact le_of_eq (by ring)

def box (F : Type) [Field F] [Fintype F] (E : ℕ)
    (f : F[X] → F[X] → ℂ) : ℂ :=
  ∑ w ∈ range (E+1), ∑ l ∈ range (E+1),
    ∑ W : M F w, ∑ T : M F l, f W.val T.val

lemma box_le {C₀ : ℝ} (f : F[X] → F[X] → ℂ)
    (hf : ∀ W T, W.Monic → T.Monic → W.natDegree ≤ E → T.natDegree ≤ E →
      (Fintype.card F:ℝ)^(W.natDegree+T.natDegree) * ‖f W T‖ ≤ C₀) :
    ‖box F E f‖ ≤ ((E:ℝ)+1)^2 * C₀ := by
  have hq : 0 < (Fintype.card F:ℝ) := by positivity
  have he : ((E:ℝ)+1)^2 * C₀ = ∑ _w ∈ range (E+1), ∑ _l ∈ range (E+1), C₀ := by
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_two,mul_assoc]
  rw [he,box]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w hw =>
    (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_))
  have hs : (∑ _W : M F w, ∑ _T : M F l, C₀ / (Fintype.card F:ℝ)^(w+l)) = C₀ := by
    rw [sum_const,sum_const,card_univ,card_univ,card_M,card_M,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_pow,pow_add,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rw [← hs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun W _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun T _ => ?_))
  rw [le_div_iff₀ (by positivity),mul_comm]
  have ht := hf W.val T.val W.property.1 T.property.1
    (by rw [W.property.2];exact Nat.le_of_lt_succ (mem_range.mp hw))
    (by rw [T.property.2];exact Nat.le_of_lt_succ (mem_range.mp hl))
  rw [W.property.2,T.property.2] at ht
  exact ht


end DswBreach.Types
