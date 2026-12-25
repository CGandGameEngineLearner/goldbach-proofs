import Conjectures.Goldbach.DswBreachCut.TypeCount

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

theorem residual_total (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v H c d E : ℕ} {W T h : F[X]} {a : F},
      Parameters n u v H c d W.natDegree T.natDegree E →
      η*n ≤ E → T.Monic → W.Monic → a ≠ 0 → h ≠ 0 → h-C (1-a)*X^n ∈ dswV F n →
      IsCoprime h W →
      ∀ g : M F c → ℂ, (∀ A, ‖g A‖ ≤ 1) →
        ‖∑ B ∈ large (h*W) n u (cutoff n v E),
          (DswBreach.residual (boundary n u v) (shape B):ℂ) * kernel c d H W T h g B‖ ≤
          ((n:ℝ)+2)^10 * ((1+2^10*2^10) *
            (2^10 * ((Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(n-u+c)))) := by
  filter_upwards [type_estimate F ho hη] with n hest
  intro u v H c d E W T h a p he ht hw ha hh hs hc g hg
  have hu : u ≤ n := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := p.region
    omega
  have hcard : ((shapes n u (cutoff n v E)).card:ℝ) ≤ ((n:ℝ)+2)^10 := by
    exact_mod_cast ((card_filter_le _ _).trans (lists_card n 10) :
      (shapes n u (cutoff n v E)).card ≤ (n+2)^10)
  rw [split_shapes hu (bounds p.region).2.2.1 _ (fun ds =>
    (DswBreach.residual (boundary n u v) ds:ℂ)) (kernel c d H W T h g)]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun ds hm => ?_
  obtain ⟨_,hd,hds⟩ := mem_filter.mp hm
  by_cases hr : DswBreach.residual (boundary n u v) ds = 0
  · rw [hr,Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  have hv := hest p he ht hw ha hh hs hc ds hd hds hr g hg
  rw [show ds.sum = n-u by omega] at hv
  exact mul_le_mul (residual_cost _ (ten p.region hd hds).1) hv (norm_nonneg _) (by positivity)


end DswBreach.Types
