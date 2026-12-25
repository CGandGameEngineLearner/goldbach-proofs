import Conjectures.Goldbach.DswBreachCut.SieveCost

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

def resHeight (n u v w l : ℕ) := n+w+l-(u+v)

lemma res_params (hr : Region n u v (2*E)) (hw : w ≤ E) (hl : l ≤ E) :
    Parameters n u v (resHeight n u v w l) (n-v) (u-w) w l E ∧
      (n-u+(n-v))+(w+l) = n+resHeight n u v w l := by
  refine ⟨⟨hr,hw,hl,?_,?_,?_⟩,?_⟩ <;>
    (obtain ⟨h1,h2,h3,h4,h5⟩ := hr; try unfold resHeight)
  all_goals omega

def residualBox (n u v E : ℕ) (h : F[X]) (g : F[X] → F[X] → M F (n-v) → ℂ) :=
  box F E (fun W T => if IsCoprime h W then
    let H := resHeight n u v W.natDegree T.natDegree
    let K := kernel (n-v) (u-W.natDegree) H W T h (g W T)
    adjust F H ((∑ B ∈ large (h*W) n u (cutoff n v E), dswMu F B * K B) -
      ∑ B ∈ large (h*W) n u (cutoff n v E), mainWeight (boundary n u v) B * K B)
    else 0)

def resCost (n : ℕ) := ((n:ℝ)+2)^10 * ((1+2^10*2^10)*2^10)

theorem residualBox_le (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v E : ℕ} {h : F[X]} {a : F},
      Region n u v (2*E) → η*n ≤ E → a ≠ 0 → h ≠ 0 → h-C (1-a)*X^n ∈ dswV F n →
      ∀ g : F[X] → F[X] → M F (n-v) → ℂ, (∀ W T A, ‖g W T A‖ ≤ 1) →
        ‖residualBox n u v E h g‖ ≤ ((E:ℝ)+1)^2 * (resCost n * errorScale F n η) := by
  filter_upwards [mobius_cut F ho hη] with n hest
  intro u v E h a p he ha hh hs g hg
  apply box_le
  intro W T hW hT hw ht
  split
  · rename_i hc
    obtain ⟨hp,hd⟩ := res_params p hw ht
    have H := hest hp he hT hW ha hh hs hc (g W T) (hg W T)
    apply adjust_le F hd
    apply H.trans
    unfold resCost
    exact le_of_eq (by ring)
  rw [norm_zero,mul_zero]
  unfold resCost errorScale
  positivity


end DswBreach.Types
