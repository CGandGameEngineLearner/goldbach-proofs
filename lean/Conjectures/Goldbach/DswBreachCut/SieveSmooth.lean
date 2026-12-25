import Conjectures.Goldbach.DswBreachCut.SieveResidual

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

def smallPrimesAt (h : F[X]) (z : ℕ) :=
  univ.filter fun P : M F z => Irreducible P.val ∧ IsCoprime P.val h

lemma smallPrimesAt_ok {j : ℕ} (h : F[X]) (hz : j ≤ z) :
    Overlap.admissible (smallPrimesAt h z) j h := by
  intro P hp
  obtain ⟨_,hi,hc⟩ := mem_filter.mp hp
  refine ⟨hc,?_⟩
  intro G hG hne
  obtain ⟨hm,hd⟩ := (mem_monicDivisors_iff P.property.1.ne_zero).mp hG
  have hu : ¬ IsUnit G :=
    fun h => hne (eq_of_monic_of_associated hm monic_one (associated_one_iff_isUnit.mpr h))
  rw [eq_of_monic_of_associated P.property.1 hm ((hi.dvd_iff.mp hd).resolve_left hu) |>.symm,
    P.property.2]
  exact hz

def smoothBox (n u v E z : ℕ) (h : F[X]) (g : F[X] → F[X] → M F u × M F (n-v) → ℂ) :=
  box F E (fun W T => if IsCoprime h W then
    adjust F (height u v z W.natDegree T.natDegree)
      (smooth n u v z (n-v) (smallPrimesAt h z) W T h (g W T))
    else 0)

lemma smooth_size (hr : Region n u v (2*E)) (hw : w ≤ E) (hl : l ≤ E)
    (hz : cutoff n v E ≤ z) :
    (n-v)+v=n ∧ (z+u+(n-v))+(w+l)=n+height u v z w l := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  unfold height cutoff at *
  constructor <;> omega

theorem smoothBox_le (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v E z : ℕ} {h : F[X]} {a : F},
      Region n u v (2*E) → cutoff n v E ≤ z → z ≤ boundary n u v →
      η*n ≤ E → a ≠ 0 → h ≠ 0 → h-C (1-a)*X^n ∈ dswV F n →
      ∀ g : F[X] → F[X] → M F u × M F (n-v) → ℂ, (∀ W T i, ‖g W T i‖ ≤ 1) →
        ‖smoothBox n u v E z h g‖ ≤ ((E:ℝ)+1)^2 * errorScale F n η := by
  filter_upwards [smooth_estimate F ho hη] with n hest
  intro u v E z h a p hz hz' he ha hh hs g hg
  apply box_le
  intro W T hW hT hw ht
  split
  · rename_i hc
    obtain ⟨hc',hd⟩ := smooth_size p hw ht hz
    have H := hest p hw ht hc' hz hz' he hT hW ha hh hs hc (smallPrimesAt_ok h hz)
      (g W T) (fun i _ => hg W T i)
    simpa only [one_mul] using adjust_le (C₀ := 1) (η := η) F hd (by rw [one_mul];exact H :
      ‖smooth n u v z (n-v) (smallPrimesAt h z) W T h (g W T)‖ ≤
        1*((Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(z+u+(n-v))))
  rw [norm_zero,mul_zero]
  unfold errorScale
  positivity


end DswBreach.Types
