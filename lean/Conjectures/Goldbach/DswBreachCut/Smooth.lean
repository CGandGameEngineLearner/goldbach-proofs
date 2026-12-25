import Conjectures.Goldbach.DswBreachCut.MobiusCut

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

def freeDegree (n u z w : ℕ) := n-(z+u+w)
def height (u v z w l : ℕ) := z+u+w+l-v

lemma smooth_slot (hr : Region n u v (2*E)) (hw : w ≤ E) (hl : l ≤ E) (hc : c+v=n)
    (hz : cutoff n v E ≤ z) (hz' : z ≤ boundary n u v) :
    Slot n u (v-l) z u (height u v z w l) c w E ∧ l+c = n-(v-l) ∧
      l+c+(v-l)=n ∧ z+u+w+freeDegree n u z w=n ∧
      Overlap.threshold n (v-l) E ≤ cutoff n v E := by
  have hr' := Affine.region_shift hr hl
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  unfold height freeDegree Overlap.threshold cutoff boundary at *
  exact ⟨⟨hr',hw,⟨by omega,by omega⟩,by omega,
    Or.inr ⟨rfl,by omega,by omega⟩⟩,by omega,by omega,by omega,by omega⟩

lemma outer_eq (ha : a ≠ 0) (W h : F[X]) (u c : ℕ) :
    Transfer.outer u c W (Affine.backwards a h) = Transfer.outer u c W h := by
  unfold Transfer.outer
  congr 1
  apply filter_congr
  intro J _
  rw [IsCoprime.mul_right_iff,IsCoprime.mul_right_iff,isCoprime_comm,
    Affine.shift_left ha,isCoprime_comm]

def smooth (n u v z c : ℕ) (S : Finset (M F z)) (W T h : F[X])
    (g : M F u × M F c → ℂ) : ℂ :=
  ∑ i ∈ Transfer.outer u c W h, g i *
    ∑ P ∈ S, Fourth.centered (freeDegree n u z W.natDegree) (height u v z W.natDegree T.natDegree)
      (T*i.2.val) h (P.val*W) i.1.val

theorem smooth_estimate (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v z c E : ℕ} {W T h : F[X]} {a : F} {S : Finset (M F z)},
      Region n u v (2*E) → W.natDegree ≤ E → T.natDegree ≤ E → c+v=n →
      cutoff n v E ≤ z → z ≤ boundary n u v → η*n ≤ E →
      T.Monic → W.Monic → a ≠ 0 → h ≠ 0 → h-C (1-a)*X^n ∈ dswV F n →
      IsCoprime h W → Overlap.admissible S (cutoff n v E) h →
      ∀ g : M F u × M F c → ℂ, (∀ i ∈ Transfer.outer u c W h, ‖g i‖ ≤ 1) →
        ‖smooth n u v z c S W T h g‖ ≤
          (Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(z+u+c) := by
  filter_upwards [Overlap.progression F ho hη] with n hest
  intro u v z c E W T h a S p hw ht hc hz hz' he hT hW ha hh hs hd had g hg
  obtain ⟨hslot,hc',hv,hu,hj⟩ := smooth_slot p hw ht hc hz hz'
  have hb := hest (Affine.lower_admissible (Affine.shifted ha had) hj) hslot he hc' hT hW
    (Affine.shift_ne ha hh) ((Affine.shift_left ha h).mpr hd)
    (Affine.shift_degree a (Affine.shift_size hs)) g (by rw [outer_eq ha];exact hg)
  rw [outer_eq ha] at hb
  refine le_trans (le_of_eq (congrArg norm ?_)) hb
  refine sum_congr rfl fun i _ => congrArg (g i * ·) (sum_congr rfl fun P _ => ?_)
  exact Affine.entry ha hs hT hW hv hu _ P i.1 i.2


end DswBreach.Types
