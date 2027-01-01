import Conjectures.EdgePublic.FerroTrueOrbitDensity.PatchDiagonal

noncomputable section
namespace FTOD.Patch
open Pack Finset
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ}

def Playback (H : M l) (T : ℝ) (Z Q R : ℝ → M l) : Prop :=
  Evolution T (fun t => H + Z t) Q R ∧ Q 0 = 1

def LegalDrive (z : Plan l → ℝ → M l) : Prop :=
  ∀ {g : ℝ} {D : Finset (X l)} {p : Plan l}, Legal g D p →
    ∀ t ∈ Set.Ico 0 (duration p), Kick g D (z p t)

def PlayDrive (z : Plan l → ℝ → M l) : Prop :=
  ∀ {g : ℝ} {D : Finset (X l)} {p : Plan l}, Legal g D p →
    ∀ (H : M l) (E : Finset (X l)), D ⊆ E → Supported E H →
    ∃ Q R, Playback H (duration p) (z p) Q R ∧ Q (duration p) = run H p ∧
      ∀ t ∈ Set.Icc 0 (duration p), Supported E (Q t) ∧ Supported E (R t)

def JointDrive (z : Plan l → ℝ → M l) : Prop :=
  ∀ {J : Type} (I : Finset J) {g T : ℝ}, 0 ≤ g → 0 ≤ T →
    ∀ (D : J → Finset (X l)) (p : J → Plan l),
    (∀ i ∈ I, Legal g (D i) (p i)) →
    (∀ i ∈ I, duration (p i) = T) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j)) →
    ∃ Q R, Playback (ham g univ) T (fun t => ∑ i ∈ I, z (p i) t) Q R ∧ Lee.Heat (Q T)

end FTOD.Patch
