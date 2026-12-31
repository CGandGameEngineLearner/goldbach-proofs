-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Curve.Defs
import GaussianModel.MaassForms.RichFields.CompleteLattice

noncomputable section
namespace Maass.Line
open GaussianFoundations Filter Topology
variable {k : Lin} [Tensor k] [Complete k] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P]

variable (k G P) in
abbrev Problem := Set (Divisor G P × k.Sub Unit)

variable (C : Curve k G P) (T : Frame k G P) (M : Problem k G P)

def sol : k.Sub Unit := T.K 0 ⊓ ⨅ m ∈ M, T.K m.1 ⊔ m.2

def MarksOn (R : Set Site) (M : Problem k G P) : Prop := ∀ m ∈ M, On R m.2

@[irreducible] def count (D : ℝ) : ℝ := sSup {r | ∃ T ∈ C.frames, T.width = D ∧ MarksOn T.sitesᶜ M ∧ rk (sol T M) / T.unit = r}

def excess (D : ℝ) (E : Divisor G P) (Y : k.Sub Unit) : ℝ := count C M D - count C (insert (E, Y) M) D

def step (D : ℝ) (u : P) : k.Sub Unit := sInf {Y | ∃ E : Divisor G P, 0 < E u ∧ excess C M D E Y = 0}

def Off (A : Divisor G P) (u : P) : Prop := ∀ᶠ g : G in 𝓝 1, A (g • u) = 0

def Multiplies : Prop := ∀ (α : Profile G) (D D' : ℝ) (R : Set Site), 0 < D → D < D' → R.Countable →
  ∃ T ∈ C.frames, ∃ T' ∈ C.frames, ∃ (X : Frame k G P) (U : k.Sub Unit), T.width = D ∧ T'.width = D' ∧ X.width = D' - D ∧
    Disjoint T.sites R ∧ Disjoint T'.sites R ∧ Disjoint T.sites T'.sites ∧ X.sites = T'.sites ∧ X.unit = T'.unit ∧ (∀ A, X.K A = X.K 0 ⊓ T'.K A) ∧
    On T.sites U ∧ U ⊓ T'.K 0 ⊓ T.D T' α = ⊥ ∧ ∀ A A' B, Margin α A B → T.K B ⊓ X.K A' ≤ U ⊓ T'.K (A + A') ⊔ T.D T' α

end Maass.Line
