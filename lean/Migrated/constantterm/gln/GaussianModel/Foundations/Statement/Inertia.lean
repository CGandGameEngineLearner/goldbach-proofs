-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Operators
import GaussianModel.Foundations.Galois.Cocycle.Main
import GaussianModel.Foundations.CompactLieGroups.Defs

noncomputable section
namespace GaussianFoundations.Inertia
open GaussianFoundations.Galois GaussianFoundations.Lie PowerSeries Filter Topology
open Laurent (Op)
open scoped LaurentSeries

section
variable (F L : Lin) [Sited F] [Sited L]

class Rich : Prop where
  out : (⊤ : SubField F).Rich

variable {F} in
def OnConstant (x : (Op F)⸨X⸩) : Prop := ∀ (g : Equiv.Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ ε > 0,
  ∃ (θ e : Op F) (a b : (Op F)⸨X⸩), IsUnit θ ∧ On Rᶜ θ.graph ∧ ‖e‖ < ε ∧
    ∀ i, θ * x.coeff i - g • x.coeff i * θ = (a * HahnSeries.C e * b).coeff i

def laurent : Subring (Op F)⸨X⸩ := .closure {x | OnConstant x}

structure LaurentField where
  op : laurent F →+* Op L
  rank (x : laurent F) (a : Op F) : x.1 = HahnSeries.C a → ‖op x‖ = ‖a‖
  copy (g : Equiv.Perm Site) (x y : laurent F) : (∀ i, y.1.coeff i = g • x.1.coeff i) → op y = g • op x

variable {F L} (T : LaurentField F L) {k : Type} [Field k]

def LaurentField.field : SubField L := ⨆ x, .single (T.op x).graph

def LaurentField.Gives (x : (Op F)⸨X⸩) (y : Op L) : Prop := ∃ h, T.op ⟨x, h⟩ = y

def HasPoles (D : ℕ) (x : laurent F) : Prop := ∀ i < (-D : ℤ), x.1.coeff i = 0

end

end GaussianFoundations.Inertia
