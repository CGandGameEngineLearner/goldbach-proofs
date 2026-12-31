import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.GL2Loci
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Conductor
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.MinimalTwists
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.UnitLayers
import Mathlib.GroupTheory.Commutator.Basic

namespace LanglandsBCKit.LocalInterfaces

/-! Normalization and factor tests for the rank two correspondence.
The Artin map here goes from Weil elements to the multiplicative group.
The image of a geometric Frobenius has valuation exponent one.
The smooth central character is tested on all vectors. -/

noncomputable section
namespace LanglandsBCLocal.GL2

universe u
variable {F W : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Group W] [TopologicalSpace W] [IsTopologicalGroup W]

structure ArtinLaws (degree : W →* Multiplicative ℤ) (frobenius : W) (invArt : W →* Fˣ) :
    Prop where
  degreeOne : (degree frobenius).toAdd = 1
  inertia : IsCompact (degree.ker : Set W)
  discreteDegree : IsOpen (degree.ker : Set W)
  continuous : Continuous invArt
  openMap : IsOpenMap invArt
  onto : Function.Surjective invArt
  kernel : invArt.ker = (commutator W).topologicalClosure
  normalized : ∀ w : W, ValuativeRel.valuation F (invArt w : F) =
    ValuativeRel.uniformizer F ^ (degree w).toAdd

def Reciprocity (F W : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group W] [TopologicalSpace W] [IsTopologicalGroup W] :=
  {t : (W →* Multiplicative ℤ) × W × (W →* Fˣ) // ArtinLaws t.1 t.2.1 t.2.2}

namespace Reciprocity

variable (R : Reciprocity F W)

abbrev degree : W →* Multiplicative ℤ := R.1.1
abbrev frobenius : W := R.1.2.1
abbrev invArt : W →* Fˣ := R.1.2.2

theorem laws : ArtinLaws R.degree R.frobenius R.invArt := R.2

theorem continuous : Continuous R.invArt := R.laws.continuous

end Reciprocity

abbrev Spectrum (F : Type u) [Field F] [TopologicalSpace F] := Irr.{u,u} (GroupOf F)

abbrev Parameters (R : Reciprocity F W) (q : ℕ) :=
  Weil.Classes R.degree R.frobenius q (ℂ × ℂ)

def arithmeticTwists (R : Reciprocity F W) (q : ℕ) :
    characters Fˣ →* Equiv.Perm (Parameters R q) :=
  (Weil.twistAction _ _ _ _).comp (pullCharacters R.invArt R.continuous)

abbrev AdditiveTest (F : Type u) [Field F] [TopologicalSpace F] :=
  {ψ : characters (Multiplicative F) // ψ ≠ 1}

def Inputs (R : Reciprocity F W) (q : ℕ) :=
  {t : (AdditiveTest F × (Parameters R q → ℕ) × (AdditiveTest F → Parameters R q → ℤ × ℂˣ)) ×
      (Spectrum F → Polynomial ℂ) × (Spectrum F → ℕ) × (AdditiveTest F → Spectrum F → ℤ × ℂˣ) //
    Local.residueSize F = q ∧ ∀ y, (t.2.1 y).eval 0 = 1}

def Factors (W : Type u) :=
  (W → ℂˣ → Prop) × Polynomial ℂ × ℕ × (ℤ × ℂˣ)

namespace Factors

variable {J : Type u} (z : Factors J)

abbrev central : J → ℂˣ → Prop := z.1
abbrev polynomial : Polynomial ℂ := z.2.1
abbrev conductor : ℕ := z.2.2.1
abbrev epsilon : ℤ × ℂˣ := z.2.2.2

end Factors

variable {R : Reciprocity F W} {q : ℕ}

def scalarAction (y : Spectrum F) (z : Fˣ) (a : ℂˣ) : Prop :=
  ∀ X : Irrep.{u,u} (GroupOf F), X.isoClass = y → ∀ v : X.obj.V,
    X.obj.ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) v = (a : ℂ) • v

namespace Inputs

variable (L : Inputs R q)

abbrev psi : AdditiveTest F := L.1.1.1
abbrev swan : Parameters R q → ℕ := L.1.1.2.1
abbrev epsilonWD : AdditiveTest F → Parameters R q → ℤ × ℂˣ := L.1.1.2.2
abbrev inverseL : Spectrum F → Polynomial ℂ := L.1.2.1
abbrev exponent : Spectrum F → ℕ := L.1.2.2.1
abbrev epsilonRep : AdditiveTest F → Spectrum F → ℤ × ℂˣ := L.1.2.2.2

include L in
theorem cardinality : Local.residueSize F = q := L.2.1

theorem normalized (y : Spectrum F) : (L.inverseL y).eval 0 = 1 := L.2.2 y

def galois (x : Parameters R q) : Factors W :=
  ⟨fun w a => Weil.determinant x w = a, Weil.polynomial x, Weil.conductor L.swan x,
    L.epsilonWD L.psi x⟩

def smooth (y : Spectrum F) : Factors W :=
  ⟨fun w => scalarAction y (R.invArt w), L.inverseL y, L.exponent y, L.epsilonRep L.psi y⟩

def Matches (x : Parameters R q) (y : Spectrum F) : Prop :=
  Orbit.tests (arithmeticTwists R q) L.galois x =
    Orbit.tests (determinantTwists F 2) L.smooth y

abbrev MinimalWD := Orbit.Minimal (arithmeticTwists R q) L.galois Factors.conductor
abbrev MinimalRep := Orbit.Minimal (determinantTwists F 2) L.smooth Factors.conductor

abbrev Compatible := Orbit.Compatible (arithmeticTwists R q) L.galois
  (determinantTwists F 2) L.smooth

theorem centralAction {e : Parameters R q ≃ Spectrum F} (h : L.Compatible e)
    (x : Parameters R q) (w : W) :
    scalarAction (e x) (R.invArt w) (Weil.determinant x w) := by
  change (L.smooth (e x)).central w (Weil.determinant x w)
  rw [← h.1 x]
  rfl

theorem factors {e : Parameters R q ≃ Spectrum F} (h : L.Compatible e) (x : Parameters R q) :
    Weil.polynomial x = L.inverseL (e x) ∧ Weil.conductor L.swan x = L.exponent (e x) ∧
      L.epsilonWD L.psi x = L.epsilonRep L.psi (e x) :=
  ⟨congrArg Factors.polynomial (h.1 x), congrArg Factors.conductor (h.1 x),
    congrArg Factors.epsilon (h.1 x)⟩

end Inputs
end LanglandsBCLocal.GL2
end

end LanglandsBCKit.LocalInterfaces
