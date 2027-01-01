import Conjectures.GeneralizedRamanujan.AdmissibleCommutant
import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps
/- V1: read any family of Bernstein operators on a single admissible representation.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : A →* Module.End ℂ V} (hπ : SmoothAdmissibleUnitary π)

def admissibleSpace : SmoothModule A :=
  { V := V, π := π, smooth := hπ.2.1 }

def bernsteinAction (b : BernsteinOperator A) : Subalgebra.centralizer ℂ (Set.range π) := by
  refine ⟨b.op (admissibleSpace hπ), (Subalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
  rintro _ ⟨a,rfl⟩
  apply LinearMap.ext
  intro x
  exact (b.equivariant (admissibleSpace hπ) a x).symm

variable (H : Subgroup A) (hk : IsCompact (H : Set A)) (ho : IsOpen (H : Set A))

def bernsteinReading (b : BernsteinOperator A) : ℂ :=
  (Conjectures.GeneralizedRamanujan.AdmissibleCommutant A H hk ho V π hπ).exists.choose (bernsteinAction hπ b)

theorem reading_scalar (b : BernsteinOperator A) (x : V) :
    b.op (admissibleSpace hπ) x = bernsteinReading hπ H hk ho b • x :=
  (Conjectures.GeneralizedRamanujan.AdmissibleCommutant A H hk ho V π hπ).exists.choose_spec (bernsteinAction hπ b) x

theorem reading_independent (H' : Subgroup A) (hk' : IsCompact (H' : Set A)) (ho' : IsOpen (H' : Set A)) :
    bernsteinReading hπ H hk ho = bernsteinReading hπ H' hk' ho' := by
  funext b
  have := hπ.1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  exact smul_left_injective ℂ hx ((reading_scalar hπ H hk ho b x).symm.trans
    (reading_scalar hπ H' hk' ho' b x))

variable {U W : Type} [Group W] [TopologicalSpace W] [AddCommGroup U] [Module ℂ U]
    {D : WeilFrame W} {B : DualFrame W U}
    (T : ExcursionWord W B.G B.J → BernsteinOperator A) (P : LocalWD D B)

theorem reading_iff_words :
    LocalWordTest T (admissibleSpace hπ) P ↔
    (fun b => bernsteinReading hπ H hk ho (T b)) = jointValue (J := B.J) P.r := by
  constructor
  · intro ht
    have := hπ.1.1
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    funext b
    exact smul_left_injective ℂ hx ((reading_scalar hπ H hk ho (T b) x).symm.trans (ht b x))
  intro he b x
  exact (reading_scalar hπ H hk ho (T b) x).trans
    (congrArg (fun z : ℂ => z • (show V from x)) (congrFun he b))

#print axioms reading_independent
#print axioms reading_iff_words
end
end ResearchSupport.Defs.Ramanujan.C3
