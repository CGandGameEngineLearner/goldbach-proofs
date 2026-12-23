import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_Transcendence_Arith_Local_StdEmb

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/Transcendence/Modularity/Base.lean
   Original module: OAI.NumberTheory.Transcendence.Modularity.Base -/
namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

variable (p : Nat.Primes)

section

scoped instance modFact : Fact (Nat.Prime p) := ⟨p.2⟩

end

open Cardinal in
private lemma exists_ιp : Nonempty (PadicAlgCl p ≃+* ℂ) := by
  have e : #(PadicAlgCl p) = 𝔠 := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
      (max_le (Arith.Local.mk_padic_le_continuum p) aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap _ _).injective))
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (aleph0_lt_continuum.trans_eq e.symm) (Cardinal.eq.mp (e.trans mk_complex.symm))

 
def ιp : PadicAlgCl p ≃+* ℂ :=
  Classical.choice (exists_ιp p)

end
end OAI.NumberTheory.Transcendence.Modularity
