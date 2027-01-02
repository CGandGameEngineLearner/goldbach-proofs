import Conjectures.LanglandsBridges.Assembly.SlArithmeticLift
import Conjectures.LanglandsBridges.V4SlFiniteInertiaExceptions

namespace LiuSlLink

abbrev Places (F : Type) [Field F] := {v : ValuationSubring F // IsDiscreteValuationRing v}

noncomputable def inertia (F : Type) [Field F] (W : ValuationSubring (AlgebraicClosure F)) :
    Subgroup (Field.absoluteGaloisGroup F) :=
  (W.inertiaSubgroup F).map (W.decompositionSubgroup F).subtype

/-- Liu v4, Proposition 5.5. No abstract finite-ramification condition on I.
The projective parameter is unramified outside the given finite S. -/
theorem liftAtPlaces (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
    (W : Places F → ValuationSubring (AlgebraicClosure F))
    (hw : ∀ v, (W v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (S : Finset (Places F))
    (a : Field.absoluteGaloisGroup F → (PL.PCMat k n)ˣ) (L : Subalgebra (Padic l) k)
    (hn : 2 ≤ n) (hL : FiniteDimensional (Padic l) L)
    (hm : ∀ g h, PL.pcSame (a (g*h)).val ((a g).val * (a h).val))
    (hc : ∀ i j u v, Continuous (fun g => (a g).val i u * ((a g)⁻¹).val v j))
    (hl : ∀ g i j u v, (a g).val i u * ((a g)⁻¹).val v j ∈ L)
    (hs : ∀ v ∉ S, ∀ g ∈ inertia F (W v), PL.pcSame (a g).val 1) :
    ∃ r : Field.absoluteGaloisGroup F →* PL.PCMat k n,
      PL.pcCoeff l (fun g => r g) ∧ (∀ g, PL.pcSame (r g) (a g).val) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ g, (r g).det ^ m = 1) ∧
      Set.Finite {v : Places F | ∃ g ∈ inertia F (W v), r g ≠ 1} := by
  exact arithmeticLift p l n F k (Places F) (fun v => inertia F (W v)) S a L hn hL hm hc hl
    ((Conjectures.LanglandsBridges.V4SlFiniteInertiaExceptions (ZMod p) F).2.2.2 W hw) hs

#print axioms liftAtPlaces
end LiuSlLink
