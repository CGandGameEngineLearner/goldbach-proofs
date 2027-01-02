import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Conjectures.LanglandsBridges.V4SlAdjointFiniteObstructionLift.Section
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Obstruction

namespace LiuSlLink

/-- Liu v4, Prop. 5.5. Compose the community adjoint section and the
function-field scalar correction. The inertia family must still come from
places with finite ramification for each open subgroup. -/
theorem arithmeticLift (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
    (F k X : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FiniteDimensional (RatFunc (ZMod p)) F] [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
    (I : X → Subgroup (Field.absoluteGaloisGroup F)) (S : Finset X)
    (a : Field.absoluteGaloisGroup F → (PL.PCMat k n)ˣ) (L : Subalgebra (Padic l) k)
    (hn : 2 ≤ n) (hL : FiniteDimensional (Padic l) L)
    (hm : ∀ g h, PL.pcSame (a (g*h)).val ((a g).val * (a h).val))
    (hc : ∀ i j u v, Continuous (fun g => (a g).val i u * ((a g)⁻¹).val v j))
    (hl : ∀ g i j u v, (a g).val i u * ((a g)⁻¹).val v j ∈ L)
    (hf : ∀ H : Subgroup (Field.absoluteGaloisGroup F), IsOpen (H : Set (Field.absoluteGaloisGroup F)) →
      Set.Finite {v | ¬ I v ≤ H})
    (hs : ∀ v ∉ S, ∀ g ∈ I v, PL.pcSame (a g).val 1) :
    ∃ r : Field.absoluteGaloisGroup F →* PL.PCMat k n,
      PL.pcCoeff l (fun g => r g) ∧ (∀ g, PL.pcSame (r g) (a g).val) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ g, (r g).det ^ m = 1) ∧
      Set.Finite {v : X | ∃ g ∈ I v, r g ≠ 1} := by
  classical
  let G := Field.absoluteGaloisGroup F
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  have : CompactSpace G := PL.aut_compact F (AlgebraicClosure F)
  have : TotallyDisconnectedSpace G := PL.aut_td F (AlgebraicClosure F)
  have : T2Space G := inferInstanceAs (T2Space Gal((AlgebraicClosure F)/F))
  obtain ⟨b,hb,_,h,_⟩ := AL.sectionRep l n k G a L hn hL hm hc hl
  have rel (g : G) : PL.pcSame (b g) (a g).val := (h g).2
  have unit (g : G) : IsUnit (b g) := (b g).isUnit_iff_isUnit_det.mpr (by rw [(h g).1]; exact isUnit_one)
  have mul (g t : G) : PL.pcSame (b (g*t)) (b g * b t) :=
    (rel _).trans ((hm g t).trans ((rel g).mul (rel t)).symm)
  obtain ⟨r,hr,hrb,hd,hi⟩ := PL.lift_existence (l := l) hn I S b hf hb unit mul
    (fun v hv g hg => (rel g).trans (hs v hv g hg))
    (PL.global_correction p F (AlgebraicClosure F) k n (by omega))
  exact ⟨r,hr,fun g => (hrb g).trans (rel g),hd,hi⟩

#print axioms arithmeticLift
end LiuSlLink
