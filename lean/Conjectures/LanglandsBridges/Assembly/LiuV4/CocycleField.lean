import Conjectures.LanglandsBridges.Assembly.LiuV4.TraceGroup
import Conjectures.LanglandsBridges.Assembly.LiuV4.DualField
namespace LiuGlobalTransfer.Trace
open LB4
set_option maxHeartbeats 3500000
-- Uses the compact translate argument of V4WeilTraceCoefficientDescent
-- directly on matrix coordinates, without imposing cyclicity of their values.
theorem fieldOfCocycle (p l : ℕ) [Fact l.Prime] (F k : Type) [Field F] [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    {n : ℕ} {G : Subgroup (Dual.M k n)ˣ}
    (τ : Aut F →* Equiv.Perm (Fin n)) (ρ : Aut F → G)
    (hm : Dual.Cocy (Weil p F) τ ρ) (hc : Dual.Geom (Geometric p F) ρ) :
    Dual.Defined (Padic l) (Weil p F) ρ := by
  classical
  obtain ⟨S,hs⟩ := generated p F
  let H := geo p F
  let W := group p F
  let I := Fin n × Fin n
  let entry := fun (x : W) (i : I) => (ρ x.val).val.val i.1 i.2
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp (compact p)
  have cont : Continuous fun x : H => entry x.val := by
    apply continuous_pi
    intro i
    exact continuousOn_univ.mp ((hc i.1 i.2).comp
      (continuous_subtype_val.comp continuous_subtype_val).continuousOn (fun x _ => x.property))
  obtain ⟨s,V,hv,hv',hf⟩ := WT.local_range (Padic l) _ cont
  obtain ⟨T,hT⟩ := WT.translates hv hv'
  let L := T.image (fun z : H => z.val) ∪ S ∪ S.image Inv.inv
  let U := (s : Set k) ∪ Set.range (fun z : (↥L × I) => entry z.1.val z.2)
  have hU : U.Finite := s.finite_toSet.union (Set.finite_range _)
  let A := IntermediateField.adjoin (Padic l) U
  haveI := hU.fintype
  have hA : FiniteDimensional (Padic l) A :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have hu : U ⊆ (A : Set k) := IntermediateField.subset_adjoin _ _
  let P := fun x : W => ∀ i, entry x i ∈ A
  have hL : ∀ x ∈ L, P x := fun x hx i => hu (Or.inr ⟨(⟨x,hx⟩,i),rfl⟩)
  have hmul (x y : W) (hx : P x) (hy : P y) : P (x*y) := by
    intro i
    change (ρ (x.val*y.val)).val.val i.1 i.2 ∈ A
    rw [hm x.val x.property y.val y.property, Matrix.mul_apply]
    apply A.sum_mem
    intro j _
    exact A.mul_mem (hx (i.1,j)) (hy ((τ x.val)⁻¹ j,(τ x.val)⁻¹ i.2))
  have hAll : ∀ x, P x := by
    apply WT.generated hs P hmul
    · intro x hx
      obtain ⟨r,hr,z,hz,e⟩ := hT ⟨x,hx⟩
      have ex : x = r.val*z.val := congrArg Subtype.val e
      rw [ex]
      apply hmul
      · apply hL
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
      intro i
      exact IntermediateField.adjoin.mono (Padic l) _ U (fun _ h => Or.inl h) (hf _ hz i)
    · intro x hx
      exact ⟨hL _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)),
        hL _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  exact ⟨A.toSubalgebra,hA,fun x hx i j => hAll ⟨x,hx⟩ (i,j)⟩
#print axioms fieldOfCocycle
end LiuGlobalTransfer.Trace
