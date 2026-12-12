import Erdos963EightAffineTotals
import Erdos963RealAffine

namespace Erdos963.OrderedAffine

private theorem real_five_with_total {S : Finset ℝ} {x : Fin 5 → ℝ} (hm : ∀ i,x i∈S)
    (ha : AffinelyDissociatedOn x) :
    ∃ D ⊆ S, D.card=5 ∧ RealAffineSet D ∧ (∑ y ∈ D,y)=∑ i,x i := by
  classical
  have inj : Function.Injective x := by
    intro i j hh
    have same := ha {i} {j} (by simp) (by simpa using hh)
    simpa using same
  let e : Fin 5 ↪ ℝ := ⟨x,inj⟩
  refine ⟨Finset.univ.map e,?_,by simp,?_,by simp [e]⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact hm i
  · intro A hA B hB hc hs
    obtain ⟨A',_,rfl⟩ := Finset.subset_map_iff.mp hA
    obtain ⟨B',_,rfl⟩ := Finset.subset_map_iff.mp hB
    apply congrArg (Finset.map e)
    exact ha A' B' (by simpa using hc) (by simpa [e] using hs)

/-- Any eight distinct real numbers contain two affinely dissociated five-subsets
whose total sums are strictly ordered. -/
theorem eight_reals_affine_five_different_totals (S : Finset ℝ) (hS : 8≤S.card) :
    ∃ A ⊆ S, ∃ B ⊆ S, A.card=5 ∧ B.card=5 ∧ RealAffineSet A ∧ RealAffineSet B ∧
      (∑ x ∈ A,x)<∑ x ∈ B,x := by
  classical
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hS
  let x := T.orderEmbOfFin hcard
  obtain ⟨v,w,_,_,hv,hw,hlt⟩ := ordered_eight_two_affine_five x x.strictMono
  have mem (i : Fin 8) : x i∈S := hT (T.orderEmbOfFin_mem hcard _)
  obtain ⟨A,hA,ha,had,hat⟩ := real_five_with_total (fun i => mem (v i)) hv
  obtain ⟨B,hB,hb,hbd,hbt⟩ := real_five_with_total (fun i => mem (w i)) hw
  refine ⟨A,hA,B,hB,ha,hb,had,hbd,?_⟩
  rwa [hat,hbt]

#print axioms eight_reals_affine_five_different_totals

end Erdos963.OrderedAffine
