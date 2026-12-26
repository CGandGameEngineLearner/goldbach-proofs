import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.ResidueTest

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Witness
open Adic Residue

lemma residue : ResidueSpec := by
  obtain ⟨T⟩ := ops
  have c := Residue.testC T
  refine ⟨_,(ComputablePred.computable_iff.mpr ⟨_,c,rfl⟩).to_re,?_⟩
  intro H _ _ β l hb n
  have : Finite (Q H n) := Nat.finite_of_card_ne_zero
    (by rw [q_card];exact (pow_pos (mod_pos _) _).ne')
  let : Fintype (Q H n) := Fintype.ofFinite _
  constructor
  · choose f hf hr using (res_surj (n:=n) hb)
    let xs := (Finset.univ : Finset (Q H n)).toList
    refine ⟨xs.map f,(test_iff (T:=T) (n:=n) hb _).mpr ⟨⟨?_,?_⟩,?_⟩⟩
    · intro u hu
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      exact hf x
    · rw [List.map_map,show (res n ∘ val β) ∘ f = id from funext hr,List.map_id]
      exact Finset.nodup_toList _
    simp [xs,Nat.card_eq_fintype_card]
  intro s hs
  obtain ⟨⟨hi,hd⟩,hl⟩ := (test_iff (T:=T) (n:=n) hb s).mp hs
  constructor
  · rintro x ⟨u,hu,rfl⟩
    exact hi _ hu
  intro x hx
  have hall : (s.map (res n ∘ val β)).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hd,List.length_map,hl,Nat.card_eq_fintype_card]
  have he : res n x ∈ s.map (res n ∘ val β) :=
    List.mem_toFinset.mp (by rw [hall];exact Finset.mem_univ _)
  obtain ⟨u,hu,he⟩ := List.mem_map.mp he
  exact ⟨_,⟨u,hu,rfl⟩,(res_iff (hi u hu) hx).mp he⟩

end Witness

end
end PRank
