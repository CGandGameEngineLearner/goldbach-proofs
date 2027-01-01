import Conjectures.LanglandsBridges.Assembly.Synthesis

namespace LiuSynthesis
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq I] (P : Subgroup (Adeles G K)) (U : Set I)

def LocalPK : Prop :=
  ∀ v ∈ U, ∀ a : G v, ∃ h : G v, RestrictedProduct.mulSingle K v h ∈ P ∧ h⁻¹*a ∈ K v

theorem adelicPK (pk : LocalPK G K P U) (g : Adeles G K) :
    ∃ (p : P) (c : Adeles G K) (k : level G K U), g = p.val * c * k.val ∧
      ∀ i ∈ U, c i = 1 := by
  classical
  have corr (F : Finset I) : ∃ p : P,
      (∀ i ∈ U, i ∈ F → ((p.val)⁻¹ * g) i ∈ K i) ∧ (∀ i ∉ F, p.val i = 1) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert i F hi ih =>
      obtain ⟨p,hp,hs⟩ := ih
      by_cases hu : i ∈ U
      · obtain ⟨a,ha,hk⟩ := pk i hu (g i)
        refine ⟨p * ⟨_,ha⟩,?_,?_⟩
        · intro j hj hj'
          rcases Finset.mem_insert.mp hj' with e|e
          · subst j
            simpa [hs i hi] using hk
          · have ne : j ≠ i := fun h => hi (h ▸ e)
            simpa [ne] using hp j hj e
        · intro j hj
          obtain ⟨ne,hh⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
          simp [ne,hs j hh]
      · refine ⟨p,fun j hj e => hp j hj ((Finset.mem_insert.mp e).resolve_left
          (fun he => hu (he ▸ hj))),fun j hj => hs j (not_or.mp (mt Finset.mem_insert.mpr hj)).2⟩
  have small : {i | g i ∉ K i}.Finite := g.property
  obtain ⟨p,hp,hs⟩ := corr small.toFinset
  let b := p.val⁻¹ * g
  have hb (i) (hi : i ∈ U) : b i ∈ K i := by
    by_cases h : i ∈ small.toFinset
    · exact hp i hi h
    · have he : g i ∈ K i := by simpa using h
      simpa [b,hs i h] using he
  let z (i : I) : G i := if i ∈ U then b i else 1
  have hz (i : I) : z i ∈ K i := by
    by_cases hi : i ∈ U
    · simpa [z,hi] using hb i hi
    · simp [z,hi]
  let k : Adeles G K := ⟨z,Filter.Eventually.of_forall hz⟩
  have hk : k ∈ level G K U := ⟨fun i _ => hz i,fun i hi => show z i = 1 by simp [z,hi]⟩
  refine ⟨p,b * k⁻¹,⟨k,hk⟩,?_,?_⟩
  · simp [b,← mul_assoc]
  · intro i hi
    change b i * (z i)⁻¹ = 1
    simp [z,hi]
end LiuSynthesis
#print axioms LiuSynthesis.adelicPK
