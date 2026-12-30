import BoundaryCriterion
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W : Type} [Group W] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

abbrev atSlot (j : Fin n) := MonoidHom.mulSingle (fun _ : Fin n => W) j

theorem slots_generate (S : Subgroup (Fin n → W))
    (h : ∀ (j : Fin n) (w : W), atSlot j w ∈ S) : S = ⊤ := by
  classical
  have aux (s : Finset (Fin n)) (f : Fin n → W) (hf : ∀ i ∉ s, f i = 1) : f ∈ S := by
    induction s using Finset.induction_on generalizing f with
    | empty =>
      rw [show f = 1 from funext fun i => hf i (by simp)]
      exact S.one_mem
    | @insert j s hj ih =>
      let g := fun i => if i = j then (1 : W) else f i
      have hg : g ∈ S := by
        apply ih
        intro i hi
        by_cases e : i = j
        · simp [g,e]
        · simp [g,e,hf i (by simp [e,hi])]
      have eq : f = atSlot j (f j) * g := by
        funext i
        change f i = Pi.mulSingle (M := fun _ : Fin n => W) j (f j) i * g i
        by_cases e : i = j
        · subst i;rw [Pi.mulSingle_eq_same];simp [g]
        · rw [Pi.mulSingle_eq_of_ne e];simp [g,e]
      exact eq.symm ▸ S.mul_mem (h j (f j)) hg
  exact top_unique fun f _ => aux Finset.univ f (by simp)

def intertwiningGroup (A : W →* End ℂ V) (B : W →* End ℂ U) (t : V →ₗ[ℂ] U) :
    Subgroup W where
  carrier := {w | ∀ v, t (A w v) = B w (t v)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,ha,hb]
  inv_mem' := by
    intro w hw x
    have he := hw (A w⁻¹ x)
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at he
    rw [he,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
