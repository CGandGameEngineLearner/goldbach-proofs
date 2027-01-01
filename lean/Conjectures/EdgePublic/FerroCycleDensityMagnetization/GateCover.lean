import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateTile
noncomputable section
namespace FTOD.CD.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical

variable {l : ℕ} {I J : Type} [Fintype I] [Fintype J] (e : J → I → X l)

abbrev Rem := {x : X l // x ∉ Set.range (Function.uncurry e)}

def cover (he : Function.Injective (Function.uncurry e)) :
    ((J × I) ⊕ Rem e) ≃ X l :=
  (Equiv.sumCongr (Equiv.ofInjective _ he) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (Function.uncurry e)))

def bits (u : Col l) (j : J) (i : I) := u (e j i)

def side (u : Col l) (x : Rem e) := u x.val

lemma split_eq (he : Function.Injective (Function.uncurry e))
    (u v : Col l) :
    u = v ↔ side e u = side e v ∧ ∀ j, bits e u j = bits e v j := by
  constructor
  · rintro rfl; simp
  rintro ⟨h0,h1⟩
  funext x
  obtain ⟨a,rfl⟩ := (cover e he).surjective x
  rcases a with ⟨j,i⟩|x
  · exact congrFun (h1 j) i
  · exact congrFun h0 x

lemma split_prod (he : Function.Injective (Function.uncurry e))
    (f : X l → ℂ) :
    (∏ x, f x) = (∏ x : Rem e, f x.val) * ∏ j, ∏ i, f (e j i) := by
  rw [← (cover e he).prod_comp, Fintype.prod_sum_type,Fintype.prod_prod_type,mul_comm]
  rfl

def put (he : Function.Injective (Function.uncurry e)) (x : J → I → ℂ) (i : X l) :=
  Sum.elim (Function.uncurry x) 0 ((cover e he).symm i)

lemma put_small (he : Function.Injective (Function.uncurry e)) (x : J → I → ℂ)
    (hx : ∀ j, Lee.Small (x j)) : Lee.Small (put e he x) := by
  intro i
  obtain ⟨a,rfl⟩ := (cover e he).surjective i
  rw [put,Equiv.symm_apply_apply]
  rcases a with ⟨j,i⟩|i
  · exact hx j i
  · simp

lemma put_eq (he : Function.Injective (Function.uncurry e))
    (x : J → I → ℂ) (j : J) (i : I) :
    put e he x (e j i) = x j i := by
  change put e he x (cover e he (Sum.inl (j,i))) = _
  rw [put,Equiv.symm_apply_apply]
  rfl

def rim (r : ℂ) (u v : Col l) :=
  if side e u = side e v then left r (side e u) else 0

def extra := univ.filter fun x : X l => x ∉ Set.range (Function.uncurry e)

lemma slot_cover (he : Function.Injective (Function.uncurry e))
    (r : ℂ) (x y : J → I → ℂ) (u v : Col l) :
    (∏ i, Lee.slot (extra e) r (put e he x) (put e he y) u v i) =
      rim e r u v * ∏ j, wires univ (x j) (y j) (bits e u j) (bits e v j) := by
  rw [split_prod e he]
  congr 1
  · have hz : rim e r u v = ties univ (fun _ => 1) (fun _ => r) (side e u) (side e v) := by
      simp only [rim,tied,left,tag]
    rw [hz]
    exact prod_congr rfl fun i _ => by
      have h : i.val ∈ extra e := mem_filter.mpr ⟨mem_univ _,i.property⟩
      rw [Lee.slot,ite_eq_left h]
      rfl
  · refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
    have h : e j i ∉ extra e := fun hm => (mem_filter.mp hm).2 ⟨(j,i),rfl⟩
    rw [Lee.slot,ite_eq_right h, put_eq, put_eq]
    rfl

lemma start (he : Function.Injective (Function.uncurry e)) {β : ℝ}
    (hb : 0 < β) {r : ℂ} (hr : ‖r‖ < 1) (x y : J → I → ℂ)
    (hx : ∀ j, Lee.Small (x j)) (hy : ∀ j, Lee.Small (y j)) :
    (∑ w : Col l × Col l, ((exp (spinH l β) w.1 w.2:ℂ) * rim e r w.1 w.2) *
      ∏ j, wires univ (x j) (y j) (bits e w.1 j) (bits e w.2 j)) ≠ 0 := by
  have h := (heat_stable l hb).form_ne hr (extra e) _ _ (put_small e he x hx)
    (put_small e he y hy)
  simpa only [Fintype.sum_prod_type, Lee.form,slot_cover,mul_assoc] using h

end FTOD.CD.Gate
