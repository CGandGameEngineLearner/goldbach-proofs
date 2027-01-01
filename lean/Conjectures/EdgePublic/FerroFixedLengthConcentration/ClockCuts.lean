import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockBase

noncomputable section
namespace FTOD.FixedClock
open Finset Equiv Filter Function
open scoped Classical Topology
variable {l D : ℕ} {β t q : ℝ}

lemma net_split (p : Path l D) (i : T D) :
    ∃ a b : Perm (X l), ∀ w, net (update p i w) = a * w.1 * b := by
  obtain ⟨r,s,h⟩ := List.append_of_mem (List.mem_finRange i)
  have hh := List.nodup_finRange (D+1)
  rw [h,List.nodup_append,List.nodup_cons] at hh
  have h1 : i ∉ r := fun hm => hh.2.2 i hm i (List.mem_cons_self ..) rfl
  have h2 := hh.2.1.1
  refine ⟨(r.map (fun j => (p j).1)).prod,(s.map (fun j => (p j).1)).prod,fun w => ?_⟩
  have eq (u : List (T D)) (hu : i ∉ u) :
      u.map (fun j => (update p i w j).1) = u.map (fun j => (p j).1) :=
    List.map_congr_left fun j hj => by rw [update_of_ne (show j ≠ i by rintro rfl; exact hu hj)]
  simp only [net,Clock.joined,h,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
    eq r h1,eq s h2,update_self,mul_assoc]

end FTOD.FixedClock
