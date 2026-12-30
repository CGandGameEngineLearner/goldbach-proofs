import LiftConsequence154
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Lattice (r : ℕ) := Fin r → ℤ
def cube (r m : ℕ) : Finset (Lattice r) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(m : ℤ)) m)

theorem cube_mem {m : ℕ} {x : Lattice r} :
    x ∈ cube r m ↔ ∀ i, -(m : ℤ) ≤ x i ∧ x i ≤ m := by
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]

theorem cube_card (m : ℕ) : (cube r m).card = (2*m+1)^r := by
  have e : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2*m+1 := by rw [Int.card_Icc];omega
  simp [cube,Fintype.card_piFinset,e]

def moveCube (r m : ℕ) (u : Lattice r) :=
  (cube r m).image (fun x => x - u)

theorem move_card (m : ℕ) (u : Lattice r) : (moveCube r m u).card = (cube r m).card :=
  Finset.card_image_of_injective _ sub_left_injective

theorem core_move {B : ℕ} {u : Lattice r} (hu : u ∈ cube r B) (m : ℕ) :
    cube r m ⊆ moveCube r (m+B) u := by
  intro x hx
  refine Finset.mem_image.mpr ⟨x+u,cube_mem.mpr ?_,add_sub_cancel_right _ _⟩
  intro i
  obtain ⟨h₁,h₂⟩ := cube_mem.mp hx i
  obtain ⟨h₃,h₄⟩ := cube_mem.mp hu i
  rw [Pi.add_apply]
  omega

#print axioms cube_card
#print axioms move_card
#print axioms core_move
