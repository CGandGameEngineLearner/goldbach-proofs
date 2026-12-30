import Descent149
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

def preservesTri (g : GLPoints m ℂ) := ∀ X ∈ tri C, both g X ∈ tri C

theorem move_product {g h : GLPoints m ℂ} (a : preservesTri C g) (b : preservesTri C h) :
    preservesTri C (g*h) := by
  intro X hx
  unfold both
  rw [twins_mul]
  exact a _ (b _ hx)

theorem mixed_moves (g : GLPoints m ℂ) (hg : g ∈ mixed C) : preservesTri C g := by
  suffices preservesTri C g ∧ preservesTri C g⁻¹ from this.1
  induction hg using Subgroup.closure_induction with
  | one =>
    rw [inv_one]
    have h : preservesTri C 1 := by intro X hx;simpa [both,twins,actMatrix] using hx
    exact ⟨h,h⟩
  | mul a b _ _ x y =>
    rw [_root_.mul_inv_rev]
    exact ⟨move_product C x.1 y.1,move_product C y.2 x.2⟩
  | inv a _ x => rw [inv_inv];exact x.symm
  | mem a ha =>
    obtain ⟨i,s,hs,rfl⟩ := ha
    have hu := Matrix.mem_unitaryGroup_iff'.mpr (three_ok s hs)
    have hv : (s⁻¹).val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [← dagger_inv _ hu]
      apply Matrix.mem_unitaryGroup_iff'.mpr
      change star (star s.val) * star s.val = 1
      rw [star_star]
      exact Matrix.mem_unitaryGroup_iff.mp hu
    rw [← map_inv]
    exact ⟨fun _ h => unitary_moves C i _ hu h,fun _ h => unitary_moves C i _ hv h⟩

theorem value_nonzero {X} (hx : X ∈ tri C) (hn : X ≠ 0) : value X ≠ 0 :=
  (tri_positive C (positive_all C) hx hn).ne'

#print axioms mixed_moves
#print axioms value_nonzero
