import RootMove149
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

theorem rank_moves (i : SimpleIndex D) (s : RankOne) :
    ∀ X ∈ tri C, twins (rankLift C i s) (rankLift C i (dagger s))⁻¹ X ∈ tri C := by
  refine SL2.transvection_induction (fun a =>
    ∀ X ∈ tri C, twins (rankLift C i a) (rankLift C i (dagger a))⁻¹ X ∈ tri C) ?_ ?_ s
  · intro a b hab z X hx
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · change twins (rankLift C i (elementary z)) (rankLift C i (dagger (elementary z)))⁻¹ X ∈ tri C
      have e := rank_lower C i (star z)
      rw [star_star] at e
      rw [rank_upper,e]
      exact root_move (pinned_positive (C := C) i) ((lines C).root i) (tri C)
        (fun _ h => tri_up C i h) z X hx
    · rw [← dagger_elementary,dagger_twice,rank_lower,rank_upper]
      exact root_move ((lines C).root i) (by simpa using pinned_positive (C := C) i :
        RootMap D.target (neutral B) (- -i.val) (C.pin i.val)) (tri C)
        (fun _ h => tri_dn C i h) z X hx
    · exact (hab rfl).elim
  · intro a b ha hb X hx
    rw [dagger_mul,map_mul,map_mul,_root_.mul_inv_rev,twins_mul]
    exact ha _ (hb X hx)

def both (g : GLPoints m ℂ) := twins g g

theorem unitary_moves (i : SimpleIndex D) (s : RankOne)
    (hs : s.val ∈ Matrix.unitaryGroup (Fin 2) ℂ) {X} (h : X ∈ tri C) :
    both (rankLift C i s) X ∈ tri C := by
  have k := rank_moves C i s X h
  rwa [dagger_inv s hs,map_inv,inv_inv] at k

theorem both_value (g : GLPoints m ℂ) (X : DoubleMat m) : value (both g X) = value X := by
  unfold both twins value
  simp only [Matrix.conjTranspose_conjTranspose]
  exact trace_move g _ _

#print axioms unitary_moves
#print axioms both_value
