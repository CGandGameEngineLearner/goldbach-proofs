import Separate149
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

def part (s : Finset (Weight r)) := ⨆ w ∈ s, component C w

theorem turn_part (s : Finset (Weight r)) (t : SplitPoints r ℂ) {X} (h : X ∈ part C s) :
    turn D t X ∈ part C s := by
  suffices part C s ≤ (part C s).comap (turn D t) from this h
  refine iSup₂_le fun w hw Y hy => ?_
  rw [Submodule.mem_comap,turn_eigen (comp_grade C hy)]
  exact (part C s).smul_mem _ (Submodule.mem_iSup_of_mem w
    (Submodule.mem_iSup_of_mem hw hy))

theorem extract_part (s : Finset (Weight r)) (w : Weight r) {X} (h : X ∈ part C s)
    (e : ∀ t, turn D t X = (wtEval w t : ℂ) • X) : X ∈ component C w := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    simp [part] at h
    rw [h];exact (component C w).zero_mem
  | @insert a s ha ih =>
    rw [part,Finset.iSup_insert] at h
    obtain ⟨Y,hy,Z,hz,rfl⟩ := Submodule.mem_sup.mp h
    have f (t) := turn_eigen (comp_grade C hy) t
    by_cases he : w = a
    · subst a
      refine (component C w).add_mem hy (ih hz ?_)
      intro t
      specialize e t
      rw [map_add,f,smul_add] at e
      exact add_left_cancel e
    · obtain ⟨t,ht⟩ := different he
      let d : ℂ := (wtEval w t : ℂ) - (wtEval a t : ℂ)
      have hd : d ≠ 0 := sub_ne_zero.mpr ht
      have k : d • (Y+Z) ∈ part C s := by
        unfold d
        rw [sub_smul,← e,map_add,f,smul_add,add_sub_add_left_eq_sub]
        exact (part C s).sub_mem (turn_part C s _ hz) ((part C s).smul_mem _ hz)
      have l := (part C s).smul_mem d⁻¹ k
      rw [inv_smul_smul₀ hd] at l
      exact ih l e

theorem extract_weight {w X} (h : X ∈ tri C) (e : homogeneous D w X) : X ∈ component C w := by
  rw [tri_eq,Submodule.mem_iSup_iff_exists_finset] at h
  obtain ⟨s,h⟩ := h
  exact extract_part C s w h (turn_eigen e)

#print axioms extract_weight
