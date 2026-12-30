import OrbitAlg147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


def RootBounds : Prop :=
  ∀ i : SimpleIndex D, CompactOrbit (mixed C) (velocity (C.pin i.val)) ∧
    CompactOrbit (mixed C) (velocity ((lines C).v i))

theorem opposite_twice (i : SimpleIndex D) :
    twice (velocity ((lines C).v i)) (velocity (C.pin i.val)) =
      (2 : ℂ) • velocity ((lines C).v i) := by
  let E := velocity (C.pin i.val)
  let Y := velocity ((lines C).v i)
  have h : (E*Y-Y*E)*Y = Y*(E*Y-Y*E) - (2 : ℂ) • Y := (lines_normalized C i).2
  change (Y*E-E*Y)*Y - Y*(Y*E-E*Y) = (2 : ℂ) • Y
  rw [← neg_sub (E*Y),Matrix.neg_mul,Matrix.mul_neg,h]
  abel

theorem root_orbits (h : RootBounds C) : rootAlgebra D ≤ orbitAlgebra (mixed C) := by
  apply Algebra.adjoin_le
  rintro _ ⟨a,u,ha,hu,rfl⟩
  let i : SimpleIndex D := ⟨a,ha⟩
  have hp := pinned_positive (C := C) i
  have hn := (lines C).root i
  rcases hu with hu|hu
  · have aux {x : ℂ → GLPoints m ℂ} (hx : RootMap D.target (neutral B) a x) :
        RootMap D.target (neutral B) (- -i.val) x := by rw [neg_neg];exact hx
    obtain ⟨c,hc⟩ := scale_unique_velocity community_criterion hn (aux hp) (aux hu)
      ⟨2,by norm_num,opposite_twice C i⟩
    rw [hc]
    exact (orbitAlgebra (mixed C)).smul_mem (h i).1 _
  obtain ⟨c,hc⟩ := scale_unique_velocity community_criterion hp hn hu
    ⟨2,by norm_num,fixed_twice C i⟩
  rw [hc]
  exact (orbitAlgebra (mixed C)).smul_mem (h i).2 _

theorem adjoint_of_root (h : RootBounds C) : BoundedAdjoint C := by
  intro X hx
  obtain ⟨A,hA,he⟩ := central_part D X hx
  have hc : X-A ∈ orbitAlgebra (mixed C) :=
    compact_comm (fun g hg => he _ (mixed_algebra C hg).1)
  change X ∈ orbitAlgebra (mixed C)
  simpa using (orbitAlgebra (mixed C)).add_mem hc (root_orbits C h hA)

#print axioms adjoint_of_root

theorem root_polar {v : Ramanujan.Place F} (h : RootBounds C) (q : PlaceLift v) :
    LeviPolar C q :=
  rotation_polar C (bounded_of_adjoint C (adjoint_of_root C h)) q

#print axioms root_polar
