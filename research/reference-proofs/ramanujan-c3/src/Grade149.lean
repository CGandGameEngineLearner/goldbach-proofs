import Component148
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

open AmbientModels
theorem graded.add {x X Y} (h : graded D x X) (k : graded D x Y) : graded D x (X+Y) := by
  refine ⟨Submodule.add_mem _ h.1 k.1,fun t => ?_⟩
  change coordChange (D.target.t t) (X+Y) = _
  rw [map_add,smul_add]
  exact congrArg₂ (· + ·) (h.2 t) (k.2 t)

theorem graded.scale {x X} (h : graded D x X) (c : ℂ) : graded D x (c • X) := by
  refine ⟨Submodule.smul_mem _ _ h.1,fun t => ?_⟩
  change coordChange (D.target.t t) (c • X) = _
  rw [map_smul,smul_comm]
  exact congrArg (c • ·) (h.2 t)

theorem tag_grade {w X} (h : tagged C w X) : homogeneous D w X := by
  rcases h with a|b|⟨rfl,i,rfl⟩
  · exact word_weight C a
  · obtain ⟨l,k⟩ := word_weight C b
    exact ⟨by simpa [rev] using k,l⟩
  · have a : graded D 0 (cor C i) :=
      ⟨cor_lie C i,fun t => by simp [cor_fixed,wtEval]⟩
    exact ⟨a,by simpa [axis] using a⟩

theorem comp_grade {w X} (h : X ∈ component C w) : homogeneous D w X := by
  unfold component at h
  induction h using Submodule.span_induction with
  | mem y k => exact tag_grade C k
  | zero => simp [homogeneous,graded,actMatrix]
  | add a b _ _ u v =>
    exact ⟨u.1.add v.1,by simpa using u.2.add v.2⟩
  | smul c y _ k =>
    exact ⟨k.1.scale c,by simpa using k.2.scale (star c)⟩

theorem orthogonal {x y X Y} (a : homogeneous D x X) (b : homogeneous D y Y)
    (h : x ≠ y) : (X.1 * Y.2ᴴ).trace = 0 := by
  have e : rootTrace X.1 Y.2ᴴ = 0 := by
    by_contra k
    exact h (neg_injective (trace_weights a.1.2 b.2.2 k)).symm
  unfold rootTrace lin at e
  rw [← map_mul] at e
  exact (Matrix.trace_toLin'_eq _).symm.trans e

#print axioms comp_grade
#print axioms orthogonal
