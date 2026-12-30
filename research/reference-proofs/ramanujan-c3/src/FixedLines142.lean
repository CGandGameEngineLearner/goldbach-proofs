import FromTangent142
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

attribute [local instance 100] LieRing.ofAssociativeRing
open Conjectures.GeneralizedRamanujan

def normalized (x y : ℂ → GLPoints m ℂ) : Prop :=
  let E := velocity x
  let N := velocity y
  let Y := E*N-N*E
  E * Y = Y * E - (2 : ℂ) • E ∧ Y * N = N * Y - (2 : ℂ) • N

theorem opposite_exists (hu : RootMap D.target (neutral B) b u) :
    ∃ w, RootMap D.target (neutral B) (-b) w ∧ normalized u w := by
  obtain ⟨v,a,hv,hs⟩ := reductive_triple SolvableNilpotentProducts UnipotentIrreducible D.red hu
  have ha : a ≠ 0 := fun e => hs.h_ne_zero (by rw [e,zero_smul,lie_zero])
  refine ⟨_,scaled_root hv ha,?_⟩
  have he : velocity (fun z => v (a*z)) = a • velocity v := velocity_scale hv _ (fun _ => rfl)
  let E := velocity u
  let N := a • velocity v
  let Y := E*N-N*E
  have hx : Y * E - E * Y = (2 : ℂ) • E := by
    simpa only [LieRing.of_associative_ring_bracket] using hs.lie_h_e_smul ℂ
  have hy : Y * N - N * Y = -((2 : ℂ) • N) := by
    simpa only [LieRing.of_associative_ring_bracket,two_smul] using hs.lie_h_f_nsmul
  unfold normalized
  rw [he]
  change E * Y = Y * E - (2 : ℂ) • E ∧ Y * N = N * Y - (2 : ℂ) • N
  exact ⟨by rw [← hx]; abel,by rw [← neg_eq_iff_eq_neg.mpr hy]; abel⟩

def lines (C : PinnedAction D) : OppositeLines D where
  v i := (opposite_exists (pinned_positive (C := C) i)).choose
  root i := (opposite_exists (pinned_positive (C := C) i)).choose_spec.1

theorem lines_normalized (C : PinnedAction D) (i : SimpleIndex D) :
    normalized (C.pin i.val) ((lines C).v i) :=
  (opposite_exists (pinned_positive (C := C) i)).choose_spec.2

#print axioms lines_normalized
