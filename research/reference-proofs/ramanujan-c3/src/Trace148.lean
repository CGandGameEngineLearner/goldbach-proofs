import Transfer148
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

theorem trace_move (P : GLPoints m ℂ) (X Y : Square m) :
    (coordChange P X * coordChange P Y).trace = (X * Y).trace := by
  rw [← map_mul]
  change (P.val * (X*Y) * (P⁻¹).val).trace = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]

theorem adj.trace_pos {H X Y : Square m} (h : adj H X Y) (hp : H.PosDef)
    (hx : X ≠ 0) : 0 < (X * Y).trace := by
  obtain ⟨P,he⟩ := gram_basis hp
  rw [← trace_move P,change_pair _ _ _ _ he.symm h]
  refine lt_of_le_of_ne (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg ?_
  intro e
  apply hx
  apply (coordChange P).injective
  rw [map_zero]
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp e.symm

theorem trace_reality {H X Y : Square m} (h : adj H X X) (k : adj H Y Y)
    (hp : H.PosDef) : star (X * Y).trace = (X * Y).trace := by
  obtain ⟨P,he⟩ := gram_basis hp
  rw [← trace_move P,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    ← change_pair _ _ _ _ he.symm h,← change_pair _ _ _ _ he.symm k,Matrix.trace_mul_comm]

theorem trace_br (X Y Z : Square m) :
    (br X Y * Z).trace = (X * br Y Z).trace := by
  unfold br
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.mul_assoc,
    Matrix.trace_mul_comm (Y*X),← Matrix.mul_assoc Z,Matrix.trace_mul_comm (Z*Y)]

theorem pos_trace (i : SimpleIndex D) : 0 < (pos C i * neg C i).trace := by
  obtain ⟨H,⟨hp,ha⟩,_⟩ := rank_metric C i
  exact ha.trace_pos hp (velocity_nonzero (pinned_positive (C := C) i))

#print axioms trace_reality
#print axioms pos_trace
#print axioms trace_br
