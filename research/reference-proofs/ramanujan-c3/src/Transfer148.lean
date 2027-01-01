import RankMetric148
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

theorem torus_transfer (i : SimpleIndex D) (H : Square m) (h : Phased D H) :
    adj H (cor C i) (cor C i) := by
  obtain ⟨A,⟨hp,he⟩,ha⟩ := rank_metric C i
  have hc : adj A (cor C i) (cor C i) := he.bracket (he.swap hp)
  obtain ⟨P,hP⟩ := hp.isUnit
  let X := (P⁻¹).val * H
  have e : A * X = H := by rw [← hP];exact Units.mul_inv_cancel_left _ _
  have k (t : SplitPoints r ℂ) :
      X * (D.target.t t).val = (D.target.t t).val * X := by
    have ht : barT (barT t) = t := by ext;simp [barT]
    have a := torus_hermitian A ha (barT t)
    have b := torus_hermitian H h (barT t)
    rw [ht] at a b
    apply hp.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,e,← b,← Matrix.mul_assoc,← a,Matrix.mul_assoc,e]
  unfold adj at hc ⊢
  rw [← e,← Matrix.mul_assoc,hc,Matrix.mul_assoc,Matrix.mul_assoc A X,comm_cor C i X k]

theorem common_cartan (D : BasedDual G B r) : ∃ H : Square m, H.PosDef ∧ Phased D H := by
  refine phase_fixed D.target Matrix.PosDef ⟨1,Matrix.PosDef.one⟩ ?_
  exact fun H t hp _ => pos_add H hp (D.target.t t)

#print axioms torus_transfer
#print axioms common_cartan
