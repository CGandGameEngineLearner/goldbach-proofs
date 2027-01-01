import Cartan148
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

def adj (H X Y : Square m) : Prop := Xᴴ * H = H * Y

theorem adj.swap {H X Y : Square m} (h : adj H X Y) (hp : H.PosDef) : adj H Y X := by
  have he := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hp.isHermitian.eq] at he
  exact he.symm

theorem adj.product {H X Y A B : Square m} (hx : adj H X Y) (ha : adj H A B) :
    adj H (X*A) (B*Y) := by
  unfold adj at *
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,hx,← Matrix.mul_assoc,ha,Matrix.mul_assoc]

theorem adj.bracket {H X Y A B : Square m} (hx : adj H X Y) (ha : adj H A B) :
    adj H (br X A) (br B Y) := by
  unfold adj br
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,hx.product ha,ha.product hx]

def Phased (D : BasedDual G B r) (H : Square m) := ∀ t, Phase t → D.target.t t ∈ isometries H

theorem rank_metric (i : SimpleIndex D) :
    ∃ H : Square m, (H.PosDef ∧ adj H (pos C i) (neg C i)) ∧ Phased D H := by
  refine phase_fixed D.target (fun H => H.PosDef ∧ adj H (pos C i) (neg C i)) (individual C i) ?_
  intro H t hh ht
  refine ⟨pos_add H hh.1 (D.target.t t),?_⟩
  have e := phase_moved C (pinned_positive (C := C) i) ((lines C).root i) t ht 1 H
  have f : outer C 1 = 1 := by simp [outer]
  simp only [f,move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one] at e
  unfold adj pos neg
  rw [Matrix.mul_add,Matrix.add_mul,e hh.2]
  exact congrArg (· + _) hh.2

#print axioms rank_metric
#print axioms adj.bracket
