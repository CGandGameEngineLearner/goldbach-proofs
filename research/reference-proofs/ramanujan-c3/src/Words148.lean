import Metric148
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

inductive Word : Weight r → DoubleMat m → Prop
  | single (i : SimpleIndex D) : Word i.val (up C i)
  | more (i : SimpleIndex D) {w X} : Word w X → X ≠ 0 →
      Word (i.val+w) (comm (up C i) X)

def plus := Submodule.span ℂ {X | ∃ w, Word C w X}

theorem word_mem {w X} (h : Word C w X) : X ∈ plus C :=
  Submodule.subset_span ⟨w,h⟩

theorem jac (X Y Z : DoubleMat m) :
    comm X (comm Y Z) = comm (comm X Y) Z + comm Y (comm X Z) := by
  unfold comm
  noncomm_ring

theorem skew (X Y : DoubleMat m) : comm X Y = -comm Y X := (neg_sub _ _).symm

theorem comm_scale (X Y : DoubleMat m) (d : ℂ) : comm X (d • Y) = d • comm X Y := by
  simp [comm,smul_sub]

theorem scale_comm (X Y : DoubleMat m) (d : ℂ) : comm (d • X) Y = d • comm X Y := by
  simp [comm,smul_sub]

theorem comm_span {S : Set (DoubleMat m)} {A : Submodule ℂ (DoubleMat m)} {X : DoubleMat m}
    (h : ∀ Y ∈ S, comm X Y ∈ A) {Y} (hy : Y ∈ Submodule.span ℂ S) : comm X Y ∈ A := by
  induction hy using Submodule.span_induction with
  | mem y k => exact h y k
  | zero => simp [comm]
  | add a b _ _ u v =>
    rw [show comm X (a+b) = comm X a + comm X b by unfold comm;noncomm_ring]
    exact A.add_mem u v
  | smul d y _ k => rw [comm_scale];exact A.smul_mem d k

theorem axis_word (i : SimpleIndex D) {w X} (h : Word C w X) :
    ∃ d : ℂ, comm (axis C i) X = d • X := by
  induction h with
  | single j =>
    obtain ⟨d,_,he,_⟩ := comm_axis C i j
    exact ⟨d,he⟩
  | more j _ _ ih =>
    obtain ⟨d,_,he,_⟩ := comm_axis C i j
    obtain ⟨b,hb⟩ := ih
    exact ⟨d+b,by rw [jac,he,hb,scale_comm,comm_scale,add_smul]⟩

#print axioms axis_word
#print axioms comm_span
