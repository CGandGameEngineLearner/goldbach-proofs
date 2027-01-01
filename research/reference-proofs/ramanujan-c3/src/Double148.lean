import CartanAction148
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

abbrev DoubleMat (m : ℕ) := Square m × Square m
def up (i : SimpleIndex D) : DoubleMat m := (pos C i,(neg C i)ᴴ)
def dn (i : SimpleIndex D) : DoubleMat m := (neg C i,(pos C i)ᴴ)
def axis (i : SimpleIndex D) : DoubleMat m := (cor C i,(cor C i)ᴴ)
def rev (X : DoubleMat m) : DoubleMat m := (X.2ᴴ,X.1ᴴ)
def comm (X Y : DoubleMat m) := X*Y-Y*X

@[simp] theorem rev_rev (X : DoubleMat m) : rev (rev X) = X := by simp [rev]
@[simp] theorem rev_up (i : SimpleIndex D) : rev (up C i) = dn C i := by simp [rev,up,dn]
@[simp] theorem rev_dn (i : SimpleIndex D) : rev (dn C i) = up C i := by simp [rev,up,dn]
@[simp] theorem rev_axis (i : SimpleIndex D) : rev (axis C i) = axis C i := by simp [rev,axis]
@[simp] theorem rev_smul (c : ℂ) (X : DoubleMat m) : rev (c • X) = star c • rev X := by
  simp [rev]
@[simp] theorem rev_comm (X Y : DoubleMat m) : rev (comm X Y) = -comm (rev X) (rev Y) := by
  simp [rev,comm,neg_sub]
theorem comm_up_dn (i : SimpleIndex D) : comm (up C i) (dn C i) = axis C i := by
  simp [comm,up,dn,axis,cor,br]
theorem comm_cross (i j : SimpleIndex D) (h : i ≠ j) : comm (up C i) (dn C j) = 0 := by
  apply Prod.ext
  · exact cross C i j h
  · have k := congrArg Matrix.conjTranspose (cross C j i h.symm)
    simpa [comm,up,dn,br] using k
theorem comm_axis (i j : SimpleIndex D) :
    ∃ d : ℂ, star d = d ∧ comm (axis C i) (up C j) = d • up C j ∧
      comm (axis C i) (dn C j) = (-d) • dn C j := by
  obtain ⟨d,hd,he,hf⟩ := cor_action C i j
  have a : comm (axis C i) (up C j) = d • up C j := by
    apply Prod.ext
    · exact he
    · have k := congrArg Matrix.conjTranspose hf
      simpa [comm,axis,up,br,hd,neg_sub] using congrArg Neg.neg k
  refine ⟨d,hd,a,?_⟩
  have k := congrArg rev a
  simpa [hd] using congrArg Neg.neg k

#print axioms comm_axis
#print axioms comm_cross
#print axioms comm_up_dn
