import Double148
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

def compatible (H : Square m) : Submodule ℂ (DoubleMat m) where
  carrier := {X | adj H X.1 X.2ᴴ}
  zero_mem' := by simp [adj]
  add_mem' := by
    intro X Y h k
    change X.1ᴴ * H = H * X.2ᴴ at h
    change Y.1ᴴ * H = H * Y.2ᴴ at k
    simp [adj,Matrix.add_mul,Matrix.mul_add,h,k]
  smul_mem' := by
    intro c X h
    change X.1ᴴ * H = H * X.2ᴴ at h
    simp [adj,h]

def value (X : DoubleMat m) : ℂ := (X.1 * X.2ᴴ).trace

theorem positive_value {H : Square m} (hp : H.PosDef) {X : DoubleMat m}
    (h : X ∈ compatible H) (hn : X ≠ 0) : 0 < value X := by
  change adj H X.1 X.2ᴴ at h
  apply h.trace_pos hp
  intro he
  apply hn
  refine Prod.ext he ?_
  have k : X.2ᴴ = 0 := hp.isUnit.mul_right_inj.mp (by rw [← h,he];simp)
  simpa using congrArg Matrix.conjTranspose k

def axes := Submodule.span ℂ (Set.range (axis C))

theorem axes_positive {X : DoubleMat m} (h : X ∈ axes C) (hn : X ≠ 0) : 0 < value X := by
  obtain ⟨H,hp,ha⟩ := common_cartan D
  apply positive_value hp _ hn
  suffices axes C ≤ compatible H from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change adj H (cor C i) (cor C i)ᴴᴴ
  rw [Matrix.conjTranspose_conjTranspose]
  exact torus_transfer C i H ha

theorem rank_positive (i : SimpleIndex D) {X : DoubleMat m}
    (h : X ∈ Submodule.span ℂ ({up C i,dn C i,axis C i} : Set (DoubleMat m)))
    (hn : X ≠ 0) : 0 < value X := by
  obtain ⟨H,⟨hp,ha⟩,ht⟩ := rank_metric C i
  apply positive_value hp _ hn
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ _ ≤ compatible H) h
  rintro _ (rfl|rfl|rfl)
  · change adj H (up C i).1 (up C i).2ᴴ
    simpa [up] using ha
  · change adj H (dn C i).1 (dn C i).2ᴴ
    simpa [dn] using ha.swap hp
  · change adj H (axis C i).1 (axis C i).2ᴴ
    simpa [axis] using torus_transfer C i H ht

#print axioms axes_positive
#print axioms rank_positive
