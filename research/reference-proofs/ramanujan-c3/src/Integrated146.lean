import Dense146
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

variable (C : PinnedAction D)

attribute [local instance 100] LieRing.ofAssociativeRing

theorem normalized_triple (i : SimpleIndex D) :
    let E := velocity (C.pin i.val)
    let Y := velocity ((lines C).v i)
    IsSl2Triple ⁅E,Y⁆ E Y := by
  let E := velocity (C.pin i.val)
  let Y := velocity ((lines C).v i)
  let Z := E*Y-Y*E
  have h : Z * E - E * Z = (2 : ℂ) • E := fixed_twice C i
  have k : Z * Y = Y * Z - (2 : ℂ) • Y := (lines_normalized C i).2
  change IsSl2Triple Z E Y
  refine ⟨?_,rfl,?_,?_⟩
  · intro e
    rw [e,Matrix.zero_mul,Matrix.mul_zero,sub_zero] at h
    exact (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (velocity_nonzero (pinned_positive (C := C) i))) h.symm
  · simpa only [LieRing.of_associative_ring_bracket,two_smul] using h
  · rw [LieRing.of_associative_ring_bracket,k,two_smul,two_smul]
    abel

theorem integrated (i : SimpleIndex D) :
    ∃ φ : RankOne →* GLPoints m ℂ, (∀ z, φ (elementary z) = C.pin i.val z) ∧
      ∀ z, φ (negative z) = (lines C).v i z := by
  obtain ⟨φ,he,hf⟩ := triple_integrate (pinned_positive (C := C) i) ((lines C).root i)
    (a := 1) (by rw [one_smul]; exact normalized_triple C i)
  exact ⟨φ,he,fun z => by rw [hf,one_mul]⟩

#print axioms integrated
