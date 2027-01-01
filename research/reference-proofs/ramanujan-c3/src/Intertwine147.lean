import Hull147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


def intertwining (Y : Square m) : Subalgebra ℂ (Square m) where
  carrier := {X | ∃ Z, Y*X = Z*Y}
  one_mem' := ⟨1,by rw [Matrix.mul_one,Matrix.one_mul]⟩
  zero_mem' := ⟨0,by rw [Matrix.mul_zero,Matrix.zero_mul]⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [Matrix.mul_add,ha,hb,Matrix.add_mul]⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,by rw [← Matrix.mul_assoc,ha,Matrix.mul_assoc,hb,Matrix.mul_assoc]⟩
  algebraMap_mem' c := ⟨algebraMap ℂ (Square m) c,(Algebra.commutes c Y).symm⟩

def BoundedAdjoint : Prop :=
  ∀ X ∈ lieSpace (neutral B), CompactOrbit (mixed C) X

theorem bounded_of_adjoint (h : BoundedAdjoint C) : BoundedRotations C := by
  by_contra hn
  obtain ⟨g,s,Y,hY,hs,hy⟩ := scaled_limit (L := mixed C) hn
  have ht : lieSpace (neutral B) ≤ (intertwining Y).toSubmodule :=
    fun X hx => orbit_intertwine g s Y hy X (h _ hx)
  have hk (x : GLPoints m ℂ) (hx : x ∈ neutral B) (v : Fin m → ℂ) (hv : Y *ᵥ v = 0) :
      Y *ᵥ (x.val *ᵥ v) = 0 := by
    obtain ⟨Z,hz⟩ := algebra_lie D.red.1 D.red.2.1 (intertwining Y) ht x hx
    rw [Matrix.mulVec_mulVec,hz,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
  obtain ⟨P,hp,hc⟩ := kernel_project D Y hk
  have he : ∀ x ∈ mixed C, P * x.val = x.val * P := fun x hx => hc x (mixed_sub C hx)
  exact hY (limit_det g s Y hs hy P hp he (mixed_det C P (idempotent hp) he))

#print axioms bounded_of_adjoint
