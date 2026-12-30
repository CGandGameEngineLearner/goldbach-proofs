import Twins149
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

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ} {T : TorusChart r (neutral B)}

theorem root_move (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (S : Submodule ℂ (DoubleMat m))
    (hs : ∀ X ∈ S, comm (velocity u,(velocity v)ᴴ) X ∈ S)
    (z : ℂ) (X : DoubleMat m) (hx : X ∈ S) :
    twins (u z) (v (star z))⁻¹ X ∈ S := by
  let A : DoubleMat m := z • (velocity u,(velocity v)ᴴ)
  let L := LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
  have ha : IsNilpotent A := (twin_nil hu hv).smul z
  have hl : IsNilpotent L := (LinearMap.commute_mulLeft_right A A).isNilpotent_sub
    (by rwa [LinearMap.isNilpotent_mulLeft_iff]) (by rwa [LinearMap.isNilpotent_mulRight_iff])
  have k (Y) (hy : Y ∈ S) : L Y ∈ S := by
    change comm (z • (velocity u,(velocity v)ᴴ)) Y ∈ S
    rw [scale_comm]
    exact S.smul_mem _ (hs Y hy)
  have e := nil_flow S L hl k _ (twin_deriv hu hv z X)
  have he : twins (u (z*(0:ℝ))) (v (-star z*(0:ℝ))) X ∈ S := by
    simpa [twins,hu.2.1,hv.2.1,actMatrix] using hx
  have hi : v (-star z) = (v (star z))⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← hv.2.2.1,neg_add_cancel,hv.2.1])
  simpa only [Complex.ofReal_one,mul_one,hi] using e he 1

theorem twins_mul (g h a b : GLPoints m ℂ) (X : DoubleMat m) :
    twins (g*a) (h*b) X = twins g h (twins a b X) := by
  simp [twins,actMatrix,Matrix.mul_assoc]

#print axioms root_move
#print axioms twins_mul
