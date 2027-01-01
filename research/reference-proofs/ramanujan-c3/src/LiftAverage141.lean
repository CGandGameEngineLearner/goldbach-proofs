import TorusTransport141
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
variable (E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)

variable (C : PinnedAction D) (H : Matrix (Fin m) (Fin m) ℂ)

def outerRep : C.lift.range →* Matrix (Fin m) (Fin m) ℂ :=
  (coords140 E).comp (B.G.subtype.comp C.lift.range.subtype)

def matrixOf : GLPoints m ℂ →* Matrix (Fin m) (Fin m) ℂ :=
  (coords140 E).comp (asGL m).toMonoidHom

local instance finiteOuter : Fintype C.lift.range := by
  let _ := finite_lifts C
  exact Fintype.ofFinite _

def pulled := averaged (outerRep E C) H

theorem pulled_pos (h : H.PosDef) : (pulled E C H).PosDef := averaged_pos _ _ h

theorem pulled_lift (g : absoluteGaloisGroup F) :
    (coords140 E (C.lift g).val)ᴴ * pulled E C H =
      pulled E C H * coords140 E (C.lift g⁻¹).val := by
  rw [map_inv]
  exact averaged_inv (outerRep E C) H ⟨_,g,rfl⟩

theorem matrix_transport (g : B.G) (x : GLPoints m ℂ) :
    matrixOf E (dualConj (B := B) g x) =
      coords140 E g.val * matrixOf E x * coords140 E (g⁻¹).val := by
  change coords140 E (asGL m _) = _
  unfold dualConj
  simp only [map_mul,map_inv,MulEquiv.apply_symm_apply]
  rfl

theorem pulled_pair (x y : GLPoints m ℂ)
    (h : ∀ g, (matrixOf E (dualConj (B := B) (C.lift g) x))ᴴ * H =
        H * matrixOf E (dualConj (B := B) (C.lift g) y)) :
    (matrixOf E x)ᴴ * pulled E C H = pulled E C H * matrixOf E y := by
  apply averaged_pair
  rintro ⟨_,g,rfl⟩
  have hg := h g
  rw [matrix_transport,matrix_transport] at hg
  exact hg

#print axioms pulled_pair
#print axioms pulled_pos
#print axioms pulled_lift
