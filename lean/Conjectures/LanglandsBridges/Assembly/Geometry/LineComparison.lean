import Conjectures.LanglandsBridges.Assembly.Geometry.Rigid
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace LiuRoot
variable {X T S : Scheme.{0}} {I : Type} {U : I → X.Opens}

abbrev ru {A B : X.Opens} (h : A ≤ B) :=
  Units.map (restr (Y := X) h).toMonoidHom

/-- Transition functions in chosen frames on a common trivializing cover. -/
structure LineData (U : I → X.Opens) where
  d : ∀ i j, Γ(X,U i ⊓ U j)ˣ
  cocycle : ∀ i j k (V : X.Opens) (h : V ≤ U i ⊓ U j) (l : V ≤ U j ⊓ U k)
    (m : V ≤ U i ⊓ U k),
    ru (X := X) h (d i j) * ru (X := X) l (d j k) = ru (X := X) m (d i k)

/-- The given map of tensor squares, in coordinates from source L to target M. -/
structure SquareMap (L M : LineData U) where
  a : ∀ i, Γ(X,U i)ˣ
  compat : ∀ i j, ru (X := X) (show U i ⊓ U j ≤ U i from inf_le_left) (a i) * (L.d i j)^2 =
    (M.d i j)^2 * ru (X := X) (show U i ⊓ U j ≤ U j from inf_le_right) (a j)

variable {L M N : LineData U}


def comparison (c : iSup U = ⊤) (t : ∀ i, IsUnit (2 : Γ(X,U i))) (F : SquareMap L M) :
    Square U where
  a i := F.a i
  d i j := ↑(M.d i j / L.d i j)
  cover := c
  units i := ⟨t i,(F.a i).isUnit⟩
  transition i j := by
    refine ⟨Units.isUnit _,?_⟩
    have e := F.compat i j
    have aux {G : Type} [CommGroup G] (a b x y : G)
        (h : a * x^2 = y^2 * b) : a = (y / x)^2 * b := by
      rw [div_pow,div_mul_eq_mul_div,← h,mul_div_cancel_right]
    exact congrArg Units.val (aux _ _ _ _ e)
  cocycle i j k V h l m := by
    have e : ru (X := X) h (M.d i j / L.d i j) * ru (X := X) l (M.d j k / L.d j k) =
        ru (X := X) m (M.d i k / L.d i k) := by
      simp only [map_div,div_mul_div_comm,M.cocycle i j k V h l m,L.cocycle i j k V h l m]
    exact congrArg Units.val e

def SquareMap.thenMap (F : SquareMap L M) (G : SquareMap M N) : SquareMap L N where
  a i := G.a i * F.a i
  compat i j := by
    rw [map_mul,map_mul,mul_assoc,F.compat,← mul_assoc,G.compat,mul_assoc]
end LiuRoot
