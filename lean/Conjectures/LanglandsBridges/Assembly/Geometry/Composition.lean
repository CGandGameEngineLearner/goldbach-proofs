import Conjectures.LanglandsBridges.Assembly.Geometry.LineComparison
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace LiuRoot
variable {X T S : Scheme.{0}} {I : Type} {U : I → X.Opens}
variable {L M N : LineData U} {F : SquareMap L M} {G : SquareMap M N}
variable {c : iSup U = ⊤} {t : ∀ i, IsUnit (2 : Γ(X,U i))} {q : T ⟶ X}

theorem iso_coordinates (x : Root (comparison c t F) q) :
    (∀ i, IsUnit (x.x i)) ∧
    ∀ i j, restr (Y := T) (show q ⁻¹ᵁ (U i ⊓ U j) ≤ q ⁻¹ᵁ U i from fun _ e => e.1) (x.x i) *
        q.app _ (L.d i j) =
      q.app _ (M.d i j) *
        restr (Y := T) (show q ⁻¹ᵁ (U i ⊓ U j) ≤ q ⁻¹ᵁ U j from fun _ e => e.2) (x.x j) := by
  constructor
  · intro i
    apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [x.sq]
    exact (F.a i).isUnit.map (q.app _).hom
  intro i j
  have e : (comparison c t F).d i j * (L.d i j : Γ(X,U i ⊓ U j)) = M.d i j :=
    congrArg Units.val (div_mul_cancel (M.d i j) (L.d i j))
  have h := congrArg (q.app _).hom e
  rw [map_mul] at h
  rw [← h, mul_right_comm (q.app _ ((comparison c t F).d i j))]
  exact congrArg (· * q.app _ (L.d i j)) (x.glue i j)

def compose_root (x : Root (comparison c t F) q) (y : Root (comparison c t G) q) :
    Root (comparison c t (F.thenMap G)) q where
  x i := y.x i * x.x i
  sq i := by
    rw [mul_pow,y.sq,x.sq]
    exact (map_mul (q.app (U i)).hom ↑(G.a i) ↑(F.a i)).symm
  glue i j := by
    have h : (comparison c t (F.thenMap G)).d i j =
        (comparison c t G).d i j * (comparison c t F).d i j := by
      have h' : N.d i j / L.d i j = (N.d i j / M.d i j) * (M.d i j / L.d i j) := by
        rw [div_mul_div_cancel]
      exact congrArg Units.val h'
    rw [map_mul,map_mul,y.glue,x.glue,h,map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem frame_composition (f : T ⟶ S) (b : S ⟶ T) (hb : b ≫ f = 𝟙 S)
    (hc : ConnectedFibers f) (x : Root (comparison c t F) q) (y : Root (comparison c t G) q)
    (z : Root (comparison c t (F.thenMap G)) q)
    (h : ∀ i, b.app _ (z.x i) = b.app _ (y.x i) * b.app _ (x.x i)) :
    ∀ i, z.x i = y.x i * x.x i := by
  have e : z = compose_root x y := by
    apply root_rigid f b hb hc
    intro i
    exact (h i).trans (map_mul (b.app _).hom _ _).symm
  rw [e]
  exact fun _ => rfl
end LiuRoot
#print axioms LiuRoot.frame_composition
#print axioms LiuRoot.iso_coordinates
