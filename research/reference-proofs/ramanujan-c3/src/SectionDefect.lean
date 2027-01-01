import RealizeSection
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

namespace PolySection
variable (s : PolySection U d) (v : Ramanujan.Place F)

def AdditiveMod (D : GroupModel F n) : Prop :=
  ∀ x y, ((s.point x).val * (s.point y).val)⁻¹ * (s.point (x+y)).val ∈ D.points F

def defect (xy : (Fin d → LocalField v) × (Fin d → LocalField v)) :=
  (s.groupValue v xy.1 * s.groupValue v xy.2)⁻¹ * s.groupValue v (xy.1+xy.2)

theorem defect_continuous : Continuous (s.defect v) :=
  (((s.groupValue_continuous v).comp continuous_fst).mul
    ((s.groupValue_continuous v).comp continuous_snd)).inv.mul
      ((s.groupValue_continuous v).comp (continuous_fst.add continuous_snd))

theorem defect_diagonal (h : s.AdditiveMod D) (x y : Fin d → F) :
    s.defect v (diagonalVector v x,diagonalVector v y) ∈ D.localPoints v := by
  have e : diagonalVector v x + diagonalVector v y = diagonalVector v (x+y) :=
    funext fun i => (map_add (embedLocal v) (x i) (y i)).symm
  simp only [defect,e,s.groupValue_diagonal]
  rw [← Subgroup.coe_mul,← Subgroup.coe_inv,← Subgroup.coe_mul,
    ← map_mul,← map_inv,← map_mul]
  exact (D.atLocal v ⟨_,h x y⟩).property

theorem defect_mem (h : s.AdditiveMod D) (x y : Fin d → LocalField v) :
    s.defect v (x,y) ∈ D.localPoints v := by
  refine ((dense_vector v).prodMap (dense_vector v)).induction_on
    (p := fun z => s.defect v z ∈ D.localPoints v) (x,y)
    ((closed_localPoints D v).preimage (s.defect_continuous v)) ?_
  exact fun z => s.defect_diagonal v h z.1 z.2

theorem realize_add (h : s.AdditiveMod D) (hd : D.geom ≤ U.geom) (x y : Fin d → LocalField v) :
    ∃ z, s.realize v (x+y) = s.realize v x * s.realize v y * localMap hd v z := by
  let z : D.localPoints v := ⟨_,s.defect_mem v h x y⟩
  have e : localMap hd v z = (s.realize v x * s.realize v y)⁻¹ * s.realize v (x+y) := rfl
  exact ⟨z,by rw [e,mul_inv_cancel_left]⟩
end PolySection
