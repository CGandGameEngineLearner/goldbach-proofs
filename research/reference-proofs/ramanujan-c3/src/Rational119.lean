import Radical119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open Field GroupModel InnerForms
noncomputable section
variable {F : Type} [Field F] {n : ℕ}

open Matrix.GeneralLinearGroup
variable (g : MatGroup n F)
def bar : MatGroup n (AlgebraicClosure F) := map (algebraMap F _) g
theorem sep : SepEntries (bar g) := fun i j => isSeparable_algebraMap (g.val i j)
theorem gal (σ : absoluteGaloisGroup F) : galMatrix σ (bar g) = bar g := by
  apply Units.ext
  ext i j
  exact σ.commutes (g.val i j)

variable (U : GroupModel F n)
theorem inside (σ : absoluteGaloisGroup F) : (bar g)⁻¹ * galMatrix σ (bar g) ∈ U.geom := by
  rw [gal,inv_mul_cancel]
  exact U.geom.one_mem

def moved := innerModel U (bar g⁻¹) (sep _) (inside _ _)
theorem moved_geom : (moved g U).geom = pull (bar g) U.geom := by
  ext x
  rw [mem]
  have e := inner_geom U (bar g⁻¹) (sep _) (inside _ _) x
  change x ∈ (moved g U).geom ↔ (bar g⁻¹)⁻¹ * x * bar g⁻¹ ∈ U.geom at e
  rwa [show bar g⁻¹ = (bar g)⁻¹ from map_inv _ _,inv_inv] at e

theorem bar_mem {H : GroupModel F n} (y : H.points F) : bar y.val ∈ H.geom :=
  (modelBaseChange H (Algebra.ofId F (AlgebraicClosure F)) y.val).mpr y.property

theorem chart (v : Ramanujan.Place F) :
    Chart U (bar g⁻¹) v (map (embedLocal v) g) := by
  let K := LocalField v
  let _ : Algebra F K := (embedLocal v).toAlgebra
  let L := AlgebraicClosure K
  let i : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  refine ⟨i,?_⟩
  have e : map i.toRingHom (bar g) = map (algebraMap K L) (map (embedLocal v) g) := by
    apply Units.ext
    ext r c
    exact (i.commutes (g.val r c)).trans (IsScalarTower.algebraMap_apply F K L _)
  rw [show bar g⁻¹ = (bar g)⁻¹ from map_inv _ _,map_inv,e,mul_inv_cancel]
  exact (U.points L).one_mem

#print axioms chart
