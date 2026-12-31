
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Categories
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Completion

/-! # Synchronization and relabelling of legs -/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

variable {ι W M : Type*} [Group W] [Monoid M]

def Weil.ofFrob (d : W →* Degrees) (F : W) (h : d F = step) : Weil W where
  deg := d
  lift := zpowersHom W F
  section_deg z := by
    rw [zpowersHom_apply, map_zpow, h]
    apply Multiplicative.toAdd.injective
    simp [step]

def permute (s : Equiv.Perm ι) : (ι → W) ≃* (ι → W) where
  toFun w i := w (s.symm i)
  invFun w i := w (s i)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := rfl

theorem permute_mul (s t : Equiv.Perm ι) (x : ι → W) :
    permute (s*t) x = permute s (permute t x) := rfl

theorem relabel [DecidableEq ι] (s : Equiv.Perm ι) (i : ι) (w : W) :
    permute s (Pi.mulSingle i w) = Pi.mulSingle (s i) w := by
  funext j
  simp [permute, Pi.mulSingle_apply, Equiv.symm_apply_eq]

theorem relabel_phi [Fintype ι] [DecidableEq ι] {D : Weil W}
    (A : Legs (fun _ : ι => D) M) (s : Equiv.Perm ι) (i : ι) :
    A.action (permute s (Pi.mulSingle i D.frob)) = A.phi (s i) := by
  rw [relabel]
  exact A.partial_frob _

namespace Sync
variable {U : ι → Type*} [∀ i, Group (U i)] (D : ∀ i, Weil (U i))

def sameDegree : Subgroup (∀ i, U i) where
  carrier := {w | ∀ i j, (D i).deg (w i) = (D j).deg (w j)}
  one_mem' := by intro i j; simp
  mul_mem' {x y} hx hy := by
    intro i j
    simp only [Pi.mul_apply, map_mul, hx i j, hy i j]
  inv_mem' {x} hx := by
    intro i j
    simp only [Pi.inv_apply, map_inv, hx i j]

def base : Degrees →* sameDegree D where
  toFun z := ⟨fun i => (D i).lift z, fun i j => by simp [(D i).section_deg, (D j).section_deg]⟩
  map_one' := Subtype.ext (by funext; simp)
  map_mul' _ _ := Subtype.ext (by funext; simp)

def geometric (x : ∀ i, (D i).deg.ker) : sameDegree D :=
  ⟨fun i => (x i).val, fun i j => (show (D i).deg (x i).val = 1 from (x i).property).trans
    (show (D j).deg (x j).val = 1 from (x j).property).symm⟩

theorem normal [Nonempty ι] (x : sameDegree D) :
    ∃ z : Degrees, x = geometric D (fun i => (D i).inertia (x.val i)) * base D z := by
  let j : ι := Classical.arbitrary ι
  refine ⟨(D j).deg (x.val j), Subtype.ext ?_⟩
  funext i
  change x.val i = ((D i).inertia (x.val i)).val * (D i).lift ((D j).deg (x.val j))
  rw [← x.property i j, (D i).normal_form]

variable [Fintype ι] [DecidableEq ι]
def geomLeg (i : ι) (x : (D i).deg.ker) := geometric D (Pi.mulSingle i x)

omit [Fintype ι] in
theorem geomLeg_val (i : ι) (x : (D i).deg.ker) :
    (geomLeg D i x).val = Pi.mulSingle i x.val := by
  funext j
  change (Pi.mulSingle (M := fun l => (D l).deg.ker) i x j).val = _
  by_cases h : j = i
  · subst j; simp
  rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
  rfl

def geoMap : (∀ i, (D i).deg.ker) →* sameDegree D where
  toFun := geometric D
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Agreement with a prescribed arithmetic action follows from the individual
geometric kernels and the single synchronized Frobenius. -/
theorem extend_synchronized [Nonempty ι] (A : Legs D M) (r : sameDegree D →* M)
    (hg : ∀ i x, r (geomLeg D i x) = (A.data i).geom x)
    (hf : r (base D step) =
      Finset.univ.noncommProd A.phi (fun _ _ _ _ h => A.commute_phi h)) :
    ∀ x : sameDegree D, A.action x.val = r x := by
  have hgeom : (A.action.comp (sameDegree D).subtype).comp (geoMap D) =
      r.comp (geoMap D) := by
    apply MonoidHom.pi_ext
    intro i x
    change A.action (geomLeg D i x).val = r (geomLeg D i x)
    rw [geomLeg_val, Legs.single, Weil.Datum.on_geom, hg]
  have hstep : A.action (base D step).val = r (base D step) := A.synchronized.trans hf.symm
  have hz (z : Degrees) : A.action (base D z).val = r (base D z) := by
    let f := (A.action.comp (sameDegree D).subtype).comp (base D)
    let g := r.comp (base D)
    change f z = g z
    have pos (n : ℕ) : f (step^n) = g (step^n) := by
      rw [map_pow, map_pow, show f step = g step from hstep]
    have hneg : f step⁻¹ = g step⁻¹ := by
      calc
        _ = f step⁻¹ * (g step * g step⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
        _ = _ := by rw [← mul_assoc, ← show f step = g step from hstep,
          ← map_mul, inv_mul_cancel, map_one, one_mul]
    have he : z = step ^ z.toAdd := by
      apply Multiplicative.toAdd.injective
      simp [step]
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    cases z.toAdd with
    | ofNat n => exact pos n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, map_pow, map_pow, hneg]
  intro x
  obtain ⟨z, he⟩ := normal D x
  conv_lhs => rw [he, Subgroup.coe_mul, map_mul, hz]
  conv_rhs => rw [he, map_mul]
  exact congrArg (· * r (base D z)) (DFunLike.congr_fun hgeom (fun i => (D i).inertia (x.val i)))

end Sync
end LanglandsGaloisGeo.GOSDrinfeld
