-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.BaseIso in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 015339200d706fbe0a920d31b249695060894ff1.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions
namespace IsoPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity PinKernel PinWord FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] [IsAlgClosed K] {n m r : ℕ}
    {G : Subgroup (Sq K n)ˣ} {F : Subgroup (Sq K m)ˣ}
    {T : TorusChart r G} {S : TorusChart r F}
    {w : Fin n → Xr r} {d : Fin m → Xr r} {R : Finset (Xr r × Xr r)}
    {Δ : Finset (Xr r)} {c : Xr r → Xr r}
    {p : Xr r → Sq K n} {q : Xr r → Sq K m}
    {U V : Xr r → K → G} {Y Z : Xr r → K → F}
    {H H' : Weight r →+ ℤ}

def pairedT (G : Subgroup (Sq K n)ˣ) (F : Subgroup (Sq K m)ˣ)
    (w : Fin n → Xr r) (d : Fin m → Xr r) : Subgroup (G × F) where
  carrier := {z | ∃ t : Fin r → Kˣ, z.1.val.val = tor w t ∧ z.2.val.val = tor d t}
  one_mem' := ⟨1,(PinPair.tor_one w).symm,(PinPair.tor_one d).symm⟩
  mul_mem' := by
    rintro z y ⟨t,ht,ht'⟩ ⟨u,hu,hu'⟩
    refine ⟨t*u,?_,?_⟩
    · change z.1.val.val * y.1.val.val = _
      rw [ht,hu,PinPair.tor_mul]
    · change z.2.val.val * y.2.val.val = _
      rw [ht',hu',PinPair.tor_mul]
  inv_mem' := by
    rintro z ⟨t,ht,ht'⟩
    exact ⟨t⁻¹,PinPair.tor_inv ht,PinPair.tor_inv ht'⟩

def pairCurves (Δ : Finset (Xr r)) (U : Xr r → K → G) (Y : Xr r → K → F)
    (i : ↥Δ) (a : K) : G × F := (U i.val a,Y i.val a)

def J (w : Fin n → Xr r) (d : Fin m → Xr r) (Δ : Finset (Xr r)) (U V : Xr r → K → G)
    (Y Z : Xr r → K → F) := Subgroup.closure
      (gens (pairedT G F w d) (pairCurves Δ U Y) (pairCurves Δ V Z))

def SingleRead (Δ : Finset (Xr r)) (U : Xr r → K → G) (Y : Xr r → K → F) :=
  ∀ i : Idx m, ∃ p : MP K n, ∀ z ∈ PinWord.family (pairCurves Δ U Y),
    MvPolynomial.eval (point z.1.val) p = point z.2.val i

end
end IsoPair
