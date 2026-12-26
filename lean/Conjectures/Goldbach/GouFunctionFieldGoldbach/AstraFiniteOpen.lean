import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimPoly
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmH

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLocFinite
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (n : ℕ)






set_option maxHeartbeats 1200000 in
abbrev OpenFinite (q : ℤ) (P : ((aff k (Fin n))).Opens) : Prop :=
    Finite (geoTwo k (aC k (Fin n)) q ((P.ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)))
set_option maxHeartbeats 1200000 in
theorem localizationOfFinite  (hn : (2:k) ≠ 0) {U : Scheme} (b : U ⟶ (aff k (Fin n))) [IsFinite b] [Mono b]
    (q : ℤ) (hq : OpenFinite k n (q+1) (complement b)) : Nat.card (geoTwo k (aC k (Fin n)) q ((b)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _))) ≤
      (if q = 2*(n:ℤ) then 2 else 1) * openCard k n (complement b) (q+1) := by
  let d := Functor.LaxMonoidal.ε (b)_*[(ModuleCat.{1} (AstraPower.R 0))]
  have : Epi d := closedEpi b (AstraPower.R 0)
  let sc := ShortComplex.mk (kernel.ι d) d (kernel.condition d)
  have ses : sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel sc (kernelIsKernel d)) inferInstance inferInstance
  let e := (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso ((astraH (ModuleCat.{1} (AstraPower.R 0)) (aC k (Fin n)) (q+1)).mapIso (kernelOpenAny b (AstraPower.R 0)))).toLinearEquiv.toEquiv
  have : Finite (geoTwo k (aC k (Fin n)) (q+1) (((complement b).ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _))) := hq
  have h := ambient k n hn q
  exact (closedSESbound k (aC k (Fin n)) q sc ses h.1 (Finite.of_equiv _ e.symm)).trans
    (Nat.mul_le_mul h.2 (Nat.card_congr e).le)

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraEmbeddingCore
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]




variable (L r : ℕ) (P : (aff k (Fin L ⊕ Fin r)).Opens)

set_option maxHeartbeats 1200000 in
theorem embedBoundOfFinite (n : ℕ) (b : (((zeroMap k L r ⁻¹ᵁ P)) : Scheme) ⟶ aff k (Fin n)) [IsFinite b] [Mono b]
    (e : (((zeroMap k L r ⁻¹ᵁ P))).ι ≫ aC k (Fin L) = b ≫ aC k (Fin n)) (hn : (2:k) ≠ 0) (q : ℤ) (hq : OpenFinite k n (q+1) (complement b)) :
    bareCard k L r P q ≤ (if q = 2*(n:ℤ) then 2 else 1) * openCard k n (complement b) (q+1) := by
  have : LocallyOfFiniteType (aC k (Fin L)) := ftC k _
  have : IsLocallyNoetherian (aff k (Fin L)) := LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin L))
  exact (asOpen k L r P q).le.trans ((embedCard k L n (((zeroMap k L r ⁻¹ᵁ P))).ι b q e).le.trans
    (localizationOfFinite k n hn b q hq))


end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteOpen
section

end
