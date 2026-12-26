import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientVanishing
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIsogeny
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberGeo
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisSquare
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAmplitude
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSMkAffine
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisAmp
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmH
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteLayers
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSTransfer
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberOpen
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXMain

private noncomputable abbrev gouGuard_GWXHigh_map_ne_zero := @map_ne_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLineLemmas
section
section
open CategoryTheory AlgebraicGeometry Polynomial AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section
variable {k T : Type} [Field k] [CommRing T] (O : (sp T).Opens)
    (d : T) (σ : T →+* k[X]) (c : k) {n : ℕ} (ho : Odd n)
    (hσ : σ d = C c * X^n)
    (hz : ∀ p : PrimeSpectrum k[X], sm σ p ∈ O ↔ σ d ∉ p.asIdeal)

include hσ hz in
set_option maxHeartbeats 900000 in
theorem monoEmpty (hc : c = 0) : ∀ y, (inv (base1 k) ≫ sm σ) y ∉ O := by
  intro y
  change sm σ (inv (base1 k) y) ∉ O
  intro h
  have h₀ := (hz _).mp h
  rw [hσ,hc,map_zero,zero_mul] at h₀
  exact h₀ (Ideal.zero_mem _)
include ho hσ hz in
set_option maxHeartbeats 900000 in
theorem monoOpen (hc : c ≠ 0) :
    ∀ y, (inv (base1 k) ≫ sm σ) y ∈ O ↔ y ∈ Set.range (jA k).base := by
  intro y
  obtain ⟨p,rfl⟩ := (base1 k).homeomorph.surjective y
  change ((base1 k ≫ inv (base1 k) ≫ sm σ) p ∈ O) ↔
    (base1 k).base p ∈ Set.range ((base1 k).base ∘ (jG k).base)
  rw [IsIso.hom_inv_id_assoc,Set.range_comp]
  refine (hz p).trans ?_
  have hi : Function.Injective (base1 k).base := (base1 k).homeomorph.injective
  have im : (base1 k).base p ∈ (base1 k).base '' Set.range (jG k).base ↔ p ∈ Set.range (jG k).base := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact (hi he) ▸ hx
    · exact fun hp => ⟨p,hp,rfl⟩
  rw [hσ,im]
  change _ ↔ p ∈ Set.range (PrimeSpectrum.comap (algebraMap k[X] (Gm k)))
  rw [PrimeSpectrum.localization_away_comap_range _ (X : k[X])]
  change _ ↔ X ∉ p.asIdeal
  apply not_congr
  constructor
  · intro h
    rcases p.isPrime.mem_or_mem h with h|h
    · exact (p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((isUnit_iff_ne_zero.mpr hc).map C))).elim
    · exact p.isPrime.mem_of_pow_mem _ h
  · intro h
    exact p.asIdeal.mul_mem_left _ (p.asIdeal.pow_mem_of_mem h n ho.pos)

end
end AstraOdd
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (N : ℕ)




set_option maxHeartbeats 1000000 in
theorem innerKill {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    (e : X ⟶ Y) (t : Y ⟶ X) (d : Y ⟶ Y)
    (he : e ≫ t = (2:ℕ) • 𝟙 _) (hd : e ≫ d = 0)
    (F : C ⥤ Sheaf ((Spec (.of k)).smallEtaleTopology) (ModuleCat.{1} (AstraPower.R N))) [F.Additive]
    (hi : Nonempty (F.obj X ≅ F.obj Y))
    (h : smallTwo N (((Sheaf.Γ ((Spec (.of k)).smallEtaleTopology) (ModuleCat.{1} (AstraPower.R N)))).obj (F.obj X))) :
    (2:ℕ) • F.map d = 0 := by
  obtain ⟨i⟩ := hi
  let E := (constantSheaf ((Spec (.of k)).smallEtaleTopology) (ModuleCat.{1} (AstraPower.R N))).asEquivalence
  let a := E.toAdjunction.rightAdjointUniq (constantSheafΓAdj ((Spec (.of k)).smallEtaleTopology) (ModuleCat.{1} (AstraPower.R N)))
  have b := killMap e t d he hd (F ⋙ (Sheaf.Γ ((Spec (.of k)).smallEtaleTopology) (ModuleCat.{1} (AstraPower.R N)))) ⟨((Sheaf.Γ ((Spec (.of k)).smallEtaleTopology) (ModuleCat.{1} (AstraPower.R N)))).mapIso i⟩ h
  apply E.inverse.map_injective
  rw [Functor.map_zero,←cancel_mono (a.hom.app _),a.hom.naturality,
    Functor.map_nsmul,zero_comp]
  change (2:ℕ) • ((Sheaf.Γ ((Spec (.of k)).smallEtaleTopology) (ModuleCat.{1} (AstraPower.R N)))).map (F.map d) = 0 at b
  rw [b,comp_zero]

end
end AstraOdd
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (N : ℕ)



variable {T X Y : Scheme} (O : T.Opens) (v : X ⟶ T) (f : X ⟶ Y) [HasCompactification f]
    (x : sp k ⟶ Y) (u : aff k (Fin 1) ⟶ X) (sq : IsPullback u (aC k (Fin 1)) f x)
    (q : ℤ)


include sq in
set_option maxHeartbeats 1300000 in
theorem axisObj (M : Sheaf (O : Scheme).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))) :
    Nonempty (((((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (v)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) f q ⋙ (x)^*[(ModuleCat.{1} (AstraPower.R N))]))).obj M ≅ ((((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (u ≫ v)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q))).obj M) := by
  obtain ⟨e⟩ := fiberObj (AstraPower.R N) sq ((v)^*[(ModuleCat.{1} (AstraPower.R N))].obj ((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))].obj M)) q
  exact ⟨e ≪≫ (astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q).mapIso ((Etale.upperStarComp (ModuleCat.{1} (AstraPower.R N)) u v).app _).symm⟩
include sq in
set_option maxHeartbeats 1300000 in
theorem axisKill {M P : Sheaf (O : Scheme).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))}
    (e : M ⟶ P) (t : P ⟶ M) (d : P ⟶ P)
    (he : e ≫ t = (2:ℕ) • 𝟙 _) (hd : e ≫ d = 0)
    (h : IsZero (((((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (u ≫ v)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q))).obj P) ∨
      (Nonempty (((((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (u ≫ v)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q))).obj M ≅ ((((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (u ≫ v)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q))).obj P) ∧ smallTwo N (((Sheaf.Γ (sp k).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).obj (((((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (u ≫ v)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q))).obj M)))) :
    (2:ℕ) • (x)^*[(ModuleCat.{1} (AstraPower.R N))].map ((astraH (ModuleCat.{1} (AstraPower.R N)) f q).map ((v)^*[(ModuleCat.{1} (AstraPower.R N))].map ((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))].map d))) = 0 := by
  obtain ⟨b⟩ := axisObj N O v f x u sq q P
  rcases h with h|⟨⟨i⟩,h⟩
  · exact (h.of_iso b).eq_of_src _ _
  obtain ⟨a⟩ := axisObj N O v f x u sq q M
  have : (astraH (ModuleCat.{1} (AstraPower.R N)) f q).Additive := by unfold astraH; infer_instance
  exact innerKill k N e t d he hd (((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (v)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) f q ⋙ (x)^*[(ModuleCat.{1} (AstraPower.R N))])) ⟨a ≪≫ i ≪≫ b.symm⟩ (smallIso N (((Sheaf.Γ (sp k).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).mapIso a) h)

end
end AstraOdd
end


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPunctLine
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (N : ℕ)



variable {T : Type} [CommRing T] {O : Scheme}
    (j : O ⟶ sp T) [IsOpenImmersion j] (z : aff k (Fin 1) ⟶ sp T)
    (g : sp (Gm k) ⟶ O) (sq : IsPullback g (jA k) j z)
include sq in
set_option maxHeartbeats 1600000 in
theorem lineObj (q : ℤ) (M : Sheaf O.smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))) :
    Nonempty ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q).obj ((z)^*[(ModuleCat.{1} (AstraPower.R N))].obj ((j)_!open[(ModuleCat.{1} (AstraPower.R N))].obj M)) ≅
      (astraH (ModuleCat.{1} (AstraPower.R N)) (gg k) q).obj ((g)^*[(ModuleCat.{1} (AstraPower.R N))].obj M)) := by
  have := Etale.isIso_openImmersionLowerShriekBaseChangeMap (ModuleCat.{1} (AstraPower.R N)) sq
  let t := (asIso (Etale.openImmersionLowerShriekBaseChangeMap (ModuleCat.{1} (AstraPower.R N)) sq.toCommSq)).app M
  have e : jA k ≫ aC k (Fin 1) = gg k := by
    rw [jA,Category.assoc,base1_over,jG,← sm_comp]; rfl
  have : HasCompactification (jA k ≫ aC k (Fin 1)) := by rw [e];infer_instance
  obtain ⟨u⟩ := openTotal (AstraPower.R N) (jA k) (aC k (Fin 1)) ((g)^*[(ModuleCat.{1} (AstraPower.R N))].obj M)
  have h : ∀ f : sp (Gm k) ⟶ sp k, ∀ [HasCompactification f], f = gg k →
      Nonempty (astraH (ModuleCat.{1} (AstraPower.R N)) f q ≅ astraH (ModuleCat.{1} (AstraPower.R N)) (gg k) q) := by
    intro f h hf
    subst f
    exact ⟨Iso.refl _⟩
  obtain ⟨w⟩ := h _ e
  exact ⟨(astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q).mapIso t.symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso u.symm ≪≫ w.app _⟩
include sq in
set_option maxHeartbeats 1600000 in
theorem lineObjects (hn : (2:k) ≠ 0) (q : ℤ) (d : T)
    (c : k) (hc : c ≠ 0) {n : ℕ} (ho : Odd n)
    (σ : T →+* Gm k) (hσ : σ d = incl k c * (unitX k : Gm k)^n)
    (hg : g ≫ j = sm σ) :
    let F := (j)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (z)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q
    Nonempty (F.obj (𝟙_ _) ≅ F.obj ((π d j)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _))) ∧
      smallTwo N (((Sheaf.Γ (sp k).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).obj (F.obj (𝟙_ _))) := by
  obtain ⟨u⟩ := lineObj k N j z g sq q (𝟙_ _)
  obtain ⟨v⟩ := lineObj k N j z g sq q ((π d j)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _))
  obtain ⟨a⟩ := coverBC σ hσ (AstraPower.R N) j g hg
  obtain ⟨b⟩ := oddIso k N c hc ho q
  let H := astraH (ModuleCat.{1} (AstraPower.R N)) (gg k) q
  let e := u ≪≫ H.mapIso (Functor.Monoidal.εIso (g)^*[(ModuleCat.{1} (AstraPower.R N))]).symm
  exact ⟨⟨e ≪≫ b ≪≫ (H.mapIso a).symm ≪≫ v.symm⟩,smallIso N (((Sheaf.Γ (sp k).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).mapIso e) (punctSmall k N hn q)⟩

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLineRange
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable (k : Type) [Field k] {T : Scheme} (O : T.Opens)
    (z : aff k (Fin 1) ⟶ T)
set_option maxHeartbeats 1000000 in
theorem punctPull (h : ∀ x, z x ∈ O ↔ x ∈ Set.range (jA k).base) :
    ∃ g, IsPullback g (jA k) O.ι z := by
  have a : Set.range (jA k ≫ z).base ⊆ Set.range O.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact (h _).mpr ⟨x,rfl⟩
  refine ⟨IsOpenImmersion.lift O.ι (jA k ≫ z) a,
    IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac _ _ a).symm ?_⟩
  ext x
  change z x ∈ Set.range O.ι.base ↔ _
  rw [Scheme.Opens.range_ι]
  exact h x
variable (Λ : Type 1) [CommRing Λ] [Finite Λ]

set_option maxHeartbeats 1000000 in
theorem emptyLine (M : Sheaf (O : Scheme).smallEtaleTopology (ModuleCat.{1} Λ))
    (h : ∀ x, z x ∉ O) :
    IsZero ((z)^*[(ModuleCat.{1} Λ)].obj ((O.ι)_!open[(ModuleCat.{1} Λ)].obj M)) := by
  let s := isPullback_morphismRestrict z O
  have := Etale.isIso_openImmersionLowerShriekBaseChangeMap (ModuleCat.{1} Λ) s
  let t := (asIso (Etale.openImmersionLowerShriekBaseChangeMap (ModuleCat.{1} Λ) s.toCommSq)).app M
  apply IsZero.of_iso _ t.symm
  apply (((z ⁻¹ᵁ O).ι)_!open[(ModuleCat.{1} Λ)]).map_isZero
  apply isZero_of_forall_isZero_upperStar_algClosurePoint Λ
  exact fun x => (h x.val x.property).elim


end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12MonoObjects
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale Polynomial
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (N : ℕ)



variable {T : Type} [CommRing T] (O : (sp T).Opens)
    (d : T) (σ : T →+* k[X]) (c : k) {n : ℕ} (ho : Odd n)
    (hσ : σ d = C c * X^n)
    (hz : ∀ p : PrimeSpectrum k[X], sm σ p ∈ O ↔ σ d ∉ p.asIdeal)
include ho hσ hz in
set_option maxHeartbeats 1300000 in
theorem monoObjects (hn : (2:k) ≠ 0) (q : ℤ) :
    let F := (O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (inv (base1 k) ≫ sm σ)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q
    let P := (π d O.ι)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _)
    IsZero (F.obj P) ∨ (Nonempty (F.obj (𝟙_ _) ≅ F.obj P) ∧
      smallTwo N (((Sheaf.Γ (sp k).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).obj (F.obj (𝟙_ _)))) := by
  by_cases hc : c = 0
  · left
    have : (astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q).Additive := by unfold astraH; infer_instance
    exact (astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q).map_isZero
      (emptyLine k O _ (AstraPower.R N) _ (monoEmpty O d σ c hσ hz hc))
  right
  obtain ⟨g,sq⟩ := punctPull k O _ (monoOpen O d σ c ho hσ hz hc)
  let ρ := (algebraMap k[X] (Gm k)).comp σ
  have hρ : ρ d = incl k c * (unitX k : Gm k)^n := by
    unfold ρ
    rw [RingHom.comp_apply,hσ,map_mul,map_pow]
    rfl
  have hg : g ≫ O.ι = sm ρ := by
    unfold ρ
    rw [sq.w,jA,Category.assoc,IsIso.hom_inv_id_assoc,sm_comp]
  exact lineObjects k N O.ι _ g sq hn q d c hc ho ρ hρ hg

end
end AstraOdd
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12AxisPoint
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale Polynomial
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (N : ℕ)


variable {T : Type} [CommRing T] {r : ℕ} {I : Type} [Finite I]
    (O : (sp T).Opens) (d : T) (v : T →+* V Ω r)
    (E : V Ω r ≃+* Polynomial (MvPolynomial I Ω))
    (hE : ∀ w : Ω, E (MvPolynomial.C w) = C (MvPolynomial.C w))
    (c : MvPolynomial I Ω) {n : ℕ} (ho : Odd n)
    (hσ : E (v d) = C c * X^n)
    (hz : ∀ p : PrimeSpectrum (V Ω r), sm v p ∈ O ↔ v d ∉ p.asIdeal)



set_option maxHeartbeats 1400000 in
lemma totalProj (e : ∀ w : Ω, E (MvPolynomial.C w) = C (MvPolynomial.C w)) :
    proj E ≫ aC Ω I = aC Ω (Fin r) := by
  change proj E ≫ sm MvPolynomial.C = sm MvPolynomial.C
  rw [proj,← sm_comp]
  apply congrArg sm
  exact RingHom.ext fun w => E.symm_apply_eq.mpr (e w).symm
include ho hσ hz in
set_option maxHeartbeats 1400000 in
theorem axisPoint {k : Type} [Field k] [IsAlgClosed k] (ψ : MvPolynomial I Ω →+* k)
    (hn : (2:Ω) ≠ 0) (j : ℤ) :
    let J := (O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (fromAxis E ψ ≫ sm v)^*[(ModuleCat.{1} (AstraPower.R N))] ⋙ astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) j
    IsZero (J.obj ((π d O.ι)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _))) ∨ (Nonempty (J.obj ((𝟙_ (Sheaf (O : Scheme).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))) ≅ J.obj ((π d O.ι)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _))) ∧
      smallTwo N ((Sheaf.Γ (sp k).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))).obj (J.obj ((𝟙_ (Sheaf (O : Scheme).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))))))) := by
  let σ := (mapRingHom ψ).comp (E.toRingHom.comp v)
  have hs' : σ d = C (ψ c) * X^n := by
    change (E (v d)).map ψ = _
    rw [hσ,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
  have hz' : ∀ p : PrimeSpectrum k[X], sm σ p ∈ O ↔ σ d ∉ p.asIdeal := by
    intro p
    exact hz (sm ((mapRingHom ψ).comp E.toRingHom) p)
  have hn' : (2:k) ≠ 0 := by
    simpa only [map_ofNat] using (gouGuard_GWXHigh_map_ne_zero (ψ.comp MvPolynomial.C)).mpr hn
  have eq : fromAxis E ψ ≫ sm v = inv (base1 k) ≫ sm σ := by
    unfold fromAxis σ
    rw [Category.assoc,Category.assoc,sm_comp,sm_comp]
  rw [eq]
  exact monoObjects N O d σ (ψ c) ho hs' hz' hn' j

end
end AstraOdd
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12AxisBound
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale Polynomial
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (N : ℕ)



set_option maxHeartbeats 1400000 in
theorem axisBound {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasCompactification f] [HasCompactification g] (l : X ⟶ Z) [HasCompactification l]
    (ef : f ≫ g = l) (h : affineFibers f 1)
    {C : Type*} [Category* C] [Preadditive C] (B : C ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))
    [B.Additive] {P : C} (m : P ⟶ P) (hs : m ≫ m = (2:ℕ) • m)
    (hz : ∀ (j : ℤ) (z : Y), (2:ℕ) • (Y.algClosurePoint z)^*[(ModuleCat.{1} (AstraPower.R N))].map
      ((astraH (ModuleCat.{1} (AstraPower.R N)) f j).map (B.map m)) = 0) (q : ℤ) :
    (32:ℕ) • (astraH (ModuleCat.{1} (AstraPower.R N)) l q).map (B.map m) = 0 := by
  have hm : B.map m ≫ B.map m = (2:ℕ) • B.map m := by
    rw [← Functor.map_comp,hs,Functor.map_nsmul]
  subst l
  exact axisAmp (AstraPower.R N) f g h _ _ hm hz q

end
end AstraOdd
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisTotal
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale Polynomial
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (N : ℕ)


variable {T : Type} [CommRing T] {r : ℕ} {I : Type} [Finite I]
    (O : (sp T).Opens) (d : T) (v : T →+* V Ω r)
    (E : V Ω r ≃+* Polynomial (MvPolynomial I Ω))
    (hE : ∀ w : Ω, E (MvPolynomial.C w) = C (MvPolynomial.C w))
    (c : MvPolynomial I Ω) {n : ℕ} (ho : Odd n)
    (hσ : E (v d) = C c * X^n)
    (hz : ∀ p : PrimeSpectrum (V Ω r), sm v p ∈ O ↔ v d ∉ p.asIdeal)



include hE ho hσ hz in
set_option maxHeartbeats 100000 in
theorem axisTotal (hn : (2:Ω) ≠ 0)
    (e : ((𝟙_ (Sheaf (O : Scheme).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))) ⟶ ((π d O.ι)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _))) (t : ((π d O.ι)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _)) ⟶ ((𝟙_ (Sheaf (O : Scheme).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))))) (m : ((π d O.ι)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _)) ⟶ ((π d O.ι)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _)))
    (he : e ≫ t = (2:ℕ) • 𝟙 _) (hd : e ≫ m = 0)
    (hs : m ≫ m = (2:ℕ) • m) (q : ℤ) :
    (32:ℕ) • (astraH (ModuleCat.{1} (AstraPower.R N)) (aC Ω (Fin r)) q).map (((((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (sm v)^*[(ModuleCat.{1} (AstraPower.R N))]))).map m) = 0 := by
  let f := proj E
  let g := aC Ω I
  have : HasCompactification f := compactPolynomial E
  have : HasCompactification g := compactAff Ω I
  have hfg : f ≫ g = aC Ω (Fin r) := totalProj E hE
  have h : affineFibers f 1 := by
    intro z
    let ψ := ev ((sp (MvPolynomial I Ω)).algClosurePoint z)
    refine ⟨fromAxis E ψ,?_⟩
    have s := axisSquare E ψ
    rw [show sm ψ = _ from sm_ev ((sp (MvPolynomial I Ω)).algClosurePoint z)] at s
    exact s
  refine axisBound N f g _ hfg h (((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))] ⋙ (sm v)^*[(ModuleCat.{1} (AstraPower.R N))])) m hs ?_ q
  intro j z
  let k := geomK z
  let x := (sp (MvPolynomial I Ω)).algClosurePoint z
  let ψ := ev x
  have sq : IsPullback (fromAxis E ψ) (aC k (Fin 1)) f x := by
    have s := axisSquare E ψ
    rw [show sm ψ = x from sm_ev x] at s
    exact s
  refine axisKill N O (sm v) f x _ sq j e t m he hd ?_
  exact axisPoint N O d v E c ho hσ hz ψ hn j

end
end AstraOdd
end



end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAddRank
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT
namespace AstraMod
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k))
  [HasCompactification f] (q : ℤ)
  (U : AZ ⥤ Sheaf X.smallEtaleTopology AZ) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (F : ∀ n, Sheaf X.smallEtaleTopology (A n))


set_option maxHeartbeats 2200000 in
theorem realizeHcAdd (h : Finite (actual k f q F 0)) (h' : Finite (actual k f (q+1) F 0))
    (e : ∀ n, (res n X).obj (F n) ≅ U.obj (C (n+1))) :
    ∃ S : Realizes (actual k f q F),
      ∀ n, Nonempty (S.A.H (n+1) ≃+ actual k f q F n) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let D := (constantSheaf J AZ).asEquivalence
  have : PreservesFiniteColimits ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) := preservesFiniteColimits_of_natIso
    (D.toAdjunction.rightAdjointUniq (constantSheafΓAdj J AZ))
  let u (j : ℤ) (n : ℕ) : actual k f j F n ≃+ (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) j).obj (C (n+1)) :=
    (resHc n k f j (e n)).toLinearEquiv.toAddEquiv
  have a : Finite ((coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q).obj (C 1)) := Finite.of_equiv _ (u q 0).toEquiv
  have b : Finite ((coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) (q+1)).obj (C 1)) := Finite.of_equiv _ (u (q+1) 0).toEquiv
  have := finite_layers (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q) a (e₂ U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q 1)
  have := finite_layers (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) (q+1)) b (e₂ U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) (q+1) 1)
  exact ⟨⟨T (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q),T (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) (q+1)),
    fun m _ => pairs U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q m,fun n => ⟨(u q n).symm.toEquiv⟩⟩,fun n => ⟨(u q n).symm⟩⟩
namespace Family
open scoped Padic TensorProduct
set_option maxHeartbeats 2200000 in
theorem rationalLe (E E' : Family X) (h : Small k f q E) (h' : Small k f q E')
    (t : ℕ) (e : ∀ n, ∃ (α : actual k f q E.F n →+ actual k f q E'.F n)
      (β : actual k f q E'.F n →+ actual k f q E.F n), ∀ x, β (α x) = (2^t:ℕ) • x) :
    rationalDim (realize k f q E h) ≤ rationalDim (realize k f q E' h') := by
  obtain ⟨S,u⟩ := realizeHcAdd k f q E.U E.F h.1 h.2 E.e
  obtain ⟨T,v⟩ := realizeHcAdd k f q E'.U E'.F h'.1 h'.2 E'.e
  unfold rationalDim
  rw [AstraUCT.rational,AstraUCT.rational]
  change rk _ ≤ rk _
  rw [compareRank (realize k f q E h) S (fun _ => ⟨Equiv.refl _⟩),
    compareRank (realize k f q E' h') T (fun _ => ⟨Equiv.refl _⟩)]
  obtain ⟨s⟩ := fromPairs S.seq
  obtain ⟨w⟩ := fromPairs T.seq
  apply rank_le s w t
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨α,β,hα⟩ := e n
    obtain ⟨a⟩ := u n
    obtain ⟨b⟩ := v n
    refine ⟨b.symm.toAddMonoidHom.comp (α.comp a.toAddMonoidHom),
      a.symm.toAddMonoidHom.comp (β.comp b.toAddMonoidHom),?_⟩
    intro x
    change a.symm (β (b (b.symm (α (a x))))) = _
    rw [AddEquiv.apply_symm_apply,hα,map_nsmul,AddEquiv.symm_apply_apply]

end Family
end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSWUQ
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSGWXQ
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSSmallU
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSigned
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

section
variable {Λ : Type 1} [CommRing Λ]
set_option maxHeartbeats 2400000 in
lemma twicePow {M : Type*} [AddCommGroup M] (x : M) (t : ℕ) :
    (2^t:ℕ) • x + (2^t:ℕ) • x = (2^(t+1):ℕ) • x := by
  rw [pow_succ,mul_smul,two_smul,smul_add]
set_option maxHeartbeats 2400000 in
lemma asAdd {X Y : ModuleCat.{1} Λ} (e : X ⟶ Y) (s : Y ⟶ X) (m : ℕ)
    (h : e ≫ s = m • 𝟙 _) :
    ∃ (α : X →+ Y) (β : Y →+ X), ∀ x, β (α x) = m • x := by
  refine ⟨e.hom.toAddMonoidHom,s.hom.toAddMonoidHom,fun x => ?_⟩
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
end
section
variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ)
    (P : (aff k (Fin L ⊕ Fin r)).Opens) (q : ℤ) {U : Scheme}
    (f : U ⟶ (P : Scheme)) [IsFinite f] (g : U ⟶ U) [IsFinite g]
    (hg : g ≫ f = f)

set_option maxHeartbeats 2400000 in
abbrev hcW (n : ℕ) :=
  (P.ι)_!open[A n] ⋙ sing (R n) _ ⋙ H_c(pV k L r ≫ aC k (Fin r))[A n](q+2*(r:ℤ))
omit [IsAlgClosed k] in
set_option maxHeartbeats 2400000 in
lemma hcWAdd (n : ℕ) : (hcW k L r P q n).Additive := by
  unfold hcW compactlySupportedCohomology compactlySupportedGlobalSections sing
  infer_instance

set_option maxHeartbeats 2400000 in
abbrev wSigned : Prop :=
  ∃ t : ℕ, ∀ n : ℕ,
    (2^t:ℕ) • (hcW k L r P q n).map (AstraTracePower.d (R n) f g hg) = 0

set_option maxHeartbeats 2400000 in
theorem signedW_eq (hs : g ≫ g = 𝟙 _)
    (hne : ∀ x : (P : Scheme), Nonempty (Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)))
    (htrans : ∀ (x : (P : Scheme)) (u v : Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)
    (w : SmallW k L r P (cover f) q)
    (v : SmallW k L r P (unit (P : Scheme)) q)
    (hz : wSigned k L r P q f g hg) :
    bW k L r P (cover f) q w = bW k L r P (unit (P : Scheme)) q v := by
  obtain ⟨t,ht⟩ := hz
  apply Nat.le_antisymm
  · apply rationalLe k _ _ _ _ w v (t+1)
    intro n
    let F := hcW k L r P q n
    have : F.Additive := hcWAdd k L r P q n
    obtain ⟨tr,htr,_⟩ := AstraTracePower.tracePair (R n) f g hg hs hne htrans
    have h := ht n
    change (2^t:ℕ) • F.map (𝟙 _ - AstraTracePower.τ (R n) f g hg) = 0 at h
    rw [Functor.map_sub,smul_sub,sub_eq_zero] at h
    apply asAdd ((2^t:ℕ) • F.map tr) (F.map (AstraTracePower.ε (R n) f)) (2^(t+1))
    rw [Preadditive.nsmul_comp, ←Functor.map_comp,htr,Functor.map_add,smul_add,←h,
      F.map_id]
    exact twicePow _ t
  · apply rationalLe k _ _ _ _ v w 1
    intro n
    let F := hcW k L r P q n
    have : F.Additive := hcWAdd k L r P q n
    obtain ⟨tr,_,htr⟩ := AstraTracePower.tracePair (R n) f g hg hs hne htrans
    apply asAdd (F.map (AstraTracePower.ε (R n) f)) (F.map tr) (2^1)
    rw [←Functor.map_comp,htr,Functor.map_nsmul,F.map_id,pow_one]

end

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)





set_option maxHeartbeats 2400000 in
theorem gwxSignedFinite (K : ℕ) (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q)
    (hz : wSigned k L r (W (L,r) a b D hs hb hdeg hD) q (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) :
    ∃ (h : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q)
      (c : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q),
      bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q c = bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q h := by
  obtain ⟨h,c,w,v,hd⟩ := gwxRationalFinite L r a b D hs hb hdeg hD K hK hn hcop q hq
  have he := signedW_eq k L r (W (L,r) a b D hs hb hdeg hD) q (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
    (fun x => inhabited (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) (fun x => transitive (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) w v hz
  rw [he,sub_self,sub_eq_zero] at hd
  exact ⟨h,c,Int.ofNat_inj.mp hd⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPointMap
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (Λ : Type 1) [CommRing Λ]

set_option maxHeartbeats 1050000 in
theorem pointMap {X : Scheme} (f : X ⟶ Spec (.of k)) [HasCompactification f]
    (q : ℤ) (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) (z : M ⟶ M) (n : ℕ)
    (hz : n • (astraH (ModuleCat.{1} Λ) f q).map z = 0) :
    n • H_c(f)[(ModuleCat.{1} Λ)](q).map ((sing Λ X).map z) = 0 := by
  let J := (Spec (.of k)).smallEtaleTopology
  let G := Sheaf.Γ J (ModuleCat.{1} Λ)
  let E := (constantSheaf J (ModuleCat.{1} Λ)).asEquivalence
  have : PreservesFiniteColimits G := preservesFiniteColimits_of_natIso
    (E.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} Λ)))
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  let x := R(f)_![(ModuleCat.{1} Λ)].map ((sing Λ X).map z)
  let e := Functor.isoWhiskerRight (Functor.rightDerivedFunctorIsoMapDerivedCategory G)
    (DerivedCategory.homologyFunctor _ q) ≪≫ (G.mapDerivedCategoryHomologyFunctorIso q).symm
  refine AstraNil.passTorsion e x n ?_
  change n • G.map ((astraH (ModuleCat.{1} Λ) f q).map z) = 0
  rw [← G.map_nsmul,hz,G.map_zero]
set_option maxHeartbeats 1050000 in
theorem pointMapEq {X : Scheme} (f g : X ⟶ Spec (.of k)) [HasCompactification f] [HasCompactification g]
    (he : f = g) (q : ℤ) (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) (z : M ⟶ M) (n : ℕ)
    (hz : n • (astraH (ModuleCat.{1} Λ) f q).map z = 0) :
    n • H_c(g)[(ModuleCat.{1} Λ)](q).map ((sing Λ X).map z) = 0 := by
  subst g
  exact pointMap k Λ f q M z n hz

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSignedSupport
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ)
    (P : (aff k (Fin L ⊕ Fin r)).Opens) (q : ℤ) {U : Scheme}
    (f : U ⟶ (P : Scheme)) [IsFinite f] (g : U ⟶ U) [IsFinite g]
    (hg : g ≫ f = f)




set_option maxHeartbeats 1100000 in
abbrev offBad (S : Set (aff k (Fin L))) (t : ℕ) :=
  ∀ (n : ℕ) (j : ℤ) (y : (aff k (Fin L))), y ∉ closure S →
    (2^t:ℕ) • (((aff k (Fin L))).algClosurePoint y)^*[A n].map ((astraH (A n) (pW k L r) j).map
      ((P.ι)_!open[A n].map (AstraTracePower.d (R n) f g hg))) = 0

set_option maxHeartbeats 1100000 in
theorem wSignedOfSupport (hs : g ≫ g = 𝟙 _) (S : Set (aff k (Fin L))) (d : ℕ)
    (hd : topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure S,isClosed_closure⟩ : TopologicalSpace.Closeds (aff k (Fin L)))).subscheme ≤ (d : WithBot ℕ∞))
    (hq : 2*(d:ℤ) < q) (t : ℕ) (h : offBad k L r P f g hg S t) :
    wSigned k L r P q f g hg := by
  refine ⟨(2*(r:ℤ)-0).toNat*(t+1)+t, ?_⟩
  intro n
  let m := (P.ι)_!open[A n].map (AstraTracePower.d (R n) f g hg)
  have sq : m ≫ m = (2:ℕ) • m := by
    unfold m
    rw [← Functor.map_comp,AstraTracePower.sq (R n) f g hg hs,Functor.map_nsmul]
  have amp := relativeAmp (R n) (pW k L r) r (affineFibersW k L r)
    ((P.ι)_!open[A n].obj ((f)_*[A n].obj (𝟙_ _)))
  refine pointMapEq k (R n) _ _ (affineCartesian k L r).w (q+2*(r:ℤ)) _ m _ ?_
  refine AstraNil.composite (R n) (pW k L r) (aC k (Fin L)) 0 (2*(r:ℤ)) (q+2*(r:ℤ)) _ amp.1 amp.2 m sq t ?_
  intro j _ hj
  have : LocallyOfFiniteType (aC k (Fin L)) := ftC k _
  have : (astraH (A n) (aC k (Fin L)) (q+2*(r:ℤ)-j)).Additive := by unfold astraH; infer_instance
  rw [← Functor.map_nsmul]
  refine mapSupported (R n) (aC k (Fin L)) _ S d hd ?_ _ (by omega)
  intro y hy
  rw [Functor.map_nsmul]
  exact h n j y hy

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSignedGWX
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)





set_option maxHeartbeats 1350000 in
theorem gwxSignedOffBad (hL : 8 ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (q : ℤ) (hq : 2*(L:ℤ) - ((L/2-5 : ℕ) : ℤ) < q)
    (j l : ℕ) (hj : 0 < j) (hl : L = 2*j + l ∧ 0 < l ∧ l ≤ 2)
    (t : ℕ)
    (hz : offBad k L r (W (L,r) a b D hs hb hdeg hD) (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (AstraSquare.bad L j l (a ⟨0,hs⟩) (b ⟨0,hs⟩) hj) t) :
    ∃ (h : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q)
      (c : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q),
      bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q c = bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q h := by
  refine gwxSignedFinite L r a b D hs hb hdeg hD (L/2-2) (by omega) hn hcop q (by omega) ?_
  exact wSignedOfSupport k L r (W (L,r) a b D hs hb hdeg hD) q (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
    _ _ (AstraSquare.badDim L j l (a ⟨0,hs⟩) (b ⟨0,hs⟩) hj) (by omega) t hz

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBadFiber
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ)
    (P : (aff k (Fin L ⊕ Fin r)).Opens) (q : ℤ) {U : Scheme}
    (f : U ⟶ (P : Scheme)) [IsFinite f] (g : U ⟶ U) [IsFinite g]
    (hg : g ≫ f = f)




set_option maxHeartbeats 1100000 in
abbrev fiberKilled (S : Set (aff k (Fin L))) (t : ℕ) :=
  ∀ (n : ℕ) (j : ℤ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : sp Ω ⟶ (aff k (Fin L)))
    (x : sp Ω), y x ∉ closure S →
      (2^t:ℕ) • (astraH (A n) (aC Ω (Fin r)) j).map
        ((fiberW L r y)^*[A n].map ((P.ι)_!open[A n].map (AstraTracePower.d (R n) f g hg))) = 0

omit [IsAlgClosed k] [IsFinite f] [IsFinite g] in
set_option maxHeartbeats 1100000 in
theorem offBadOfFibers (S : Set (aff k (Fin L))) (t : ℕ) (h : fiberKilled k L r P f g hg S t) :
    offBad k L r P f g hg S t := by
  intro n j y hy
  let u := ((aff k (Fin L))).algClosurePoint y
  obtain ⟨e⟩ := fiberNat (R n) (fiberW_square L r u) j
  refine AstraNil.passTorsion e ((P.ι)_!open[A n].map (AstraTracePower.d (R n) f g hg)) _ ?_
  have hu : u (IsLocalRing.closedPoint _) = y := Scheme.algClosurePoint_base _ _ _
  exact h n j _ u (IsLocalRing.closedPoint _) (by rw [hu]; exact hy)

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSignedRanks
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale Polynomial
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite AstraMod AstraMod.Family
open GouGWXOnePointSheafComplex GouGWXOnePointD1FactorAndDescent
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)






set_option maxHeartbeats 1800000 in
theorem signedRanks (hL : 8 ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (hr : (∑ t, (b t).natDegree) ≤ r)
    (ha : a ((⟨0,hs⟩ : Fin s)) ≠ 0) (hdet : ∀ t, t ≠ ((⟨0,hs⟩ : Fin s)) → (a ((⟨0,hs⟩ : Fin s)) * b t - a t * b ((⟨0,hs⟩ : Fin s))) ∣ D)
    (q : ℤ) (hq : 2*(L:ℤ) - ((L/2-5 : ℕ) : ℤ) < q) :
    ∃ (h : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q)
      (c : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q),
      bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q c = bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q h := by
  let j := (L-1)/2
  let l := L-2*j
  have hj : 0 < j := by unfold j;omega
  have hl : L = 2*j + l ∧ 0 < l ∧ l ≤ 2 := by unfold l j;omega
  refine gwxSignedOffBad L r a b D hs hb hdeg hD hL hn hcop q hq j l hj hl 5 ?_
  apply offBadOfFibers
  intro N w Ω _ _ y x hy
  classical
  let Λ := AstraPower.R N
  let A := ModuleCat.{1} Λ
  let m := AstraTracePower.d Λ (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
  rcases fiberOpen (r:=r) a b D hs hb hdeg hD y x with hz|⟨⟨v,hv⟩,hz⟩
  · let B := ((((W (L,r) a b D hs hb hdeg hD)).ι))_!open[A].obj (((π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)))_*[A].obj (𝟙_ _))
    have u : IsZero ((fiberW L r y)^*[A].obj B) := by
      let u := fiberW L r y
      let sq := isPullback_morphismRestrict u (W (L,r) a b D hs hb hdeg hD)
      have := Etale.isIso_openImmersionLowerShriekBaseChangeMap A sq
      let t := (asIso (Etale.openImmersionLowerShriekBaseChangeMap A sq.toCommSq)).app (((π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)))_*[A].obj (𝟙_ _))
      refine IsZero.of_iso (((u ⁻¹ᵁ (W (L,r) a b D hs hb hdeg hD)).ι)_!open[A].map_isZero ?_) t.symm
      apply isZero_of_forall_isZero_upperStar_algClosurePoint Λ
      exact fun z => (hz z.val z.property).elim
    have : (astraH A (aC Ω (Fin r)) w).Additive := by unfold astraH;infer_instance
    exact ((astraH A (aC Ω (Fin r)) w).map_isZero u).eq_of_src _ _
  obtain ⟨n,ho,i,E,c,b₀,h,hh,hE,hδ⟩ := axisOff a b D hs hb hdeg hD y x hj hl.2.1 hl.1 hy hr ha (hcop ((⟨0,hs⟩ : Fin s))) hdet v hv
  let E' := E.trans (normAxis MvPolynomial.C b₀ h hh)
  have ec : ∀ z : Ω, E' (MvPolynomial.C z) = C (MvPolynomial.C z) := by
    intro z
    unfold E'
    rw [RingEquiv.trans_apply,hE,normAxis_C]
  have δ : E' (fw y r (disc L r a b)) = C c * X^n := by
    unfold E'
    rw [RingEquiv.trans_apply,fwD,hδ,axisMonomial]
  obtain ⟨tr,_,he⟩ := AstraTracePower.tracePair Λ (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
    (fun _ => AstraK2.inhabited (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) (fun _ => transitive (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _)
  have hd : AstraTracePower.ε Λ (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) ≫ m = 0 :=
    ε_comp_sub_involution_eq_zero (Λ := Λ) (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
  have hn' : (2:Ω) ≠ 0 := by
    simpa only [map_ofNat] using (gouGuard_GWXHigh_map_ne_zero (AstraSquare.emb L y)).mpr hn
  exact axisTotal N (W (L,r) a b D hs hb hdeg hD) (disc L r a b) (fw y r) E' ec c ho δ hz hn' _ tr m he hd
    (AstraTracePower.sq Λ (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) w

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXHigh
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section




open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

















set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
theorem highActual (ho : Odd (Fintype.card k)) (hL : 8 ≤ L)
    (ha : ∀ t, a t ≠ 0)
    (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (hdet : ∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D)
    (hr : (∑ t, (b t).natDegree) = r) :
    ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), ((2*(L:ℤ)-((L/2-5:ℕ):ℤ))) < i →
    ∃ (h : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i) (z : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i),
      bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i z = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i h := by
  intro i _ hi
  have hn : (2:k) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd_card ho)
  have hn' : (2:((AlgebraicClosure k))) ≠ 0 := by simpa only [map_ofNat,map_zero] using (((algebraMap k ((AlgebraicClosure k))))).injective.ne hn
  refine signedRanks L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i))
    (overDegrees L a b hd) (Polynomial.map_ne_zero hD) hL hn' ?_ ?_
      (Polynomial.map_ne_zero (ha _)) ?_ i hi
  · exact fun t => (hcop t).map (Polynomial.mapRingHom ((algebraMap k ((AlgebraicClosure k)))))
  · simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using hr.le
  · intro t ht
    have eq := congrArg (Polynomial.map ((algebraMap k ((AlgebraicClosure k))))) (hdet t ht)
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul] at eq
    exact dvd_of_eq eq

end Input
end
end AstraG12

end
end
