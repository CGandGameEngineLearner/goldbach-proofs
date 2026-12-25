module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.Const

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.BiInfCongrLeRecTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem univIdentity_7 {N : I → FiniteMassSubmoduleSystem.{0} K} {Ω : FiniteMassSubmoduleSystem.{0} K} (U : LieFinrankCondition 𝒰 N Ω) (h : ∀ i, (N i).mass = 1) {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.limIdentity_8 h
  rw [← cls, ← cls]
  exact V.clsIdentity e

structure UltrafilterActAppClsData (𝒰 : Ultrafilter I) (O : I → FamIsClosedIInterData K G) (P : FamIsClosedIInterData K G) extends LieFinrankCondition 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem existsOfForallSubgroup (𝒰 : Ultrafilter I) (O : I → FamIsClosedIInterData K G) : ∃ P, Nonempty (UltrafilterActAppClsData 𝒰 O P) := by
  have one : ∀ i, (O i).M.mass = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := existsSubGtCls 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.subEqApp one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.eNNRealLeMetric one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩

theorem appEqRel {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩

namespace UltrafilterActAppClsData
variable {O : I → FamIsClosedIInterData K G} {P : FamIsClosedIInterData K G} (U : UltrafilterActAppClsData 𝒰 O P)

theorem clsIdentity {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := univIdentity_7 U.toLieFinrankCondition (fun i => (O i).one) e

theorem appIdentity_43 {Q : FamIsClosedIInterData K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := appEqRel (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]

theorem valuationPrimesEqLim_2 {Q : FamIsClosedIInterData K G} {s : Set I} (hs : s ∈ 𝒰) (d : ∀ i ∈ s, ZModSubAppLeComapData Q.a (O i).a) :
    ∃ D : ZModSubAppLeComapData Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (d i hi).linearMapIff x) →
      valuationPrimes 𝒰 y ∧ D.linearMapIff x = U.lim y := by
  obtain ⟨D, grImpl, linearMapIff⟩ := U.toLieFinrankCondition.clsIdentity_2 (fun i => (O i).one) s hs fun i hi => (d i hi).toLaxHom
  exact ⟨⟨D, fun g ι _ => U.appIdentity_43 (fun i hi => (d i hi).app ι) (D.app ι) (grImpl ι) g
    fun i hi => (d i hi).zMod_5 g ι⟩, linearMapIff⟩
end UltrafilterActAppClsData

theorem appSub_4 {M Ω : FiniteMassSubmoduleSystem.{0} K} {N : I → FiniteMassSubmoduleSystem.{0} K} (U : LieFinrankCondition 𝒰 N Ω) (h : ∀ i, (N i).mass = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toSubmoduleSystem.Hom (N i).toSubmoduleSystem)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N i) ((φ i hi).app ι S) = FiniteMassSubmoduleSystem.rank S) :
    ∃ (Φ : M.toSubmoduleSystem.Hom Ω.toSubmoduleSystem) (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := Ω) (Φ.app ι S) = FiniteMassSubmoduleSystem.rank S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = FiniteMassSubmoduleSystem.mapFiltration (φ i hi) (hφ i hi Unit) x) →
        valuationPrimes 𝒰 y ∧ FiniteMassSubmoduleSystem.mapFiltration Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.toRingHomEqAlgebraMap h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have valuationPrimesMulVecLin : valuationPrimes 𝒰 y := L2Filtration.FilterDistCondition.boxLimIdentity (μ := x.rankMeasure) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, FiniteMassSubmoduleSystem.coneIdentity_3])
  refine ⟨valuationPrimesMulVecLin, L2Filtration.ext (funext fun t => ?_)⟩
  rw [U.stepEqIio y valuationPrimesMulVecLin, L2Filtration.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl

theorem UltrafilterActAppClsData.subEqLim {O : I → FamIsClosedIInterData K G} {P Q : FamIsClosedIInterData K G} (U : UltrafilterActAppClsData 𝒰 O P) {s : Set I} (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, SubAppZModLeComapData Q.a (O i).a) : ∃ J : SubAppZModLeComapData Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).linearMapIff x) →
        valuationPrimes 𝒰 y ∧ J.linearMapIff x = U.lim y := by
  obtain ⟨Φ, logLeNatAbs, app, linearMapIff⟩ := appSub_4 U.toLieFinrankCondition (fun i => (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).logLeNatAbs
  exact ⟨⟨Φ, logLeNatAbs, fun g ι _ => U.appIdentity_43 (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).zMod_5 g ι⟩, app, linearMapIff⟩

theorem isCoprimeIdentity {O P : FamIsClosedIInterData K G} (U : UltrafilterActAppClsData 𝒰 (fun _ => O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : SubAppZModLeComapData O.a (P.a.comp ρ), ∀ x, valuationPrimes 𝒰 (N := fun _ => O.M) (fun n => O.a.smul (c n) x) ∧
      j.linearMapIff x = U.lim fun n => O.a.smul (c n) x := by
  obtain ⟨Φ, logLeNatAbs, app, linearMapIff⟩ := appSub_4 U.toLieFinrankCondition (fun _ => O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.rank_hom_app (c n)
  refine ⟨⟨Φ, logLeNatAbs, fun g ι _ A => ?_⟩, fun x => linearMapIff x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.clsIdentity ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]

end ArithmeticProofFramework.ResidueGeometry.BiInfCongrLeRecTheory
