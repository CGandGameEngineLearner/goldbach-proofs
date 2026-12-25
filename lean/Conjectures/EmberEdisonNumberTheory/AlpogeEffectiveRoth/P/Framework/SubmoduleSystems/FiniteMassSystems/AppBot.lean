module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M N : SubmoduleSystem.{u} R} {ι : Type} [hι : Fintype ι]

structure SubBotInfAppData (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.comap t ∈ C ι

theorem botInfGt (𝒰 : Set (M.Sub Unit)) : SubBotInfAppData fun ι _ => {A | GeneratedBy 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace SubBotInfAppData
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem ringHomIffBind (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : SubBotInfAppData C)
include h

theorem rangeGt : SubmoduleBotMemInfMemBotMemData R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (ringHomIffBind ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (ringHomIffBind (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (ringHomIffBind (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (ringHomIffBind (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  aMemComap := fun t A ⟨a, ha⟩ => (ringHomIffBind (Sub.comap t ⟨A, a⟩)).2 (h.comap t ha)

def linearIndependentEqInl : SubmoduleSystem.{u} R :=
  SubmoduleSystem.subringLinearMap M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.rangeGt

def mvPolynomialIdentity_12 : h.linearIndependentEqInl.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl

theorem rangeIdentity_16 : Set.range (h.mvPolynomialIdentity_12.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (ringHomIffBind A).2 hA⟩, rfl⟩⟩

theorem aMembership_15 {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : GeneratedBy 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.linearIndependentEqInl where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (ringHomIffBind _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.appIdentity_3 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.appIdentity A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.appEqTop (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.appEqBot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)
end SubBotInfAppData

theorem Hom.appGt_2 (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    SubBotInfAppData fun ι _ => {B | ∃ A, GeneratedBy 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, .bot ι, φ.appEqBot⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.appIdentity A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.appIdentity_3 A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.app_map t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.app_comap t A⟩

theorem Hom.powIdentity_17 (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : GeneratedBy 𝒰 ι B) :
    ∃ A, GeneratedBy 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.appGt_2 𝒱).aMembership_15 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem submoduleSystemGt_3 (h : SubmoduleSystem.SubBotInfAppData C) : SubmoduleSystem.SubBotInfAppData fun ι _ => RealValuedLattice.isAlgClosedIsLocalRing (L := M.Sub ι) (C ι) where
  bot ι _ := RealValuedLattice.sInclusion_2 _ (h.bot ι)
  inf a b := RealValuedLattice.infClosedInProof (fun _ a _ b => h.inf a b) a b
  sup a b := RealValuedLattice.supClosedInProof (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (subBound_7 t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.comap t, h.comap t hB, (comapSubmoduleBound t A B).trans_lt d⟩

theorem relGt (h : SubmoduleSystem.SubBotInfAppData C) :
    SubmoduleSystemRelSubRelMapData_2 h.linearIndependentEqInl fun A B => M.rel (h.mvPolynomialIdentity_12.app _ A) (h.mvPolynomialIdentity_12.app _ B) where
  relEqZero l := M.rel_eq_zero_of_le (h.mvPolynomialIdentity_12.mono l)
  hRelIdentity A B := by rw [h.mvPolynomialIdentity_12.appIdentity, M.rel_inf]
  rel_add l l' := M.rel_add (h.mvPolynomialIdentity_12.mono l) (h.mvPolynomialIdentity_12.mono l')
  rel_map t A B := by rw [h.mvPolynomialIdentity_12.appIdentity_3, h.mvPolynomialIdentity_12.app_map, h.mvPolynomialIdentity_12.app_comap, M.rel_map]

theorem bMembership_5 {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ RealValuedLattice.isAlgClosedIsLocalRing s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [relEqENNReal_2, relEqENNReal_2, ← ENNReal.ofReal_add (RealValuedLattice.relNonneg ..) (RealValuedLattice.relNonneg ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [RealValuedLattice.supCommInfCommEq, RealValuedLattice.relIdentity_2]

theorem subRel (h : SubmoduleSystem.SubBotInfAppData C) (hc : ∀ ι [Fintype ι], RealValuedLattice.isAlgClosedIsLocalRing (L := M.Sub ι) (C ι) ⊆ C ι) : StrictSubRelRelMapData_2
    (MeasuredSubmoduleSystem.subringLinearMap h.linearIndependentEqInl (fun A B => M.rel (h.mvPolynomialIdentity_12.app _ A) (h.mvPolynomialIdentity_12.app _ B)) (relGt h)) where
  strict e := M.strict e
  complete := MeasuredSubmoduleSystem.cauchySeqTendstoConstNhds fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.existsLimSig (fun n => h.mvPolynomialIdentity_12.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.rangeIdentity_16.ge (hc ι (bMembership_5 (fun n => h.rangeIdentity_16.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
