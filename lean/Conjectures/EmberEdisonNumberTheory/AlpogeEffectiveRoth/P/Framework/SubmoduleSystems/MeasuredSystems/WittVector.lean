module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.Congr

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u
open SubmoduleSystem

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def tendstoGt (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendstoTendstoGt (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (tendstoGt 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem tendstoGtEqC (c : ℝ≥0∞) : tendstoGt 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendstoTendstoGt 𝒰 _) tendsto_const_nhds

theorem tendstoGtIdentity_3 (a b : I → ℝ≥0∞) : tendstoGt 𝒰 (fun i => a i + b i) = tendstoGt 𝒰 a + tendstoGt 𝒰 b :=
  tendsto_nhds_unique (tendstoTendstoGt 𝒰 _) ((tendstoTendstoGt 𝒰 a).add (tendstoTendstoGt 𝒰 b))

variable (M : I → MeasuredSubmoduleSystem.{u} R)

def tendstoGtRel_15 {ι : Type} [Fintype ι] (X Y : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι) : ℝ≥0∞ :=
  tendstoGt 𝒰 fun i => (M i).rel (subInProof_52 X i) (subInProof_52 Y i)

theorem tendstoGtIdentity_2 (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) :
    tendstoGtRel_15 𝒰 M (productSubmodulesSub S) (productSubmodulesSub T) = tendstoGt 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [tendstoGtRel_15, sIdentity_10, sIdentity_10]

theorem submoduleSystemGtRel : SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem) (tendstoGtRel_15 𝒰 M) where
  relEqZero {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := bijectiveSub.2 X
    obtain ⟨T, rfl⟩ := bijectiveSub.2 Y
    simp only [tendstoGtIdentity_2, fun i => (M i).rel_eq_zero_of_le (iffSubIffSub.1 h i), tendstoGtEqC]
  hRelIdentity X Y := by
    obtain ⟨S, rfl⟩ := bijectiveSub.2 X
    obtain ⟨T, rfl⟩ := bijectiveSub.2 Y
    simp only [← mapInfSubEq, tendstoGtIdentity_2, Pi.inf_apply, MeasuredSubmoduleSystem.rel_inf]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := bijectiveSub.2 X
    obtain ⟨T, rfl⟩ := bijectiveSub.2 Y
    obtain ⟨U, rfl⟩ := bijectiveSub.2 Z
    simp only [tendstoGtIdentity_2, fun i => (M i).rel_add (iffSubIffSub.1 h i) (iffSubIffSub.1 h' i), tendstoGtIdentity_3]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := bijectiveSub.2 X
    obtain ⟨T, rfl⟩ := bijectiveSub.2 Y
    simp only [← subTheoreGt, ← comapSubmoduleIdentity_9, ← mapSupSubEq, tendstoGtIdentity_2, Pi.sup_apply, MeasuredSubmoduleSystem.rel_map]

def ultra : MeasuredSubmoduleSystem.{u} R := .subringLinearMap _ (tendstoGtRel_15 𝒰 M) (submoduleSystemGtRel 𝒰 M)
end Ultra

section Closure
variable {M : SubmoduleSystem.{u} R} {Q : MeasuredSubmoduleSystem.{u} R} (φ : M.Hom Q.toSubmoduleSystem)

theorem relGt_9 : SubmoduleSystemRelSubRelMapData_2 M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  relEqZero h := Q.rel_eq_zero_of_le (φ.mono h)
  hRelIdentity A B := by rw [φ.appIdentity, Q.rel_inf]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.appIdentity_3, φ.app_map, φ.app_comap, Q.rel_map]

def StepIciData (X : Q.toSubmoduleSystem.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def submoduleInProof_416 (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], StepIciData φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem submoduleIff_59 [i : Fintype ι] {X : Q.toSubmoduleSystem.Sub ι} : X.1 ∈ submoduleInProof_416 φ ι ↔ StepIciData φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem appInProof_4 (A : M.Sub ι) : StepIciData φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem submoduleInProof_428 : SubmoduleBotMemInfMemBotMemData R Q.W (submoduleInProof_416 φ) where
  bot_mem ι _ := (submoduleIff_59 (X := ⊥)).2 (by simpa using appInProof_4 φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (submoduleIff_59 (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendstoGt_2 hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (submoduleIff_59 (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendstoGt_11 hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (submoduleIff_59 (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.app_map] using tendstoGt_4 t hA⟩
  aMemComap t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (submoduleIff_59 (X := Sub.comap t ⟨_, hX⟩)).2
      ⟨fun n => (A n).comap t, by simpa only [φ.app_comap] using tendstoGtComapSubmodule t hA⟩

def submoduleSystem_18 : SubmoduleSystem.{u} R := .subringLinearMap Q.W (submoduleInProof_416 φ) (submoduleInProof_428 φ)

def submoduleSystem_15 : (submoduleSystem_18 φ).Hom Q.toSubmoduleSystem where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl

def submoduleSystem_17 : M.Hom (submoduleSystem_18 φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, submoduleIff_59.2 (appInProof_4 φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.appIdentity_3 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.appIdentity A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.appEqTop (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.appEqBot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)

def submoduleSystemRelGt : MeasuredSubmoduleSystem.{u} R := .subringLinearMap (submoduleSystem_18 φ) _ (relGt_9 (submoduleSystem_15 φ))

theorem genEqAeval (X : (submoduleSystemRelGt φ).toSubmoduleSystem.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((submoduleSystem_15 φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (submoduleIff_59 (X := (submoduleSystem_15 φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem cauchySeqInProof_2 {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem eNNRealInvPos (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (submoduleSystemRelGt φ).IsComplete :=
  cauchySeqTendstoConstNhds fun ι _ X hX => by
    choose A hA using fun n : ℕ => genEqAeval φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have isOpenMemTarget : Tendsto (fun n => (φ.app ι (A n), (submoduleSystem_15 φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (submoduleSystem_15 φ).app ι (X n) := cauchySeqIffRel.2 (cauchySeqIffRel.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (cauchySeqInProof_2 hX' isOpenMemTarget)
    exact ⟨⟨Y.1, submoduleIff_59.2 ⟨A, hY⟩⟩, filterIff.2 (filterIff.1 (hY.congr_uniformity isOpenMemTarget) :)⟩
end Closure

def wittVector_3 (𝒰 : Ultrafilter ℕ) (M : MeasuredSubmoduleSystem.{u} R) : M.toSubmoduleSystem.Hom (ultra 𝒰 fun _ => M).toSubmoduleSystem :=
  Hom.productSubmodules_2 fun _ => Hom.idImpl M.toSubmoduleSystem

theorem ultraEqRel (𝒰 : Ultrafilter ℕ) (M : MeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub ι) :
    (ultra 𝒰 fun _ => M).rel ((wittVector_3 𝒰 M).app ι A) ((wittVector_3 𝒰 M).app ι B) = M.rel A B :=
  (tendstoGtIdentity_2 𝒰 (fun _ => M) _ _).trans (tendstoGtEqC 𝒰 _)

theorem tendstoInProof_9 {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : MeasuredSubmoduleSystem.{u} R}
    {A : ℕ → M.toSubmoduleSystem.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (ultra 𝒰 fun _ => M).toSubmoduleSystem.Sub ι) (fun n => (wittVector_3 𝒰 M).app ι (A n)) atTop
      (𝓝 (productSubmodulesSub A)) := by
  refine filterIff.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (tendstoGtIdentity_2 𝒰 (fun _ => M) _ _) (tendstoGtIdentity_2 𝒰 (fun _ => M) _ _)).trans
    (tendstoGtIdentity_3 𝒰 _ _).symm).trans_le (le_of_tendsto (tendstoTendstoGt 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem algebraicIndependentLeCard (M : MeasuredSubmoduleSystem.{u} R) : ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := wittVector_3 (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := surjectiveEqRel (submoduleSystemRelGt δ) <| eNNRealInvPos δ fun ι _ A hA =>
    ⟨_, tendstoInProof_9 Nat.hyperfilter_le_atTop (by simpa only [cauchySeqIffRel, δ, ultraEqRel] using hA)⟩
  refine ⟨N, φ.comp (submoduleSystem_17 δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (ultraEqRel _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := genEqAeval δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end ArithmeticProofFramework.RelAddEdistTheory
