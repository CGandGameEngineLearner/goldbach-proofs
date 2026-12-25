module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.ToFunMapAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def InrInlCondition_6 (M : SubmoduleSystem.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem iffEnd {f : M.W →ₗ[R] M.W} : M.InrInlCondition_6 f ↔ ∃ Γ, CompLeftFromRowsTheory.InrInlCondition_4 Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem InrInlCondition_6.mul {f g : Module.End R M.W} (hf : M.InrInlCondition_6 f) (hg : M.InrInlCondition_6 g) : M.InrInlCondition_6 (f * g) := by
  obtain ⟨Γ, hΓ⟩ := iffEnd.1 hf
  obtain ⟨Δ, hΔ⟩ := iffEnd.1 hg
  exact iffEnd.2 ⟨_, hΓ.mul hΔ⟩
theorem InrInlCondition_6.add {f g : Module.End R M.W} (hf : M.InrInlCondition_6 f) (hg : M.InrInlCondition_6 g) : M.InrInlCondition_6 (f + g) := by
  obtain ⟨Γ, hΓ⟩ := iffEnd.1 hf
  obtain ⟨Δ, hΔ⟩ := iffEnd.1 hg
  exact iffEnd.2 ⟨_, hΓ.add hΔ⟩
theorem algebraMapEnd_2 (r : R) : M.InrInlCondition_6 (algebraMap R (Module.End R M.W) r) :=
  iffEnd.2 ⟨_, CompLeftFromRowsTheory.algebraMapEnd r⟩
def subalgebraEnd (M : SubmoduleSystem.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.InrInlCondition_6 f}
  mul_mem' := InrInlCondition_6.mul
  add_mem' := InrInlCondition_6.add
  algebraMap_mem' := algebraMapEnd_2
theorem linearMapMembership (f : M.subalgebraEnd) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := iffEnd.1 f.2
  exact CompLeftFromRowsTheory.submoduleSubEq hΓ.inrIff_7 A ▸ Subtype.prop _
def Sub.subInProof_3 (f : M.subalgebraEnd) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), linearMapMembership f A⟩
theorem comapMembership_4 (f : M.subalgebraEnd) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := iffEnd.1 f.2
  exact CompLeftFromRowsTheory.comapIdentity_12 hΓ.inrIff_7 A ▸ Subtype.prop _
def Sub.subInProof_18 (f : M.subalgebraEnd) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), comapMembership_4 f A⟩
theorem Sub.iffIffSub {f : M.subalgebraEnd} {A : M.Sub ι} {y} :
    y ∈ (A.subInProof_3 f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.iffIffSub_2 {f : M.subalgebraEnd} {A : M.Sub ι} {x} :
    x ∈ (A.subInProof_18 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.galoisConnectionSub (f : M.subalgebraEnd) : GaloisConnection (Sub.subInProof_3 (ι := ι) f) (Sub.subInProof_18 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.mulIdentity_15 (f g : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 (f * g) = (A.subInProof_3 g).subInProof_3 f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.aIdentity_4 (A : M.Sub ι) : A.subInProof_3 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.botIdentity (A : M.Sub ι) : A.subInProof_3 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.addBound_11 (f g : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 (f + g) ≤ A.subInProof_3 f ⊔ A.subInProof_3 g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.subtypeSubmoduleEq (f : M.subalgebraEnd) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).subInProof_3 f = (A.subInProof_3 f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← CompLeftFromRowsTheory.arithmeticActionEqCompLeft, Submodule.map_comp]
theorem Sub.subMatrixEq_4 (f : M.subalgebraEnd) (U : M.Sub Unit) : (U.pow ι).subInProof_3 f = (U.subInProof_3 f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.aevalMemSubmodule_3.2 fun i => ⟨_, Sub.aevalMemSubmodule_3.1 hx i, rfl⟩
  · choose x hx e using Sub.aevalMemSubmodule_3.1 hy
    exact ⟨fun i => x i (), Sub.aevalMemSubmodule_3.2 hx, funext fun i => congrFun (e i) ()⟩
def linearMapProj (t : Matrix κ ι M.subalgebraEnd) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem sumIdentity_15 (t : Matrix κ ι M.subalgebraEnd) (x : ι → M.W) (k : κ) : linearMapProj t x k = ∑ i, (t k i).1 (x i) := by
  simp [linearMapProj]
theorem inrIff_3 (t : Matrix κ ι M.subalgebraEnd) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = linearMapProj t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => iffEnd.1 (t k i).2
  refine ⟨_, (CompLeftFromRowsTheory.subInProof_115 Γ).2, fun x => (CompLeftFromRowsTheory.inrIff_8 hΓ x).trans ?_⟩
  simp only [funext_iff, sumIdentity_15]
theorem memInrIffMem (t : Matrix κ ι M.subalgebraEnd) (A : M.Sub ι) : A.1.map (linearMapProj t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := inrIff_3 t
  exact CompLeftFromRowsTheory.submoduleSubEq (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem comapMembership_2 (t : Matrix κ ι M.subalgebraEnd) (B : M.Sub κ) : B.1.comap (linearMapProj t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := inrIff_3 t
  exact CompLeftFromRowsTheory.comapIdentity_12 (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.subInProof_34 (t : Matrix κ ι M.subalgebraEnd) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (linearMapProj t), memInrIffMem t A⟩
def Sub.subInProof_53 (t : Matrix κ ι M.subalgebraEnd) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (linearMapProj t), comapMembership_2 t B⟩
def evalDistinctEqComapSubmodule (f : M.subalgebraEnd) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem comapSubmoduleIffInr {f : M.subalgebraEnd} {x} : x ∈ (evalDistinctEqComapSubmodule f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem mulEqSub {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.subalgebraEnd, e * e = e ∧ Sub.subInProof_3 e ⊤ = A ∧ Sub.subInProof_3 (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := CompLeftFromRowsTheory.recDistinct h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, iffEnd.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem linearMapCongrFunEq {e : M.subalgebraEnd} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem eIdentity_7 {e e' : M.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e')
    (h₁ : Sub.subInProof_3 e (⊤ : M.Sub Unit) = Sub.subInProof_3 e' ⊤)
    (h₂ : Sub.subInProof_3 (1 - e) (⊤ : M.Sub Unit) = Sub.subInProof_3 (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.iffIffSub.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.iffIffSub.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, linearMapCongrFunEq heImpl]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, linearMapCongrFunEq heImpl, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem subIff_10 {e : M.subalgebraEnd} (he : e * e = e) (S : M.Sub ι) :
    S.subInProof_3 e ≤ S ↔ S = S ⊓ Sub.subInProof_3 e ⊤ ⊔ S ⊓ Sub.subInProof_3 (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [linearMapCongrFunEq he]) hy
private theorem Sub.leAntisymmSubEq (f : M.subalgebraEndˣ) (A : M.Sub ι) : A.subInProof_3 f.1 = A.subInProof_18 f⁻¹.1 := by
  refine le_antisymm ((Sub.galoisConnectionSub _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.mulIdentity_15, Units.inv_mul, Sub.aIdentity_4]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.comapSubmoduleIdentity_91 (f : M.subalgebraEnd) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.comap t).subInProof_18 f = (B.subInProof_18 f).comap t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, CompLeftFromRowsTheory.arithmeticActionEqCompLeft, Submodule.comap_comp]
theorem appIdentity_12 (f : M.subalgebraEndˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.subInProof_3 f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.subInProof_3 f.1, fun _ _ => (Sub.galoisConnectionSub _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.galoisConnectionSub _).l_bot⟩, fun t A => Sub.subtypeSubmoduleEq _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.leAntisymmSubEq]
    exact (Sub.galoisConnectionSub _).u_inf
  · exact (Sub.leAntisymmSubEq f ⊤).trans (Sub.galoisConnectionSub _).u_top
  · change (B.comap t).subInProof_3 f.1 = (B.subInProof_3 f.1).comap t
    simp only [Sub.leAntisymmSubEq, Sub.comapSubmoduleIdentity_91]
private theorem subalgebraEndSub (f : M.subalgebraEnd) : CompLeftFromRowsTheory.InrInlCondition_4 (evalDistinctEqComapSubmodule f) f.1 := fun _ => comapSubmoduleIffInr
private theorem subtypeInrIffEq (f : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 f = CompLeftFromRowsTheory.subInProof_128 (CompLeftFromRowsTheory.subInProof_119 ι (evalDistinctEqComapSubmodule f)) A :=
  Subtype.ext (CompLeftFromRowsTheory.submoduleSubEq (subalgebraEndSub f).inrIff_7 A).symm
private theorem subtypeComapIdentityEq (f : M.subalgebraEnd) (A : M.Sub ι) :
    A.subInProof_18 f = CompLeftFromRowsTheory.subInProof_126 (CompLeftFromRowsTheory.subInProof_119 ι (evalDistinctEqComapSubmodule f)) A :=
  Subtype.ext (CompLeftFromRowsTheory.comapIdentity_12 (subalgebraEndSub f).inrIff_7 A).symm
theorem Hom.appIdentity_29 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) : ∃ ψ : M.subalgebraEnd →ₐ[R] N.subalgebraEnd,
    (∀ f, φ.app _ (evalDistinctEqComapSubmodule f) = evalDistinctEqComapSubmodule (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.subInProof_3 f) = (φ.app ι A).subInProof_3 (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.subInProof_18 f) = (φ.app ι A).subInProof_18 (ψ f) := by
  choose g hg using fun f : M.subalgebraEnd => (subalgebraEndSub f).eNNRealIdentity φ
  let ψ : M.subalgebraEnd → N.subalgebraEnd := fun f => ⟨g f, iffEnd.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.subalgebraEnd} {f' : N.subalgebraEnd} {Γ}, CompLeftFromRowsTheory.InrInlCondition_4 Γ f.1 → CompLeftFromRowsTheory.InrInlCondition_4 (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).heightEqFinrank_4 ((subalgebraEndSub _).subEq hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (CompLeftFromRowsTheory.algebraMapEnd r) (CompLeftFromRowsTheory.appIdentity_39 φ r ▸ CompLeftFromRowsTheory.algebraMapEnd r)
  have hAppEqSubEq : ∀ f, φ.app _ (evalDistinctEqComapSubmodule f) = evalDistinctEqComapSubmodule (ψ f) := fun f => (hg f).subEq (subalgebraEndSub (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((subalgebraEndSub f).mul (subalgebraEndSub f'))
              (CompLeftFromRowsTheory.appIdentity_38 φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((subalgebraEndSub f).add (subalgebraEndSub f'))
              (CompLeftFromRowsTheory.appIdentity_37 φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, hAppEqSubEq, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [subtypeInrIffEq, subtypeInrIffEq, CompLeftFromRowsTheory.appIdentity_36, CompLeftFromRowsTheory.appIdentity_27, hAppEqSubEq]
    rfl
  · rw [subtypeComapIdentityEq, subtypeComapIdentityEq, CompLeftFromRowsTheory.appIdentity_32, CompLeftFromRowsTheory.appIdentity_27, hAppEqSubEq]
    rfl
end SubmoduleSystem

end ArithmeticProofFramework
