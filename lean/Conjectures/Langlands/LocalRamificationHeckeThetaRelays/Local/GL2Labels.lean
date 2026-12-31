import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeClassification
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.PrincipalLevel
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Factors

namespace LanglandsBCKit.LocalInterfaces

/-! The full smooth dual through Hecke labels. Vanishing of upper
unipotent coinvariants is detected by the Haar projections on compact
balls, via finite linear combinations of the defining relations. -/

noncomputable section
namespace LanglandsBCLocal.GL2
open Representation ValuativeRel Coset Coset.Hecke

section
variable (F : Type*) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]

def ball (r : ValueGroupWithZero F) : OpenSubgroup (Multiplicative F) where
  carrier := {x | valuation F x.toAdd ≤ max 1 r}
  one_mem' := by simp
  mul_mem' {x y} hx hy := ((valuation F).map_add x.toAdd y.toAdd).trans (max_le hx hy)
  inv_mem' {x} hx := by
    change valuation F (-x.toAdd) ≤ _
    rw [Valuation.map_neg]
    exact hx
  isOpen' := by
    have ho : IsOpen {x : F | valuation F x ≤ max 1 r} := by
      refine isOpen_iff_mem_nhds.mpr fun x hx => IsValuativeTopology.mem_nhds_iff.mpr ⟨1,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact ((valuation F).map_add x y).trans (max_le hx
        ((show valuation F y < 1 from hy).le.trans (le_max_left _ _)))
    exact ho.preimage continuous_toAdd

theorem compactBall (r : ValueGroupWithZero F) : IsCompact (ball F r : Set (Multiplicative F)) := by
  have h := (IsNonarchimedeanLocalField.isCompact_closedBall F (max 1 r)).image continuous_ofAdd
  exact h.of_isClosed_subset (ball F r).isClosed (fun x hx => ⟨x.toAdd,hx,rfl⟩)

theorem continuousUpper : Continuous (upper F) := by
  have h : Continuous (Units.val ∘ upper F) := by
    change Continuous (fun t : Multiplicative F => (Matrix.SpecialLinearGroup.transvection
      (show (0 : Fin 2) ≠ 1 by decide) t.toAdd).val)
    simp only [Matrix.SpecialLinearGroup.transvection_coe]
    refine continuous_const.add (continuous_matrix fun i j => ?_)
    simp only [Matrix.single_apply]
    split
    · exact continuous_toAdd
    · exact continuous_const
  rw [Units.continuous_iff]
  exact ⟨h,by simpa only [Function.comp_def,map_inv] using h.comp continuous_inv⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Multiplicative F) V} (s : Smooth ρ)

def ballMean (r : ValueGroupWithZero F) : Module.End ℂ V :=
  Compact.project s (ball F r).toSubgroup (compactBall F r)

theorem ballTranslate (r : ValueGroupWithZero F) (t : Multiplicative F) (ht : t ∈ ball F r) (v : V) :
    ballMean F s r (ρ t v) = ballMean F s r v := by
  let a : ρ.IntertwiningMap ρ := ⟨ρ t,fun g => by
    change ρ t * ρ g = ρ g * ρ t
    rw [← map_mul,← map_mul,mul_comm]⟩
  exact (Compact.projectNatural s (K := (ball F r).toSubgroup) (compactBall F r) s a v).symm.trans
    (Compact.projectFixed s (K := (ball F r).toSubgroup) (compactBall F r) v t ht)

theorem ballCriterion (v : V) :
    Coinvariants.mk ρ v = 0 ↔ ∃ r, ballMean F s r v = 0 := by
  constructor
  · intro h
    rw [Coinvariants.mk_eq_zero] at h
    have he : ∀ᶠ r in Filter.atTop, ballMean F s r v = 0 := by
      induction h using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨t,w⟩,rfl⟩ := hx
        filter_upwards [Filter.eventually_ge_atTop (valuation F t.toAdd)] with r hr
        change ballMean F s r (ρ t w - w) = 0
        rw [map_sub,ballTranslate F s r t (hr.trans (le_max_right 1 r)),sub_self]
      | zero => exact Filter.Eventually.of_forall fun _ => map_zero _
      | add x y _ _ hx hy =>
        filter_upwards [hx,hy] with r h₁ h₂
        rw [map_add,h₁,h₂,zero_add]
      | smul c x _ hx =>
        filter_upwards [hx] with r he
        rw [map_smul,he,smul_zero]
    exact he.exists
  · rintro ⟨r,hr⟩
    have e : Coinvariants.mk ρ (ballMean F s r v) = Coinvariants.mk ρ v :=
      Compact.projectConst s (K := (ball F r).toSubgroup) (compactBall F r)
        (Coinvariants.mk ρ) v _ fun t _ => Coinvariants.mk_self_apply ρ t v
    rwa [hr,map_zero,eq_comm] at e

end

section
variable {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GroupOf F) V}

theorem smoothUpper (s : LanglandsBCLocal.Smooth ρ) : Smooth (ρ.comp (upper F)) := by
  intro v
  obtain ⟨U,hU⟩ := s v
  exact ⟨OpenSubgroup.comap (upper F) (continuousUpper F) U,fun g hg => hU _ hg⟩

end

universe u
variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]

abbrev Label (F : Type u) [Field F] [TopologicalSpace F] := Labels (GroupOf F)

def smoothDual (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] : Quotient (linkSetoid (GroupOf F)) ≃ Spectrum F :=
  classification ⟨level F⟩

variable (x : Label F)

def Kills : Prop :=
  ∀ g : GroupOf F, ∃ r, (action x.1.val).asModuleEquiv.symm
    (ballMean F (smoothUpper (Coset.smooth x.1.val)) r
      (action x.1.val g (delta x.1.val))) ∈ subspace x

def AtVertex : Prop :=
  ∃ S : {S : Ideal (Hecke.End (level F))ᵐᵒᵖ // IsCoatom S}, Linked x ⟨level F,S⟩

theorem jacquetTest (v : MonoidAlgebra ℂ (GroupOf F ⧸ x.1.val.toSubgroup)) :
    Coinvariants.mk ((model x).obj.ρ.comp (upper F)) (vector x v) = 0 ↔
      ∃ r, (action x.1.val).asModuleEquiv.symm
        (ballMean F (smoothUpper (Coset.smooth x.1.val)) r v) ∈ subspace x := by
  rw [ballCriterion F (smoothUpper (model x).property.1)]
  let f : Representation.IntertwiningMap ((action x.1.val).comp (upper F)) ((model x).obj.ρ.comp (upper F)) :=
    ⟨(vector x).toLinearMap,fun t => (vector x).isIntertwining' (upper F t)⟩
  refine exists_congr (fun r => ?_)
  change ballMean F (smoothUpper (model x).property.1) r (f v) = 0 ↔ _
  unfold ballMean
  rw [← Compact.projectNatural (K := (ball F r).toSubgroup) (smoothUpper (Coset.smooth x.1.val))
    (compactBall F r) (smoothUpper (model x).property.1) f v]
  exact Submodule.Quotient.mk_eq_zero _

theorem cuspIff : Cuspidal (realize x) ↔ Kills x := by
  change Subsingleton (jacquet (model x)) ↔ _
  constructor
  · intro h g
    exact (jacquetTest x _).mp (h.elim _ _)
  · intro h
    let a := (Coinvariants.mk ((model x).obj.ρ.comp (upper F))).comp (vector x).toLinearMap
    have hz (w : MonoidAlgebra ℂ (GroupOf F ⧸ x.1.val.toSubgroup)) : a w = 0 := by
      induction w using MonoidAlgebra.induction_linear with
      | zero => exact map_zero _
      | add w v hw hv => rw [map_add,hw,hv,add_zero]
      | single c z =>
        obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective c
        have e : MonoidAlgebra.single (QuotientGroup.mk g) z =
            z • action x.1.val g (delta x.1.val) := by
          rw [action,delta,Representation.ofMulAction_single,MonoidAlgebra.smul_single]
          change _ = MonoidAlgebra.single (QuotientGroup.mk (g*1)) (z*1)
          rw [mul_one,mul_one]
        rw [e,map_smul,show a (action x.1.val g (delta x.1.val)) = 0 from
          (jacquetTest x _).mpr (h g),smul_zero]
    have allZero (y : jacquet (model x)) : y = 0 := by
      obtain ⟨v,rfl⟩ := Coinvariants.mk_surjective _ y
      obtain ⟨w,rfl⟩ := onto (subspace x) v
      exact hz w
    exact ⟨fun y z => (allZero y).trans (allZero z).symm⟩

theorem vertexIff : HasLevelOne (realize x) ↔ AtVertex x := by
  change LevelOne (model x) ↔ _
  constructor
  · rintro ⟨v,hv,h⟩
    let f : Test (level F) (model x).obj.ρ := extend (level F).val h
    have hf : f ≠ 0 := by
      intro e
      apply hv
      rw [← show f (delta (level F).val) = v from extendDelta _ _,e]
      rfl
    let _ := (model x).property.2
    let S := (compression (level F)).maximalIdeal _ (maximal f hf)
    refine ⟨⟨annihilator f,S⟩,?_⟩
    have ht := (linkIff (X := model x) (Y := model x) (vector x) f (vectorNonzero x) hf).mpr rfl
    rw [ideal] at ht
    exact ht
  · rintro ⟨S,hs⟩
    let y : Label F := ⟨level F,S⟩
    have he := (sameClass x y).mp hs
    obtain ⟨e⟩ := ((model x).classEq (model y)).mp he
    refine levelTransfer e.symm ⟨vector y (delta y.1.val), ?_, ?_⟩
    · intro hz
      exact vectorNonzero y (detect y.1.val hz)
    · intro g hg
      rw [← IntertwiningMap.isIntertwining, fixed y.1.val g hg]

end LanglandsBCLocal.GL2
end

end LanglandsBCKit.LocalInterfaces
