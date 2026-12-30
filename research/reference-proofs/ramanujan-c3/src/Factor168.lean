import Scalar168
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

variable {W : Type} [Group W] {P : WeylAction r W} {C : A.Chamber P}
  (T : C.Tests) (D : A.Representatives P C)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : A.bi → End ℂ H}

def CentralLevel (R : A.bi → End ℂ H) : Prop :=
  ∀ z : A.Z, R (A.centralTranslate z A.identityKernel) = (A.χ z : ℂ) • (1 : End ℂ H)

include ho hc T D in
theorem linear_factor (h : F.Laws) (hr : A.KernelLaws R) (hz : A.CentralLevel R) :
    ∃ L : (SatTorus r → ℂ) →ₗ[ℂ] End ℂ H, ∀ b, L (A.sphericalMap μ b) = R b := by
  let f := fun a : D.reps => A.sphericalMap μ (A.charFn ho hc a.val)
  let g := fun a : D.reps => R (A.charFn ho hc a.val)
  have hi : Function.Injective (Finsupp.linearCombination ℂ f) := A.char_independent ho hc μ T D
  obtain ⟨B,hB⟩ := (Finsupp.linearCombination ℂ f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := (Finsupp.linearCombination ℂ g).comp B
  have he (a) : L (f a) = g a := by
    have e : B (Finsupp.linearCombination ℂ f (Finsupp.single a 1)) = Finsupp.single a 1 :=
      DFunLike.congr_fun hB _
    rw [Finsupp.linearCombination_single,one_smul] at e
    unfold L
    rw [LinearMap.comp_apply,e,Finsupp.linearCombination_single,one_smul]
  refine ⟨L,fun b => ?_⟩
  induction b using (measure fun b : A.bi => b.val.support.card).wf.induction with
  | h b ih =>
    by_cases h0 : b = 0
    · have e := hr.add 0 0
      rw [zero_add] at e
      rw [h0,map_zero,map_zero]
      exact add_left_cancel (a := R 0) (by rw [add_zero];exact e)
    obtain ⟨q,hq⟩ := Finsupp.support_nonempty_iff.mpr (show b.val ≠ 0 from
      fun e => h0 (Subtype.ext e))
    obtain ⟨a,z,hza⟩ := D.cover q
    let d := A.centralTranslate z (A.charFn ho hc a.val)
    have hd : L (A.sphericalMap μ d) = R d := by
      unfold d
      rw [A.translate_spherical μ h,map_smul,← A.central_product,hr.mul,hz,smul_mul_assoc,one_mul]
      exact congrArg ((A.χ z : ℂ) • ·) (he a)
    have e := ih (b-b.val q • d) (Finset.card_lt_card (A.remove_double ho hc b a.val z q hq hza))
    conv => lhs; rw [← sub_add_cancel b (b.val q • d),map_add,map_add,e,map_smul,map_smul,hd]
    rw [← hr.scale,← hr.add]
    exact congrArg R (sub_add_cancel b (b.val q • d))
#print axioms linear_factor
