import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspEveryVector
namespace LiuGlobalTransfer.Parabolic
open MeasureTheory MeasureTheory.Measure Form
set_option maxHeartbeats 6000000
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {f : A → ℂ} {U : A → Prop} {rat : A → Prop}

theorem haarVanishes (hf : Continuous f) (van : Vanishes f U)
    (left : ∀ a, rat a → ∀ x, f (a*x)=f x)
    (C : Subgroup A) (hc : IsCompact (C : Set A))
    (sub : ∀ c ∈ C, U c)
    (cover : ∀ y, U y → ∃ d, rat d ∧ ∃ c ∈ C, y=d*c)
    [MeasurableSpace C] [BorelSpace C] [MeasurableMul C]
    (μ : Measure C) [IsFiniteMeasure μ] [IsMulLeftInvariant μ] (x : A) :
    (∫ z : C, f (z.val*x) ∂μ) = 0 := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  obtain ⟨S,ne,hs,hzero⟩ := van x
  have int (y : A) : Integrable (fun z : C => f (y*z.val*x)) μ :=
    (hf.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq (y : A) (hy : y ∈ S) :
      (∫ z : C, f (y*z.val*x) ∂μ) = ∫ z : C, f (z.val*x) ∂μ := by
    obtain ⟨d,hd,c,hc',rfl⟩ := cover y (hs y hy)
    rw [← integral_mul_left_eq_self (fun z : C => f (z.val*x)) (⟨c,hc'⟩ : C)]
    apply integral_congr_ae
    filter_upwards with z
    change f (d*c*z.val*x) = f (c*z.val*x)
    rw [mul_assoc d c, mul_assoc d, left d hd]
  have total : (∫ z : C, (∑ y ∈ S, f (y*z.val*x)) ∂μ) = 0 := by
    simp_rw [show ∀ z : C, (∑ y ∈ S, f (y*z.val*x))=0 from fun z => hzero z.val (sub _ z.property)]
    exact integral_zero _ _
  rw [integral_finsetSum _ (fun y _ => int y),Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul] at total
  exact (mul_eq_zero.mp total).resolve_left (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ne))

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem cyclicLeft {g : A → ℂ} (hf : ∀ a, rat a → ∀ x, f (a*x)=f x)
    (hg : g ∈ cyclic f) : ∀ a, rat a → ∀ x, g (a*x)=g x := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    intro b hb x
    change f (b*x*a) = f (x*a)
    rw [mul_assoc,hf b hb]
  | zero => intros; rfl
  | add _ _ _ _ h k => intro b hb x; simp only [Pi.add_apply,h b hb,k b hb]
  | smul _ _ _ h => intro b hb x; simp only [Pi.smul_apply,h b hb]
def PeriodZero (C : Subgroup A) (hc : IsCompact (C : Set A)) (f : A → ℂ) : Prop :=
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  ∀ x : A, (∫ z : C, f (z.val*x) ∂(Measure.haar : Measure C)) = 0

theorem vectorPeriod {N : Submodule ℂ (A → ℂ)} (aut : Automorphic rat f N)
    (hu : CommonAverage U) (van : Vanishes f U)
    (C : Subgroup A) (hc : IsCompact (C : Set A)) (sub : ∀ c ∈ C, U c)
    (cover : ∀ y, U y → ∃ d, rat d ∧ ∃ c ∈ C, y=d*c) :
    ∀ g ∈ cyclic f, PeriodZero C hc g := by
  intro g hg
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  have h : IsLocallyConstant (fun a => rightReg A a g) := (aut.2.2.2.2.1 g hg).1
  have cg : Continuous g := by
    have l := (continuous_apply (1 : A)).comp h.continuous
    change Continuous (fun a => g (1*a)) at l
    simpa only [one_mul] using l
  exact haarVanishes cg (vanishesCyclic hu van hg) (cyclicLeft aut.2.2.2.1 hg)
    C hc sub cover Measure.haar
#print axioms vectorPeriod
#print axioms haarVanishes
#print axioms cyclicLeft
end LiuGlobalTransfer.Parabolic
