module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.L2Filtration
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.CellGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.SSupStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem iioConditionFilterUpwards (c : ℝ) : IsL2Filtration (L := L) fun a => if a ≤ c then ⊤ else ⊥ := LeIInfLeISupTheory.iioConditionFilterUpwards c
def const (c : ℝ) : L2Filtration L := ofIsL2Filtration (fun a => if a ≤ c then ⊤ else ⊥) (iioConditionFilterUpwards c)
theorem botGt_2 (S : L) : IsL2Filtration fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  LeIInfLeISupTheory.botGt_2 S
def ofLatticeElement (S : L) : L2Filtration L := ofIsL2Filtration (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (botGt_2 S)
theorem stepGt_12 (x : L2Filtration L) (c : ℝ) : IsL2Filtration fun a => x.step (a - c) := LeIInfLeISupTheory.stepGt_12 x c
def shift (x : L2Filtration L) (c : ℝ) : L2Filtration L := ofIsL2Filtration (fun a => x.step (a - c)) (stepGt_12 x c)
theorem constIdentity_10 (t : ℝ≥0) (x : L2Filtration L) :
    IsL2Filtration fun a => if t = 0 then (const 0 : L2Filtration L).step a else x.step (a / t) := by
  by_cases ht : t = 0
  · simpa only [ht, ite_true] using (const 0 : L2Filtration L).stepInProof_4
  · simpa only [ht, ite_false] using LeIInfLeISupTheory.stepGt_9 x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
def dilate (t : ℝ≥0) (x : L2Filtration L) : L2Filtration L :=
  ofIsL2Filtration (fun a => if t = 0 then (const 0 : L2Filtration L).step a else x.step (a / t)) (constIdentity_10 t x)
theorem stepGt_6 (A : ℝ≥0) (x : L2Filtration L) :
    IsL2Filtration fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := LeIInfLeISupTheory.stepGt_6 A x
def truncate (A : ℝ≥0) (x : L2Filtration L) : L2Filtration L :=
  ofIsL2Filtration (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (stepGt_6 A x)
theorem stepGt_17 (δ θ : ℝ) (hδ : 0 < δ) (x : L2Filtration L) : IsL2Filtration fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  LeIInfLeISupTheory.stepGt_17 θ hδ x
def discretize (δ θ : ℝ) (hδ : 0 < δ) (x : L2Filtration L) : L2Filtration L :=
  ofIsL2Filtration (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (stepGt_17 δ θ hδ x)
theorem stepGt_19 {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : L2Filtration L) : IsL2Filtration fun a => f (x.step a) :=
  LeIInfLeISupTheory.stepGt_16 f.mono (C := 1) (fun a b _ => by rw [hvImpl, hvImpl, one_mul]) ht
    (CompleteRankLattice.aEqBot (by rw [hvImpl, CompleteRankLattice.val_bot])) x
def mapRankPreserving {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) (x : L2Filtration L) :
    L2Filtration L' := ofIsL2Filtration (fun a => f (x.step a)) (stepGt_19 f hvImpl ht x)
theorem stepGt_16 {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C : ℝ)
    (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : L2Filtration L) :
    IsL2Filtration fun a => f (x.step a) := LeIInfLeISupTheory.stepGt_16 f.mono hvImpl ht hb x
def stepStepGt {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C : ℝ)
    (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : L2Filtration L) :
    L2Filtration L' := ofIsL2Filtration (fun a => f (x.step a)) (stepGt_16 f C hvImpl ht hb x)
theorem iioGt (x y : L2Filtration L) :
    IsL2Filtration fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := LeIInfLeISupTheory.iioGt x y
def convolution (x y : L2Filtration L) : L2Filtration L := ofIsL2Filtration (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (iioGt x y)
structure PrimesPminLogPminData (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  rankLePow : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem cellGt {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : IsL2Filtration fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.rankLePow.elim fun _ hC => LeIInfLeISupTheory.cellGt h.mono hC x
def comp (φ : ℝ → ℝ) (h : PrimesPminLogPminData φ) (x : L2Filtration L) : L2Filtration L := ofIsL2Filtration (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (cellGt h x)
theorem stepGt_3 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsL2Filtration fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := LeIInfLeISupTheory.stepGt_3 s S β h
def algebraicIndependentAlgebraic {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : L2Filtration L :=
  ofIsL2Filtration (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (stepGt_3 s S β h)
theorem stepGt_8 (x y : L2Filtration L) : IsL2Filtration fun a => x.step a ⊔ y.step a := LeIInfLeISupTheory.stepGt_8 x y
theorem stepGt_10 (x y : L2Filtration L) : IsL2Filtration fun a => x.step a ⊓ y.step a := LeIInfLeISupTheory.stepGt_10 x y
instance : Lattice (L2Filtration L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := L2Filtration.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := ofIsL2Filtration _ (stepGt_8 x y)
  inf x y := ofIsL2Filtration _ (stepGt_10 x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def isLocalRingResidueField (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem subLeMul_5 (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (isLocalRingResidueField b a S) - val (isLocalRingResidueField b a T) ≤ 1 * (val S - val T) := by
  have evalBoundInProof := (RealValuedLattice.relIdentityAddLeAddLe_2 (T ⊓ a) (S ⊓ a) b).trans (RealValuedLattice.relIdentityAddLeAddLe T S a)
  rw [RealValuedLattice.subIdentity_3 h, RealValuedLattice.subIdentity_3 (sup_le_sup_right (inf_le_inf_right a h) b)] at evalBoundInProof
  change val (S ⊓ a ⊔ b) - val b - (val (T ⊓ a ⊔ b) - val b) ≤ _
  linarith
def finrankBound (b a : L) [h : Fact (b ≤ a)] (x : L2Filtration L) : L2Filtration (Set.Icc b a) :=
  stepStepGt (isLocalRingResidueField b a) 1 (subLeMul_5 b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem constEqBot (c a : ℝ) : (const c : L2Filtration L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem stepEqBot_2 (S : L) (a : ℝ) : (ofLatticeElement S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem natAbsEqStep (x : L2Filtration L) (c a : ℝ) : (x.shift c).step a = x.step (a - c) := rfl
theorem zModEqCone (t : ℝ≥0) (x : L2Filtration L) (a : ℝ) :
    (dilate t x).step a = if t = 0 then (const 0 : L2Filtration L).step a else x.step (a / t) := rfl
theorem evalIffEqStep {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (a : ℝ) : (dilate t x).step a = x.step (a / t) :=
  ite_eq_right ht
theorem stepIdentity (A : ℝ≥0) (x : L2Filtration L) (a : ℝ) :
    (truncate A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem inlBoundEqStep (δ θ : ℝ) (hδ : 0 < δ) (x : L2Filtration L) (a : ℝ) :
    (discretize δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem stepIdentity_2 {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (x : L2Filtration L) (a : ℝ) :
    (mapRankPreserving f hvImpl ht x).step a = f (x.step a) := rfl
theorem constEqTop_2 {c a : ℝ} (h : a ≤ c) : (const c : L2Filtration L).step a = ⊤ := ite_eq_left h
theorem constEqBot_3 {c a : ℝ} (h : c < a) : (const c : L2Filtration L).step a = ⊥ := ite_eq_right h.not_ge
theorem stepEqTop (S : L) {a : ℝ} (h : a ≤ 0) : (ofLatticeElement S).step a = ⊤ := ite_eq_left h
theorem stepEqS (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (ofLatticeElement S).step a = S := by
  rw [stepEqBot_2, ite_eq_right h₀.not_ge, ite_eq_left h₁]
theorem stepEqBot_3 (S : L) {a : ℝ} (h : 1 < a) : (ofLatticeElement S).step a = ⊥ := by
  rw [stepEqBot_2, ite_eq_right (by linarith), ite_eq_right h.not_ge]
@[simp] theorem natAbsEqX (x : L2Filtration L) : x.shift 0 = x := by ext a; simp
theorem natAbsIdentity (x : L2Filtration L) (c d : ℝ) : (x.shift c).shift d = x.shift (c + d) := by
  ext a; simp only [natAbsEqStep]; congr 1; ring
@[simp] theorem stepIdentity_40 {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C hvImpl ht hb) (x : L2Filtration L) (a : ℝ) :
    (stepStepGt f C hvImpl ht hb x).step a = f (x.step a) := rfl
theorem stepEqIio_2 (x y : L2Filtration L) (c : ℝ) :
    (convolution x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem comp_step (φ : ℝ → ℝ) (h : PrimesPminLogPminData φ) (x : L2Filtration L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem stepIdentity_50 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (algebraicIndependentAlgebraic s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem stepIdentity_23 (x y : L2Filtration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem stepIdentity_11 (x y : L2Filtration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem finrankBoundEqStep (b a : L) [Fact (b ≤ a)] (x : L2Filtration L) (c : ℝ) : ((finrankBound b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem xEqY_3 {x y : L2Filtration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) : x = y :=
  L2Filtration.ext (funext fun a => le_antisymm (LeIInfLeISupTheory.stepBoundInProof_19 hD (fun b hb => (h b hb).le) a)
    (LeIInfLeISupTheory.stepBoundInProof_19 hD (fun b hb => (h b hb).ge) a))
theorem cBound_5 {x y : L2Filtration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) : x ≤ y :=
  LeIInfLeISupTheory.stepBoundInProof_19 hD h
theorem strictMonoEqStep {x : L2Filtration L} (hx : (Set.range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  LeIInfLeISupTheory.strictMonoEqStep hx
section shiftInProof_8
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include hvImpl in
theorem botIdentity_2 : f ⊥ = ⊥ := CompleteRankLattice.aEqBot (by rw [hvImpl, CompleteRankLattice.val_bot])
theorem constIdentity_6 (c : ℝ) : mapRankPreserving f hvImpl ht (const c) = const c := by
  ext a; simp only [stepIdentity_2, constEqBot, apply_ite f, ht, botIdentity_2 f hvImpl]
theorem stepIdentityApplyIteEq (S : L) : mapRankPreserving f hvImpl ht (ofLatticeElement S) = ofLatticeElement (f S) := by
  ext a; simp only [stepIdentity_2, stepEqBot_2, apply_ite f, ht, botIdentity_2 f hvImpl]
theorem evalIffIdentity_8 (t : ℝ≥0) (x : L2Filtration L) : mapRankPreserving f hvImpl ht (dilate t x) = dilate t (mapRankPreserving f hvImpl ht x) := by
  ext a; simp only [stepIdentity_2, zModEqCone, constEqBot, apply_ite f, ht, botIdentity_2 f hvImpl]
theorem stepIdentityApplyIteEq_2 (A : ℝ≥0) (x : L2Filtration L) : mapRankPreserving f hvImpl ht (truncate A x) = truncate A (mapRankPreserving f hvImpl ht x) := by
  ext a; simp only [stepIdentity_2, stepIdentity, apply_ite f, ht, botIdentity_2 f hvImpl]
end shiftInProof_8
end L2Filtration

end ArithmeticProofFramework
