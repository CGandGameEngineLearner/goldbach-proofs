module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.NormFlags
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

def FilterExpCondition_2 (D i : ℕ) (p : AddMonoidAlgebraData) (u m : ℕ) {X A : Type} [Fintype A] (f : X → submoduleInProof_3) (f' : X → A → submoduleInProof_3)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → submoduleInProof_3) (I : Y → U → Prop) (g : Y → U → addMonoidAlgebra → submoduleInProof_3),
    card U ≤ u ∧ (∀ y, CoeffSupportCondition 0 i (L y)) ∧ ∑ y, idealEqLog D (L y) ≤ 2 ^ m ∧ (∀ y v, ConstVarSaturationData D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, adjoinEqTop (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → addMonoidAlgebra, adjoinEqTop (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, adjoinEqTop (n x a = k) * f' x a

namespace FilterExpCondition_2
variable {D i u u' m m' : ℕ} {p : AddMonoidAlgebraData} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → submoduleInProof_3} {f' : X → A → submoduleInProof_3} {n : X → A → Bool → ℕ}

private lemma subEqSubmoduleSystem (h : FilterExpCondition_2 D i p u m f f' n) (x : X) : SubmoduleCondition_53 D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hg, hf, hk⟩ := h x
  refine SubmoduleCondition_53.fin (U := U) ⟨Y, iY, L, I, g, hL, hn, hg, hf, fun G => ?_⟩ hU
  have hSubmoduleConditionGt : SubmoduleConditionCondition_28 (fun t : Y × (U → addMonoidAlgebra) => submoduleCondition_18 t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v))
      (n x) (f' x) := by
    intro k
    rw [← hk, ← sumProdTypeMulSumEq L g fun c => adjoinEqTop (c = k)]
    simp only [funext_iff, submoduleCondition_18]
  rw [sumProdTypeMulSumEq, hSubmoduleConditionGt.expBound G]
private lemma funextIff {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, SubmoduleCondition_53 D i p U m (f x) (f' x) (n x)) :
    FilterExpCondition_2 D i p u m f f' n := by
  intro x
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hf, hG⟩ := h x
  refine ⟨Y, U, iY, inferInstance, L, I, g, hU, hL, hn, hg, hf, fun k => ?_⟩
  rw [← hG fun c => adjoinEqTop (c = k)]
  simp only [funext_iff, submoduleCondition_18]

lemma mono (h : FilterExpCondition_2 D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : FilterExpCondition_2 D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, sumMemSubmodule_2⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), sumMemSubmodule_2⟩
lemma congr (h : FilterExpCondition_2 D i p u m f f' n) {g : X → submoduleInProof_3} {g' : X → A' → submoduleInProof_3} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, adjoinEqTop (n' x a = k) * g' x a = ∑ a, adjoinEqTop (n x a = k) * f' x a) : FilterExpCondition_2 D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, hf, hk⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, (e x).trans hf, fun k => (hk k).trans (e' x k).symm⟩
lemma ackMembership {I : X → Prop} {g : X → addMonoidAlgebra → submoduleInProof_3} (h : ∀ x, ConstVarSaturationData D i p (I x) (g x)) :
    FilterExpCondition_2 D i p 1 0 (fun x => adjoinEqTop (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine funextIff (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => SignTypeExactsCondition.ackMembership.epImpl, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit addMonoidAlgebra) _ _ fun st => ?_
  have count : submoduleCondition_18 st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [submoduleCondition_18, card_filter, Fintype.sum_unique]
  rw [Fintype.prod_unique, count]
  rfl
lemma const (he : ∀ x, CoeffSupportCondition 0 i (f x)) (hn : ∀ x, idealEqLog D (f x) ≤ 2 ^ m) :
    FilterExpCondition_2 D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine funextIff (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, nofun, nofun,
    fun _ => he x, by simpa using hn x, nofun, by simp, fun G => ?_⟩
  have none (st : Empty → addMonoidAlgebra) : submoduleCondition_18 st = fun _ => 0 := funext fun c => by simp [submoduleCondition_18]
  simp [none, mul_comm]
lemma inlMemInr {f : J → X → submoduleInProof_3} {f' : J → X → A → submoduleInProof_3} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, FilterExpCondition_2 D i p u m (f j) (f' j) (n j)) :
    FilterExpCondition_2 D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  refine funextIff (U := J × Fin u) (by simp) fun x => ?_
  convert SubmoduleCondition_53.inlMemInr fun j => (h j).subEqSubmoduleSystem x using 2
  funext c
  rw [Finset.sum_apply]
lemma comapAlgebraMap (h : FilterExpCondition_2 D i p u m f f' n) (M : X' → B → submoduleInProof_3) (r : X' → B → X) (he : ∀ x b, CoeffSupportCondition 0 i (M x b))
    (hn : ∀ x, ∑ b, idealEqLog D (M x b) ≤ 2 ^ m') : FilterExpCondition_2 D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  funextIff (U := Fin u) (by simp) fun x => SubmoduleCondition_53.comapAlgebraMap (fun b => h.subEqSubmoduleSystem (r x b)) (M x) (he x) (hn x)
theorem rw {frameInProof : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → submoduleInProof_3}
    {f' : Z × T × T → A → submoduleInProof_3} {n} (H : FilterExpCondition_2 frameInProof.D i p u m f f' n) (hF : frameInProof.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + frameInProof.s ≤ h') (hp : p.SignIdentityWittVectorCondition h' u σ) :
    SubmoduleSpanCondition_3 frameInProof h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, adjoinEqTop (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg hf hG using H.subEqSubmoduleSystem
  have fibre {K : Type} [AddCommMonoid K] (x : Z × T × T) (Φ : (Σ x, Y x) → K) (h0 : ∀ y, y.1 ≠ x → Φ y = 0) :
      ∑ y, Φ y = ∑ y, Φ ⟨x, y⟩ := by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x', y⟩ e
  refine (SubmoduleSpanCondition_3.powerSeriesExpand (Y := Σ x, Y x) (U := Fin u) (m := m) hF (fun z a b y => adjoinEqTop (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z, a, b) _ fun y e => by rw [valueEqZero_9 e, zero_mul, valueEqZero_8]]
    simpa using hn (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [valueEqZero_9 e, zero_mul, zero_mul]]
    simpa using hf (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [valueEqZero_9 e, zero_mul, zero_mul],
      ← hG (z, a, b) fun k => adjoinEqTop (∀ c, k c ≤ σ)]
    simp only [oneIdentity_4, one_mul, CutOutInWeightCondition, submoduleCondition_18]
end FilterExpCondition_2

end
end ArithmeticProofFramework.DyadicCycleBound
