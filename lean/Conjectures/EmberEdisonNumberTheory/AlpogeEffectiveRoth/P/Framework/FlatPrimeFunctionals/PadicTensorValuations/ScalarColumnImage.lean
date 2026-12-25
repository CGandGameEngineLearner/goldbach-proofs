module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.InlInr
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.LogNegMulLog

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem injectiveGtInlLab {r r' : ρ} {i i' : κ} {ω ω' : UniformDyadicSample I j}
    (h : inlLab s I E j r i ω = inlLab s I E j r' i' ω') : r = r' ∧ i = i' ∧ ω = ω' := by
  have ho := congrFun h (.inl false)
  have ht := congrFun h (.inl true)
  simp only [inlLab, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at ho ht
  exact ⟨ht.1, ho.1, UniformDyadicSample.injectiveCMFieldProperties ho.2⟩

theorem inlLabIdentity (r : ρ) (i : κ) (ω : UniformDyadicSample I j) : tendstoGtElimDistinct s I E j (inlLab s I E j r i ω) = s.v r i := by
  rw [tendstoGtElimDistinct, sum_eq_single r, sum_eq_single i, sum_eq_single ω, ite_eq_left rfl]
  · exact fun ω' _ h => ite_eq_right fun e => h (injectiveGtInlLab e).2.2.symm
  · simp
  · exact fun i' _ h => sum_eq_zero fun _ _ => ite_eq_right fun e => h (injectiveGtInlLab e).2.1.symm
  · simp
  · exact fun r' _ h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun e => h (injectiveGtInlLab e).1.symm
  · simp

theorem zEqInlLab {z : MoveCarrier E → MoveCarrier_2 ρ κ I j} (h : tendstoGtElimDistinct s I E j z ≠ 0) :
    ∃ r i ω, z = inlLab s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨r, i, ω, by simpa using h3⟩

theorem iocEqExp : Integral (tendstoGtElimDistinct s I E j) := fun z => by
  rcases eq_or_ne (tendstoGtElimDistinct s I E j z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, rfl, -⟩ := zEqInlLab h
    exact ⟨s.v r i, inlLabIdentity r i ω⟩

def comapDistinct (r : ρ) (i : κ) : MoveCarrier E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

omit [Fintype ρ] [Fintype κ] in
theorem inlLabEqComapDistinct (r : ρ) (i : κ) (ω : UniformDyadicSample I j) (v : MoveCarrier E) :
    (inlLab s I E j r i ω v).1 = comapDistinct r i v := by
  rcases v with (_ | _) | _ <;> rfl

def evalIdentity_2 (s : FilteredColumnSystem BinaryIndex ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → UniformDyadicSample I j) (v : MoveCarrier E)
    (k : Fin n) : MoveCarrier_2 ρ κ I j :=
  inlLab s I E j (r k) (i k) (ω k) v

structure GroundNumberFieldCondition_6 (s : FilteredColumnSystem BinaryIndex ρ κ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) : Prop where
  type : ∀ v, logLeFinrank (fun a => a) (fun k => comapDistinct (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem evalIdentityEqComapDistinct (ω : Fin n → UniformDyadicSample I j) (v : MoveCarrier E) :
    logLeFinrank (fun a => a.1) (evalIdentity_2 s E r i ω v) = logLeFinrank (fun a => a) fun k => comapDistinct (r k) (i k) v :=
  funext fun _ => cardEquivEquivEq fun k => by rw [evalIdentity_2, inlLabEqComapDistinct]

theorem GroundNumberFieldCondition_6.evalIdentityEqProd (h : GroundNumberFieldCondition_6 s τ r i) (ω : Fin n → UniformDyadicSample I j) :
    moveCarrier s I E j n τ (evalIdentity_2 s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) := by
  rw [moveCarrier, iteEqLeftEq _ _ fun v => (evalIdentityEqComapDistinct ω v).trans (h.type v)]
  exact prod_congr rfl fun k _ => inlLabIdentity (r k) (i k) (ω k)

theorem GroundNumberFieldCondition_6.evalIdentityNeZero_6 (h : GroundNumberFieldCondition_6 s τ r i) (ω : Fin n → UniformDyadicSample I j) :
    moveCarrier s I E j n τ (evalIdentity_2 s E r i ω) ≠ 0 := by
  rw [h.evalIdentityEqProd]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem evalIdentityIdentity_5 {z : MoveCarrier E → Fin n → MoveCarrier_2 ρ κ I j} (h : moveCarrier s I E j n τ z ≠ 0) :
    ∃ r i ω, GroundNumberFieldCondition_6 s τ r i ∧ z = evalIdentity_2 s E r i ω := by
  choose r i ω hz hvImpl using fun k =>
    zEqInlLab (prod_ne_zero_iff.1 (valueNeZero_54 h) k (mem_univ k))
  obtain rfl : z = evalIdentity_2 s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (evalIdentityEqComapDistinct ω v).symm.trans (finProdFinEquivEq h v), hvImpl⟩, rfl⟩

theorem existsCMFieldProperties (h : moveCarrier s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → UniformDyadicSample I j), GroundNumberFieldCondition_6 s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := evalIdentityIdentity_5 hz
  exact ⟨r, i, ω, ho⟩

theorem integralInProof_14 : Integral (moveCarrier s I E j n τ) := fun z => by
  rcases eq_or_ne (moveCarrier s I E j n τ z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, ho, rfl⟩ := evalIdentityIdentity_5 h
    exact ⟨∏ k, s.v (r k) (i k), by rw [ho.evalIdentityEqProd, Int.cast_prod]⟩

omit [Fintype ρ] [Fintype κ] in
theorem GroundNumberFieldCondition_6.scalarColumnImage (h : GroundNumberFieldCondition_6 s τ r i) : logLeFinrank (fun a => a) i = inlInr_17 τ := by
  funext c
  rw [inlInr_17, ← h.type]
  exact cardEquivEquivEq fun _ => Sum.inl_injective.eq_iff.symm

omit [Fintype ρ] [Fintype κ] in
theorem GroundNumberFieldCondition_6.row (h : GroundNumberFieldCondition_6 s τ r i) : logLeFinrank (fun a => a) r = inlInr_15 τ := by
  funext c
  rw [inlInr_15, ← h.type]
  exact cardEquivEquivEq fun _ => Sum.inr_injective.eq_iff.symm

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
