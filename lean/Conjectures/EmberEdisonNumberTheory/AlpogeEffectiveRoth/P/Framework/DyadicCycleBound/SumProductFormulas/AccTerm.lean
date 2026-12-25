module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CutOutInWeight
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.AddIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical AbsProdMapDomainRingHomTheory
open Fintype (card)
noncomputable section

structure FamElimInrDepNilData (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev BsImpl (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X Bl : Type} {J z : ℕ}
def FamElimInrDepNilData.signType (B : FamElimInrDepNilData X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def FamElimInrDepNilData.term (B : FamElimInrDepNilData X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : BsImpl J z → submoduleInProof_3 :=
  Sum.elim (fun j => (B.t j x : submoduleInProof_3) * mono i (1, -B.h j)) fun o =>
    o.elim (adjoinEqTop (I x)) fun d => mono i (B.signType lo hi d.1 d.2 x)
def FamElimInrDepNilData.Spec (B : FamElimInrDepNilData X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (adjoinEqTop (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma absDivAbsOfPos {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h' : |(E : ℚ)| * 2 ^ acc ≤ 2 ^ z * 2 ^ acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)

theorem existsValuationConditionSpec {I : X → Prop} {_ : DecidablePred I} {ValuationCondition : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : MvPolynomialHouseExpHouseData (fun x => if I x then 1 else 0) ValuationCondition J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : FamElimInrDepNilData X J z, (∀ j, ValuationCondition (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose contDiffAtInProof hE using fun x => expBound_5 (absDivAbsOfPos (hx x).2.1 hz)
  choose derivationInProof_3 hZImpl using fun x => expBound_5 (hx x).2.2
  have hEImpl : ∀ x, ∑ k, ((contDiffAtInProof x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ' : ∀ x, ∑ k, ((derivationInProof_3 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := fun x => by
    rw [hZImpl x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (derivationInProof_3 x k) (contDiffAtInProof x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, hEImpl, hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, indepInProof_5]
  split_ifs with hI <;> simp [hI]

def mulEqZero [Fintype Bl] (st : Bl → BsImpl J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def CharZeroCondition_4 [Fintype Bl] (κ : ℕ) (s : addMonoidAlgebra) (st : Bl → BsImpl J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ mulEqZero st 2 = 0 ∧ mulEqZero st 0 ≤ κ ∧ mulEqZero st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ mulEqZero st 2 = 0 ∧ mulEqZero st 0 ≤ κ ∧ κ < mulEqZero st 1)
      ((∀ b j, st b ≠ .inl j) ∧ mulEqZero st 1 = 0 ∧ κ < mulEqZero st 0)
def FamElimInrDepNilData.matrixNeNatAbs [Fintype Bl] (B : FamElimInrDepNilData X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : Bl → X) (s : addMonoidAlgebra) : submoduleInProof_3 :=
  ∑ st : Bl → BsImpl J z, adjoinEqTop (CharZeroCondition_4 κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def InrInlCondition_8 (c : Fin 3) (s : BsImpl J z) : Prop := ∃ k, s = .inr (some (c, k))
private def InlInrCondition_5 (s : BsImpl J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ InrInlCondition_8 1 s
private def InrCondition_2 (s : BsImpl J z) : Prop := s ≠ .inr none ∧ ¬ InrInlCondition_8 2 s

section values
variable {B : FamElimInrDepNilData X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def FamElimInrDepNilData.oneInProof (B : FamElimInrDepNilData X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma termEqPow_2 (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [FamElimInrDepNilData.term, searchProcedureMvPolynomial, depMemFinsupp_2, submoduleEqZ_3, mul_comm]
private lemma termIdentity_2 (x : X) : ev (B.term lo hi i I x (.inr none)) = adjoinEqTop (I x) := someEq _
private lemma termEqPow (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [FamElimInrDepNilData.term, FamElimInrDepNilData.signType, depMemFinsupp_2]
private lemma termEqPow_3 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi : ℤ) + k.1)]
  exact depMemFinsupp_2 _
private lemma termEqPow_4 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [FamElimInrDepNilData.term, FamElimInrDepNilData.signType, depMemFinsupp_2]

private lemma sumEqInl_2 (f : BsImpl J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma termEqCond (x : X) (v : Bool) :
    ∑ s, adjoinEqTop (v = decide (InrInlCondition_8 0 s)) * (adjoinEqTop (InlInrCondition_5 s) * ev (B.term lo hi i I x s)) =
      cond v (B.oneInProof lo x) (adjoinEqTop (I x) - B.oneInProof lo x) := by
  rw [sumEqInl_2]
  simp only [termEqPow_2, termIdentity_2, termEqPow, termEqPow_3, termEqPow_4]
  cases v <;> simp [InrInlCondition_8, InlInrCondition_5, FamElimInrDepNilData.oneInProof, sub_eq_add_neg]

private lemma inrConditionEqCond (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, adjoinEqTop (v = decide (InrInlCondition_8 0 s)) * (adjoinEqTop (InrCondition_2 s) * ev (B.term lo hi i I x s)) =
      cond v (B.oneInProof lo x) (adjoinEqTop (I x) - B.oneInProof lo x) := by
  rw [sumEqInl_2, (h.2 x).1, add_right_comm (∑ j, (2 : ℚ) ^ B.h j * B.t j x)]
  simp only [termEqPow_2, termIdentity_2, termEqPow, termEqPow_3, termEqPow_4]
  cases v <;> simp [InrInlCondition_8, InrCondition_2, FamElimInrDepNilData.oneInProof]

private lemma termInProof_5 (x : X) {s : BsImpl J z} (hs : InrInlCondition_8 1 s) : AddMonoidAlgebraCondition_2 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x * 2 ^ k.1, by rw [termEqPow_3, zpow_natCast, pow_add]; push_cast; ring⟩

private lemma termInProof_3 (h : B.Spec lo hi acc I) (x : X) (s : BsImpl J z) :
    AddMonoidAlgebraCondition_2 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), AddMonoidAlgebraCondition_2 (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    destZpowAdd ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact destZpowAdd ⟨_, termEqPow_2 x j⟩ (h.1 j).1
  · exact termIdentity_2 (B := B) x ▸ destZpowAdd (exactsInProof _) (by omega)
  · fin_cases c
    · exact termEqPow (B := B) x k ▸ hE k
    · exact destZpowAdd (termInProof_5 x ⟨k, rfl⟩) (by omega)
    · simpa [termEqPow_4] using someInProof_2 someInProof (hE k)

private lemma termInProof_2 (x : X) (s : BsImpl J z) : CoeffSupportCondition i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (CoeffSupportCondition.natAbsMvPolynomial _).mul (monoInProof_3 _ le_rfl i.lt_succ_self)
  · exact (SignTypeExactsCondition.adjoinEqTop _).epImpl
  · exact monoInProof_3 _ le_rfl i.lt_succ_self

variable [Fintype Bl] {κ : ℕ}

private lemma termInProof_4 (x : Bl → X) (s : addMonoidAlgebra) : ev (B.matrixNeNatAbs lo hi i κ I x s) =
    ∑ st : Bl → BsImpl J z, adjoinEqTop (CharZeroCondition_4 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (coeffSumIdentity _ _).trans (sum_congr rfl fun st _ => by rw [← ev, searchProcedureMvPolynomial, someEq, coeffIdentity_16])

private lemma unfoldEqInProof_16 (st : Bl → BsImpl J z) (c : Fin 3) : mulEqZero st c = #{b | InrInlCondition_8 c (st b)} := by
  unfold mulEqZero InrInlCondition_8
  congr

private lemma sumEqMul_8 (w : ℕ → Prop) (L : BsImpl J z → Prop) (g : Bl → BsImpl J z → ℚ) :
    ∑ st : Bl → BsImpl J z, adjoinEqTop ((∀ b, L (st b)) ∧ w (mulEqZero st 0)) * ∏ b, g b (st b) =
      ∑ S : Bl → Bool, adjoinEqTop (w #{b | S b = true}) *
        ∏ b, ∑ s, adjoinEqTop (S b = decide (InrInlCondition_8 0 s)) * (adjoinEqTop (L s) * g b s) := by
  simp only [← sumIdentity_8, prod_mul_distrib, prodIdentity, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (adjoinEqTop (w _) : ℚ), sumIdentity_4, decide_eq_true_eq]
  rw [← mulIdentity_11, mul_assoc, unfoldEqInProof_16]

private lemma iffAcc {st : Bl → BsImpl J z} {c : Fin 3} : mulEqZero st c = 0 ↔ ∀ b, ¬ InrInlCondition_8 c (st b) := by
  simp [mulEqZero, InrInlCondition_8]

private lemma condStrictBound (x : Bl → X) : ev (B.matrixNeNatAbs lo hi i κ I x (some false)) =
    ∑ S : Bl → Bool, adjoinEqTop (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.oneInProof lo (x b)) (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)) := by
  simp only [← termEqCond (hi := hi) (i := i)]
  rw [termInProof_4, ← sumEqMul_8 (κ < ·) InlInrCondition_5 fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (propextExactsEq ?_)
  simp only [CharZeroCondition_4, Option.elim, Bool.cond_false, iffAcc, InlInrCondition_5, forall_and, and_assoc]

private lemma condBound (h : B.Spec lo hi acc I) (x : Bl → X) :
    ev (B.matrixNeNatAbs lo hi i κ I x none) + ev (B.matrixNeNatAbs lo hi i κ I x (some true)) =
    ∑ S : Bl → Bool, adjoinEqTop (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.oneInProof lo (x b)) (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)) := by
  simp only [← inrConditionEqCond (i := i) h]
  rw [termInProof_4, termInProof_4, ← sumEqMul_8 (· ≤ κ) InrCondition_2 fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [CharZeroCondition_4, Option.elim, Bool.cond_true, iffAcc, InrCondition_2, forall_and, and_assoc, ← not_le]
  by_cases h1 : mulEqZero st 1 ≤ κ <;> simp [h1, -not_le]

private lemma sumIdentity_338 (h : B.Spec lo hi acc I) (x : Bl → X) :
    ∑ s, ev (B.matrixNeNatAbs lo hi i κ I x s) = adjoinEqTop (∀ b, I (x b)) := by
  rw [sumEqAdd, ← add_assoc, condBound h, condStrictBound, ← sum_add_distrib]
  have honeImpl : ∀ n : ℕ, (adjoinEqTop (n ≤ κ) + adjoinEqTop (κ < n) : ℚ) = 1 := fun n => by
    by_cases hn : n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, honeImpl, one_mul]
  rw [sumIdentity_8 fun b v => cond v (B.oneInProof lo (x b)) (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)), ← prodIdentity]
  simp

private lemma cardAcc (h : B.Spec lo hi acc I) (x : Bl → X) :
    |ev (B.matrixNeNatAbs lo hi i κ I x (some false))| ≤ 2 ^ (2 * card Bl) / 2 ^ (acc * κ) := by
  let g : Bl → addMonoidAlgebra → ℚ := fun b s => s.elim (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)) fun c => cond c 0 (B.oneInProof lo (x b))
  have hg : ∀ b, ∑ t, g b t = adjoinEqTop (I (x b)) := fun b => by simp [g]
  have hS := condInProof_3 (fun S => adjoinEqTop (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [condStrictBound]
  refine (hS.symm ▸ cardDivLeOne g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI : I (x b) <;> simp [hI]

private lemma cardInProof_76 (h : B.Spec lo hi acc I) (x : Bl → X) (s : addMonoidAlgebra) {n : ℕ}
    (hn : ∀ st : Bl → BsImpl J z, CharZeroCondition_4 κ s st → n ≤ mulEqZero st 1) :
    AddMonoidAlgebraCondition_2 (hi * n - lo * card Bl) (ev (B.matrixNeNatAbs lo hi i κ I x s)) := by
  rw [termInProof_4]
  refine sumMembership_7 fun st _ => ?_
  by_cases hst : CharZeroCondition_4 κ s st
  swap
  · rw [valueEqZero_9 hst, zero_mul]
    exact someInProof
  have hfac : ∀ b, AddMonoidAlgebraCondition_2 ((if InrInlCondition_8 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact destZpowAdd (termInProof_5 _ hb) (by omega)
    · exact zero_sub (lo : ℤ) ▸ termInProof_3 h _ _
  rw [oneIdentity_2 hst, one_mul]
  refine destZpowAdd (sumMemProd_2 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo : ℤ), mul_comm _ (hi : ℤ)]
  gcongr
  exact unfoldEqInProof_16 st 1 ▸ hn st hst
end values

theorem termSumInProof [Fintype Bl] {B : FamElimInrDepNilData X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : AddMonoidAlgebraData} (h1 : p.e + 2 * card Bl ≤ acc * κ) (h2 : lo * card Bl ≤ p.b) (h3 : p.ζ + lo * card Bl ≤ hi * κ)
    (x : Bl → X) (h4 : ∀ s, idealEqLog D (B.matrixNeNatAbs lo hi i κ I x s) ≤ 2 ^ p.m) :
    ConstVarSaturationData D i p (∀ b, I (x b)) (B.matrixNeNatAbs lo hi i κ I x) where
  epImpl _ := CoeffSupportCondition.mprInProof fun _ _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun _ _ => termInProof_2 _ _)
  sum := sumIdentity_338 h x
  small := (cardAcc h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have : (lo : ℤ) * card Bl ≤ p.b := by exact_mod_cast h2
    exact destZpowAdd (cardInProof_76 h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have : (p.ζ : ℤ) + lo * card Bl ≤ hi * κ := by exact_mod_cast h3
    exact destZpowAdd (cardInProof_76 h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4

end
end ArithmeticProofFramework.DyadicCycleBound
