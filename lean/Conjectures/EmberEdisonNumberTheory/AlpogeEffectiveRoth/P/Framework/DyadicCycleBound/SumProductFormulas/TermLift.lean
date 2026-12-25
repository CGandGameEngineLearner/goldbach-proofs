module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CastSuccVal

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AtTopCondition
variable {𝓛 : MatrixSubmoduleSrcData} {x c s α sc termInProof_9 : ℕ}

def comapDistinct (γ : 𝓛.subalgebraInProof_8) (g : zMod 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (submoduleInProof_39 : Fin (𝓛.H + 1) → (zMod 𝓛.T → 𝓛.submonoidEnd_2 ⊕ Bool × 𝓛.subalgebraValuationSubring → F) → submoduleInProof_3)
    (w : zMod 𝓛.T → EvalBallCondition 𝓛 → F) (γ : 𝓛.subalgebraInProof_8) (u : zMod 𝓛.T → matrixSubmoduleZMod_3 𝓛 → F) : submoduleInProof_3 :=
  adjoinEqTop (P.good (comapDistinct γ)) * ((P.cardBound_3 (comapDistinct γ)).submoduleInProof_168 γ (submoduleInProof_297 w) * (P.cardBound_3 (comapDistinct γ)).submoduleInProof_164 0 γ (inlCons 0 w) (intermediateFieldIdentity u 0)) *
    (P.cardBound_3 (comapDistinct γ)).submoduleInProof_164 1 γ (inlCons 1 w) (intermediateFieldIdentity u (.last _)) *
    ∏ c, submoduleInProof_39 c fun g i => argInl (P.cardBound_3 (comapDistinct γ)) w γ u g (submonoidEndSubring c i)

def toFunInvFun_30 (𝓛 : MatrixSubmoduleSrcData) : (zMod 𝓛.T → matrixSubmoduleZMod_3 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.subringMvPolynomial) where
  toFun := intermediateFieldIdentity
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma evalIdentity_11 (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (submoduleInProof_39 : Fin (𝓛.H + 1) → (zMod 𝓛.T → 𝓛.submonoidEnd_2 ⊕ Bool × 𝓛.subalgebraValuationSubring → F) → submoduleInProof_3)
    (w : zMod 𝓛.T → EvalBallCondition 𝓛 → F) :
    ∑ b : zMod 𝓛.T → matrixSubmoduleZMod 𝓛 ⊕ matrixSubmoduleZMod_3 𝓛 → F, term P submoduleInProof_39 w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.natDegreeIdentity (submoduleInProof_297 w) (fun c z a b => submoduleInProof_39 c (algebraicIndependentAlgebraic z a b)) (inlCons 0 w) (inlCons 1 w) := by
  rw [@elimGt_4 Val.aevalEqZero_2]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (toFunInvFun_30 𝓛) _ _ fun u => ?_
  simp only [term, argInlEqCastSucc]
  rfl

def ValGoodCondition (𝓛 : MatrixSubmoduleSrcData) (x sc termInProof_9 : ℕ) : Prop :=
  @StarCastGtCondition Val.aevalEqZero_2 _ _ _ sc termInProof_9 fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : zMod 𝓛.T → Fin 𝓛.k₀ ⊕ Ci 𝓛 → F) =>
    adjoinEqTop (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = submoduleCard_2 (P.cardBound_3 fun g k => y g (.inl k)))

lemma submoduleCardIffInl {p : ShapeKindData 𝓛} {y : zMod 𝓛.T → Ci 𝓛 → F} : y = submoduleCard_2 p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.valuationBound_20 c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.centerInvariant (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = adjoinEqTop (p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma valInProof_4 (V : Val) : Val.aevalEqZero_2.Le V := fun t => Empty.elim t

variable [V : Val] {submoduleInProof_39 : Fin (𝓛.H + 1) → (zMod 𝓛.T → 𝓛.submonoidEnd_2 ⊕ Bool × 𝓛.subalgebraValuationSubring → F) → submoduleInProof_3}

lemma termGt_2 (hc : ValGoodCondition 𝓛 x sc termInProof_9) (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, ArgCondition s α (submoduleInProof_39 c)) :
    StarCastGtCondition (card (Ci 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10) + 2 * (c * card 𝓛.matrixSubmodule * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s))) (termInProof_9 + (𝓛.H + 1) * α)
      fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : zMod 𝓛.T → EvalBallCondition 𝓛 ⊕ matrixSubmoduleZMod 𝓛 ⊕ matrixSubmoduleZMod_3 𝓛 → F) => term P submoduleInProof_39 (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨hSubmoduleIdentity_161, b1Impl, b2Impl⟩ := submoduleIdentity_80 (𝓛 := 𝓛)
  obtain ⟨hTerm, l1, l2Impl⟩ := argInlEqSubmodule hn hb 0 0
  obtain ⟨carrierInProof_19, r1, r2⟩ := argInlEqSubmodule hn hb 1 (.last _)
  have valuationBound_20 := (StarCastGtCondition.lift' (valInProof_4 V) hc).supportEqAlgebraMap
    (κ := subringInProof_9 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := StarCastGtCondition.inlMemInr fun c => ((hB c).evalEqZero_3 fun _ : GoodCardBoundSubmoduleSrcData 𝓛 x => ()).supportEqAlgebraMap (submonoidEndSubring c)
  have inlGt := valuationBound_20.mul ((StarCastGtCondition.subringLinearMap (matrixInProof_12.mul (matrixInProof_12.mul b1Impl l1) r1)).mul cells)
  refine (StarCastGtCondition.elim inlGt (fun P y => submoduleCard_2 (P.cardBound_3 fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = submoduleCard_2 (P.cardBound_3 fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (submoduleCard_2 (P.cardBound_3 fun g k => y g (.inr (.inl (.inl k)))) g)) =
        argInl (P.cardBound_3 (comapDistinct fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (comapDistinct fun g k => y g (.inr (.inl k))) := hg
    rw [oneIdentity_2 ⟨hg, rfl⟩, oneIdentity_2 rfl, term, oneIdentity_2 hg', e, b2Impl, l2Impl _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [valueEqZero_9 hg, zero_mul]
    by_cases h : b = submoduleCard_2 (P.cardBound_3 fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (comapDistinct fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, valueEqZero_9 hg']
      simp only [zero_mul, mul_zero]
    · rw [valueEqZero_9 h, zero_mul]

lemma inrGt_16 (𝓛 : MatrixSubmoduleSrcData) : ArgCondition (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.matrixSubmodule + 𝓛.matrixInProof_10)) 𝓛.T
    fun y : zMod 𝓛.T → 𝓛.valuationSubringInProof ⊕ EvalBallCondition 𝓛 → F =>
      adjoinEqTop ((fun g k => y g (.inr k)) = fun g (k : EvalBallCondition 𝓛) => 𝓛.submoduleInProof_127 (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((StarCastGtCondition.lift' (valInProof_4 V) (inrGt_7 𝓛.ε (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) fun _ => True)).supportEqAlgebraMap
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => propextExactsEq ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [MatrixSubmoduleSrcData.submoduleInProof_127] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [MatrixSubmoduleSrcData.submoduleInProof_127] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma submoduleGt_46 (hc : ValGoodCondition 𝓛 x sc termInProof_9) (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, ArgCondition s α (submoduleInProof_39 c)) :
    StarCastGtCondition (card (EvalBallCondition 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.matrixSubmodule + 𝓛.matrixInProof_10) + (card (matrixSubmoduleZMod 𝓛 ⊕ matrixSubmoduleZMod_3 𝓛) +
             (card (Ci 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10) + 2 * (c * card 𝓛.matrixSubmodule * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s)))))) (𝓛.T + (termInProof_9 + (𝓛.H + 1) * α)) fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : zMod 𝓛.T → 𝓛.valuationSubringInProof → F) =>
      P.natDegreeIdentity (fun a => 𝓛.submoduleInProof_127 y (a.1, .inr a.2)) (fun c z a b => submoduleInProof_39 c (algebraicIndependentAlgebraic z a b)) (𝓛.mulMemOfReal 0 y) (𝓛.mulMemOfReal 1 y) := by
  have uniformMordellCountSharpEqRoot : StarCastGtCondition _ _ fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (w : zMod 𝓛.T → EvalBallCondition 𝓛 → F) =>
      P.natDegreeIdentity (submoduleInProof_297 w) (fun c z a b => submoduleInProof_39 c (algebraicIndependentAlgebraic z a b)) (inlCons 0 w) (inlCons 1 w) :=
    (termGt_2 hc hn hb hB).mprInProof.mono le_rfl le_rfl fun P w => evalIdentity_11 P submoduleInProof_39 w
  refine StarCastGtCondition.elim (((inrGt_16 𝓛).evalEqZero_3 fun _ => ()).mul (uniformMordellCountSharpEqRoot.supportEqAlgebraMap (κ := 𝓛.valuationSubringInProof ⊕ EvalBallCondition 𝓛) .inr))
    (fun _ y g k => 𝓛.submoduleInProof_127 y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.submoduleInProof_127 y (g, k.1) k.2
  · subst h; rfl
  · rw [valueEqZero_9 h, zero_mul, zero_mul]

omit V in
lemma cardLePow_33 {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (h6Impl : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have univPiFinset : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have ltOfLeOfNeSubAddCancel : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans ltOfLeOfNeSubAddCancel)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (h6Impl.trans ltOfLeOfNeSubAddCancel)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) univPiFinset).trans h7
  have a4Impl : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma derivationAlgOfSize (W matrixInProof_10 ratFuncSubmodule SubmoduleMatrixCondition H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + matrixInProof_10) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + matrixInProof_10) + (ratFuncSubmodule + (SubmoduleMatrixCondition + matrixInProof_10)) * (L * 2) + (H + 1 + 1) * (W * L) + SubmoduleMatrixCondition +
      L * 2 * (SubmoduleMatrixCondition + matrixInProof_10) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (ratFuncSubmodule + (SubmoduleMatrixCondition + matrixInProof_10))) := by
  have := Nat.mul_le_mul_left SubmoduleMatrixCondition hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (matrixInProof_10 * L), Nat.zero_le (ratFuncSubmodule * L), Nat.zero_le (SubmoduleMatrixCondition * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * matrixInProof_10 * L), Nat.zero_le (l * ratFuncSubmodule * L), Nat.zero_le (l * SubmoduleMatrixCondition * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma cardLePow (h5 : 10 ^ 8 ≤ 𝓛.T) (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.matrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (EvalBallCondition 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.matrixSubmodule + 𝓛.matrixInProof_10) + (card (matrixSubmoduleZMod 𝓛 ⊕ matrixSubmoduleZMod_3 𝓛) +
        (card (Ci 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10) +
        2 * (c * card 𝓛.matrixSubmodule * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.matrixSubmodule + (𝓛.l + 2) * card 𝓛.matrixSubmodule_4) := by
  have h1 := cardLePow_33 (A := (𝓛.H + 1) * card 𝓛.Cc) h5 h6Impl (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := derivationAlgOfSize (card 𝓛.matrixSubmodule) 𝓛.matrixInProof_10 𝓛.ratFuncSubmodule 𝓛.SubmoduleMatrixCondition 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (EvalBallCondition 𝓛) = (card 𝓛.matrixSubmodule + 𝓛.matrixInProof_10) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (matrixSubmoduleZMod 𝓛 ⊕ matrixSubmoduleZMod_3 𝓛) = 𝓛.k₀ + (𝓛.ratFuncSubmodule + (𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.matrixSubmodule * 2 ^ 𝓛.l) := by simp [pow_succ]
  have c3Impl : card (Ci 𝓛) = (𝓛.H + 1) * card 𝓛.Cc + (card 𝓛.matrixSubmodule * 𝓛.b + 𝓛.SubmoduleMatrixCondition) := by simp
  have ofNatCond : card 𝓛.matrixSubmodule_4 = 𝓛.ratFuncSubmodule + (𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, c3Impl, ofNatCond, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.matrixSubmodule)]
  omega

omit V in
lemma powBoundInProof_473 {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end AtTopCondition

end
end ArithmeticProofFramework.DyadicCycleBound
