module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.SubmoduleGt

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
set_option maxRecDepth 8000
variable {l a n cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin a) (cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F)
abbrev CoeffConstantZeroCondition (cardFactorial l a n : ℕ) := Fin cardFactorial ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def toExtInProof_2 (cardFactorial_24 : Fin cardFactorial → F) (sh : Fin a × Fin l → F) (u : Fin a → submoduleInProof_6 l) : submoduleInProof_3 :=
  ∏ k, if cardFactorial_24 = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def ElimZeroCondition {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma elimIdentity_26 {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : ElimZeroCondition (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [ElimZeroCondition, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {matrixSubmoduleZMod_3 subInProof_46 : Type} [Fintype matrixSubmoduleZMod_3] [Fintype subInProof_46]
def subringInProof_10 (morSubalgebraEndGt : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → F) (totalDegreeIffEval : subInProof_46 → Fin n → F) (w : subInProof_46 → submoduleInProof_6 l) : submoduleInProof_3 :=
  ∑ u : matrixSubmoduleZMod_3 × Fin a → submoduleInProof_6 l, adjoinEqTop (ElimZeroCondition (Sum.elim (fun j k => morSubalgebraEndGt j.1 (.inr (.inr (j.2, k)))) totalDegreeIffEval) (Sum.elim u w)) *
    ∏ j, toExtInProof_2 e cd (fun k => morSubalgebraEndGt j (.inl k)) (fun k => morSubalgebraEndGt j (.inr (.inl k))) fun r => u (j, r)

private lemma submoduleGtToExt_2 [Val] {ι : Type} {s : ℕ} (h : ∀ k, submoduleBinaryPolynomial s (𝓜.base k)) (cardFactorial_24 : Fin cardFactorial → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → zMod l → ι) :
    submoduleInProof_14 (card 𝓜.intermediateFieldInProof_6 + (card 𝓜.intermediateFieldInProof_6 * (5 * cardFactorial + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.intermediateFieldInProof_6 * (10 * s))))) fun x =>
      toExtInProof_2 e cd (fun k => x (cardFactorial_24 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have hCardIdentity_88 := submoduleInProof_4.submoduleCard_2 (g := fun (x : ι → F) k => adjoinEqTop ((fun i => x (cardFactorial_24 i)) = cd k)) fun k => submoduleGt_33 cardFactorial_24 (cd k)
  have args := submoduleInProof_4.productSubmodules fun r => submoduleGtAdd_2 (ι := ι ⊕ 𝓜.intermediateFieldInProof_6) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := submoduleGtProd fun k => actOutMatrix ((ι ⊕ 𝓜.intermediateFieldInProof_6) ⊕ Fin a × zMod l) _ _ _ (CompCondition.existsArithmeticAbelianHeights (.inl (.inr k)))
    (submoduleGt_5 (h k) fun p => .inr (e k p.1, p.2))
  refine (hCardIdentity_88.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [toExtInProof_2, Sum.elim_inl, Sum.elim_inr, pIff]

private lemma submoduleGtToExt [Val] {ι : Type} {s q : ℕ} (h : ∀ k, submoduleBinaryPolynomial s (𝓜.base k)) (cardFactorial_24 : Fin cardFactorial → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → zMod l → ι) (h2 : card 𝓜.intermediateFieldInProof_6 + cardFactorial ≤ q) (h3 : a + 999 ≤ q)
    (h3Impl : 1000 ≤ q) (h4 : l ≤ q) (h6Impl : 2 ^ l ≤ s) : submoduleInProof_14 (s * q ^ 25) fun x =>
      toExtInProof_2 e cd (fun k => x (cardFactorial_24 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine submoduleInProof_27 (submoduleGtToExt_2 e cd h cardFactorial_24 sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * cardFactorial + 1 ≤ q ^ 2 := by nlinarith
  have hCardIdentity_88 : card 𝓜.intermediateFieldInProof_6 + card 𝓜.intermediateFieldInProof_6 * (5 * cardFactorial + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (powBoundInProof_46 (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma submoduleGtSubring [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, submoduleBinaryPolynomial s (𝓜.base k))
    (morSubalgebraEndGt : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → ι) (totalDegreeIffEval : subInProof_46 → Fin n → ι) (w : subInProof_46 → zMod l → ι) (hi : card matrixSubmoduleZMod_3 ≤ N) (ho : card subInProof_46 ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.intermediateFieldInProof_6 + cardFactorial ≤ q) (h3 : a + 999 ≤ q)
    (h3Impl : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (h6Impl : 2 ^ l ≤ s) : submoduleInProof_14 (N * (s * q ^ 50)) fun x =>
      subringInProof_10 e cd (fun j k => x (morSubalgebraEndGt j k)) (fun j k => x (totalDegreeIffEval j k)) fun j k => x (w j k) := by
  have rangeBiUnion : card (Option (matrixSubmoduleZMod_3 × Fin a ⊕ subInProof_46)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := consMvPolynomial (ι ⊕ (matrixSubmoduleZMod_3 × Fin a) × zMod l) _ (Fin n) (zMod l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (morSubalgebraEndGt j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (totalDegreeIffEval j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (rangeBiUnion.trans hσ)
    (by rintro (_ | _ | _) _; exacts [CompCondition.const _, CompCondition.existsArithmeticAbelianHeights _, CompCondition.existsArithmeticAbelianHeights _])
    (by rintro (_ | _ | _) _; exacts [CompCondition.const _, CompCondition.existsArithmeticAbelianHeights _, CompCondition.existsArithmeticAbelianHeights _])
  have hInlIdentity_26 := submoduleGtProd fun j => submoduleGtToExt (ι := ι ⊕ (matrixSubmoduleZMod_3 × Fin a) × zMod l) e cd h (fun k => .inl (morSubalgebraEndGt j (.inl k)))
    (fun k => .inl (morSubalgebraEndGt j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 h3Impl h4 h6Impl
  refine (submoduleCard (cons.mul hInlIdentity_26)).mono ?_ fun x => by rw [subringInProof_10, ← sumIdentity_10]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have hLeReflIdentity_2 := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma toExtIdentity_3 (hc : cd.Injective) (cardFactorial_24 sh u) :
    toExtInProof_2 e cd cardFactorial_24 sh u = 1 ∨ ∃ k x, toExtInProof_2 e cd cardFactorial_24 sh u = 𝓜.base k x := by
  by_cases h : ∃ k, cardFactorial_24 = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [toExtInProof_2, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma subringInProof_290 {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, CoeffSupportCondition lo hi (𝓜.base k x)) (morSubalgebraEndGt : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → F)
    (totalDegreeIffEval : subInProof_46 → Fin n → F) (w : subInProof_46 → submoduleInProof_6 l) : CoeffSupportCondition lo hi (subringInProof_10 e cd morSubalgebraEndGt totalDegreeIffEval w) := by
  refine CoeffSupportCondition.mprInProof fun u _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun j _ => ?_)
  rcases toExtIdentity_3 e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [SignTypeExactsCondition.ackMembership.epImpl, h k x]

private lemma subringLeCard_2 {D finsuppAntidiagIffDegree : ℕ} (hc : cd.Injective) (h : ∀ k x, idealEqLog D (𝓜.base k x) ≤ 2 ^ finsuppAntidiagIffDegree)
    (morSubalgebraEndGt : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → F) (totalDegreeIffEval : subInProof_46 → Fin n → F) (w : subInProof_46 → submoduleInProof_6 l) :
    idealEqLog D (subringInProof_10 e cd morSubalgebraEndGt totalDegreeIffEval w) ≤ 2 ^ (card matrixSubmoduleZMod_3 * (a * 2 ^ l + finsuppAntidiagIffDegree)) := by
  have hToExtIdentity_6 : ∀ cardFactorial_24 sh u, idealEqLog D (toExtInProof_2 e cd cardFactorial_24 sh u) ≤ 2 ^ finsuppAntidiagIffDegree := fun cardFactorial_24 sh u => by
    rcases toExtIdentity_3 e cd hc cardFactorial_24 sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [oneIdentity_84.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : matrixSubmoduleZMod_3 → submoduleInProof_3), (∀ j, idealEqLog D (f j) ≤ 2 ^ finsuppAntidiagIffDegree) →
      idealEqLog D (adjoinEqTop p * ∏ j, f j) ≤ 2 ^ (card matrixSubmoduleZMod_3 * finsuppAntidiagIffDegree) := fun p f hf =>
    calc _ ≤ idealEqLog D (adjoinEqTop p) * idealEqLog D (∏ j, f j) := mulLeCard
      _ ≤ 1 * ∏ _j : matrixSubmoduleZMod_3, (2 : ℝ) ^ finsuppAntidiagIffDegree := mul_le_mul (oneBound_3 p)
          ((prodBound _ _).trans (prod_le_prod₀ (fun j _ => valueNonneg _ _) fun j _ => hf j))
          (valueNonneg _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (sumBound_2 _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => hToExtIdentity_6 _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma oneIdentity_118 (h0 : ∀ k, cd k ≠ 0) : subringInProof_10 e cd (0 : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → F) (0 : subInProof_46 → Fin n → F) 0 = 1 := by
  have hToExtIdentity_5 : ∀ sh u, toExtInProof_2 e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have zeroLocusGt : ∀ u : matrixSubmoduleZMod_3 × Fin a → submoduleInProof_6 l, ElimZeroCondition (Sum.elim (fun (_ : matrixSubmoduleZMod_3 × Fin a) (_ : Fin n) => (0 : F)) (0 : subInProof_46 → Fin n → F))
      (Sum.elim u (0 : subInProof_46 → submoduleInProof_6 l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [subringInProof_10, Pi.zero_apply, hToExtIdentity_5, zeroLocusGt]
  exact (sumIdentity_4 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev lstCardFactorial_2 := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev lstCardFactorial := Σ p : lstCardFactorial_2 J M, Fin (2 ^ p.1.1 * 1)
abbrev Lst (cardFactorial l a : ℕ) := lstCardFactorial_2 J M × Bool × Fin (2 ^ J * γ + 1) × CoeffConstantZeroCondition cardFactorial l a J
end
noncomputable section
variable {l a cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F) (J M γ : ℕ)
def submoduleInProof_138 (x : Lst J M γ cardFactorial l (a + 1) ⊕ lstCardFactorial J M × zMod l → F) : submoduleInProof_3 :=
  ∏ p : lstCardFactorial_2 J M, subringInProof_10 e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sumEqPow_9 (h : J ≤ M) (t : ℕ) : ∑ p : lstCardFactorial_2 J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma cardEqPow_7 (h : J ≤ M) : card (lstCardFactorial J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using sumEqPow_9 h 1
lemma cardLeCardFactorial (h : J ≤ M) :
    card (Lst J M γ cardFactorial l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (cardFactorial + a * (l + J)) := by
  have maximalIdealEqLog : card (lstCardFactorial_2 J M) ≤ card (lstCardFactorial J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← cardEqPow_7 h]
  exact Nat.mul_le_mul maximalIdealEqLog (by simp [mul_assoc, mul_add a])
lemma submoduleEqOne_2 (h0 : ∀ k, cd k ≠ 0) : submoduleInProof_138 e cd J M γ 0 = 1 := prod_eq_one fun p _ => oneIdentity_118 e cd h0
theorem submoduleInProof_271 [Val] {s q : ℕ} (h : ∀ k, submoduleBinaryPolynomial s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.intermediateFieldInProof_6 + cardFactorial ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (h6Impl : 2 ^ l ≤ s) :
    submoduleInProof_14 ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (submoduleInProof_138 e cd J M γ) := by
  have : Nonempty (Lst J M γ cardFactorial l (a + 1) ⊕ lstCardFactorial J M × zMod l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have hJImpl : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have logBound : ∀ p : lstCardFactorial_2 J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (subInProof_7 (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine submoduleInProof_27 (submoduleInProof_14.prodMemCard fun p : lstCardFactorial_2 J M => submoduleGtSubring e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (logBound p) (by nlinarith) h2 (by omega) (by omega) h4 hJImpl h6Impl) ?_
  simp only [mul_assoc (2 ^ _) γ, sumEqPow_9 hM, mul_assoc _ γ, le_refl]
theorem submoduleBound_21 {D finsuppAntidiagIffDegree lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, idealEqLog D (𝓜.base k x) ≤ 2 ^ finsuppAntidiagIffDegree ∧ CoeffSupportCondition lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : idealEqLog D (submoduleInProof_138 e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + finsuppAntidiagIffDegree)) ∧
      CoeffSupportCondition lo hi (submoduleInProof_138 e cd J M γ x) := by
  refine ⟨(prodBound _ _).trans ?_, CoeffSupportCondition.inlMemInr fun p _ => subringInProof_290 e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => valueNonneg _ _) fun p _ => subringLeCard_2 e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, sumEqPow_9 hM, mul_assoc _ γ]

end
end ArithmeticProofFramework.DyadicCycleBound
