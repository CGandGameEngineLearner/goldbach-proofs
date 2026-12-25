module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.AccTerm
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev dualNumber := Fin 3 ⊕ Bool
abbrev fail {matrixInProof_2 : Type} : dualNumber ⊕ matrixInProof_2 := .inl (.inr true)

variable {J z κ : ℕ} {Bl matrixInProof_2 : Type} [Fintype Bl] [Fintype matrixInProof_2]

def maximalIdealMembership (st : BsImpl J z) (f : dualNumber) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def encardLeB (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (st : BsImpl J z) : dualNumber ⊕ matrixInProof_2 → F := Sum.elim (fun f => adjoinEqTop (maximalIdealMembership st f)) (nm st)

lemma encardBound (nm : BsImpl J z ↪ (matrixInProof_2 → F)) : (encardLeB nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma inlIff_3 (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (st : BsImpl J z) (f : dualNumber) : encardLeB nm st (.inl f) = 1 ↔ maximalIdealMembership st f :=
  @pIff Val.aevalEqZero_2 _

def distBound_5 (c : Bl → dualNumber ⊕ matrixInProof_2 → F) (f : dualNumber) : ℕ := #{b | c b (.inl f) = 1}
def elimCond_5 (κ m : ℕ) (s : addMonoidAlgebra) (f : dualNumber) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def elimCond_2 (κ m : ℕ) (s : addMonoidAlgebra) (f : dualNumber) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def ElimCondCardCondition (κ : ℕ) (s : addMonoidAlgebra) (c : Bl → dualNumber ⊕ matrixInProof_2 → F) : Prop :=
  ∀ f, elimCond_5 κ (card Bl) s f ≤ distBound_5 c f ∧ distBound_5 c f ≤ elimCond_2 κ (card Bl) s f

lemma ElimCondCardCondition.failLeMul {c : Bl → dualNumber ⊕ matrixInProof_2 → F} (h : ElimCondCardCondition κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma distBoundLeCard (c : Bl → dualNumber ⊕ matrixInProof_2 → F) (f : dualNumber) : distBound_5 c f ≤ card Bl := card_le_univ _

lemma iffDistBoundInl (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (s : addMonoidAlgebra) (st : Bl → BsImpl J z) :
    ElimCondCardCondition κ s (fun b => encardLeB nm (st b)) ↔ CharZeroCondition_4 κ s st := by
  have e1 : ∀ c, distBound_5 (fun b => encardLeB nm (st b)) (.inl c) = mulEqZero st c := fun c => by
    simp only [distBound_5, mulEqZero, inlIff_3]; convert rfl; rfl
  have e2 : distBound_5 (fun b => encardLeB nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [distBound_5, inlIff_3, maximalIdealMembership]
  have e3Impl : card Bl ≤ distBound_5 (fun b => encardLeB nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(distBoundLeCard _ _).ge_iff_eq, distBound_5, ← card_univ, card_filter_eq_iff]
    simp [inlIff_3, maximalIdealMembership]
  have e4 : (∀ b, st b ≠ .inr none) → mulEqZero st 2 = 0 →
      distBound_5 (fun b => encardLeB nm (st b)) (.inr true) ≤ mulEqZero st 0 + mulEqZero st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [mulEqZero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [inlIff_3, mem_filter, mem_univ, true_and, maximalIdealMembership, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := distBoundLeCard fun b => encardLeB nm (st b)
  have analyticAtInProof := l (.inl 0); have l1 := l (.inl 1); have l2Impl := l (.inl 2)
  have expLeNorm := l (.inr true); have logLeMul := l (.inr false)
  rw [e1] at analyticAtInProof l1 l2Impl
  rcases s with _ | _ | _ <;>
    simp only [ElimCondCardCondition, CharZeroCondition_4, elimCond_5, elimCond_2, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, e3Impl, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := e4 h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, logLeMul, h.1, expLeNorm⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, expLeNorm⟩⟩

lemma matrixInProof_349 (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (s : addMonoidAlgebra) (T : Bl → (dualNumber ⊕ matrixInProof_2 → F) → submoduleInProof_3)
    (hT : ∀ b c, (¬ ∃ st, encardLeB nm st = c) → T b c = 0) :
    ∑ c : Bl → dualNumber ⊕ matrixInProof_2 → F, adjoinEqTop (ElimCondCardCondition κ s c) * ∏ b, T b (c b) =
      ∑ st : Bl → BsImpl J z, adjoinEqTop (CharZeroCondition_4 κ s st) * ∏ b, T b (encardLeB nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : Bl → BsImpl J z) b => encardLeB nm (st b))
    (fun a b h => funext fun i => encardBound nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra hNeInProof
    have : ∀ b, ∃ st, encardLeB nm st = c b := fun b => by
      by_contra h
      exact hNeInProof (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [propextExactsEq (iffDistBoundInl nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma submoduleGtAct_5 {w : ℕ} {act : (ι → F) → Bl → F} (ha : ∀ j, CompCondition (act · j)) (hw : card Bl < 2 ^ (w + 1))
    (lo hi : ℕ) : submoduleInProof_14 (40 * (card Bl + 1) * (w + 1)) fun x =>
      adjoinEqTop (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card Bl
  · refine (submoduleGt_3 (submoduleGtAddBound_2 (n := card Bl - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (submoduleGtAddBound_2 (n := min hi (card Bl)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => propextExactsEq ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases aIdentity_3 (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : Bl → F, addBound_2 (a · = 1) (card Bl) = #{b | a b = 1} := fun a => by rw [addBoundIdentity]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (submoduleGt_2 (CompCondition.const 0) (CompCondition.const 0) (CompCondition.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => propextExactsEq ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma submoduleGt_43 {w : ℕ} {c : (ι → F) → Bl → dualNumber ⊕ matrixInProof_2 → F} (hc : ∀ j k, CompCondition (c · j k)) (hw : card Bl < 2 ^ (w + 1))
    (s : addMonoidAlgebra) : submoduleInProof_14 (200 * (card Bl + 1) * (w + 1)) fun x => adjoinEqTop (ElimCondCardCondition κ s (c x)) :=
  submoduleInProof_27 (submoduleGt fun f : dualNumber => submoduleGtAct_5 (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma submoduleGtMono {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.SrcCompatAevalIffTgtData j φ → ∀ t, submoduleInProof_14 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let selImpl : T → T → F := fun t => Pi.single t 1
  have hs : selImpl.Injective := fun t t' h => by
    by_contra hNeInProof
    simpa [selImpl, hNeInProof] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun selImpl fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.SrcCompatAevalIffTgtData j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine submoduleInProof_40 (submoduleInProof_14.matrixEqAeval hV (g := fun u => Sum.elim (selImpl t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [CompCondition.const _, CompCondition.existsArithmeticAbelianHeights _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
