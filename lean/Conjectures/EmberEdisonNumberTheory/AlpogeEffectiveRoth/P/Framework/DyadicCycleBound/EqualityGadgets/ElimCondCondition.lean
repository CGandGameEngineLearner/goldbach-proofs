module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.MaskRightNeZeroOfMul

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

namespace mvPowerSeries_6
variable {n J z : ℕ}

def existsNumberFieldFinrank (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev snocLast (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def condInProof_5 (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma encEqA {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => mvPolynomialIdentity_6 n ((existsNumberFieldFinrank l).symm y), fun a => existsNumberFieldFinrank l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [mvPolynomialIdentity_6]
  · by_cases hr : r < l
    · simp [mvPolynomialIdentity_6, hr]
    · simp [mvPolynomialIdentity_6, hr, ha r hr]

def inlCond (n p : ℕ) (ch : Option Bool) (e : snocLast n) : F := adjoinEqTop (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < condInProof_5 n p b)
def inrInProof_22 (n : ℕ) (ch : Option Bool) (e : snocLast n) : F := adjoinEqTop (ch = none ∧ ∃ k, e.1 = .inr k)

lemma inlCondLeCond (p : ℕ) (b : Bool) : wt (inlCond n p (some b)) ≤ condInProof_5 n p b := by
  refine (card_le_card_of_injOn (t := range (condInProof_5 n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' heImpl k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@pIff Val.aevalEqZero_2 _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, k1Impl, -⟩ := (@pIff Val.aevalEqZero_2 _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, k2Impl, -⟩ := (@pIff Val.aevalEqZero_2 _).1 (mem_filter.1 heImpl).2
    exact Prod.ext (k1Impl.trans k2Impl.symm) (Fin.ext k)
lemma inlCondEqZero (p : ℕ) : wt (inlCond n p none) = 0 := by simp [wt, inlCond]
lemma inrEqZero_7 (b : Bool) : wt (inrInProof_22 n (some b)) = 0 := by simp [wt, inrInProof_22]
lemma inrLeMul_5 : wt (inrInProof_22 n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' heImpl k => ?_).trans_eq (by simp)
  obtain ⟨-, a, k1Impl⟩ := (@pIff Val.aevalEqZero_2 _).1 (mem_filter.1 he).2
  obtain ⟨-, b, k2Impl⟩ := (@pIff Val.aevalEqZero_2 _).1 (mem_filter.1 heImpl).2
  simp only [k1Impl, k2Impl, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [k1Impl, k2Impl, k.1]) k.2

lemma signTypeSubmodule {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : SignTypeCondition (weierstrassCurveSubmodule := fun _ => X) resultantIffRoots ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (snocLast n → F) → SignType, ∀ x, (t x : submoduleInProof_3) =
      ∑ d : Fin 4 → snocLast n → F, adjoinEqTop (MaskCondition (inlCond n p) d) * ∏ v, (T v (x v) (d v) : submoduleInProof_3) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have hLdNonneg : ∀ s, ld s = condInProof_5 n p (normLeC s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 e3Impl using fun s => encEqA (n := n) (l := ld s) (by
    rw [hLdNonneg]; cases normLeC s <;> simp [condInProof_5, hp])
  let matrixLePow_4 : snocLast n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < condInProof_5 n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, matrixLePow_4 e → d e = 0 then A v x fun s => dec s fun r => d (.inl (normLeC s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : submoduleInProof_3) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : submoduleInProof_3) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (condInProof_2 v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, condEqS] using congrFun₂ k (zMod_7 s) (.inl (normLeC s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra hNeInProof
    have hc := prodIdentityIndep (left_ne_zero_of_mul hNeInProof)
    have hz : ∀ v e, matrixLePow_4 e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hNeInProof) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (zMod_7 s) (.inl (normLeC s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (zMod_7 s) (.inl (normLeC s), r)) s = fun r => d (zMod_7 s) (.inl (normLeC s), r) :=
      fun s => e3Impl s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← hLdNonneg])
    simp only [Sum.elim_inl, k, condEqB]
    by_cases hr : r < condInProof_5 n p b
    · refine hc (some b) _ (oneIdentity_2 ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := condEqS (condInProof_2 v b)
      rwa [condEqB] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [oneIdentity_2, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (condInProof_2 v (normLeC s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, resultantIffRoots s b = v) → condInProof_2 v (normLeC s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [hLdNonneg, condEqB]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@pIff Val.aevalEqZero_2 _).1 hm
      exact congrArg (H y · r) hl

def signType_8 (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : snocLast n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma inrEqMono (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → snocLast n → F, adjoinEqTop (MaskCondition (inrInProof_22 n) d) * ∏ v, mono i (signType_8 f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [oneIdentity_2, one_mul]
    · simp [signType_8, Fin.prod_univ_four, monoEqSubmodule_2]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra hNeInProof
    have hc := prodIdentityIndep (left_ne_zero_of_mul hNeInProof)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul hNeInProof) v (mem_univ _)
    simp only [signType_8, monoIdentity_4] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (prodIdentityIndep (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (oneIdentity_2 ⟨rfl, k, rfl⟩) v k trivial).trans ((prodIdentityIndep (left_ne_zero_of_mul (hz k))).2 r)

def elimInr_19 (st : BsImpl J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => adjoinEqTop (∃ a, st = .inr (some (c, a)))) fun b => cond b (adjoinEqTop (∃ j, st = .inl j)) (adjoinEqTop (st = .inr none))
def ElimCondCondition (κ : ℕ) (s : addMonoidAlgebra) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma elimInrIff_2 {Bl : Type} [Fintype Bl] (κ : ℕ) (s : addMonoidAlgebra) (st : Bl → BsImpl J z) :
    (∀ k, ElimCondCondition κ s k (wt fun b => elimInr_19 (st b) k)) ↔ CharZeroCondition_4 κ s st := by
  have h1 : ∀ c, (wt fun b => elimInr_19 (st b) (.inl c)) = mulEqZero st c := fun c => by
    simp only [wt, mulEqZero, elimInr_19, Sum.elim_inl, @pIff Val.aevalEqZero_2]
  have h2 : (wt fun b => elimInr_19 (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, elimInr_19, @pIff Val.aevalEqZero_2]
  have h3 : (wt fun b => elimInr_19 (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, elimInr_19, @pIff Val.aevalEqZero_2]
  rcases s with _ | _ | _ <;>
    simp only [ElimCondCondition, CharZeroCondition_4, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma isRightLeMul {Bl : Type} [Fintype Bl] {κ : ℕ} {st : Bl → BsImpl J z} (h : CharZeroCondition_4 κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold mulEqZero at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have h6Impl := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e h6Impl
  · fin_cases c <;> simp_all

theorem existsDenCof {B : FamElimInrDepNilData (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : MaskedFourVertexModel (BsImpl J z) (snocLast n) (Fin 3 ⊕ Bool) (Fin n), S.flag = elimInr_19 ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => existsNumberFieldFinrank n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => signTypeSubmodule (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => existsNumberFieldFinrank n (x v) then (1, 0) else (0, 0)) fun d => B.signType lo hi d.1 d.2 fun v => existsNumberFieldFinrank n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, FamElimInrDepNilData.signType, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => inlCond n (p j)) fun _ => inrInProof_22 n, elimInr_19, fun v => Sum.elim
    (fun j x d => (T j v (existsNumberFieldFinrank n x) d, if v = 0 then -B.h j else 0)) fun o => signType_8 (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [MaskedFourVertexModel.term, FamElimInrDepNilData.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [monoEqSubmodule i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, monoEqSubmodule_2]
    · refine (inrEqMono i (f o) x).trans ?_
      rcases o with _ | d
      · exact (monoIdentity_4 ..).trans (by rw [monoEqSubmodule_2]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (inlCondLeCond _ false) (inlCondLeCond _ true)).trans (by simp only [condInProof_5, cond]; omega)
    · simp [inrEqZero_7]
  · rintro (j | o)
    · exact (inlCondEqZero _).le
    · exact inrLeMul_5
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, signType_8]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end mvPowerSeries_6
end
end ArithmeticProofFramework.DyadicCycleBound
