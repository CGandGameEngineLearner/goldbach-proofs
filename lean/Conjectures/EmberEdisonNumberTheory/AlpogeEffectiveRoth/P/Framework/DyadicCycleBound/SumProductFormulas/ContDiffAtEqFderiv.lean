module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ArgTag
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.Step

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def submatrixEqMul (u : Fin n ⊕ K → F) : ℕ := normedFieldEqNorm fun i => u (.inl i)
def mulIdentity_5 (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ submatrixEqMul u < submatrixEqMul v then u else v
def contDiffAtEqFderiv (u : Fin n ⊕ K → F) := toLex (submatrixEqMul u, Fintype.equivFin _ u)
lemma iffOfLexMulIdentity {u v : Fin n ⊕ K → F} : contDiffAtEqFderiv u = contDiffAtEqFderiv v ↔ u = v :=
  ⟨fun h => by simpa [contDiffAtEqFderiv] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
lemma mulIdentityIdentity_4 {u} (l : zMod u × Fin u) (it : zMod u → Fin n ⊕ K → F)
    (h : ∀ p, submatrixEqMul (it p) = submatrixEqMul (it (p + l.1)) → it p = it (p + l.1)) :
    minMax_3 l (fun p => contDiffAtEqFderiv (it p)) = fun p => contDiffAtEqFderiv (mulIdentity_5 (p l.2 = 0) (it p) (it (p + l.1))) := by
  ext1 p
  have := h p
  simp only [minMax_3, mulIdentity_5]
  rcases lt_trichotomy (submatrixEqMul (it p)) (submatrixEqMul (it (p + l.1))) with k | k | k
  · have : contDiffAtEqFderiv (it p) ≤ contDiffAtEqFderiv (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e : p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have : contDiffAtEqFderiv (it (p + l.1)) ≤ contDiffAtEqFderiv (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k' : ¬ submatrixEqMul (it p) < submatrixEqMul (it (p + l.1)) := k.not_gt
    by_cases e : p l.2 = 0 <;> simp [-not_lt, *]

lemma iffAIdentity {a : F} {p : Prop} : a = adjoinEqTop p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, aIdentity_14]⟩

lemma mulIdentityIdentity_3 {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : CompCondition b) (hu : ∀ k, CompCondition (u · k))
    (hvImpl : ∀ k, CompCondition (v · k)) (ho : ∀ k, CompCondition (o · k)) : submoduleInProof_14 (13 * (n + card K + 1)) fun x =>
      adjoinEqTop ((submatrixEqMul (u x) = submatrixEqMul (v x) → u x = v x) ∧ o x = mulIdentity_5 (b x = 0) (u x) (v x)) := by
  have w : ∀ t, CompCondition fun x : ι ⊕ Fin 4 → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  have c := fun (c : F) t => DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 n (fun i => (hu (.inl i)).supportEqAlgebraMap Sum.inl)
    (fun i => (hvImpl (.inl i)).supportEqAlgebraMap Sum.inl) (CompCondition.const c) (w t)
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3 (c 0 0) (submoduleGt_3 (c 1 1) (submoduleGt_3
    (submoduleGt_2 (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (submoduleGt_2 (w 0) (hb.supportEqAlgebraMap Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (submoduleGt fun k => submoduleGt_3
      (submoduleGt_2 (w 2) ((hu k).supportEqAlgebraMap Sum.inl) ((hvImpl k).supportEqAlgebraMap Sum.inl) fun a b c => a = 1 → b = c) (submoduleGt_3
      (submoduleGt_2 (w 3) ((ho k).supportEqAlgebraMap Sum.inl) ((hu k).supportEqAlgebraMap Sum.inl) fun a b c => a = 1 → b = c)
      (submoduleGt_2 (w 3) ((ho k).supportEqAlgebraMap Sum.inl) ((hvImpl k).supportEqAlgebraMap Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![adjoinEqTop (submatrixEqMul (u x) < submatrixEqMul (v x)), adjoinEqTop (submatrixEqMul (u x) ≤ submatrixEqMul (v x)), adjoinEqTop (submatrixEqMul (u x) = submatrixEqMul (v x)),
      adjoinEqTop (b x = 0 ↔ submatrixEqMul (u x) < submatrixEqMul (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, mulIdentity_5]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, iffAIdentity, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ submatrixEqMul (u x) < submatrixEqMul (v x)) ∧ (_ ↔ submatrixEqMul (u x) < submatrixEqMul (v x) ∨ submatrixEqMul (u x) = submatrixEqMul (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize submatrixEqMul (u x) = A, submatrixEqMul (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind

lemma submoduleEqOfLex {T σ : ℕ} (ly : List (zMod (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → zMod σ → Fin n ⊕ K → F), (∀ q k, CompCondition (it · q k)) → ∃ Θ : (zMod T → ι → F) → submoduleInProof_3,
    subalgebraInProof_7 (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = adjoinEqTop (ValuationSubringEquivPermToLexData (fun a => (ofLex a).1) ly fun p =>
        contDiffAtEqFderiv (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, submoduleArgProdGt.loc oneGt, fun x _ => by simp [ValuationSubringEquivPermToLexData]⟩
  | cons l leCiSupBddAboveRangeLe ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (zMod σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => CompCondition.existsArithmeticAbelianHeights _
    let a : zMod T := fun i => l.1 (i.castAdd σ)
    let a' : zMod σ := fun i => l.1 (i.natAdd T)
    have z : CompCondition fun x : zMod T × (ι ⊕ Option (zMod σ × (Fin n ⊕ K))) → F => x (0, .inr none) := CompCondition.existsArithmeticAbelianHeights _
    refine ⟨_, submoduleArg (elimGt_2 (matrixIdentity_25 (prodGt_3 (submoduleGt_3 (submoduleGt_2 z z z fun a _ _ => a = 0)
      (submoduleGt fun q : zMod σ => mulIdentityIdentity_3 (b := fun x => Fin.append (fun i => x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).supportEqAlgebraMap fun i => (0, .inl i)) (fun k => (hi (q + a') k).supportEqAlgebraMap fun i => (a, .inl i))
      fun k => CompCondition.existsArithmeticAbelianHeights (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [CompCondition.existsArithmeticAbelianHeights _, z.map fun _ => _]
    · have : 0 < 2 ^ σ := by positivity
      simp; nlinarith
    have h3 := fun b : zMod T → Option (zMod σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, prodIdentity, mulIdentity_11, add_zero, Sum.elim_inl, Sum.elim_inr, hx, ValuationSubringEquivPermToLexData, iffOfLexMulIdentity]
    have ap : ∀ p : zMod (T + σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine DyadicCycleBound.submoduleSubmoduleGt_5.sumEqCountP (fun g o => o.elim 0 fun o =>
      mulIdentity_5 (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g + a)) (o.1 + a')) o.2) fun b =>
      ⟨fun ⟨k1Impl, k2Impl⟩ => ?_, fun ⟨k1Impl, k2Impl, k3⟩ => ?_⟩
    · have k3 := fun p : zMod (T + σ) => (k1Impl fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (k3 p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(k1Impl g).1, congrFun ((k1Impl g).2 q).2 k]
      · rw [mulIdentityIdentity_4 l _ fun p => (k3 p).1]
        convert k2Impl using 3 with p
        rw [(k3 p).2, ap]; rfl
    · subst k1Impl
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := k2Impl (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [mulIdentityIdentity_4 l _ k2Impl] at k3
        convert k3 using 3 with p
        simp only [Option.elim, ap]; rfl

theorem tagIsEmptyOrNonempty : TagCardCondition_2 := fun ι J submoduleSubmonoidEnd Kv _ _ _ σ T ad tag val hJImpl ht hvImpl => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, submoduleArgProdGt.loc oneGt, fun x _ => by simp⟩
  have hp : 0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ ≤ σ, card J ≤ 2 ^ τ ∧ 2 ^ τ ≤ 2 * card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow hJImpl, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega : card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self 2 h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩ : Nonempty (J ↪ zMod τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : zMod τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := submoduleInProof_134.existsSConditionSubmodule (T + τ)
  let q := (Fintype.equivFin submoduleSubmonoidEnd).symm
  obtain ⟨Θ, k1Impl, k2Impl⟩ := submoduleEqOfLex ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, hvImpl _ _])
  refine ⟨Θ, submoduleArgProdGt.mono k1Impl ?_, fun x hx => (k2Impl x hx).trans (propextExactsEq ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card submoduleSubmonoidEnd + card Kv + 1) h3,
      Nat.mul_pos hp (by omega : 0 < card submoduleSubmonoidEnd + card Kv + 1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [iffOfLexMulIdentity]
  simp only [contDiffAtEqFderiv, ofLex_toLex, submatrixEqMul, Sum.elim_inl, Comp.injectiveInProof.eq_iff, hd.forall]
  have : ∀ u v : submoduleSubmonoidEnd → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)

theorem tagNofun : TagCardCondition := fun ι J submoduleSubmonoidEnd Kv _ _ _ σ tag val hJImpl ht hvImpl => by
  obtain ⟨Θ, h1, h2⟩ := tagIsEmptyOrNonempty ι J submoduleSubmonoidEnd Kv σ 0 nofun tag val hJImpl ht hvImpl
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleGt_5 (submoduleInProof_246 h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp

end
end ArithmeticProofFramework.DyadicCycleBound
