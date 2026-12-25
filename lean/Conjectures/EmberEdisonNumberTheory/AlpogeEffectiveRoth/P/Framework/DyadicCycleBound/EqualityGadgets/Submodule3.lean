module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ComapEqValuation
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ExtendSupp

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : AddMonoidAlgebraData} {ι : Type}

def addSubgroupInProof_44 (y : Bool × Bool × addSubgroupInProof x' w → F) : Fin 4 → addSubgroupInProof x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def submoduleInProof_410 (S : subalgebraInProof_3 D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × addSubgroupInProof x' w → F) : submoduleInProof_3 :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def submoduleInProof_398 (S : subalgebraInProof_3 D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × addSubgroupInProof x' w → F) : submoduleInProof_3 :=
  cond b (adjoinEqTop (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : subalgebraInProof_3 D i p x' w s)

lemma subgroupGtSubmodule_3 [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × addSubgroupInProof x' w → F} (hz : ∀ k, CompCondition (z · k))
    (hy : ∀ k, CompCondition (y · k)) : subgroupInProof_3 D i ((2 * x' + 3) * s) fun u => submoduleInProof_410 S c b (z u) (y u) := by
  have k : ∀ (v : Fin 4) (e : Bool), subgroupInProof_3 D i s fun u : ι ⊕ addSubgroupInProof (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.addSubgroupInProof_23 c v (fun _ => (hz _).supportEqAlgebraMap _) (fun _ => (hy _).supportEqAlgebraMap _) (fun _ => (hz _).supportEqAlgebraMap _) fun _ => .existsArithmeticAbelianHeights _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).mprInProof.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma subgroupGtSubmodule_4 (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × addSubgroupInProof x' w → F} (hz : ∀ k, CompCondition (z · k)) (hy : ∀ k, CompCondition (y · k)) :
    subgroupInProof_3 D i ((2 * x' + 3) * s) fun u => submoduleInProof_398 S h b (z u) (y u) := by
  cases b
  · refine (S.subgroupGt h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (subgroupInProof_3.fderivBound (submoduleGt_8 hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma sumIdentity_151 {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → submoduleInProof_3) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma submoduleEqAddSubgroup_4 (c : Fin (x' + 1)) (y : Bool × Bool × addSubgroupInProof x' w → F) :
    ∑ z, ∏ b, submoduleInProof_410 S c b z (fun q => y (b, q)) = hat S.P c (addSubgroupInProof_44 y) := by
  rw [hat, ← sumIdentity_151]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, submoduleInProof_410, submoduleInProof_410, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [addSubgroupInProof_44, cond, Matrix.cons_val]
  ring

lemma submoduleEqAddSubgroup_2 (h : Bool) (y : Bool × Bool × addSubgroupInProof x' w → F) :
    ∑ z, ∏ b, submoduleInProof_398 S h b z (fun q => y (b, q)) = S.G h (addSubgroupInProof_44 y) := by
  simp only [Fintype.prod_bool, submoduleInProof_398, cond, sumIdentity_4]
  rfl

lemma sumIdentity_275 {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → submoduleInProof_3) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma cutOutInWeightGtAddSubgroup_3 (P : MatrixSubmoduleGoodFailData x' w) (c : Fin (x' + 1)) : CutOutInWeightImpl (fun q : Bool × Bool × addSubgroupInProof x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (addSubgroupInProof_44 y) := by
  refine ((cutOutInWeightGtSum fun θ => cutOutInWeightGtSum fun t₀ => cutOutInWeightGtSum fun t₁ =>
    (cutOutInWeightGt_3 (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (cutOutInWeightGt_3 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (sumIdentity_275 _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma cutOutInWeightGtAddSubgroup_2 (G : (Fin 4 → addSubgroupInProof x' w → F) → submoduleInProof_3) : CutOutInWeightImpl (fun q : Bool × Bool × addSubgroupInProof x' w => q.2.1) (2 * (x' * w))
    fun y => G (addSubgroupInProof_44 y) :=
  (cutOutInWeightGt_2 (fun q : Bool × addSubgroupInProof x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    cutOutInWeightGt_3 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def elimInl_11 : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => elimInProof_36 none (e c)) fun h => elimInProof_36 (some h) e'
lemma elimInlEqAdd (c) : wt (elimInl_11 e e' (.inl c)) = 2 * c + 1 := by
  simp [elimInl_11, elimIdentity_10 none (e c).injective, elimEqZero_3]
lemma elimInlInjective : (elimInl_11 e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (elimInlEqAdd e e' c).symm.trans ((congrArg wt k).trans (elimInlEqAdd e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases tIdentity_4 k
  · cases tIdentity_4 k
  · cases tIdentity_4 k; rfl

def submoduleInProof_414 (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × addSubgroupInProof x' w → F) : submoduleInProof_3 :=
  adjoinEqTop (IsLeftCondition a θ) * comapEqValuation (elimInl_11 e e') a
    (Sum.elim (fun c => submoduleInProof_410 S c b (inrInProof_2 (e c) θ) y) fun h => submoduleInProof_398 S h b (inrInProof_2 e' θ) y)

lemma submoduleEqElim_6 (m) (y : Bool × Bool × addSubgroupInProof x' w → F) :
    ∑ θ, ∏ b, submoduleInProof_414 S e e' b (elimInl_11 e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (addSubgroupInProof_44 y)) (S.G · (addSubgroupInProof_44 y)) := by
  simp only [submoduleInProof_414, maskSubmoduleIdentity (elimInlInjective e e'), prod_mul_distrib, prodIdentity, forall_const]
  rcases m with c | h
  · exact (elimEqSum none (e c).injective fun z => ∏ b, submoduleInProof_410 S c b z fun q => y (b, q)).trans (submoduleEqAddSubgroup_4 ..)
  · exact (elimEqSum (some h) e'.injective fun z => ∏ b, submoduleInProof_398 S h b z fun q => y (b, q)).trans (submoduleEqAddSubgroup_2 ..)

lemma elimInlIdentity {b a θ y} (h : submoduleInProof_414 S e e' b a θ y ≠ 0) : IsLeftCondition a θ ∧ ∃ m, a = elimInl_11 e e' m :=
  ⟨prodIdentityIndep (left_ne_zero_of_mul h), aEqMaskSubmodule (right_ne_zero_of_mul h)⟩
lemma aEqElimInl {a} {y : Bool × Bool × addSubgroupInProof x' w → F}
    (h : ∑ θ, ∏ b, submoduleInProof_414 S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = elimInl_11 e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (elimInlIdentity S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem embeddingNonemptyOfCardLe_5 (hx : x' ≤ x) (hs : w ≤ s) : AddSubgroupSubmoduleCondition D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have inlGt : ∀ b, subgroupInProof_3 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => submoduleInProof_414 S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((subgroupGt_2 (fun _ => .existsArithmeticAbelianHeights _) fun _ => .existsArithmeticAbelianHeights _).mul (subgroupGtMaskSubmodule (s := (2 * x' + 3) * s) (fun _ => .existsArithmeticAbelianHeights _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [subgroupGtSubmodule_3 S hs c b (fun _ => .existsArithmeticAbelianHeights _) fun _ => .existsArithmeticAbelianHeights _,
        subgroupGtSubmodule_4 S hs h b (fun _ => .existsArithmeticAbelianHeights _) fun _ => .existsArithmeticAbelianHeights _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (inlGt b).1, fun b => (inlGt b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := elimInlIdentity S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(elimEqZero_3 _).trans_le zero_le_one, (elimEqOne ..).le]
  · have := S.triImpl (addSubgroupInProof_44 y)
    convert this using 1
    · simp [addSubgroupInProof_44, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sumEqMaskSubmodule (elimInlInjective e e') fun a h => aEqElimInl S e e' (right_ne_zero_of_mul h)]
      simp only [submoduleEqElim_6, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [elimInl_11, Sum.elim_inl, Sum.elim_inr, elimIff_3, sumEqElim_2]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = elimInl_11 e e' m
    swap
    · exact CutOutInWeightImpl.aevalIff.congr fun y => by_contra fun k => q (aEqElimInl S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((cutOutInWeightGtAddSubgroup_3 S.P c).mono (le_of_eq ?_)).congr fun y => submoduleEqElim_6 ..
      rw [elimInlEqAdd, show hvImpl (elimInl_11 e e' (.inl c)) = 0 from elimEqZero_3 _]
      push_cast; ring
    · refine ((cutOutInWeightGtAddSubgroup_2 (S.G h)).mono ?_).congr fun y => submoduleEqElim_6 ..
      have h1 : hvImpl (elimInl_11 e e' (.inr h)) = 1 := elimEqOne ..
      have h2 : wt (elimInl_11 e e' (.inr h)) = _ := elimIdentity_10 _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, elimEqOne, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
