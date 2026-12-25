module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → submoduleInProof_3}

omit [Val] in
lemma sumEqAdd_6 (f : (Unit → F) → submoduleInProof_3) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma addGt_87 {p : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) : submoduleInProof_14 (10 * s + 11) fun x => adjoinEqTop (¬ p x) := by
  have v : CompCondition fun x : ι ⊕ Unit → F => x (.inr ()) := .existsArithmeticAbelianHeights _
  refine (submoduleCard (submoduleIdentity_8 v (oneGt (s := 0)) ((submoduleInProof_14.val v v v fun _ _ _ => -1).mul (submoduleGt_5 h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sumEqAdd_6]
  by_cases q : p x <;> simp [q]

lemma sumIdentity_419 [Fintype J] (f : J → submoduleInProof_3) :
    ∑ e : J → F, adjoinEqTop (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * adjoinEqTop (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (adjoinEqTop p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (adjoinEqTop (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (oneIdentity_2 rfl))
  · by_contra hNeInProof
    have h1 := prodIdentityIndep (left_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof))
    obtain ⟨j, hj⟩ := not_forall.1 (prodIdentityIndep (right_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof)))
    have hj := (aIdentity_3 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [oneIdentity_2 q, q, hj]
    · rw [valueEqZero_9 q, h1 (j, k) (Ne.symm q) hj]
  · rw [oneIdentity_2, oneIdentity_2, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((oneIdentity_2 rfl).symm.trans (h j))
    · exact fun q h1 h2 => valueEqZero_9 fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma cardGtSum_3 [Fintype J] {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ j, submoduleInProof_14 s (Φ j)) :
    submoduleInProof_14 (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, CompCondition fun x : ι ⊕ J → F => x (.inr j) := fun j => .existsArithmeticAbelianHeights _
  refine (submoduleCard (((submoduleGt fun q : J × J => submoduleGt_2 (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (addGt_87 (submoduleGt fun j => submoduleGt_2 (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (submoduleGtProd fun j => actOutMatrix _ _ _ _ (v j) (submoduleGt_5 (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact sumIdentity_419 fun j => Φ j x

def subgroupInProof_3 (D i s : ℕ) (Φ : (ι → F) → submoduleInProof_3) : Prop :=
  submoduleInProof_14 s Φ ∧ ∀ y, CoeffSupportCondition i (i + 1) (Φ y) ∧ idealEqLog D (Φ y) ≤ 2 ^ (2 * s)

namespace subgroupInProof_3
lemma mono (h : subgroupInProof_3 D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : subgroupInProof_3 D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma fderivBound {p : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) : subgroupInProof_3 D i s fun x => adjoinEqTop (p x) :=
  ⟨h, fun _ => ⟨(SignTypeExactsCondition.adjoinEqTop _).epImpl, (oneBound_3 _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : subgroupInProof_3 D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, CompCondition fun x => g x j) :
    subgroupInProof_3 D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : subgroupInProof_3 D i s Φ) (h' : subgroupInProof_3 D i s' Ψ) : subgroupInProof_3 D i (s + s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, mulLeCard.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (valueNonneg ..) (by positivity))⟩⟩
omit [Val] in
private lemma sumLePow_20 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → submoduleInProof_3} (h : ∀ j, idealEqLog D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : idealEqLog D (∑ j, f j) ≤ 2 ^ s' :=
  calc idealEqLog D (∑ j, f j) ≤ card J * 2 ^ s := (sumBound_2 ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma mprInProof [Fintype B] {Φ : (ι ⊕ B → F) → submoduleInProof_3} (h : subgroupInProof_3 D i s Φ) :
    subgroupInProof_3 D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.mprInProof, fun _ => ⟨CoeffSupportCondition.mprInProof fun _ _ => (h.2 _).1,
    sumLePow_20 (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma xGtFromCols [Fintype J] {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ j, subgroupInProof_3 D i s (Φ j)) :
    subgroupInProof_3 D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨cardGtSum_3 fun j => (h j).1, fun _ => ⟨CoeffSupportCondition.mprInProof fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact sumLePow_20 (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end subgroupInProof_3

end
end ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
