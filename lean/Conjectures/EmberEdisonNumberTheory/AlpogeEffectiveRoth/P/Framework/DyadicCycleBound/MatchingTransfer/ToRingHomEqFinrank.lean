module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.Transfer

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : AddMonoidAlgebraData} {X A dualNumber : Type} [Fintype A] [Fintype dualNumber] {f : X → submoduleInProof_3} {f' : X → A → submoduleInProof_3}
  {n : X → A → Bool → ℕ}
lemma condNeInl (h : ∀ x, FilterExpCondition_2 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) : FilterExpCondition_2 D i p u m f f' n :=
  fun x => h x ()
lemma constAevalIffGt (h : FilterExpCondition_2 D i p u m f f' n) (x : X) :
    FilterExpCondition_2 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x := fun _ => h x
lemma constAevalIff (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : FilterExpCondition_2 D i p u m f f' n :=
  ((FilterExpCondition_2.const (f := fun _ : X => 0) (m := m) (fun _ => CoeffSupportCondition.aevalIff) fun _ => by simp).mono u.zero_le le_rfl).congr h
    fun x k => by simp [h']
lemma addGtMul_2 (h : FilterExpCondition_2 D i p u m f f' n) (M : X → submoduleInProof_3) (he : ∀ x, CoeffSupportCondition 0 i (M x)) (hn : ∀ x, idealEqLog D (M x) ≤ 2 ^ m') :
    FilterExpCondition_2 D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.comapAlgebraMap (B := Unit) (fun x _ => M x) (fun x _ => x) (fun x _ => he x) fun x => by simpa using hn x).congr
    (fun x => by simp) fun x k => by simp [Fintype.sum_prod_type]
lemma sumCongrExacts (h : FilterExpCondition_2 D i p u m f f' n) {n' : X → A → Bool → ℕ} (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    FilterExpCondition_2 D i p u m f f' n' := h.congr (fun _ => rfl) fun x k => sum_congr rfl fun a _ => by
  by_cases z : f' x a = 0
  exacts [by simp [z], by rw [e x a z]]
lemma inrGt_4 {f' : X → (A → F) → submoduleInProof_3} {g : X → (A → F) → Bool × dualNumber → F}
    (h : FilterExpCondition_2 D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    FilterExpCondition_2 D i p u m f (fun x (a : A ⊕ Bool × dualNumber → F) =>
      adjoinEqTop ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := h.congr (fun _ => rfl) fun x k => by
  rw [sumEqElim]
  refine sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mul_left_comm _ (adjoinEqTop (_ = g x _))]
  exact sumIdentity_4 (g x a) fun b => adjoinEqTop ((fun c => wt fun j => b (c, j)) = k) * f' x a
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma prodIdentity_24 (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → submoduleInProof_3) (f : J → V → submoduleInProof_3) :
    ∑ u : J → V, G (fun j => u j) * (adjoinEqTop (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V, G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_)
    fun v _ => ?_).symm
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (valueEqZero_9 fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _)
  · rw [prod_pair h, propextExactsEq (iff_true_intro (by grind)), oneIdentity_4, one_mul]
    congr 1
    · exact congrArg G (funext fun j => by simp [j.2])
    · exact prod_congr rfl fun j _ => by grind
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma sumIdentity_41 (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := card_filter ..
lemma inlIdentity_9 (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [sumIdentity_41, Fintype.sum_sum_type]
lemma submoduleMembership_15 (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [sumIdentity_41, Fintype.sum_prod_type]
lemma sumIdentity_79 (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [sumIdentity_41]; exact sum_comm
lemma valueEqZero_103 : wt (fun _ : I => (0 : F)) = 0 := by simp [wt]
lemma eNNRealLeMul (a : I → F) : wt a ≤ card I := card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (detBound : J → K)
def toRingHomEqFinrank (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => adjoinEqTop (κ = detBound p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma detBoundEqProd {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, detBound (ν κ i) = κ) (hi : ∀ κ, (ν κ).Injective)
    (hs : ∀ j, ∃ i, ν (detBound j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    PrImpl (toRingHomEqFinrank e detBound y) = ∏ κ, PrImpl fun p : I κ × _ => y (ν κ p.1, p.2) := by
  have tg : ∀ i j, (∀ k, toRingHomEqFinrank e detBound y (i, .inl (.inr k)) = toRingHomEqFinrank e detBound y (j, .inl (.inr k))) ↔
      (∀ κ, (adjoinEqTop (κ = detBound i) : F) = adjoinEqTop (κ = detBound j)) ∧ ∀ t, y (i, .inl (.inr t)) = y (j, .inl (.inr t)) := fun i j =>
    (extendIff e (Sum.elim (fun κ => adjoinEqTop (κ = detBound i)) fun t => y (i, .inl (.inr t)))
      (Sum.elim (fun κ => adjoinEqTop (κ = detBound j)) fun t => y (j, .inl (.inr t)))).trans Sum.forall
  refine prodIdentity_6 _ _ ν (fun j m => ?_) fun κ i _ => ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_,
    fun j _ => ⟨fun o => hi κ o, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs j
    exact ⟨_, i, by rw [hi]; exact m, hi⟩
  · have := ((tg _ _).1 m.2.2).1 κ
    simp only [hk, oneIdentity_4] at this
    exact pIff.1 this.symm
  · simp [tg, hk]
lemma detBoundGt {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F} (h : ∀ p, CompCondition (y · p)) (p) :
    CompCondition fun z => toRingHomEqFinrank e detBound (y z) p := by
  rcases p with ⟨j, (b | t) | v⟩
  · exact h _
  · simp only [toRingHomEqFinrank, Sum.elim_inl, Sum.elim_inr, Function.extend_def]
    refine CompCondition.diteTrueDiteFalseGt (fun q => ?_) fun _ => .const _
    generalize Classical.choose q = a
    rcases a with a | a
    exacts [CompCondition.const (ι := ι) (adjoinEqTop (a = detBound j)), h _]
  · exact h _
end

lemma inlIdentity_36 {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) : PrImpl (toRingHomEqFinrank e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, PrImpl fun p : I × _ => y (.inl (κ, p.1), p.2)) * ∏ κ, PrImpl fun p : I' × _ => y (.inr (κ, p.1), p.2) := by
  rw [detBoundEqProd e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (Sum.rec (fun κ i => .inl (κ, i)) fun κ i => .inr (κ, i)) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) a b h <;> exact congrArg Prod.snd (by simpa using h))
    (by rintro (j | j) <;> exact ⟨j.2, rfl⟩), Fintype.prod_sum_type]
  rfl

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
