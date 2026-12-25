module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace LatticeIndexCardCarrierCoordinate
variable {D X Λ C submoduleInProof_23 W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option submoduleInProof_23)) (op : X → C → (Λ → W) → submoduleInProof_3)

def equivPerm_11 (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma equivPermEqO (k : D) (b : Bool) (o : X) : equivPerm_11 π k b (valuationLtOne_3 π k b o) = o := by cases b <;> simp [equivPerm_11, valuationLtOne_3]
lemma equivPermEqV (k : D) (b : Bool) (v : X) : valuationLtOne_3 π k b (equivPerm_11 π k b v) = v := by cases b <;> simp [equivPerm_11, valuationLtOne_3]

def submoduleInProof_250 (submoduleInProof_23 : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (submoduleInProof_23 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, equivPerm_11 π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def submoduleInProof_278 (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → submoduleInProof_3 :=
  if i.2.2 < t then fun w => adjoinEqTop (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def submoduleInProof_242 (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (submoduleInProof_23 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => submoduleInProof_250 π submoduleInProof_23 v i (m i.1 (equivPerm_11 π i.1 i.2.1 v))
def submoduleInProof_274 (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → submoduleInProof_3 :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => submoduleInProof_278 cl W i (m i.1 (equivPerm_11 π i.1 i.2.1 v))

lemma inrIff_4 (v i) (t : D × X × Fin z) (b : Bool) : submoduleInProof_242 π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (valuationLtOne_3 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [submoduleInProof_242, submoduleInProof_250, equivPermEqO, h]⟩
  rcases i with i | i
  · simp [submoduleInProof_242] at h
  · simp only [submoduleInProof_242, submoduleInProof_250, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [equivPermEqV]⟩

lemma submoduleIff_44 (t : D × X × Fin z) :
    (∀ b v i, submoduleInProof_242 π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((inrIff_4 ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((inrIff_4 ..).1 e).1⟩

lemma submoduleNeInr (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), submoduleInProof_242 π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, submoduleInProof_242 π m st v i ≠ some (some (.inr (t, b))) := by
  rw [submoduleIff_44]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (inrIff_4 ..).2 ⟨h, rfl⟩, fun p hp => ((inrIff_4 ..).1 hp).2⟩

lemma submoduleEqInl {o : submoduleInProof_23} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), submoduleInProof_242 π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [submoduleInProof_242] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [submoduleInProof_242] using hq)
    rfl
  · simp [submoduleInProof_242, submoduleInProof_250] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma equivPermLeSum : ∑ v, subgroupEquivEval (fun i : D × Bool × Fin z => i.2.2 < m i.1 (equivPerm_11 π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [sumIdentity_30]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (equivPerm_11 π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [depIdentity_3, Fin.card_filter_val_lt]; exact min_le_right ..

lemma finsuppLeCard : subgroupEquivEval (fun p : X × _ => submoduleInProof_242 (z := z) π m st p.1 p.2 ≠ none) +
    subgroupEquivEval (fun p : X × _ => submoduleInProof_274 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (subgroupEquivEval (st v · ≠ none) + subgroupEquivEval (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := equivPermLeSum (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (subgroupEquivEval (st v · ≠ none) + subgroupEquivEval (op v · ≠ 1)))).trans (by omega))
  simp only [sumIdentity_30 (α := X), inlIdentity_13, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (candLe (by simp [submoduleInProof_242]))
    (candLe fun j => mt fun e => ?_)) (add_le_add (candLe (by simp [submoduleInProof_242, submoduleInProof_250])) (candLe fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [submoduleInProof_274, Sum.elim_inl, e]
  rfl

lemma submoduleGt_26 : subgroupEquivEval (fun p : X × _ => ∃ t, submoduleInProof_242 (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (equivPermLeSum (z := z) π m)
  simp only [sumIdentity_30 (α := X), inlIdentity_13]
  exact sum_le_sum fun v _ => (add_le_add ((candLe (by simp [submoduleInProof_242])).trans_eq valueEqZero_410) le_rfl).trans
    ((zero_add _).trans_le (candLe (by simp +contextual [submoduleInProof_242, submoduleInProof_250])))

variable [Fintype W] [Zero W]
lemma iteratedPreimage (x : submoduleInProof_23 → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl (Sum.elim x fun t => y t.1) (submoduleInProof_242 π m st v i) (w i)) * ∏ c, submoduleInProof_274 π cl m op v c w =
      ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i) (w i)) * (∏ c, op v c w) *
        adjoinEqTop (∀ k b (j : Fin z), j < m k (equivPerm_11 π k b v) → w (cl k b j) = y (k, equivPerm_11 π k b v, j)) := by
  have e1 : ∀ s w, IsSaturatedImpl (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ IsSaturatedImpl x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, IsSaturatedImpl (Sum.elim x fun t : _ × Bool => y t.1) (submoduleInProof_250 π submoduleInProof_23 v i t) w ↔
      w = if i.2.2 < t then y (i.1, equivPerm_11 π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold submoduleInProof_250
    split_ifs <;> rfl
  rw [inlEqSum]
  refine sum_congr rfl fun w _ => ?_
  have e3Impl : ∀ (g : D × Bool × Fin z → W) (f : _ → submoduleInProof_3), ∑ u : _ → W, adjoinEqTop (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, sumIdentity_4]
  simp only [Sum.forall, submoduleInProof_242, submoduleInProof_274, Sum.elim_inl, Sum.elim_inr, e1, e2, ← mulIdentity_11, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, e3Impl]
  refine congrArg _ (congrArg _ ?_)
  rw [propextExactsEq (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (equivPerm_11 π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, equivPerm_11 π i.1 i.2.1 v, i.2.2)) (by simp), ← prodIdentity]
  refine prod_congr rfl fun i _ => ?_
  unfold submoduleInProof_278
  split_ifs with e <;> simp [e]

lemma equivPermSubmodule (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (adjoinEqTop ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (equivPerm_11 π k b v) → a v (cl k b j) = y (k, equivPerm_11 π k b v, j)) : submoduleInProof_3) =
      adjoinEqTop (∀ k o (j : Fin z), j < m k o → a (valuationLtOne_3 π k false o) (cl k false j) = a (valuationLtOne_3 π k true o) (cl k true j)) := by
  refine sumIdentity_19 (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (valuationLtOne_3 π k b o) k b j (by rwa [equivPermEqO])
    rw [k, k, equivPermEqO, equivPermEqO]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [equivPermEqV] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma valueImpl (x : submoduleInProof_23 → W) :
    ∑ a : X → Λ → W, (∏ v, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      adjoinEqTop (∀ k o (j : Fin z), j < m k o → a (valuationLtOne_3 π k false o) (cl k false j) = a (valuationLtOne_3 π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, adjoinEqTop (∀ t, (∀ b v i, submoduleInProof_242 π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl (Sum.elim x fun t => y t.1) (submoduleInProof_242 π m st v i) (w i)) *
        ∏ c, submoduleInProof_274 π cl m op v c w := by
  simp only [iteratedPreimage, submoduleIff_44, ← sumIdentity_8, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← equivPermSubmodule, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => adjoinEqTop _), prodIdentity, mul_left_comm, mulIdentity_11]

end LatticeIndexCardCarrierCoordinate

lemma sumLeB_4 {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have k1Impl : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at k1Impl
  exact_mod_cast k1Impl

lemma idealMvPowerSeries.powLePowIffRightOneLtTwo {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : idealMvPowerSeries m S ν) (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    DecCardCondition e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @submoduleInProof_27 Val.aevalEqZero_2 _ _ _ _ c h2⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
