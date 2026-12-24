import Conjectures.Bsd.ClosureDotPort02.HwGeoQPricePush
import Conjectures.Bsd.ClosureDotPort02.HwGeoWordTypes

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Actual QPrice Block, Direct and Diagonal original proofs. -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)

variable {X I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
  {T : I → X → K}

theorem val_copies (hs : s.Nonempty) (hL : L.supp ⊆ s) [Nonempty I] (R : X → K)
    (copies : ∀ i, ∃ e : X ≃ X, L.Local L e ∧ ∀ x, T i (e x) = R x) :
    let y := p.val L R + ↑(p.width s * Real.log (Fintype.card I))
    p.val L (∑ i, T i) ≤ y ∧
      (IsBlock s L T → y ≤ p.val L (∑ i, T i)) := by
  classical
  dsimp only
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  choose e loc eq using copies
  let r : X × I → K := tmul R (fun _ : I => 1)
  have h : (∑ i, T i) = push (fun q => e q.2 q.1) r := by
    funext x
    rw [Finset.sum_apply, View.push_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq (z : X) : e i z = x ↔ z = (e i).symm x := (e i).eq_symm_apply.symm
    simp only [r, tmul_apply, mul_one, heq, Fintype.sum_ite_eq']
    rw [← eq i, Equiv.apply_symm_apply]
  have h' : tmul R (shared s I K) =
      push (Prod.map id (fun i (_ : s) => i)) r := by
    change tmul R (shared s I K) = push (Prod.map id (fun i (_ : s) => i)) (tmul R (fun _ : I => 1))
    rw [View.push_tmul, View.push_id, push_shared]
  rw [h, ← p.val_shared s I,
    ← p.val_tmul L (Layout.shared (Subtype.val : s → S) I) R (shared s I K), h']
  constructor
  · apply p.val_push_le_push
      (L := L.prod (Layout.shared (Subtype.val : s → S) I)) (M := L)
      r (Prod.map id (fun i (_ : s) => i)) (fun q => e q.2 q.1)
    rintro a ⟨x,i⟩ ⟨y,j⟩ _ _ hr
    by_cases ha : a ∈ s
    · obtain rfl : i = j := hr.2 ⟨a,ha⟩ rfl
      exact loc i a hr.1
    · exact L.rel_of_notMem (fun h => ha (hL h)) _ _
  · intro hb
    apply p.val_push_le_push
      (L := L) (M := L.prod (Layout.shared (Subtype.val : s → S) I))
      r (fun q => e q.2 q.1) (Prod.map id (fun i (_ : s) => i))
    rintro a ⟨x,i⟩ ⟨y,j⟩ hi hj hr
    by_cases ha : a ∈ s
    · have he := hb a ha i j _ _ hr
      rw [eq, eq] at he
      simp only [r, tmul_apply, mul_one] at hi hj
      obtain rfl := he hi hj
      exact ⟨by simpa using (loc i).symm a hr, fun _ _ => rfl⟩
    · exact ⟨L.rel_of_notMem (fun h => ha (hL h)) _ _,
        fun b e => (ha (e ▸ b.property)).elim⟩

lemma val_block_subtype (hs : s.Nonempty) (hb : IsBlock s L T)
    (P : I → Prop) [DecidablePred P] :
    p.val L (∑ i : {i // P i}, T i) ≤ p.val L (∑ i, T i) := by
  classical
  obtain ⟨a,ha⟩ := hs
  let keep (l : L.Leg a) := ∃ i, P i ∧ ∃ x, T i x ≠ 0 ∧ L.coord a x = l
  let f x : K := if keep (L.coord a x) then 1 else 0
  have hf : L.At a f := (L.at_coord a).then_apply (fun l => if keep l then 1 else 0)
  refine p.val_le_of_pull_mul (L := L) (M := L)
    (T := ∑ i, T i) (U := ∑ i : {i // P i}, T i)
    (f := id) (g := f) L.local_id Function.injective_id hf.pure ?_ ?_
  · intro x; dsimp only [f]; split <;> simp
  · intro x
    rw [id_eq, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul,
      ← Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) (fun i => T i x),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : T i x = 0
    · simp [h]
    have he : keep (L.coord a x) ↔ P i := by
      refine ⟨?_, fun hp => ⟨i,hp,x,h,rfl⟩⟩
      rintro ⟨j,hj,y,hy,e⟩
      obtain rfl := hb a ha j i y x ((L.coord_eq_iff ..).mp e) hy h
      exact hj
    simp [f, he, mul_ite]

end OAI.NumberTheory.RankCircuits.QPrice

namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}

private lemma expBot_nsmul (x) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  simpa using expBot_sum (Finset.range n) (fun _ => x)

open scoped Classical in
private lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n

private abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))

omit [Finite X] in
private lemma pow_expand (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]

omit [Finite X] [Fintype I] in
private lemma word_copy (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ b : (Fin n → X) ≃ (Fin n → X), (L.pow n).Local (L.pow n) b ∧
      ∀ x, word T g (b x) = word T f x := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h.symm
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl X),
    fun _ _ _ h j => h _, fun x => ?_⟩
  change (∏ j, T (g j) (x (e j))) = ∏ j, T (f j) (x j)
  exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])

private abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}

-- Total soft budget for words of type a.
private def pot (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => p.val (L.pow n) (word T f.val)

open scoped Classical in
private lemma soft_expand (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => p.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot p w L T a) := by
  rw [nsmul_soft]
  simp only [pot, word, Layout.pow, p.val_tpi]
  exact soft_fiberwise w wordType _

private lemma pot_eq (w : ℝ) (L : Layout S X) (T : I → X → K)
    {a : I → Fin (n + 1)} (f : Fiber a) :
    pot p w L T a = p.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card (Fiber a))) := by
  have : Nonempty (Fiber a) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  have h := f.property.trans g.property.symm
  obtain ⟨e,he,eq⟩ := word_copy L T h
  exact (p.val_equiv e he (fun x => (eq x).symm)).symm

omit [Finite X] [Fintype I] in
private lemma word_block {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) (n : ℕ) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))

lemma fold {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    p.val L (∑ i, T i) ≤ soft (p.width s) (fun i => p.val L (T i)) := by
  classical
  obtain ⟨c, hc, h⟩ := p.crude s hs
  have hw := p.width_nonneg s
  refine le_of_log_types I hc fun n => ?_
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have hLn := (L.supp_pow n).trans hL
  -- By crude inequality it suffices to bound each type. A single
  -- representative plus corresponding shared label can produce its sum.
  refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [Fintype.sum_empty, p.val_zero]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  exact (p.val_copies hs hLn _ (fun g : Fiber a =>
    word_copy L T (f.property.trans g.property.symm))).1

lemma direct {L : Layout S X} {T : I → X → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hb : IsBlock s L T) :
    p.val L (∑ i, T i) = soft (p.width s) (fun i => p.val L (T i)) := by
  apply le_antisymm (p.fold hs hL T)
  classical
  have hw := p.width_nonneg s
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  -- Conversely in the direct-sum case the power can produce any word
  -- plus corresponding shared label, so covers each type budget.
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [pot, soft_empty]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  have hLn := (L.supp_pow n).trans hL
  have hbn := word_block hb n
  refine le_trans ?_ (p.val_block_subtype hs hbn (fun g => wordType g = a))
  exact (p.val_copies hs hLn _ (fun g : Fiber a =>
    word_copy L T (f.property.trans g.property.symm))).2
    (fun b h i j x y r hx hy => Subtype.ext (hbn b h i j x y r hx hy))

end OAI.NumberTheory.RankCircuits.QPrice

namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)

variable {X I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}

lemma diagonal (hs : s.Nonempty) (t : I → K) :
    p.val (Layout.shared (Subtype.val : s → S) I) (push (fun i _ => i) t) =
      soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  classical
  have eq : push (fun i (_ : s) => i) t =
      ∑ i, fun x => if x = fun _ => i then t i else 0 := by
    funext x
    simp [View.push_apply, eq_comm]
  rw [eq, p.direct hs]
  · simp only [p.val_delta_mul]
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
  · intro a ha i j x y h hx hy
    have ex : x = fun _ => i := by by_contra n; exact hx (ite_eq_right n)
    have ey : y = fun _ => j := by by_contra n; exact hy (ite_eq_right n)
    subst x y
    exact h ⟨a,ha⟩ rfl

lemma le_diagonal (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a, a ∉ s → ∀ i j, t i ≠ 0 → t j ≠ 0 → L.rel a (f i) (f j)) :
    p.val L (push f t) ≤ soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  rw [← p.diagonal hs]
  apply p.val_push_le_push
  intro a i j hi hj hr
  by_cases ha : a ∈ s
  · obtain rfl : i = j := hr ⟨a,ha⟩ rfl
    exact L.refl ..
  · exact h a ha i j hi hj

lemma diagonal_le (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a ∈ s, ∀ i j, t i ≠ 0 → t j ≠ 0 → L.rel a (f i) (f j) → i = j) :
    soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) ≤ p.val L (push f t) := by
  rw [← p.diagonal hs]
  apply p.val_push_le_push
  intro a i j hi hj hr b e
  subst a
  exact h b b.property i j hi hj hr

lemma val_label (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    p.val L (push f t) = soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) :=
  le_antisymm
    (p.le_diagonal hs _ _ fun a na i j _ _ => (h a i j).mpr (fun ha => (na ha).elim))
    (p.diagonal_le hs _ _ fun a ha i j _ _ r => (h a i j).mp r ha)

lemma val_uniform [Nonempty I] (hs : s.Nonempty) (f : I → X)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    p.val L (push f (fun _ => 1)) = ↑(p.width s * Real.log (Fintype.card I)) := by
  rw [p.val_label hs f _ h, soft_const]
  simp [scaleBot]

lemma val_atom (a : S) (T : I → K) :
    p.val (Layout.atom a I) T =
      soft (p.width {a}) (fun i => scaleBot k (logBot (v (T i)))) := by
  simpa using p.val_label (L := Layout.atom a I) (s := {a}) (by simp) id T (by simp)

lemma val_wire (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p.val (Layout.wire a b X) (wire X K) = ↑(p.dist a b * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  have h : wire X K = push (fun x => (x,x)) (fun _ => 1) := by
    funext ⟨x,y⟩
    simp [View.push_apply, wire, ite_and]
  rw [h, dist_eq, Nat.card_eq_fintype_card]
  exact p.val_uniform (by simp) _ (by simp [Layout.wire, or_imp])

lemma width_mono {s t : Finset S} (h : s ⊆ t) : p.width s ≤ p.width t := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [p.width_empty]
    exact p.width_nonneg _
  have : Nonempty (↥s) := hs.to_subtype
  have : Nonempty (↥t) := (hs.mono h).to_subtype
  rw [← mul_le_mul_iff_of_pos_right (Real.log_pos (show (1:ℝ) < Fintype.card Bool by simp)),
    ← WithBot.coe_le_coe, ← p.val_shared s Bool, ← p.val_shared t Bool,
    ← push_shared, ← push_shared]
  apply p.val_push_le_push
  intro a i j _ _ hr b e
  exact hr ⟨b,h b.property⟩ e

lemma dist_nonneg (a b : S) : 0 ≤ p.dist a b := p.width_nonneg _

lemma dist_comm (a b : S) : p.dist a b = p.dist b a := by
  classical
  rw [dist_eq, dist_eq, Finset.pair_comm]

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, p.val L (T i) ≤ b) :
    p.val L (∑ i, T i) ≤ b + ↑(p.width s * Real.log (Fintype.card I)) :=
  (p.fold hs hL T).trans (soft_le_add_log_card (p.width_nonneg _) h)

lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    p.val L (T + U) ≤ max (p.val L T) (p.val L U) + ↑(p.width s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    p.val_sum_le hs hL (T := ![T,U]) (b := max (p.val L T) (p.val L U))
      (by intro i; fin_cases i <;> simp)

lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, scaleBot k (logBot (v (T x))) ≤ b) :
    p.val L T ≤ b + ↑(p.width s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  have h₁ := p.le_diagonal (L := L) hs id T fun a ha _ _ _ _ =>
    L.rel_of_notMem (fun h => ha (hL h)) ..
  rw [View.push_id] at h₁
  exact h₁.trans (soft_le_add_log_card (p.width_nonneg _) h)

end OAI.NumberTheory.RankCircuits.QPrice
