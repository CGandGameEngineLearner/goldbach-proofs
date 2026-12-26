import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset

private structure RandM where
  S : Finset ℕ
  w : ℕ → ℝ
  g : ℕ → ℕ → ℕ → ℝ
  pos : ∀ t ∈ S, 0 < w t
  total : (∑ t ∈ S, w t) = 1

private def moments (I J : Finset ℕ) (f : ℕ → ℕ → ℝ) (A : RandM) : Prop :=
  (∀ i ∈ I, ∀ j ∈ J, (∑ t ∈ A.S, A.w t * A.g t i j) = f i j) ∧
  (∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ J, j ≠ k → (∑ t ∈ A.S, A.w t * A.g t i j * A.g t i k) ≤ f i j * f i k) ∧
  (∀ j ∈ J, ∀ i ∈ I, ∀ k ∈ I, i ≠ k → (∑ t ∈ A.S, A.w t * A.g t i j * A.g t k j) ≤ f i j * f k j)

private noncomputable def freeE (I J : Finset ℕ) (P f : ℕ → ℕ → ℝ) :=
  (I ×ˢ J).filter fun e => 0 < f e.1 e.2 ∧ f e.1 e.2 < P e.1 e.2

private abbrev EdgeM := ℕ × ℕ

private def fibreM (F : Finset EdgeM) (p : EdgeM → ℕ) (i : ℕ) :=
  F.filter fun e => p e = i

private def vertsM (E F : Finset EdgeM) (p : EdgeM → ℕ) :=
  (F.image p).filter fun i => 1 < (fibreM E p i).card

private def endsM (E F : Finset EdgeM) (p : EdgeM → ℕ) :=
  F.filter fun e => p e ∉ vertsM E F p

private theorem countM (E F : Finset EdgeM) (p : EdgeM → ℕ) :
    (∑ i ∈ vertsM E F p, (fibreM F p i).card) + (endsM E F p).card = F.card := by
  unfold fibreM endsM
  let V := vertsM E F p
  change (∑ i ∈ V, (F.filter fun e => p e = i).card) + (F.filter fun e => p e ∉ V).card = _
  have h : (∑ i ∈ V, (F.filter fun e => p e = i).card) =
      (F.filter fun e => p e ∈ V).card := by
    simp only [Finset.card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    simp
  rw [h, Finset.card_filter_add_card_filter_not]

private theorem lowerM (E F : Finset EdgeM) (p : EdgeM → ℕ)
    (h : ∀ i ∈ vertsM E F p, 1 < (fibreM F p i).card) :
    2 * (vertsM E F p).card + (endsM E F p).card ≤ F.card ∧
    (2 * (vertsM E F p).card + (endsM E F p).card = F.card →
      ∀ i ∈ vertsM E F p, (fibreM F p i).card ≤ 2) := by
  have h1 := countM E F p
  have h2 : (∑ _i ∈ vertsM E F p, (2 : ℕ)) = 2 * (vertsM E F p).card := by
    simp [Nat.mul_comm]
  have h3 := sum_le_sum (s := vertsM E F p) (f := fun _ => (2 : ℕ))
    (g := fun i => (fibreM F p i).card) h
  refine ⟨by omega, ?_⟩
  intro e i hi
  by_contra! hh
  have h4 := sum_lt_sum (s := vertsM E F p) (f := fun _ => (2 : ℕ))
    (g := fun i => (fibreM F p i).card) h ⟨i, hi, hh⟩
  omega

private def admissM (E F : Finset EdgeM) : Prop :=
  (vertsM E F Prod.fst).card + (vertsM E F Prod.snd).card < F.card ∨
  ((vertsM E F Prod.fst).card + (vertsM E F Prod.snd).card = F.card ∧
    ∀ e ∈ F, e.1 ∈ vertsM E F Prod.fst ∧ e.2 ∈ vertsM E F Prod.snd)

private theorem adm0 (E : Finset EdgeM) : admissM E E := by
  have hr := (lowerM E E Prod.fst (fun _ h => (mem_filter.mp h).2)).1
  have hc := (lowerM E E Prod.snd (fun _ h => (mem_filter.mp h).2)).1
  unfold admissM
  by_cases h : (vertsM E E Prod.fst).card + (vertsM E E Prod.snd).card < E.card
  · exact Or.inl h
  refine Or.inr ⟨by omega, fun e he => ⟨?_, ?_⟩⟩
  · by_contra h'
    have := card_pos.mpr (show (endsM E E Prod.fst).Nonempty from ⟨e, mem_filter.mpr ⟨he,h'⟩⟩)
    omega
  · by_contra h'
    have := card_pos.mpr (show (endsM E E Prod.snd).Nonempty from ⟨e, mem_filter.mpr ⟨he,h'⟩⟩)
    omega

private theorem admErase (E F : Finset EdgeM)
    (hs : (vertsM E F Prod.fst).card + (vertsM E F Prod.snd).card < F.card)
    (hn : 1 < F.card)
    (hex : (vertsM E F Prod.fst).card + (vertsM E F Prod.snd).card + 1 = F.card →
       (endsM E F Prod.fst).card + (endsM E F Prod.snd).card ≤ 1) :
    ∃ G : Finset EdgeM, G ⊂ F ∧ G.Nonempty ∧ admissM E G := by
  let B := endsM E F Prod.fst ∪ endsM E F Prod.snd
  obtain ⟨x,hx,hb⟩ : ∃ x ∈ F, B.Nonempty → x ∈ B := by
    by_cases hb : B.Nonempty
    · obtain ⟨x,hx⟩ := hb
      refine ⟨x,?_,fun _ => hx⟩
      rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
      exact ⟨x,hx,fun c => (hb c).elim⟩
  let G := F.erase x
  have hG : G.card = F.card - 1 := card_erase_of_mem hx
  have hle (p : EdgeM → ℕ) : (vertsM E G p).card ≤ (vertsM E F p).card :=
    card_le_card (filter_subset_filter _ (image_mono p (erase_subset x F)))
  have l := hle Prod.fst
  have r := hle Prod.snd
  refine ⟨G, erase_ssubset hx, card_pos.mp (by omega), ?_⟩
  by_cases he : (vertsM E G Prod.fst).card + (vertsM E G Prod.snd).card < G.card
  · exact Or.inl he
  have small : B.card ≤ 1 := (card_union_le _ _).trans (hex (by omega))
  refine Or.inr ⟨by omega, ?_⟩
  intro e he'
  have no : e ∉ B := fun h => (mem_erase.mp he').1
    (card_le_one.mp small e h x (hb ⟨e,h⟩))
  have aux (p : EdgeM → ℕ) (hn' : e ∉ endsM E F p) : p e ∈ vertsM E G p := by
    have h : p e ∈ vertsM E F p :=
      by_contra fun h => hn' (mem_filter.mpr ⟨(mem_erase.mp he').2,h⟩)
    exact mem_filter.mpr ⟨mem_image_of_mem _ he', (mem_filter.mp h).2⟩
  exact ⟨aux Prod.fst (fun h => no (mem_union_left _ h)),
    aux Prod.snd (fun h => no (mem_union_right _ h))⟩

private theorem rawDir (F : Finset (ℕ × ℕ)) (R C : Finset ℕ) (hne : F.Nonempty)
    (_hr : ∀ i ∈ R, ∃ j, (i,j) ∈ F) (_hc : ∀ j ∈ C, ∃ i, (i,j) ∈ F)
    (hsize : R.card + C.card < F.card ∨
      (R.card + C.card = F.card ∧ ∀ e ∈ F, e.1 ∈ R ∧ e.2 ∈ C)) :
    ∃ d : ℕ → ℕ → ℝ, (∃ e ∈ F, d e.1 e.2 ≠ 0) ∧
      (∀ i j, (i,j) ∉ F → d i j = 0) ∧
      (∀ i ∈ R, (∑ e ∈ F, if e.1 = i then d e.1 e.2 else 0) = 0) ∧
      (∀ j ∈ C, (∑ e ∈ F, if e.2 = j then d e.1 e.2 else 0) = 0) := by
  classical
  let A : (↥R ⊕ ↥C) → ↥F → ℝ :=
    Sum.elim (fun i e => if e.val.1 = i.val then 1 else 0)
             (fun j e => if e.val.2 = j.val then 1 else 0)
  let L : (↥F → ℝ) →ₗ[ℝ] ((↥R ⊕ ↥C) → ℝ) :=
    { toFun := fun v i => ∑ e, v e * A i e
      map_add' := by
        intro v w
        funext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hdimF : Module.finrank ℝ (↥F → ℝ) = F.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hdimRC : Module.finrank ℝ ((↥R ⊕ ↥C) → ℝ) = R.card + C.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hnot : ¬ Function.Injective L := by
    intro hinj
    rcases hsize with hlt | ⟨heq, hall⟩
    · have hle := LinearMap.finrank_le_finrank_of_injective (f := L) hinj
      rw [hdimF, hdimRC] at hle
      exact (not_le_of_gt hlt) hle
    have hdim : Module.finrank ℝ (↥F → ℝ) = Module.finrank ℝ ((↥R ⊕ ↥C) → ℝ) :=
      hdimF.trans (heq.symm.trans hdimRC.symm)
    have hsur : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hdim).mp hinj
    -- With all endpoints constrained, row and column totals always agree.
    have balance (v : ↥F → ℝ) :
        (∑ i : R, L v (Sum.inl i)) = ∑ j : C, L v (Sum.inr j) := by
      change (∑ i : R, ∑ e : F, v e * (if e.val.1 = i.val then 1 else 0)) =
        ∑ j : C, ∑ e : F, v e * (if e.val.2 = j.val then 1 else 0)
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_coe_sort R (fun i => v e * (if e.val.1 = i then 1 else 0)),
          Finset.sum_coe_sort C (fun j => v e * (if e.val.2 = j then 1 else 0))]
      obtain ⟨hi,hj⟩ := hall e.val e.property
      simp [mul_ite, hi, hj]
    obtain ⟨e, he⟩ := hne
    let i₀ : ↥R := ⟨e.1, (hall e he).1⟩
    obtain ⟨v, hv⟩ := hsur (fun s => if s = Sum.inl i₀ then 1 else 0)
    have bad := balance v
    rw [hv] at bad
    simp at bad
  have hex : ∃ v : ↥F → ℝ, L v = 0 ∧ v ≠ 0 := by
    by_contra! h
    apply hnot
    intro v w heq
    apply sub_eq_zero.mp
    exact h (v - w) (by rw [map_sub, heq, sub_self])
  obtain ⟨v, hv, hn⟩ := hex
  let d : ℕ → ℕ → ℝ := fun i j => if he : (i,j) ∈ F then v ⟨(i,j),he⟩ else 0
  have hval (e : ↥F) : d e.val.1 e.val.2 = v e := by
    rcases e with ⟨⟨i,j⟩, he⟩
    exact dite_eq_left he
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    apply hn
    funext e
    exact (hval e).symm.trans (h e.val e.property)
  · intro i j h
    exact dite_eq_right h
  · intro i hi
    have eq := congrFun hv (Sum.inl (⟨i,hi⟩ : ↥R))
    change (∑ e : F, v e * (if e.val.1 = i then 1 else 0)) = 0 at eq
    rw [← Finset.sum_coe_sort]
    simpa only [hval, mul_ite, mul_one, mul_zero] using eq
  · intro j hj
    have eq := congrFun hv (Sum.inr (⟨j,hj⟩ : ↥C))
    change (∑ e : F, v e * (if e.val.2 = j then 1 else 0)) = 0 at eq
    rw [← Finset.sum_coe_sort]
    simpa only [hval, mul_ite, mul_one, mul_zero] using eq

private theorem toWall (I J : Finset ℕ) (P f d : ℕ → ℕ → ℝ)
    (hf : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ f i j ≤ P i j)
    (hn : ∃ e ∈ freeE I J P f, d e.1 e.2 ≠ 0)
    (hz : ∀ i j, (i,j) ∉ freeE I J P f → d i j = 0) :
    ∃ a : ℝ, 0 < a ∧
      (∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j + a * d i j ∧ f i j + a * d i j ≤ P i j) ∧
      (freeE I J P (fun i j => f i j + a * d i j)).card < (freeE I J P f).card := by
  classical
  let moving := (freeE I J P f).filter (fun e => d e.1 e.2 ≠ 0)
  let step (e : ℕ × ℕ) : ℝ :=
    if 0 < d e.1 e.2 then (P e.1 e.2 - f e.1 e.2) / d e.1 e.2
    else f e.1 e.2 / (-d e.1 e.2)
  have hne : moving.Nonempty := by
    obtain ⟨e, he, hd⟩ := hn
    exact ⟨e, mem_filter.mpr ⟨he, hd⟩⟩
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image moving step hne
  have hem : e ∈ freeE I J P f := (mem_filter.mp he).1
  have hed : d e.1 e.2 ≠ 0 := (mem_filter.mp he).2
  have hef : 0 < f e.1 e.2 ∧ f e.1 e.2 < P e.1 e.2 := (mem_filter.mp hem).2
  let a := step e
  have ha : 0 < a := by
    dsimp only [a, step]
    rcases lt_or_gt_of_ne hed with hd | hd
    · rw [ite_eq_right (not_lt_of_ge hd.le)]
      exact div_pos hef.1 (neg_pos.mpr hd)
    · rw [ite_eq_left hd]
      exact div_pos (sub_pos.mpr hef.2) hd
  refine ⟨a, ha, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨hl, hu⟩ := hf i hi j hj
    by_cases hd : d i j = 0
    · rw [hd, mul_zero, add_zero]
      exact ⟨hl, hu⟩
    have hmov : (i,j) ∈ moving :=
      mem_filter.mpr ⟨by by_contra h; exact hd (hz i j h), hd⟩
    have hstep : a ≤ step (i,j) := hmin _ hmov
    dsimp only [step] at hstep
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · rw [ite_eq_right (not_lt_of_ge hneg.le)] at hstep
      have ht := (le_div_iff₀ (neg_pos.mpr hneg)).mp hstep
      have hb := sub_nonneg.mpr ht
      rw [mul_neg, sub_neg_eq_add] at hb
      exact ⟨hb, (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le hneg.le)).trans hu⟩
    · rw [ite_eq_left hpos] at hstep
      have ht := (le_div_iff₀ hpos).mp hstep
      exact ⟨add_nonneg hl (mul_nonneg ha.le hpos.le), le_sub_iff_add_le'.mp ht⟩
  · apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · rintro ⟨i,j⟩ hij
      by_contra h
      have hm := mem_filter.mp hij
      apply h
      refine mem_filter.mpr ⟨hm.1, ?_⟩
      have hnew : 0 < f i j + a * d i j ∧ f i j + a * d i j < P i j := hm.2
      rw [hz i j h, mul_zero, add_zero] at hnew
      exact hnew
    · intro hsub
      have hnew : 0 < f e.1 e.2 + a * d e.1 e.2 ∧
          f e.1 e.2 + a * d e.1 e.2 < P e.1 e.2 := (mem_filter.mp (hsub hem)).2
      rcases lt_or_gt_of_ne hed with hd | hd
      · have heq : a * (-d e.1 e.2) = f e.1 e.2 := by
          dsimp only [a, step]
          rw [ite_eq_right (not_lt_of_ge hd.le), div_mul_cancel₀ _ (neg_pos.mpr hd).ne']
        rw [mul_neg] at heq
        exact hnew.1.ne' (by rw [← heq, neg_add_cancel])
      · have heq : a * d e.1 e.2 = P e.1 e.2 - f e.1 e.2 := by
          dsimp only [a, step]
          rw [ite_eq_left hd, div_mul_cancel₀ _ hd.ne']
        exact hnew.2.ne (by rw [heq, add_comm, sub_add_cancel])

private theorem oneRow (J : Finset ℕ) (P f g : ℕ → ℝ)
    (hf : ∀ j ∈ J, 0 ≤ f j ∧ f j ≤ P j)
    (hg : ∀ j ∈ J, 0 ≤ g j ∧ g j ≤ P j)
    (hz : ∀ j ∈ J, ¬ (0 < f j ∧ f j < P j) → g j = f j)
    (h : ¬ ∃ j ∈ J, ∃ k ∈ J, j ≠ k ∧ (0 < f j ∧ f j < P j) ∧ (0 < f k ∧ f k < P k))
    (a : ℝ) (ha : 0 ≤ a) (hb : ∀ j ∈ J, P j ≤ a) :
    |(∑ j ∈ J, g j) - (∑ j ∈ J, f j)| ≤ a := by
  rw [← Finset.sum_sub_distrib]
  by_cases hex : ∃ j ∈ J, 0 < f j ∧ f j < P j
  · obtain ⟨j, hj, hfree⟩ := hex
    have hzero : ∀ k ∈ J, k ≠ j → g k - f k = 0 := by
      intro k hk hkj
      exact sub_eq_zero.mpr (hz k hk fun hfk => h ⟨j, hj, k, hk, hkj.symm, hfree, hfk⟩)
    rw [Finset.sum_eq_single_of_mem j hj hzero]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (hf j hj).1).trans ((hg j hj).2.trans (hb j hj)),
       (sub_le_self _ (hg j hj).1).trans ((hf j hj).2.trans (hb j hj))⟩
  · have hzero : ∀ k ∈ J, g k - f k = 0 := by
      intro k hk
      exact sub_eq_zero.mpr (hz k hk fun hfk => hex ⟨k, hk, hfk⟩)
    rw [Finset.sum_eq_zero hzero, abs_zero]
    exact ha

private theorem blendLaw (A B : RandM) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hs : u + v = 1)
    (ok : (ℕ → ℕ → ℝ) → Prop)
    (hgA : ∀ t ∈ A.S, ok (A.g t)) (hgB : ∀ t ∈ B.S, ok (B.g t)) :
    ∃ D : RandM,
      (∀ F : (ℕ → ℕ → ℝ) → ℝ,
        (∑ t ∈ D.S, D.w t * F (D.g t)) =
          u * (∑ t ∈ A.S, A.w t * F (A.g t)) +
          v * (∑ t ∈ B.S, B.w t * F (B.g t))) ∧
      ∀ t ∈ D.S, ok (D.g t) := by
  let e := fun t : ℕ => 2*t
  let o := fun t : ℕ => 2*t+1
  let S := A.S.image e ∪ B.S.image o
  let w := fun t : ℕ =>
    if t % 2 = 0 then u * A.w (t / 2) else v * B.w (t / 2)
  let g := fun t : ℕ =>
    if t % 2 = 0 then A.g (t / 2) else B.g (t / 2)
  have he (t : ℕ) : w (e t) = u * A.w t ∧ g (e t) = A.g t := by
    have h0 : e t % 2 = 0 := by unfold e; omega
    have h1 : e t / 2 = t := by unfold e; omega
    constructor <;> simp only [w, g, ite_eq_left h0, h1]
  have ho (t : ℕ) : w (o t) = v * B.w t ∧ g (o t) = B.g t := by
    have h0 : o t % 2 ≠ 0 := by unfold o; omega
    have h1 : o t / 2 = t := by unfold o; omega
    constructor <;> simp only [w, g, ite_eq_right h0, h1]
  have good : ∀ t ∈ S, 0 < w t ∧ ok (g t) := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      rw [(he r).1, (he r).2]
      exact ⟨mul_pos hu (A.pos r hr), hgA r hr⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      rw [(ho r).1, (ho r).2]
      exact ⟨mul_pos hv (B.pos r hr), hgB r hr⟩
  have dis : Disjoint (A.S.image e) (B.S.image o) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht'
    unfold e at hi
    unfold o at hj
    omega
  have einj : Set.InjOn e (A.S : Set ℕ) := by
    intro i _ j _ hij
    unfold e at hij
    omega
  have oinj : Set.InjOn o (B.S : Set ℕ) := by
    intro i _ j _ hij
    unfold o at hij
    omega
  have avg (F : (ℕ → ℕ → ℝ) → ℝ) :
      (∑ t ∈ S, w t * F (g t)) =
        u * (∑ t ∈ A.S, A.w t * F (A.g t)) +
        v * (∑ t ∈ B.S, B.w t * F (B.g t)) := by
    unfold S
    rw [Finset.sum_union dis, Finset.sum_image einj, Finset.sum_image oinj,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [(he t).1, (he t).2, mul_assoc]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [(ho t).1, (ho t).2, mul_assoc]
  have total : (∑ t ∈ S, w t) = 1 := by
    simpa only [mul_one, A.total, B.total, hs] using avg (fun _ => 1)
  exact ⟨⟨S, w, g, fun t ht => (good t ht).1, total⟩, avg, fun t ht => (good t ht).2⟩

private theorem blendPair (u v a b x y r s : ℝ)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (hs : u + v = 1) (hbal : u * a = v * b) (hrs : r * s ≤ 0) :
    u * ((x + a * r) * (y + a * s)) + v * ((x + b * (-r)) * (y + b * (-s))) ≤
      x * y := by
  have hnn : 0 ≤ u*a*a + v*b*b :=
    (add_pos (mul_pos (mul_pos hu ha) ha) (mul_pos (mul_pos hv hb) hb)).le
  calc
    _ = (u+v) * (x*y) + (u*a - v*b) * (x*s + y*r) + (u*a*a + v*b*b) * (r*s) := by ring
    _ ≤ x*y := by
      rw [hs, one_mul, sub_eq_zero.mpr hbal, zero_mul, add_zero]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hnn hrs)

private theorem blend (I J : Finset ℕ) (f d : ℕ → ℕ → ℝ)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ J, j ≠ k → d i j * d i k ≤ 0)
    (hc : ∀ j ∈ J, ∀ i ∈ I, ∀ k ∈ I, i ≠ k → d i j * d k j ≤ 0)
    (A B : RandM)
    (hA : moments I J (fun i j => f i j + a * d i j) A)
    (hB : moments I J (fun i j => f i j + b * (-d i j)) B)
    (ok : (ℕ → ℕ → ℝ) → Prop)
    (hgA : ∀ t ∈ A.S, ok (A.g t)) (hgB : ∀ t ∈ B.S, ok (B.g t)) :
    ∃ D : RandM, moments I J f D ∧ ∀ t ∈ D.S, ok (D.g t) := by
  let u := b / (a+b)
  let v := a / (a+b)
  have hu : 0 < u := div_pos hb (add_pos ha hb)
  have hv : 0 < v := div_pos ha (add_pos ha hb)
  have hs : u + v = 1 := by
    unfold u v
    rw [← add_div, add_comm b a, div_self (add_pos ha hb).ne']
  have bal : u * a = v * b := by
    unfold u v
    ring
  obtain ⟨D, avg, hD⟩ := blendLaw A B u v hu hv hs ok hgA hgB
  have pair (i j k l : ℕ) (hd : d i j * d k l ≤ 0)
      (leA : (∑ t ∈ A.S, A.w t * A.g t i j * A.g t k l) ≤
        (f i j + a * d i j) * (f k l + a * d k l))
      (leB : (∑ t ∈ B.S, B.w t * B.g t i j * B.g t k l) ≤
        (f i j + b * (-d i j)) * (f k l + b * (-d k l))) :
      (∑ t ∈ D.S, D.w t * D.g t i j * D.g t k l) ≤ f i j * f k l := by
    calc
      _ = u * (∑ t ∈ A.S, A.w t * A.g t i j * A.g t k l) +
          v * (∑ t ∈ B.S, B.w t * B.g t i j * B.g t k l) := by
        simpa only [mul_assoc] using avg (fun M => M i j * M k l)
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left leA hu.le)
        (mul_le_mul_of_nonneg_left leB hv.le)).trans
          (blendPair u v a b (f i j) (f k l) (d i j) (d k l) hu hv ha hb hs bal hd)
  refine ⟨D, ⟨?_, ?_, ?_⟩, hD⟩
  · intro i hi j hj
    calc
      _ = u * (∑ t ∈ A.S, A.w t * A.g t i j) +
          v * (∑ t ∈ B.S, B.w t * B.g t i j) := avg (fun M => M i j)
      _ = (u+v) * f i j + (u*a - v*b) * d i j := by
        rw [hA.1 i hi j hj, hB.1 i hi j hj]
        ring
      _ = f i j := by rw [hs, one_mul, sub_eq_zero.mpr bal, zero_mul, add_zero]
  · intro i hi j hj k hk hjk
    exact pair i j i k (hr i hi j hj k hk hjk)
      (hA.2.1 i hi j hj k hk hjk) (hB.2.1 i hi j hj k hk hjk)
  · intro j hj i hi k hk hik
    exact pair i j k j (hc j hj i hi k hk hik)
      (hA.2.2 j hj i hi k hk hik) (hB.2.2 j hj i hi k hk hik)

private theorem rowsM (I J : Finset ℕ) (P f d : ℕ → ℕ → ℝ) (F : Finset EdgeM)
    (hsub : F ⊆ freeE I J P f) (hz : ∀ i j, (i,j) ∉ F → d i j = 0)
    (hr : ∀ i ∈ vertsM (freeE I J P f) F Prod.fst,
      (∑ e ∈ F, if e.1 = i then d e.1 e.2 else 0) = 0)
    (hc : ∀ j ∈ vertsM (freeE I J P f) F Prod.snd,
      (∑ e ∈ F, if e.2 = j then d e.1 e.2 else 0) = 0) :
    (∀ i ∈ I, (∃ j ∈ J, ∃ k ∈ J, j ≠ k ∧
      (0 < f i j ∧ f i j < P i j) ∧ (0 < f i k ∧ f i k < P i k)) →
        (∑ j ∈ J, d i j) = 0) ∧
    (∀ j ∈ J, (∃ i ∈ I, ∃ k ∈ I, i ≠ k ∧
      (0 < f i j ∧ f i j < P i j) ∧ (0 < f k j ∧ f k j < P k j)) →
        (∑ i ∈ I, d i j) = 0) := by
  have hIJ : F ⊆ I ×ˢ J := fun _ he => (mem_filter.mp (hsub he)).1
  have aux (p : EdgeM → ℕ)
      (hu : ∀ a ∈ vertsM (freeE I J P f) F p,
        (∑ e ∈ F, if p e = a then d e.1 e.2 else 0) = 0)
      (a : ℕ) (ht : 1 < (fibreM (freeE I J P f) p a).card) :
      (∑ e ∈ I ×ˢ J, if p e = a then d e.1 e.2 else 0) = 0 := by
    have ext : (∑ e ∈ F, if p e = a then d e.1 e.2 else 0) =
        ∑ e ∈ I ×ˢ J, if p e = a then d e.1 e.2 else 0 := by
      apply sum_subset hIJ
      rintro ⟨i,j⟩ _ hn
      simp [hz i j hn]
    rw [← ext]
    by_cases ha : a ∈ F.image p
    · exact hu a (mem_filter.mpr ⟨ha, ht⟩)
    apply sum_eq_zero
    intro e he
    exact ite_eq_right (fun h => ha (mem_image.mpr ⟨e, he, h⟩))
  constructor
  · rintro i hi ⟨j,hj,k,hk,hne,hf,hg⟩
    have h := aux Prod.fst hr i (one_lt_card.mpr
      ⟨(i,j), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hf⟩,rfl⟩,
       (i,k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hk⟩,hg⟩,rfl⟩,
       fun he => hne (congrArg Prod.snd he)⟩)
    rw [sum_product_right] at h
    simpa [hi] using h
  · rintro j hj ⟨i,hi,k,hk,hne,hf,hg⟩
    have h := aux Prod.snd hc j (one_lt_card.mpr
      ⟨(i,j), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hf⟩,rfl⟩,
       (k,j), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hk,hj⟩,hg⟩,rfl⟩,
       fun he => hne (congrArg Prod.fst he)⟩)
    rw [sum_product] at h
    simpa [hj] using h

private def okM (I J : Finset ℕ) (P f g : ℕ → ℕ → ℝ) : Prop :=
  (∀ i ∈ I, ∀ j ∈ J, g i j = 0 ∨ g i j = P i j) ∧
  (∀ i ∈ I, ∀ j ∈ J, ¬ (0 < f i j ∧ f i j < P i j) → g i j = f i j) ∧
  (∀ i ∈ I, ∀ a : ℝ, 0 ≤ a → (∀ j ∈ J, P i j ≤ a) →
    |(∑ j ∈ J, g i j) - (∑ j ∈ J, f i j)| ≤ a) ∧
  (∀ j ∈ J, ∀ a : ℝ, 0 ≤ a → (∀ i ∈ I, P i j ≤ a) →
    |(∑ i ∈ I, g i j) - (∑ i ∈ I, f i j)| ≤ a)

private theorem liftOutcomeM (I J : Finset ℕ) (P f d g : ℕ → ℕ → ℝ) (a : ℝ)
    (hf : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ f i j ≤ P i j)
    (hz : ∀ i j, (i,j) ∉ freeE I J P f → d i j = 0)
    (hr : ∀ i ∈ I, (∃ j ∈ J, ∃ k ∈ J, j ≠ k ∧
      (0 < f i j ∧ f i j < P i j) ∧ (0 < f i k ∧ f i k < P i k)) →
      (∑ j ∈ J, d i j) = 0)
    (hc : ∀ j ∈ J, (∃ i ∈ I, ∃ k ∈ I, i ≠ k ∧
      (0 < f i j ∧ f i j < P i j) ∧ (0 < f k j ∧ f k j < P k j)) →
      (∑ i ∈ I, d i j) = 0)
    (hg : okM I J P (fun i j => f i j + a * d i j) g) : okM I J P f g := by
  have hfix : ∀ i ∈ I, ∀ j ∈ J, ¬ (0 < f i j ∧ f i j < P i j) → g i j = f i j := by
    intro i hi j hj h
    have hd : d i j = 0 := hz i j (fun hm => h (mem_filter.mp hm).2)
    have hh : ¬ (0 < f i j ∧ f i j < P i j) → g i j = f i j := by
      simpa only [hd, mul_zero, add_zero] using hg.2.1 i hi j hj
    exact hh h
  have hb : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ g i j ∧ g i j ≤ P i j := by
    intro i hi j hj
    have hp := (hf i hi j hj).1.trans (hf i hi j hj).2
    rcases hg.1 i hi j hj with h | h
    · rw [h]
      exact ⟨le_rfl, hp⟩
    · rw [h]
      exact ⟨hp, le_rfl⟩
  refine ⟨hg.1, hfix, ?_, ?_⟩
  · intro i hi b hb0 hP
    by_cases h : ∃ j ∈ J, ∃ k ∈ J, j ≠ k ∧
        (0 < f i j ∧ f i j < P i j) ∧ (0 < f i k ∧ f i k < P i k)
    · simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hr i hi h, mul_zero, add_zero]
        using hg.2.2.1 i hi b hb0 hP
    · exact oneRow J (P i) (f i) (g i) (hf i hi) (hb i hi) (hfix i hi) h b hb0 hP
  · intro j hj b hb0 hP
    by_cases h : ∃ i ∈ I, ∃ k ∈ I, i ≠ k ∧
        (0 < f i j ∧ f i j < P i j) ∧ (0 < f k j ∧ f k j < P k j)
    · simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hc j hj h, mul_zero, add_zero]
        using hg.2.2.2 j hj b hb0 hP
    · exact oneRow I (fun i => P i j) (fun i => f i j) (fun i => g i j)
        (fun i hi => hf i hi j hj) (fun i hi => hb i hi j hj)
        (fun i hi => hfix i hi j hj) h b hb0 hP

private def balancedM (E F : Finset EdgeM) (p : EdgeM → ℕ) (d : ℕ → ℕ → ℝ) : Prop :=
  ∀ i ∈ vertsM E F p, (∑ e ∈ F, if p e = i then d e.1 e.2 else 0) = 0

private def viableM (E F : Finset EdgeM) : Prop :=
  F.Nonempty ∧ ∃ d : ℕ → ℕ → ℝ, (∀ e ∈ F, d e.1 e.2 ≠ 0) ∧
    (∀ i j, (i,j) ∉ F → d i j = 0) ∧ balancedM E F Prod.fst d ∧ balancedM E F Prod.snd d

private theorem viableOfAdm (E G : Finset EdgeM) (hg : G.Nonempty) (ha : admissM E G) :
    ∃ F ⊆ G, viableM E F := by
  obtain ⟨d, hn, hz, hr, hc⟩ := rawDir G (vertsM E G Prod.fst) (vertsM E G Prod.snd) hg
    (by
      intro i hi
      obtain ⟨⟨a,b⟩, h, rfl⟩ := mem_image.mp (mem_filter.mp hi).1
      exact ⟨b,h⟩)
    (by
      intro j hj
      obtain ⟨⟨a,b⟩, h, rfl⟩ := mem_image.mp (mem_filter.mp hj).1
      exact ⟨a,h⟩) ha
  let F := G.filter fun e => d e.1 e.2 ≠ 0
  have hs : F ⊆ G := filter_subset _ _
  have aux (p : EdgeM → ℕ) (h : balancedM E G p d) : balancedM E F p d := by
    intro i hi
    have hi' : i ∈ vertsM E G p :=
      filter_subset_filter _ (image_mono p hs) hi
    refine Eq.trans (sum_subset hs ?_) (h i hi')
    intro e he hne
    have eq : d e.1 e.2 = 0 := by
      by_contra hn'
      exact hne (mem_filter.mpr ⟨he,hn'⟩)
    simp [eq]
  obtain ⟨x,hx,hx'⟩ := hn
  refine ⟨F,hs,⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩,d,fun _ h => (mem_filter.mp h).2,
    ?_,aux Prod.fst hr,aux Prod.snd hc⟩
  intro i j h
  by_cases hm : (i,j) ∈ G
  · by_contra hn'
    exact h (mem_filter.mpr ⟨hm,hn'⟩)
  exact hz i j hm

private theorem activeM {E F : Finset EdgeM} {d : ℕ → ℕ → ℝ} {p : EdgeM → ℕ}
    (hn : ∀ e ∈ F, d e.1 e.2 ≠ 0) (hb : balancedM E F p d) :
    ∀ i ∈ vertsM E F p, 1 < (fibreM F p i).card := by
  intro i hi
  obtain ⟨e,he,he'⟩ := mem_image.mp (mem_filter.mp hi).1
  have hf : e ∈ fibreM F p i := mem_filter.mpr ⟨he,he'⟩
  have hs := hb i hi
  rw [← sum_filter] at hs
  by_contra! le
  have eq : fibreM F p i = {e} := by
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hf) (by simpa using le) |>.symm
  change (∑ a ∈ fibreM F p i, d a.1 a.2) = 0 at hs
  rw [eq, sum_singleton] at hs
  exact hn e he hs

private theorem pairM {E F : Finset EdgeM} {d : ℕ → ℕ → ℝ} {p : EdgeM → ℕ}
    (hs : F ⊆ E) (hz : ∀ i j, (i,j) ∉ F → d i j = 0)
    (hb : balancedM E F p d)
    (hu : ∀ i ∈ vertsM E F p, (fibreM F p i).card ≤ 2)
    (x y : EdgeM) (he : p x = p y) (hne : x ≠ y) :
    d x.1 x.2 * d y.1 y.2 ≤ 0 := by
  by_cases hx : x ∈ F
  · by_cases hy : y ∈ F
    · have sub (G : Finset EdgeM) (h : F ⊆ G) : ({x,y} : Finset EdgeM) ⊆ fibreM G p (p x) :=
        insert_subset (mem_filter.mpr ⟨h hx,rfl⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨h hy,he.symm⟩))
      have card : ({x,y} : Finset EdgeM).card = 2 := by simp [hne]
      have hm : p x ∈ vertsM E F p :=
        mem_filter.mpr ⟨mem_image_of_mem p hx, by have := card_le_card (sub E hs); omega⟩
      have eq : ({x,y} : Finset EdgeM) = fibreM F p (p x) :=
        eq_of_subset_of_card_le (sub F (Subset.refl _)) ((hu _ hm).trans_eq card.symm)
      have ha := hb _ hm
      rw [← sum_filter] at ha
      change (∑ a ∈ fibreM F p (p x), d a.1 a.2) = 0 at ha
      rw [← eq, sum_pair hne] at ha
      rw [eq_neg_of_add_eq_zero_left ha, neg_mul]
      exact neg_nonpos.mpr (mul_self_nonneg _)
    · rw [hz _ _ hy, mul_zero]
  · rw [hz _ _ hx, zero_mul]

private theorem sparseM (E : Finset EdgeM) (he : E.Nonempty) :
    ∃ (F : Finset EdgeM) (d : ℕ → ℕ → ℝ), F ⊆ E ∧
      (∃ e ∈ E, d e.1 e.2 ≠ 0) ∧ (∀ i j, (i,j) ∉ F → d i j = 0) ∧
      balancedM E F Prod.fst d ∧ balancedM E F Prod.snd d ∧
      (∀ i j k, j ≠ k → d i j * d i k ≤ 0) ∧ (∀ j i k, i ≠ k → d i j * d k j ≤ 0) := by
  classical
  let S := E.powerset.filter (viableM E)
  obtain ⟨G,hG,hv⟩ := viableOfAdm E E he (adm0 E)
  obtain ⟨F,hF,hmin⟩ := exists_min_image S Finset.card
    ⟨G, mem_filter.mpr ⟨mem_powerset.mpr hG,hv⟩⟩
  obtain ⟨hs, hne, d, hn, hz, hr, hc⟩ := mem_filter.mp hF
  have sub := mem_powerset.mp hs
  obtain ⟨x,hx⟩ := hne
  have lo := lowerM E F Prod.fst (activeM hn hr)
  have hi := lowerM E F Prod.snd (activeM hn hc)
  have eq : 2 * (vertsM E F Prod.fst).card + (endsM E F Prod.fst).card = F.card ∧
      2 * (vertsM E F Prod.snd).card + (endsM E F Prod.snd).card = F.card := by
    by_cases h : F.card ≤ 1
    · have aux (p : EdgeM → ℕ) : 2 * (vertsM E F p).card + (endsM E F p).card ≤ F.card →
          2 * (vertsM E F p).card + (endsM E F p).card = F.card := by
        intro le
        have ee : vertsM E F p = ∅ := card_eq_zero.mp (by omega)
        simp [endsM,ee]
      exact ⟨aux Prod.fst lo.1, aux Prod.snd hi.1⟩
    by_contra hn'
    obtain ⟨U,hu,hun,ha⟩ := admErase E F (by omega) (by omega) (by intro; omega)
    obtain ⟨V,hv',hv''⟩ := viableOfAdm E U hun ha
    have lt := (card_le_card hv').trans_lt (card_lt_card hu)
    exact lt.not_ge (hmin V (mem_filter.mpr
      ⟨mem_powerset.mpr (hv'.trans (hu.1.trans sub)),hv''⟩))
  refine ⟨F,d,sub,⟨x,sub hx,hn x hx⟩,hz,hr,hc,?_,?_⟩
  · intro i j k n
    exact pairM sub hz hr (lo.2 eq.1) (i,j) (i,k) rfl (by simp [n])
  · intro j i k n
    exact pairM sub hz hc (hi.2 eq.2) (i,j) (k,j) rfl (by simp [n])

private theorem roundM (I J : Finset ℕ) (P : ℕ → ℕ → ℝ) (n : ℕ) :
    ∀ f : ℕ → ℕ → ℝ, (freeE I J P f).card = n →
      (∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ f i j ≤ P i j) →
      ∃ D : RandM, moments I J f D ∧ ∀ t ∈ D.S, okM I J P f (D.g t) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hn hf
    by_cases he : (freeE I J P f).Nonempty
    · obtain ⟨F,d,hs,hne,hz,hr,hc,r,c⟩ := sparseM _ he
      obtain ⟨sr,sc⟩ := rowsM I J P f d F hs hz hr hc
      have hd : ∀ i j, (i,j) ∉ freeE I J P f → d i j = 0 :=
        fun i j h => hz i j (fun h' => h (hs h'))
      have hd' : ∀ i j, (i,j) ∉ freeE I J P f → -d i j = 0 :=
        fun i j h => neg_eq_zero.mpr (hd i j h)
      obtain ⟨a,ha,hp,lt⟩ := toWall I J P f d hf hne hd
      obtain ⟨x,hx,hx'⟩ := hne
      obtain ⟨b,hb,hq,lt'⟩ := toWall I J P f (fun i j => -d i j) hf
        ⟨x,hx,neg_ne_zero.mpr hx'⟩ hd'
      obtain ⟨A,hA,hg⟩ := ih _ (lt.trans_eq hn) (fun i j => f i j + a * d i j) rfl hp
      obtain ⟨B,hB,hg'⟩ := ih _ (lt'.trans_eq hn) (fun i j => f i j + b * (-d i j)) rfl hq
      refine blend I J f d a b ha hb (fun i _ j _ k _ => r i j k)
        (fun j _ i _ k _ => c j i k) A B hA hB (okM I J P f) ?_ ?_
      · exact fun t ht => liftOutcomeM I J P f d (A.g t) a hf hd sr sc (hg t ht)
      · intro t ht
        refine liftOutcomeM I J P f (fun i j => -d i j) (B.g t) b hf hd' ?_ ?_ (hg' t ht)
        · intro i hi h
          rw [sum_neg_distrib,sr i hi h,neg_zero]
        · intro j hj h
          rw [sum_neg_distrib,sc j hj h,neg_zero]
    · let A : RandM := ⟨{0},fun _ => 1,fun _ => f,fun _ _ => zero_lt_one,by simp⟩
      refine ⟨A,⟨?_,?_,?_⟩,?_⟩
      · intro i hi j hj
        simp [A]
      · intro i hi j hj k hk h
        simp [A]
      · intro j hj i hi k hk h
        simp [A]
      · intro t ht
        change okM I J P f f
        refine ⟨?_,fun _ _ _ _ _ => rfl,?_,?_⟩
        · intro i hi j hj
          obtain ⟨le,le'⟩ := hf i hi j hj
          rcases le.eq_or_lt with h|h
          · exact Or.inl h.symm
          rcases le'.eq_or_lt with h'|h'
          · exact Or.inr h'
          exact (he ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,h,h'⟩⟩).elim
        · intro i hi a ha _
          simpa using ha
        · intro j hj a ha _
          simpa using ha

theorem Conjectures.Collatz.BridgeRandomRounding : (by
  classical
  exact (∀ (I J : Finset ℕ) (P f : ℕ → ℕ → ℝ), (∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ f i j ≤ P i j) → ∃ (S : Finset ℕ) (w : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ), (∀ t ∈ S, 0 < w t) ∧ (∑ t ∈ S, w t) = 1 ∧ (∀ t ∈ S, ∀ i ∈ I, ∀ j ∈ J, g t i j = 0 ∨ g t i j = P i j) ∧ (∀ i ∈ I, ∀ j ∈ J, (∑ t ∈ S, w t * g t i j) = f i j) ∧ (∀ t ∈ S, ∀ i ∈ I, ∀ a : ℝ, 0 ≤ a → (∀ j ∈ J, P i j ≤ a) → |(∑ j ∈ J, g t i j) - (∑ j ∈ J, f i j)| ≤ a) ∧ (∀ t ∈ S, ∀ j ∈ J, ∀ a : ℝ, 0 ≤ a → (∀ i ∈ I, P i j ≤ a) → |(∑ i ∈ I, g t i j) - (∑ i ∈ I, f i j)| ≤ a) ∧ (∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ J, j ≠ k → (∑ t ∈ S, w t * g t i j * g t i k) ≤ f i j * f i k) ∧ (∀ j ∈ J, ∀ i ∈ I, ∀ k ∈ I, i ≠ k → (∑ t ∈ S, w t * g t i j * g t k j) ≤ f i j * f k j))) := by
  classical
  intro I J P f hf
  obtain ⟨D,hm,hg⟩ := roundM I J P _ f rfl hf
  exact ⟨D.S,D.w,D.g,D.pos,D.total,fun t ht => (hg t ht).1,hm.1,
    fun t ht => (hg t ht).2.2.1,fun t ht => (hg t ht).2.2.2,hm.2⟩
