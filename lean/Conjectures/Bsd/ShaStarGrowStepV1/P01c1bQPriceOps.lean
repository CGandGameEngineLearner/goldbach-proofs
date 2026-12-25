import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P01c1aQPriceCore

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Part 1c-1b of `p617` / `L-bsd-sha-star-grow-step-v1`: `QPrice` diagonal, bounds,
movement, pull/scale, nonarch bridge (`ofUnitPrice`/`toUnitPrice`), and
`Price.{exists_powAV, scalePow}` directly on `ClosureShaAvInitialBaseV1.OAI`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/QPrice/{Diagonal,Bounds,Movement,Operations,Nonarch}.lean
- OAI/NumberTheory/RankCircuits/PriceGeometry/Basic.lean (`exists_powAV`, `scalePow`)
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore.QPrice

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaStarGrowStepV1.PriceCore
open Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore
open scoped Classical

variable {S K X Y I : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

/-! ## 1. `QPrice/Diagonal.lean` -/

lemma diagonal [Fintype I] {s : Finset S} (hs : s.Nonempty) (t : I → K) :
    p.val (Layout.shared (Subtype.val : s → S) I) (push (fun i _ => i) t) =
      soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  have eq : push (fun i (_ : s) => i) t =
      ∑ i, fun x => if x = fun _ => i then t i else 0 := by
    funext x
    simp [push_apply, eq_comm]
  rw [eq, p.direct hs]
  · simp only [p.val_delta_mul]
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
  · intro a ha i j x y h hx hy
    have ex : x = fun _ => i := by by_contra n; exact hx (ite_eq_right n)
    have ey : y = fun _ => j := by by_contra n; exact hy (ite_eq_right n)
    subst x y
    exact h ⟨a, ha⟩ rfl

lemma le_diagonal [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
    (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a, a ∉ s → ∀ i j, t i ≠ 0 → t j ≠ 0 → L.rel a (f i) (f j)) :
    p.val L (push f t) ≤ soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  rw [← p.diagonal hs]
  apply p.val_push_le_push
  intro a i j hi hj hr
  by_cases ha : a ∈ s
  · obtain rfl : i = j := hr ⟨a, ha⟩ rfl
    exact L.refl ..
  · exact h a ha i j hi hj

lemma diagonal_le [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
    (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a ∈ s, ∀ i j, t i ≠ 0 → t j ≠ 0 → L.rel a (f i) (f j) → i = j) :
    soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) ≤ p.val L (push f t) := by
  rw [← p.diagonal hs]
  apply p.val_push_le_push
  intro a i j hi hj hr b e
  subst a
  exact h b b.property i j hi hj hr

lemma val_label [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
    (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    p.val L (push f t) = soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) :=
  le_antisymm
    (p.le_diagonal hs _ _ fun a na i j _ _ => (h a i j).mpr (fun ha => (na ha).elim))
    (p.diagonal_le hs _ _ fun a ha i j _ _ r => (h a i j).mp r ha)

lemma val_uniform [Finite X] [Fintype I] [Nonempty I] {L : Layout S X} {s : Finset S}
    (hs : s.Nonempty) (f : I → X)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    p.val L (push f (fun _ => 1)) = ↑(p.width s * Real.log (Fintype.card I)) := by
  rw [p.val_label hs f _ h, soft_const]
  simp [scaleBot]

lemma val_atom [Fintype I] (a : S) (T : I → K) :
    p.val (Layout.atom a I) T =
      soft (p.width {a}) (fun i => scaleBot k (logBot (v (T i)))) := by
  simpa using p.val_label (L := Layout.atom a I) (s := {a}) (by simp) id T (by simp)

lemma val_wire (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p.val (Layout.wire a b X) (wire X K) = ↑(p.dist a b * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  have h : wire X K = push (fun x => (x, x)) (fun _ => 1) := by
    funext ⟨x, y⟩
    simp [push_apply, wire, ite_and]
  rw [h, dist_eq, Nat.card_eq_fintype_card]
  exact p.val_uniform (by simp) _ (by simp [Layout.wire, or_imp])

lemma width_mono {s t : Finset S} (h : s ⊆ t) : p.width s ≤ p.width t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [p.width_empty]
    exact p.width_nonneg _
  have : Nonempty (↥s) := hs.to_subtype
  have : Nonempty (↥t) := (hs.mono h).to_subtype
  rw [← mul_le_mul_iff_of_pos_right (Real.log_pos (show (1 : ℝ) < Fintype.card Bool by simp)),
    ← WithBot.coe_le_coe, ← p.val_shared s Bool, ← p.val_shared t Bool,
    ← push_shared, ← push_shared]
  apply p.val_push_le_push
  intro a i j _ _ hr b e
  exact hr ⟨b, h b.property⟩ e

lemma dist_nonneg (a b : S) : 0 ≤ p.dist a b := p.width_nonneg _

lemma dist_comm (a b : S) : p.dist a b = p.dist b a := by
  rw [dist_eq, dist_eq, Finset.pair_comm]

lemma val_sum_le [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, p.val L (T i) ≤ b) :
    p.val L (∑ i, T i) ≤ b + ↑(p.width s * Real.log (Fintype.card I)) :=
  (p.fold hs hL T).trans (soft_le_add_log_card (p.width_nonneg _) h)

lemma val_add_le [Finite X] {L : Layout S X} {s : Finset S}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    p.val L (T + U) ≤ max (p.val L T) (p.val L U) + ↑(p.width s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    p.val_sum_le hs hL (T := ![T, U]) (b := max (p.val L T) (p.val L U))
      (by intro i; fin_cases i <;> simp)

/-! ## 2. `QPrice/Bounds.lean` -/

lemma column_entry [Fintype Y] {g : Y → K} {c : ℝ} (h : ColumnBound v na c g) (y) :
    v (g y) ≤ c := by
  cases na
  · exact (Finset.single_le_sum (f := fun y => v (g y))
      (fun _ _ => v.nonneg _) (Finset.mem_univ y)).trans (ColumnBound.false_iff.mp h)
  · exact ColumnBound.true_iff.mp h y

lemma bounded_kernel [Fintype X] [Fintype Y] {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} {f : X × Y → K}
    (c : K) (hf : (L.prod M).Pure f)
    (hi : ∀ x, ColumnBound v na (v c) (fun y => f (x, y)))
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    p.val M U ≤ scaleBot k (logBot (v c)) + p.val L T := by
  by_cases hc : c = 0
  · have h0 x y : f (x, y) = 0 := by
      have := column_entry (hi x) y
      rw [hc, map_zero] at this
      exact v.eq_zero.mp (le_antisymm this (v.nonneg _))
    rw [show U = 0 from funext fun y => by simp [h, h0], p.val_zero]
    exact bot_le
  rw [← p.val_smul]
  refine p.mono_kernel (((L.prod M).pure_const c⁻¹).mul hf) ?_ ?_
  · intro x
    cases na
    · rw [ColumnBound.false_iff]
      simp only [map_mul, map_inv₀, ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ (v.pos hc), mul_one]
      exact ColumnBound.false_iff.mp (hi x)
    · rw [ColumnBound.true_iff]
      intro y
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (v.pos hc), mul_one]
      exact ColumnBound.true_iff.mp (hi x) y
  · intro y
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]

lemma na_kernel (p : QPrice S v true k) [Fintype X] [Fintype Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X × Y → K}
    {b : WithBot ℝ} (hf : (L.prod M).Pure f)
    (hi : ∀ i, scaleBot k (logBot (v (f i))) ≤ b)
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    p.val M U ≤ b + p.val L T := by
  rcases isEmpty_or_nonempty (X × Y) with hem | hn
  · rw [show U = 0 from funext fun y => by
      rw [h, Finset.sum_eq_zero (fun x _ => isEmptyElim (x, y))]
      rfl, p.val_zero]
    exact bot_le
  · obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (f i))
      Finset.univ_nonempty
    exact (p.bounded_kernel (f i) hf (fun x => ColumnBound.true_iff.mpr
      (fun y => hmax (x, y) (Finset.mem_univ _))) h).trans (add_le_add (hi i) le_rfl)

lemma width_singleton_na (p : QPrice S v true k) (a : S) : p.width {a} = 0 := by
  apply le_antisymm _ (p.width_nonneg _)
  rw [← mul_le_mul_iff_of_pos_right (Real.log_pos one_lt_two), zero_mul]
  have pair_val : p.val (Layout.atom a Bool) (fun _ => 1) = ↑(p.width {a} * Real.log 2) := by
    rw [p.val_atom, soft_const]
    simp [scaleBot]
  have h : ↑(p.width {a} * Real.log 2) ≤ scaleBot k (logBot (v (1 : K))) := by
    let L := Layout.subsingle S Unit
    rw [← pair_val, ← add_zero (scaleBot ..), ← p.val_one L]
    exact p.bounded_kernel 1 ((L.prod (Layout.atom a Bool)).pure_const 1)
      (fun _ => by simp) (by simp)
  rw [map_one, logBot_one] at h
  rw [show (0 : WithBot ℝ) = ((0 : ℝ) : WithBot ℝ) from rfl, scaleBot_coe, mul_zero,
    WithBot.coe_le_coe] at h
  exact h

/-! ## 3. `QPrice/Movement.lean` -/

lemma via_wire [Finite X] [Finite Y] (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((Layout.atom b X).prod L) T ≤
      p.val ((Layout.atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  let := Fintype.ofFinite X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (Layout.atom a X)
    (fun q => ((q.2, q.1.2), (q.2, q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2, h.1.2⟩, h.2, h.1.1⟩)
    (by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp; aesop) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])

lemma width_insert (s : Finset S) {a : S} (ha : a ∈ s) (b : S) :
    p.width (insert b s) ≤ p.width s + p.dist a b := by
  let L := Layout.shared (Subtype.val : s → S) Bool
  let f (i : Bool) := (i, fun _ : s => i)
  have h x : p.val ((Layout.atom x Bool).prod L) (push f (fun _ => 1)) =
      ↑(p.width (insert x s) * Real.log (Fintype.card Bool)) := by
    refine p.val_uniform (by simp) f ?_
    intro y i j
    constructor
    · intro r hy
      rcases Finset.mem_insert.mp hy with e | hs
      · exact r.1 e
      · exact r.2 ⟨y, hs⟩ rfl
    · intro e
      exact ⟨fun hy => e (Finset.mem_insert.mpr (.inl hy)), fun i h =>
        e (Finset.mem_insert.mpr (.inr (h.symm ▸ i.property)))⟩
  have w := p.via_wire L (push f (fun _ => 1)) a b
  rw [h, h, Finset.insert_eq_of_mem ha, p.val_wire, Nat.card_eq_fintype_card,
    ← WithBot.coe_add, WithBot.coe_le_coe, ← add_mul,
    mul_le_mul_iff_of_pos_right (Real.log_pos (by simp))] at w
  exact w

lemma width_le_star (a : S) (s : Finset S) :
    p.width s ≤ p.dist a a + ∑ b ∈ s, p.dist a b := by
  refine (p.width_mono (Finset.subset_insert a s)).trans ?_
  induction s using Finset.induction_on with
  | empty => simp [dist_eq]
  | insert b s hb ih =>
    rw [Finset.insert_comm, Finset.sum_insert hb, add_comm (p.dist a b), ← add_assoc]
    exact (p.width_insert _ (Finset.mem_insert_self ..) _).trans (add_le_add ih le_rfl)

/-! ## 4. `QPrice/Operations.lean` -/

def pull {S' : Type} (f : S' → S) : QPrice S' v na k where
  val L := p.val (L.map f)
  val_eq_bot := p.val_eq_bot
  val_tmul := by intros; rw [Layout.map_prod, p.val_tmul]
  val_smul := by intros; rw [p.val_smul]
  mono_kernel hf hi h :=
    p.mono_kernel (by rw [← Layout.map_prod]; exact hf.map f) hi h
  binary s hs := by
    obtain ⟨c, h⟩ := p.binary (s.image f) (hs.image f)
    refine ⟨c, fun L hL => h (L.map f) ?_⟩
    rw [L.supp_map, Finset.coe_image]
    exact Set.image_mono hL

lemma pull_val [Finite X] {S' : Type} (f : S' → S) (L : Layout S' X) (T) :
    (p.pull f).val L T = p.val (L.map f) T := rfl

lemma pull_width {S' : Type} (f : S' → S) (s : Finset S') :
    (p.pull f).width s = p.width (s.image f) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.image_empty, width_empty, width_empty]
  have : Nonempty (↥s) := hs.to_subtype
  rw [← mul_left_inj' (Real.log_pos (show (1 : ℝ) < Fintype.card Bool by simp)).ne',
    ← WithBot.coe_eq_coe, ← val_shared, pull_val, ← push_shared]
  refine p.val_uniform (hs.image f) _ (fun a i j => ⟨?_, ?_⟩)
  · intro h ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact h b rfl ⟨b, hb⟩ rfl
  · intro e b hb c hc
    subst b
    exact e (Finset.mem_image.mpr ⟨_, c.property, hb⟩)

lemma pull_dist {S' : Type} (f : S' → S) (a b : S') :
    (p.pull f).dist a b = p.dist (f a) (f b) := by
  simp [dist_eq, pull_width]

/-! ## 5. `QPrice/Nonarch.lean` -/

private lemma logBot_mono_local {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    logBot a ≤ logBot b := by
  by_cases h0 : a = 0
  · subst h0; simp [logBot]
  · have hb : b ≠ 0 := (lt_of_lt_of_le (lt_of_le_of_ne ha (Ne.symm h0)) hab).ne'
    simp only [logBot, h0, hb, ↓reduceIte, WithBot.coe_le_coe]
    exact Real.log_le_log (lt_of_le_of_ne ha (Ne.symm h0)) hab

private lemma logBot_le_one_iff {a : ℝ} (ha : 0 ≤ a) : logBot a ≤ 0 ↔ a ≤ 1 := by
  by_cases h0 : a = 0
  · subst h0; simp [logBot]
  · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    simp only [logBot, h0, ↓reduceIte, ← WithBot.coe_zero, WithBot.coe_le_coe]
    exact Real.log_nonpos_iff ha

def toPrice (p : QPrice S v true k) {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (e : ∀ c, scaleBot k (logBot (v c)) = logBot (w c)) :
    Price p.width w where
  val := p.val
  ultra := hw
  val_eq_bot := p.val_eq_bot
  val_tmul := p.val_tmul
  val_smul L c T := by rw [p.val_smul, e]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hi h
    let := Fintype.ofFinite Y
    refine (p.na_kernel (b := 0) hf ?_ h).trans (zero_add _).le
    intro i
    rw [e]
    exact (logBot_le_one_iff (w.nonneg _)).mpr (hi i)
  width_nonneg s _ := p.width_nonneg s
  width_singleton := p.width_singleton_na
  direct := p.direct

def ofPrice {w : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (q : Price W w) (hk : 0 ≤ k)
    (e : ∀ c, scaleBot k (logBot (v c)) = logBot (w c)) :
    QPrice S v true k where
  val := q.val
  val_eq_bot := q.val_eq_bot
  val_tmul := q.val_tmul
  val_smul L c T := by rw [q.val_smul, e]
  mono_kernel hf hi h := by
    refine q.mono_kernel hf ?_ h
    rintro ⟨x, y⟩
    rw [← logBot_le_one_iff (w.nonneg _), ← e]
    have hm := scaleBot_mono hk (logBot_mono_local (v.nonneg _) (ColumnBound.true_iff.mp (hi x) y))
    simpa [logBot, scaleBot] using hm
  binary s hs := ⟨W s * Real.log (Fintype.card Bool), fun L hL T U => by
    let f : Bool → _ → K := fun b => if b then T else U
    have hsum : T + U = ∑ b : Bool, f b := by simp [f]
    rw [hsum]
    refine PriceCore.val_sum_le q hs hL (fun b => ?_)
    cases b <;> simp [f]⟩

lemma ofPrice_width {w : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (q : Price W w) (hk : 0 ≤ k)
    (e : ∀ c, scaleBot k (logBot (v c)) = logBot (w c))
    {s : Finset S} (hs : s.Nonempty) : (ofPrice q hk e).width s = W s := by
  have : Nonempty (↥s) := hs.to_subtype
  rw [← mul_left_inj' (Real.log_pos (show (1 : ℝ) < Fintype.card Bool by simp)).ne',
    ← WithBot.coe_eq_coe, ← val_shared]
  simpa [ofPrice, Nat.card_eq_fintype_card] using
    PriceCore.val_shared q (Subtype.val : s → S) Bool

def toUnitPrice (p : QPrice S v true 1) (hv : IsNonarchimedean v) :
    Price p.width v := toPrice p hv (by simp)

def ofUnitPrice {W : Finset S → ℝ} (q : Price W v) : QPrice S v true 1 :=
  ofPrice q zero_le_one (by simp)

lemma ofUnitPrice_dist {W : Finset S → ℝ} (q : Price W v) :
    (ofUnitPrice q).dist = q.d := by
  funext x y
  exact ofPrice_width q zero_le_one (by simp) (by simp)

/-! ## 6. `Price.{exists_powAV, scalePow}` (`PriceGeometry/Basic.lean`) -/

private lemma powUltra {W : Finset S → ℝ} (q : Price W v) {r : ℝ} (hr : 0 < r) :
    IsNonarchimedean (fun x => v x ^ r) := by
  intro x y
  rcases le_max_iff.mp (q.ultra x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.nonneg _) h hr.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.nonneg _) h hr.le)

lemma exists_powAV {W : Finset S → ℝ} (q : Price W v) {r : ℝ} (hr : 0 < r) :
    ∃ v' : AbsoluteValue K ℝ, ∀ x, v' x = v x ^ r :=
  ⟨⟨{ toFun := fun x => v x ^ r
      map_mul' := fun x y => by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)] },
    fun x => Real.rpow_nonneg (v.nonneg x) _,
    fun x => by simp [Real.rpow_eq_zero_iff_of_nonneg (v.nonneg _), hr.ne'],
    fun x y => (powUltra q hr x y).trans
      (max_le (le_add_of_nonneg_right (Real.rpow_nonneg (v.nonneg y) _))
              (le_add_of_nonneg_left (Real.rpow_nonneg (v.nonneg x) _)))⟩,
   fun _ => rfl⟩

def scalePow {W : Finset S → ℝ} (q : Price W v) {r : ℝ} (hr : 0 < r)
    {v' : AbsoluteValue K ℝ} (hv : ∀ x, v' x = v x ^ r) :
    Price (r • W) v' where
  val L t := scaleBot r (q.val L t)
  ultra x y := by rw [hv, hv, hv]; exact powUltra q hr x y
  val_eq_bot := scaleBot_eq_bot.trans q.val_eq_bot
  val_tmul _ _ _ _ := by rw [q.val_tmul, scaleBot_add]
  val_smul L c t := by
    rw [q.val_smul, scaleBot_add]
    congr 1
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    simp [logBot, hc, scaleBot_coe, hv, (Real.rpow_pos_of_pos (v.pos hc) r).ne',
      Real.log_rpow (v.pos hc)]
  mono_kernel hf hi h := scaleBot_mono hr.le (q.mono_kernel hf (by
    intro i
    apply (Real.rpow_le_rpow_iff (v.nonneg _) zero_le_one hr).mp
    rw [Real.one_rpow, ← hv]
    exact hi _) h)
  width_nonneg _ hs := mul_nonneg hr.le (q.width_nonneg _ hs)
  width_singleton a := by simp [q.width_singleton]
  direct hs hL ht := by rw [q.direct hs hL ht, scale_soft hr]; rfl

end Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore.QPrice
