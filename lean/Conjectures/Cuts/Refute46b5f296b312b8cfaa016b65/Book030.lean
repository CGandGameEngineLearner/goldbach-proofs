import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book018
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book020
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Polynomial
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label

open Finset

def cap (w a : ℕ) := (w / 2) / (1 + a)

def blocks (w a n : ℕ) := min n (n / cap w a + 1)

theorem cap_bound (w a : ℕ) : cap w a * (1 + a) ≤ w / 2 := Nat.div_mul_le_self _ _

theorem block_space {w a : ℕ} (hw : 64 ≤ w) (ha : a ≤ w / 4) (n : ℕ) :
    n ≤ blocks w a n * cap w a := by
  have hc : 0 < cap w a := Nat.div_pos (by omega) (by omega)
  unfold blocks
  rcases min_choice n (n / cap w a + 1) with h|h <;> rw [h]
  · exact Nat.le_mul_of_pos_right _ hc
  · rw [mul_comm]; exact (Nat.lt_mul_div_succ n hc).le

private theorem block_cost {w a : ℕ} (hw : 64 ≤ w) (ha : a ≤ w / 4) (n : ℕ) :
    w * blocks w a n ≤ 8 * ((1 + a) * n) + w := by
  have h : w / 2 < (1 + a) * (cap w a + 1) := Nat.lt_mul_div_succ _ (by omega)
  have h' : w ≤ 8 * ((1 + a) * cap w a) := by rw [mul_add, mul_one] at h; omega
  calc
    _ ≤ w * (n / cap w a + 1) := Nat.mul_le_mul_left _ (min_le_right _ _)
    _ ≤ 8 * ((1 + a) * cap w a) * (n / cap w a) + w := by
      rw [mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h') _
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      gcongr
      exact Nat.mul_div_le _ _

theorem choose_rows {I : Type} [Fintype I] {w s : ℕ} (hw : 64 ≤ w)
    (hI : Fintype.card I ≤ 2 ^ (w / 4)) (a n : I → ℕ) (ha : ∀ i, a i ≤ w / 4)
    (hs : ∑ i, (1 + a i) * n i ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1)) :
    ∃ j : ℕ, w ≤ j ∧ j + 1 ≤ 2 * w ∧ (∑ i, blocks w (a i) (n i)) ≤ 2 ^ j ∧
      2 ^ j * (1 + j) ≤ 40 * (s + w * 2 ^ w) := by
  let R := ∑ i, blocks w (a i) (n i)
  have ht : R ≤ s := le_trans (sum_le_sum fun i _ =>
    (min_le_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))) hs
  have hc : w * R ≤ 8 * s + w * 2 ^ w := by
    have h := sum_le_sum (s := univ) fun i _ => block_cost hw (ha i) (n i)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
    have hcard := hI.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show w / 4 ≤ w by omega))
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left 8 hs) (by rw [mul_comm _ w]; gcongr))
  by_cases hR : R ≤ 2 ^ w
  · refine ⟨w, le_rfl, by omega, hR, ?_⟩
    nlinarith [Nat.mul_le_mul_left (2 ^ w) (show 1 ≤ w by omega)]
  let j := Nat.clog 2 R
  have hlo : w < j := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (lt_of_not_ge hR)
  have hhi : j ≤ 2 * w - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (ht.trans hs')
  refine ⟨j, hlo.le, by omega, Nat.le_pow_clog (by decide) _, ?_⟩
  have hp : 2 ^ j ≤ 2 * R := by
    have he : 2 ^ (j - 1) < R := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    omega
  calc
    _ ≤ (2 * R) * (2 * w) := Nat.mul_le_mul hp (by omega)
    _ ≤ _ := by nlinarith only [hc, Nat.zero_le s, Nat.zero_le (w * 2 ^ w)]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
open Finset Classical Transcript

variable {F X I R : Type} [Field F] [Fintype I]

private theorem group [Fintype R] {w : ℕ} (hw : 64 ≤ w) (hI : Fintype.card I ≤ w / 4)
    (k : (I → Bool) → F) (r : R → I → X) :
    ∃ (f : (Fin (w / 2) → Bool) → F)
      (q : Fin (blocks w (Fintype.card I) (Fintype.card R)) → Fin (w / 2) → X ⊕ Bool),
      ∀ x : X → Bool, ∏ i, f (Sum.elim x id ∘ q i) = ∏ j, k (x ∘ r j) := by
  let C := Fin (cap w (Fintype.card I))
  let B := Fin (blocks w (Fintype.card I) (Fintype.card R))
  let col : C × Option I ↪ Fin (w / 2) := (Function.Embedding.nonempty_of_card_le
    (by simpa [C, add_comm] using cap_bound w (Fintype.card I))).some
  let idx : R ↪ B × C := (Function.Embedding.nonempty_of_card_le
    (by simpa [B, C] using block_space hw hI (Fintype.card R))).some
  let taps (j : R) (i : Option I) : X ⊕ Bool := i.elim (.inr true) (fun t => .inl (r j t))
  let p := Function.extend idx taps (fun _ _ => .inr false)
  let q (b : B) := Function.extend col (fun i => p (b, i.1) i.2) (fun _ => .inr false)
  let f (y : Fin (w / 2) → Bool) :=
    ∏ c : C, if y (col (c, none)) then k (fun i => y (col (c, some i))) else 1
  refine ⟨f, q, fun x => ?_⟩
  let g (i : B × C) := if Sum.elim x id (p i none)
    then k (fun j => Sum.elim x id (p i (some j))) else 1
  have he (b : B) : f (Sum.elim x id ∘ q b) = ∏ c, g (b, c) := by
    simp only [f, q, Function.comp_apply, col.injective.extend_apply, g]
  simp only [he]
  rw [← Fintype.prod_prod_type g, ← prod_subset (subset_univ (univ.image idx))]
  · rw [prod_image idx.injective.injOn]
    simp [g, p, idx.injective.extend_apply, taps, Function.comp_def]
  · intro i _ hi
    have hn : ¬∃ j, idx j = i := by simpa using hi
    simp [g, p, Function.extend_apply' _ _ _ hn]

variable [Fintype X] {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

theorem packed_calls {w u s : ℕ} (hw : 64 ≤ w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hI : Fintype.card I ≤ 2 ^ (w / 4)) (hA : ∀ i, Fintype.card (A i) ≤ w / 4)
    (hs : ∑ i, (1 + Fintype.card (A i)) * Fintype.card (B i) ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1))
    (k : (i : I) → (A i → Bool) → F) (r : (i : I) → B i → A i → X) :
    WideWeight F u (SortTables F w) (fun x => ∏ i, ∏ j, k i (x ∘ r i j))
      (4 * Fintype.card X + 440000 * (s + w * 2 ^ w)) := by
  obtain ⟨j, hj, hj', hrows, hcost⟩ := choose_rows hw hI _ _ hA hs hs'
  choose f t ht using fun i => group hw (hA i) (k i) (r i)
  let R := Σ i, Fin (blocks w (Fintype.card (A i)) (Fintype.card (B i)))
  let Y := Fin (w / 4) ⊕ Fin (w / 2)
  let name : I ↪ (Fin (w / 4) → Bool) := (Function.Embedding.nonempty_of_card_le (by simpa using hI)).some
  let F₀ (y : Y → Bool) := Function.extend name f (fun _ _ => 1) (y ∘ Sum.inl) (y ∘ Sum.inr)
  let read (a : R) : Y → X ⊕ Bool := Sum.elim (Sum.inr ∘ name a.1) (t a.1 a.2)
  have he (x : X → Bool) (a : R) : F₀ (Sum.elim x id ∘ read a) =
      f a.1 (Sum.elim x id ∘ t a.1 a.2) := by
    change Function.extend name f _ (name a.1) _ = _
    rw [name.injective.extend_apply]
    rfl
  have hu' : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u := by
    refine le_trans ?_ ha
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj')) (by omega)
  have h := dictionary hj hj' hu hu' (by simp [Y]; omega) (by simpa [R] using hrows) F₀ read
  intro a e
  obtain ⟨n, hn, h⟩ := h a e
  refine ⟨n, by rw [mul_assoc] at hn; omega, ?_⟩
  have eq (x : X → Bool) : (∏ i : R, F₀ (Sum.elim x id ∘ read i)) = ∏ i, ∏ j, k i (x ∘ r i j) := by
    simp only [he, R, Fintype.prod_sigma, ht]
  simpa only [eq] using h

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
open Classical Finset Transcript Install Processor

variable {F V X : Type} [Field F] [Fintype V] [Fintype X]

abbrev args (T : Table F) := Wire.pair T.1 T.2.1

def applyTable (T : Table F) (x : Val (args T)) : F := T.2.2 x.1 x.2

def tableBits (T : Table F) (x : slots (args T) → Bool) : F :=
  applyTable T ((bits (args T)).symm x)

theorem bend {u : ℕ} {M : Set (Table F)} (hu : 3 ≤ u) (T : Table F)
    (ht : arity T ≤ u) (hk : arity T ≤ 3 ∨ T ∈ M) :
    ∃ s ≤ 9 * (1 + arity T), Wide F u M (args T) .unit (fun x _ => applyTable T x) s := by
  obtain ⟨a, b, k⟩ := T
  let v := Wide.table a b k ht hk
  obtain ⟨m, hm, l⟩ := DNet.id F b
  obtain ⟨n, hn, l⟩ := l.includeWide (L := M) hu
  obtain ⟨p, hp, r⟩ := (Tagged.cap (F := F) b).includeWide (L := M) hu
  have h := (v.par l).comp r
  refine ⟨1 + (wd a + wd b) + n + p, by unfold arity; dsimp; omega, ?_⟩
  convert h using 1
  funext x _
  change k x.1 x.2 = ∑ y : Val b × Val b,
    (k x.1 y.1 * if x.2 = y.2 then 1 else 0) * if y.1 = y.2 then 1 else 0
  simp [Fintype.sum_prod_type, mul_ite]

variable (T : V → Table F) (L : Finset (Table F))

private def regroup : (Σ t : ↥L, {v // T v = t.val}) ≃ {v // T v ∈ L} where
  toFun x := ⟨x.2.val, x.2.property.symm ▸ x.1.property⟩
  invFun x := ⟨⟨T x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  left_inv := by rintro ⟨⟨t, ht⟩, ⟨v, h⟩⟩; change T v = t at h; subst t; rfl
  right_inv _ := rfl

theorem tape {w u s : ℕ} (hw : 64 ≤ w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hL : L.card ≤ 2 ^ (w / 4)) (ht : ∀ t ∈ L, arity t ≤ w / 4)
    (hs : ∑ v, (1 + arity (T v)) ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1))
    (r : ∀ v, slots (args (T v)) → X) :
    WideWeight F u (SortTables F w) (fun x => ∏ v : {v // T v ∈ L}, tableBits (T v) (x ∘ r v))
      (4 * Fintype.card X + 440000 * (s + w * 2 ^ w)) := by
  let A (t : ↥L) := slots (args t.val)
  let B (t : ↥L) := {v // T v = t.val}
  let read (t : ↥L) (v : B t) : A t → X := cast (congrArg (fun t => slots (args t) → X) v.property) (r v.val)
  have card (t : ↥L) : Fintype.card (A t) = arity t.val := card_slots _
  have cost : ∑ t, (1 + Fintype.card (A t)) * Fintype.card (B t) ≤ s := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun v => T v ∈ L) (fun v => 1 + arity (T v))
    have h' : (∑ v : {v // T v ∈ L}, (1 + arity (T v))) ≤ s := (Nat.le_add_right _ _).trans (h.le.trans hs)
    rw [← (regroup T L).sum_comp, Fintype.sum_sigma] at h'
    refine le_trans ?_ h'
    apply sum_le_sum
    intro t _
    have he (v : B t) : T ((regroup T L ⟨t, v⟩).val) = t.val := v.property
    simp [he, card, B, mul_comm]
  have H := packed_calls hw hu ha (by simpa using hL) (fun t => by rw [card]; exact ht _ t.property)
    cost hs' (fun t => tableBits t.val) read
  convert H using 1
  funext x
  rw [← (regroup T L).prod_comp, Fintype.prod_sigma]
  apply prod_congr rfl
  intro t _
  apply prod_congr rfl
  intro v _
  obtain ⟨t, ht⟩ := t
  obtain ⟨v, hv⟩ := v
  change T v = t at hv
  subst t
  rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Transcript Install Classical

variable {F I J X Y R : Type} [Field F] [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [Fintype R] {w j u m n : ℕ}

variable (f : (I → Bool) → J → Bool) (input : R → I → X ⊕ Bool) (output : R × J ≃ Y)

def applyRows (x : X → Bool) (y : Y) : Bool :=
  let z := output.symm y
  f (Sum.elim x id ∘ input z.1) z.2

theorem transform (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (hI : Fintype.card I + Fintype.card J < j) (hR : Fintype.card R ≤ 2 ^ j) :
    WideWeight F u (SortTables F w)
      (fun x : X ⊕ Y → Bool => if applyRows f input output (x ∘ Sum.inl) = x ∘ Sum.inr then 1 else 0)
      (4 * Fintype.card (X ⊕ Y) + 11000 * 2 ^ j * (1 + j)) := by
  let k (v : I ⊕ J → Bool) : F := if f (v ∘ Sum.inl) = v ∘ Sum.inr then 1 else 0
  let r (p : R) : I ⊕ J → (X ⊕ Y) ⊕ Bool :=
    Sum.elim (fun i => Sum.map Sum.inl id (input p i)) (fun t => .inl (.inr (output (p, t))))
  have H := dictionary hj hj' hu ha (by simpa using hI) hR k r
  convert H using 1
  funext x
  have hk (p) : k (Sum.elim x id ∘ r p) =
      if ∀ t, applyRows f input output (x ∘ Sum.inl) (output (p, t)) = x (.inr (output (p, t)))
      then 1 else 0 := by
    have e : (Sum.elim x id ∘ r p) ∘ Sum.inl = Sum.elim (x ∘ Sum.inl) id ∘ input p := by
      funext t
      simp only [Function.comp_apply, r, Sum.elim_inl]
      cases input p t <;> rfl
    simp only [k, e, funext_iff, applyRows, Equiv.symm_apply_apply]
    rfl
  simp_rw [hk]
  by_cases he : applyRows f input output (x ∘ Sum.inl) = x ∘ Sum.inr
  · simp [he]
  · rw [ite_eq_right he, eq_comm]
    obtain ⟨y, hy⟩ := Function.ne_iff.mp he
    obtain ⟨⟨p, t⟩, rfl⟩ := output.surjective y
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right (fun h => hy (h t)))

theorem bind {L : Set (Table F)} {f : (X → Bool) → Y → Bool} {k : (X ⊕ Y → Bool) → F}
    (hu : 3 ≤ u)
    (hf : WideWeight F u L (fun x => if f (x ∘ Sum.inl) = x ∘ Sum.inr then 1 else 0) m)
    (hk : WideWeight F u L k n) :
    WideWeight F u L (fun x => k (Sum.elim x (f x)))
      (8 * (Fintype.card X + Fintype.card Y) + 9 * (m + n)) := by
  let test (x : X ⊕ Y → Bool) : F := if f (x ∘ Sum.inl) = x ∘ Sum.inr then 1 else 0
  let jobs (b : Bool) := if b then test else k
  let costs (b : Bool) := if b then m else n
  have ready (b : Bool) : WideWeight F u L (jobs b) (costs b) := by
    cases b
    · exact hk
    · exact hf
  have H := wide_sum jobs (fun _ => id) costs hu ready
  convert H using 1
  · funext x
    simp [weightedSum, jobs, test, Function.comp_def]
    change k (Sum.elim x (f x)) = ∑ y, (if f x = y then 1 else 0) * k (Sum.elim x y)
    simp [ite_mul]
  · simp [costs]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Transcript Messages Install
open scoped Classical

variable (F : Type) [Field F] {X : Type} [Fintype X] {w j u H z : ℕ}

def packetRows (tap : Fin (2 ^ j) → slots (Messages.row H z) → X ⊕ Bool) (x : X → Bool) :=
  List.ofFn (fun i => (bits (Messages.row H z)).symm (Sum.elim x id ∘ tap i))

def paired (l : List (Val (Messages.row H z))) : Prop := (l.map (reverse H z)).Perm l

theorem sorted_iff {a : Wire} [LinearOrder (Val a)] (x y : Val (tree j a)) :
    sortTree j x = sortTree j y ↔ (flatten j y).Perm (flatten j x) := by
  constructor
  · intro h; exact (sortTree_perm j y).symm.trans (h ▸ sortTree_perm j x)
  · intro h
    exact Tagged.unique_sort j y (sortTree j x) ((sortTree_perm ..).trans h.symm) (sortTree_sorted ..)

theorem packet_with {G : Set (Table F)}
    (admitSort : ∀ (_ : LinearOrder (Val (Messages.row H z))),
      Fast F (Messages.row H z) → sorter F (Messages.row H z) j ∈ G)
    (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hh : H + z + 2 ≤ 4 * w)
    (tap : Fin (2 ^ j) → slots (Messages.row H z) → X ⊕ Bool) :
    WideWeight F u G (fun x => if paired (packetRows tap x) then 1 else 0)
      (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) := by
  let a := Messages.row H z
  let b := tree j a
  have hw : wd a = H + z + 2 := wd_word _
  obtain ⟨o, ho⟩ := Tagged.exists_comparator F a
  let _ := o
  have hf : Fast F a := ho.mono (by omega)
  have hsort : DWide F u G b b (sortTree j) (1 + 2 * 2 ^ j * wd a) := by
    rw [← arity_sorter F a j]
    exact ⟨_, le_rfl, Wide.table _ _ _ (by change Processor.arity (sorter F a j) ≤ u; rw [arity_sorter, hw]; exact ha)
      (.inr (admitSort o hf))⟩
  obtain ⟨L, hL⟩ := Layout.exists_tree a j
  let f := Function.uncurry tap
  intro c e
  have read := (tap_depends f).bnet F c b e L.positions
  have prep := (DNet.id F b).pair (Tagged.mapRows_net (reverse_net F H z) j)
  obtain ⟨m, hm, h⟩ := (DWide.of_dnet hu (read.comp prep)).comp (hsort.par hsort)
  obtain ⟨n, hn, cap⟩ := (Tagged.cap (F := F) b).includeWide (L := G) hu
  refine ⟨m + n, ?_, ?_⟩
  · simp only [b, wd_tree, hw, Fintype.card_prod, Fintype.card_fin, localCost] at hm hn
    rw [MatrixExponent.card_slots, wd_word] at hm
    have hk := Nat.mul_le_mul_left (2 ^ j) hh
    have := Nat.two_pow_pos j
    ring_nf at hm hn hk ⊢
    omega
  · have hc := h.comp cap
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc
    convert hc using 1
    funext x _
    let y := (bits b).symm (Sum.elim (bits c x ∘ e) id ∘ f ∘ L.positions.symm)
    have hy : flatten j y = packetRows tap (bits c x ∘ e) := by
      rw [← hL]
      unfold packetRows
      congr 1
      funext i
      simp only [Layout.read, y, b, Equiv.apply_symm_apply, Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    change (if paired _ then (1 : F) else 0) =
      if sortTree j y = sortTree j (Tagged.mapRows (reverse H z) j y) then 1 else 0
    simp only [sorted_iff, Tagged.flatten_mapRows, hy, paired]
    split <;> simp_all

theorem packet (hj : w ≤ j) (hj' : j ≤ 2 * w) (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hl : w ≤ H + z + 2) (hh : H + z + 2 ≤ 4 * w)
    (tap : Fin (2 ^ j) → slots (Messages.row H z) → X ⊕ Bool) :
    WideWeight F u (SortTables F w) (fun x => if paired (packetRows tap x) then 1 else 0)
      (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) := by
  apply packet_with F _ hu ha hh tap
  intro o hf
  have hw : wd (Messages.row H z) = H + z + 2 := wd_word _
  exact ⟨j, Messages.row H z, o, hf, hj, hj', hw.ge.trans' hl, hw.le.trans hh, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Transcript.Messages
open scoped Classical

structure PacketPlan (I : Type) (H : ℕ) where
  head : I → Val (word (H + 2))
  peer : Equiv.Perm I
  inactive : ∀ i, (head i).1 = false → peer i = i
  pairs : ∀ i, head (peer i) = opposite (head i)
  unique : ∀ i k, (head i).1 = true → head i = head k → i = k

namespace PacketPlan
variable {I : Type} {H z j : ℕ} (p : PacketPlan I H) (e : I ↪ Fin (2 ^ j))
    (v : I → Val (word z))

def packed : Fin (2 ^ j) → Val (row H z) :=
  Function.extend e (fun i => assemble (p.head i) (v i)) (fun _ => Lookup.zero _)

@[simp] theorem packed_apply (i : I) : p.packed e v (e i) = assemble (p.head i) (v i) :=
  e.injective.extend_apply _ _ _

theorem packed_other (i : Fin (2 ^ j)) (hi : i ∉ Set.range e) :
    p.packed e v i = Lookup.zero _ :=
  Function.extend_apply' _ _ _ hi

theorem matching : paired (List.ofFn (p.packed e v)) ↔
    ∀ i, (p.head i).1 = true → v (p.peer i) = v i := by
  unfold paired
  constructor
  · intro hs i hi
    have hh : reverse H z (p.packed e v (e i)) ∈ List.ofFn (p.packed e v) :=
      hs.subset (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨_, rfl⟩))
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hh
    rw [packed_apply, reverse_assemble, ← p.pairs] at hk
    have hp : (p.head (p.peer i)).1 = true := by rw [p.pairs]; exact hi
    by_cases he : k ∈ Set.range e
    · obtain ⟨l, rfl⟩ := he
      rw [packed_apply] at hk
      have he := congrArg (header H z) hk
      simp only [header_assemble] at he
      have := p.unique _ _ hp he.symm
      subst l
      exact assemble_injective _ hk
    · rw [packed_other _ _ _ _ he] at hk
      have h := congrArg Prod.fst hk
      change false = (p.head (p.peer i)).1 at h
      rw [hp] at h
      contradiction
  · intro h
    rw [List.map_ofFn]
    have he : reverse H z ∘ p.packed e v = p.packed e v ∘ p.peer.viaEmbedding e := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hk
        rw [Equiv.Perm.viaEmbedding_apply, packed_apply, packed_apply, reverse_assemble, ← p.pairs]
        cases hi : (p.head i).1
        · rw [p.inactive i hi]
        · rw [h i hi]
      · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hk, packed_other _ _ _ _ hk]
        rfl
    rw [he]
    exact Equiv.Perm.ofFn_comp_perm _ _

end PacketPlan
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Transcript Transcript.Messages
open scoped Classical

variable {X I : Type} {H z : ℕ}

private def appendTap (H : ℕ) : (z : ℕ) →
    (slots (word z) → X) → (slots (word H) → X) → slots (word (H + z)) → X
  | 0, _, a => a
  | z + 1, b, a => Sum.elim (b ∘ Sum.inl) (appendTap H z (b ∘ Sum.inr) a)

private theorem decode_append (x : X → Bool) (a : slots (word H) → X)
    (b : slots (word z) → X) :
    (bits (word (H + z))).symm (x ∘ appendTap H z b a) =
      appendWord H z ((bits (word z)).symm (x ∘ b)) ((bits (word H)).symm (x ∘ a)) := by
  induction z with
  | zero => rfl
  | succ z ih => exact Prod.ext rfl (ih _)

def joinTap (a : slots (word (H + 2)) → X) (b : slots (word z) → X) :
    slots (row H z) → X :=
  Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr ∘ Sum.inl)
    (appendTap H z b (a ∘ Sum.inr ∘ Sum.inr)))

theorem decode_join (x : X → Bool) (a : slots (word (H + 2)) → X)
    (b : slots (word z) → X) :
    (bits (row H z)).symm (x ∘ joinTap a b) =
      assemble ((bits (word (H + 2))).symm (x ∘ a)) ((bits (word z)).symm (x ∘ b)) :=
  Prod.ext rfl (Prod.ext rfl (decode_append x _ b))

theorem packet_plan_with (F : Type) [Field F] [Fintype X] [Fintype I] {w j u : ℕ}
    {G : Set (Table F)}
    (admitSort : ∀ (_ : LinearOrder (Val (row H z))), Fast F (row H z) → sorter F (row H z) j ∈ G)
    (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hh : H + z + 2 ≤ 4 * w)
    (hi : Fintype.card I ≤ 2 ^ j)
    (head : I → slots (word (H + 2)) → X ⊕ Bool) (body : I → slots (word z) → X ⊕ Bool) :
    ∃ f : (X → Bool) → F, WideWeight F u G f
        (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) ∧
      ∀ (x : X → Bool) (p : PacketPlan I H),
        (∀ i, bits (word (H + 2)) (p.head i) = Sum.elim x id ∘ head i) →
        f x = if ∀ i, (p.head i).1 = true →
          Sum.elim x id ∘ body (p.peer i) = Sum.elim x id ∘ body i then 1 else 0 := by
  let e : I ↪ Fin (2 ^ j) := (Function.Embedding.nonempty_of_card_le (by simpa using hi)).some
  let tap := Function.extend e (fun i => joinTap (head i) (body i))
    (fun _ => Sum.inr ∘ bits (row H z) (Lookup.zero _))
  refine ⟨_, packet_with F admitSort hu ha hh tap, ?_⟩
  intro x p hp
  let v := fun i => (bits (word z)).symm (Sum.elim x id ∘ body i)
  have eq : packetRows tap x = List.ofFn (p.packed e v) := by
    unfold packetRows
    congr 1
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      simp only [tap, e.injective.extend_apply, PacketPlan.packed_apply]
      rw [decode_join, ← hp, Equiv.symm_apply_apply]
    · rw [p.packed_other _ _ _ hi]
      unfold tap
      rw [Function.extend_apply' _ _ _ hi]
      exact (bits (row H z)).symm_apply_apply _
  simp only [eq, p.matching, v, Equiv.symm_apply_eq, Equiv.apply_symm_apply]

theorem packet_plan (F : Type) [Field F] [Fintype X] [Fintype I] {w j u : ℕ}
    (hj : w ≤ j) (hj' : j ≤ 2 * w) (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hl : w ≤ H + z + 2) (hh : H + z + 2 ≤ 4 * w)
    (hi : Fintype.card I ≤ 2 ^ j)
    (head : I → slots (word (H + 2)) → X ⊕ Bool) (body : I → slots (word z) → X ⊕ Bool) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f
        (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) ∧
      ∀ (x : X → Bool) (p : PacketPlan I H),
        (∀ i, bits (word (H + 2)) (p.head i) = Sum.elim x id ∘ head i) →
        f x = if ∀ i, (p.head i).1 = true →
          Sum.elim x id ∘ body (p.peer i) = Sum.elim x id ∘ body i then 1 else 0 := by
  apply packet_plan_with F _ hu ha hh hi head body
  intro o hf
  have hw : wd (Messages.row H z) = H + z + 2 := wd_word _
  exact ⟨j, row H z, o, hf, hj, hj', hw.ge.trans' hl, hw.le.trans hh, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Classical

variable {I : Type} {H : ℕ}

theorem PacketPlan.square (a : PacketPlan I H) (i : I) : a.peer (a.peer i) = i := by
  by_cases h : (a.head i).1 = true
  · symm
    apply a.unique _ _ h
    rw [a.pairs, a.pairs]
    simp [Transcript.Messages.opposite, h]
    exact Prod.ext h rfl
  · rw [a.inactive _ (Bool.eq_false_iff.mpr h), a.inactive _ (Bool.eq_false_iff.mpr h)]

namespace Links

def pad {A B : Type} (f : A ↪ B) (x : B → Bool) : Prop :=
  ∀ i, i ∉ Set.range f → x i = false

def put {A B : Type} (f : A ↪ B) (x : A → Bool) : B → Bool :=
  Function.extend f x (fun _ => false)

theorem read_put {A B : Type} (f : A ↪ B) (x : A → Bool) : put f x ∘ f = x :=
  funext fun i => f.injective.extend_apply x (fun _ => false) i

theorem padded {A B : Type} (f : A ↪ B) (x : A → Bool) : pad f (put f x) :=
  fun _ h => Function.extend_apply' _ _ _ h

theorem put_read {A B : Type} (f : A ↪ B) {x : B → Bool} (hx : pad f x) :
    put f (x ∘ f) = x := by
  funext i
  by_cases h : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := h
    exact congrFun (read_put f _) k
  · exact ((padded f _) _ h).trans (hx _ h).symm

end Links
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Links
open Classical

variable {A B K : Type} {H : ℕ}

def flipped (x : Bool × K) := (!x.1, x.2)

private theorem flip_twice (x : Bool × K) : flipped (flipped x) = x := by simp [flipped]

variable (place : A → B) (key : A → Bool × K) (code : K ↪ Val (word H))

def header (i : B) : Val (word (H + 2)) :=
  if h : ∃ x, place x = i then (true, (key h.choose).1, code (key h.choose).2)
    else (false, false, Lookup.zero H)

theorem header_at (he : ∀ i j, key i = key j ↔ place i = place j) (p : A) :
    header place key code (place p) = (true, (key p).1, code (key p).2) := by
  have hp : ∃ x, place x = place p := ⟨p, rfl⟩
  rw [header, dite_eq_left hp, (he _ _).mpr hp.choose_spec]

theorem header_other (i : B) (h : i ∉ Set.range place) :
    header place key code i = (false, false, Lookup.zero H) := dite_eq_right h

theorem build_packet (he : ∀ i j, key i = key j ↔ place i = place j)
    (hp : ∀ x, ∃ y, key y = flipped (key x)) :
    ∃ p : PacketPlan B H, p.head = header place key code ∧
      ∀ x y, key y = flipped (key x) → p.peer (place x) = place y := by
  choose mate hm using hp
  let f (i : B) := if h : ∃ x, place x = i then place (mate h.choose) else i
  have route (x y : A) (h : key y = flipped (key x)) : f (place x) = place y := by
    have hh : ∃ a, place a = place x := ⟨x, rfl⟩
    unfold f
    rw [dite_eq_left hh, ← he, hm, (he _ _).mpr hh.choose_spec, h]
  have off (i : B) (hi : i ∉ Set.range place) : f i = i := dite_eq_right hi
  have inv : Function.Involutive f := by
    intro i
    by_cases hi : i ∈ Set.range place
    · obtain ⟨x, rfl⟩ := hi
      rw [route x (mate x) (hm x)]
      exact route _ x (by rw [hm, flip_twice])
    · rw [off i hi, off i hi]
  refine ⟨⟨header place key code, inv.toPerm, ?_, ?_, ?_⟩, rfl, route⟩
  · intro i hi
    apply off
    rintro ⟨x, rfl⟩
    rw [header_at _ _ _ he] at hi
    cases hi
  · intro i
    change header _ _ _ (f i) = _
    by_cases hi : i ∈ Set.range place
    · obtain ⟨x, rfl⟩ := hi
      rw [route x (mate x) (hm x), header_at _ _ _ he, header_at _ _ _ he, hm]
      rfl
    · rw [off i hi, header_other _ _ _ _ hi]
      rfl
  · intro i j hi hj
    have live (i : B) (hi : (header place key code i).1 = true) : i ∈ Set.range place := by
      by_contra hn
      rw [header_other _ _ _ _ hn] at hi
      cases hi
    obtain ⟨x, rfl⟩ := live i hi
    obtain ⟨y, rfl⟩ := live j (hj ▸ hi)
    rw [header_at _ _ _ he, header_at _ _ _ he] at hj
    obtain ⟨hd, heq⟩ := Prod.mk.inj (Prod.mk.inj hj).2
    exact (he x y).mp (Prod.ext hd (code.injective heq))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Links
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Assembly Coloring Install Transcript
open scoped Classical

variable (F : Type) [Field F] {w j u m : ℕ}

private abbrev RowFromExchange (j m : ℕ) := Wire.pair (word j) (word m)

private def taps : (B j × slots (RowFromExchange j m)) ⊕ (B j × slots (RowFromExchange j m)) → PermBus j m ⊕ Bool
  | .inl (i, .inl p) => .inr ((Control.decode j).symm i p)
  | .inl (i, .inr p) => .inl (.inl (i, p))
  | .inr p => .inl (.inr p)

private theorem taps_perm (L : Layout (RowFromExchange j m) (tree j (RowFromExchange j m)) (B j))
    (hL : ∀ x, List.ofFn (L.read x) = flatten j x) (z : PermBus j m → Bool) :
    let e := L.positions.sumCongr L.positions
    let b := tree j (RowFromExchange j m)
    let x := (bits (.pair b b)).symm (Sum.elim z id ∘ taps ∘ e.symm)
    (flatten j x.2).Perm (flatten j x.1) ↔ PermBus.valid z := by
  intro e b x
  let n := (Control.index j).symm
  let s i := (bits (word m)).symm (fun p => z (.inl (i, p)))
  let t i := (bits (word m)).symm (fun p => z (.inr (i, .inr p)))
  let a := n ∘ PermBus.address z
  have he (i : B j) (r : slots (RowFromExchange j m)) :
      bits (RowFromExchange j m) (L.read x.1 i) r = Sum.elim z id (taps (.inl (i, r))) ∧
      bits (RowFromExchange j m) (L.read x.2 i) r = Sum.elim z id (taps (.inr (i, r))) := by
    simp only [Layout.read, Equiv.apply_symm_apply]
    change bits (.pair b b) x (e (.inl (i, r))) = _ ∧ bits (.pair b b) x (e (.inr (i, r))) = _
    simp [x]
  have h₁ : L.read x.1 = fun i => (n i, s i) := by
    funext i
    apply (bits (RowFromExchange j m)).injective
    funext r
    rw [(he i r).1]
    cases r with
    | inl p => rfl
    | inr p => exact (congrFun ((bits (word m)).apply_symm_apply (fun r => z (.inl (i, r)))) p).symm
  have h₂ : L.read x.2 = fun i => (a i, t i) := by
    funext i
    apply (bits (RowFromExchange j m)).injective
    funext r
    rw [(he i r).2]
    cases r with
    | inl p => exact (congrFun ((Control.decode j).symm_apply_apply (fun r => z (.inr (i, .inl r)))) p).symm
    | inr p => exact (congrFun ((bits (word m)).apply_symm_apply (fun r => z (.inr (i, .inr r)))) p).symm
  have ha : Function.Bijective a ↔ Function.Bijective (PermBus.address z) := by
    constructor
    · intro h
      simpa only [a, Function.comp_def, Equiv.symm_apply_apply] using n.symm.bijective.comp h
    · exact n.bijective.comp
  rw [← hL, ← hL, h₁, h₂, labeled_perm, ha]
  simp only [a, s, t, Function.comp_apply, Equiv.symm_apply_apply,
    (bits (word m)).symm.injective.eq_iff, funext_iff, PermBus.valid]

private theorem slice_weight (hu : 3 ≤ u) (hl : w ≤ j) (hr : j ≤ 2 * w)
    (ha : 2 * 2 ^ j * (4 * w) ≤ u) (hm : m ≤ w) :
    WideWeight F u (SortTables F w)
      (fun z : PermBus j m → Bool => if PermBus.valid z then 1 else 0)
      (2000 * 2 ^ j * (w + 1)) := by
  let a := RowFromExchange j m
  let b := tree j a
  have hw : wd a = j + m := by simp [a, wd]
  obtain ⟨o, ho⟩ := Tagged.exists_comparator F a
  let _ := o
  have hf : Fast F a := ho.mono (by omega)
  have ok : sorter F a j ∈ SortTables F w := ⟨j, a, o, hf, hl, hr, by omega, by omega, rfl⟩
  have small : Processor.arity (sorter F a j) ≤ u := by
    rw [arity_sorter]
    exact (Nat.mul_le_mul_left _ (show wd a ≤ 4 * w by omega)).trans ha
  have hsort : DWide F u (SortTables F w) b b (sortTree j) (1 + 2 * 2 ^ j * wd a) := by
    rw [← arity_sorter F a j]
    exact ⟨_, le_rfl, Wide.table _ _ _ small (.inr ok)⟩
  obtain ⟨L, hL⟩ := Layout.exists_tree a j
  intro c e
  let p := L.positions.sumCongr L.positions
  have read := (tap_depends (taps (j := j) (m := m))).bnet F c (.pair b b) e p
  obtain ⟨k, hk, net⟩ := (DWide.of_dnet hu read).comp (hsort.par hsort)
  obtain ⟨l, hl', cap⟩ := (Tagged.cap (F := F) b).includeWide (L := SortTables F w) hu
  refine ⟨k + l, ?_, ?_⟩
  · simp only [b, wd_tree, hw, PermBus, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      MatrixExponent.card_slots, wd_word, localCost] at hk hl'
    have h₁ := Nat.mul_le_mul_left (2 ^ j) hr
    have h₂ := Nat.mul_le_mul_left (2 ^ j) hm
    have := Nat.two_pow_pos j
    ring_nf at hk hl' h₁ h₂ ⊢
    omega
  · have h := net.comp cap
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    convert h using 1
    funext x _
    let y := (bits (.pair b b)).symm (Sum.elim (bits c x ∘ e) id ∘ taps ∘ p.symm)
    change (if PermBus.valid _ then (1 : F) else 0) = if sortTree j y.1 = sortTree j y.2 then 1 else 0
    have he : (flatten j y.2).Perm (flatten j y.1) ↔ PermBus.valid (bits c x ∘ e) := taps_perm L hL _
    simp only [sorted_iff, he]

private theorem cover (A : Format) (v w : ℕ) (hw : 0 < w) (hv : A.width ≤ v) :
    ∃ m ≤ w, ∃ f : Fin (v / w + 1) × slots (word m) → A.pins, Function.Surjective f := by
  cases isEmpty_or_nonempty A.pins with
  | inl h =>
    let _ := h
    exact ⟨0, Nat.zero_le _, fun p => Empty.elim p.2, fun i => isEmptyElim i⟩
  | inr h =>
    let _ := h
    have h' : v ≤ (v / w + 1) * w := by
      have := Nat.mod_lt v hw
      have := Nat.mod_add_div v w
      rw [add_mul, one_mul, mul_comm (v / w) w]
      omega
    obtain ⟨g⟩ : Nonempty (A.pins ↪ Fin (v / w + 1) × slots (word w)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Format.width] using hv.trans h')
    exact ⟨w, le_rfl, Function.invFun g, fun i => ⟨g i, Function.leftInverse_invFun g.injective i⟩⟩

private abbrev Shuttle (A : Format) (j : ℕ) := (exchangeIn A j).pins ⊕ (exchangeOut A j).pins

private def slice {A : Format} (p : slots (word m) → A.pins) : PermBus j m → Shuttle A j
  | .inl (i, t) => .inl (.inr (i, p t))
  | .inr (i, .inl t) => .inl (.inl (i, t))
  | .inr (i, .inr t) => .inr (i, p t)

private theorem slices (A : Format) {c : ℕ} (f : Fin (c + 1) × slots (word m) → A.pins)
    (hf : Function.Surjective f) (z : Shuttle A j → Bool) :
    (∏ i, if PermBus.valid (z ∘ slice (fun t => f (i, t))) then (1 : F) else 0) =
      exchangeCheck A F z := by
  let x := (exchangeIn A j).code.symm (z ∘ Sum.inl)
  let y := (exchangeOut A j).code.symm (z ∘ Sum.inr)
  let pass := fun i => PermBus.valid (z ∘ slice (fun t => f (i, t)))
  have he (i) : pass i ↔ Function.Bijective x.1 ∧
      ∀ l t, z (.inr (l, f (i, t))) = z (.inl (.inr (x.1 l, f (i, t)))) := Iff.rfl
  have hb (l) : y l = x.2 (x.1 l) ↔
      ∀ p, z (.inr (l, p)) = z (.inl (.inr (x.1 l, p))) := by
    change A.code.symm _ = A.code.symm _ ↔ _
    rw [A.code.symm.injective.eq_iff, funext_iff]
    rfl
  have ok : (∀ i, pass i) ↔ Function.Bijective x.1 ∧ y = x.2 ∘ x.1 := by
    constructor
    · intro h
      refine ⟨((he 0).mp (h 0)).1, funext fun l => (hb l).mpr ?_⟩
      intro p
      obtain ⟨⟨i, t⟩, rfl⟩ := hf p
      exact ((he i).mp (h i)).2 l t
    · rintro ⟨ha, hy⟩ i
      exact (he i).mpr ⟨ha, fun l t => (hb l).mp (congrFun hy l) _⟩
  change (∏ i, if pass i then (1 : F) else 0) =
    if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then 1 else 0
  simp only [← ok]
  by_cases h : ∀ i, pass i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem exchange_weight (A : Format) (v : ℕ) (hw : 0 < w) (hl : w ≤ j) (hr : j ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ j * (4 * w) ≤ u) (hv : A.width ≤ v) :
    WideWeight F u (SortTables F w) (exchangeCheck (j := j) A F) (100000 * 2 ^ j * (j + v + 1)) := by
  obtain ⟨m, hm, f, hf⟩ := cover A v w hw hv
  let test (_ : Fin (v / w + 1)) (z : PermBus j m → Bool) := if PermBus.valid z then (1 : F) else 0
  let read i : PermBus j m → Shuttle A j ⊕ Empty := Sum.inl ∘ slice (fun t => f (i, t))
  have g := wide_sum test read (fun _ => 2000 * 2 ^ j * (w + 1)) hu (fun _ => slice_weight F hu hl hr ha hm)
  have he : weightedSum test read = exchangeCheck A F := by
    funext z
    simpa [weightedSum, test, read, Function.comp_def] using slices F A f hf z
  rw [he] at g
  intro a e
  obtain ⟨l, hk, h⟩ := g a e
  refine ⟨l, hk.trans ?_, h⟩
  have hp : Fintype.card (Shuttle A j) = 2 ^ j * j + 2 ^ j * A.width + 2 ^ j * A.width := by
    rw [Fintype.card_sum]
    change (exchangeIn A j).width + (exchangeOut A j).width = _
    simp [exchangeIn, exchangeOut, Perm]
  have hs : (v / w + 1) * (w + 1) ≤ 2 * v + j + 1 := by
    have := Nat.div_mul_le_self v w
    have := Nat.div_le_self v w
    rw [add_mul, mul_add, mul_one, one_mul]
    omega
  have ht := Nat.mul_le_mul_left (2 ^ j) hs
  have hz := Nat.mul_le_mul_left (2 ^ j) hv
  simp only [hp, Fintype.card_empty, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id]
  ring_nf at ht hz ⊢
  omega

theorem exchange (v : ℕ) (hw : 0 < w) (hl : w ≤ j) (hr : j ≤ 2 * w)
    (ha : 2 * 2 ^ j * (4 * w) ≤ u) :
    Access F u (SortTables F w) j v (1000000 * 2 ^ j * (j + v + 1)) := by
  have hu : 3 ≤ u := by
    have := Nat.le_mul_of_pos_left (4 * w) (show 0 < 2 * 2 ^ j by positivity)
    omega
  intro A hv
  have h := Kernel.of_weight hu (exchange_weight F A v hw hl hr hu ha hv)
  have hh : 100000 * 2 ^ j * (j + v + 1) + 4 * (exchangeOut A j).width ≤
      4 * (1000000 * 2 ^ j * (j + v + 1)) + 1000 * 2 ^ j * (j + v + 1) := by
    rw [Format.width_vec]
    have := Nat.mul_le_mul_left (2 ^ j) hv
    ring_nf at this ⊢
    omega
  simpa [exchangeCheck, Function.comp_def] using h.mono hh

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset Transcript
open scoped Classical

variable {A I J : Type} [Fintype I] [Fintype J]

def count (x : I → Option A) (a : A) : ℕ := ∑ i, if x i = some a then 1 else 0

def Match (x : I → Option A) (y : J → Option A) : Prop := ∀ a, count x a = count y a

theorem count_ofFn [DecidableEq A] [BEq A] [LawfulBEq A] {n : ℕ} (x : Fin n → A) (a : A) :
    (List.ofFn x).count a = ∑ i, if x i = a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [add_comm]

private theorem count_pad {k : ℕ} (e : I ↪ Fin k) (f : Fin k → ℕ)
    (zero : ∀ i, i ∉ Set.range e → f i = 0) :
    ∑ i, f i = ∑ i, f (e i) := by
  rw [← sum_subset (subset_univ (univ.image e)), sum_image e.injective.injOn]
  exact fun i _ h => zero i (by simpa using h)

private theorem paired_iff {h n : ℕ} (rec : Fin n → Val (Messages.row h 0)) :
    paired (List.ofFn rec) ↔
      ∀ z : Val (word h), (∑ i, if rec i = (true, false, z) then 1 else 0) =
        ∑ i, if rec i = (true, true, z) then 1 else 0 := by
  have eq (x y : Val (Messages.row h 0)) :
      Messages.reverse h 0 x = y ↔ x = Messages.reverse h 0 y :=
    (Messages.reverse_involutive h 0).eq_iff
  simp only [paired, List.map_ofFn, List.perm_iff_count, count_ofFn, Function.comp_apply, eq]
  constructor
  · intro H z
    exact H (true, true, z)
  · rintro H ⟨_|_, _|_, z⟩
    · rfl
    · rfl
    · exact (H z).symm
    · exact H z

def flag {A : Type} (v : Bool) (a : A) := if v then some a else none

private theorem pair_iff {h n : ℕ} (rec : Fin n → Val (Messages.row h 0))
    (e : I ⊕ J ↪ Fin n) (a : I → Bool) (b : J → Bool) (f : I → Val (word h))
    (g : J → Val (word h)) (hl : ∀ i, rec (e (.inl i)) = (a i, false, f i))
    (hr : ∀ i, rec (e (.inr i)) = (b i, true, g i))
    (off : ∀ i, i ∉ Set.range e → (rec i).1 = false) :
    paired (List.ofFn rec) ↔ Match (fun i => flag (a i) (f i)) (fun j => flag (b j) (g j)) := by
  rw [paired_iff]
  have sub (t : Bool) (z : Val (word h)) :
      (∑ i, if rec i = (true, t, z) then 1 else 0) =
        ∑ i, if rec (e i) = (true, t, z) then 1 else 0 := by
    refine count_pad e _ fun i hi => ite_eq_right ?_
    intro he
    exact Bool.false_ne_true ((off i hi).symm.trans (congrArg Prod.fst he))
  unfold Match count
  simp only [sub, Fintype.sum_sum_type, hl, hr]
  have hf (v : Bool) (x y : Val (word h)) : flag v x = some y ↔ v = true ∧ x = y := by
    cases v <;> simp [flag]
  simp only [Prod.mk.injEq, true_and, and_false, false_and, Bool.true_eq_false,
    Bool.false_eq_true, ite_false, sum_const_zero, zero_add, add_zero, hf]

variable {X : Type} [Fintype X]

abbrev RowTap (X B : Type) := Option B → X ⊕ Bool

def RowTap.read {B : Type} (a : RowTap X B) (x : X → Bool) : Option (B → Bool) :=
  flag (Sum.elim x id (a none)) (fun b => Sum.elim x id (a (some b)))

theorem match_rows {F B : Type} [Field F] [Fintype B] {w j u : ℕ} {L : Set (Table F)}
    (ok : ∀ (_ : LinearOrder (Val (Messages.row (Fintype.card B) 0))),
      Fast F (Messages.row (Fintype.card B) 0) → sorter F (Messages.row (Fintype.card B) 0) j ∈ L)
    (hu : 3 ≤ u) (room : 2 * 2 ^ j * (Fintype.card B + 2) ≤ u) (width : Fintype.card B + 2 ≤ 4 * w)
    (n : Fintype.card I + Fintype.card J ≤ 2 ^ j)
    (f : I → RowTap X B) (g : J → RowTap X B) :
    WideWeight F u L (fun x => if Match (fun i => (f i).read x) (fun i => (g i).read x) then 1 else 0)
      (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) := by
  let h := Fintype.card B
  let e : I ⊕ J ↪ Fin (2 ^ j) := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using n))
  let p : slots (word h) ≃ B := Fintype.equivOfCardEq (by simp [h])
  let code : (B → Bool) ≃ Val (word h) := (p.symm.arrowCongr (.refl _)).trans (bits (word h)).symm
  let row (t : Bool) (r : RowTap X B) : slots (Messages.row h 0) → X ⊕ Bool :=
    Sum.elim (fun _ => r none) (Sum.elim (fun _ => .inr t) (fun j => r (some (p j))))
  let tap := Function.extend e (Sum.elim (row false ∘ f) (row true ∘ g)) (fun _ _ => .inr false)
  have H := packet_with F (H := h) (z := 0) ok hu room width tap
  convert H using 1
  funext x
  let recd (i : Fin (2 ^ j)) := (bits (Messages.row h 0)).symm (Sum.elim x id ∘ tap i)
  let a (t : RowTap X B) := Sum.elim x id (t none)
  let b (t : RowTap X B) := code (fun i => Sum.elim x id (t (some i)))
  have hl (i : I) : recd (e (.inl i)) = (a (f i), false, b (f i)) := by
    unfold recd tap
    rw [e.injective.extend_apply]
    rfl
  have hr (i : J) : recd (e (.inr i)) = (a (g i), true, b (g i)) := by
    unfold recd tap
    rw [e.injective.extend_apply]
    rfl
  have off i (hi : i ∉ Set.range e) : (recd i).1 = false := by
    unfold recd tap
    rw [Function.extend_apply' _ _ _ hi]
    rfl
  have he := pair_iff recd e _ _ _ _ hl hr off
  have hv (t : RowTap X B) (z : B → Bool) :
      flag (a t) (b t) = some (code z) ↔ t.read x = some z := by
    unfold RowTap.read flag a b
    split_ifs <;> simp
  have eq : paired (packetRows tap x) ↔ Match (fun i => (f i).read x) (fun i => (g i).read x) := by
    change paired (List.ofFn recd) ↔ _
    rw [he]
    unfold Match count
    constructor
    · intro hm z
      have hx := hm (code z)
      simp only [hv] at hx
      convert! hx using 1 <;> congr! 2
    · intro hm z
      obtain ⟨z, rfl⟩ := code.surjective z
      simp only [hv]
      convert! hm z using 1 <;> congr! 2
  simp only [eq]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

variable {I J A B : Type} [Fintype I] [Fintype J]

theorem match_map (f : I → Option A) (g : J → Option A) (e : A ↪ B) :
    Match (fun i => (f i).map e) (fun j => (g j).map e) ↔ Match f g := by
  have same (x : Option A) (a : A) : x.map e = some (e a) ↔ x = some a := by
    cases x <;> simp
  unfold Match count
  constructor
  · intro h a
    simpa only [same] using h (e a)
  · intro h b
    by_cases hb : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := hb
      simpa only [same] using h a
    · have hn (x : Option A) : x.map e ≠ some b := by
        cases x with
        | none => simp
        | some a => exact fun h => hb ⟨a, Option.some.inj h⟩
      simp [hn]

theorem count_pos (f : I → Option A) (a : A) : 0 < count f a ↔ ∃ i, f i = some a := by
  simp only [count, sum_boole, Nat.cast_id, card_pos, filter_nonempty_iff, mem_univ, true_and]

theorem Match.all {f : I → Option A} {g : J → Option A} (h : Match f g) (P : A → Prop) :
    (∀ i a, f i = some a → P a) ↔ (∀ j a, g j = some a → P a) := by
  have hh a : (∃ i, f i = some a) ↔ ∃ j, g j = some a := by rw [← count_pos, ← count_pos, h a]
  constructor
  · intro h j a he
    obtain ⟨i, hi⟩ := (hh a).mpr ⟨j, he⟩
    exact h i a hi
  · intro h i a he
    obtain ⟨j, hj⟩ := (hh a).mp ⟨i, he⟩
    exact h j a hj

private theorem zeros [Fintype A] (x : I → Option A) :
    (∑ i, if x i = none then 1 else 0) + (∑ a, count x a) = Fintype.card I := by
  unfold count
  rw [sum_comm, ← sum_add_distrib]
  trans ∑ _i : I, 1
  · apply sum_congr rfl
    intro i _
    cases x i <;> simp
  · simp

private theorem monotone_unique [Fintype A] [LinearOrder (Option A)] {n : ℕ}
    (x y : Fin n → Option A) (hx : Monotone x) (hy : Monotone y) (h : Match x y) : x = y := by
  apply List.ofFn_injective
  apply List.Perm.eq_of_pairwise' hx.sortedLE_ofFn.pairwise hy.sortedLE_ofFn.pairwise
  apply List.perm_iff_count.mpr
  intro a
  rw [count_ofFn, count_ofFn]
  cases a with
  | some a => exact h a
  | none =>
    have h₁ := zeros x
    have h₂ := zeros y
    have hs : count x = count y := funext h
    rw [hs] at h₁
    omega

theorem band [Fintype A] [LinearOrder (Option A)] (x : I → Option A) (n : ℕ)
    (cap : (univ.filter fun i => x i ≠ none).card ≤ n) :
    ∃! y : Fin n → Option A, Monotone y ∧ Match x y := by
  let live := univ.filter fun i => x i ≠ none
  obtain ⟨e⟩ : Nonempty (↥live ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using cap)
  let z := Function.extend e (fun i => x i.val) (fun _ => none)
  have he : Match x z := by
    intro a
    unfold count
    rw [← sum_subset (subset_univ live), ← sum_subset (subset_univ (univ.image e))]
    · rw [sum_image e.injective.injOn, ← sum_coe_sort live]
      exact sum_congr rfl fun i _ => by rw [show z (e i) = x i.val from e.injective.extend_apply _ _ _]
    · intro i _ hi
      rw [show z i = none from Function.extend_apply' _ _ _ (by simpa using hi)]
      rfl
    · intro i _ hi
      have : x i = none := by simpa [live] using hi
      simp [this]
  let y := z ∘ Tuple.sort z
  have hy : Match x y := fun a => (he a).trans
    (Equiv.sum_comp (Tuple.sort z) (fun i => if z i = some a then 1 else 0)).symm
  exact ⟨y, ⟨Tuple.monotone_sort z, hy⟩, fun w hw =>
    monotone_unique _ _ hw.1 (Tuple.monotone_sort z) (fun a => (hw.2 a).symm.trans (hy a))⟩

def label (f : I → Option J) (x : I → A) (i : I) := (f i).map (fun j => (j, x i))
def names {n : ℕ} (y : J → Fin n → Option A) (p : J × Fin n) := (y p.1 p.2).map (Prod.mk p.1)

theorem by_name {n : ℕ} (f : I → Option J) (x : I → A) (y : J → Fin n → Option A) :
    Match (label f x) (names y) ↔
      ∀ j, Match (fun i => if f i = some j then some (x i) else none) (y j) := by
  have first (j : J) (a : A) : count (label f x) (j, a) =
      count (fun i => if f i = some j then some (x i) else none) a := by
    unfold count label
    refine sum_congr rfl fun i _ => ?_
    cases he : f i with
    | none => simp [he]
    | some k => by_cases hk : k = j <;> simp [he, hk]
  have second (j : J) (a : A) : count (names y) (j, a) = count (y j) a := by
    unfold count names
    rw [Fintype.sum_prod_type, sum_eq_single j]
    · exact sum_congr rfl fun t _ => by cases y j t <;> simp
    · intro k _ hk
      exact sum_eq_zero fun t _ => by cases y k t <;> simp [hk]
    · simp
  unfold Match
  simp only [Prod.forall, first, second]

theorem bands [Fintype A] [LinearOrder (Option A)] (f : I → Option J) (x : I → A) (n : ℕ)
    (cap : ∀ j, count f j ≤ n) :
    ∃! y : J → Fin n → Option A, (∀ j, Monotone (y j)) ∧ Match (label f x) (names y) := by
  have each (j : J) := band (fun i => if f i = some j then some (x i) else none) n
    (by simpa [count, sum_boole] using cap j)
  choose y hy uniq using each
  exact ⟨y, ⟨fun j => (hy j).1, (by_name f x y).mpr fun j => (hy j).2⟩,
    fun t ht => funext fun j => uniq j _ ⟨ht.1 j, (by_name _ _ _).mp ht.2 j⟩⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset Transcript
open scoped Classical

variable {F X Y B I J : Type} [Field F]

def encode (s : Option (B → Bool)) : Option B → Bool
  | none => s.isSome
  | some i => (s.getD (fun _ => false)) i

def decode (f : Option B → Bool) : Option (B → Bool) :=
  if f none then some (fun i => f (some i)) else none

@[simp] theorem decode_encode (s : Option (B → Bool)) : decode (encode s) = s := by
  cases s <;> rfl

abbrev Store (J : Type) (n : ℕ) (B : Type) := J × Fin n × Option B

def line {n : ℕ} (z : Store J n B → Bool) (j : J) (i : Fin n) (p : Option B) := z (j, i, p)

def data {n : ℕ} (z : Store J n B → Bool) (j : J) (i : Fin n) := decode (line z j i)

def Canonical [LinearOrder (Option (B → Bool))] {n : ℕ} (z : Store J n B → Bool) : Prop :=
  (∀ j i, line z j i = encode (data z j i)) ∧ ∀ j, Monotone (data z j)

theorem unique_store [Fintype B] [LinearOrder (Option (B → Bool))] [Fintype I] [Fintype J]
    (f : I → Option J) (x : I → B → Bool) (n : ℕ) (cap : ∀ j, count f j ≤ n) :
    ∃! z : Store J n B → Bool, Canonical z ∧ Match (label f x) (names (data z)) := by
  obtain ⟨y, ⟨hm, hp⟩, uniq⟩ := bands f x n cap
  let z (u : Store J n B) := encode (y u.1 u.2.1) u.2.2
  have eq : data z = y := funext fun j => funext fun i => decode_encode _
  refine ⟨z, ?_, ?_⟩
  · change Canonical z ∧ Match _ (names (data z))
    unfold Canonical
    rw [eq]
    exact ⟨⟨fun _ _ => rfl, hm⟩, hp⟩
  · intro t ht
    have he := uniq _ ⟨ht.1.2, ht.2⟩
    funext ⟨j, i, p⟩
    have := ht.1.1 j i
    rw [he] at this
    exact congrFun this p

private def next {n : ℕ} (k : Fin n) : Fin n :=
  if h : k.val + 1 < n then ⟨k.val + 1, h⟩ else k

private theorem monotone {A : Type} [Preorder A] {n : ℕ} (f : Fin n → A) :
    Monotone f ↔ ∀ i, f i ≤ f (next i) := by
  refine ⟨fun h i => h ?_, fun h => ?_⟩
  · unfold next
    split <;> simp [Fin.le_def]
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have he : next i.castSucc = i.succ := by ext; simp [next]
    rw [← he]
    exact h _

theorem all_flags [Fintype I] (p : I → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : F) else 0) = if ∀ i, p i then 1 else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable [Fintype X] [Fintype B] [LinearOrder (Option (B → Bool))] [Fintype J]

theorem check_store {w j u n : ℕ} (tap : Store J n B → X) (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (small : 2 * (Fintype.card B + 1) < j) (rows : Fintype.card J * n ≤ 2 ^ j) :
    WideWeight F u (Allowed F w) (fun x => if Canonical (x ∘ tap) then 1 else 0)
      (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) := by
  let : LE (Option (B → Bool)) := (inferInstance : LinearOrder (Option (B → Bool))).toLE
  let test (a b : Option B → Bool) := a = encode (decode a) ∧ decode a ≤ decode b
  let f (x : Option B ⊕ Option B → Bool) : F :=
    if test (x ∘ Sum.inl) (x ∘ Sum.inr) then 1 else 0
  let read (i : J × Fin n) : Option B ⊕ Option B → X ⊕ Bool :=
    Sum.elim (fun k => .inl (tap (i.1, i.2, k))) (fun k => .inl (tap (i.1, next i.2, k)))
  have h := dictionary hj hj' hu ha (by simpa [two_mul] using small)
    (by simpa using rows) f read
  have eq (x : X → Bool) : (∏ i, f (Sum.elim x id ∘ read i)) =
      if Canonical (x ∘ tap) then 1 else 0 := by
    let z := x ∘ tap
    have eq (i : J × Fin n) : f (Sum.elim x id ∘ read i) =
        if test (line z i.1 i.2) (line z i.1 (next i.2)) then 1 else 0 := rfl
    simp_rw [eq]
    rw [all_flags]
    simp only [Prod.forall, test, forall_and, Canonical, monotone, data, z]
  simp_rw [eq] at h
  intro a i
  obtain ⟨v, hv, hnet⟩ := h a i
  exact ⟨v, hv, hnet.mono le_rfl sort_allowed⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

variable {I J S Q A B : Type} [Fintype I] [Fintype J]

private theorem sum_active [Fintype A] (x : I → Option A) (f : Option A → ℕ) (hf : f none = 0) :
    (∑ i, f (x i)) = ∑ a, count x a * f (some a) := by
  simp only [count, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases x i <;> simp [hf, ite_mul]

def flatten (f : A → Q → Option B) (x : I → Option A) (i : I × Q) :=
  (x i.1).bind fun a => f a i.2

theorem Match.flatten [Fintype Q] [Fintype A] {x : I → Option A} {y : J → Option A}
    (h : Match x y) (f : A → Q → Option B) :
    Match (flatten f x) (flatten f y) := by
  intro b
  let wt (a : Option A) := ∑ q, if a.bind (fun v => f v q) = some b then 1 else 0
  have zero : wt none = 0 := by simp [wt]
  simp only [count, Fintype.sum_prod_type]
  change ∑ i, wt (x i) = ∑ j, wt (y j)
  rw [sum_active x wt zero, sum_active y wt zero]
  exact sum_congr rfl fun a _ => congrArg (· * wt (some a)) (h a)

theorem originals [Fintype S] (src : S → A) (keys : I → Option S) (payload : I → A)
    (unique : ∀ s, ∃! i, keys i = some s) :
    Match (fun s => some (s, src s)) (label keys payload) ↔
      ∀ i s, keys i = some s → payload i = src s := by
  constructor
  · intro h i s hi
    have ht := (h.all (fun k => k.2 = src k.1)).mp (by intro j _ he; cases he; rfl)
    exact ht i (s, payload i) (by simp [label, hi])
  · intro h
    rintro ⟨s, a⟩
    obtain ⟨i, hi, hu⟩ := unique s
    unfold count
    rw [sum_eq_single s, sum_eq_single i]
    · simp [label, hi, h i s hi]
    · intro j _ hn
      apply ite_eq_right
      intro he
      have hj : keys j = some s := by
        simpa [label, Function.comp_def] using congrArg (Option.map Prod.fst) he
      exact hn (hu j hj)
    · simp
    · intro t _ ht; simp [ht]
    · simp

abbrev Body (Q K P : Type) := Q × (Option K ⊕ P)

def stackRead {K P : Type} (x : Body Q K P → Bool) (q : Q) : Option (K ⊕ P → Bool) :=
  if x (q, .inl none) then some (Sum.elim (fun i => x (q, .inl (some i))) (fun i => x (q, .inr i)))
    else none

def concat {K P : Type} (code : A ↪ (K → Bool)) : A × (P → Bool) ↪ (K ⊕ P → Bool) where
  toFun x := Sum.elim (code x.1) x.2
  inj' _ _ h := Prod.ext (code.injective (congrArg (· ∘ Sum.inl) h)) (congrArg (· ∘ Sum.inr) h)

variable {K P : Type} [Fintype S] [Fintype Q] [Fintype K] [Fintype P] {n : ℕ}

theorem compare (f : I → Option J) (g : I → Q → Option S)
    (cover : ∀ j s, ∃! i : I × Q, f i.1 = some j ∧ g i.1 i.2 = some s)
    (code : S ↪ (K → Bool)) (src : J → S → P → Bool)
    (x : I → Body Q K P → Bool)
    (ok : ∀ i j, f i = some j → ∀ q, stackRead (x i) q =
      (g i q).map (fun s => concat code (s, fun p => x i (q, .inr p))))
    (y : J → Fin n → Option (Body Q K P → Bool)) (copied : Match (label f x) (names y)) :
    (∀ j, Match (fun s => some (concat code (s, src j s))) (flatten stackRead (y j))) ↔
      ∀ i j q s, f i = some j → g i q = some s → (fun p => x i (q, .inr p)) = src j s := by
  have each (j : J) : Match (fun s => some (concat code (s, src j s))) (flatten stackRead (y j)) ↔
      ∀ i q s, f i = some j → g i q = some s → (fun p => x i (q, .inr p)) = src j s := by
    let key (t : I × Q) := if f t.1 = some j then g t.1 t.2 else none
    let pay (t : I × Q) (p : P) := x t.1 (t.2, .inr p)
    have hit (a : I × Q) (s : S) : key a = some s ↔ f a.1 = some j ∧ g a.1 a.2 = some s := by
      unfold key; split_ifs <;> simp_all
    have uniq (s : S) : ∃! a, key a = some s := by simpa only [hit] using cover j s
    have eq : flatten stackRead (fun i => if f i = some j then some (x i) else none) =
        fun i => (label key pay i).map (concat code) := by
      funext ⟨i, q⟩
      by_cases hi : f i = some j
      · simp only [flatten, label, key, ite_eq_left hi, Option.bind_some, ok _ _ hi, Option.map_map]
        rfl
      · simp [flatten, label, key, hi]
    have he := ((by_name f x y).mp copied j).flatten stackRead
    rw [eq] at he
    change Match (fun s => (some (s, src j s)).map (concat code)) _ ↔ _
    have transfer (p : S → Option (K ⊕ P → Bool)) :
        Match p (flatten stackRead (y j)) ↔ Match p (fun i => (label key pay i).map (concat code)) :=
      ⟨fun h a => (h a).trans (he a).symm, fun h a => (h a).trans (he a)⟩
    rw [transfer, match_map, originals _ _ _ uniq]
    simp only [hit, Prod.forall, and_imp, pay]
  exact ⟨fun h i j => (each j).mp (h j) i, fun h j => (each j).mpr (fun i => h i j)⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Transcript
open scoped Classical

structure Input (X I J S Q N K P : Type) where
  names : J ↪ (N → Bool)
  keys : S ↪ (K → Bool)
  header : I → RowTap X N
  body : I → Body Q K P → X ⊕ Bool
  source : J → S → P → X

namespace Input
variable {X I J S Q N K P : Type} (A : Input X I J S Q N K P)

def payload (x : X → Bool) (i : I) := Sum.elim x id ∘ A.body i

variable [Fintype I] {n : ℕ}

structure Valid (n : ℕ) (x : X → Bool) (f : I → Option J) (id : I → Q → Option S) : Prop where
  names : ∀ i, (A.header i).read x = (f i).map A.names
  stack : ∀ i j, f i = some j → ∀ q, stackRead (A.payload x i) q =
    (id i q).map (fun s => concat A.keys (s, fun p => A.payload x i (q, .inr p)))
  cover : ∀ j s, ∃! a : I × Q, f a.1 = some j ∧ id a.1 a.2 = some s
  cap : ∀ j, count f j ≤ n

def Supplied (x : X → Bool) (f : I → Option J) (id : I → Q → Option S) : Prop :=
  ∀ i j q s, f i = some j → id i q = some s →
    (fun p => A.payload x i (q, .inr p)) = x ∘ A.source j s

variable [Fintype J] [Fintype Q] [Fintype N] [Fintype K] [Fintype P] [Fintype X]
  {F : Type} [Field F] {j w u : ℕ}

theorem long_sort (hu : 3 ≤ u) (hj : w ≤ j) (hj' : j ≤ 2 * w)
    (room : 2 * 2 ^ j * (Fintype.card (N ⊕ Body Q K P) + 2) ≤ u)
    (hb : w ≤ Fintype.card (N ⊕ Body Q K P) + 2) (hw : Fintype.card (N ⊕ Body Q K P) + 2 ≤ 4 * w)
    (hn : Fintype.card I + Fintype.card J * n ≤ 2 ^ j) :
    ∃ f : (X ⊕ (Store J n (Body Q K P)) → Bool) → F,
      WideWeight F u (Allowed F w) f (4 * Fintype.card (X ⊕ (Store J n (Body Q K P))) + 1000 * 2 ^ j * (1 + w)) ∧
      ∀ (x : X → Bool) (own : I → Option J),
        (∀ i, (A.header i).read x = (own i).map A.names) → ∀ z : (Store J n (Body Q K P)) → Bool,
        f (Sum.elim x z) = if Match (label own (A.payload x)) (Exterior.names (data z)) then 1 else 0 := by
  let left (i : I) : RowTap (X ⊕ (Store J n (Body Q K P))) (N ⊕ Body Q K P)
    | none => Sum.map Sum.inl id (A.header i none)
    | some (.inl k) => Sum.map Sum.inl id (A.header i (some k))
    | some (.inr k) => Sum.map Sum.inl id (A.body i k)
  let right (q : J × Fin n) : RowTap (X ⊕ (Store J n (Body Q K P))) (N ⊕ Body Q K P)
    | none => .inl (.inr (q.1, q.2, none))
    | some (.inl k) => .inr (A.names q.1 k)
    | some (.inr k) => .inl (.inr (q.1, q.2, some k))
  let a := Messages.row (Fintype.card (N ⊕ Body Q K P)) 0
  have ha : wd a = Fintype.card (N ⊕ Body Q K P) + 2 := wd_word _
  have ok (o : LinearOrder (Val a)) (hf : Fast F a) : sorter F a j ∈ Allowed F w :=
    .inl ⟨j, a, o, hf, hj, hj', hb.trans_eq ha.symm, ha.le.trans hw, rfl⟩
  have h := match_rows ok hu room hw (by simpa using hn) left right
  refine ⟨_, h, fun x own ho z => ?_⟩
  have eval (k : X ⊕ Bool) : Sum.elim (Sum.elim x z) id (Sum.map Sum.inl id k) = Sum.elim x id k := by
    cases k <;> rfl
  have hl (i : I) : (left i).read (Sum.elim x z) =
      (label own (A.payload x) i).map (concat A.names) := by
    let head := (A.header i).read x
    have key : (left i).read (Sum.elim x z) = head.map (fun f => Sum.elim f (A.payload x i)) := by
      change (if _ then some _ else none) = Option.map _ (if _ then some _ else none)
      simp only [left, eval]
      split_ifs
      · apply congrArg some
        funext k; cases k <;> exact eval _
      · rfl
    rw [key, show head = _ from ho i]
    cases he : own i <;> simp only [label, he, Option.map_none, Option.map_some]
    rfl
  have hr (i : J × Fin n) : (right i).read (Sum.elim x z) =
      (Exterior.names (data z) i).map (concat A.names) := by
    change (if z (i.1, i.2, none) then some _ else none) =
      Option.map _ (Option.map _ (if z (i.1, i.2, none) then some _ else none))
    split_ifs
    · apply congrArg some
      funext k; cases k <;> rfl
    · rfl
  simp only [hl, hr, match_map]

end Input
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Input
open Transcript
open scoped Classical

variable {X I J S Q N K P : Type} [Fintype X] [Fintype J] [Fintype S]
  [Fintype Q] [Fintype K] [Fintype P] (A : Input X I J S Q N K P)
  {F : Type} [Field F] {w h u n : ℕ}

def Short (x : X → Bool) (z : (Store J n (Body Q K P)) → Bool) : Prop :=
  ∀ j, Match (fun s => some (concat A.keys (s, x ∘ A.source j s))) (flatten stackRead (data z j))

theorem short_sort [LinearOrder (Option ((Body Q K P) → Bool))] (hu : 3 ≤ u)
    (size : Fintype.card S + n * Fintype.card Q ≤ 2 ^ h)
    (small : 2 * 2 ^ h * (Fintype.card K + Fintype.card P + 2) ≤ min u (min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))) :
    ∃ f : (X ⊕ (Store J n (Body Q K P)) → Bool) → F,
      WideWeight F u (Allowed F w) f
        (8 * Fintype.card (X ⊕ (Store J n (Body Q K P))) + 10000 * Fintype.card J * 2 ^ h * (Fintype.card K + Fintype.card P + 3)) ∧
      ∀ x z, Canonical z → f (Sum.elim x z) = if A.Short x z then 1 else 0 := by
  let L := Fintype.card (K ⊕ P)
  let T := (S × P) ⊕ (Fin n × (Body Q K P))
  let left (s : S) : RowTap T (K ⊕ P)
    | none => .inr true
    | some (.inl i) => .inr (A.keys s i)
    | some (.inr i) => .inl (.inl (s, i))
  let right (c : Fin n × Q) : RowTap T (K ⊕ P)
    | none => .inl (.inr (c.1, c.2, .inl none))
    | some (.inl i) => .inl (.inr (c.1, c.2, .inl (some i)))
    | some (.inr i) => .inl (.inr (c.1, c.2, .inr i))
  let b := Messages.row L 0
  have hb : wd b = L + 2 := wd_word _
  have hl : L = Fintype.card K + Fintype.card P := Fintype.card_sum
  have ok (o : LinearOrder (Val b)) (hf : Fast F b) : sorter F b h ∈ Allowed F w := by
    refine Or.inr ⟨sort_cheap _ _ hf _ (by omega), ?_⟩
    rw [arity_sorter, hb, hl]
    exact le_min_iff.mp (le_min_iff.mp small).2
  let f (x : T → Bool) : F := if Match (fun i => (left i).read x) (fun c => (right c).read x) then 1 else 0
  let cost := 4 * Fintype.card T + 1000 * 2 ^ h * (1 + (L + 2))
  have key : WideWeight F u (Allowed F w) f cost :=
    match_rows (w := L + 2) ok hu (by simpa using (le_min_iff.mp small).1)
      (by unfold L; omega) (by simpa using size) left right
  let loc (j : J) : T → X ⊕ (Store J n (Body Q K P))
    | .inl (s, t) => .inl (A.source j s t)
    | .inr (i, k) => .inr (j, i, some k)
  have net := wide_sum (fun _ : J => f) (fun i t => (Sum.inl (loc i t) : (X ⊕ (Store J n (Body Q K P))) ⊕ Empty))
    (fun _ => cost) hu (fun _ => key)
  let g (x : X ⊕ (Store J n (Body Q K P)) → Bool) := ∏ j, f (x ∘ loc j)
  have hg : WideWeight F u (Allowed F w) g (8 * Fintype.card (X ⊕ (Store J n (Body Q K P))) + 9 * (Fintype.card J * cost)) := by
    convert net using 1
    · funext x; simp [g, weightedSum, Function.comp_def]
    · simp
  refine ⟨g, ?_, fun x z hp => ?_⟩
  · have hT : Fintype.card T ≤ 2 ^ h * (L + 1) := by
      simp only [T, Body, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, hl]
      have := Nat.mul_le_mul_right (Fintype.card K + Fintype.card P + 1) size
      nlinarith only [this, Nat.zero_le (Fintype.card S * Fintype.card K), Nat.zero_le (Fintype.card S)]
    have hc : 9 * cost ≤ 10000 * 2 ^ h * (L + 3) := by
      unfold cost
      nlinarith only [hT, Nat.zero_le (2 ^ h), Nat.zero_le (2 ^ h * L)]
    intro a ix
    obtain ⟨v, hv, hn⟩ := hg a ix
    refine ⟨v, hv.trans (Nat.add_le_add_left ?_ _), hn⟩
    rw [← hl]
    nlinarith only [Nat.mul_le_mul_left (Fintype.card J) hc]
  · have hleft j s : (left s).read (Sum.elim x z ∘ loc j) =
        some (concat A.keys (s, x ∘ A.source j s)) := by
      apply congrArg some
      funext i; cases i <;> rfl
    have hright (j : J) (a : Fin n × Q) :
        (right a).read (Sum.elim x z ∘ loc j) = flatten stackRead (data z j) a := by
      let y := line z j a.1
      have he : (right a).read (Sum.elim x z ∘ loc j) = stackRead (y ∘ some) a.2 := by
        change (if y _ then some _ else none) = (if y _ then some _ else none)
        split_ifs
        · apply congrArg some
          funext i; cases i <;> rfl
        · rfl
      have hc : y = encode (data z j a.1) := hp.1 _ _
      rw [he, hc]
      unfold flatten
      cases data z j a.1 <;> rfl
    change (∏ j, f (Sum.elim x z ∘ loc j)) = _
    simp only [f, hleft, hright]
    rw [all_flags]
    unfold Short
    congr! 1

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Input
open Transcript Finset
open scoped Classical

variable {X Z F : Type} [Field F] [Fintype X] [Fintype Z] {w u : ℕ}

private theorem combine {a b c : (X ⊕ Z → Bool) → F} {p q r : ℕ} (hu : 3 ≤ u)
    (ha : WideWeight F u (Allowed F w) a p)
    (hb : WideWeight F u (Allowed F w) b q)
    (hc : WideWeight F u (Allowed F w) c r) :
    WideWeight F u (Allowed F w)
      (fun x => ∑ z, a (Sum.elim x z) * b (Sum.elim x z) * c (Sum.elim x z))
      (8 * Fintype.card (X ⊕ Z) + 9 * (p + q + r)) := by
  let f : Fin 3 → (X ⊕ Z → Bool) → F := ![a, b, c]
  let t : Fin 3 → ℕ := ![p, q, r]
  have h : ∀ i, WideWeight F u (Allowed F w) (f i) (t i) := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  convert wide_sum f (fun _ => id) t hu h using 1
  · funext x
    simp [weightedSum, Fin.prod_univ_three, f]
  · simp [Fin.sum_univ_three, t]

variable {I J S Q N K P : Type} [Fintype I] [Fintype J] [Fintype S]
  [Fintype Q] [Fintype N] [Fintype K] [Fintype P]
  (A : Input X I J S Q N K P) {h j n : ℕ}

theorem supply (hu : 3 ≤ u) (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (low : w ≤ Fintype.card N + Fintype.card (Body Q K P) + 2)
    (high : Fintype.card N + Fintype.card (Body Q K P) + 2 ≤ 4 * w)
    (small : 2 * (Fintype.card (Body Q K P) + 1) < j)
    (rows : Fintype.card I + Fintype.card J * n ≤ 2 ^ j)
    (size : Fintype.card S + n * Fintype.card Q ≤ 2 ^ h)
    (arity : 2 * 2 ^ h * (Fintype.card K + Fintype.card P + 2) ≤ min u (min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))) :
    ∃ f : (X → Bool) → F,
      WideWeight F u (Allowed F w) f
        (1000000 * (Fintype.card X + 2 ^ j * (1 + w) + Fintype.card J * 2 ^ h * (Fintype.card K + Fintype.card P + 3))) ∧
      ∀ x owner idx, A.Valid n x owner idx → f x = if A.Supplied x owner idx then 1 else 0 := by
  let order := Fintype.equivFin (Option ((Body Q K P) → Bool))
  let : LinearOrder (Option ((Body Q K P) → Bool)) := LinearOrder.lift' order order.injective
  have room : 2 * 2 ^ j * (Fintype.card (N ⊕ (Body Q K P)) + 2) ≤ u := by
    rw [Fintype.card_sum]
    calc
      _ ≤ 2 * 2 ^ j * (4 * w) := Nat.mul_le_mul_left _ high
      _ ≤ 2 * 2 ^ (j + 1) * (2 * j + 2) := by rw [pow_succ]; nlinarith only [Nat.mul_le_mul_left (2 ^ j) hj, Nat.zero_le (2 ^ j)]
      _ ≤ _ := ha
  obtain ⟨f, hf, ef⟩ := A.long_sort (F := F) hu hj (by omega) room
    (by rwa [Fintype.card_sum]) (by rwa [Fintype.card_sum]) rows
  have ht := check_store (F := F) (Sum.inr : (Store J n (Body Q K P)) → X ⊕ (Store J n (Body Q K P))) hj hj' hu ha small (by omega)
  obtain ⟨g, hg, eg⟩ := A.short_sort (F := F) hu size arity
  let check (x : X → Bool) (z : (Store J n (Body Q K P)) → Bool) :=
    f (Sum.elim x z) * (if Canonical z then 1 else 0) * g (Sum.elim x z)
  refine ⟨fun x => ∑ z, check x z, ?_, ?_⟩
  · have net := combine hu hf ht hg
    intro a ix
    obtain ⟨v, hv, hn⟩ := net a ix
    refine ⟨v, hv.trans ?_, hn⟩
    have hstore : Fintype.card (Store J n (Body Q K P)) ≤ 2 ^ j * w := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, ← mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_sum]
    have hh := Nat.mul_le_mul_left (2 ^ j) hj'
    have hshort := Nat.zero_le (Fintype.card J * 2 ^ h * (Fintype.card K + Fintype.card P + 3))
    nlinarith only [hh, hstore, Nat.zero_le (2 ^ j), Nat.zero_le (2 ^ j * w),
      Nat.zero_le (Fintype.card X), hshort]
  · intro x owner idx hvalid
    obtain ⟨z, ⟨hz, hcopy⟩, uniq⟩ := unique_store owner (A.payload x) n hvalid.cap
    change (∑ z, check x z) = _
    rw [sum_eq_single z]
    · unfold check
      rw [ef x owner hvalid.names, ite_eq_left hcopy, ite_eq_left hz, one_mul, one_mul, eg x z hz]
      have hs : A.Short x z ↔ A.Supplied x owner idx :=
        compare owner idx hvalid.cover A.keys (fun j s => x ∘ A.source j s)
          (A.payload x) hvalid.stack (data z) hcopy
      simp only [hs]
    · intro t _ hn
      unfold check
      by_cases hp : Canonical t
      · have hc : ¬Match (label owner (A.payload x)) (Exterior.names (data t)) :=
          fun hh => hn (uniq _ ⟨hp, hh⟩)
        rw [ef x owner hvalid.names, ite_eq_right hc, zero_mul, zero_mul]
      · rw [ite_eq_right hp, mul_zero, zero_mul]
    · simp

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Input
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase

structure Poly {I : Type*} (s f : I → ℕ) : Prop where
  two : ∀ i, 2 ≤ s i
  bound : ∃ k : ℕ, ∀ i, f i ≤ s i ^ k

namespace Poly
variable {I : Type*} {s t f g : I → ℕ}

theorem const (h : ∀ i, 2 ≤ s i) (n : ℕ) : Poly s (fun _ => n) :=
  ⟨h, n, fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (h i) n)⟩

theorem of_le (h : ∀ i, 2 ≤ s i) (hf : ∀ i, f i ≤ s i) : Poly s f :=
  ⟨h, 1, by simpa using hf⟩

theorem mono (h : Poly s f) (hg : ∀ i, g i ≤ f i) : Poly s g :=
  let ⟨k, hk⟩ := h.bound
  ⟨h.two, k, fun i => (hg i).trans (hk i)⟩

theorem grow (h : Poly s f) (ht : ∀ i, s i ≤ t i) : Poly t f :=
  let ⟨k, hk⟩ := h.bound
  ⟨fun i => (h.two i).trans (ht i), k, fun i => (hk i).trans (Nat.pow_le_pow_left (ht i) k)⟩

theorem pow_sum {n : ℕ} (h : 2 ≤ n) (i j : ℕ) : n ^ i + n ^ j ≤ n ^ (max i j + 1) := by
  have hi := Nat.pow_le_pow_right (show 0 < n by omega) (le_max_left i j)
  have hj := Nat.pow_le_pow_right (show 0 < n by omega) (le_max_right i j)
  rw [pow_succ]
  exact (Nat.add_le_add hi hj).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ h)

theorem add (h : Poly s f) (h' : Poly s g) : Poly s (fun i => f i + g i) :=
  let ⟨j, hj⟩ := h.bound
  let ⟨k, hk⟩ := h'.bound
  ⟨h.two, max j k + 1, fun i => (Nat.add_le_add (hj i) (hk i)).trans (pow_sum (h.two i) ..)⟩

theorem mul (h : Poly s f) (h' : Poly s g) : Poly s (fun i => f i * g i) :=
  let ⟨j, hj⟩ := h.bound
  let ⟨k, hk⟩ := h'.bound
  ⟨h.two, j + k, fun i => (Nat.mul_le_mul (hj i) (hk i)).trans_eq (pow_add ..).symm⟩

theorem pow (h : Poly s f) (n : ℕ) : Poly s (fun i => f i ^ n) :=
  let ⟨j, hj⟩ := h.bound
  ⟨h.two, j * n, fun i => (Nat.pow_le_pow_left (hj i) n).trans_eq (pow_mul ..).symm⟩

theorem of_exp (h : Poly s (fun i => 2 ^ f i)) : Poly s f :=
  h.mono (fun _ => Nat.lt_two_pow_self.le)

theorem exp_add (h : Poly s (fun i => 2 ^ f i)) (h' : Poly s (fun i => 2 ^ g i)) :
    Poly s (fun i => 2 ^ (f i + g i)) := by
  simpa only [pow_add] using h.mul h'

theorem clog (h : Poly s f) : Poly s (fun i => Nat.clog 2 (f i)) :=
  h.mono (fun _ => (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le)

theorem exp_clog (h : Poly s f) : Poly s (fun i => 2 ^ Nat.clog 2 (f i)) := by
  refine ((h.add (const h.two 1)).mul (const h.two 2)).mono fun i => ?_
  cases he : Nat.clog 2 (f i) with
  | zero => rw [pow_zero]; omega
  | succ k =>
    have ht : ¬ f i ≤ 2 ^ k := fun hn => by
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
      omega
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (by omega)

end Poly
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact

open Finset Install Classical
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] {a b M : ℕ}

private theorem countTest (p : ℕ → Prop) (hM : 2 ≤ M) (hJ : Fintype.card J ≤ M ^ 2) :
    BNet F (fun (x : J → Bool) (_ : Unit) => decide (p (univ.filter (fun j => x j = true)).card))
      (M ^ 25) := by
  let w := Nat.log 2 (M ^ 2) + 1
  have hp : M ^ 2 < 2 ^ w := Nat.lt_pow_succ_log_self (by decide) _
  have ht : 2 ^ w ≤ 2 * M ^ 2 := by
    unfold w
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  have hw := (Nat.lt_two_pow_self (n := w)).trans_le ht
  clear_value w
  let f (x : slots (word w) → Bool) (_ : Unit) := decide (p (Control.decode w x).val)
  have hdep : Depends f w := by
    intro i
    exact ⟨univ, by simp, fun x y h => congrArg (fun t => f t i) (funext fun j => h j (mem_univ _))⟩
  have h := BNet.comp (Processor.Register.weighted F w (fun _ : J => 1)) (hdep.bnet F)
  have hs : 20000 * (1 + Fintype.card J) * (1 + w) + (w + localCost w) ≤ M ^ 25 := by
    have hl : localCost w ≤ 40 * M ^ 2 := by unfold localCost; rw [pow_succ]; omega
    have hz : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 20000 * (2 * M ^ 2) * (2 * M ^ 2) + 42 * M ^ 2 := by gcongr <;> omega
      _ ≤ 80042 * M ^ 4 := by nlinarith only [hz]
      _ ≤ _ := by
        rw [show M ^ 25 = M ^ 21 * M ^ 4 from pow_add M 21 4]
        exact Nat.mul_le_mul_right _ ((by decide : 80042 ≤ 2 ^ 21).trans (Nat.pow_le_pow_left hM _))
  simp only [card_slots, wd_word, Fintype.card_unit, mul_one] at h
  convert h.mono hs using 1
  funext x t
  have hc : (univ.filter (fun j => x j = true)).card < 2 ^ w :=
    ((card_filter_le _ _).trans hJ).trans_lt hp
  simp only [f, Function.comp_apply, Processor.digits, Equiv.apply_symm_apply,
    Fin.val_ofNat, sum_boole, Nat.cast_id, Nat.mod_eq_of_lt hc]

def bound (M k : ℕ) := M ^ (25 + 6 * k)

def Gate (F : Type) [Field F] (M k : ℕ) (p : (I → Bool) → Prop) :=
  BNet F (fun x (_ : Unit) => decide (p x)) (bound M k)

namespace Gate

variable {p q : (I → Bool) → Prop} (hM : 2 ≤ M) (hI : Fintype.card I ≤ M ^ 2)

omit [Fintype I] in
theorem congr (h : Gate F M a p) (he : ∀ x, p x ↔ q x) : Gate F M a q := by
  simpa only [Gate, he] using h

include hM in
omit [Fintype I] in
theorem mono (h : Gate F M a p) (hab : a ≤ b) : Gate F M b p :=
  BNet.mono h (Nat.pow_le_pow_right (by omega) (by omega))

include hM in
private theorem slack (k : ℕ) {t u : ℕ} (ht : t ≤ M ^ 2) (hu : u ≤ M ^ 2) :
    t + u * (2 * t + bound M k) + bound M 0 ≤ bound M (k + 1) := by
  let v := bound M k
  have ht' : t ≤ v := ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hb : bound M 0 ≤ v := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ v + M ^ 2 * (2 * v + v) + v := by gcongr
    _ = (2 + 3 * M ^ 2) * v := by ring
    _ ≤ M ^ 6 * v := by
      apply Nat.mul_le_mul_right
      have h4 : 16 ≤ M ^ 4 := Nat.pow_le_pow_left hM 4
      have h2 : 4 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
      nlinarith only [h4, h2]
    _ = _ := by unfold v bound; rw [← pow_add]; congr 1; omega

include hM hI in
theorem atom (p : Bool → Bool → Prop) (i j : I) :
    Gate F M 0 (fun x => p (x i) (x j)) := by
  have hp : Depends (fun (x : I → Bool) (_ : Unit) => decide (p (x i) (x j))) 2 :=
    fun _ => ⟨{i, j}, card_le_two, fun x y h => by dsimp only; rw [h i (by simp), h j (by simp)]⟩
  apply (hp.bnet F).mono
  rw [Fintype.card_unit, mul_one]
  have he : M ^ 2 + localCost 2 ≤ M ^ 23 * M ^ 2 := by
    have h₁ : 100 ≤ M ^ 23 := (by decide : 100 ≤ 2 ^ 23).trans (Nat.pow_le_pow_left hM _)
    have h₂ : 4 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
    change M ^ 2 + 68 ≤ _
    nlinarith only [h₁, h₂]
  exact (Nat.add_le_add_right hI _).trans (he.trans_eq (pow_add M 23 2).symm)

include hM hI in
theorem collect (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) :
    BNet F (fun x j => decide (P j x)) (bound M (a + 1)) := by
  have ht := (BNet.collect _ h).rename (.refl I) (Equiv.prodUnique _ Unit)
  exact ht.mono ((Nat.le_add_right ..).trans (slack hM a hI hJ))

include hM hI in
theorem count (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) (f : ℕ → Prop) :
    Gate F M (a + 1) (fun x => f (univ.filter (fun j => P j x)).card) := by
  have ht := (BNet.collect _ h).rename (.refl I) (Equiv.prodUnique _ Unit)
  have k := (ht.comp (countTest f hM hJ)).mono (slack hM a hI hJ)
  change BNet F (fun x (_ : Unit) => decide (f (univ.filter (fun j => decide (P j x) = true)).card)) _ at k
  simpa only [Gate, decide_eq_true_eq] using k

include hM hI in
theorem every (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) : Gate F M (a + 1) (fun x => ∀ j, P j x) := by
  apply (count hM hI hJ P h (· = Fintype.card J)).congr
  intro x
  rw [← card_univ, card_filter_eq_iff]
  simp

include hM hI in
theorem any (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) : Gate F M (a + 1) (fun x => ∃ j, P j x) := by
  apply (count hM hI hJ P h (0 < ·)).congr
  intro x
  simp [card_pos, filter_nonempty_iff]

include hM hI in
theorem absent (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) : Gate F M (a + 1) (fun x => ¬∃ j, P j x) := by
  apply (count hM hI hJ P h (· = 0)).congr
  intro x
  simp [card_eq_zero, filter_eq_empty_iff]

include hM hI in
theorem both (h : Gate F M a p) (k : Gate F M a q) :
    Gate F M (a + 1) (fun x => p x ∧ q x) := by
  let P (b : Bool) := if b then q else p
  have t : ∀ b, Gate F M a (P b) := by rintro (_|_); exact h; exact k
  exact (every hM hI (by simpa using hM.trans (Nat.le_pow (by decide : 0 < 2))) P t).congr
    (fun _ => by simp [P])

end Gate
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact

open Finset Classical
abbrev Input (K : Type) (e : ℕ) := K × Option (Fin e)
abbrev Output (K : Type) (d e : ℕ) := (Fin d × Fin e) ⊕ (K × Fin d)

variable {K : Type} [Fintype K] {d e : ℕ}

def name (x : Input K e → Bool) (k : K) (j : Fin e) := x (k, some j)

def names (x : Input K e → Bool) :=
  (univ.filter (fun k => x (k, none) = true)).image (name x)

private def pos (k : K) := (Fintype.equivFin K k).val

private def lead (x : Input K e → Bool) (k : K) : Prop :=
  x (k, none) = true ∧ ¬∃ j, (pos j < pos k ∧ x (j, none) = true) ∧ name x j = name x k

private def before (x : Input K e → Bool) (k : K) :=
  univ.filter (fun j => pos j < pos k ∧ lead x j)

private def atRank (x : Input K e → Bool) (k : K) (i : Fin d) : Prop :=
  lead x k ∧ (before x k).card = i.val

def run (d : ℕ) (x : Input K e → Bool) : Output K d e → Bool
  | .inl (i, j) => decide (∃ k, atRank x k i ∧ name x k j = true)
  | .inr (k, i) => decide (∃ t, atRank x t i ∧ name x t = name x k)

variable (x : Input K e → Bool)

private theorem pos_injective : Function.Injective (pos (K := K)) :=
  Fin.val_injective.comp (Fintype.equivFin K).injective

private theorem lead_exists (k : K) (hk : x (k, none) = true) :
    ∃ j, lead x j ∧ name x j = name x k := by
  let s := univ.filter (fun j => x (j, none) = true ∧ name x j = name x k)
  obtain ⟨j, hj, hle⟩ := exists_min_image s pos ⟨k, by simp [s, hk]⟩
  obtain ⟨hu, he⟩ := (mem_filter.mp hj).2
  refine ⟨j, ⟨hu, ?_⟩, he⟩
  rintro ⟨t, ⟨ht, hv⟩, h⟩
  exact ht.not_ge (hle t (mem_filter.mpr ⟨mem_univ _, hv, h.trans he⟩))

private theorem lead_unique {k j : K} (hk : lead x k) (hj : lead x j)
    (he : name x k = name x j) : k = j := by
  apply pos_injective
  exact le_antisymm (le_of_not_gt (fun h => hk.2 ⟨j, ⟨h, hj.1⟩, he.symm⟩))
    (le_of_not_gt (fun h => hj.2 ⟨k, ⟨h, hk.1⟩, he⟩))

private theorem rank_lt {k : K} (s : Finset K)
    (hm : k ∈ s) (hu : before x k ⊆ s) : (before x k).card < s.card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu, by
    intro he
    rw [← he] at hm
    exact (mem_filter.mp hm).2.1.false⟩)

private theorem rank_bound {k : K} (hk : lead x k) : (before x k).card < (names x).card := by
  let s := univ.filter (lead x)
  have h := rank_lt x (k := k) s (by simp [s, hk]) (fun _ hj => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hj).2.2⟩)
  apply h.trans_le
  apply card_le_card_of_injOn (name x)
  · exact fun j hj => mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩, rfl⟩
  · exact fun _ hj _ ht => lead_unique x (mem_filter.mp hj).2 (mem_filter.mp ht).2

private theorem rank_unique {k j : K} {i : Fin d} (hk : atRank x k i) (hj : atRank x j i) :
    k = j := by
  have lt {u v : K} (hu : lead x u) (hv : pos u < pos v) :
      (before x u).card < (before x v).card := by
    refine rank_lt x (k := u) _ (mem_filter.mpr ⟨mem_univ _, hv, hu⟩) ?_
    intro t ht
    obtain ⟨h, h'⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, h.trans hv, h'⟩
  rcases lt_trichotomy (pos k) (pos j) with h | h | h
  · exact ((lt hk.1 h).ne (hk.2.trans hj.2.symm)).elim
  · exact pos_injective h
  · exact ((lt hj.1 h).ne (hj.2.trans hk.2.symm)).elim

theorem correct (hd : 0 < d) (x : Input K e → Bool) (hx : (names x).card ≤ d) :
    ∃ f : (Fin e → Bool) → Fin d, ∀ k, x (k, none) = true →
      (∀ j, run d x (.inl (f (name x k), j)) = name x k j) ∧
      (∀ i, run d x (.inr (k, i)) = decide (i = f (name x k))) := by
  have pick (v : Fin e → Bool) : ∃ i : Fin d, ∀ k, lead x k → name x k = v → atRank x k i := by
    by_cases h : ∃ k, lead x k ∧ name x k = v
    · obtain ⟨k, hk, he⟩ := h
      refine ⟨⟨_, (rank_bound x hk).trans_le hx⟩, fun j hj hj' => ?_⟩
      rw [lead_unique x hj hk (hj'.trans he.symm)]
      exact ⟨hk, rfl⟩
    · exact ⟨⟨0, hd⟩, fun k hk he => (h ⟨k, hk, he⟩).elim⟩
  choose f hf using pick
  refine ⟨f, fun k hk => ?_⟩
  obtain ⟨t, ht, he⟩ := lead_exists x k hk
  have h := hf _ t ht he
  constructor
  · intro j
    apply Bool.eq_iff_iff.mpr
    simp only [run, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, hj⟩
      rwa [rank_unique x hq h, he] at hj
    · exact fun hj => ⟨t, h, he.symm ▸ hj⟩
  · intro i
    simp only [run, decide_eq_decide]
    exact ⟨fun ⟨q, hq, hq'⟩ => Fin.ext (hq.2.symm.trans (hf _ q hq.1 hq').2), fun e => ⟨t, e ▸ h, he⟩⟩

theorem net (F K : Type) [Field F] [Fintype K] (d e : ℕ) :
    Install.BNet F (run (K := K) (e := e) d) ((Fintype.card K + d + e + 2) ^ 100) := by
  let M := Fintype.card K + d + e + 2
  let I := Input K e
  have hm : 2 ≤ M := by omega
  have hi : Fintype.card I ≤ M ^ 2 := by
    simp only [I, Input, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hk : Fintype.card K ≤ M ^ 2 :=
    (by omega : Fintype.card K ≤ M).trans (Nat.le_pow (by decide))
  have he : Fintype.card (Fin e) ≤ M ^ 2 := by
    rw [Fintype.card_fin]
    exact (by omega : e ≤ M).trans (Nat.le_pow (by decide))
  have hatom := Gate.atom (F := F) hm hi
  have used (k : K) : Gate F M 0 (fun x : I → Bool => x (k, none) = true) :=
    hatom (fun t _ => t = true) (k, none) (k, none)
  have same (j k : K) : Gate F M 1 (fun x : I → Bool => name x j = name x k) := by
    apply (Gate.every hm hi he _ (fun t => hatom Eq (j, some t) (k, some t))).congr
    exact fun x => funext_iff.symm
  have leads (k : K) : Gate F M 4 (fun x : I → Bool => lead x k) := by
    have prev (j : K) := hatom (fun t _ => pos j < pos k ∧ t = true) (j, none) (j, none)
    have both (j : K) := Gate.both hm hi ((prev j).mono hm (by decide : 0 ≤ 1)) (same j k)
    exact Gate.both hm hi ((used k).mono hm (by decide : 0 ≤ 3)) (Gate.absent hm hi hk _ both)
  have rank (k : K) (i : Fin d) : Gate F M 7 (fun x : I → Bool => atRank x k i) := by
    have prev (j : K) := hatom (fun _ _ => pos j < pos k) (j, none) (j, none)
    have both (j : K) := Gate.both hm hi ((prev j).mono hm (by decide : 0 ≤ 4)) (leads j)
    have hcnt := Gate.count hm hi hk _ both (· = i.val)
    apply Gate.both hm hi ((leads k).mono hm (by decide : 4 ≤ 6))
    apply hcnt.congr
    intro x
    simp only [before]
    congr! 4
  have output (j : Output K d e) : Gate F M 9 (fun x : I → Bool => run d x j = true) := by
    rcases j with ⟨i, t⟩ | ⟨k, i⟩
    · have bit (k : K) := hatom (fun a _ => a = true) (k, some t) (k, some t)
      have both (k : K) := Gate.both hm hi (rank k i) ((bit k).mono hm (by decide : 0 ≤ 7))
      exact (Gate.any hm hi hk _ both).congr (fun _ => by simp only [run, decide_eq_true_eq]; rfl)
    · have both (t : K) := Gate.both hm hi (rank t i) ((same t k).mono hm (by decide : 1 ≤ 7))
      exact (Gate.any hm hi hk _ both).congr (fun _ => by simp only [run, decide_eq_true_eq])
  have ho : Fintype.card (Output K d e) ≤ M ^ 2 := by
    simp only [Output, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_comm d, ← Nat.add_mul, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have H := Gate.collect hm hi ho _ output
  have heq : (fun x j => @decide (run d x j = true) (propDecidable _)) =
      run (K := K) (e := e) d := by funext x j; simp
  rw [heq] at H
  exact H.mono (Nat.pow_le_pow_right (by omega) (by decide))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open Finset
open scoped Classical
variable {ι X : Type*}

def Accurate (w : ι → ℝ) (accept : ι → X → Prop) (good : X → Prop) : Prop :=
  ∀ x, 2 / 3 ≤ ∑' i, if (accept i x ↔ good x) then w i else 0

def Gap (w : ι → ℝ) (accept : ι → X → Prop) (good : X → Prop) (S : Finset ι) : Prop :=
  ∀ x y, good x → ¬good y →
    (∑ i ∈ S, if accept i y then w i else 0) < ∑ i ∈ S, if accept i x then w i else 0

variable {w : ι → ℝ} {accept : ι → X → Prop} {good : X → Prop}
  (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1) (ha : Accurate w accept good)

include hw hs ha in
private theorem mistake (S : Finset ι) (x : X) :
    (∑ i ∈ S, if (accept i x ↔ good x) then 0 else w i) ≤ 1 / 3 := by
  let f i := if (accept i x ↔ good x) then w i else 0
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun i => by unfold f; split <;> simp [hw])
    (fun i => by unfold f; split <;> simp [hw]) hs.summable
  have he (i) : w i - f i = if (accept i x ↔ good x) then 0 else w i := by
    unfold f; split <;> simp_all
  have ht := hs.sub hf.hasSum
  simp_rw [he] at ht
  refine (sum_le_hasSum S (fun i _ => by split <;> simp [hw]) ht).trans ?_
  have hh : 2 / 3 ≤ ∑' i, f i := ha x
  linarith

include hw hs ha in
theorem retained_gap (S : Finset ι) {x y : X} (hx : good x) (hy : ¬good y) :
    (∑ i ∈ S, w i) - 2 / 3 ≤
      (∑ i ∈ S, if accept i x then w i else 0) - (∑ i ∈ S, if accept i y then w i else 0) := by
  have h := mistake hw hs ha S x
  have k := mistake hw hs ha S y
  simp only [hx, iff_true] at h
  simp only [hy, iff_false, ite_not] at k
  have he : (∑ i ∈ S, if accept i x then w i else 0) +
      (∑ i ∈ S, if accept i x then 0 else w i) = ∑ i ∈ S, w i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by split <;> simp_all)
  linarith

include hw hs ha in
theorem mass_gap (S : Finset ι) (hm : 2 / 3 < ∑ i ∈ S, w i) : Gap w accept good S :=
  fun _ _ hx hy => sub_pos.mp ((sub_pos.mpr hm).trans_le (retained_gap hw hs ha S hx hy))

include hw hs ha in
theorem finite_gap [Fintype ι] : Gap w accept good univ := by
  apply mass_gap hw hs ha
  have hm := hs.tsum_eq
  rw [tsum_fintype] at hm
  rw [hm]
  norm_num

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

inductive Operand (F : Type*) (n t : ℕ)
  | scalar (a : F)
  | input (i : Index n)
  | aux (j : Fin t)

inductive Op
  | add | sub | mul

inductive Instruction (F : Type*) (n t : ℕ)
  | eq (a b : Operand F n t)
  | ne (a b : Operand F n t)
  | op (f : Op) (a b c : Operand F n t)
  | div (a b c : Operand F n t)

structure Path (F : Type*) (n : ℕ) where
  vars : ℕ
  code : List (Instruction F n vars)

abbrev Verifier (F : Type*) (n : ℕ) := List (Path F n)

variable {F : Type*} {n t : ℕ}

def Operand.eval (x : Index n → F) (w : Fin t → F) : Operand F n t → F
  | .scalar a => a
  | .input i => x i
  | .aux j => w j

def Op.eval [Ring F] (f : Op) (a b : F) : F :=
  match f with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

variable [Field F]

def Instruction.holds (x : Index n → F) (w : Fin t → F) : Instruction F n t → Prop
  | .eq a b => a.eval x w = b.eval x w
  | .ne a b => a.eval x w ≠ b.eval x w
  | .op f a b c => f.eval (a.eval x w) (b.eval x w) = c.eval x w
  | .div a b c => b.eval x w ≠ 0 ∧ a.eval x w / b.eval x w = c.eval x w

def Path.accept (p : Path F n) (x : Index n → F) : Prop :=
  ∃ w, ∀ i ∈ p.code, i.holds x w

def Verifier.accept (A : Verifier F n) (x : Index n → F) : Prop :=
  ∃ p ∈ A, p.accept x

def Verifier.cost (A : Verifier F n) (c : ℝ) : Prop :=
  ∀ p ∈ A, (p.code.length : ℝ) ≤ c

private def Operand.names : Operand F n t → Finset (Index n)
  | .input i => {i}
  | _ => ∅

omit [Field F] in
private theorem Operand.read (a : Operand F n t) :
    a.names.card ≤ 1 ∧ ∀ x y w, (∀ i ∈ a.names, x i = y i) → a.eval x w = a.eval y w := by
  cases a <;> simp [names, eval]

private theorem Instruction.read (a : Instruction F n t) :
    ∃ W : Finset (Index n), W.card ≤ 3 ∧
      ∀ x y w, (∀ i ∈ W, x i = y i) → a.holds x w → a.holds y w := by
  have pick (a b c : Operand F n t) :
      ∃ W : Finset (Index n), W.card ≤ 3 ∧ ∀ x y w, (∀ i ∈ W, x i = y i) →
        a.eval x w = a.eval y w ∧ b.eval x w = b.eval y w ∧ c.eval x w = c.eval y w := by
    refine ⟨a.names ∪ b.names ∪ c.names, ?_, fun x y w h => ?_⟩
    · exact (Finset.card_union_le ..).trans (Nat.add_le_add
        ((Finset.card_union_le ..).trans (Nat.add_le_add a.read.1 b.read.1)) c.read.1)
    · exact ⟨a.read.2 _ _ _ (fun i hi => h i (by simp [hi])),
        b.read.2 _ _ _ (fun i hi => h i (by simp [hi])),
        c.read.2 _ _ _ (fun i hi => h i (by simp [hi]))⟩
  cases a with
  | eq a b | ne a b =>
    obtain ⟨W, hW, h⟩ := pick a b b
    refine ⟨W, hW, fun x y w he => ?_⟩
    simp only [holds, (h x y w he).1, (h x y w he).2.1, imp_self]
  | op _ a b c | div a b c =>
    obtain ⟨W, hW, h⟩ := pick a b c
    refine ⟨W, hW, fun x y w he => ?_⟩
    simp only [holds, (h x y w he).1, (h x y w he).2.1, (h x y w he).2.2, imp_self]

private theorem read_code (p : List (Instruction F n t)) :
    ∃ W : Finset (Index n), W.card ≤ 3 * p.length ∧ ∀ x y w, (∀ i ∈ W, x i = y i) →
      ∀ i ∈ p, i.holds x w → i.holds y w := by
  induction p with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons a p ih =>
    obtain ⟨A, hA, ha⟩ := a.read
    obtain ⟨B, hB, hb⟩ := ih
    refine ⟨A ∪ B, (Finset.card_union_le ..).trans (by simp only [List.length_cons]; omega), ?_⟩
    intro x y w h i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ha _ _ _ (fun j hj => h j (Finset.mem_union_left _ hj))
    · exact hb _ _ _ (fun j hj => h j (Finset.mem_union_right _ hj)) _ hi

theorem Verifier.read (A : Verifier F n) {c : ℝ} (hc : A.cost c) {x} (hx : A.accept x) :
    ∃ W : Finset (Index n), (W.card : ℝ) ≤ 3 * c ∧ ∀ y, (∀ i ∈ W, x i = y i) → A.accept y := by
  obtain ⟨p, hp, w, hw⟩ := hx
  obtain ⟨W, hW, h⟩ := read_code p.code
  refine ⟨W, ?_, fun y he => ⟨p, hp, w, fun i hi => h x y w he i hi (hw i hi)⟩⟩
  exact (show (W.card : ℝ) ≤ 3 * p.code.length by exact_mod_cast hW).trans
    (mul_le_mul_of_nonneg_left (hc p hp) (by norm_num))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open scoped Classical

inductive Tree (F : Type*) (n : ℕ) : ℕ → Type _
  | yes {t} : Tree F n t
  | no {t} : Tree F n t
  | test {t} (a b : Operand F n t) (equal unequal : Tree F n t) : Tree F n t
  | op {t} (f : Op) (a b : Operand F n t) (next : Tree F n (t + 1)) : Tree F n t
  | divide {t} (a b : Operand F n t) (next : Tree F n (t + 1)) (failure : Tree F n t) : Tree F n t

variable {F : Type*} {n t : ℕ}

def Operand.raise : Operand F n t → Operand F n (t + 1)
  | .scalar a => .scalar a
  | .input i => .input i
  | .aux j => .aux j.castSucc

@[simp] theorem Operand.eval_raise (a : Operand F n t) (x : Index n → F) (w : Fin (t + 1) → F) :
    a.raise.eval x w = a.eval x (Fin.init w) := by
  cases a <;> rfl

def Tree.depth {t : ℕ} : Tree F n t → ℕ
  | .yes | .no => 0
  | .test _ _ u v => max u.depth v.depth + 1
  | .op _ _ _ u => u.depth + 1
  | .divide _ _ u v => max u.depth v.depth + 1

variable [Field F]

def Tree.run {t : ℕ} : Tree F n t → (Index n → F) → (Fin t → F) → Prop
  | .yes, _, _ => True
  | .no, _, _ => False
  | .test a b u v, x, w => if a.eval x w = b.eval x w then u.run x w else v.run x w
  | .op f a b u, x, w => u.run x (Fin.snoc w (f.eval (a.eval x w) (b.eval x w)))
  | .divide a b u v, x, w => if b.eval x w = 0 then v.run x w
      else u.run x (Fin.snoc w (a.eval x w / b.eval x w))

def Tree.accept (u : Tree F n t) (x : Index n → F) := ∃ w, u.run x w

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Filter
variable (F : Type*) [Field F]

def TreeSupportPossible (ρ v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (t : ι → ℕ) (A : ∀ i, Tree F n (t i)),
      (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ (ρ + ε) ∧ (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧
      (∀ i, ((A i).depth : ℝ) ≤ (n : ℝ) ^ (v + ε)) ∧ Accurate w (fun i => (A i).accept) Correct

def TreeEntropyPossible (η v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (ι : Type) (_ : Countable ι) (w : ι → ℝ) (t : ι → ℕ) (A : ∀ i, Tree F n (t i)),
      (∃ E, HasSum (fun i => -w i * Real.log (w i)) E ∧ E ≤ (η + ε) * Real.log n) ∧
      (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧ (∀ i, ((A i).depth : ℝ) ≤ (n : ℝ) ^ (v + ε)) ∧
      Accurate w (fun i => (A i).accept) Correct

def treeSupportExponent (ρ : ℝ) := sInf {v : ℝ | TreeSupportPossible F ρ v}
def treeEntropyExponent (η : ℝ) := sInf {v : ℝ | TreeEntropyPossible F η v}

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end
end

section
namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {F X Y Z : Type*} [Field F]

theorem coeff_eq_sum_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → F) (hnodes : Function.Injective nodes)
    (p : Polynomial F) (d : ℕ) (hdegree : p.degree < Fintype.card ι) :
    p.coeff d = ∑ i, p.eval (nodes i) *
      (Lagrange.basis Finset.univ nodes i).coeff d := by
  have hinj : Set.InjOn nodes (↑(Finset.univ : Finset ι)) := hnodes.injOn
  have hinterp := Lagrange.eq_interpolate hinj (by simpa using hdegree)
    (f := p)
  calc
    p.coeff d = (Lagrange.interpolate Finset.univ nodes
        (fun i => p.eval (nodes i))).coeff d := congrArg (fun q => q.coeff d) hinterp
    _ = _ := by
      simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul]

theorem RankAtMost.coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → F) (hnodes : Function.Injective nodes)
    {P : Tensor (Polynomial F) X Y Z} {r : ℕ} (hP : RankAtMost P r)
    (d : ℕ) (hdegree : ∀ x y z, (P x y z).degree < Fintype.card ι) :
    RankAtMost (fun x y z => (P x y z).coeff d) (Fintype.card ι * r) := by
  rcases hP with ⟨a, b, c, rfl⟩
  let w : ι → F := fun i => (Lagrange.basis Finset.univ nodes i).coeff d
  let aa : (ι × Fin r) → X → F := fun i x => w i.1 * (a i.2 x).eval (nodes i.1)
  let bb : (ι × Fin r) → Y → F := fun i y => (b i.2 y).eval (nodes i.1)
  let cc : (ι × Fin r) → Z → F := fun i z => (c i.2 z).eval (nodes i.1)
  have heq : (fun x y z => (∑ j, rankOne (a j) (b j) (c j) x y z).coeff d) =
      fun x y z => ∑ i, rankOne (aa i) (bb i) (cc i) x y z := by
    funext x y z
    rw [coeff_eq_sum_eval nodes hnodes _ d (hdegree x y z)]
    simp only [Fintype.sum_prod_type, rankOne, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [aa, bb, cc, w]
    ring
  rw [heq]
  simpa only [Fintype.card_prod, Fintype.card_fin] using rankAtMost_sum_rankOne aa bb cc

structure PolynomialApproximation (T : Tensor F X Y Z) (r d D : ℕ) where
  polynomial : Tensor (Polynomial F) X Y Z
  rank_bound : RankAtMost polynomial r
  vanishes : ∀ x y z k, k < d → (polynomial x y z).coeff k = 0
  leading : ∀ x y z, (polynomial x y z).coeff d = T x y z
  degree_bound : ∀ x y z, (polynomial x y z).degree ≤ D

namespace PolynomialApproximation

variable {T : Tensor F X Y Z} {r d D : ℕ}

def normalized (A : PolynomialApproximation T r d D) :
    Tensor (Polynomial F) X Y Z :=
  fun x y z => Classical.choose (Polynomial.X_pow_dvd_iff.mpr (A.vanishes x y z))

theorem polynomial_eq (A : PolynomialApproximation T r d D) (x : X) (y : Y) (z : Z) :
    A.polynomial x y z = Polynomial.X ^ d * A.normalized x y z :=
  Classical.choose_spec (Polynomial.X_pow_dvd_iff.mpr (A.vanishes x y z))

theorem normalized_constant (A : PolynomialApproximation T r d D)
    (x : X) (y : Y) (z : Z) : (A.normalized x y z).coeff 0 = T x y z := by
  have h := A.leading x y z
  rw [A.polynomial_eq] at h
  simpa only [Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] using h

theorem power_polynomial_eq (A : PolynomialApproximation T r d D) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :
    Tensor.power A.polynomial n x y z =
      Polynomial.X ^ (d * n) * Tensor.power A.normalized n x y z := by
  simp [Tensor.power, A.polynomial_eq, Finset.prod_mul_distrib, ← pow_mul]

def power (A : PolynomialApproximation T r d D) (n : ℕ) :
    PolynomialApproximation (Tensor.power T n) (r ^ n) (d * n) (D * n) where
  polynomial := Tensor.power A.polynomial n
  rank_bound := A.rank_bound.power n
  vanishes := by
    intro x y z k hk
    rw [A.power_polynomial_eq]
    simp only [Polynomial.coeff_X_pow_mul', Nat.not_le_of_lt hk, ite_false]
  leading := by
    intro x y z
    rw [A.power_polynomial_eq]
    simp only [Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
      Tensor.power, Polynomial.coeff_zero_prod, A.normalized_constant]
  degree_bound := by
    intro x y z
    apply Polynomial.degree_le_of_natDegree_le
    calc
      (Tensor.power A.polynomial n x y z).natDegree ≤
          ∑ i, (A.polynomial (x i) (y i) (z i)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin n, D := by
        apply Finset.sum_le_sum
        intro i hi
        exact Polynomial.natDegree_le_of_degree_le (A.degree_bound (x i) (y i) (z i))
      _ = D * n := by simp [Nat.mul_comm]

theorem rank_power [CharZero F] (A : PolynomialApproximation T r d D) (n : ℕ) :
    RankAtMost (Tensor.power T n) ((D * n + 1) * r ^ n) := by
  let nodes : Fin (D * n + 1) → F := fun i => (i.val : F)
  have hinj : Function.Injective nodes := by
    intro i j h
    apply Fin.ext
    exact Nat.cast_injective h
  have hdegree (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :
      ((A.power n).polynomial x y z).degree < Fintype.card (Fin (D * n + 1)) := by
    simp only [Fintype.card_fin]
    exact lt_of_le_of_lt ((A.power n).degree_bound x y z)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (D * n)))
  have h := (A.power n).rank_bound.coeff nodes hinj (d * n) hdegree
  have heq : (fun x y z => ((A.power n).polynomial x y z).coeff (d * n)) =
      Tensor.power T n := by
    funext x y z
    exact (A.power n).leading x y z
  rw [heq, Fintype.card_fin] at h
  exact h

theorem rank_normalized_eval (A : PolynomialApproximation T r d D)
    (t : F) (ht : t ≠ 0) :
    RankAtMost (fun x y z => (A.normalized x y z).eval t) r := by
  have h := (A.rank_bound.map (Polynomial.evalRingHom t)).scale ((t ^ d)⁻¹)
  change RankAtMost (fun x y z => (t ^ d)⁻¹ * (A.polynomial x y z).eval t) r at h
  have heq : (fun x y z => (t ^ d)⁻¹ * (A.polynomial x y z).eval t) =
      fun x y z => (A.normalized x y z).eval t := by
    funext x y z
    rw [A.polynomial_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d ht), one_mul]
  rw [heq] at h
  exact h

theorem borderRankAtMost [Fintype X] [Fintype Y] [Fintype Z]
    {S : Tensor ℂ X Y Z} (A : PolynomialApproximation S r d D) :
    BorderRankAtMost S r := by
  let f : ℂ → Tensor ℂ X Y Z := fun t x y z => (A.normalized x y z).eval t
  have hf : Continuous f := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    apply continuous_pi
    intro z
    exact (A.normalized x y z).continuous
  have hclosed : IsClosed {t : ℂ | BorderRankAtMost (f t) r} :=
    isClosed_closure.preimage hf
  have hsubset : ({0}ᶜ : Set ℂ) ⊆ {t : ℂ | BorderRankAtMost (f t) r} := by
    intro t ht
    exact (A.rank_normalized_eval t (by simpa using ht)).borderRankAtMost
  have hz := closure_minimal hsubset hclosed ((dense_compl_singleton (0 : ℂ)) 0)
  have heq : f 0 = S := by
    funext x y z
    simp only [f, ← Polynomial.coeff_zero_eq_eval_zero, A.normalized_constant]
  change BorderRankAtMost (f 0) r at hz
  rw [heq] at hz
  exact hz

end PolynomialApproximation

end Tensor
end MatrixMultiplication.Foundation

end

end OAI
end
