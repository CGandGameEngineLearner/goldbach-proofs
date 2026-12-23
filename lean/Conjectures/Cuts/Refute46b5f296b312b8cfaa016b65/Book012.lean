import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book004
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book005
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.DominatedConvergence
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open Finset

def seats (P V j : ℕ) := min P (2 * V / 2 ^ j)

abbrev Slot (P V k : ℕ) := Σ j : Fin (k + 1), Fin (seats P V j.val)

def capacity {P V k : ℕ} (s : Slot P V k) := 2 ^ s.1.val

theorem card_slots (P V k : ℕ) : Fintype.card (Slot P V k) ≤ (k + 1) * P := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (k + 1), P := sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp

theorem sum_capacity (P V k : ℕ) : ∑ s : Slot P V k, capacity s ≤ (k + 1) * (2 * V) := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : Fin (k + 1), 2 * V := by
      apply sum_le_sum
      intro j _
      simp only [capacity, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    _ = _ := by simp

variable {P V k : ℕ}

def bucket (charge : Fin P → ℕ) (j : ℕ) := univ.filter fun i => Nat.clog 2 (charge i) = j

theorem pow_clog_le_twice {x : ℕ} (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases h : 1 < x
  · have hlt := Nat.pow_pred_clog_lt_self 2 h
    have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) h
    rw [show Nat.clog 2 x = (Nat.clog 2 x).pred + 1 from (Nat.succ_pred_eq_of_pos hpos).symm, pow_succ']
    omega
  · have : x = 1 := by omega
    subst x
    decide

theorem bucket_capacity {charge : Fin P → ℕ} (hpos : ∀ i, 0 < charge i)
    (hsum : ∑ i, charge i ≤ V) (j : ℕ) : (bucket charge j).card ≤ seats P V j := by
  apply le_min
  · simpa using (bucket charge j).card_le_univ
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ = ∑ _ ∈ bucket charge j, 2 ^ j := by simp
      _ ≤ ∑ i ∈ bucket charge j, 2 * charge i := by
        refine sum_le_sum fun i hi => ?_
        rw [← (mem_filter.mp hi).2]
        exact pow_clog_le_twice (hpos i)
      _ ≤ ∑ i, 2 * charge i := sum_le_sum_of_subset (subset_univ _)
      _ ≤ 2 * V := by simp only [two_mul, sum_add_distrib]; omega

def OrderedSeats {n : ℕ} (s : Finset (Fin P)) (f : Fin n → Fin (P + 1)) : Prop :=
  Monotone f ∧ (∀ x, (∃ i, f i = x.castSucc) ↔ x ∈ s) ∧
    ∀ i j, f i = f j → f i ≠ Fin.last P → i = j

theorem unique_seats {n : ℕ} (s : Finset (Fin P)) (hs : s.card ≤ n) :
    ∃! f : Fin n → Fin (P + 1), OrderedSeats s f := by
  let seq := s.orderEmbOfFin rfl
  let f (i : Fin n) := if hi : i.val < s.card then (seq ⟨i, hi⟩).castSucc else Fin.last P
  have good : OrderedSeats s f := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      by_cases h : j.val < s.card
      · have h' : i.val < s.card := lt_of_le_of_lt hij h
        simp only [f, dite_eq_left h, dite_eq_left h']
        exact seq.monotone hij
      · rw [show f j = Fin.last P by simp [f, h]]; exact Fin.le_last _
    · intro x
      constructor
      · rintro ⟨i, he⟩
        have hi : i.val < s.card := by
          by_contra! hh
          rw [show f i = Fin.last P by simp [f, hh.not_gt]] at he
          exact Fin.castSucc_ne_last x he.symm
        simp only [f, dite_eq_left hi, Fin.castSucc_inj] at he
        exact he ▸ s.orderEmbOfFin_mem rfl _
      · intro hx
        obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨x, hx⟩
        refine ⟨Fin.castLE hs j, ?_⟩
        simp only [f, Fin.val_castLE, dite_eq_left j.isLt, Fin.eta]
        exact congrArg (fun p : s => p.val.castSucc) hj
    · intro i j he hi
      have h₁ : i.val < s.card := by by_contra! h; exact hi (dite_eq_right h.not_gt)
      have h₂ : j.val < s.card := by by_contra! h; exact hi (he.trans (dite_eq_right h.not_gt))
      simp only [f, dite_eq_left h₁, dite_eq_left h₂, Fin.castSucc_inj] at he
      exact Fin.ext (congrArg (fun z : Fin s.card => z.val) (seq.injective he))
  refine ⟨f, good, fun g hg => funext fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have aux (a b : Fin n → Fin (P + 1)) (ha : OrderedSeats s a) (hb : OrderedSeats s b)
        (prev : ∀ j, j < i → a j = b j) : ¬a i < b i := by
      intro h
      have hlast : a i ≠ Fin.last P := ne_of_lt (h.trans_le (Fin.le_last _))
      obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.mpr hlast
      obtain ⟨j, hj⟩ := (hb.2.1 x).mpr ((ha.2.1 x).mp ⟨i, hx.symm⟩)
      have hji : j < i := lt_of_not_ge (fun hle => (hb.1 hle).not_gt (hj.trans hx ▸ h))
      have eq : a i = a j := hx.symm.trans (hj.symm.trans (prev j hji).symm)
      exact hji.ne' (ha.2.2 i j eq hlast)
    exact le_antisymm (le_of_not_gt (aux f g good hg (fun j hj => (ih j hj).symm)))
      (le_of_not_gt (aux g f hg good ih))

end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type} [Field F] {a b : Wire} {u s : ℕ} {L : Set (Table F)}

theorem Wide.mono {k : Val a → Val b → F} (h : Wide F u L a b k s)
    {v : ℕ} {T : Set (Table F)} (hu : u ≤ v) (hL : L ⊆ T) : Wide F v T a b k s := by
  induction h with
  | empty => exact .empty
  | table _ _ _ hw h => exact .table _ _ _ (hw.trans hu) (h.imp_right fun ht => hL ht)
  | par _ _ ih ig => exact ih.par ig
  | comp _ _ ih ig => exact ih.comp ig
  | trace _ ih => exact ih.trace
  | pre _ hr ih => exact ih.pre hr
  | post _ hr ih => exact ih.post hr

theorem Net.includeWide {k : Val a → Val b → F} (h : Net F a b k s) (hu : 3 ≤ u) :
    ∃ t ≤ 4 * s, Wide F u L a b k t := by
  obtain ⟨t, ht, hw⟩ := h.wide
  exact ⟨t, ht, hw.mono hu (Set.empty_subset _)⟩

theorem Wide.trivalent {k : Val a → Val b → F} (h : Wide F 3 L a b k s) :
    ∃ v ≤ s, Net F a b k v := by
  obtain ⟨G, he, had, hc⟩ := h.diagram
  refine ⟨Fintype.card G.V, ?_, he ▸ G.net (fun v => (had v).1)⟩
  rw [← hc]
  unfold Diagram.cost
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact Nat.le_add_right _ _

namespace Transcript

open Install

variable {I : Type} [Fintype I] (A : I → Wire) (k : (i : I) → Val (A i) → F)
variable (cost : I → ℕ)

private theorem collect {c : Wire} (read : (i : I) → slots (A i) → slots c)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ (d : Wire) (r : slots d → slots c) (f : Val d → F) (t : ℕ),
      Wide F u L d .unit (fun x _ => f x) t ∧
      t ≤ ∑ i, cost i ∧ ∀ x, f (project r x) = ∏ i, k i (project (read i) x) := by
  classical
  generalize (Finset.univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => exact ⟨.unit, Empty.elim, fun _ => 1, 0, .empty, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨d, r, f, t, hf, ht, he⟩ := ih
    obtain ⟨n, hn, hk⟩ := h i
    refine ⟨.pair (A i) d, Sum.elim (read i) r, fun x => k i x.1 * f x.2, n + t,
      (hk.par hf).post (.unit' _), by rw [Finset.sum_insert hi]; omega, ?_⟩
    intro x
    rw [Finset.prod_insert hi, ← he]
    rfl

variable {c : Wire} (read : (i : I) → slots (A i) → slots (.pair (.pair a b) c))

def value (x : Val a) (y : Val b) :=
  ∑ z : Val c, ∏ i, k i (project (read i) ((x, y), z))

private theorem close (hu : 3 ≤ u) {v : ℕ} (f : Val (.pair (.pair a b) c) → F)
    (hf : Wide F u L (.pair (.pair a b) c) .unit (fun x _ => f x) v) :
    ∃ s ≤ v + 4 * (wd b + wd c), Wide F u L a b (fun x y => ∑ z : Val c, f ((x, y), z)) s := by
  obtain ⟨t, ht, cup⟩ := (Net.cup F b).includeWide (L := L) hu
  have ones (d : Wire) : Net F .unit d (fun _ _ => 1) (wd d) := by
    induction d with
    | bit => exact .table _ _ _ (by decide)
    | unit => exact .empty
    | pair _ _ ih ig => simpa only [wd, one_mul] using (ih.par ig).pre (.unit' _)
  obtain ⟨q, hq, free⟩ := (ones c).includeWide (L := L) hu
  have h₁ := ((hf.par free).pre (.unit' _)).trace
  have h₂ := (((h₁.par cup).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + q + t, by omega, ?_⟩
  simpa only [mul_one, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h₂

theorem wide (hu : 3 ≤ u)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ s ≤ 8 * (wd a + wd b + wd c) + 9 * ∑ i, cost i, Wide F u L a b (value A k read) s := by
  obtain ⟨d, r, f, t, hf, ht, he⟩ := collect A k cost read h
  obtain ⟨n, hn, hp⟩ := project_net F r
  obtain ⟨v, hv, hp⟩ := hp.includeWide (L := L) hu
  have hall : Wide F u L (.pair (.pair a b) c) .unit
      (fun x _ => ∏ i, k i (project (read i) x)) (v + t) := by
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he]
      using hp.comp hf
  obtain ⟨s, hs, hw⟩ := close hu _ hall
  have hw' := hf.width
  simp only [wd] at hn hw'
  exact ⟨s, by omega, hw⟩

theorem net (h : ∀ i, ∃ t ≤ cost i, Net F (A i) .unit (fun x _ => k i x) t) :
    ∃ s ≤ 8 * (wd a + wd b + wd c) + 36 * ∑ i, cost i, Net F a b (value A k read) s := by
  have hw (i : I) : ∃ n ≤ 4 * cost i, Wide F 3 ∅ (A i) .unit (fun x _ => k i x) n := by
    obtain ⟨t, ht, hn⟩ := h i
    obtain ⟨n, hm, hn⟩ := hn.wide
    exact ⟨n, hm.trans (Nat.mul_le_mul_left _ ht), hn⟩
  obtain ⟨t, ht, hn⟩ := wide A k _ read le_rfl hw
  obtain ⟨s, hs, h⟩ := hn.trivalent
  rw [← Finset.mul_sum] at ht
  exact ⟨s, by omega, h⟩

end Transcript
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open Install Classical

variable {F I X Y : Type} [Field F] [Fintype I] [Fintype X] [Fintype Y]
variable {Z : I → Type} [∀ i, Fintype (Z i)]

def weightedSum (k : (i : I) → (Z i → Bool) → F) (read : (i : I) → Z i → X ⊕ Y)
    (x : X → Bool) : F :=
  ∑ y : Y → Bool, ∏ i, k i (Sum.elim x y ∘ read i)

def WideWeight (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    {X : Type} (f : (X → Bool) → F) (m : ℕ) : Prop :=
  ∀ (a : Wire) (i : X ≃ slots a), ∃ v ≤ m, Wide F u L a .unit (fun x _ => f (bits a x ∘ i)) v

variable {u : ℕ} {L : Set (Table F)}

omit [Fintype X] in
theorem of_weight {f : (X → Bool) → F} {n : ℕ} (hu : 3 ≤ u) (h : Weight F f n) :
    WideWeight F u L f (4 * n) := by
  intro a i
  obtain ⟨w, hw, h⟩ := h a i
  obtain ⟨v, hv, h⟩ := h.includeWide (L := L) hu
  exact ⟨v, hv.trans (Nat.mul_le_mul_left 4 hw), h⟩

variable (k : (i : I) → (Z i → Bool) → F) (read : (i : I) → Z i → X ⊕ Y) (cost : I → ℕ)

theorem wide_sum (hu : 3 ≤ u) (h : ∀ i, WideWeight F u L (k i) (cost i)) :
    WideWeight F u L (weightedSum k read)
      (8 * (Fintype.card X + Fintype.card Y) + 9 * ∑ i, cost i) := by
  intro a ix
  let c := word (Fintype.card Y)
  let iy : Y ≃ slots (word (Fintype.card Y)) := Fintype.equivOfCardEq (by simp)
  let A := fun i => word (Fintype.card (Z i))
  let iz (i : I) : Z i ≃ slots (word (Fintype.card (Z i))) := Fintype.equivOfCardEq (by simp)
  let f (i : I) (x : Val (A i)) := k i (bits (A i) x ∘ iz i)
  let place : X ⊕ Y → slots (.pair (.pair a .unit) c) :=
    Sum.elim (fun x => .inl (.inl (ix x))) (fun y => .inr (iy y))
  let r (i : I) := place ∘ read i ∘ (iz i).symm
  obtain ⟨s, hs, hv⟩ := wide A f cost r hu (fun i => h i _ (iz i))
  refine ⟨s, by simpa [wd, c, Fintype.card_congr ix] using hs, ?_⟩
  have he : value (a := a) (b := .unit) (c := c) A f r = fun x _ => weightedSum k read (bits a x ∘ ix) := by
    funext x t
    unfold value weightedSum
    let e := (bits c).trans (iy.symm.arrowCongr (Equiv.refl Bool))
    refine @Fintype.sum_equiv (Val c) (Y → Bool) F (valFintype c) _ _ e _ _ ?_
    intro y
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (k i)
    funext z
    simp only [Function.comp_apply, bits_project, r, Equiv.symm_apply_apply]
    cases read i z <;> rfl
  rwa [he] at hv

theorem weight_sum (h : ∀ i, Weight F (k i) (cost i)) :
    Weight F (weightedSum k read) (8 * (Fintype.card X + Fintype.card Y) + 36 * ∑ i, cost i) := by
  intro a ix
  obtain ⟨s, hs, hw⟩ := wide_sum k read (fun i => 4 * cost i) le_rfl
    (fun i => of_weight (L := ∅) le_rfl (h i)) a ix
  obtain ⟨t, ht, hn⟩ := hw.trivalent
  rw [← Finset.mul_sum] at hs
  exact ⟨t, by omega, hn⟩

end OAI.LinearAlgebra.MatrixExponent.Transcript
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Install.Weight

variable {F I J A : Type} [Field F] [Fintype I] [Fintype J] [Fintype A]
  {m n : ℕ} {f : (I → Bool) → F}

theorem dense (F I : Type) [Field F] [Fintype I] (f : (I → Bool) → F) :
    Weight F f (8 * 2 ^ Fintype.card I) := by
  intro a e
  obtain ⟨v, h, hv⟩ := Net.dense a .unit (fun x _ => f (bits a x ∘ e))
  exact ⟨v, by simpa [Fintype.card_congr e, wd] using hv, h⟩

theorem parallel {g : (J → Bool) → F} (h : Weight F f m) (k : Weight F g n) :
    Weight F (fun x => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) (m + n) := by
  let a := word (Fintype.card I)
  let b := word (Fintype.card J)
  let i : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  let j : J ≃ slots (word (Fintype.card J)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, h⟩ := h a i
  obtain ⟨w, hw, k⟩ := k b j
  apply of_layout (a := .pair a b) (i.sumCongr j)
  exact ⟨v + w, Nat.add_le_add hv hw, (h.par k).post (.unit' _)⟩

theorem pull (h : Weight F f m) (e : I → J) :
    Weight F (fun x => f (x ∘ e)) (Fintype.card J + 2 * Fintype.card I + m) := by
  have hp : BNet F (fun x => x ∘ e) (Fintype.card J + 2 * Fintype.card I) := by
    intro a b i j
    rw [Fintype.card_congr i, Fintype.card_congr j, card_slots, card_slots]
    exact project_net F (i ∘ e ∘ j.symm)
  exact hp.weight h

theorem mul {g : (I → Bool) → F} (h : Weight F f m) (k : Weight F g n) :
    Weight F (fun x => f x * g x) (5 * Fintype.card I + m + n) := by
  have hp := (h.parallel k).pull (Sum.elim id id)
  exact hp.mono (by rw [Fintype.card_sum]; omega)

theorem finite_product (f : A → (I → Bool) → F) (h : ∀ a, Weight F (f a) m) :
    Weight F (fun x => ∏ a, f a x)
      (Fintype.card I + Fintype.card A * (5 * Fintype.card I + m)) := by
  classical
  suffices ∀ u : Finset A, Weight F (fun x => ∏ a ∈ u, f a x)
    (Fintype.card I + u.card * (5 * Fintype.card I + m)) from this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, add_zero]
    intro a e
    rw [Fintype.card_congr e, card_slots]
    exact DNet.discard F a
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact ((h a).mul ih).mono (by rw [add_mul]; omega)

end OAI.LinearAlgebra.MatrixExponent.Install.Weight
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

abbrev Candidate (n : ℕ) := Fin (2 * n)
abbrev Link (n : ℕ) := Candidate n × Fin 6
abbrev Status (n : ℕ) := Candidate n × Option (Fin 6)
abbrev Graph (n : ℕ) := Candidate n → Fin 6 → Fin n

variable {n : ℕ}

def Expands (g : Graph n) : Prop :=
  ∀ S : Finset (Candidate n), S.card * 131072 ≤ n →
    4 * S.card ≤ (S.biUnion (fun i => Finset.univ.image (g i))).card

def degree (g : Graph n) (S : Finset (Candidate n)) (j : Fin n) : ℕ :=
  ((S ×ˢ Finset.univ).filter (fun e => g e.1 e.2 = j)).card

def remain (g : Graph n) (S : Finset (Candidate n)) : Finset (Candidate n) :=
  S.filter (fun i => ∀ k, degree g S (g i k) ≠ 1)

def rounds (n : ℕ) : ℕ := 4 * (Nat.clog 2 n + 1)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {n : ℕ} {g : Graph n}

theorem remain_subset (g : Graph n) (S : Finset (Candidate n)) : remain g S ⊆ S :=
  Finset.filter_subset _ _

private theorem peel (he : Expands g) (S : Finset (Candidate n)) (hs : S.card * 131072 ≤ n) :
    3 * (remain g S).card ≤ 2 * S.card := by
  let U := S.biUnion (fun i => Finset.univ.image (g i))
  have sum_deg (T : Finset (Candidate n)) (hT : T ⊆ S) :
      ∑ j ∈ U, degree g T j = 6 * T.card := by
    have h : Set.MapsTo (fun e : Link n => g e.1 e.2)
        (↑(T ×ˢ (Finset.univ : Finset (Fin 6)))) ↑U := by
      intro e h
      exact Finset.mem_biUnion.mpr ⟨e.1, hT (Finset.mem_product.mp h).1,
        Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, rfl⟩⟩
    simpa [degree, mul_comm] using (Finset.card_eq_sum_card_fiberwise h).symm
  have bound (j) (hj : j ∈ U) : 2 ≤ degree g S j + degree g (S \ remain g S) j := by
    obtain ⟨i, hi, hk⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hk
    have pos (T : Finset (Candidate n)) (hi : i ∈ T) : 0 < degree g T (g i k) :=
      Finset.card_pos.mpr ⟨(i, k), by simp [hi]⟩
    have := pos S hi
    by_cases h : degree g S (g i k) = 1
    · have ni : i ∉ remain g S := fun hr => (Finset.mem_filter.mp hr).2 k h
      have := pos _ (Finset.mem_sdiff.mpr ⟨hi, ni⟩)
      omega
    · omega
  have ht := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib, sum_deg _ (by rfl), sum_deg _ Finset.sdiff_subset] at ht
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at ht
  have hc := Finset.card_sdiff_add_card_eq_card (remain_subset g S)
  have hex : 4 * S.card ≤ U.card := he S hs
  omega

theorem cleared {n : ℕ} {g : Graph n} (hn : 0 < n) (he : Expands g)
    (S : Finset (Candidate n)) (hs : S.card * 131072 ≤ n) :
    (remain g)^[rounds n] S = ∅ := by
  have keep (T : Finset (Candidate n)) (hT : T.card * 131072 ≤ n) :
      (remain g T).card * 131072 ≤ n :=
    (Nat.mul_le_mul_right _ (Finset.card_le_card (remain_subset g T))).trans hT
  have aux (k : ℕ) (T : Finset (Candidate n)) (hT : T.card * 131072 ≤ n)
      (hsize : T.card < 2 ^ k) : (remain g)^[4 * k] T = ∅ := by
    induction k generalizing T with
    | zero => exact Finset.card_eq_zero.mp (by simpa using hsize)
    | succ k ih =>
      have h₁ := peel he T hT
      have h₂ := peel he _ (keep _ hT)
      have h₃ := peel he _ (keep _ (keep _ hT))
      have h₄ := peel he _ (keep _ (keep _ (keep _ hT)))
      have half : 2 * ((remain g)^[4] T).card ≤ T.card := by
        change 2 * (remain g (remain g (remain g (remain g T)))).card ≤ T.card
        omega
      rw [Nat.mul_succ, Function.iterate_add_apply]
      rw [pow_succ] at hsize
      exact ih _ (keep _ (keep _ (keep _ (keep _ hT)))) (by omega)
  apply aux _ S hs
  have hp := Nat.le_pow_clog (by decide : 1 < 2) n
  rw [pow_succ]
  omega

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {n : ℕ}

def active (x : Status n → Bool) : Finset (Candidate n) :=
  Finset.univ.filter (fun i => x (i, none))

def init (mask : Candidate n → Bool) : Status n → Bool
  | (i, none) => mask i
  | (_, some _) => false

def first (g : Graph n) (S : Finset (Candidate n)) (i : Candidate n) : Option (Fin 6) :=
  let ks := Finset.univ.filter (fun k => degree g S (g i k) = 1)
  if h : ks.Nonempty then some (ks.min' h) else none

def step (g : Graph n) (x : Status n → Bool) : Status n → Bool
  | (i, none) => x (i, none) && (first g (active x) i).isNone
  | (i, some k) => x (i, some k) || (x (i, none) && decide (first g (active x) i = some k))

def assign (g : Graph n) (mask : Candidate n → Bool) (i : Candidate n) (k : Fin 6) : Bool :=
  (step g)^[rounds n] (init mask) (i, some k)

variable {g : Graph n} {S : Finset (Candidate n)} {mask : Candidate n → Bool}
variable {x : Status n → Bool} {i j : Candidate n} {k l : Fin 6}

@[simp] theorem mem_active : i ∈ active x ↔ x (i, none) = true := by simp [active]

private theorem first_none : first g S i = none ↔ ∀ k, degree g S (g i k) ≠ 1 := by
  simp [first, Finset.filter_nonempty_iff]

private theorem first_unique (hi : i ∈ S) (hj : j ∈ S)
    (hk : first g S i = some k) (h : g i k = g j l) : i = j := by
  have hd : degree g S (g i k) = 1 := by
    unfold first at hk
    dsimp only at hk
    split at hk
    · rename_i has
      cases Option.some.inj hk
      exact (Finset.mem_filter.mp (Finset.min'_mem _ has)).2
    · cases hk
  unfold degree at hd
  have eq : (i, k) = (j, l) := Finset.card_le_one.mp hd.le _ (by simp [hi]) _ (by simp [hj, h])
  exact congrArg Prod.fst eq

private theorem after_active : i ∈ active (step g x) ↔ i ∈ active x ∧ first g (active x) i = none := by
  simp [mem_active, step]

private theorem after_select : step g x (i, some k) = true ↔
    x (i, some k) = true ∨ i ∈ active x ∧ first g (active x) i = some k := by
  simp [step]

private theorem active_iterate (r : ℕ) :
    active ((step g)^[r] x) = (remain g)^[r] (active x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', ← ih]
    ext i
    rw [after_active, first_none, remain, Finset.mem_filter]

private structure Valid (g : Graph n) (mask : Candidate n → Bool) (x : Status n → Bool) : Prop where
  cover : ∀ i, mask i = true ↔ i ∈ active x ∨ ∃ k, x (i, some k) = true
  unique : ∀ {i k l}, x (i, some k) = true → x (i, some l) = true → k = l
  separate : ∀ {i j k l}, x (i, some k) = true → x (j, some l) = true → g i k = g j l → i = j
  free : ∀ {i j k l}, x (i, some k) = true → j ∈ active x → g i k ≠ g j l

private theorem Valid.next (H : Valid g mask x) : Valid g mask (step g x) := by
  constructor
  · intro i
    rw [H.cover, after_active]
    simp only [after_select]
    cases first g (active x) i <;> aesop
  · intro i k l hk hl
    rcases after_select.mp hk with hk | ⟨hi, hk⟩ <;>
      rcases after_select.mp hl with hl | ⟨hi', hl⟩
    · exact H.unique hk hl
    · exact (H.free hk hi' rfl).elim
    · exact (H.free hl hi rfl).elim
    · exact Option.some.inj (hk.symm.trans hl)
  · intro i j k l hk hl heq
    rcases after_select.mp hk with hk | ⟨hi, hk⟩ <;>
      rcases after_select.mp hl with hl | ⟨hj, hl⟩
    · exact H.separate hk hl heq
    · exact (H.free hk hj heq).elim
    · exact (H.free hl hi heq.symm).elim
    · exact first_unique hi hj hk heq
  · intro i j k l hk hj heq
    obtain ⟨ha, he⟩ := after_active.mp hj
    rcases after_select.mp hk with hk | ⟨hi, hk⟩
    · exact H.free hk ha heq
    · rw [first_unique hi ha hk heq, he] at hk
      cases hk

private theorem valid_iterate (g : Graph n) (mask : Candidate n → Bool) (r : ℕ) :
    Valid g mask ((step g)^[r] (init mask)) := by
  induction r with
  | zero =>
    rw [Function.iterate_zero_apply]
    constructor <;> simp [init]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ih.next

theorem assign_iff (hn : 0 < n) (he : Expands g) (hs : (active (init mask)).card * 131072 ≤ n)
    (i : Candidate n) : (∃ k, assign g mask i k = true) ↔ mask i = true := by
  have h := (valid_iterate g mask (rounds n)).cover i
  rw [active_iterate, cleared hn he _ hs] at h
  simpa [assign] using h.symm

theorem assign_unique (hx : assign g mask i k = true) (hy : assign g mask i l = true) : k = l :=
  (valid_iterate g mask (rounds n)).unique hx hy

theorem assign_injective (hx : assign g mask i k = true) (hy : assign g mask j l = true)
    (h : g i k = g j l) : i = j :=
  (valid_iterate g mask (rounds n)).separate hx hy h

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

abbrev Bus (I J : Type) := I ⊕ (I × J)
abbrev Records (I J : Type) := Bus I J → Bool

variable {I K L J : Type} [Fintype I] [Fintype K] [Fintype L]

def marked (x : Records I J) : Finset I := Finset.univ.filter (fun i => x (.inl i))

@[simp] theorem mem_marked {x : Records I J} {i : I} :
    i ∈ marked x ↔ x (.inl i) = true := by simp [marked]

def Carries (x : Records I J) (y : Records K J) : Prop :=
  ∃ f : marked x ≃ marked y, ∀ (i : marked x) j, y (.inr (f i, j)) = x (.inr (i, j))

theorem Carries.card {x : Records I J} {y : Records K J} (h : Carries x y) :
    (marked y).card = (marked x).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr h.choose).symm

theorem Carries.trans {x : Records I J} {y : Records K J} {z : Records L J}
    (h : Carries x y) (g : Carries y z) : Carries x z :=
  ⟨h.choose.trans g.choose, fun i j => (g.choose_spec _ j).trans (h.choose_spec i j)⟩

variable {n : ℕ} (g : Graph n)

abbrev Traffic (n : ℕ) (J : Type) := Link n ⊕ (Candidate n × J)

def signal (x : Records (Candidate n) J) : Traffic n J → Bool :=
  Sum.elim (fun e => assign g (x ∘ Sum.inl) e.1 e.2) (x ∘ Sum.inr)

def into (i : Fin n) : Finset (Link n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e => g e.1 e.2 = i)

@[simp] theorem mem_into (e : Link n) (i : Fin n) : e ∈ into g i ↔ g e.1 e.2 = i := by
  simp [into]

def switch (x : Traffic n J → Bool) : Records (Fin n) J
  | .inl i => decide (∃ e ∈ into g i, x (.inl e) = true)
  | .inr (i, j) => decide (∃ e ∈ into g i, x (.inl e) = true ∧ x (.inr (e.1, j)) = true)

theorem depends_switch (h : ∀ i, degree g Finset.univ i ≤ 24) : Depends (switch (J := J) g) 48 := by
  classical
  let flags (i : Fin n) := (into g i).image (Sum.inl : Link n → Traffic n J)
  have hf (i) : (flags i).card ≤ 24 := Finset.card_image_le.trans (h i)
  rintro (i | ⟨i, j⟩)
  · refine ⟨flags i, (hf i).trans (by decide), fun x y he => ?_⟩
    simp only [switch, decide_eq_decide]
    apply exists_congr
    intro e
    exact and_congr_right fun hi => by rw [he _ (Finset.mem_image_of_mem _ hi)]
  · let data := (into g i).image (fun e => (Sum.inr (e.1, j) : Traffic n J))
    have hd : data.card ≤ 24 := Finset.card_image_le.trans (h i)
    refine ⟨flags i ∪ data, (Finset.card_union_le ..).trans (Nat.add_le_add (hf i) hd),
      fun x y he => ?_⟩
    simp only [switch, decide_eq_decide]
    apply exists_congr
    intro e
    refine and_congr_right fun hi => ?_
    rw [he _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),
      he _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))]

theorem switch_carries (hn : 0 < n) (he : Expands g) (x : Records (Candidate n) J)
    (hs : (marked x).card * 131072 ≤ n) : Carries x (switch g (signal g x)) := by
  let mask := x ∘ Sum.inl
  let y := switch g (signal g x)
  have cov (i : Candidate n) : (∃ k, assign g mask i k = true) ↔ i ∈ marked x :=
    (assign_iff hn he hs i).trans mem_marked.symm
  choose k hk using fun i : marked x => (cov i).mpr i.property
  have hit (i : Fin n) : i ∈ marked y ↔ ∃ e : Link n, g e.1 e.2 = i ∧ assign g mask e.1 e.2 = true := by
    simp [y, switch, signal, mask]
  let f (i : marked x) : marked y :=
    ⟨g i (k i), (hit _).mpr ⟨(i, k i), rfl, hk i⟩⟩
  have hi : Function.Injective f := fun i j h =>
    Subtype.ext (assign_injective (hk i) (hk j) (congrArg Subtype.val h))
  have hg : Function.Surjective f := by
    intro j
    obtain ⟨⟨i, r⟩, hj, hr⟩ := (hit _).mp j.property
    let a : marked x := ⟨i, (cov _).mp ⟨r, hr⟩⟩
    exact ⟨a, Subtype.ext (by change g i (k a) = j; rw [assign_unique (hk a) hr]; exact hj)⟩
  refine ⟨Equiv.ofBijective f ⟨hi, hg⟩, fun i j => ?_⟩
  change y (.inr (g i (k i), j)) = _
  apply Bool.eq_iff_iff.mpr
  simp only [y, switch, signal, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, decide_eq_true_eq,
    mem_into]
  constructor
  · rintro ⟨e, hh, hr, hv⟩
    rwa [assign_injective hr (hk i) hh] at hv
  · exact fun hv => ⟨(i, k i), rfl, hk i, hv⟩

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {I J K : Type}

def payload (x : Records I J) (i : I) (j : J) : Bool := x (.inr (i, j))

def flip [DecidableEq J] (o : J) (x : J → Bool) (j : J) : Bool :=
  if j = o then !(x j) else x j

theorem flip_involutive [DecidableEq J] (o : J) : Function.Involutive (flip o) := by
  intro x
  funext j
  by_cases h : j = o <;> simp [flip, h]

variable [Fintype I] [Fintype K]

def Unambiguous (x : Records I J) : Prop := Set.InjOn (payload x) (marked x)

def Closed [DecidableEq J] (o : J) (x : Records I J) : Prop :=
  ∀ i ∈ marked x, ∃ j ∈ marked x, payload x j = flip o (payload x i)

namespace Carries

variable {x : Records I J} {y : Records K J}

theorem symm (h : Carries x y) : Carries y x := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun i j => by simpa using (he (e.symm i) j).symm⟩

theorem unambiguous (h : Carries x y) (hx : Unambiguous x) : Unambiguous y := by
  obtain ⟨e, he⟩ := h.symm
  intro i hi j hj eq
  let a : marked y := ⟨i, hi⟩
  let b : marked y := ⟨j, hj⟩
  have hd : payload x (e a) = payload x (e b) :=
    (funext (he a)).trans (eq.trans (funext (he b)).symm)
  have heq : e a = e b := Subtype.ext (hx (e a).property (e b).property hd)
  exact congrArg Subtype.val (e.injective heq)

private theorem closed [DecidableEq J] {o : J} (h : Carries x y) (hx : Closed o x) : Closed o y := by
  obtain ⟨e, he⟩ := h
  intro i hi
  let a := e.symm ⟨i, hi⟩
  obtain ⟨j, hj, hj'⟩ := hx _ a.property
  have ha : payload y i = payload x a := by
    funext k
    simpa [a, payload] using he a k
  exact ⟨e ⟨j, hj⟩, (e ⟨j, hj⟩).property, (funext (he ⟨j, hj⟩)).trans (ha ▸ hj')⟩

theorem closed_iff [DecidableEq J] {o : J} (h : Carries x y) : Closed o y ↔ Closed o x :=
  ⟨h.symm.closed, h.closed⟩

end Carries
end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install
open Tagged

variable {F : Type} [Field F] {a : Wire} {w : ℕ}

private theorem erase (z : Val (tree w (row w a))) :
    flatten w (payloads w z) = (flatten w z).map Prod.snd := flatten_mapRows _ _ _

private theorem recover (x : Val (tree w a)) (hx : (flatten w x).Nodup) :
    ∃ f : Val a → Val (row w a), (∀ y, (f y).2 = y) ∧
      ∀ z, (flatten w z).Perm (flatten w (label w x)) → mapRows f w (payloads w z) = z := by
  classical
  let L := flatten w (label w x)
  have hd : (L.map Prod.snd).Nodup := by rw [← erase, label_payloads]; exact hx
  have hi := (List.nodup_map_iff_inj_on (label_nodup w x)).mp hd
  have exists_idx (y : Val a) : ∃ i, ∀ j, (j, y) ∈ L → i = j := by
    by_cases h : ∃ j, (j, y) ∈ L
    · obtain ⟨i, h⟩ := h
      exact ⟨i, fun j h' => congrArg Prod.fst (hi _ h _ h' rfl)⟩
    · exact ⟨Lookup.zero w, fun j hj => (h ⟨j, hj⟩).elim⟩
  choose idx hidx using exists_idx
  refine ⟨fun y => (idx y, y), fun _ => rfl, fun z hp => flatten_inj w ?_⟩
  rw [flatten_mapRows, erase, List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro r hr
  change (idx r.2, r.2) = r
  rw [hidx r.2 r.1 (hp.subset hr)]

private theorem untag (x y : Val (tree w a)) (hx : (flatten w x).Nodup) :
    (∑ z : Val (tree w (row w a)), tag F w a (x, z) () *
      if payloads w z = y then 1 else 0) = permuted F w x y := by
  classical
  obtain ⟨f, hi, hf⟩ := recover x hx
  let Z := mapRows f w y
  have hy : payloads w Z = y := by
    apply flatten_inj w
    simp [erase, Z, flatten_mapRows, List.map_map, Function.comp_def, hi]
  have hl : mapRows f w x = label w x := by
    simpa only [label_payloads] using hf (label w x) (.refl _)
  have hp : (flatten w Z).Perm (flatten w (label w x)) ↔ (flatten w y).Perm (flatten w x) := by
    rw [← hl, show Z = mapRows f w y from rfl, flatten_mapRows, flatten_mapRows]
    exact List.map_perm_map_iff (Function.LeftInverse.injective hi)
  rw [Finset.sum_eq_single Z]
  · simp only [hy, ite_true, mul_one, tag, permuted, hp]
  · intro z _ hz
    by_cases h : (flatten w z).Perm (flatten w (label w x))
    · have : payloads w z ≠ y := fun h' => hz ((hf z h).symm.trans (congrArg (mapRows f w) h'))
      simp [this]
    · simp [tag, permuted, h]
  · simp

theorem blind {w u m : ℕ} (ht : Radix.Tag F w u m) :
    ∃ (k : Val (tree w (word u)) → Val (tree w (word u)) → F) (v : ℕ),
      Net F (tree w (word u)) (tree w (word u)) k v ∧ v ≤ m + 10 * 2 ^ w * (u + w + 1) ∧
      ∀ x y, (flatten w x).Nodup → k x y = Tagged.permuted F w x y := by
  let a := word u
  have h := Net.curry (k := fun x z => tag F w a (x, z) ()) ht
  obtain ⟨v, hv, strip⟩ := mapRows_net (DNet.snd F (word w) a) w
  refine ⟨_, _, h.comp strip, ?_, untag⟩
  simp only [wd_tree, wd_word, wd, a] at hv ⊢
  ring_nf at hv ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {F J : Type} [Field F] [DecidableEq J] {w u N : ℕ}

private abbrev Key (N : ℕ) (J : Type) := Fin N ⊕ (J → Bool)

private def key (o : J) (x : Records (Fin N) J) (b : Bool) (i : Fin N) : Key N J :=
  if i ∈ marked x then .inr (if b then flip o (payload x i) else payload x i) else .inl i

private theorem key_injective (o : J) (x : Records (Fin N) J) (hx : Unambiguous x) :
    Function.Injective (key o x true) := by
  intro i j he
  unfold key at he
  by_cases hi : i ∈ marked x <;> by_cases hj : j ∈ marked x
  · simp only [hi, hj, ite_true, Sum.inr.injEq] at he
    exact hx hi hj ((flip_involutive o).injective he)
  · simp [hi, hj] at he
  · simp [hi, hj] at he
  · simpa only [hi, hj, ite_false, Sum.inl.injEq] using he

private theorem key_perm (o : J) (x : Records (Fin N) J) (hx : Unambiguous x) :
    (List.ofFn (key o x false)).Perm (List.ofFn (key o x true)) ↔ Closed o x := by
  classical
  constructor
  · intro h i hi
    have := h.symm.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp this
    by_cases he : j ∈ marked x
    · exact ⟨j, he, by simpa [key, hi, he] using hj⟩
    · simp [key, hi, he] at hj
  · intro h
    have hsub : List.ofFn (key o x true) ⊆ List.ofFn (key o x false) := by
      intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      by_cases hi : i ∈ marked x
      · obtain ⟨j, hj, he⟩ := h i hi
        exact List.mem_ofFn.mpr ⟨j, by simp [key, hi, hj, he]⟩
      · exact List.mem_ofFn.mpr ⟨i, by simp [key, hi]⟩
    have hn := List.nodup_ofFn.mpr (key_injective o x hx)
    exact ((hn.subperm hsub).perm_of_length_le (by simp)).symm

variable [Fintype J]

private abbrev Pos (J : Type) [Fintype J] (w u : ℕ) :=
  Unit ⊕ Fin w ⊕ J ⊕ Fin (u - (1 + w + Fintype.card J))

private def code (e : Fin (2 ^ w) ≃ (Fin w → Bool)) : Key (2 ^ w) J → Pos J w u → Bool
  | .inl i, .inr (.inl j) => e i j
  | .inr _, .inl _ => true
  | .inr d, .inr (.inr (.inl j)) => d j
  | _, _ => false

omit [DecidableEq J] in
private theorem code_injective (e : Fin (2 ^ w) ≃ (Fin w → Bool)) :
    Function.Injective (code (J := J) (u := u) e) := by
  rintro (i | x) (j | y) h
  · exact congrArg Sum.inl (e.injective (funext fun k => congrFun h (.inr (.inl k))))
  · exact (Bool.false_ne_true (congrFun h (.inl ()))).elim
  · exact (Bool.false_ne_true (congrFun h (.inl ())).symm).elim
  · exact congrArg Sum.inr (funext fun k => congrFun h (.inr (.inr (.inl k))))

private theorem code_depends (o : J) (e : Fin (2 ^ w) ≃ (Fin w → Bool))
    (b : Bool) (i : Fin (2 ^ w)) (j : Pos J w u) :
    ∃ S : Finset (Bus (Fin (2 ^ w)) J), S.card ≤ 2 ∧ ∀ x y, (∀ k ∈ S, x k = y k) →
      code e (key o x b i) j = code e (key o y b i) j := by
  let p : J := match j with
    | .inr (.inr (.inl t)) => t
    | _ => o
  refine ⟨{.inl i, .inr (i, p)}, by simp, fun x y h => ?_⟩
  have hi := h (.inl i) (by simp)
  have hj := h (.inr (i, p)) (by simp)
  simp only [key, mem_marked, hi]
  by_cases hm : y (.inl i) = true
  · simp only [hm, ite_true]
    rcases j with _ | _ | p' | _
    · rfl
    · rfl
    · change payload x i p' = payload y i p' at hj
      cases b <;> simp [code, flip, hj]
    · rfl
  · simp [hm]

theorem uncurry {a : Wire} {k : Val a → Val a → F} {v : ℕ}
    (h : Net F a a k v) : Net F (.pair a a) .unit (fun x _ => k x.1 x.2) (v + wd a) := by
  have both := (h.par (Tagged.cap a)).pre (.assoc a a a)
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
    (both.post (.swap _ _)).trace

open Classical in

theorem check_turns {F J : Type} [Field F] [Fintype J] [DecidableEq J] {w u m : ℕ}
    (o : J) (hu : 1 + w + Fintype.card J ≤ u) (ht : Radix.Tag F w u m) :
    ∃ g : Records (Fin (2 ^ w)) J → F, Weight F g (m + 1000 * 2 ^ w * u) ∧
      ∀ x, Unambiguous x → g x = if Closed o x then 1 else 0 := by
  let e : Fin (2 ^ w) ≃ (Fin w → Bool) := Fintype.equivOfCardEq (by simp)
  let a := word u
  let t := tree w a
  let p : slots (word u) ≃ Pos J w u := Fintype.equivOfCardEq (by simp [Pos]; omega)
  let encode (z : Key (2 ^ w) J) := (bits a).symm (code e z ∘ p)
  have enc : Function.Injective encode := by
    intro x y hh
    apply code_injective (u := u) e
    funext j
    obtain ⟨i, rfl⟩ := p.surjective j
    exact congrFun ((bits a).symm.injective hh) i
  obtain ⟨L, hL⟩ := Layout.exists_tree a w
  let get (x : Records (Fin (2 ^ w)) J) (b : Bool) (j : slots t) :=
    code e (key o x b (L.positions.symm j).1) (p (L.positions.symm j).2)
  let prep (x : Records (Fin (2 ^ w)) J) : slots (.pair t t) → Bool :=
    Sum.elim (get x true) (get x false)
  have hp : Depends prep 2 := by
    rintro (j | j)
    · exact code_depends o e true _ _
    · exact code_depends o e false _ _
  let rows (x : Records (Fin (2 ^ w)) J) (b : Bool) := (bits t).symm (get x b)
  have hr (x) (b) : flatten w (rows x b) = (List.ofFn (key o x b)).map encode := by
    rw [← hL, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [Layout.read, rows, get, encode, Function.comp_def, t]
  obtain ⟨k, v, hk, hv, check⟩ := blind ht
  let test (x : slots (.pair t t) → Bool) :=
    k ((bits (.pair t t)).symm x).1 ((bits (.pair t t)).symm x).2
  have test_net : Weight F test (v + wd t) := by
    apply Weight.of_layout (a := .pair t t) (Equiv.refl _)
    refine ⟨_, le_rfl, ?_⟩
    simpa [test, Function.comp_def] using uncurry hk
  refine ⟨test ∘ prep, ((hp.bnet F).weight test_net).mono ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots,
      t, a, wd_word, wd_tree, localCost]
    have := Nat.mul_le_mul_left (2 ^ w) hu
    ring_nf at this hv ⊢
    omega
  · change k (rows x true) (rows x false) = _
    have hn : (flatten w (rows x true)).Nodup := by
      rw [hr]
      exact (List.nodup_ofFn.mpr (key_injective o x hx)).map enc
    simp only [check _ _ hn, Tagged.permuted, hr,
      List.map_perm_map_iff enc, key_perm o x hx]

end OAI.LinearAlgebra.MatrixExponent.Install
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Install.Weight

open Classical

variable {K R I : Type} [Field K] [Fintype R] [Fintype I] {m : ℕ}

def switchCost (r : ℕ) : ℕ := r + 1 + 2 ^ r * (14 * (r + 1) + localCost (r + 1) + 8 * 2 ^ r + 1)

private theorem activated (f : (I → Bool) → K) (hf : Weight K f m) (r : R → Bool) :
    Weight K (fun x : R ⊕ I → Bool => if x ∘ Sum.inl = r then f (x ∘ Sum.inr) else 1)
      (9 * Fintype.card (R ⊕ I) + localCost (Fintype.card R + 1) * Fintype.card I +
        8 * 2 ^ Fintype.card R + m) := by
  by_cases hz : ∀ x, f x = 0
  · simp only [hz]
    apply ((dense K R (fun y => if y = r then 0 else 1)).pull (Sum.inl : R → R ⊕ I)).mono
    rw [Fintype.card_sum]
    omega
  obtain ⟨x₀, h₀⟩ := not_forall.mp hz
  let g (x : R ⊕ I → Bool) := if x ∘ Sum.inl = r then x ∘ Sum.inr else x₀
  have hg : Depends g (Fintype.card R + 1) := by
    intro i
    let S := Finset.univ.image (Sum.inl : R → R ⊕ I)
    refine ⟨insert (.inr i) S, (Finset.card_insert_le ..).trans ?_, fun x y he => ?_⟩
    · exact Nat.add_le_add_right Finset.card_image_le 1
    · have h : x ∘ Sum.inl = y ∘ Sum.inl := funext fun j =>
        he _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      simp only [g, ite_apply, h, Function.comp_apply, he _ (Finset.mem_insert_self ..)]
  let k (y : R → Bool) := if y = r then 1 else (f x₀)⁻¹
  have hk := (dense K R k).pull (Sum.inl : R → R ⊕ I)
  have he (x : R ⊕ I → Bool) : (f ∘ g) x * k (x ∘ Sum.inl) =
      if x ∘ Sum.inl = r then f (x ∘ Sum.inr) else 1 := by
    by_cases h : x ∘ Sum.inl = r <;> simp [g, k, h, h₀]
  have hp := ((hg.bnet K).weight hf).mul hk
  simp only [he] at hp
  apply hp.mono
  rw [Fintype.card_sum]
  omega

theorem switch (f : (R → Bool) → (I → Bool) → K) (hf : ∀ r, Weight K (f r) m) :
    Weight K (fun x : R ⊕ I → Bool => f (x ∘ Sum.inl) (x ∘ Sum.inr))
      (switchCost (Fintype.card R) * (Fintype.card I + m + 1)) := by
  have h := finite_product _ (fun r => activated (f r) (hf r) r)
  simp only [Finset.prod_ite_eq, Finset.mem_univ, ite_true] at h
  apply h.mono
  simp only [switchCost, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Install.Weight
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Messages

abbrev row (H w : ℕ) := word (H + w + 2)

def identifier (H : ℕ) : (w : ℕ) → Val (word (H + w)) → Val (word H)
  | 0, x => x
  | w + 1, x => identifier H w x.2

def header (H w : ℕ) (x : Val (row H w)) : Val (word (H + 2)) :=
  (x.1, x.2.1, identifier H w x.2.2)

def reverse (H w : ℕ) (x : Val (row H w)) : Val (row H w) :=
  (x.1, if x.1 then !x.2.1 else x.2.1, x.2.2)

def valid (j H w : ℕ) (x : Val (tree j (row H w))) : Prop :=
  ((flatten j x).map (header H w)).Nodup ∧ ((flatten j x).map (reverse H w)).Perm (flatten j x)

theorem reverse_involutive (H w : ℕ) : Function.Involutive (reverse H w) := by
  rintro ⟨_ | _, b, y⟩ <;> simp [reverse]

theorem valid_iff (j H w : ℕ) (x : Val (tree j (row H w))) :
    valid j H w x ↔ ((flatten j x).map (header H w)).Nodup ∧
      ∀ r ∈ flatten j x, r.1 = true → reverse H w r ∈ flatten j x := by
  constructor
  · exact fun h => ⟨h.1, fun _ hr _ => h.2.subset (List.mem_map_of_mem hr)⟩
  · rintro ⟨hn, hm⟩
    refine ⟨hn, ?_⟩
    have hd := (hn.of_map (header H w)).map (reverse_involutive H w).injective
    apply (hd.subperm ?_).perm_of_length_le (by simp)
    rintro _ h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    cases ha : r.1
    · have he : reverse H w r = r := by
        unfold reverse
        rw [ite_eq_right (by simp [ha])]
      rw [he]
      exact hr
    · exact hm r hr ha

variable (F : Type) [Field F]

private theorem id_net (H w : ℕ) :
    DNet F (word (H + w)) (word H) (identifier H w) (H + w) := by
  induction w with
  | zero => exact (DNet.id F (word H)).mono (by simp)
  | succ w ih =>
    have t := ((DNet.discard F .bit).par ih).post ((Rewire.swap _ _).comp (.unit _))
    exact t.mono (by simp [wd]; omega)

private theorem header_net (H w : ℕ) :
    DNet F (row H w) (word (H + 2)) (header H w) (H + w + 2) := by
  have bit := DNet.id F .bit
  exact (bit.par (bit.par (id_net F H w))).mono (by simp [wd]; omega)

theorem reverse_net (H w : ℕ) : DNet F (row H w) (row H w) (reverse H w) (H + w + 6) := by
  have gate := DNet.table F (.pair .bit .bit) .bit
    (fun x => if x.1 then !x.2 else x.2) (by decide)
  have t := ((DNet.fst F .bit .bit).pair gate).par (DNet.id F (word (H + w)))
  exact ((t.pre (.assoc' _ _ _)).post (.assoc _ _ _)).mono (by simp [wd]; omega)

open Classical in
theorem net {F : Type} [Field F] {j H w m : ℕ} (ht : Radix.Tag F j (H + w + 2) m) :
    ∃ v ≤ m + 10000 * 2 ^ j * (w + (1 + H) * (j + 1) ^ 2),
      Net F (tree j (word (H + w + 2))) .unit (fun x _ => if valid j H w x then 1 else 0) v := by
  let t := tree j (row H w)
  have heads := (Tagged.mapRows_net (header_net F H w) j).comp (nodup_net F j (H + 2))
  have pair := (DNet.id F t).pair (Tagged.mapRows_net (reverse_net F H w) j)
  obtain ⟨r, hr, prep⟩ := pair.pair heads
  obtain ⟨k, v, hk, hv, hcheck⟩ := Install.blind ht
  have pin := Net.table (F := F) .bit .unit (fun b _ => if b then 1 else 0) (by decide)
  have h := prep.comp (((Install.uncurry hk).par pin).post (.unit' _))
  refine ⟨r + (v + wd t + 1), ?_, ?_⟩
  · have := Nat.two_pow_pos j
    simp only [t, row, wd_tree] at hr ⊢
    rw [wd_word] at hr ⊢
    ring_nf at hr hv ⊢
    omega
  · convert h using 1
    funext x _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      decide_eq_true_eq, Tagged.flatten_mapRows]
    by_cases hn : ((flatten j x).map (header H w)).Nodup
    · rw [hcheck _ _ (hn.of_map _)]
      simp [valid, Tagged.permuted, Tagged.flatten_mapRows, hn]
    · simp [valid, hn]

end OAI.LinearAlgebra.MatrixExponent.Transcript.Messages
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Messages

def appendWord (H : ℕ) : (w : ℕ) → Val (word w) → Val (word H) → Val (word (H + w))
  | 0, _, a => a
  | w + 1, x, a => (x.1, appendWord H w x.2 a)

def assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) : Val (row H w) :=
  (a.1, a.2.1, appendWord H w v a.2.2)

def opposite {H : ℕ} (a : Val (word (H + 2))) : Val (word (H + 2)) :=
  (a.1, if a.1 then !a.2.1 else a.2.1, a.2.2)

theorem header_assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) :
    header H w (assemble a v) = a := by
  suffices identifier H w (appendWord H w v a.2.2) = a.2.2 by
    exact Prod.ext rfl (Prod.ext rfl this)
  induction w with
  | zero => rfl
  | succ w ih => exact ih v.2

theorem reverse_assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) :
    reverse H w (assemble a v) = assemble (opposite a) v := rfl

theorem assemble_injective {H w : ℕ} (a : Val (word (H + 2))) :
    Function.Injective (assemble (w := w) a) := by
  suffices Function.Injective (fun x => appendWord H w x a.2.2) from
    fun _ _ h => this (congrArg (fun k => k.2.2) h)
  induction w with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ w ih =>
    intro x y h
    change (x.1, appendWord H w x.2 a.2.2) = (y.1, appendWord H w y.2 a.2.2) at h
    exact Prod.ext (Prod.mk.inj h).1 (ih (Prod.mk.inj h).2)

structure Delivery (j H : ℕ) where
  head : Fin (2 ^ j) → Val (word (H + 2))
  unique : Function.Injective head
  peer : Fin (2 ^ j) → Fin (2 ^ j)
  pairs : ∀ i, (head i).1 = true → head (peer i) = opposite (head i)

namespace Delivery
variable {j H w : ℕ} (p : Delivery j H)

theorem valid_iff {m : Val (tree j (row H w))} (v : Fin (2 ^ j) → Val (word w))
    (hm : flatten j m = List.ofFn (fun i => assemble (p.head i) (v i))) :
    valid j H w m ↔ ∀ i, (p.head i).1 = true → v (p.peer i) = v i := by
  rw [Messages.valid_iff, hm, List.map_ofFn]
  have hu : (List.ofFn (header H w ∘ fun i => assemble (p.head i) (v i))).Nodup := by
    rw [show (header H w ∘ fun i => assemble (p.head i) (v i)) = p.head from
      funext fun i => header_assemble _ _]
    exact List.nodup_ofFn.mpr p.unique
  refine ⟨?_, fun h => ⟨hu, ?_⟩⟩
  · intro h i hi
    have he := h.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) hi
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
    rw [reverse_assemble, ← p.pairs _ hi] at hk
    have h' := congrArg (header H w) hk
    simp only [header_assemble] at h'
    have := p.unique h'
    subst k
    exact assemble_injective _ hk
  · intro r hr hi
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact List.mem_ofFn.mpr ⟨p.peer i, by rw [p.pairs i hi, h i hi, reverse_assemble]⟩

variable {A : Type} (tap : Fin (2 ^ j) → slots (word w) → A)

def link (a b : A) : Prop :=
  ∃ i k, (p.head i).1 = true ∧ tap (p.peer i) k = a ∧ tap i k = b

theorem checks {m : Val (tree j (row H w))} (z : A → Bool)
    (hm : flatten j m = List.ofFn (fun i =>
      assemble (p.head i) ((bits (word w)).symm (z ∘ tap i)))) :
    valid j H w m ↔ ∀ a b, p.link tap a b → z a = z b := by
  rw [p.valid_iff _ hm]
  constructor
  · rintro h _ _ ⟨i, k, hi, rfl, rfl⟩
    exact congrFun ((bits (word w)).symm.injective (h i hi)) k
  · intro h i hi
    exact congrArg (bits (word w)).symm (funext fun k => h _ _ ⟨i, k, hi, rfl, rfl⟩)

end Delivery
end OAI.LinearAlgebra.MatrixExponent.Transcript.Messages
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open Finset Classical

variable {P V k : ℕ} {R : Type}

def readRecord (x : Fin P → R) : Fin (P + 1) → Option (Fin P × R) :=
  Fin.lastCases none (fun p => some (p, x p))

def name : Option (Fin P × R) → Fin (P + 1)
  | none => Fin.last P
  | some (p, _) => p.castSucc

@[simp] theorem name_read (x : Fin P → R) (p : Fin (P + 1)) : name (readRecord x p) = p := by
  induction p using Fin.lastCases <;> simp [name, readRecord]

abbrev Records (P V k : ℕ) (R : Type) := Slot P V k → Option (Fin P × R)

def Encodes (c : Fin P → R → ℕ) (x : Fin P → R) (y : Records P V k R) : Prop :=
  (∀ j : Fin (k + 1), OrderedSeats (bucket (fun p => c p (x p)) j.val)
    (fun s => name (y ⟨j, s⟩))) ∧
  ∀ s, y s = readRecord x (name (y s))

theorem unique_encoding (c : Fin P → R → ℕ) (x : Fin P → R)
    (hp : ∀ i, 0 < c i (x i)) (hs : ∑ i, c i (x i) ≤ V) :
    ∃! y : Records P V k R, Encodes c x y := by
  have h (j : Fin (k + 1)) := unique_seats _ (bucket_capacity hp hs j)
  let y : Records P V k R := fun s => readRecord x ((h s.1).choose s.2)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro j; simpa only [y, name_read] using (h j).choose_spec.1
  · intro s; simp only [y, name_read]
  · intro z hz
    funext ⟨j, t⟩
    rw [hz.2]
    have he := (h j).choose_spec.2 _ (hz.1 j)
    exact congrArg (readRecord x) (congrFun he t)

theorem Encodes.covers {c : Fin P → R → ℕ} {x : Fin P → R} {y : Records P V k R}
    (h : Encodes c x y) (hc : ∀ i, c i (x i) ≤ 2 ^ k) (p : Fin P) :
    ∃ s : Slot P V k, y s = some (p, x p) := by
  have hp : Nat.clog 2 (c p (x p)) ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr (hc p)
  let j : Fin (k + 1) := ⟨_, Nat.lt_succ_of_le hp⟩
  obtain ⟨i, hi⟩ := ((h.1 j).2.1 p).mpr (by simp [bucket, j])
  refine ⟨⟨j, i⟩, ?_⟩
  change name (y ⟨j, i⟩) = p.castSucc at hi
  rw [h.2, hi]; simp [readRecord]

theorem Encodes.unique {c : Fin P → R → ℕ} {x z : Fin P → R} {y : Records P V k R}
    (h : Encodes c x y) (hc : ∀ i, c i (x i) ≤ 2 ^ k) (hz : Encodes c z y) : x = z := by
  funext p
  obtain ⟨s, he⟩ := h.covers hc p
  have ht := hz.2 s
  simpa [he, name, readRecord] using ht

theorem encode_sum {F : Type} [AddCommMonoid F] [Fintype R]
    (c : Fin P → R → ℕ) (good : (Fin P → R) → Prop) (f : (Fin P → R) → F)
    (g : Records P V k R → F)
    (bounds : ∀ x, good x → (∀ i, 0 < c i (x i) ∧ c i (x i) ≤ 2 ^ k) ∧ ∑ i, c i (x i) ≤ V)
    (match_value : ∀ x y, good x → Encodes c x y → g y = f x)
    (reject : ∀ y, (¬∃ x, good x ∧ Encodes c x y) → g y = 0) :
    ∑ y, g y = ∑ x, if good x then f x else 0 := by
  have row (y : Records P V k R) :
      g y = ∑ x, if good x ∧ Encodes c x y then f x else 0 := by
    by_cases h : ∃ x, good x ∧ Encodes c x y
    · obtain ⟨x, hx, he⟩ := h
      have hu (z) : good z ∧ Encodes c z y ↔ z = x :=
        ⟨fun hz => (he.unique (fun i => ((bounds x hx).1 i).2) hz.2).symm,
          fun ez => ez.symm ▸ And.intro hx he⟩
      simp only [hu, sum_ite_eq', mem_univ, ite_true]
      exact match_value x y hx he
    · rw [reject y h]
      simp only [not_exists] at h
      simp only [h, ite_false, sum_const_zero]
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : good x
  · obtain ⟨hp, hs⟩ := bounds x hx
    obtain ⟨y, hy, hu⟩ := unique_encoding (k := k) c x (fun i => (hp i).1) hs
    have hz (z) : Encodes c x z ↔ z = y := ⟨hu z, fun e => e.symm ▸ hy⟩
    simp only [hx, true_and, hz, sum_ite_eq', mem_univ, ite_true]
  · simp only [hx, false_and, ite_false, sum_const_zero]

end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript

structure Sheet (K : Type) (x y : Wire) (j H w : ℕ) where
  privateBits : Wire
  I : Type
  [finite : Fintype I]
  port : I → Wire
  data : ∀ i, Val (port i) → K
  read : ∀ i, slots (port i) → slots (.pair (.pair x y) privateBits)
  messages : slots (tree j (Messages.row H w)) → slots (.pair (.pair x y) privateBits)

instance proofInstance012_1 : ProjectionType (@Sheet.finite) := @Sheet.finite

noncomputable section
namespace Sheet
open Classical

variable {K : Type} [Field K] {a b : Wire} {j H w : ℕ} (S : Sheet K a b j H w)

def eval (x : Val a) (y : Val b) : K :=
  ∑ z : Val S.privateBits,
    if Messages.valid j H w (Install.project S.messages ((x, y), z))
    then ∏ i, S.data i (Install.project (S.read i) ((x, y), z)) else 0

def volume (cost : S.I → ℕ) :=
  wd a + wd b + wd S.privateBits + ∑ i, cost i

private def allPorts : Option S.I → Wire
  | none => tree j (Messages.row H w)
  | some i => S.port i

private def allData : (i : Option S.I) → Val (S.allPorts i) → K
  | none => fun x => if Messages.valid j H w x then 1 else 0
  | some i => S.data i

private def allReads : (i : Option S.I) → slots (S.allPorts i) → slots (.pair (.pair a b) S.privateBits)
  | none => S.messages
  | some i => S.read i

theorem build {F : Type} [Field F] [Algebra F K] {r m : ℕ} {L : Set (Table K)}
    (hr : 3 ≤ r) (tag : Radix.Tag F j (H + w + 2) m) (cost : S.I → ℕ)
    (localChecks : ∀ i, ∃ s ≤ cost i, Wide K r L (S.port i) .unit (fun x _ => S.data i x) s) :
    ∃ s ≤ 9 * S.volume cost + 36 * (m + 10000 * 2 ^ j * (w + (1 + H) * (j + 1) ^ 2)),
      Wide K r L a b S.eval s := by
  obtain ⟨n, hn, check⟩ := Messages.net tag
  let t : Option S.I → ℕ := fun i => i.elim (4 * n) cost
  have factors (i : Option S.I) :
      ∃ s ≤ t i, Wide K r L (S.allPorts i) .unit (fun x _ => S.allData i x) s := by
    cases i with
    | some i => exact localChecks i
    | none =>
      have hm := check.map (algebraMap F K)
      simp only [apply_ite (algebraMap F K), map_one, map_zero] at hm
      exact hm.includeWide hr
  obtain ⟨s, hs, hw⟩ := wide S.allPorts S.allData t S.allReads hr factors
  refine ⟨s, ?_, ?_⟩
  · rw [Fintype.sum_option] at hs
    dsimp [volume, t] at hs ⊢
    omega
  · have he : value S.allPorts S.allData S.allReads = S.eval := by
      funext x y
      unfold value eval
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.prod_option]
      simp only [allPorts, allData, allReads]
      split_ifs <;> simp_all only [ite_true, ite_false, one_mul, zero_mul]
    rwa [he] at hw

end Sheet
end
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Sheet
open Filter

private theorem widths (A h j H : ℕ) (hh : 1 ≤ h) (hj : j ≤ h ^ 2) (hH : H ≤ h ^ 2) :
    let w := h ^ (2 * A + 6)
    j ^ A ≤ H + w + 2 ∧ H + w + 2 ≤ 4 * w ∧ w + (1 + H) * (j + 1) ^ 2 ≤ 9 * w := by
  let w := h ^ (2 * A + 6)
  have hw : h ^ 6 ≤ w := pow_le_pow_right₀ hh (by omega)
  have h2 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have h6 : h ^ 2 ≤ h ^ 6 := pow_le_pow_right₀ hh (by decide)
  have hscale : j ^ A ≤ w := calc
    _ ≤ (h ^ 2) ^ A := Nat.pow_le_pow_left hj _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hh (by omega)
  have hheads : (1 + H) * (j + 1) ^ 2 ≤ 8 * w := calc
    _ ≤ (2 * h ^ 2) * (2 * h ^ 2) ^ 2 := by gcongr <;> omega
    _ = 8 * h ^ 6 := by ring
    _ ≤ 8 * w := Nat.mul_le_mul_left _ hw
  change j ^ A ≤ H + w + 2 ∧ H + w + 2 ≤ 4 * w ∧ w + (1 + H) * (j + 1) ^ 2 ≤ 9 * w
  omega

private theorem eventually_small {τ ζ : ℝ} (hz : 2 * ζ < τ) (q : ℕ) (C : ℝ) :
    ∀ᶠ h : ℕ in atTop, C * (h : ℝ) ^ (2 * ζ) * (Real.log h) ^ q ≤ (h : ℝ) ^ τ := by
  have he := (isLittleO_log_rpow_rpow_atTop (q : ℝ) (sub_pos.mpr hz)).const_mul_left C
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually he.eventuallyLE] with h hh hb
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hh'.le _)] at hb
  calc
    _ = C * (Real.log h) ^ q * (h : ℝ) ^ (2 * ζ) := by ring
    _ ≤ (h : ℝ) ^ (τ - 2 * ζ) * (h : ℝ) ^ (2 * ζ) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (by positivity)
    _ = _ := by rw [← Real.rpow_add hh', sub_add_cancel]

theorem realizes {F : Type} [Field F] (wide : Radix.WideTag F)
    {τ : ℝ} (hτ : 0 < τ) (c : ℕ) :
    ∃ A C₀ : ℕ, 1 < A ∧ ∀ q : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ (K : Type) [Field K] [Algebra F K] (x y : Wire) (P V j H r : ℕ) (L : Set (Table K))
      (S : Sheet K x y j H (h ^ A)) (cost : S.I → ℕ),
      1 ≤ j → j ≤ h ^ 2 → H ≤ h ^ 2 → 3 ≤ r →
      (∀ i, ∃ s ≤ cost i, Wide K r L (S.port i) .unit (fun t _ => S.data i t) s) →
      (S.volume cost + 2 ^ j * h ^ A : ℕ) ≤ (Real.log h) ^ q * (V + (P : ℝ) * h ^ (A + c)) →
      ∃ s, Wide K r L x y S.eval s ∧ (s : ℝ) ≤ (h : ℝ) ^ τ * V + P * (h : ℝ) ^ C₀ := by
  let ζ := min τ 1 / 4
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz' : 2 * ζ < min τ 1 := by unfold ζ; linarith [lt_min hτ (by norm_num : (0 : ℝ) < 1)]
  obtain ⟨B, _, C, ht⟩ := wide ζ hz
  have hc : 0 ≤ C := by
    obtain ⟨m, _, hb⟩ := ht 1 1 le_rfl (by simp)
    norm_num at hb
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let A := 2 * B + 6
  let D := 9 + 36 * (4 * C + 90000)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨A, A + c + 1, by unfold A; omega, fun q => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_small hz' q D]
    with h hh hsmall K _ _ x y P V j H r L S cost hj hj' hH hr localChecks hvol
  let w := h ^ A
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  obtain ⟨hwidth, hdata, hheads⟩ := widths B h j H hh hj' hH
  obtain ⟨m, hm, hcost⟩ := ht j (H + w + 2) hj hwidth
  obtain ⟨s, hs, hsnet⟩ := S.build hr hm cost localChecks
  refine ⟨s, hsnet, ?_⟩
  let t := (h : ℝ) ^ (2 * ζ)
  have ht' : 1 ≤ t := Real.one_le_rpow hh' (by positivity)
  have hjz : (j : ℝ) ^ ζ ≤ t := calc
    _ ≤ ((h : ℝ) ^ 2 : ℝ) ^ ζ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj') hz.le
    _ = _ := by unfold t; rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  let U : ℝ := 2 ^ j * w
  have hU : 0 ≤ U := by unfold U; positivity
  have hcm : (m : ℝ) ≤ 4 * C * U * t := calc
    _ ≤ C * (2 : ℝ) ^ j * (H + w + 2 : ℕ) * (j : ℝ) ^ ζ := hcost
    _ ≤ C * (2 : ℝ) ^ j * (4 * (w : ℝ)) * t := by gcongr; exact_mod_cast hdata
    _ = _ := by unfold U; ring
  have hcs : s ≤ 9 * S.volume cost + 36 * (m + 90000 * (2 ^ j * w)) := by
    refine hs.trans ?_
    rw [show 90000 * (2 ^ j * w) = 10000 * 2 ^ j * (9 * w) by ring]
    gcongr
  have hnet : (s : ℝ) ≤ 9 * (S.volume cost : ℝ) + 36 * ((m : ℝ) + 90000 * U) := by
    unfold U; exact_mod_cast hcs
  have hst : (s : ℝ) ≤ D * t * ((S.volume cost : ℝ) + U) := by
    have h1 : 9 ≤ D * t := by unfold D; nlinarith
    have h2 : 36 * (4 * C * t + 90000) ≤ D * t := by unfold D; nlinarith
    nlinarith only [hnet, hcm, mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (S.volume cost)),
      mul_le_mul_of_nonneg_right h2 hU]
  calc
    _ ≤ D * t * ((S.volume cost : ℝ) + U) := hst
    _ ≤ D * t * ((Real.log h) ^ q * (V + (P : ℝ) * h ^ (A + c))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [U, w, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hvol
    _ ≤ (h : ℝ) ^ (min τ 1) * (V + (P : ℝ) * h ^ (A + c)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ _ := by
      rw [mul_add, pow_succ, mul_comm ((h : ℝ) ^ (min τ 1)) ((P : ℝ) * _), mul_assoc]
      have h₁ := Real.rpow_le_rpow_of_exponent_le hh' (min_le_left τ 1)
      have h₂ := Real.rpow_le_rpow_of_exponent_le hh' (min_le_right τ 1)
      rw [Real.rpow_one] at h₂
      gcongr

end OAI.LinearAlgebra.MatrixExponent.Transcript.Sheet
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Set

def Semiconvex (g : ℝ → ℝ) (C : ℝ) : Prop :=
  ConvexOn ℝ (Ici 0) (fun t => g t + C * t ^ 2)

variable {g : ℝ → ℝ} {C a t r : ℝ}

private theorem Semiconvex.slope (h : Semiconvex g C) (ha : 0 < a) (ht : a ≤ t) :
    (g a + C * a ^ 2 - g 0) / a ≤ (g t + C * t ^ 2 - g 0) / t := by
  simpa using h.secant_mono (show (0 : ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) ha.le (ha.trans_le ht).le
    ha.ne' (ha.trans_le ht).ne' ht

theorem Semiconvex.shift (h : Semiconvex g C) (ha : 0 < a) (ht : 0 < t) :
    g a - g 0 - 2 * C * a * t ≤ g (t + a) - g t := by
  have h₁ := (div_le_iff₀ ha).mp (h.slope ha (le_add_of_nonneg_left ht.le))
  have h₂ := (div_le_iff₀ ht).mp (h.slope ht (le_add_of_nonneg_right ha.le))
  have he := div_mul_cancel₀ (g (t + a) + C * (t + a) ^ 2 - g 0) (add_pos ht ha).ne'
  linarith only [h₁, h₂, he]

theorem Semiconvex.envelope (h : Semiconvex g C) (hC : 0 ≤ C)
    (hn : ∀ t, 0 ≤ t → 0 ≤ g t) (hr : 0 < r) :
    ∃ S : ℝ, 0 ≤ S ∧
      (∀ t, 0 < t → t ≤ 2 * r → g t - g 0 ≤ t * S) ∧
      (∀ t, 2 * r ≤ t → t * (S - g 0 / (2 * r)) - C * t ^ 2 ≤ g t) := by
  let S := (g (2 * r) + C * (2 * r) ^ 2) / (2 * r)
  have hz := hn 0 le_rfl
  have hr' : 0 < 2 * r := by positivity
  have he : (g (2 * r) + C * (2 * r) ^ 2 - g 0) / (2 * r) = S - g 0 / (2 * r) := sub_div _ _ _
  refine ⟨S, div_nonneg (add_nonneg (hn _ hr'.le) (by positivity)) hr'.le, ?_, ?_⟩
  · intro t ht ht'
    have hh := (div_le_iff₀ ht).mp (h.slope ht ht')
    rw [he] at hh
    have hz' : 0 ≤ g 0 / (2 * r) * t := by positivity
    have hCt : 0 ≤ C * t ^ 2 := by positivity
    linarith
  · intro t ht
    have hh := (le_div_iff₀ (hr'.trans_le ht)).mp (h.slope hr' ht)
    rw [he] at hh
    linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Set

private theorem convex_quadratic_reciprocal {a C K : ℝ} (ha : 0 < a)
    (hC : 0 ≤ C) (hK : 0 ≤ C * a ^ 3 + K) :
    ConvexOn ℝ (Ici 0) (fun t => C * t ^ 2 + K / (a + t)) := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici 0)
  intro x y z hx hz hxy hyz
  change 0 ≤ x at hx
  change 0 ≤ z at hz
  have hy := (hx.trans_lt hxy).le
  have h₁ := sub_pos.mpr hxy
  have h₂ := sub_pos.mpr hyz
  have h₃ := sub_pos.mpr (hxy.trans hyz)
  let P := (a + x) * (a + y) * (a + z)
  have hP : 0 < P := by unfold P; positivity
  have hP' : a ^ 3 ≤ P := by
    rw [show a ^ 3 = a * a * a by ring]
    unfold P
    gcongr <;> linarith
  have hsign : 0 ≤ C * P + K := hK.trans (by gcongr)
  apply sub_nonneg.mp
  calc
    0 ≤ (z - x) * (C * P + K) / P := by positivity
    _ = _ := by unfold P; field_simp; ring

private theorem convex_reciprocal {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Ici 0) (fun t => 1 / (a + t)) := by
  simpa only [zero_mul, zero_add] using
    (convex_quadratic_reciprocal (C := 0) (K := 1) ha le_rfl (by simp))

theorem reciprocal_semiconvex {D : ℝ → ℝ} (h : ConvexOn ℝ (Ioi 0) D)
    (hmono : MonotoneOn (fun r => D r + r) (Ioi 0)) {a b c C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 2 / a ^ 3 ≤ C) :
    Semiconvex (fun t => D (1 / (a + t)) - 1 / (a + t) + 1 / (b + t) - c) C := by
  have hD : ConvexOn ℝ (Ioi 0) (fun r => D r + r) := h.add (convexOn_id h.1)
  have hr := convex_reciprocal ha
  have hpos {x : ℝ} (hx : x ∈ Ici 0) : 1 / (a + x) ∈ Ioi 0 :=
    one_div_pos.mpr (add_pos_of_pos_of_nonneg ha hx)
  have hf : ConvexOn ℝ (Ici 0) (fun t => D (1 / (a + t)) + 1 / (a + t)) := by
    refine ⟨hr.1, ?_⟩
    intro x hx y hy s t hs ht hst
    exact (hmono (hpos (hr.1 hx hy hs ht hst)) (hD.1 (hpos hx) (hpos hy) hs ht hst)
      (hr.2 hx hy hs ht hst)).trans (hD.2 (hpos hx) (hpos hy) hs ht hst)
  have hq := convex_quadratic_reciprocal (K := -2) ha
    ((by positivity : (0 : ℝ) ≤ 2 / a ^ 3).trans hC) (by linarith [(div_le_iff₀ (pow_pos ha 3)).mp hC])
  refine (((hf.add hq).add (convex_reciprocal hb)).add_const (-c)).congr ?_
  intro t _
  simp only [Pi.add_apply]
  ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open MeasureTheory Set

def price (g : ℝ → ℝ) (u T : ℝ) := ∫ t in u..T, g t / t

variable {g : ℝ → ℝ} {u T : ℝ}

theorem price_integrable (hc : ContinuousOn g (Ici 0)) (hu : 0 < u) (hT : u ≤ T) :
    IntervalIntegrable (fun t => g t / t) volume u T := by
  apply ContinuousOn.intervalIntegrable_of_Icc hT
  exact (hc.mono (fun t (ht : t ∈ Set.Icc u T) => hu.le.trans ht.1)).div continuousOn_id
    (fun _ ht => (hu.trans_le ht.1).ne')

theorem price_nonneg (hn : ∀ t, 0 ≤ t → 0 ≤ g t) (hu : 0 ≤ u) (hT : u ≤ T) :
    0 ≤ price g u T :=
  intervalIntegral.integral_nonneg hT fun t ht => div_nonneg (hn t (hu.trans ht.1)) (hu.trans ht.1)

private theorem gain {t a v S C : ℝ} (ha : 0 < a) (ht : a < t) (hv : 0 ≤ v)
    (hS : t * S - C * t ^ 2 ≤ v) : a * (S * t⁻¹ - C) ≤ v / (t - a) - v / t := by
  have ht₀ : 0 < t := ha.trans ht
  have hta : 0 < t - a := sub_pos.mpr ht
  calc
    _ = a * (t * S - C * t ^ 2) / (t * t) := by field_simp
    _ ≤ a * v / (t * t) := by gcongr
    _ ≤ a * v / (t * (t - a)) := by gcongr; linarith
    _ = _ := by field_simp; ring

theorem integrate_gain {a S C : ℝ} (hu : 0 < u) (hT : u ≤ T) :
    (∫ t in u..T, a * (S * t⁻¹ - C)) = a * (S * Real.log (T / u) - (T - u) * C) := by
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume u T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    exact continuousOn_id.inv₀ (fun _ ht => (hu.trans_le ht.1).ne')
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi.const_mul S) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le hT),
    intervalIntegral.integral_const, smul_eq_mul]

theorem translation (hc : ContinuousOn g (Ici 0)) (hn : ∀ t, 0 ≤ t → 0 ≤ g t)
    {a r R T B S C : ℝ} (ha : 0 < a) (hr : a ≤ r) (hR : 2 * r ≤ R) (hT : R ≤ T) (hC : 0 ≤ C)
    (hB : ∀ t, r ≤ t → t ≤ r + a → g t ≤ B * r)
    (hS : ∀ t, 2 * r ≤ t → t ≤ R → t * S - C * t ^ 2 ≤ g t) :
    a * (S * Real.log (R / (2 * r)) - C * R - B) ≤ price (fun t => g (t + a)) r T - price g r T := by
  have hr₀ := ha.trans_le hr
  have hra : r + a ≤ 2 * r := by linarith
  have hrT : r + a ≤ T := hra.trans (hR.trans hT)
  let f (t : ℝ) := g t / (t - a)
  have hf {u v : ℝ} (hu : r + a ≤ u) (hv : u ≤ v) : IntervalIntegrable f volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc hv
    have hu₀ : 0 < u := by linarith
    exact (hc.mono (fun t (ht : t ∈ Set.Icc u v) => hu₀.le.trans ht.1)).div
      (continuousOn_id.sub continuousOn_const) (fun t ht => by change t - a ≠ 0; linarith [ht.1])
  have hshift : price (fun t => g (t + a)) r T = ∫ t in r + a..T + a, f t := by
    rw [← intervalIntegral.integral_comp_add_right f a]
    simp only [price, f, add_sub_cancel_right]
  have htail : 0 ≤ ∫ t in T..T + a, f t := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    exact div_nonneg (hn t (by linarith [ht.1])) (by linarith [ht.1])
  have hprefix : price g r (r + a) ≤ a * B := by
    have hB₀ : 0 ≤ B := nonneg_of_mul_nonneg_left
      ((hn r hr₀.le).trans (hB r le_rfl (by linarith))) hr₀
    calc
      _ ≤ ∫ _ in r..r + a, B := by
        apply intervalIntegral.integral_mono_on (by linarith) (price_integrable hc hr₀ (by linarith))
          intervalIntegrable_const
        intro t ht
        exact (div_le_iff₀ (hr₀.trans_le ht.1)).mpr
          ((hB t ht.1 ht.2).trans (mul_le_mul_of_nonneg_left ht.1 hB₀))
      _ = _ := by simp
  let diff (t : ℝ) := f t - g t / t
  have hdiff {u v : ℝ} (hu : r + a ≤ u) (hv : u ≤ v) : IntervalIntegrable diff volume u v :=
    (hf hu hv).sub (price_integrable hc (by linarith) hv)
  have hmid : (∫ t in 2 * r..R, diff t) ≤ ∫ t in r + a..T, diff t := by
    apply intervalIntegral.integral_mono_interval hra hR hT _ (hdiff le_rfl hrT)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (hn t (by linarith [ht.1]))
      (by linarith [ht.1]) (by linarith))
  have hlo : a * (S * Real.log (R / (2 * r)) - (R - 2 * r) * C) ≤ ∫ t in 2 * r..R, diff t := by
    rw [← integrate_gain (by positivity) hR]
    apply intervalIntegral.integral_mono_on hR _ (hdiff hra hR)
    · intro t ht
      exact gain ha (by linarith [ht.1]) (hn t (by linarith [ht.1])) (hS t ht.1 ht.2)
    · apply ContinuousOn.intervalIntegrable_of_Icc hR
      exact continuousOn_const.mul ((continuousOn_const.mul
        (continuousOn_id.inv₀ (fun t ht => by change t ≠ 0; linarith [ht.1]))).sub continuousOn_const)
  have hfull := hlo.trans hmid
  unfold diff at hfull
  rw [intervalIntegral.integral_sub (hf le_rfl hrT) (price_integrable hc (by positivity) hrT)]
    at hfull
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals (hf le_rfl hrT) (hf hrT (by linarith))]
  unfold price at hprefix ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (price_integrable hc hr₀ (show r ≤ r + a by linarith)) (price_integrable hc (by positivity) hrT)]
  linarith only [hfull, htail, hprefix, show 0 ≤ a * r * C by positivity]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open MeasureTheory Set Filter

variable {g : ℝ → ℝ}

private theorem price_mono_interval (hc : ContinuousOn g (Ici 0)) (hn : ∀ t, 0 ≤ t → 0 ≤ g t)
    {u a b T : ℝ} (hu : 0 < u) (hua : u ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    price g a b ≤ price g u T := by
  apply intervalIntegral.integral_mono_interval hua hab hbT _
    (price_integrable hc hu (hua.trans (hab.trans hbT)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact div_nonneg (hn t (hu.trans ht.1).le) (hu.trans ht.1).le

private theorem price_dilate {q u T : ℝ} (hq : 0 < q) :
    price (fun t => g (t / q) / q) u T = price g (u / q) (T / q) / q := by
  unfold price
  calc
    _ = ∫ t in u..T, (q ^ 2)⁻¹ * (g (t / q) / (t / q)) := by
      apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t = 0
      · simp [ht]
      · field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun t => g t / t) hq.ne', smul_eq_mul]
      field_simp

theorem dilation (hc : ContinuousOn g (Ici 0)) (hn : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hg : g 0 = 0) (hw : ∃ t, 0 < t ∧ 0 < g t) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ T : ℝ in atTop,
      price (fun t => g (t / (1 + ε)) / (1 + ε)) (1 / T) T - price g (1 / T) T ≤ -ε * D := by
  obtain ⟨t, ht, hgt⟩ := hw
  let C := price g t (2 * t)
  have hC : 0 < C := by
    apply intervalIntegral.integral_pos (by linarith)
    · exact (hc.mono (fun s (hs : s ∈ Set.Icc t (2*t)) => ht.le.trans hs.1)).div continuousOn_id
        (fun _ hs => (ht.trans_le hs.1).ne')
    · exact fun s hs => div_nonneg (hn s (ht.trans hs.1).le) (ht.trans hs.1).le
    · exact ⟨t, ⟨le_rfl, by linarith⟩, div_pos hgt ht⟩
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp (hc 0 (by simp)) (C / 2) (by positivity)
  refine ⟨C / 4, by positivity, ?_⟩
  intro ε hε hε'
  let q := 1 + ε
  have hq : 0 < q := by unfold q; linarith
  have hq' : 1 ≤ q := by unfold q; linarith
  filter_upwards [eventually_ge_atTop (2 * t), eventually_gt_atTop (1 / t),
    eventually_gt_atTop (1 / δ)] with T hT hTt hTδ
  have hT₀ : 0 < T := by linarith
  let u := 1 / T
  have hu : 0 < u := by unfold u; positivity
  have hut : u ≤ t := ((one_div_lt hT₀ ht).mpr hTt).le
  have huδ : u < δ := (one_div_lt hT₀ hδ).mpr hTδ
  have huT : u ≤ T := by linarith
  have huq : 0 < u / q := div_pos hu hq
  have huq' : u / q ≤ u := div_le_self hu.le hq'
  have hmass : C ≤ price g u T := price_mono_interval hc hn hu hut (by linarith) hT
  have hprefix : price g (u / q) u ≤ ε * (C / 2) := by
    calc
      _ ≤ ∫ _ in u / q..u, (C / 2) / (u / q) := by
        apply intervalIntegral.integral_mono_on huq' (price_integrable hc huq huq')
          intervalIntegrable_const
        intro s hs
        have hs₀ := huq.trans_le hs.1
        have hd := hsmall hs₀.le (by simpa [Real.dist_eq, abs_of_pos hs₀] using hs.2.trans_lt huδ)
        have hg' : g s ≤ C / 2 := by simpa [hg, Real.dist_eq, abs_of_nonneg (hn s hs₀.le)] using hd.le
        exact div_le_div₀ (by positivity) hg' huq hs.1
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        unfold q
        ring
  have hbound : price g (u / q) (T / q) ≤ ε * (C / 2) + price g u T := calc
    _ ≤ price g (u / q) T := price_mono_interval hc hn huq le_rfl
      (div_le_div_of_nonneg_right huT hq.le) (div_le_self hT₀.le hq')
    _ = price g (u / q) u + price g u T :=
      (intervalIntegral.integral_add_adjacent_intervals
        (price_integrable hc huq huq') (price_integrable hc hu huT)).symm
    _ ≤ _ := add_le_add_left hprefix _
  change price (fun s => g (s / q) / q) u T - price g u T ≤ _
  rw [price_dilate hq, sub_le_iff_le_add, div_le_iff₀ hq]
  apply hbound.trans
  unfold q
  linarith only [mul_le_mul_of_nonneg_left hmass hε.le,
    mul_le_mul_of_nonneg_left hε' (mul_nonneg hε.le hC.le)]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Set MeasureTheory

variable {g : ℝ → ℝ} {C a u r R T : ℝ}

private theorem continuous_shift (hc : ContinuousOn g (Ici 0)) (ha : 0 ≤ a) :
    ContinuousOn (fun t => g (t + a)) (Ici 0) :=
  hc.comp (continuousOn_id.add continuousOn_const) (fun _ ht => add_nonneg ht ha)

private theorem small_increment (hc : ContinuousOn g (Ici 0)) (h : Semiconvex g C)
    (ha : 0 < a) (hu : 0 < u) (hr : u ≤ r) :
    (g a - g 0) * Real.log (r / u) - (r - u) * (2 * C * a) ≤
      price (fun t => g (t + a)) u r - price g u r := by
  have he := integrate_gain (a := 1) (S := g a - g 0) (C := 2 * C * a) hu hr
  simp only [one_mul] at he
  rw [← he, price, price, ← intervalIntegral.integral_sub
    (price_integrable (continuous_shift hc ha.le) hu hr) (price_integrable hc hu hr)]
  apply intervalIntegral.integral_mono_on hr
  · apply ContinuousOn.intervalIntegrable_of_Icc hr
    exact (continuousOn_const.mul (continuousOn_id.inv₀
      (fun t (ht : t ∈ Set.Icc u r) => (hu.trans_le ht.1).ne'))).sub continuousOn_const
  · exact (price_integrable (continuous_shift hc ha.le) hu hr).sub (price_integrable hc hu hr)
  intro t ht
  have ht₀ := hu.trans_le ht.1
  rw [← sub_div, le_div_iff₀ ht₀, sub_mul, mul_assoc, inv_mul_cancel₀ ht₀.ne', mul_one]
  exact h.shift ha ht₀

theorem increment (hc : ContinuousOn g (Ici 0)) (hn : ∀ t, 0 ≤ t → 0 ≤ g t)
    (h : Semiconvex g C) (hC : 0 ≤ C) {L : ℝ} (hL : 2 ≤ L)
    (ha : 0 < a) (har : a * (L + 2) ≤ r) (hR : 2 * r ≤ R)
    (he : Real.log (R / (2 * r)) = L) (hu : 0 < u) (hur : u ≤ r) (hT : R ≤ T) :
    (g a - g 0) * Real.log (r / u) + (L - 2) * max (g a - g 0) 0 - g 0 - 2 * C * a * R ≤
      price (fun t => g (t + a)) u T - price g u T := by
  have hr : 0 < r := hu.trans_le hur
  have ha' : a ≤ r := (le_mul_of_one_le_right ha.le (by linarith)).trans har
  have hrT : r ≤ T := by linarith
  have hz := hn 0 le_rfl
  obtain ⟨S, hS, hl, hh⟩ := h.envelope hC hn hr
  have hb : ∀ t, r ≤ t → t ≤ r + a → g t ≤ (g 0 / r + 2 * S) * r := by
    intro t ht ht'
    have ht'' : t ≤ 2 * r := by linarith
    rw [add_mul, div_mul_cancel₀ _ hr.ne']
    linarith [hl t (hr.trans_le ht) ht'', mul_le_mul_of_nonneg_right ht'' hS]
  have hlarge := translation hc hn ha ha' hR hT hC hb (fun t ht _ => hh t ht)
  rw [he] at hlarge
  have hsmall := small_increment hc h ha hu hur
  have hgain : (L - 2) * max (g a - g 0) 0 ≤ (L - 2) * (a * S) :=
    mul_le_mul_of_nonneg_left (max_le (hl a ha (by linarith)) (by positivity)) (by linarith)
  have hcost : a * (L * (g 0 / (2 * r)) + g 0 / r) ≤ g 0 := by
    calc
      _ = (a * (L + 2)) * (g 0 / (2 * r)) := by ring
      _ ≤ r * (g 0 / (2 * r)) := mul_le_mul_of_nonneg_right har (by positivity)
      _ = g 0 / 2 := by field_simp
      _ ≤ _ := by linarith
  have hcut : (r - u) * (2 * C * a) ≤ C * a * R := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : 2 * (r - u) ≤ R) (mul_nonneg hC ha.le)]
  have join {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
      price g u r + price g r T = price g u T :=
    intervalIntegral.integral_add_adjacent_intervals (price_integrable hg hu hur)
      (price_integrable hg hr hrT)
  rw [← join hc, ← join (continuous_shift hc ha.le)]
  linarith only [hlarge, hsmall, hgain, hcost, hcut]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Filter Set

abbrev Vec := Fin 3 → ℝ

def Positive (v : Vec) : Prop := ∀ i, 0 < v i

def move (v : Vec) (i : Fin 3) (t : ℝ) : Vec := Function.update v i (v i + t)

def ray (D : Vec → ℝ) (v : Vec) (i : Fin 3) (t : ℝ) : ℝ := D (move v i t)

def J (D : Vec → ℝ) (v : Vec) (i : Fin 3) (T : ℝ) : ℝ := price (ray D v i) (1 / T) T

structure Regular (D : Vec → ℝ) : Prop where
  nonneg : ∀ v, Positive v → 0 ≤ D v
  homogeneous : ∀ v, Positive v → ∀ s : ℝ, 0 < s → D (s • v) = D v / s
  continuous : ∀ v, Positive v → ∀ i, ContinuousOn (ray D v i) (Ici 0)
  convex : ∀ v, Positive v → ∃ C : ℝ, 0 ≤ C ∧
    ∀ w ∈ Icc v ((2 : ℝ) • v), ∀ i, Semiconvex (ray D w i) C

def Comparison (D : Vec → ℝ) : Prop :=
  ∀ v, Positive v → ∃ E : ℝ, 0 ≤ E ∧ ∀ w ∈ Icc v ((2 : ℝ) • v), ∀ i j,
    ∀ ζ : ℝ, 0 < ζ → ∀ᶠ T : ℝ in atTop, J D w i T - J D w j T ≤ E * D w + ζ

variable {D : Vec → ℝ} {v w : Vec} {ε s t : ℝ}

theorem Positive.move (h : Positive v) (i : Fin 3) (ht : 0 ≤ t) : Positive (move v i t) := by
  intro j
  by_cases h' : j = i
  · subst j
    simpa [Minimum.move] using add_pos_of_pos_of_nonneg (h i) ht
  · simpa [Minimum.move, h'] using h j

@[simp] theorem ray_zero (D : Vec → ℝ) (v : Vec) (i : Fin 3) : ray D v i 0 = D v := by
  simp [ray, move]

theorem ray_move (D : Vec → ℝ) (v : Vec) (i : Fin 3) (s : ℝ) :
    ray D (move v i s) i = fun t => ray D v i (t + s) := by
  funext t
  unfold ray move
  simp [add_comm, add_left_comm]

theorem Regular.scale (h : Regular D) (hv : Positive v) (i : Fin 3) (hs : 0 < s)
    (ht : 0 ≤ t) : ray D (s • v) i t = ray D v i (t / s) / s := by
  have he : move (s • v) i t = s • move v i (t / s) := by
    funext j
    by_cases h' : j = i
    · subst j; simp [move, mul_add, mul_div_cancel₀ t hs.ne']
    · simp [move, h']
  rw [ray, he, h.homogeneous _ (hv.move i (div_nonneg ht hs.le)) _ hs]
  rfl

def path (v : Vec) (ε : ℝ) (n : ℕ) (i : Fin 3) : ℝ :=
  if i.val < n then (1 + ε) * v i else v i

@[simp] theorem path_zero (v : Vec) (ε : ℝ) : path v ε 0 = v := by
  funext i; simp [path]

@[simp] theorem path_three (v : Vec) (ε : ℝ) : path v ε 3 = (1 + ε) • v := by
  funext i; simp [path, i.isLt]

theorem path_mem (hv : Positive v) (he : 0 ≤ ε) (he' : ε ≤ 1) (n : ℕ) :
    path v ε n ∈ Icc v ((2 : ℝ) • v) := by
  constructor <;> intro i <;> simp only [path, Pi.smul_apply, smul_eq_mul]
  all_goals split_ifs <;> nlinarith [hv i]

theorem path_succ (v : Vec) (ε : ℝ) (i : Fin 3) :
    path v ε (i.val + 1) = move (path v ε i.val) i (ε * v i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [path, move, add_mul]
  · have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp only [move, Function.update_of_ne h, path, he]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Set Filter MeasureTheory
open scoped Topology

private theorem tail_bound {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0))
    (hg : ∀ t, 0 < t → g t ≤ 1 / t) {B T : ℝ} (hB : 0 < B) (hT : B ≤ T) :
    price g B T ≤ 1 / B := by
  have hi : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume B T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun _ ht => pow_ne_zero 2 (hB.trans_le ht.1).ne')
  have hd (t : ℝ) (ht : t ∈ uIcc B T) : HasDerivAt (fun t : ℝ => -1 / t) (1 / t ^ 2) t := by
    rw [uIcc_of_le hT] at ht
    simpa only [id_eq, zero_mul, zero_sub, mul_one, neg_neg] using!
      (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id t) (hB.trans_le ht.1).ne'
  calc
    _ ≤ ∫ t in B..T, 1 / t ^ 2 := by
      apply intervalIntegral.integral_mono_on hT (price_integrable hc hB hT) hi
      intro t ht
      rw [pow_two, ← div_div]
      exact div_le_div_of_nonneg_right (hg t (hB.trans_le ht.1)) (hB.trans_le ht.1).le
    _ = -1 / T - -1 / B := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    _ ≤ _ := by rw [neg_div, neg_div]; linarith [one_div_pos.mpr (hB.trans_le hT)]

theorem middle_bound {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t) {C B T : ℝ} (hC : 0 ≤ C) (hB : 2 ≤ B) (hT : B ≤ T)
    (hnear : ∀ t, 0 < t → -(C * t) ≤ f t - g t)
    (hfar : ∀ t, 0 < t → g t ≤ 1 / t)
    : price f (1 / B) B - price g (1 / B) B ≤
        price f (1 / T) T - price g (1 / T) T + (C + 1) / B := by
  have hB₀ : 0 < B := by linarith
  have hT₀ : 0 < T := hB₀.trans_le hT
  have hu : 0 < 1 / T := by positivity
  have ha : 0 < 1 / B := by positivity
  have hua := one_div_le_one_div_of_le hB₀ hT
  have ha₁ : 1 / B ≤ 1 := div_le_self zero_le_one (by linarith)
  have haB : 1 / B ≤ B := by linarith
  have hsmall : -(C / B) ≤ price f (1 / T) (1 / B) - price g (1 / T) (1 / B) := by
    have h₁ := price_integrable hf hu hua
    have h₂ := price_integrable hg hu hua
    unfold price
    rw [← intervalIntegral.integral_sub h₁ h₂]
    calc
      _ ≤ ∫ _ in 1 / T..1 / B, -C := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        simp only [div_eq_mul_inv]
        linarith [mul_nonneg (inv_nonneg.mpr hT₀.le) hC]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hua intervalIntegrable_const (h₁.sub h₂)
        intro t ht
        rw [← sub_div, le_div_iff₀ (hu.trans_le ht.1), neg_mul]
        exact hnear t (hu.trans_le ht.1)
  have hsplit (k : ℝ → ℝ) (hk : ContinuousOn k (Ici 0)) :
      price k (1 / T) T = price k (1 / T) (1 / B) + price k (1 / B) B + price k B T := by
    unfold price
    rw [intervalIntegral.integral_add_adjacent_intervals (price_integrable hk hu hua)
        (price_integrable hk ha haB),
      intervalIntegral.integral_add_adjacent_intervals (price_integrable hk hu (hua.trans haB))
        (price_integrable hk hB₀ hT)]
  rw [hsplit f hf, hsplit g hg, add_div]
  linarith only [hsmall, price_nonneg hn hB₀.le hT, tail_bound hg hfar hB₀ hT]

theorem compact_price {G : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {A B : ℝ} (hA : 0 < A) (hB : A ≤ B)
    (hc : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (g r) (Ici 0))
    (hb : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t, 0 < t → 0 ≤ g r t ∧ g r t ≤ 1 / t)
    (hl : ∀ t, 0 < t → Tendsto (fun r => g r t) (𝓝[>] 0) (𝓝 (G t))) :
    Tendsto (fun r => price (g r) A B) (𝓝[>] 0) (𝓝 (price G A B)) := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  unfold price
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / A / A)
  · filter_upwards [he] with r hr
    exact (intervalIntegrable_iff.mp (price_integrable (hc r hr) hA hB)).aestronglyMeasurable
  · filter_upwards [he] with r hr
    filter_upwards [] with t ht
    rw [uIoc_of_le hB] at ht
    have ht' := hA.trans ht.1
    obtain ⟨hl, hu⟩ := hb r hr t ht'
    rw [Real.norm_of_nonneg (div_nonneg hl ht'.le)]
    exact div_le_div₀ (by positivity) (hu.trans (one_div_le_one_div_of_le hA ht.1.le)) hA ht.1.le
  · exact intervalIntegrable_const
  · filter_upwards [] with t ht
    rw [uIoc_of_le hB] at ht
    exact (hl t (hA.trans ht.1)).div_const t

theorem compare_limit {f g : ℝ → ℝ → ℝ} {F G A : ℝ → ℝ} {C E : ℝ} (hC : 0 ≤ C)
    (hc : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (f r) (Ici 0) ∧ ContinuousOn (g r) (Ici 0))
    (hf : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t, 0 ≤ t → 0 ≤ f r t ∧ 0 ≤ g r t)
    (hu : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t, 0 < t → f r t ≤ 1 / t ∧ g r t ≤ 1 / t)
    (hnear : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t, 0 < t → -(C * t) ≤ f r t - g r t)
    (hl : ∀ t, 0 < t → Tendsto (fun r => f r t) (𝓝[>] 0) (𝓝 (F t)) ∧
      Tendsto (fun r => g r t) (𝓝[>] 0) (𝓝 (G t)))
    (hA : Tendsto A (𝓝[>] 0) (𝓝 E))
    (he : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ T : ℝ in atTop,
      price (f r) (1 / T) T - price (g r) (1 / T) T ≤ A r + ζ)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ B : ℝ in atTop, price F (1 / B) B - price G (1 / B) B ≤ E + ζ := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((C + 1) / (ζ / 2))] with B hB hB'
  have hB₀ : 0 < B := by linarith
  have hb : 1 / B ≤ B := (div_le_self zero_le_one (by linarith)).trans (by linarith)
  have hk : (C + 1) / B ≤ ζ / 2 := (div_le_iff₀ hB₀).2 (by
    linarith [(div_le_iff₀ (half_pos hζ)).mp hB'])
  have h₁ := compact_price (one_div_pos.mpr hB₀) hb (fun r hr => (hc r hr).1)
    (fun r hr t ht => ⟨(hf r hr t ht.le).1, (hu r hr t ht).1⟩) (fun t ht => (hl t ht).1)
  have h₂ := compact_price (one_div_pos.mpr hB₀) hb (fun r hr => (hc r hr).2)
    (fun r hr t ht => ⟨(hf r hr t ht.le).2, (hu r hr t ht).2⟩) (fun t ht => (hl t ht).2)
  apply le_of_tendsto_of_tendsto (h₁.sub h₂) (hA.add_const ζ)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  obtain ⟨T, hT, ht⟩ := ((eventually_ge_atTop B).and (he r hr _ (half_pos hζ))).exists
  have hh := middle_bound (hc r hr).1 (hc r hr).2 (fun t h => (hf r hr t h).1)
    hC hB hT (hnear r hr) (fun t h => (hu r hr t h).2)
  linarith only [ht, hh, hk]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Set Filter MeasureTheory
open scoped Topology

variable {D : Vec → ℝ}

private theorem balance {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t) {C m B T : ℝ} (hC : 0 ≤ C) (hB : 2 ≤ B) (hT : B ≤ T)
    (hnear : ∀ t, 0 < t → -(C * t) ≤ f t - g t)
    (hfar : ∀ t, 0 < t → g t ≤ 1 / t)
    (hm : ∀ t ∈ Icc (1 : ℝ) 2, m ≤ f t / t) :
    m ≤ price f (1 / T) T - price g (1 / T) T + C / B + price g (1 / B) B + 1 / B := by
  have hB₀ : 0 < B := by linarith
  have ha : 0 < 1 / B := by positivity
  have ha₁ : 1 / B ≤ 1 := div_le_self zero_le_one (by linarith)
  have haB : 1 / B ≤ B := by linarith
  have hmid : m ≤ price f (1 / B) B := calc
    _ = ∫ _ in (1 : ℝ)..2, m := by norm_num
    _ ≤ price f 1 2 := intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const (price_integrable hf (by norm_num) (by norm_num)) hm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval ha₁ (by norm_num) hB _ (price_integrable hf ha haB)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (hn t (ha.trans ht.1).le) (ha.trans ht.1).le
  have he := middle_bound hf hg hn hC hB hT hnear hfar
  rw [add_div] at he
  linarith only [hmid, he]

private theorem compact_limit {g : ℝ → ℝ → ℝ} {A B : ℝ} (hA : 0 < A) (hB : A ≤ B)
    (hc : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (g r) (Ici 0))
    (hb : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t, 0 < t → 0 ≤ g r t ∧ g r t ≤ 1 / t)
    (hl : ∀ t, 0 < t → Tendsto (fun r => g r t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => price (g r) A B) (𝓝[>] 0) (𝓝 0) := by
  simpa [price] using compact_price (G := fun _ => 0) hA hB hc hb hl

theorem face_zero (h : Regular D) {C E : ℝ} (hc : 0 ≤ C)
    (hlim : ∀ y : ℝ, 0 < y → Tendsto (fun r : ℝ => D ![r, y, 1]) (𝓝[>] 0) (𝓝 0))
    (hl : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → D ![r, 1, 1] ≤ D ![r + t, 1, 1] + C * t)
    (hu : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → D ![r, 1 + t, 1] ≤ D ![r, 1, 1] + C * t)
    (ht : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → D ![r, 1 + t, 1] ≤ 1 / t)
    (he : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ T : ℝ in atTop,
      J D ![r, 1, 1] 0 T - J D ![r, 1, 1] 1 T ≤ E * D ![r, 1, 1] + ζ) :
    ∃ v, Positive v ∧ D v = 0 := by
  by_contra! hn
  let v (r : ℝ) : Vec := ![r, 1, 1]
  let f r := ray D (v r) 0
  let g r := ray D (v r) 1
  have hv {r} (hr : 0 < r) : Positive (v r) := by
    intro i
    fin_cases i <;> simp [v, hr]
  have hf (r t) : f r t = D ![r + t, 1, 1] := by
    unfold f ray
    congr 1
    funext i
    fin_cases i <;> simp [move, v]
  have hg (r t) : g r t = D ![r, 1 + t, 1] := by
    unfold g ray
    congr 1
    funext i
    fin_cases i <;> simp [move, v]
  have hp {r} (hr : 0 < r) (i : Fin 3) {t} (ht : 0 ≤ t) : 0 < ray D (v r) i t := by
    have h' := (hv hr).move i ht
    exact (h.nonneg _ h').lt_of_ne' (hn _ h')

  have hf' : ContinuousOn (f 1) (Icc 0 2) :=
    (h.continuous _ (hv zero_lt_one) _).mono Icc_subset_Ici_self
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hf'
  let m := f 1 a / 2
  have hm : 0 < m := half_pos (hp zero_lt_one 0 ha.1)
  have hmass {r} (hr : r ∈ Ioc (0 : ℝ) 1) {t} (ht : t ∈ Icc (1 : ℝ) 2) : m ≤ f r t / t := by
    have hd := hmin (show r + t - 1 ∈ Icc (0 : ℝ) 2 by constructor <;> linarith [hr.1, hr.2, ht.1, ht.2])
    have hEq : f 1 (r + t - 1) = f r t := by rw [hf, hf, show 1 + (r + t - 1) = r + t by ring]
    change f 1 a ≤ f 1 (r + t - 1) at hd
    rw [hEq] at hd
    exact div_le_div₀ (hp hr.1 0 (by linarith [ht.1])).le hd (by linarith [ht.1]) ht.2
  have hnear {r} (hr : r ∈ Ioc (0 : ℝ) 1) (t) (ht : 0 < t) : -(2 * C * t) ≤ f r t - g r t := by
    rw [hf, hg]
    linarith only [hl r hr t ht.le, hu r hr t ht.le]
  have hfar {r} (hr : r ∈ Ioc (0 : ℝ) 1) (t) (ht' : 0 < t) : g r t ≤ 1 / t := by
    rw [hg]
    exact ht r hr t ht'
  have hcont (r) (hr : r ∈ Ioc (0 : ℝ) 1) : ContinuousOn (g r) (Ici 0) := h.continuous _ (hv hr.1) _
  have hzero (t) (ht' : 0 < t) : Tendsto (fun r => g r t) (𝓝[>] 0) (𝓝 0) := by
    simp only [hg]
    exact hlim _ (by linarith)

  have hbound (B : ℝ) (hB : 2 ≤ B) : m ≤ (2 * C + 2) / B := by
    have hB' : 0 < B := by linarith
    have hcut : 1 / B ≤ B := (div_le_self zero_le_one (by linarith)).trans (by linarith)
    have hmiddle := compact_limit (by positivity : 0 < 1 / B) hcut hcont
      (fun r hr t ht => ⟨(hp hr.1 1 ht.le).le, hfar hr t ht⟩) hzero
    have hrate := (((hlim 1 zero_lt_one).const_mul E).add hmiddle).add_const ((2 * C + 2) / B)
    simp only [mul_zero, zero_add] at hrate
    apply ge_of_tendsto hrate
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    obtain ⟨T, hT, he'⟩ := ((eventually_ge_atTop B).and (he r hr (1 / B) (by positivity))).exists
    change price (f r) (1 / T) T - price (g r) (1 / T) T ≤ _ at he'
    have hh := balance (h.continuous _ (hv hr.1) 0) (hcont r hr)
      (fun _ ht => (hp hr.1 0 ht).le) (by positivity) hB hT (hnear hr) (hfar hr)
      (fun _ ht => hmass hr ht)
    change m ≤ price (f r) (1 / T) T - price (g r) (1 / T) T + 2 * C / B + price (g r) (1 / B) B + 1 / B at hh
    simp only [div_eq_mul_inv] at hh he' ⊢
    linarith only [hh, he']
  have ht' : Tendsto (fun B : ℝ => (2 * C + 2) / B) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  exact hm.not_ge (ge_of_tendsto ht' ((eventually_ge_atTop 2).mono hbound))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Set Filter
open scoped Topology

def HasPotential (D : Vec → ℝ) : Prop :=
  ∀ v, Positive v → ∃ E : ℝ, 0 ≤ E ∧ ∀ w ∈ Icc v ((2 : ℝ) • v),
    ∃ (G : Fin 3 → ℝ → ℝ) (b : Fin 3 → ℝ),
      (∀ i t, 0 < t → HasDerivAt (G i) (-D (move (t • w) i 1)) t) ∧
      (∀ i, Tendsto (fun T : ℝ => G i (1 / T)) atTop (𝓝 (b i))) ∧
      (∀ i j, Tendsto (fun T : ℝ => G i T - G j T) atTop (𝓝 0)) ∧
      (∀ i j, b i - b j ≤ E * D w)

variable {D : Vec → ℝ}

theorem integral_potential (h : Regular D) {w : Vec} (hw : Positive w)
    {i : Fin 3} {G : ℝ → ℝ} (hg : ∀ t : ℝ, 0 < t → HasDerivAt G (-D (move (t • w) i 1)) t)
    {T : ℝ} (hT : 1 ≤ T) : J D w i T = G (1 / T) - G T := by
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hu : 0 < 1 / T := by positivity
  have huT : 1 / T ≤ T := (div_le_self zero_le_one hT).trans hT
  have hd (t : ℝ) (ht : t ∈ uIcc (1 / T) T) :
      HasDerivAt (fun t => G (1 / t)) (ray D w i t / t) t := by
    rw [uIcc_of_le huT] at ht
    have ht₀ : 0 < t := hu.trans_le ht.1
    have hi : HasDerivAt (fun t : ℝ => 1 / t) (-1 / t ^ 2) t := by
      simpa only [id_eq, zero_mul, zero_sub, one_mul] using!
        (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht₀.ne'
    have he : -D (move ((1 / t) • w) i 1) * (-1 / t ^ 2) = ray D w i t / t := by
      change -ray D ((1 / t) • w) i 1 * (-1 / t ^ 2) = _
      rw [h.scale hw i (by positivity) zero_le_one, one_div_one_div]
      field_simp
    rw [← he]
    exact (hg _ (by positivity)).comp t hi
  simpa only [J, price, one_div_one_div] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (price_integrable (h.continuous _ hw i) hu huT)

theorem comparison_of_potential (h : Regular D) (hg : HasPotential D) : Comparison D := by
  intro v hv
  obtain ⟨E, hE, hG⟩ := hg v hv
  refine ⟨E, hE, fun w hw i j ζ hζ => ?_⟩
  obtain ⟨G, b, hd, hb, hinf, he⟩ := hG w hw
  have hp : Positive w := fun k => (hv k).trans_le (hw.1 k)
  have ht := ((hb i).sub (hb j)).sub (hinf i j)
  rw [sub_zero] at ht
  have hlt := (he i j).trans_lt (lt_add_of_pos_right _ hζ)
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_lt_const hlt] with T hT ht'
  rw [integral_potential h hp (hd i) hT, integral_potential h hp (hd j) hT]
  linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Set Filter

variable {D : Vec → ℝ} {v : Vec} {ε r R C E ζ : ℝ}

theorem telescope (hg : Regular D) (hv : Positive v) (hz : D v = 0)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hc : ∀ w ∈ Icc v ((2 : ℝ) • v), ∀ i, Semiconvex (ray D w i) C)
    (he : ∀ w ∈ Icc v ((2 : ℝ) • v), ∀ i j,
      ∀ᶠ T : ℝ in atTop, J D w i T - J D w j T ≤ E * D w + ζ)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hr : 0 < r) (hR : 2 * r ≤ R)
    (hlog : Real.log (R / (2 * r)) = 2 * E + 4) (hstep : ∀ i, ε * v i * (2 * E + 6) ≤ r)
    (k : Fin 3) :
    ∀ᶠ T in atTop, -2 * C * ε * (v 0 + v 1 + v 2) * R - 4 * ζ ≤
      J D ((1 + ε) • v) k T - J D v k T := by
  let w := path v ε
  have hw (n : ℕ) : w n ∈ Icc v ((2 : ℝ) • v) := path_mem hv hε.le hε' n
  have hp (n : ℕ) : Positive (w n) := fun i => (hv i).trans_le ((hw n).1 i)
  have h₀ : D (w 0) = 0 := by simp [w, hz]
  have h₃ : D (w 3) = 0 := by
    rw [show w 3 = _ from path_three _ _, hg.homogeneous v hv _ (by positivity), hz, zero_div]
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (1 / r),
    he _ (hw 0) k 0, he _ (hw 1) 0 1, he _ (hw 2) 1 2, he _ (hw 3) 2 k]
    with T hT hT' e₀ e₁ e₂ e₃
  have hu : 0 < 1 / T := one_div_pos.mpr ((one_div_pos.mpr hr).trans_le hT')
  have hur : 1 / T ≤ r := by
    simpa using one_div_le_one_div_of_le (one_div_pos.mpr hr) hT'
  let l := Real.log (r / (1 / T))
  have step (i : Fin 3) :
      (D (w (i.val + 1)) - D (w i.val)) * l +
        (2 * E + 2) * max (D (w (i.val + 1)) - D (w i.val)) 0 - D (w i.val) -
        2 * C * (ε * v i) * R ≤ J D (w (i.val + 1)) i T - J D (w i.val) i T := by
    let f := ray D (w i.val) i
    have hf₀ : ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht => hg.nonneg _ ((hp _).move i ht)
    have heq : w (i.val + 1) = move (w i.val) i (ε * v i) := path_succ v ε i
    have hs := increment (hg.continuous _ (hp i.val) i) hf₀ (hc _ (hw _) i) hC
      (by linarith : 2 ≤ 2 * E + 4) (mul_pos hε (hv i)) (by linarith [hstep i]) hR hlog hu hur hT
    rw [ray_zero, ← ray_move, ← heq, show 2 * E + 4 - 2 = 2 * E + 2 by ring] at hs
    simpa only [J, ray, ← heq] using hs
  have s₀ := step 0
  have s₁ := step 1
  have s₂ := step 2
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl, Nat.reduceAdd, h₀, h₃,
    sub_zero, zero_sub] at s₀ s₁ s₂
  have hm :
      D (w 1) + D (w 2) ≤
        2 * (max (D (w 1)) 0 + max (D (w 2) - D (w 1)) 0 + max (-D (w 2)) 0) := by
    linarith only [le_max_left (D (w 1)) 0, le_max_left (D (w 2) - D (w 1)) 0,
      le_max_right (D (w 2) - D (w 1)) 0, le_max_right (-D (w 2)) 0]
  have hm' := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ E + 1)
  rw [h₀] at e₀
  rw [h₃] at e₃
  have hres : -2 * C * ε * (v 0 + v 1 + v 2) * R - 4 * ζ ≤ J D (w 3) k T - J D (w 0) k T := by
    linarith only [s₀, s₁, s₂, e₀, e₁, e₂, e₃, hm']
  simpa only [w, path_zero, path_three] using hres

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transport

open Coloring

abbrev Site (h : ℕ) := B (h + 1)
abbrev Port (h p : ℕ) := Site h × B p
abbrev Data (W z : ℕ) := Fin W × Fin z → Bool
abbrev Channels (p z : ℕ) := B p × Fin z → Bool

abbrev Command (h p : ℕ) := Format.pair .bit (.pair .bit (.pair (.addr (h + 1)) (.addr p)))
abbrev Controls (h p : ℕ) (A : Format) := Format.vec (h + 1) (.pair A (.vec p (Command h p)))
abbrev Orders (h p : ℕ) := Port h p → (Command h p).obj

variable {h p W z : ℕ}

def commands {A : Format} (c : (Controls h p A).obj) : Orders h p := fun i => (c i.1).2 i.2

def Enabled (a : Orders h p) : Finset (Port h p) := Finset.univ.filter (fun i => (a i).1)

def Valid (group : Port h p → ℕ) (a : Orders h p) : Prop :=
  ∀ i ∈ Enabled a, let j := (a i).2.2
    j ∈ Enabled a ∧ (a j).2.2 = i ∧ (a j).2.1 = !(a i).2.1 ∧ group j = group i

def Joins (a : Orders h p) (c : Site h → Channels p z) : Prop :=
  ∀ i ∈ Enabled a, let j := (a i).2.2
    ∀ t, c i.1 (i.2, t) = c j.1 (j.2, t)

abbrev KernelPins (A : Format) (p W z : ℕ) :=
  A.pins ⊕ (Fin W × Fin z) ⊕ (Fin W × Fin z) ⊕ (B p × Fin z)

structure NetworkModel (F : Type) (h p W z : ℕ) where
  selector : Format
  config : Format
  dispatch : ((Perm h).pair selector).obj → (Controls h p config).obj
  group : Port h p → ℕ
  kernel : config.obj → Data W z → Data W z → Channels p z → F

namespace NetworkModel

variable {F : Type} [Field F] (S : NetworkModel F h p W z)

def localWeight (x : KernelPins S.config p W z → Bool) : F :=
  S.kernel (S.config.code.symm (x ∘ Sum.inl)) (fun i => x (.inr (.inl i)))
    (fun i => x (.inr (.inr (.inl i)))) (fun i => x (.inr (.inr (.inr i))))

def value (v : (Controls h p S.config).obj) (x y : Site h → Data W z)
    (c : Site h → Channels p z) : F :=
  ∏ i, S.kernel (v i).1 (x i) (y i) (c i)

open Classical in
def Correct (C : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (B h)) (x y : Site h → Data W z),
    (∀ t c, let v := S.dispatch (σ, t)
      S.value v x y c ≠ 0 → Valid S.group (commands v) ∧ (Enabled (commands v)).card ≤ C * W * 2 ^ h) ∧
    (if ∀ i, x i = y (Routing.inflate h σ i) then (1 : F) else 0) =
      ∑ t : S.selector.pins → Bool, ∑ c : Site h → Channels p z,
        let v := S.dispatch (σ, S.selector.code.symm t)
        S.value v x y c * (if Joins (commands v) c then 1 else 0)

end NetworkModel

def LocalProtocol (F : Type) [Field F] : Prop :=
  ∃ C : ℕ, ∀ τ : ℝ, 0 < τ → ∃ p W D : ℕ, 4 ≤ W ∧ ∀ᶠ h : ℕ in Filter.atTop,
    ∃ b : ℕ, p + 22 ≤ b ∧ b ≤ h ∧ (b : ℝ) ≤ τ * h ∧ ∀ j : ℕ, j ≤ h →
      ∃ S : NetworkModel F h p W (2 ^ j), S.Correct C ∧
        (∀ i, (Finset.univ.filter (fun k => S.group k = i)).card ≤ 2 ^ (b - 1)) ∧
        Cheap F (h + 1) (h + 1) ((Perm h).pair S.selector) (Controls h p S.config) S.dispatch D ∧
        Install.Weight F S.localWeight (2 ^ j * (100 + j) ^ D)

end OAI.LinearAlgebra.MatrixExponent.Transport
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Filter Finset
open scoped Classical

abbrev Index (n : ℕ) := Fin 3 × Rectangle.Pos n n
abbrev Poly (F : Type*) [Field F] (n : ℕ) := MvPolynomial (Index n) F

def inputs (F : Type*) [Field F] (n : ℕ) : Set (Poly F n) :=
  Set.range MvPolynomial.C ∪ Set.range MvPolynomial.X

variable {F : Type*} [Field F] {n : ℕ}

def Correct (x : Index n → F) : Prop :=
  ∀ i j : Fin n, ∑ k, x (0, i, k) * x (1, k, j) = x (2, i, j)

structure Test (F : Type*) [Field F] (n : ℕ) where
  count : ℕ
  left : Fin count → Poly F n
  right : Fin count → Poly F n

def Test.accept (T : Test F n) (x : Index n → F) : Prop :=
  ∀ i, MvPolynomial.eval x (T.left i) = MvPolynomial.eval x (T.right i)

def Test.cost (T : Test F n) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (V : Set (Poly F n)), Integral.Build (inputs F n) m V ∧
    (∀ i, T.left i ∈ V ∧ T.right i ∈ V) ∧ (m : ℝ) + T.count ≤ c

def Uniform (F : Type*) [Field F] (n : ℕ) (s c p : ℝ) : Prop :=
  ∃ (L : ℕ) (A : Fin L → Test F n), 0 < L ∧ (L : ℝ) ≤ s ∧ (∀ i, (A i).cost c) ∧
    (∀ x, Correct x → ∀ i, (A i).accept x) ∧
    ∀ x, ¬ Correct x → (#{i | (A i).accept x} : ℝ) ≤ p * L

def Support (F : Type*) [Field F] (ρ v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Uniform F n ((n : ℝ) ^ (ρ + ε)) ((n : ℝ) ^ (v + ε)) p

def Entropy (F : Type*) [Field F] (η v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (L : ℕ) (A : Fin L → Test F n) (w : Fin L → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ -(∑ i, w i * Real.log (w i)) ≤ (η + ε) * Real.log n ∧
      (∀ i, (A i).cost ((n : ℝ) ^ (v + ε))) ∧
      ∀ x, (∑ i, if (A i).accept x ↔ Correct x then w i else 0) ≥ 2 / 3

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end
end
