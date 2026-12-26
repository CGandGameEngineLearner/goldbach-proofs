import Mathlib
import Conjectures.TriangleLogSaving.Of05.Geometry

-- Huanfei Zong. A common balance for every visible pair, by the star/triangle alternative.
-- Uses OA07Frame, the OF01 classification (uncausedx) and OF05 directions (kanfanle233).
-- The conversion of the frozen definitions follows the OF02 / OF03 proof interfaces.
-- The NY03 table by wswaq is part of the given problem.
namespace Joint69
open Finset OA07Frame OF05

def layers (p : Pattern) : Finset (Finset ℕ) := p.flips.toFinset.image R
def supp (p : Pattern) : Finset ℕ := D.filter fun x => p.d x ≠ 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem profile :
    ∀ p ∈ patterns,
    5 ≤ (supp p).card ∧
    (∀ C ∈ layers p, 3 ≤ (supp p \ C).card) ∧
    ((layers p).filter fun C => (C ∩ supp p).card ≤ 2).card ≤ 2 ∧
    (∃ C ∈ layers p, 2 ≤ (C ∩ supp p).card ∧ 2 ≤ (supp p \ C).card) ∧
    (∀ i ∈ p.flips, i ∈ I.erase p.er) := by decide +kernel

end Joint69


namespace Joint69
open Finset

def bal (D C : Finset ℕ) (m : ℕ → ℝ) :=
  2 * (∑ x ∈ C, m x) = ∑ x ∈ D, m x

def valid (D S : Finset ℕ) (m : ℕ → ℝ) :=
  (∀ x ∈ D, 0 ≤ m x) ∧ ∀ x ∈ S, 0 < m x

noncomputable def lin (D C : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ x ∈ D, if x ∈ C then -w x else w x

private theorem pertLin (D C : Finset ℕ) (w : ℕ → ℝ) (hc : C ⊆ D) :
    lin D C w = (∑ x ∈ D, w x) - 2 * (∑ x ∈ C, w x) := by
  have h : (∑ x ∈ D, if x ∈ C then w x else 0) = ∑ x ∈ C, w x := by
    rw [Finset.sum_ite_mem, inter_eq_right.mpr hc]
  unfold lin
  rw [← h, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  by_cases hx : x ∈ C <;> simp only [hx, ↓reduceIte] <;> ring

theorem toBal (D C : Finset ℕ) (w v : ℕ → ℝ) (hc : C ⊆ D)
    (he : (lin D C w)^2 = (lin D C v)^2) (hn : lin D C w ≠ lin D C v) :
    bal D C (w+v) := by
  have h : lin D C w + lin D C v = 0 := by
    have hz : (lin D C w + lin D C v) * (lin D C w - lin D C v) = 0 := by
      rw [← sq_sub_sq, he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)
  rw [pertLin D C w hc, pertLin D C v hc] at h
  simp only [bal, Pi.add_apply, sum_add_distrib]
  linarith only [h]

theorem pert (D S : Finset ℕ) (m d : ℕ → ℝ) (hSD : S ⊆ D)
    (hv : valid D S m) (hd : ∀ x ∈ D, d x ≠ 0 → x ∈ S) :
    ∃ w v : ℕ → ℝ, valid D S w ∧ valid D S v ∧
      (∀ x ∈ D, w x = v x ↔ d x = 0) ∧
      (∀ C ⊆ D, (lin D C w = lin D C v ↔ lin D C d = 0) ∧
        (lin D C d = 0 ∨ bal D C m → (lin D C w)^2 = (lin D C v)^2)) := by
  let f := fun x => |d x| / m x
  let K := (∑ x ∈ S, f x) + 1
  have hf : ∀ x ∈ S, 0 ≤ f x :=
    fun x hx => div_nonneg (abs_nonneg _) (hv.1 x (hSD hx))
  have hK : 0 ≤ K := add_nonneg (sum_nonneg hf) zero_le_one
  let w := fun x => K * m x + d x
  let v := fun x => K * m x - d x
  have hs : ∀ x ∈ S, 0 < w x ∧ 0 < v x := by
    intro x hx
    have hlt : f x < K := (single_le_sum hf hx).trans_lt (lt_add_one _)
    have hu : |d x| < K * m x := (div_lt_iff₀ (hv.2 x hx)).mp hlt
    obtain ⟨hl, hr⟩ := abs_lt.mp hu
    exact ⟨by unfold w; linarith only [hl], sub_pos.mpr hr⟩
  have hn : ∀ x ∈ D, 0 ≤ w x ∧ 0 ≤ v x := by
    intro x hx
    by_cases h : x ∈ S
    · exact ⟨(hs x h).1.le, (hs x h).2.le⟩
    have h0 : d x = 0 := not_not.mp (fun hn => h (hd x hx hn))
    simp only [w, v, h0, add_zero, sub_zero]
    exact ⟨mul_nonneg hK (hv.1 x hx), mul_nonneg hK (hv.1 x hx)⟩
  refine ⟨w, v, ⟨fun x hx => (hn x hx).1, fun x hx => (hs x hx).1⟩,
    ⟨fun x hx => (hn x hx).2, fun x hx => (hs x hx).2⟩, ?_, ?_⟩
  · intro x _
    unfold w v
    constructor <;> intro h <;> linarith only [h]
  intro C hc
  have hw : lin D C w = K * lin D C m + lin D C d := by
    simp only [pertLin D C _ hc, w, sum_add_distrib, ← mul_sum]
    ring
  have hv' : lin D C v = K * lin D C m - lin D C d := by
    simp only [pertLin D C _ hc, v, sum_sub_distrib, ← mul_sum]
    ring
  rw [hw, hv']
  constructor
  · constructor <;> intro h <;> linarith only [h]
  · rintro (h | h)
    · rw [h, add_zero, sub_zero]
    · have he : lin D C m = 0 := by
        rw [pertLin D C m hc]
        exact sub_eq_zero.mpr h.symm
      rw [he, mul_zero, zero_add, zero_sub, neg_sq]

end Joint69

namespace Joint69
open Finset OA07Frame OF05
noncomputable section
open scoped Classical

def dom (b : Bool) (w : ℕ → ℝ) : Prop :=
  if b then ∀ x ∈ D, 0 < w x else (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

def flips (e : ℕ) (w v : ℕ → ℝ) :=
  (I.erase e).filter fun i => score w i ≠ score v i

def realize (b : Bool) (e : ℕ) (G : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  ∃ w v : ℕ → ℝ, dom b w ∧ dom b v ∧ ¬ (∀ x ∈ D, w x = v x) ∧
    (∀ C ∈ ((I.erase e).image R) ∪ H, (lin D C w)^2 = (lin D C v)^2) ∧
    flips e w v = G ∧ (e = 179 ∨ score w e ≠ score v e)

def Goal : Prop :=
  ∀ (b : Bool) (e : ℕ), e < 180 → ∀ (G : Finset ℕ) (H : Finset (Finset ℕ)),
    (∀ C ∈ H, C ⊆ D ∧ C.card = 2) → H.Nonempty →
    (∀ V ⊆ H, V.Nonempty → V.card ≤ 2 → realize b e G V) → realize b e G H

end
end Joint69

namespace Joint69
open Finset OA07Frame OF05
noncomputable section
open scoped Classical

def Expose : Prop :=
  ∀ (b : Bool) (e : ℕ) (G : Finset ℕ) (H : Finset (Finset ℕ)), e < 180 →
    realize b e G H → ∃ p ∈ patterns, p.er = e ∧ p.flips.toFinset = G

def Direction : Prop :=
  ∀ (p : Pattern), p ∈ patterns → ∀ w v : ℕ → ℝ, ¬ (∀ x ∈ D, w x = v x) →
    flips p.er w v = p.flips.toFinset →
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ D, (w-v) x = c * realVec p.d x

def ReadEq : Prop := ∀ (w : ℕ → ℝ) (i : ℕ), lin D (R i) w = score w i

def JointRule : Prop :=
  ∀ (D S : Finset ℕ) (G F : Finset (Finset ℕ)), S ⊆ D → 5 ≤ S.card →
    (∀ C ∈ G, C ⊆ D) → (∀ C ∈ F, C ⊆ D ∧ C.card = 2) →
    (∀ B ⊆ F, B.card ≤ 2 → ∃ m, valid D S m ∧ (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ B, bal D C m) →
    (∀ C ∈ G, 3 ≤ (S \ C).card) →
    ((G.filter fun C => (C ∩ S).card ≤ 2).card ≤ 2) →
    (∃ C ∈ G, 2 ≤ (C ∩ S).card ∧ 2 ≤ (S \ C).card) →
    ∃ m, valid D S m ∧ (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ F, bal D C m

def liveSet (p : Pattern) (b : Bool) := if b then D else supp p

theorem set_bounds (p : Pattern) (b : Bool) : supp p ⊆ liveSet p b ∧ liveSet p b ⊆ D := by
  have hs : supp p ⊆ D := filter_subset _ _
  cases b <;> simp [liveSet,hs]

theorem positive_dom {b : Bool} {w : ℕ → ℝ} (h : dom b w) : ∀ x ∈ D, 0 ≤ w x := by
  cases b with
  | false => exact h.1
  | true => exact fun x hx => (show ∀ i ∈ D, 0 < w i from h) x hx |>.le

theorem transfer (p : Pattern) (w v : ℕ → ℝ) {c : ℝ}
    (hc : c ≠ 0) (hv : ∀ x ∈ D, (w-v) x = c * realVec p.d x) (C : Finset ℕ) :
    lin D C w = lin D C v ↔ lin D C (realVec p.d) = 0 := by
  have he : lin D C w - lin D C v = c * lin D C (realVec p.d) := by
    unfold lin
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl ?_
    intro x hx
    have h : w x - v x = c * realVec p.d x := hv x hx
    by_cases hh : x ∈ C
    · simp only [ite_eq_left hh]; linarith only [h]
    · simp only [ite_eq_right hh]; exact h
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hc]

theorem local_bal (scaleD : Direction) (rd : ReadEq) (p : Pattern) (hp : p ∈ patterns)
    (b : Bool) (V : Finset (Finset ℕ))
    (hV : realize b p.er p.flips.toFinset V) :
    ∃ m, valid D (liveSet p b) m ∧ (∀ C ∈ layers p, bal D C m) ∧
      ∀ C ∈ V, C ⊆ D → lin D C (realVec p.d) ≠ 0 → bal D C m := by
  obtain ⟨w,v,hw,hv,hn,h,hf,_⟩ := hV
  obtain ⟨c,hc,hd⟩ := scaleD p hp w v hn hf
  have h0 := positive_dom hw
  have h1 := positive_dom hv
  refine ⟨w+v,⟨fun x hx => add_nonneg (h0 x hx) (h1 x hx),?_⟩,?_,?_⟩
  · intro x hx
    have hxd := (set_bounds p b).2 hx
    change 0 < w x + v x
    cases b with
    | true =>
      have hh : ∀ i ∈ D, 0 < w i := hw
      exact add_pos_of_pos_of_nonneg (hh x hxd) (h1 x hxd)
    | false =>
      have hs : x ∈ supp p := hx
      have hne : w x - v x ≠ 0 := by
        change (w-v) x ≠ 0
        rw [hd x hxd]
        exact mul_ne_zero hc (Int.cast_ne_zero.mpr (mem_filter.mp hs).2)
      have := h0 x hxd
      have := h1 x hxd
      rcases lt_or_gt_of_ne hne with hh | hh <;> linarith [h0 x hxd,h1 x hxd]
  · intro C hC
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
    rw [← hf] at hi
    obtain ⟨hi,hnz⟩ := mem_filter.mp hi
    exact toBal D (R i) w v (inside i) (h _ (mem_union_left _ (mem_image_of_mem R hi)))
      (by rw [rd,rd]; exact hnz)
  · intro C hC hcd hne
    exact toBal D C w v hcd (h _ (mem_union_right _ hC))
      (mt (transfer p w v hc hd C).mp hne)

end
end Joint69

namespace Joint69
open Finset

private theorem triForced {D S C E : Finset ℕ} {m : ℕ → ℝ}
    (hC : C ⊆ D) (he : E ⊆ C) (hm : valid D S m)
    (hb : bal D C m) (ha : bal D E m) : C ∩ S ⊆ E := by
  intro x hx
  obtain ⟨hc,hs⟩ := mem_inter.mp hx
  by_contra hn
  have hw : insert x E ⊆ C := insert_subset hc he
  have hu : ∑ y ∈ insert x E, m y ≤ ∑ y ∈ C, m y :=
    sum_le_sum_of_subset_of_nonneg hw (fun y hy _ => hm.1 y (hC hy))
  rw [sum_insert hn] at hu
  unfold bal at hb ha
  linarith only [hb, ha, hu, hm.2 x hs]

private theorem triLower {T C : Finset ℕ} (ht : T.card = 3)
    (hi : ∀ E ∈ T.powersetCard 2, ¬ Disjoint C E) : 2 ≤ (C ∩ T).card := by
  have h : (T \ C).card < 2 := by
    by_contra! hn
    obtain ⟨E, he, h2⟩ := exists_subset_card_eq hn
    have hET : E ⊆ T := fun _ hy => (mem_sdiff.mp (he hy)).1
    apply hi E (mem_powersetCard.mpr ⟨hET,h2⟩)
    exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (he hy)).2 hx)
  have hcard := card_sdiff_add_card_inter T C
  rw [inter_comm] at hcard
  omega

private noncomputable def triWeight (T U : Finset ℕ) (x : ℕ) : ℝ :=
  (if x ∈ T then (U.card:ℝ) else 0) + (if x ∈ U then 1 else 0)

private theorem triSum (C T U : Finset ℕ) :
    ∑ x ∈ C, triWeight T U x =
      ((C ∩ T).card:ℝ) * (U.card:ℝ) + ((C ∩ U).card:ℝ) := by
  unfold triWeight
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter]
  simp only [sum_const, nsmul_eq_mul, mul_one]

theorem triangle (D S : Finset ℕ) (G F : Finset (Finset ℕ)) (T : Finset ℕ)
    (hs : S ⊆ D) (hs4 : 5 ≤ S.card) (ht : T ⊆ D) (ht3 : T.card = 3)
    (hG : ∀ C ∈ G, C ⊆ D) (heq : F = T.powersetCard 2)
    (hloc : ∀ B ⊆ F, B.card ≤ 2 →
      ∃ m, valid D S m ∧ (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ B, bal D C m)
    (hinter : ∀ C ∈ G, ∀ E ∈ F, ¬ Disjoint C E)
    (hrich : ∃ C ∈ G, 2 ≤ (C ∩ S).card ∧ 2 ≤ (S \ C).card) :
    ∃ m, valid D S m ∧ (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ F, bal D C m := by
  subst F
  have hforce (C : Finset ℕ) (hC : C ∈ G) (E : Finset ℕ)
      (he : E ∈ T.powersetCard 2) (hec : E ⊆ C) : C ∩ S ⊆ E := by
    obtain ⟨m, hm, hb, ha⟩ := hloc {E} (singleton_subset_iff.mpr he) (by simp)
    exact triForced (hG C hC) hec hm (hb C hC) (ha E (mem_singleton_self E))
  have hlow (C : Finset ℕ) (hC : C ∈ G) : 2 ≤ (C ∩ T).card :=
    triLower ht3 (hinter C hC)
  have hout (C : Finset ℕ) (hC : C ∈ G) : C ∩ S ⊆ T := by
    obtain ⟨E, hE, h2⟩ := exists_subset_card_eq (hlow C hC)
    have hET : E ⊆ T := fun _ hy => (mem_inter.mp (hE hy)).2
    have hEC : E ⊆ C := fun _ hy => (mem_inter.mp (hE hy)).1
    exact (hforce C hC E (mem_powersetCard.mpr ⟨hET,h2⟩) hEC).trans hET
  obtain ⟨R, hR, hr, _⟩ := hrich
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (R ∩ S).card by omega)
  have hat := hout R hR ha
  have has := (mem_inter.mp ha).2
  have htwo (C : Finset ℕ) (hC : C ∈ G) : (C ∩ T).card = 2 := by
    have hm : C ∩ T ⊆ T := fun _ hx => (mem_inter.mp hx).2
    have hn : ¬ T ⊆ C := by
      intro hsub
      have he : T.erase a ∈ T.powersetCard 2 := mem_powersetCard.mpr
        ⟨erase_subset _ _, by rw [card_erase_of_mem hat, ht3]⟩
      have haC : a ∈ C ∩ S := mem_inter.mpr ⟨hsub hat,has⟩
      exact notMem_erase a T (hforce C hC _ he ((erase_subset _ _).trans hsub) haC)
    have hl := hlow C hC
    by_contra hne
    have eq : C ∩ T = T := eq_of_subset_of_card_le hm (by omega)
    exact hn (fun x hx => (mem_inter.mp (show x ∈ C ∩ T by rw [eq]; exact hx)).1)
  let U := S \ T
  have hud : U ⊆ D := fun _ hx => hs (mem_sdiff.mp hx).1
  have hpos : 0 < (U.card:ℝ) := by
    have hx := card_sdiff_add_card_inter S T
    have hy := card_le_card (show S ∩ T ⊆ T from fun _ h => (mem_inter.mp h).2)
    have hu : 0 < U.card := by unfold U; omega
    exact_mod_cast hu
  have hbal (C : Finset ℕ) (h2 : (C ∩ T).card = 2) (hsub : C ∩ S ⊆ T) :
      bal D C (triWeight T U) := by
    have he : C ∩ U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hxC, hxU⟩ := mem_inter.mp hx
      obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hxU
      exact hxT (hsub (mem_inter.mpr ⟨hxC,hxS⟩))
    rw [bal, triSum, triSum, inter_eq_right.mpr ht, inter_eq_right.mpr hud, ht3, h2, he]
    norm_num
    linarith
  refine ⟨triWeight T U, ⟨?_,?_⟩, fun C hC => hbal C (htwo C hC) (hout C hC), ?_⟩
  · intro x _
    unfold triWeight
    split <;> split <;> linarith
  · intro x hx
    unfold triWeight
    by_cases hxt : x ∈ T
    · rw [ite_eq_left hxt]
      split <;> linarith
    · have hxu : x ∈ U := mem_sdiff.mpr ⟨hx,hxt⟩
      rw [ite_eq_right hxt, ite_eq_left hxu]
      norm_num
  · intro C hc
    obtain ⟨hct,h2⟩ := mem_powersetCard.mp hc
    exact hbal C (by rw [inter_eq_left.mpr hct, h2])
      (fun _ hx => hct (mem_inter.mp hx).1)

end Joint69


namespace OQ65
open Finset

theorem classify (F : Finset (Finset ℕ)) (h2 : ∀ C ∈ F, C.card = 2)
    (hp : ∀ C ∈ F, ∀ E ∈ F, C ≠ E → ¬ Disjoint C E) :
    (∃ a : ℕ, ∀ C ∈ F, a ∈ C) ∨
    (∃ S : Finset ℕ, S.card = 3 ∧ (∀ a ∈ S, ∃ C ∈ F, a ∈ C) ∧ ∀ C ∈ F, C ⊆ S) := by
  classical
  by_cases hc : ∃ a : ℕ, ∀ C ∈ F, a ∈ C
  · exact Or.inl hc
  right
  have miss (a : ℕ) : ∃ C ∈ F, a ∉ C := by
    by_contra h
    exact hc ⟨a, fun C hC => Classical.byContradiction fun hn => h ⟨C, hC, hn⟩⟩
  have hit {x y : ℕ} (hxy : ({x,y} : Finset ℕ) ∈ F) {C : Finset ℕ} (hC : C ∈ F) :
      x ∈ C ∨ y ∈ C := by
    by_cases e : ({x,y} : Finset ℕ) = C
    · exact Or.inl (e ▸ mem_insert_self _ _)
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (hp _ hxy _ hC e)
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Or.inl hz'
    · exact Or.inr hz'
  obtain ⟨A,hA,_⟩ := miss 0
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (h2 _ hA)
  obtain ⟨B,hB,hx⟩ := miss x
  have hyB := (hit hA hB).resolve_left hx
  obtain ⟨z,hyz,hB'⟩ : ∃ z, y ≠ z ∧ B = {y,z} := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (h2 _ hB)
    simp only [mem_insert, mem_singleton] at hyB
    rcases hyB with rfl | rfl
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, pair_comm _ _⟩
  subst B
  have hxz : x ≠ z := fun e => hx (mem_insert_of_mem (mem_singleton.mpr e))
  obtain ⟨D,hD,hy⟩ := miss y
  have hxD := (hit hA hD).resolve_right hy
  have hzD := (hit hB hD).resolve_left hy
  have hD' : ({x,z} : Finset ℕ) = D := by
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hxD
      · exact hzD
    · rw [h2 _ hD, card_eq_two.mpr ⟨x,z,hxz,rfl⟩]
  subst D
  refine ⟨{x,y,z}, card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩, ?_, ?_⟩
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_,hA,by simp⟩
    · exact ⟨_,hA,by simp⟩
    · exact ⟨_,hB,by simp⟩
  · intro E hE
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h2 _ hE)
    have h1 := hit hA hE
    have h2' := hit hB hE
    have h3 := hit hD hE
    intro w hw
    simp only [mem_insert, mem_singleton] at h1 h2' h3 hw ⊢
    grind

end OQ65

namespace Joint69
open Finset
private theorem edgeForm {a : ℕ} {E : Finset ℕ} (ha : a ∈ E) (hc : E.card = 2) :
    ∃ b : ℕ, b ≠ a ∧ E = {a, b} := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨j,hij.symm,rfl⟩
  · exact ⟨i,hij,pair_comm _ _⟩

private theorem starComplement {D C : Finset ℕ} {m : ℕ → ℝ} (h : C ⊆ D) :
    bal D (D \ C) m ↔ bal D C m := by
  have hs := sum_sdiff h (f := m)
  unfold bal
  constructor <;> intro e <;> linarith

private theorem roomAux {D C S : Finset ℕ} {m : ℕ → ℝ} {a : ℕ} (ha : a ∈ C)
    (hc : C ⊆ D) (hn : 2 ≤ (C ∩ S).card) (hm : valid D S m) :
    m a < ∑ x ∈ C, m x := by
  obtain ⟨b,hb,c,hc',hbc⟩ := Finset.one_lt_card.mp hn
  obtain ⟨i,hi,hia⟩ : ∃ i ∈ C ∩ S, i ≠ a := by
    by_cases e : b = a
    · exact ⟨c,hc',e ▸ hbc.symm⟩
    · exact ⟨b,hb,e⟩
  have pos := hm.2 i (mem_inter.mp hi).2
  have hn' : 0 < ∑ x ∈ C.erase a, m x := by
    refine pos.trans_le (single_le_sum (f := m) ?_ (mem_erase.mpr ⟨hia,(mem_inter.mp hi).1⟩))
    exact fun x h => hm.1 x (hc (mem_erase.mp h).2)
  linarith [sum_erase_add _ m ha]

private theorem room {D C S : Finset ℕ} {m : ℕ → ℝ} {a : ℕ} (ha : a ∈ D)
    (hs : S ⊆ D) (hc : C ⊆ D) (hn : 2 ≤ (C ∩ S).card) (ht : 2 ≤ (S \ C).card)
    (hm : valid D S m) (hbal : bal D C m) :
    m a < (∑ x ∈ D, m x) / 2 := by
  by_cases h : a ∈ C
  · have hi := roomAux h hc hn hm
    unfold bal at hbal
    linarith
  · have hi : 2 ≤ ((D \ C) ∩ S).card := by
      apply ht.trans
      apply card_le_card
      intro i hii
      obtain ⟨hi,hnc⟩ := mem_sdiff.mp hii
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hs hi,hnc⟩,hi⟩
    have hm' := roomAux (mem_sdiff.mpr ⟨ha,h⟩) sdiff_subset hi hm
    have hv := (starComplement hc).mpr hbal
    unfold bal at hv
    linarith

private theorem nestzero {D C E S : Finset ℕ} {m : ℕ → ℝ}
    (hm : valid D S m) (hc : C ⊆ D) (he : E ⊆ C) (hv : bal D C m)
    (hw : bal D E m) {i : ℕ} (hi : i ∈ C) (hie : i ∉ E) : m i = 0 := by
  have hi' : m i ≤ ∑ x ∈ C \ E, m x := by
    refine single_le_sum (f := m) ?_ (mem_sdiff.mpr ⟨hi,hie⟩)
    exact fun x h => hm.1 x (hc (mem_sdiff.mp h).1)
  have hz := hm.1 i (hc hi)
  unfold bal at hv hw
  linarith [sum_sdiff he (f := m)]

private theorem twoStar {D S : Finset ℕ} {G F : Finset (Finset ℕ)} {a : ℕ}
    (ha : a ∈ D) (hSD : S ⊆ D) (hG : ∀ C ∈ G, C ⊆ D)
    (hF : ∀ C ∈ F, C ⊆ D ∧ C.card = 2) (haF : ∀ C ∈ F, a ∈ C)
    (hloc : ∀ B ⊆ F, B.card ≤ 2 → ∃ m, valid D S m ∧
      (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ B, bal D C m)
    (hrich : ∃ C ∈ G, 2 ≤ (C ∩ S).card ∧ 2 ≤ (S \ C).card) :
    ∀ C ∈ G, ∀ E ∈ F, E ⊆ C → (C ∩ S).card ≤ 2 ∧
      ∀ E' ∈ F, E' ⊆ C → E' = E := by
  intro C hC E hE he
  have hb : ({E} : Finset (Finset ℕ)) ⊆ F := singleton_subset_iff.mpr hE
  constructor
  · obtain ⟨m,hm,hg,hb'⟩ := hloc _ hb (by simp)
    rw [← (hF _ hE).2]
    apply card_le_card
    intro i hi
    obtain ⟨hi,his⟩ := mem_inter.mp hi
    by_contra h
    exact (hm.2 i his).ne' (nestzero hm (hG C hC) he (hg C hC) (hb' E (by simp)) hi h)
  · intro E' hE' he'
    by_cases h : E' = E
    · exact h
    have hp : ({E',E} : Finset (Finset ℕ)) ⊆ F := insert_subset_iff.mpr ⟨hE',hb⟩
    obtain ⟨m,hm,hg,hb'⟩ := hloc _ hp (by rw [card_eq_two.mpr ⟨E',E,h,rfl⟩])
    obtain ⟨C',hC',hr,hs⟩ := hrich
    have hless := room ha hSD (hG C' hC') hr hs hm (hg C' hC')
    have hba := hb' E' (mem_insert_self _ _)
    have hbe := hb' E (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨b,hba',rfl⟩ := edgeForm (haF _ hE') (hF _ hE').2
    by_cases hbin : b ∈ E
    · apply eq_of_subset_of_card_le
      · exact insert_subset_iff.mpr ⟨haF _ hE, singleton_subset_iff.mpr hbin⟩
      · rw [(hF _ hE).2, (hF _ hE').2]
    have heq := nestzero hm (hG C hC) he (hg C hC) hbe (he' (mem_insert_of_mem
      (mem_singleton_self b))) hbin
    unfold bal at hba
    rw [sum_insert (by simpa using hba'.symm : a ∉ ({b} : Finset ℕ)), sum_singleton] at hba
    exfalso
    linarith

private theorem starCap {D S : Finset ℕ} {G F : Finset (Finset ℕ)} {a : ℕ}
    (ha : a ∈ D) (hSD : S ⊆ D) (hG : ∀ C ∈ G, C ⊆ D)
    (hF : ∀ C ∈ F, C ⊆ D ∧ C.card = 2) (haF : ∀ C ∈ F, a ∈ C)
    (hloc : ∀ B ⊆ F, B.card ≤ 2 → ∃ m, valid D S m ∧
      (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ B, bal D C m)
    (hsmall : ({C ∈ G | (C ∩ S).card ≤ 2} : Finset (Finset ℕ)).card ≤ 2)
    (hrich : ∃ C ∈ G, 2 ≤ (C ∩ S).card ∧ 2 ≤ (S \ C).card) :
    ∃ m, valid D S m ∧ (∀ C ∈ G, bal D C m) ∧
      ∀ E ∈ F, (∃ C ∈ G, E ⊆ C) → bal D E m := by
  classical
  have hv := twoStar ha hSD hG hF haF hloc hrich
  let B := F.filter (fun E => ∃ C ∈ G, E ⊆ C)
  let C := G.filter (fun C => (C ∩ S).card ≤ 2)
  have hsel (E : Finset ℕ) : ∃ X, E ∈ B → X ∈ C ∧ E ⊆ X := by
    by_cases he : E ∈ B
    · obtain ⟨he',X,hx,hsub⟩ := mem_filter.mp he
      exact ⟨X,fun _ => ⟨mem_filter.mpr ⟨hx,(hv X hx E he' hsub).1⟩,hsub⟩⟩
    · exact ⟨∅,fun h => (he h).elim⟩
  let f := fun E => Classical.choose (hsel E)
  have hf (E) (he : E ∈ B) : f E ∈ C ∧ E ⊆ f E := Classical.choose_spec (hsel E) he
  have bc : B.card ≤ C.card := by
    apply card_le_card_of_injOn f
    · exact fun E hE => (hf E hE).1
    · intro E hE E' hE' he
      have h1 := (hf E hE).2
      have h2 := (hf E' hE').2
      have h3 := (mem_filter.mp (hf E hE).1).1
      rw [← he] at h2
      exact ((hv _ h3 E (mem_filter.mp hE).1 h1).2 E' (mem_filter.mp hE').1 h2).symm
  obtain ⟨m,hm,hg,hb⟩ := hloc B (filter_subset _ _) (bc.trans hsmall)
  exact ⟨m,hm,hg,fun E he hx => hb E (mem_filter.mpr ⟨he,hx⟩)⟩

private theorem balanceCenter {D : Finset ℕ} {a : ℕ} (ha : a ∈ D)
    (m : ℕ → ℝ) (u : ℝ) (hu : 0 < u)
    (hbig : 3 * u ≤ ∑ x ∈ D.erase a, m x) :
    ∃ p : ℕ → ℝ, 0 < p a ∧ (∀ x, x ≠ a → p x = m x) ∧
      ∀ C : Finset ℕ, a ∈ C → (bal D C p ↔ (∑ x ∈ C.erase a, m x) = u) := by
  let p : ℕ → ℝ := fun x => if x = a then (∑ i ∈ D.erase a, m i) - 2*u else m x
  have hpa : p a = (∑ i ∈ D.erase a, m i) - 2*u := by simp [p]
  have hpx : ∀ x, x ≠ a → p x = m x := fun x hx => ite_eq_right hx
  have htot (C : Finset ℕ) (hc : a ∈ C) :
      ∑ i ∈ C, p i = (∑ i ∈ C.erase a, m i) + p a := by
    rw [← sum_erase_add _ p hc]
    congr 1
    exact sum_congr rfl (fun x hx => hpx _ (mem_erase.mp hx).1)
  refine ⟨p,by linarith,hpx,?_⟩
  intro C hc
  unfold bal
  rw [htot C hc, htot D ha, hpa]
  constructor <;> intro h <;> linarith

theorem star (D S : Finset ℕ) (G F : Finset (Finset ℕ)) (a : ℕ)
    (ha : a ∈ D) (hSD : S ⊆ D) (hG : ∀ C ∈ G, C ⊆ D)
    (hF : ∀ C ∈ F, C ⊆ D ∧ C.card = 2) (haF : ∀ C ∈ F, a ∈ C) (hn : 3 ≤ F.card)
    (hloc : ∀ B ⊆ F, B.card ≤ 2 → ∃ m, valid D S m ∧
      (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ B, bal D C m)
    (hinter : ∀ C ∈ G, ∀ E ∈ F, ¬ Disjoint C E)
    (hsmall : ({C ∈ G | (C ∩ S).card ≤ 2} : Finset (Finset ℕ)).card ≤ 2)
    (hrich : ∃ C ∈ G, 2 ≤ (C ∩ S).card ∧ 2 ≤ (S \ C).card) :
    ∃ m, valid D S m ∧ (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ F, bal D C m := by
  classical
  obtain ⟨m,hm,hg,hs⟩ := starCap ha hSD hG hF haF hloc hsmall hrich
  obtain ⟨C₀,h₀,h1,h2⟩ := hrich
  let u := (∑ x ∈ D, m x) / 2 - m a
  have hu : 0 < u := sub_pos.mpr (room ha hSD (hG _ h₀) h1 h2 hm (hg _ h₀))
  let L := (D.erase a).filter (fun i => ({a,i} : Finset ℕ) ∈ F)
  have hc : 3 ≤ L.card := by
    have hsub : F ⊆ L.image (fun i => ({a,i} : Finset ℕ)) := by
      intro E hE
      obtain ⟨b,hb,rfl⟩ := edgeForm (haF _ hE) (hF _ hE).2
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_erase.mpr
        ⟨hb,(hF _ hE).1 (mem_insert_of_mem (mem_singleton_self b))⟩,hE⟩,rfl⟩
    exact hn.trans ((card_le_card hsub).trans card_image_le)
  let v : ℕ → ℝ := fun i => if i ∈ L then u else m i
  have hv : valid D S v := by
    constructor
    · intro i hi
      unfold v
      split
      · exact hu.le
      · exact hm.1 i hi
    · intro i hi
      unfold v
      split
      · exact hu
      · exact hm.2 i hi
  have hvbig : 3*u ≤ ∑ i ∈ D.erase a, v i := by
    calc
      _ ≤ (L.card : ℝ) * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hu.le
      _ = ∑ i ∈ L, v i := by
        rw [sum_congr (g := fun _ => u) rfl (fun i hi => show v i = u from ite_eq_left hi),
            sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i hi _ => hv.1 i (mem_erase.mp hi).2)
  obtain ⟨p,hpa,hpx,hbal⟩ := balanceCenter ha v u hu hvbig
  refine ⟨p,?_,?_,?_⟩
  · constructor
    · intro i hi
      by_cases e : i = a
      · exact e.symm ▸ hpa.le
      · rw [hpx i e]
        exact hv.1 i hi
    · intro i hi
      by_cases e : i = a
      · exact e.symm ▸ hpa
      · rw [hpx i e]
        exact hv.2 i hi
  · have stay (C : Finset ℕ) (hac : a ∈ C) (hmC : bal D C m)
        (hkeep : ∀ i ∈ C.erase a, v i = m i) : bal D C p := by
      rw [hbal C hac, sum_congr rfl hkeep]
      unfold u
      unfold bal at hmC
      linarith [sum_erase_add _ m hac]
    intro C hC
    by_cases h : a ∈ C
    · apply stay C h (hg C hC)
      intro i hi
      unfold v
      split
      · rename_i hl
        have he := (mem_filter.mp hl).2
        have hsum := hs _ he ⟨C,hC,insert_subset_iff.mpr
          ⟨h,singleton_subset_iff.mpr (mem_erase.mp hi).2⟩⟩
        unfold bal at hsum
        have hne := (mem_erase.mp hi).1
        rw [sum_insert (by simpa using hne.symm : a ∉ ({i} : Finset ℕ)),sum_singleton] at hsum
        unfold u
        linarith
      · rfl
    · apply (starComplement (hG _ hC)).mp
      apply stay (D \ C) (mem_sdiff.mpr ⟨ha,h⟩) ((starComplement (hG _ hC)).mpr (hg C hC))
      intro i hi
      apply ite_eq_right
      intro hl
      have he := (mem_filter.mp hl).2
      obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (hinter C hC _ he)
      simp only [mem_insert,mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact h hx
      · exact (mem_sdiff.mp (mem_erase.mp hi).2).2 hx
  · intro E hE
    obtain ⟨b,hb,rfl⟩ := edgeForm (haF _ hE) (hF _ hE).2
    have hL : b ∈ L := mem_filter.mpr ⟨mem_erase.mpr
      ⟨hb,(hF _ hE).1 (mem_insert_of_mem (mem_singleton_self b))⟩,hE⟩
    rw [hbal _ (haF _ hE),erase_insert (by simpa using hb.symm : a ∉ ({b} : Finset ℕ)),
      sum_singleton]
    exact ite_eq_left hL

end Joint69

namespace Joint69
open Finset

theorem joint (D S : Finset ℕ) (G F : Finset (Finset ℕ))
    (hSD : S ⊆ D) (hs : 5 ≤ S.card)
    (hG : ∀ C ∈ G, C ⊆ D)
    (hF : ∀ C ∈ F, C ⊆ D ∧ C.card = 2)
    (hloc : ∀ B ⊆ F, B.card ≤ 2 →
      ∃ m, valid D S m ∧ (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ B, bal D C m)
    (havoid : ∀ C ∈ G, 3 ≤ (S \ C).card)
    (hsmall : (G.filter fun C => (C ∩ S).card ≤ 2).card ≤ 2)
    (hrich : ∃ C ∈ G, 2 ≤ (C ∩ S).card ∧ 2 ≤ (S \ C).card) :
    ∃ m, valid D S m ∧ (∀ C ∈ G, bal D C m) ∧ ∀ C ∈ F, bal D C m := by
  by_cases hfew : F.card ≤ 2
  · exact hloc F (fun _ h => h) hfew
  have hcover {C E : Finset ℕ} {m : ℕ → ℝ} (hc : C ⊆ D) (he : E ⊆ D)
      (hm : valid D S m) (hb : bal D C m) (ha : bal D E m)
      (hd : Disjoint C E) : S \ C ⊆ E := by
    intro i hi
    obtain ⟨his,hic⟩ := mem_sdiff.mp hi
    by_contra hie
    have hsub : insert i (C ∪ E) ⊆ D := insert_subset (hSD his) (union_subset hc he)
    have hle : ∑ x ∈ insert i (C ∪ E), m x ≤ ∑ x ∈ D, m x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hm.1 x hx)
    rw [sum_insert (by simp [hic,hie]), sum_union hd] at hle
    unfold bal at hb ha
    linarith only [hb,ha,hle,hm.2 i his]
  have hi (C : Finset ℕ) (hc : C ∈ G) (E : Finset ℕ) (he : E ∈ F) :
      ¬ Disjoint C E := by
    intro hd
    obtain ⟨m,hm,hb,ha⟩ := hloc {E} (singleton_subset_iff.mpr he) (by simp)
    have hle := card_le_card (hcover (hG C hc) (hF E he).1 hm (hb C hc)
      (ha E (mem_singleton_self _)) hd)
    rw [(hF E he).2] at hle
    have := havoid C hc
    omega
  have hp (C : Finset ℕ) (hc : C ∈ F) (E : Finset ℕ) (he : E ∈ F)
      (hne : C ≠ E) : ¬ Disjoint C E := by
    intro hd
    have hsub : ({C,E} : Finset (Finset ℕ)) ⊆ F :=
      insert_subset hc (singleton_subset_iff.mpr he)
    obtain ⟨m,hm,_,hb⟩ := hloc _ hsub (by rw [card_eq_two.mpr ⟨C,E,hne,rfl⟩])
    have hle := card_le_card (hcover (hF C hc).1 (hF E he).1 hm (hb C (by simp))
      (hb E (by simp)) hd)
    have hr := card_sdiff_add_card_inter S C
    have hl := card_le_card (show S ∩ C ⊆ C from fun _ h => (mem_inter.mp h).2)
    rw [(hF E he).2] at hle
    rw [(hF C hc).2] at hl
    omega
  rcases OQ65.classify F (fun C hc => (hF C hc).2) hp with
    ⟨a,haF⟩ | ⟨T,ht3,hcov,hsub⟩
  · obtain ⟨C,hC⟩ := card_pos.mp (show 0 < F.card by omega)
    have ha := (hF C hC).1 (haF C hC)
    exact star D S G F a ha hSD hG hF haF (by omega) hloc hi hsmall hrich
  · have ht : T ⊆ D := by
      intro a hat
      obtain ⟨C,hC,hac⟩ := hcov a hat
      exact (hF C hC).1 hac
    have heq : F = T.powersetCard 2 := by
      apply eq_of_subset_of_card_le
      · exact fun C hc => mem_powersetCard.mpr ⟨hsub C hc,(hF C hc).2⟩
      · rw [card_powersetCard, ht3, show Nat.choose 3 2 = 3 by decide]
        omega
    exact triangle D S G F T hSD hs ht ht3 hG heq hloc hi hrich

end Joint69




namespace Joint69
open Finset OA07Frame OF05
noncomputable section
open scoped Classical

theorem merge (combine : JointRule) (sc : Direction) (rd : ReadEq)
    (p : Pattern) (hp : p ∈ patterns) (b : Bool) (H : Finset (Finset ℕ))
    (hH : ∀ C ∈ H, C ⊆ D ∧ C.card = 2)
    (loc : ∀ V ⊆ H, V.Nonempty → V.card ≤ 2 → realize b p.er p.flips.toFinset V)
    (h0 : ∃ V, realize b p.er p.flips.toFinset V) :
    realize b p.er p.flips.toFinset H := by
  let S := liveSet p b
  let d := realVec p.d
  let F := H.filter (fun C => lin D C d ≠ 0)
  obtain ⟨h5,havoid,hsmall,⟨C₀,hC₀,h2,h2'⟩,hmem⟩ := profile p hp
  obtain ⟨hinc,hSD⟩ := set_bounds p b
  have hsize : 5 ≤ S.card := h5.trans (card_le_card hinc)
  have hG (C) (hC : C ∈ layers p) : C ⊆ D := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hC
    exact inside i
  have hFH : F ⊆ H := filter_subset _ _
  have hloc : ∀ B ⊆ F, B.card ≤ 2 → ∃ m, valid D S m ∧
      (∀ C ∈ layers p, bal D C m) ∧ ∀ C ∈ B, bal D C m := by
    intro B hB hk
    rcases B.eq_empty_or_nonempty with rfl|hn
    · obtain ⟨V,hV⟩ := h0
      obtain ⟨m,hv,hg,_⟩ := local_bal sc rd p hp b V hV
      exact ⟨m,hv,hg,by simp⟩
    obtain ⟨m,hv,hg,hu⟩ := local_bal sc rd p hp b B (loc B (hB.trans hFH) hn hk)
    exact ⟨m,hv,hg,fun C hC => hu C hC (hH C (hFH (hB hC))).1 (mem_filter.mp (hB hC)).2⟩
  have sm : ((layers p).filter fun C => (C ∩ S).card ≤ 2).card ≤ 2 := by
    refine le_trans (card_le_card ?_) hsmall
    intro C hC
    obtain ⟨h1,h2a⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1,(card_le_card (inter_subset_inter (Finset.Subset.refl C) hinc)).trans h2a⟩
  have diff (C : Finset ℕ) : (supp p \ C).card ≤ (S \ C).card := by
    apply card_le_card
    intro x hx
    exact mem_sdiff.mpr ⟨hinc (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  obtain ⟨m,hm,hmg,hmf⟩ := combine D S (layers p) F hSD hsize hG
    (fun C hc => hH C (hFH hc)) hloc (fun C hC => (havoid C hC).trans (diff C)) sm
    ⟨C₀,hC₀,h2.trans (card_le_card (inter_subset_inter (Finset.Subset.refl C₀) hinc)),h2'.trans (diff C₀)⟩
  have hd : ∀ x ∈ D, d x ≠ 0 → x ∈ S := by
    intro x hx hdx
    exact hinc (mem_filter.mpr ⟨hx,fun h => hdx (by simp [d,realVec,h])⟩)
  obtain ⟨w,v,hw,hv,he,hlin⟩ := pert D S m d hSD hm hd
  have hdom (u : ℕ → ℝ) (hu : valid D S u) : dom b u := by
    unfold dom
    split
    · next h => exact fun x hx => hu.2 x (by simpa [S,liveSet,h] using hx)
    · refine ⟨hu.1,le_trans (by omega : 3 ≤ S.card) (card_le_card ?_)⟩
      exact fun x hx => mem_filter.mpr ⟨hSD hx,hu.2 x hx⟩
  obtain ⟨V,w₀,v₀,_,_,hne,_,hf,her⟩ := h0
  obtain ⟨c,hc,hd₀⟩ := sc p hp w₀ v₀ hne hf
  have hs (i : ℕ) : score w i = score v i ↔ score w₀ i = score v₀ i := by
    rw [← rd, ← rd, ← rd, ← rd]
    exact (hlin _ (inside i)).1.trans (transfer p w₀ v₀ hc hd₀ _).symm
  refine ⟨w,v,hdom w hw,hdom v hv,?_,?_,?_,her.imp_right (fun hh => mt (hs _).mp hh)⟩
  · intro hh
    apply hne
    intro x hx
    apply sub_eq_zero.mp
    change (w₀-v₀) x = 0
    rw [hd₀ x hx, show realVec p.d x = 0 from (he x hx).mp (hh x hx),mul_zero]
  · intro C hC
    rcases mem_union.mp hC with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      apply (hlin _ (inside i)).2
      by_cases heq : score w₀ i = score v₀ i
      · exact Or.inl ((hlin _ (inside i)).1.mp (by rw [rd,rd]; exact (hs i).mpr heq))
      · have hi' : i ∈ flips p.er w₀ v₀ := mem_filter.mpr ⟨hi,heq⟩
        rw [hf] at hi'
        exact Or.inr (hmg _ (mem_image_of_mem R hi'))
    · apply (hlin _ (hH C h).1).2
      exact or_iff_not_imp_left.mpr (fun hh => hmf C (mem_filter.mpr ⟨h,hh⟩))
  · rw [← hf]
    ext i
    simp only [flips,mem_filter,ne_eq,hs i]

theorem solve (comb : JointRule) (exp : Expose) (sc : Direction) (rd : ReadEq) : Goal := by
  intro b e he G H hH hn loc
  obtain ⟨C,hc⟩ := hn
  have hi := loc {C} (singleton_subset_iff.mpr hc) (singleton_nonempty _) (by simp)
  obtain ⟨p,hp,heq,hg⟩ := exp b e G {C} he hi
  subst e G
  exact merge comb sc rd p hp b H hH loc ⟨_,hi⟩

end
end Joint69

namespace Joint69
open Finset OA07Frame OF05
noncomputable section
open scoped Classical

theorem from_catalogue
    (catalog : ∀ (e : ℕ) (G : Finset ℕ), e < 180 → ∀ w v : ℕ → ℝ, dom false w → dom false v →
      ¬ (∀ x ∈ D, w x = v x) → (∀ i ∈ I.erase e, score w i ^ 2 = score v i ^ 2) →
      flips e w v = G → (e = 179 ∨ score w e ≠ score v e) →
      (e,G) ∈ (patterns.map fun p => (p.er,p.flips.toFinset)).toFinset)
    (rd : ReadEq) : Expose := by
  intro b e G H he hr
  obtain ⟨w,v,hw,hv,hn,heq,hf,he'⟩ := hr
  have dom' (w : ℕ → ℝ) (hw : dom b w) : dom false w := by
    cases b with
    | false => exact hw
    | true =>
      have hpos : ∀ x ∈ D, 0 < w x := hw
      refine ⟨fun x hx => (hpos x hx).le,?_⟩
      have h : D.filter (fun x => 0 < w x) = D := filter_true_of_mem hpos
      change 3 ≤ (D.filter fun x => 0 < w x).card
      rw [h,D,card_range]
      decide
  have hr' (i : ℕ) (hi : i ∈ I.erase e) : score w i ^ 2 = score v i ^ 2 := by
    rw [← rd,← rd]
    exact heq _ (mem_union_left _ (mem_image_of_mem R hi))
  have hh := catalog e G he w v (dom' w hw) (dom' v hv) hn hr' hf he'
  obtain ⟨p,hp,hk⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
  exact ⟨p,hp,Prod.mk.inj hk⟩

end
end Joint69
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.TriangleLogSaving.Oo01 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let hit := fun (p : (ℕ → ℝ) → Prop) (e : ℕ) (G : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∃ w v, p w ∧ p v ∧ ¬ eqD w v ∧
    (∀ C ∈ ((I.erase e).image r) ∪ H, (lin C w)^2 = (lin C v)^2) ∧
    ((I.erase e).filter fun i => lin (r i) w ≠ lin (r i) v) = G ∧
    (e = 179 ∨ lin (r e) w ≠ lin (r e) v)
let test := fun p => ∀ e ∈ Finset.range 180, ∀ G ∈ I.powerset, ∀ H ∈ cuts.powerset, H.Nonempty →
  (∀ V ∈ H.powerset, V.Nonempty → V.card ≤ 2 → hit p e G V) → hit p e G H
test pos ∧ test good) := by
  have hrow : ∀ i ∈ OA07Frame.I, OA07Frame.oldRow i = OA07Frame.R i :=
    fun _ hi => OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi)
  have hread : Joint69.ReadEq := fun w i => OA07Frame.readout w i
  have hscale : Joint69.Direction := by
    intro p hp w v hn hf
    exact OF05.scaled (w := w) (v := v) hp hn hf
  have expose : Joint69.Expose := by
    refine Joint69.from_catalogue ?_ hread
    intro e G he w v hw hv hn hs hf he'
    have h := OF01Proof.mem_P20_of_good (e := e) (G := G) (w := w) (v := v)
      he hw hv hn hs hf he'
    rw [OF05.catalogue] at h
    exact h
  have solution : Joint69.Goal := Joint69.solve Joint69.joint expose hscale hread
  intro D' I' tape' r' lin' pos' good' eqD' A' B' enc' old' cuts' hit' test'
  classical
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x
    rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hrow' : ∀ i ∈ OA07Frame.I, r' i = OA07Frame.R i := by
    intro i hi
    refine Eq.trans ?_ (hrow i hi)
    dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
    exact hflt _ _ _ _
  have hlin : ∀ U w, lin' U w = Joint69.lin OA07Frame.D U w := by
    intro U w
    dsimp only [lin', Joint69.lin, D', OA07Frame.D]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hs : ∀ i ∈ OA07Frame.I, ∀ w, lin' (r' i) w = OA07Frame.score w i := by
    intro i hi w
    rw [hlin, hrow' i hi, hread]
  have heq : ∀ (b : Bool) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ Joint69.dom b w) →
      ∀ (e : ℕ), e < 180 → ∀ G H, hit' p e G H ↔ Joint69.realize b e G H := by
    intro b p hp e he G H
    unfold hit' Joint69.realize
    refine exists_congr fun w => exists_congr fun v =>
      and_congr (hp w) (and_congr (hp v) (and_congr Iff.rfl
        (and_congr ?_ (and_congr ?_ ?_))))
    · refine forall_congr' fun C => imp_congr ?_ ?_
      · simp only [@Finset.mem_union, @Finset.mem_image, @Finset.mem_erase]
        refine or_congr ?_ Iff.rfl
        refine exists_congr fun i => and_congr_right fun hi => ?_
        rw [hrow' i hi.2]
      · rw [hlin, hlin]
    · apply iff_of_eq
      apply congrArg (fun L : Finset ℕ => L = G)
      ext i
      simp only [Joint69.flips, @Finset.mem_filter, @Finset.mem_erase]
      refine and_congr_right fun hi => ?_
      rw [hs i hi.2, hs i hi.2]
    · by_cases h : e = 179
      · exact iff_of_true (Or.inl h) (Or.inl h)
      have hi : e ∈ OA07Frame.I := Finset.mem_range.mpr (by omega)
      rw [hs e hi, hs e hi]
  have htest : ∀ (b : Bool) (p : (ℕ → ℝ) → Prop),
      (∀ w, p w ↔ Joint69.dom b w) → test' p := by
    intro b p hp e he G _ H hH hne hsub
    have he' := Finset.mem_range.mp he
    apply (heq b p hp e he' G H).mpr
    refine solution b e he' G H ?_ hne ?_
    · intro C hc
      have hm := Finset.mem_powerset.mp hH hc
      dsimp only [cuts'] at hm
      rw [@Finset.mem_filter] at hm
      exact Finset.mem_powersetCard.mp hm.1
    · intro V hv hn h2
      exact (heq b p hp e he' G V).mp (hsub V (Finset.mem_powerset.mpr hv) hn h2)
  refine ⟨htest true pos' (fun _ => Iff.rfl), htest false good' ?_⟩
  intro w
  simp only [good', Joint69.dom, Bool.false_eq_true, ↓reduceIte]
  refine and_congr Iff.rfl ?_
  exact iff_of_eq (congrArg (fun t : Finset ℕ => 3 ≤ t.card)
    (hflt D' (fun x => 0 < w x) _ _))
