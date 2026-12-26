import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Choose
import Conjectures.TriangleLogSaving.Ow05.Clash
import Conjectures.TriangleLogSaving.Ow05.Digits
import Conjectures.TriangleLogSaving.Ow05.JoinNine
import Conjectures.TriangleLogSaving.Ow05.Positive
import Conjectures.TriangleLogSaving.Ow05.Space

/- WVDrop -/

namespace F.Cup
open Finset

def one (U : Finset ℕ) := ∀ i ∈ U, ∀ j ∈ U, tag i = tag j → tag i ≠ 1 → i = j
def few (U : Finset ℕ) := ¬(43 ∈ U.image tag ∧ 441 ∈ U.image tag ∧ 443 ∈ U.image tag)

theorem sample_zero {T : Finset ℕ} (t : inn T)
    (ht : Tested) {i : ℕ} (hi : i < 4777) (hz : tag i ≠ 0) (hg : tag i ≠ 1)
    (w : Sp T) : ev w (extra i) = 0 ↔ ev w (extra (tag i)) = 0 := by
  by_cases hf : flipFlag i = true
  · have h : ev w (extra i) = -ev w (extra (tag i)) := by
      rw [ev,ev,← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      have hh := t j j.property
      rw [scale hi ht hz hg hh.1 hh.2,ite_eq_left hf,Int.cast_neg,neg_mul]
    rw [h,neg_eq_zero]
  have h : ev w (extra i) = ev w (extra (tag i)) := by
    apply sum_congr rfl
    intro j _
    have hh := t j j.property
    rw [scale hi ht hz hg hh.1 hh.2,ite_eq_right hf]
  rw [h]

theorem representative {T S : Finset ℕ} (t : inn T) (ht : Tested) (rdy : ready S)
    (h : spansOn T (nz S)) :
    ∃ U ⊆ nz S, T.card ≤ U.card ∧ one U ∧ few U := by
  classical
  let p := (nz S).powerset.filter (spansOn T)
  have hp : (nz S) ∈ p := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨U,hu,hs⟩ := exists_min_image p card ⟨_,hp⟩
  obtain ⟨hu',hf⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp hu'
  have indep (i : ℕ) (hi : i ∈ U)
      (hh : ∀ w : Sp T, (∀ j ∈ U.erase i, ev w (extra j) = 0) → ev w (extra i) = 0) : False := by
    have sp : spansOn T (U.erase i) := by
      intro w hw
      apply hf w
      intro j hj
      by_cases he : j = i
      · subst j
        exact hh w hw
      exact hw _ (mem_erase.mpr ⟨he,hj⟩)
    exact (card_erase_lt_of_mem hi).not_ge (hs _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset i U).trans sub),sp⟩))
  have trn {i : ℕ} (hi : i ∈ U) (hn : tag i ≠ 1) :=
    sample_zero t ht (rdy.1 _ (mem_filter.mp (sub hi)).1) (mem_filter.mp (sub hi)).2 hn
  refine ⟨U, sub, by_rank hf, ?_, ?_⟩
  · intro i hi j hj he hn
    by_contra hc
    apply indep i hi
    intro w hw
    apply (trn hi hn w).mpr
    rw [he]
    exact (trn hj (he ▸ hn) w).mp (hw j (mem_erase.mpr ⟨Ne.symm hc,hj⟩))
  · rintro ⟨a,b,c⟩
    obtain ⟨i,hi,ti⟩ := mem_image.mp a
    obtain ⟨j,hj,tj⟩ := mem_image.mp b
    obtain ⟨k,hk,tk⟩ := mem_image.mp c
    apply indep k hk
    intro w hw
    have ei := (trn hi (by omega) w).mp
      (hw i (mem_erase.mpr ⟨fun e => by rw [e,tk] at ti; contradiction,hi⟩))
    have ej := (trn hj (by omega) w).mp
      (hw j (mem_erase.mpr ⟨fun e => by rw [e,tk] at tj; contradiction,hj⟩))
    rw [ti] at ei
    rw [tj] at ej
    apply (trn hk (by omega) w).mpr
    rw [tk]
    trans ev w (extra 43) + ev w (extra 441)
    · rw [ev,ev,ev,← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      obtain ⟨bnd,sel⟩ := t u u.property
      rw [table.2.2 u (good_axis bnd) sel,Int.cast_add,add_mul]
    rw [ei,ej,add_zero]
end F.Cup

/- WVRank -/

namespace F.Cup
open Finset
variable {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
variable (ht : Tested) (ha : Encodes H a) (hs : safe pos (B ∪ H))
include ht ha hs

theorem take_out {k e : ℕ} (hk : isTri k) (he : e ∈ H.image a)
    {A : Finset ℕ} (hA : ∀ i ∈ H.image a, i ≠ e → tag i ≠ 0 ∨ tr k i → i ∈ A) :
    spansOn (frame k) A := by
  obtain ⟨M,hM,rfl⟩ := mem_image.mp he
  intro w hw
  have hwk : within (frame k) := fun _ hj => frame_lt hj
  apply unique hwk
  apply safe_bound hs hk (mem_union_right B hM)
  · intro i hi hn _
    rw [show r i = paint (code i) from rfl,action hwk]
    exact zero_at w (fun j hj => frame_avoid hj hi hn)
  intro C hc hn
  have ix := ha.2 C hc
  rw [flip_at ix,action hwk]
  by_cases h : tag (a C) ≠ 0 ∨ tr k (a C)
  · exact hw _ (hA _ (mem_image_of_mem _ hc) (fun e => hn (ha.1 hc hM e)) h)
  push Not at h
  unfold isTri at hk
  exact zero_at w (quiet ix.1 ht h.1 (by omega) (by simpa using h.2))

theorem six {k : ℕ} (hk : isTri k) (rdy : ready (H.image a)) :
    6 ≤ (nz (H.image a)).card + (hits (H.image a) k).card := by
  let S := H.image a
  let A := nz S ∪ hits S k
  have req (e : ℕ) (he : e ∈ S) : 5 ≤ (A.erase e).card := by
    rw [← dim_data.1 k (good_tri hk)]
    apply by_rank
    apply take_out ht ha hs hk he
    intro i hi ne h
    refine mem_erase.mpr ⟨ne,?_⟩
    rcases h with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  obtain ⟨b,hb,_⟩ := rdy.2 0 (by decide)
  have base := (req b hb).trans (card_le_card (erase_subset b A))
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by omega)
  have hsub : A ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have low := req e (hsub he)
  rw [card_erase_of_mem he] at low
  have up : A.card ≤ (nz S).card + (hits S k).card := card_union_le _ _
  change 6 ≤ (nz S).card + (hits S k).card
  omega

theorem no_help {k l : ℕ} (hk : k < 4) (z : hits (H.image a) k = ∅)
    (hl : 4 ≤ l) (hl' : l < 16) (y : hits (H.image a) l = ∅) :
    spansOn (region k l) (nz (H.image a)) := by
  have r := dim_data.2.1 k (List.mem_range.mpr hk)
  have ll := good_er hl hl'
  have bound := inner (r.2 l ll).2
  have key := dim_data.2.2.1 l ll
  have mem : F.r (er l) ∈ B := mem_image_of_mem _ key.2.2
  intro w hw
  apply unique bound
  apply safe_bound hs (Or.inl hk) (mem_union_left _ mem)
  · intro i hi hn he
    rw [show F.r i = paint (code i) from rfl,action bound]
    apply zero_at
    intro j hj
    rcases mem_insert.mp hj with e|h
    · have eq : place j = er l := (congrArg place e).trans key.2.1
      apply table.2.1 i hi j (good_axis (bound j hj))
      exact fun h => he (congrArg F.r (h.trans eq))
    exact frame_avoid h hi hn
  intro C hc _
  have ix := ha.2 C hc
  rw [flip_at ix,action bound]
  have hx := mem_image_of_mem a hc
  by_cases h : tag (a C) = 0
  · apply zero_at
    intro j hj
    have miss (q : ℕ) (htq : hits (H.image a) q = ∅) : tr q (a C) = false := by
      by_contra! hq
      exact eq_empty_iff_forall_notMem.mp htq _ (mem_filter.mpr ⟨hx,by simpa using hq⟩)
    rcases mem_insert.mp hj with e|g
    · subst j
      exact quiet ix.1 ht h (by omega : l < 21) (miss l y) _ key.1
    exact quiet ix.1 ht h (by omega : k < 21) (miss k z) _ g
  exact hw _ (mem_filter.mpr ⟨hx,h⟩)
end F.Cup

/- WVFinal -/

namespace F.Cup
open Finset

theorem coded_bound (ht : Tested) {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (h : admissible H) (ha : Encodes H a) : 15 ≤ H.card := by
  have rdy := prep h ha
  have hs := h.2.2.2
  rw [← card_image_of_injOn ha.1]
  refine main_bound rdy (clear h ha) (fun k hk => six ht ha hs hk rdy) ?_ ?_
  · intro n m
    obtain ⟨e,he⟩ := card_eq_one.mp m
    have mem : e ∈ hits (H.image a) 3 := by rw [he]; exact mem_singleton_self _
    have bound : spansOn (frame 3) (nz (H.image a)) := by
      refine take_out ht ha hs (Or.inl (by decide : 3 < 4)) (mem_filter.mp mem).1 ?_
      intro i hi hn hu
      refine mem_filter.mpr ⟨hi,hu.resolve_right ?_⟩
      intro x
      have g : i ∈ hits (H.image a) 3 := mem_filter.mpr ⟨hi,x⟩
      rw [he] at g
      exact hn (mem_singleton.mp g)
    obtain ⟨U,hU,hb,oneU,_⟩ := representative (dim_data.2.1 3 (by decide)).1 ht rdy bound
    rw [dim_data.1 3 (by decide)] at hb
    have heq : U = nz (H.image a) := eq_of_subset_of_card_le hU (by omega)
    rw [heq] at oneU
    intro i hi j hj ti tj
    exact oneU i (mem_filter.mpr ⟨hi,by omega⟩) j (mem_filter.mpr ⟨hj,by omega⟩)
      (ti.trans tj.symm) (by omega)
  intro k hk z l hl hl' y
  obtain ⟨n,t⟩ := (dim_data.2.1 k (List.mem_range.mpr hk)).2 l (good_er hl hl')
  obtain ⟨U,hu,hb,ho,hf⟩ := representative t ht rdy (no_help ht ha hs hk z hl hl' y)
  rw [n] at hb
  exact ⟨U,hu,hb,ho,hf⟩
end F.Cup
