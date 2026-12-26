import Conjectures.TriangleLogSaving.Oy02.Defs

namespace F.OX
open Finset Probe
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
abbrev Rows := Finset (Finset ℕ)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
abbrev Signal := ℕ → ℝ

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma lin_sub (U : Finset ℕ) (w v : Signal) :
    lin U (fun x => w x - v x) = lin U w - lin U v := by
  unfold lin
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  split <;> ring

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma lin_add (U : Finset ℕ) (w v : Signal) :
    lin U (fun x => w x + v x) = lin U w + lin U v := by
  unfold lin
  rw [← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  split <;> ring

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma lin_scale (U : Finset ℕ) (t : ℝ) (w : Signal) :
    lin U (fun x => t * w x) = t * lin U w := by
  unfold lin
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  split <;> ring

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma lin_total (U : Finset ℕ) (A : Rows) (g : Finset ℕ → Signal) :
    lin U (fun x => ∑ V ∈ A, g V x) = ∑ V ∈ A, lin U (g V) := by
  unfold lin
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun x hx => ?_
  by_cases e : x ∈ U <;> simp [e]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma fixedObs {H : Rows} {C : Finset ℕ} (hc : C ∈ H) (hn : C ∉ act H)
    {d : Signal} (hd : ∀ U ∈ B, lin U d = 0) : lin C d = 0 := by
  by_contra he
  exact hn (mem_filter.mpr ⟨hc,d,hd,he⟩)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem unitObs {H : Rows} (ht : ten H) (hf : fullRank (B ∪ H))
    {C : Finset ℕ} (hc : C ∈ act H) :
    ∃ d : Signal, ∀ U ∈ B ∪ H, lin U d = if U = C then 1 else 0 := by
  have det : detects := fun {_ _} hx => live_axis hx
  have n := (upper_rows det H ht).1
  have small : ((act H).erase C).card < 2 := by
    rw [card_erase_of_mem hc]
    omega
  have loss : ¬ fullRank (B ∪ (act H).erase C) :=
    fun h => (not_lt_of_ge (live_min h)) small
  unfold fullRank at loss
  obtain ⟨d,h⟩ := not_forall.mp loss
  obtain ⟨hd,hn⟩ := not_imp.mp h
  have hb : ∀ U ∈ B, lin U d = 0 := fun U hu => hd _ (mem_union_left _ hu)
  have off (U : Finset ℕ) (hu : U ∈ B ∪ H) (he : U ≠ C) : lin U d = 0 := by
    rcases mem_union.mp hu with hu|hu
    · exact hb U hu
    by_cases ha : U ∈ act H
    · exact hd U (mem_union_right _ (mem_erase.mpr ⟨he,ha⟩))
    exact fixedObs hu ha hb
  have nz : lin C d ≠ 0 := by
    intro e
    apply hn
    apply hf d
    intro U hu
    by_cases u : U = C
    · exact u.symm ▸ e
    exact off U hu u
  refine ⟨fun x => (lin C d)⁻¹ * d x,?_⟩
  intro U hu
  rw [lin_scale]
  by_cases e : U = C
  · rw [e,if_pos rfl,inv_mul_cancel₀ nz]
  rw [if_neg e,off U hu e,mul_zero]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma dominate {m : Signal} (hm : pos m) (d : Signal) :
    ∃ t : ℝ, ∀ x ∈ D, |d x| < t * m x := by
  refine ⟨(∑ x ∈ D, |d x| / m x) + 1,?_⟩
  intro x hx
  have hle : |d x| / m x ≤ ∑ y ∈ D, |d y| / m y :=
    single_le_sum (f := fun y => |d y| / m y)
      (fun y hy => div_nonneg (abs_nonneg _) (hm y hy).le) hx
  exact (div_lt_iff₀ (hm x hx)).mp (hle.trans_lt (lt_add_one _))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem realize {H S : Rows} (he : S.Nonempty) (sub : S ⊆ B ∪ H)
    {m d : Signal} (hm : pos m) (hflat : ∀ U ∈ S, lin U m = 0)
    (hd : ∀ U ∈ B ∪ H, lin U d ≠ 0 ↔ U ∈ S) :
    exactSet (B ∪ H) S := by
  obtain ⟨t,ht'⟩ := dominate hm d
  let w := fun x => t * m x + d x
  let v := fun x => t * m x - d x
  have changes (U : Finset ℕ) (hu : U ∈ B ∪ H) : lin U w ≠ lin U v ↔ U ∈ S := by
    rw [← hd U hu]
    unfold w v
    rw [lin_add,lin_sub]
    constructor
    · intro h hz
      exact h (by rw [hz,add_zero,sub_zero])
    intro h hz
    exact h (by linarith only [hz])
  refine ⟨w,v,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact neg_lt_iff_pos_add'.mp (abs_lt.mp (ht' x hx)).1
  · intro x hx
    exact sub_pos.mpr (abs_lt.mp (ht' x hx)).2
  · intro h
    obtain ⟨U,hu⟩ := he
    apply (changes U (sub hu)).mpr hu
    exact sum_congr rfl fun x hx => by rw [h x hx]
  · intro U hu
    by_cases e : U ∈ S
    · unfold w v
      rw [lin_add,lin_sub,lin_scale,hflat U e,mul_zero]
      ring
    exact congrArg (fun z : ℝ => z^2) (not_ne_iff.mp (mt (changes U hu).mp e))
  · ext U
    rw [diff,mem_filter]
    exact ⟨fun h => (changes U h.1).mp h.2,fun h => ⟨sub h,(changes U (sub h)).mpr h⟩⟩

/- Correct any signal on the two active rows without changing other readings. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem correction {H : Rows} (ht : ten H) (hf : fullRank (B ∪ H)) (d : Signal) :
    ∃ z : Signal, ∀ U ∈ B ∪ H, lin U z = if U ∈ act H then 0 else lin U d := by
  choose! g hg using (fun C (hc : C ∈ act H) => unitObs ht hf hc)
  let v := fun x => ∑ C ∈ act H, lin C d * g C x
  refine ⟨fun x => d x - v x,?_⟩
  intro U hu
  have sumEq : lin U v = ∑ C ∈ act H, if U = C then lin C d else 0 := by
    refine (lin_total U (act H) (fun C x => lin C d * g C x)).trans ?_
    refine sum_congr rfl fun C hc => ?_
    rw [lin_scale,hg C hc U hu]
    split <;> simp
  rw [lin_sub,sumEq,sum_ite_eq]
  split <;> simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem transfer {k i j u v : ℕ} (hk : k ∈ range 12) (ht : ten (deck k i j u v))
    (hf : fullRank (B ∪ deck k i j u v)) {S : Rows}
    (ne : S.Nonempty) (hs : S ∈ together (deck 7 i j u v)) :
    exactSet (B ∪ deck k i j u v) S := by
  obtain ⟨hp,w,y,hw,hy,_,sameM,he⟩ := mem_filter.mp hs
  have sub := (mem_powersetCard.mp hp).1
  let m := fun x => w x + y x
  let d := fun x => w x - y x
  have flat (U : Finset ℕ) (hu : U ∈ S) : lin U m = 0 := by
    rw [← he] at hu
    obtain ⟨mem,hn⟩ := mem_filter.mp hu
    have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp (sameM U mem)).resolve_left hn
    unfold m
    rw [lin_add,neg,neg_add_cancel]
  obtain ⟨z,hz⟩ := correction ht hf d
  refine realize (d := z) ne (sub.trans subset_union_left)
    (fun x hx => add_pos (hw x hx) (hy x hx)) flat ?_
  intro U hu
  rw [hz U hu]
  by_cases h : U ∈ act (deck k i j u v)
  · have miss : U ∉ S := fun us =>
      (mem_filter.mp (ht.1 (mem_filter.mp h).1)).2.1.2.1 (sub us)
    simp [h,miss]
  have mem : U ∈ M₀ ∪ deck 7 i j u v := by
    rcases mem_union.mp hu with a|a
    · exact mem_union_left _ (mem_union_left _ a)
    rcases mem_union.mp a with c|c
    · have det : detects := fun {_ _} hx => live_axis hx
      rw [← sample_act det (mem_range.mp hk)] at c
      exact (h (mem_filter.mpr ⟨a,(mem_filter.mp c).2⟩)).elim
    exact mem_union_right _ (mem_union_right _ c)
  rw [if_neg h,← he,diff,mem_filter,and_iff_right mem]
  unfold d
  rw [lin_sub,sub_ne_zero]

end F.OX
