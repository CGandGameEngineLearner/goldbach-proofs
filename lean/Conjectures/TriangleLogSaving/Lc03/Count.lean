import Conjectures.TriangleLogSaving.Lc03.Lower
import Conjectures.TriangleLogSaving.Lc03.Big
import Conjectures.TriangleLogSaving.Lc03.Small
import Conjectures.TriangleLogSaving.Lc03.Simple

open Finset
namespace BoolLC
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {P N : Finset α} {C : Finset ι} {x y : ι → Finset α} {a b : α → ℝ} {c : ℝ}

private def GoalCount (α ι : Type) [DecidableEq α] (s : ℕ) : Prop :=
  ∀ {P N : Finset α} {C : Finset ι} {x y : ι → Finset α} {a b : α → ℝ} {c : ℝ},
    P.card + N.card = s → Fam P N C x y a b c → N.card ≤ P.card → s ≤ 22 →
    C.card + 1 ≤ (P.card - N.card + 2) * 2 ^ N.card

omit [DecidableEq ι] in
private theorem cut (f : Fam P N C x y a b c)
    (hh : ∀ t < P.card + N.card, GoalCount α ι t)
    (hd : N.card + 2 ≤ P.card) (hs : P.card + N.card ≤ 22)
    (D : Finset ι) (h : D ⊆ C)
    (hm : ∀ i ∈ D, ∀ j ∈ D, ∃ k ∈ D, x k = x i ∩ x j ∧ y k = y i ∩ y j)
    (S T A B : Finset α) (hp : S ⊆ P) (hn : T ⊆ N)
    (hl : 0 < S.card + T.card) (hu : S.card ≤ 2)
    (ha : ∀ i ∈ D, x i ∩ S = A) (hb : ∀ i ∈ D, y i ∩ T = B) :
    D.card + 1 ≤ (P.card - S.card - (N.card - T.card) + 2) * 2 ^ (N.card - T.card) := by
  have h1 := card_sdiff_of_subset hp
  have h2 := card_sdiff_of_subset hn
  have h3 := card_le_card hp
  have h4 := card_le_card hn
  rw [← h1,← h2]
  exact hh ((P \ S).card + (N \ T).card) (by omega) rfl
    (f.restrict D h hm S T A B ha hb) (by omega) (by omega)

omit [DecidableEq ι] in
private theorem split_count (f : Fam P N C x y a b c)
    (hh : ∀ t < P.card + N.card, GoalCount α ι t)
    (hd : N.card + 2 ≤ P.card) (hs : P.card + N.card ≤ 22)
    (z : α) (hz : z ∈ N)
    (hc : 2 ≤ (down C P x y z).card + (up C P x y z).card) :
    C.card + 1 ≤ (P.card - N.card + 2) * 2 ^ N.card := by
  classical
  let r := min 2 (down C P x y z).card
  obtain ⟨S,hS,hSc⟩ := exists_subset_card_eq
    (show r ≤ (down C P x y z).card from min_le_right _ _)
  have hr : r ≤ 2 := min_le_left _ _
  obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq
    (show 2-r ≤ (up C P x y z).card by unfold r; omega)
  let D := C.filter fun i => z ∈ y i
  let E := C.filter fun i => z ∉ y i
  have ca := cut f hh hd hs D (filter_subset _ _) (by
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨k,hk,ek,rk⟩ := f.hc i hi j hj
    exact ⟨k,mem_filter.mpr ⟨hk,rk.symm ▸ mem_inter.mpr ⟨hi',hj'⟩⟩,ek,rk⟩)
    S {z} S {z} (hS.trans (filter_subset _ _)) (singleton_subset_iff.mpr hz)
    (by simp) (by omega) (by
      intro i hi; obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      exact inter_eq_right.mpr fun p hp => (mem_filter.mp (hS hp)).2 i hi hi') (by
      intro i hi; exact inter_eq_right.mpr (singleton_subset_iff.mpr (mem_filter.mp hi).2))
  have cb := cut f hh hd hs E (filter_subset _ _) (by
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,_⟩ := mem_filter.mp hj
    obtain ⟨k,hk,ek,rk⟩ := f.hc i hi j hj
    exact ⟨k,mem_filter.mpr ⟨hk,by rw [rk]; exact fun he => hi' (mem_inter.mp he).1⟩,ek,rk⟩)
    T {z} ∅ ∅ (hT.trans (filter_subset _ _)) (singleton_subset_iff.mpr hz)
    (by simp) (by omega) (by
      intro i hi; obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun p hp ht =>
        hi' ((mem_filter.mp (hT ht)).2 i hi hp))) (by
      intro i hi; exact disjoint_iff_inter_eq_empty.mp
        (disjoint_singleton_right.mpr (mem_filter.mp hi).2))
  have hc : D.card + E.card = C.card := card_filter_add_card_filter_not _
  rw [card_singleton] at ca cb
  have he := Nat.add_le_add ca cb
  rw [← add_mul, show P.card - S.card - (N.card-1) + 2 +
    (P.card - T.card - (N.card-1) + 2) = (P.card - N.card + 2)*2 by
      have := card_pos.mpr (show N.Nonempty from ⟨z,hz⟩)
      omega, mul_assoc, ← pow_succ'] at he
  have := card_pos.mpr (show N.Nonempty from ⟨z,hz⟩)
  rw [show N.card - 1 + 1 = N.card by omega] at he
  omega

private theorem count_by_size (α ι : Type) [DecidableEq α] [DecidableEq ι]
    (s : ℕ) : GoalCount α ι s := by
  classical
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro P N C x y a b c e f hd hs
    subst s
    by_cases he : P.card ≤ N.card + 1
    · have hb := f.basic
      rcases (show P.card = N.card ∨ P.card = N.card+1 by omega) with h|h
      · rw [h] at hb ⊢
        simpa [two_mul] using hb
      · rw [h,pow_succ] at hb
        rw [show P.card-N.card+2 = 3 by omega]
        omega
    have hgap : N.card + 2 ≤ P.card := by omega
    by_cases e : C.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp e, card_empty]
      exact Nat.succ_le_of_lt (by positivity)
    have pc (p) (hp : p ∈ P) (h : ¬ ((∃ i ∈ C, p ∈ x i) ∧ (∃ i ∈ C, p ∉ x i))) :
        C.card + 1 ≤ (P.card - N.card + 2) * 2 ^ N.card := by
      have fix : ∃ A, ∀ i ∈ C, x i ∩ {p} = A := by
        by_cases h1 : ∃ i ∈ C, p ∈ x i
        · exact ⟨{p},fun i hi => inter_eq_right.mpr (singleton_subset_iff.mpr
            (by by_contra hn; exact h ⟨h1,i,hi,hn⟩))⟩
        · exact ⟨∅,fun i hi => disjoint_iff_inter_eq_empty.mp
            (disjoint_singleton_right.mpr fun g => h1 ⟨i,hi,g⟩)⟩
      obtain ⟨A,hA⟩ := fix
      have q := cut f ih hgap hs C (Subset.refl _) f.hc {p} ∅ A ∅
        (singleton_subset_iff.mpr hp) (empty_subset _) (by simp) (by simp)
        hA (fun _ _ => inter_empty _)
      rw [card_singleton,card_empty,Nat.sub_zero] at q
      exact q.trans (Nat.mul_le_mul_right _ (by omega))
    by_cases hp : ∀ p ∈ P, (∃ i ∈ C, p ∈ x i) ∧ (∃ i ∈ C, p ∉ x i)
    case neg =>
      by_contra hh
      exact hp fun p ha => by by_contra h; exact hh (pc p ha h)
    have nc (p) (hp : p ∈ N) (h : ¬ ((∃ i ∈ C, p ∈ y i) ∧ (∃ i ∈ C, p ∉ y i))) :
        C.card + 1 ≤ (P.card - N.card + 2) * 2 ^ N.card := by
      have fix : ∃ B, ∀ i ∈ C, y i ∩ {p} = B := by
        by_cases h1 : ∃ i ∈ C, p ∈ y i
        · exact ⟨{p},fun i hi => inter_eq_right.mpr (singleton_subset_iff.mpr
            (by by_contra hn; exact h ⟨h1,i,hi,hn⟩))⟩
        · exact ⟨∅,fun i hi => disjoint_iff_inter_eq_empty.mp
            (disjoint_singleton_right.mpr fun g => h1 ⟨i,hi,g⟩)⟩
      obtain ⟨B,hB⟩ := fix
      have q := cut f ih hgap hs C (Subset.refl _) f.hc ∅ {p} ∅ B
        (empty_subset _) (singleton_subset_iff.mpr hp) (by simp) (by simp)
        (fun _ _ => inter_empty _) hB
      rw [card_singleton,card_empty,Nat.sub_zero] at q
      have hpos := card_pos.mpr (show N.Nonempty from ⟨p,hp⟩)
      apply q.trans
      calc
        _ ≤ ((P.card - N.card + 2) * 2) * 2 ^ (N.card - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = _ := by rw [mul_assoc, ← pow_succ', show N.card - 1 + 1 = N.card by omega]
    by_cases hn : ∀ p ∈ N, (∃ i ∈ C, p ∈ y i) ∧ (∃ i ∈ C, p ∉ y i)
    case neg =>
      by_contra hh
      exact hn fun p ha => by by_contra h; exact hh (nc p ha h)
    by_cases hh : ∀ z ∈ N, (down C P x y z).card + (up C P x y z).card ≤ 1
    case neg =>
      push Not at hh
      obtain ⟨z,hz,h⟩ := hh
      exact split_count f ih hgap hs z hz h
    have he : c = 0 ∨ c = 1 := by
      obtain ⟨i,hi,m⟩ := frame C e f.hc
      have hx : x i = ∅ := eq_empty_iff_forall_notMem.mpr fun p h => by
        obtain ⟨j,hj,hp⟩ := (hp p (f.hp i hi h)).2
        exact hp ((m j hj).1 h)
      have hy : y i = ∅ := eq_empty_iff_forall_notMem.mpr fun p h => by
        obtain ⟨j,hj,hn⟩ := (hn p (f.hn i hi h)).2
        exact hn ((m j hj).2 h)
      have h := f.hw i hi
      rw [hx,hy,sum_empty,sum_empty,add_zero,sub_zero] at h
      exact h
    obtain ⟨hw,g,hg,hm⟩ := f.simple (fun p z => (hp p z).1)
      (fun p z => (hn p z).1) hh he (by omega)
    by_cases hbig : N.card + 4 ≤ P.card
    · exact big_case P N C x y f.hp f.hn f.hi f.hc hw hbig (by omega)
    exact small_case P N C x y f.hp f.hn f.hi f.hc hw (by omega) g hg hm

theorem all_count : BoundAll := by
  intro α ι _ _ P N C x y a b c f hd hs
  exact count_by_size α ι _ rfl f hd hs

end BoolLC
