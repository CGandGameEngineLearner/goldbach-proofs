import Conjectures.TriangleLogSaving.Gc06.Scene
import Conjectures.TriangleLogSaving.Gc06.Space
import Conjectures.TriangleLogSaving.Gc06.Seed
import Conjectures.TriangleLogSaving.Gc06.Clasp

open Finset
open scoped Classical
noncomputable section
namespace TileC

variable {k : ℕ} {v : V k}

private theorem baseKey (v : V k) (d : ℤ) (hd : d = 0 ∨ d ∈ seed v.s ∪ allF v.s) :
    d ∈ keys v.s v.S := by
  refine mem_biUnion.mpr ⟨0, mem_insert_self .., mem_image.mpr ⟨d, ?_, zero_add _⟩⟩
  refine mem_insert.mpr (hd.imp_right ?_)
  intro h
  exact mem_union.mpr ((mem_union.mp h).imp_right (fun h' => mem_union_left _ h'))

private theorem inColors (s : Ix k → ℤ) (i : Fin 4) : full s i ⊆ allF s :=
  fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩

private theorem supportII {s : Ix k → ℤ} {F : Finset ℤ} (hf : F ⊆ seed s ∪ allF s)
    (x : ℤ) (hx : ii F x ≠ 0) : x ∈ seed s ∪ allF s := by
  apply hf
  by_contra hn
  simp [ii, hn] at hx

private theorem offMark {L R F : Finset ℤ} {z : ℤ}
    (ha : ∀ x ∈ L ∪ R, z-x ∉ F) : mark F L R z = 0 := by
  have aux (B : Finset ℤ) (h : B ⊆ L ∪ R) : ∑ x ∈ B, ii F (z-x) = 0 := by
    exact sum_eq_zero fun x hx => by simp [ii, ha x (h hx)]
  rw [mark, sig, aux L subset_union_left, aux R subset_union_right, sub_zero]

private theorem seedExact {z : ℤ} (hm : lamp (mark (seed v.s) v.L v.R z)) :
    ii v.X z = mark (seed v.s) v.L v.R z := by
  rcases hm with hm | hm
  · simp [ii, V.X, hm]
  have he : ∃ x ∈ v.Z, z-x ∈ seed v.s := by
    by_contra! hn
    have h0 := offMark (L := v.L) (R := v.R) hn
    exact zero_ne_one (h0.symm.trans hm)
  obtain ⟨x, hx, hz⟩ := he
  have hmem : z ∈ v.X := mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨z-x, hz, by omega⟩⟩, hm⟩
  simp [ii, hmem, hm]

private theorem nearby (h : Dry v) {z x : ℤ} (hx : x ∈ v.Z)
    (hz : z-x ∈ seed v.s ∪ allF v.s) :
    ∃ a ∈ v.origins, ∃ d ∈ keys v.s v.S, z = a+d := by
  obtain ⟨a, ha, b, hb, he⟩ := (spatial h).2.2.2.2.2.1 x hx
  refine ⟨a, ha, b+(z-x), mem_biUnion.mpr ⟨b, hb, mem_image.mpr ⟨z-x, ?_, rfl⟩⟩, by omega⟩
  exact mem_insert_of_mem (mem_union.mpr ((mem_union.mp hz).imp_right
    (fun h' => mem_union_left _ h')))

private theorem oneColor {s : Ix k → ℤ} (hs : UnitS s) (d : ℤ) :
    (∀ i, lamp (ii (full s i) d)) ∧ ∑ i, ii (full s i) d ≤ 1 := by
  refine ⟨fun i => by unfold ii; split <;> simp [lamp], ?_⟩
  by_cases h : ∃ i, d ∈ full s i
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [ii, hi]
    intro j _ hj
    have hn : d ∉ full s j := by
      intro hh
      obtain ⟨u, hu⟩ := full_iff.mp hi
      obtain ⟨w, hw⟩ := full_iff.mp hh
      exact hj (tip_eq hs (hw.symm.trans hu)).1
    simp [ii, hn]
  · push Not at h
    simp [ii, h]

private def Profile (v : V k) (z : ℤ) :=
    lamp (mark (seed v.s) v.L v.R z) ∧
    (∀ i : Fin 3, lamp (v.col i.castSucc z)) ∧
    (∑ i : Fin 3, v.col i.castSucc z) ≤ 2 ∧
    (lamp (v.col 3 z) ∨
      ((z = v.t (Sum.inr 0) ∨ z = v.t (Sum.inr 1)) ∧ v.col 3 z = 2))

private theorem smallProfile {z : ℤ} (hm : lamp (mark (seed v.s) v.L v.R z))
    (hc : (∀ i, lamp (v.col i z)) ∧ ∑ i, v.col i z ≤ 1) : Profile v z := by
  refine ⟨hm, fun i => hc.1 _, ?_, Or.inl (hc.1 _)⟩
  have hl := hc.2
  rw [Fin.sum_univ_castSucc] at hl
  rcases hc.1 (Fin.last 3) with h | h <;> linarith

theorem products {k : ℕ} {v : V k} (h : Dry v) :
    (∀ z, ii v.X z = mark (seed v.s) v.L v.R z) ∧
    (∀ a ∈ insert v.a v.plain, ∀ b ∈ seed v.s, a+b ∈ v.X) ∧
    (∀ z, (∀ i : Fin 3, lamp (v.col i.castSucc z)) ∧
      (∑ i : Fin 3, v.col i.castSucc z) ≤ 2 ∧
      (lamp (v.col 3 z) ∨ v.col 3 z = 2)) ∧
    (∀ z, v.col 3 z = 2 ↔ z = v.t (Sum.inr 0) ∨ z = v.t (Sum.inr 1)) ∧
    (∀ t : Fin 3, ∀ i : Fin 3, i ≠ t → v.col i.castSucc (v.t (Sum.inr t)) = 1) ∧
    (∀ j : Fin 4, ∀ i : Fin 4, v.col i (v.a + peak v.s j) = if i = j then 1 else 0) := by
  have hs := localize h (ii (seed v.s)) (supportII subset_union_left)
  have hc (i : Fin 4) := localize h (ii (full v.s i))
    (supportII ((inColors v.s i).trans subset_union_right))
  have orig (t : Fin 3) (i : Fin 4) :
      v.col i (v.t (.inr t)) = hot v.s i (clasp v.s t) ∅ 0 := by
    have hor := (hc i).2 (.inr t) 0 (baseKey v 0 (.inl rfl))
    rw [add_zero] at hor
    exact hor
  have prof (z : ℤ) : Profile v z := by
    by_cases hz : ∃ x ∈ v.Z, z-x ∈ seed v.s ∪ allF v.s
    · obtain ⟨x, hx, hz⟩ := hz
      obtain ⟨a, ha, d, hd, rfl⟩ := nearby h hx hz
      by_cases hb : a ∈ insert v.a v.plain
      · apply smallProfile
        · rw [mark, hs.1 a hb d hd]
          unfold ii
          split <;> simp [lamp]
        · have he (i : Fin 4) : v.col i (a+d) = ii (full v.s i) d := (hc i).1 a hb d hd
          simp_rw [he]
          exact oneColor h.hs d
      have hj : a ∈ univ.image v.t := by
        rcases mem_insert.mp ha with h' | h'
        · exact (hb (mem_insert.mpr (.inl h'))).elim
        exact (mem_union.mp h').resolve_left (fun hp => hb (mem_insert_of_mem hp))
      obtain ⟨j, _, rfl⟩ := mem_image.mp hj
      cases j with
      | inl m =>
        apply smallProfile
        · rw [mark, hs.2 (.inl m) d hd]
          exact seedMask h.hs m d
        · have he (i : Fin 4) :
              v.col i (v.t (.inl m)+d) = hot v.s i (nbs v.s m) {0} d :=
            (hc i).2 (.inl m) d hd
          simp_rw [he]
          exact (mask h.hs m).2.2 d
      | inr t =>
        have he (i : Fin 4) : v.col i (v.t (.inr t)+d) = hot v.s i (clasp v.s t) ∅ d :=
          (hc i).2 (.inr t) d hd
        unfold Profile
        simp_rw [he]
        obtain ⟨hl, hr, hm⟩ := (claspFacts h.hs t).1 d
        refine ⟨?_, hl, hr, hm.imp_right ?_⟩
        · rw [mark, hs.2 (.inr t) d hd]
          exact seedClasp h.hs t d
        · rintro ⟨rfl, ht, hh⟩
          refine ⟨?_, hh⟩
          rw [add_zero]
          rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp
    · push Not at hz
      have he (i : Fin 4) : v.col i z = 0 := offMark (L := v.L) (R := v.R)
        (fun x hx hy => hz x hx (mem_union_right _ (inColors v.s i hy)))
      apply smallProfile
      · rw [offMark (fun x hx hy => hz x hx (mem_union_left _ hy))]
        simp [lamp]
      · simp [he, lamp]
  have eqX (z : ℤ) := seedExact (prof z).1
  refine ⟨eqX, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    have e := eqX (a+b)
    rw [mark, hs.1 a ha b (baseKey v b (.inr (mem_union_left _ hb)))] at e
    by_contra hn
    simp [ii, hn, hb] at e
  · intro z
    obtain ⟨_, hl, hr, hd⟩ := prof z
    exact ⟨hl, hr, hd.imp_right And.right⟩
  · intro z
    constructor
    · intro he
      rcases (prof z).2.2.2 with hl | hh
      · simp [lamp, he] at hl
      exact hh.1
    · rintro (rfl | rfl)
      · rw [orig]
        exact (claspFacts h.hs 0).2.2 (by decide)
      · rw [orig]
        exact (claspFacts h.hs 1).2.2 (by decide)
  · intro t i hi
    rw [orig]
    exact (claspFacts h.hs t).2.1 i hi
  · intro j i
    have hj : peak v.s j ∈ full v.s j := full_iff.mpr ⟨fun _ => true, rfl⟩
    have hk := baseKey v _ (.inr (mem_union_right _ (inColors v.s j hj)))
    rw [V.col, hot, mark, (hc i).1 v.a (mem_insert_self ..) _ hk]
    by_cases h' : i = j
    · subst i
      simp [ii, hj]
    have hn : peak v.s j ∉ full v.s i := by
      intro hm
      obtain ⟨u, hu⟩ := full_iff.mp hm
      exact h' (tip_eq h.hs hu.symm).1
    simp [ii, hn, h']

end TileC
