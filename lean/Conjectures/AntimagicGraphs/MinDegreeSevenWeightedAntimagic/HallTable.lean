import Mathlib

/-!
The finite-group difference theorem of Marshall Hall, Jr.,
A combinatorial problem on abelian groups, Proc. Amer. Math. Soc. 3 (1952),
584–587. The two-hole construction is expressed here by a decreasing set S.
Outside S all rows are settled. The rule excluding a return to a settled
row is kept as an invariant, so the induction needs no history of the walk.
-/

namespace WAM.Hall

variable {Y G : Type} [DecidableEq Y] [AddCommGroup G]

/-- If only two rows of the difference table remain open, their total
    determines the last entry once one entry has been placed. -/
theorem fill_two (B : Y → G) (K : G) (q : Y) (S : Finset Y)
    (A C : Y ≃ G) (p : Y) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hK : A p + A q + B q = K)
    (hbal : K + B p = C p + C q)
    (hrow : ∀ j, j ≠ p → j ≠ q → A j + B j = C j)
    (hnew : ∀ r ∉ S, ∀ z ∈ S, z ≠ p → A r + C z ≠ K) :
    ∃ A' C' : Y ≃ G, ∀ j, A' j + B j = C' j := by
  induction S using Finset.strongInductionOn generalizing A C p with
  | _ S ih =>
    let x := A.symm (K - C q)
    have hx : A x + C q = K := by simp [x]
    have hxS : x ∈ S := by_contra fun h => hnew x h q hq hpq.symm hx
    have hxp : A x + B p = C p := by
      apply add_right_cancel (b := C q)
      rw [← hbal, ← hx]
      abel
    by_cases h1 : x = p
    · rw [h1] at hx hxp
      refine ⟨A, C, fun j => ?_⟩
      by_cases hj : j = p
      · exact hj.symm ▸ hxp
      by_cases hj' : j = q
      · subst j
        apply add_left_cancel (a := A p)
        rw [← add_assoc, hK, hx]
      exact hrow _ hj hj'
    let A' := (Equiv.swap p x).trans A
    have hAp : A' p = A x := by simp [A']
    have hAx : A' x = A p := by simp [A']
    have hAr (j : Y) (hjp : j ≠ p) (hjx : j ≠ x) : A' j = A j := by
      simp [A', Equiv.swap_apply_of_ne_of_ne hjp hjx]
    by_cases h2 : x = q
    · refine ⟨A', C, fun j => ?_⟩
      by_cases hj : j = p
      · subst j
        rw [hAp, hxp]
      by_cases hj' : j = q
      · subst j
        rw [show A' q = A p from h2 ▸ hAx]
        apply add_left_cancel (a := A q)
        rw [← add_assoc, add_comm (A q) (A p), hK, ← hx, h2]
      rw [hAr j hj (by simpa [h2] using hj'), hrow _ hj hj']
    let C' := (Equiv.swap q x).trans C
    have hCq : C' q = C x := by simp [C']
    have hCx : C' x = C q := by simp [C']
    have hCr (j : Y) (hjq : j ≠ q) (hjx : j ≠ x) : C' j = C j := by
      simp [C', Equiv.swap_apply_of_ne_of_ne hjq hjx]
    apply ih (S.erase p) (Finset.erase_ssubset hp) A' C' x
      (Finset.mem_erase.mpr ⟨h1, hxS⟩) (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩) h2
    · rw [hAx, hAr _ hpq.symm (Ne.symm h2), hK]
    · rw [hCx, hCq, ← hx, ← hrow x h1 h2]
      abel
    · intro j hjx hjq
      by_cases hj : j = p
      · subst j
        rw [hAp, hCr _ hpq (Ne.symm h1), hxp]
      rw [hAr _ hj hjx, hCr _ hjq hjx, hrow _ hj hjq]
    · intro r hr z hz hzx
      obtain ⟨hzp, hzS⟩ := Finset.mem_erase.mp hz
      by_cases hrp : r = p
      · subst r
        rw [hAp, ← hx, hCx.symm]
        exact fun he => hzx (C'.injective (add_left_cancel he))
      have hrS : r ∉ S := fun h => hr (Finset.mem_erase.mpr ⟨hrp, h⟩)
      have hrx : r ≠ x := fun e => hrS (e.symm ▸ hxS)
      rw [hAr _ hrp hrx]
      by_cases hzq : z = q
      · rw [hzq, hCq]
        exact hnew r hrS x hxS h1
      rw [hCr _ hzq hzx]
      exact hnew r hrS z hzS hzp

variable [Fintype Y]

lemma prescribed (B : Y → G) (E : Y ≃ G) (q : Y) (s : Finset Y) (hq : q ∉ s) :
    ∃ A C : Y ≃ G, ∀ j ∈ s, A j + B j = C j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨E, E, by simp⟩
  | @insert p s hp ih =>
    have hpq : p ≠ q := by
      intro he
      exact hq (he ▸ Finset.mem_insert_self p s)
    have hqs : q ∉ s := fun h => hq (Finset.mem_insert_of_mem h)
    obtain ⟨A, C, hAC⟩ := ih hqs
    let K := C p + C q - B p
    let D := fun j => if j = p then B p else if j = q then K - (A p + A q) else C j - A j
    have hK : A p + A q + D q = K := by simp [D, hpq.symm]
    have hbal : K + D p = C p + C q := by simp [D, K]
    have hr (j : Y) (hjp : j ≠ p) (hjq : j ≠ q) : A j + D j = C j := by
      simp [D, hjp, hjq]
    obtain ⟨A', C', hh⟩ := fill_two D K q Finset.univ A C p (Finset.mem_univ _)
      (Finset.mem_univ _) hpq hK hbal hr (by simp)
    refine ⟨A', C', fun j hj => ?_⟩
    rw [← hh j]
    rcases Finset.mem_insert.mp hj with he|hs
    · subst j
      simp [D]
    · have hjp : j ≠ p := fun he => hp (he ▸ hs)
      have hjq : j ≠ q := fun he => hqs (he ▸ hs)
      rw [show B j = D j from add_left_cancel ((hAC j hs).trans (hr j hjp hjq).symm)]

/-- Hall's theorem with a distinguished entry whose difference is free. -/
theorem all_but_one (B : Y → G) (E : Y ≃ G) (q : Y) :
    ∃ A C : Y ≃ G, ∀ j, j ≠ q → A j + B j = C j := by
  obtain ⟨A, C, h⟩ := prescribed B E q (Finset.univ.erase q) (by simp)
  exact ⟨A, C, fun j hj => h j (by simp [hj])⟩

/-- Marshall Hall's difference theorem. -/
theorem differences [Fintype G] (B : Y → G) (E : Y ≃ G) (hB : ∑ j, B j = 0) :
    ∃ A C : Y ≃ G, ∀ j, C j - A j = B j := by
  let q := E.symm 0
  obtain ⟨A, C, h⟩ := all_but_one B E q
  have he (j : Y) (hj : j ≠ q) : C j - A j = B j := sub_eq_iff_eq_add'.mpr (h j hj).symm
  refine ⟨A, C, fun j => ?_⟩
  by_cases hj : j = q
  · subst j
    have hs : ∑ x, (C x - A x - B x) = 0 := by
      rw [Finset.sum_sub_distrib, hB, Finset.sum_sub_distrib]
      have ha : ∑ x, A x = ∑ x : G, x := Equiv.sum_comp A id
      have hc : ∑ x, C x = ∑ x : G, x := Equiv.sum_comp C id
      rw [ha, hc, sub_self, sub_zero]
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _) (fun i _ hi => sub_eq_zero.mpr (he i hi))] at hs
    exact sub_eq_zero.mp hs
  · exact he j hj

end WAM.Hall
