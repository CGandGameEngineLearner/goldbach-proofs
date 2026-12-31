import Conjectures.TriangleLogSaving.Gc06.Local

open Finset
open scoped Classical
noncomputable section
namespace TileC

variable {k : ℕ} {s : Ix k → ℤ} {t : Fin 3}

private def spots (s : Ix k → ℤ) (t : Fin 3) (i : Fin 4) (z : ℤ) :=
  (clasp s t).filter fun x => z-x ∈ full s i

private theorem tallySpots (s : Ix k → ℤ) (t : Fin 3) (i : Fin 4) (z : ℤ) :
    hot s i (clasp s t) ∅ z = ((spots s t i z).card : ℝ) := by
  simp [hot, mark, sig, ii, spots]

private theorem describe {x : ℤ} (hx : x ∈ clasp s t) :
    ∃ (j : Fin 4) (b : Bool), x = tip s j (fun _ => b) ∧
      j ≠ t.castSucc ∧ (b = true → j = 3) ∧ (j = 3 → t ≠ 2) := by
  have neg (j : Fin 4) : -peak s j = tip s j (fun _ => false) :=
    (tip_neg s j (fun _ => true)).symm
  fin_cases t <;> simp [clasp] at hx
  · rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, false, neg _, by decide⟩
    · exact ⟨2, false, neg _, by decide⟩
    · exact ⟨3, true, rfl, by decide⟩
    · exact ⟨3, false, neg _, by decide⟩
  · rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, false, neg _, by decide⟩
    · exact ⟨2, false, neg _, by decide⟩
    · exact ⟨3, true, rfl, by decide⟩
    · exact ⟨3, false, neg _, by decide⟩
  · rcases hx with rfl | rfl
    · exact ⟨0, false, neg _, by decide⟩
    · exact ⟨1, false, neg _, by decide⟩

private theorem readPair (hs : UnitS s) {i j l m : Fin 4} {a b c d : Face k}
    (h : tip s i a + tip s j b = tip s l c + tip s m d) :
    wave i a + wave j b = wave l c + wave m d := by
  have small (u v : Fin 4) (e f : Face k) (p : Ix k) :
      |(wave u e + wave v f) p| ≤ 16 := by
    exact (abs_add_le _ _).trans ((add_le_add (wave_abs _ _ p) (wave_abs _ _ p)).trans
      (by decide))
  apply coords hs (small _ _ _ _) (small _ _ _ _)
  simpa only [enc_add, enc_wave] using h

private theorem bitNe (a : Bool) : bit a ≠ 0 := by cases a <;> decide

private theorem collision (hs : UnitS s) {i : Fin 4} {z x y : ℤ}
    (hx : x ∈ spots s t i z) (hy : y ∈ spots s t i z) (hne : x ≠ y) :
    i = 3 ∧ z = 0 ∧ t ≠ 2 := by
  obtain ⟨hx, hpx⟩ := mem_filter.mp hx
  obtain ⟨hy, hpy⟩ := mem_filter.mp hy
  obtain ⟨j, b, rfl, _, hb, ht⟩ := describe hx
  obtain ⟨l, c, rfl, _, hc, _⟩ := describe hy
  obtain ⟨u, hu⟩ := full_iff.mp hpx
  obtain ⟨v, hv⟩ := full_iff.mp hpy
  have hw := readPair hs ((sub_eq_iff_eq_add.mp hu).symm.trans (sub_eq_iff_eq_add.mp hv))
  have hji : j = i := by
    by_contra h
    have eq := congrFun hw (j, none)
    by_cases h' : j = l
    · subst l
      simp [wave, h] at eq
      exact hne (by rw [bit_inj eq])
    · simp [wave, h, h', bitNe] at eq
  subst j
  have hli : l = i := by
    by_contra h
    have eq := congrFun hw (l, none)
    simp [wave, h] at eq
    exact bitNe c eq.symm
  subst l
  have hbc : b ≠ c := fun h => hne (by rw [h])
  have hi : i = 3 := by cases b <;> cases c <;> simp_all only [Bool.false_eq_true,
      ne_eq, not_true_eq_false, true_implies, IsEmpty.forall_iff]
  refine ⟨hi, ?_, ht hi⟩
  have hu' : u = (fun _ => !b) := by
    funext p
    have eq := congrFun hw (i,p)
    simp only [Pi.add_apply, wave, ite_true] at eq
    revert eq hbc
    cases b <;> cases c <;> cases u p <;> cases v p <;> decide
  rw [hu', tip_neg s i (fun _ => b)] at hu
  omega

private theorem noTriple (hs : UnitS s) (t : Fin 3) (z : ℤ) :
    ¬ ∀ i : Fin 3, (spots s t i.castSucc z).Nonempty := by
  intro hall
  obtain ⟨x, hx⟩ := hall t
  obtain ⟨hx, hpx⟩ := mem_filter.mp hx
  obtain ⟨j, b, rfl, hj, _, _⟩ := describe hx
  obtain ⟨u, hu⟩ := full_iff.mp hpx
  obtain ⟨l, hlt⟩ := (show ∀ a : Fin 3, ∃ l : Fin 3, l.castSucc ≠ a.castSucc
    by decide) t
  obtain ⟨y, hy⟩ := hall l
  obtain ⟨hy, hpy⟩ := mem_filter.mp hy
  obtain ⟨m, c, rfl, hm, _, _⟩ := describe hy
  obtain ⟨v, hv⟩ := full_iff.mp hpy
  have hw := readPair hs ((sub_eq_iff_eq_add.mp hu).symm.trans (sub_eq_iff_eq_add.mp hv))
  have eq := congrFun hw (t.castSucc, none)
  simp [wave, hj.symm, hlt.symm, hm.symm, bitNe] at eq

private theorem third (hs : UnitS s) (ht : t ≠ 2) : hot s 3 (clasp s t) ∅ 0 = 2 := by
  have hh : spots s t 3 0 = {peak s 3, -peak s 3} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hpx⟩ := mem_filter.mp hx
      obtain ⟨j, b, rfl, _, _, _⟩ := describe hx
      obtain ⟨v, hv⟩ := full_iff.mp hpx
      rw [zero_sub, ← tip_neg] at hv
      have hj := (tip_eq hs hv).1
      subst j
      cases b
      · exact mem_insert.mpr (.inr (mem_singleton.mpr (tip_neg s 3 (fun _ => true))))
      · exact mem_insert_self ..
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · apply mem_filter.mpr
        refine ⟨?_, full_iff.mpr ⟨fun _ => false, ?_⟩⟩
        · fin_cases t <;> simp [clasp] at ht ⊢
        · rw [zero_sub]
          exact (tip_neg s 3 (fun _ => true)).symm
      · obtain rfl := mem_singleton.mp hx
        apply mem_filter.mpr
        refine ⟨?_, full_iff.mpr ⟨fun _ => true, ?_⟩⟩
        · fin_cases t <;> simp [clasp] at ht ⊢
        · simp [peak]
  have ne : peak s 3 ≠ -peak s 3 := by
    intro e
    unfold peak at e
    rw [← tip_neg] at e
    have := congrFun (tip_eq hs e).2 none
    contradiction
  rw [tallySpots, hh]
  simp [ne]

private theorem simpleSpots (hs : UnitS s) (t : Fin 3) (i : Fin 3) (z : ℤ) :
    (spots s t i.castSucc z).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  by_contra hn
  have := (collision hs hx hy hn).1
  exact (show ∀ j : Fin 3, j.castSucc ≠ 3 by decide) i this

private theorem lowLamp {n : ℕ} (hn : n ≤ 1) : lamp (n : ℝ) := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [lamp]

theorem claspFacts {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) (t : Fin 3) :
    (∀ z, (∀ i : Fin 3, lamp (hot s i.castSucc (clasp s t) ∅ z)) ∧
      (∑ i : Fin 3, hot s i.castSucc (clasp s t) ∅ z) ≤ 2 ∧
      (lamp (hot s 3 (clasp s t) ∅ z) ∨
        (z = 0 ∧ t ≠ 2 ∧ hot s 3 (clasp s t) ∅ z = 2))) ∧
    (∀ i : Fin 3, i ≠ t → hot s i.castSucc (clasp s t) ∅ 0 = 1) ∧
    (t ≠ 2 → hot s 3 (clasp s t) ∅ 0 = 2) := by
  refine ⟨fun z => ⟨?_, ?_, ?_⟩, ?_, third hs⟩
  · intro i
    rw [tallySpots]
    exact lowLamp (simpleSpots hs t i z)
  · obtain ⟨i, hi⟩ := not_forall.mp (noTriple hs t z)
    have hem : spots s t i.castSucc z = ∅ := not_nonempty_iff_eq_empty.mp hi
    simp_rw [tallySpots]
    rw [← sum_erase_add _ _ (mem_univ i), hem, card_empty, Nat.cast_zero, add_zero]
    calc
      _ ≤ ∑ _j ∈ univ.erase i, (1 : ℝ) := by
        refine sum_le_sum fun j _ => ?_
        exact_mod_cast simpleSpots hs t j z
      _ = 2 := by simp [card_erase_of_mem]
  · by_cases h : (spots s t 3 z).card ≤ 1
    · left
      rw [tallySpots]
      exact lowLamp h
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (lt_of_not_ge h)
    obtain ⟨_, rfl, ht⟩ := collision hs hx hy hne
    exact Or.inr ⟨rfl, ht, third hs ht⟩
  · intro i hi
    have hmem : -peak s i.castSucc ∈ clasp s t := by
      fin_cases t <;> fin_cases i <;> simp [clasp] at hi ⊢
    have hp : 0 < (spots s t i.castSucc 0).card := by
      refine card_pos.mpr ⟨_, mem_filter.mpr ⟨hmem, full_iff.mpr ⟨fun _ => true, ?_⟩⟩⟩
      simp [peak]
    rw [tallySpots]
    exact_mod_cast le_antisymm (simpleSpots hs t i 0) hp

end TileC
