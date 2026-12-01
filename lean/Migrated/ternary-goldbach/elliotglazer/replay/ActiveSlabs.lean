import PracticalRoute
open Real GoldbachEnergy
namespace GoldbachBoxes.Coarse
noncomputable section

/-- A slab above its upper log endpoint needs no numerical certificate. -/
theorem bounded_minor_at_active_rows {N : ℝ}
    (num : ∀ s ∈ allSlabs, Real.log N ≤ (s.b:ℝ) → s.ScalarProof)
    (hn : 2*10^19 ≤ N) (h56 : Real.log N ≤ 56) : MinorBudgetAt N := by
  have hN : 0<N := by linarith
  by_cases hsplit : N < 10^20
  · have left := log_floor_two_e19 hn
    have right := (Real.log_le_log hN hsplit.le).trans split_log_bounds.2
    have hf : minorOrder N = 900*(Real.log N)^4 := by simp [minorOrder,hsplit]
    by_cases stop : Real.log N ≤ (356341/8000)
    · exact Slab00.minor (num Slab00.desc (by simp [allSlabs]) (by norm_num [Slab00.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (8928649999999999/200000000000000)
    · exact Slab01.minor (num Slab01.desc (by simp [allSlabs]) (by norm_num [Slab01.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (89689/2000)
    · exact Slab02.minor (num Slab02.desc (by simp [allSlabs]) (by norm_num [Slab02.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (45247/1000)
    · exact Slab03.minor (num Slab03.desc (by simp [allSlabs]) (by norm_num [Slab03.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (91299/2000)
    · exact Slab04.minor (num Slab04.desc (by simp [allSlabs]) (by norm_num [Slab04.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    exact Slab05.minor (num Slab05.desc (by simp [allSlabs]) (by norm_num [Slab05.desc] at right ⊢ <;> linarith only [right] )) hn (by linarith only [left]) (by linarith only [right]) hf
  · have left := split_log_bounds.1.trans (Real.log_le_log (by norm_num) (le_of_not_gt hsplit))
    have right := h56
    have hf : minorOrder N = 4900*(Real.log N)^4 := by simp [minorOrder,hsplit]
    by_cases stop : Real.log N ≤ (2957213/64000)
    · exact Slab06.minor (num Slab06.desc (by simp [allSlabs]) (by norm_num [Slab06.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (11590476562500001/250000000000000)
    · exact Slab07.minor (num Slab07.desc (by simp [allSlabs]) (by norm_num [Slab07.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (23336406250000003/500000000000000)
    · exact Slab08.minor (num Slab08.desc (by simp [allSlabs]) (by norm_num [Slab08.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (378357/8000)
    · exact Slab09.minor (num Slab09.desc (by simp [allSlabs]) (by norm_num [Slab09.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (9707650000000001/200000000000000)
    · exact Slab10.minor (num Slab10.desc (by simp [allSlabs]) (by norm_num [Slab10.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (79651/1600)
    · exact Slab11.minor (num Slab11.desc (by simp [allSlabs]) (by norm_num [Slab11.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (102051/2000)
    · exact Slab12.minor (num Slab12.desc (by simp [allSlabs]) (by norm_num [Slab12.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (418153/8000)
    · exact Slab13.minor (num Slab13.desc (by simp [allSlabs]) (by norm_num [Slab13.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (214051/4000)
    · exact Slab14.minor (num Slab14.desc (by simp [allSlabs]) (by norm_num [Slab14.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (438051/8000)
    · exact Slab15.minor (num Slab15.desc (by simp [allSlabs]) (by norm_num [Slab15.desc] at stop ⊢ <;> linarith only [stop] )) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    exact Slab16.minor (num Slab16.desc (by simp [allSlabs]) (by norm_num [Slab16.desc] at right ⊢ <;> linarith only [right] )) hn (by linarith only [left]) (by linarith only [right]) hf
#print axioms bounded_minor_at_active_rows
end
end GoldbachBoxes.Coarse
