import Conjectures.TriangleLogSaving.Ow03.MidPlan

namespace OW03
open Finset

/- A six-bit comparison checks all catalogs at once for each triple. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
private theorem all_groups :
    ∀ b ∈ range 42, ∀ c ∈ Ico (b+1) 42, ∀ d ∈ Ico (c+1) 42,
      good b c d = true → group b c ||| group b d ||| group c d = 63 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem plan_rows : plans.map Prod.fst = mid ∧
    plans.all (fun x => decide (x.2 < 6)) = true := by
  decide +kernel

theorem planned {t : Trio} (ht : t ∈ mid) : ∃ r, (t,r) ∈ plans ∧ r < 6 := by
  rw [← plan_rows.1] at ht
  obtain ⟨⟨t,r⟩,m,rfl⟩ := List.mem_map.mp ht
  exact ⟨r,m,of_decide_eq_true (List.all_eq_true.mp plan_rows.2 _ m)⟩

private theorem listed {a b r : ℕ} (ab : a < b) (hb : b < 42)
    (ok : (group a b).testBit r = true) : (a,b) ∈ catalog r := by
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (ab.trans hb),
    List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr hb,ok⟩,rfl⟩⟩

theorem purpose {b c d r : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42)
    (g : good b c d = true) (hr : r < 6) :
    (b,c) ∈ catalog r ∨ (b,d) ∈ catalog r ∨ (c,d) ∈ catalog r := by
  have hc := cd.trans hd
  have test := all_groups b (mem_range.mpr (bc.trans hc)) c (mem_Ico.mpr ⟨bc,hc⟩)
    d (mem_Ico.mpr ⟨cd,hd⟩) g
  have covered : (group b c ||| group b d ||| group c d).testBit r = true := by
    rw [test]
    interval_cases r <;> decide
  rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at covered
  rcases covered with (h|h)|h
  · exact Or.inl (listed bc hc h)
  · exact Or.inr (Or.inl (listed (bc.trans cd) hd h))
  · exact Or.inr (Or.inr (listed cd hd h))

end OW03
