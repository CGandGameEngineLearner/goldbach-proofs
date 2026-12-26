import Conjectures.TriangleLogSaving.Oj02.Packed
namespace OJ.Alg
abbrev Rec := ℕ × ℕ × ℕ

theorem aggregate (recList : List Rec)
    (hl : recList.map Prod.fst = last)
    (ht : recList.all (fun e => (fullCount e.1 == e.2.1) && (Pack.result e.1 == e.2.2)) = true)
    (ha : (recList.map (fun r => r.2.1)).sum = 15707520)
    (hb : (recList.map (fun r => r.2.2)).sum = 34924)
    (hc : (recList.filter (fun r => r.2.2 != 0)).length = 68) :
    (last.map fullCount).sum = 15707520 ∧
    (last.map Pack.result).sum = 34924 ∧
    (last.filter (fun m => Pack.result m != 0)).length = 68 := by
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
  rw [← hl,List.map_map,List.map_map,List.filter_map,List.length_map]
  refine ⟨Eq.trans ?_ ha,Eq.trans ?_ hb,Eq.trans ?_ hc⟩
  · exact congrArg List.sum (List.map_congr_left fun e he => (ht e he).1)
  · exact congrArg List.sum (List.map_congr_left fun e he => (ht e he).2)
  · apply congrArg List.length
    apply List.filter_congr
    intro e he
    simp [Function.comp_apply,(ht e he).2]
end OJ.Alg
