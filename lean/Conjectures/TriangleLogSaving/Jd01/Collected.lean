import Mathlib.Tactic.IntervalCases
import Conjectures.TriangleLogSaving.Jd01.CheckD0
import Conjectures.TriangleLogSaving.Jd01.CheckD1
import Conjectures.TriangleLogSaving.Jd01.CheckD2
import Conjectures.TriangleLogSaving.Jd01.CheckD3
import Conjectures.TriangleLogSaving.Jd01.CheckD4
import Conjectures.TriangleLogSaving.Jd01.CheckD5
import Conjectures.TriangleLogSaving.Jd01.CheckD6

namespace JD
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8000 in
theorem all_indices (n : ℕ) (hn : n < 139) : ∃ m f, checks n m f = true := by
  interval_cases n
  · exact ⟨_,_,second0⟩
  · exact ⟨_,_,second1⟩
  · exact ⟨_,_,second2⟩
  · exact ⟨_,_,second3⟩
  · exact ⟨_,_,second4⟩
  · exact ⟨_,_,second5⟩
  · exact ⟨_,_,second6⟩
  · exact ⟨_,_,second7⟩
  · exact ⟨_,_,second8⟩
  · exact ⟨_,_,second9⟩
  · exact ⟨_,_,second10⟩
  · exact ⟨_,_,second11⟩
  · exact ⟨_,_,second12⟩
  · exact ⟨_,_,second13⟩
  · exact ⟨_,_,second14⟩
  · exact ⟨_,_,second15⟩
  · exact ⟨_,_,second16⟩
  · exact ⟨_,_,second17⟩
  · exact ⟨_,_,second18⟩
  · exact ⟨_,_,second19⟩
  · exact ⟨_,_,second20⟩
  · exact ⟨_,_,second21⟩
  · exact ⟨_,_,second22⟩
  · exact ⟨_,_,second23⟩
  · exact ⟨_,_,second24⟩
  · exact ⟨_,_,second25⟩
  · exact ⟨_,_,second26⟩
  · exact ⟨_,_,second27⟩
  · exact ⟨_,_,second28⟩
  · exact ⟨_,_,second29⟩
  · exact ⟨_,_,second30⟩
  · exact ⟨_,_,second31⟩
  · exact ⟨_,_,second32⟩
  · exact ⟨_,_,second33⟩
  · exact ⟨_,_,second34⟩
  · exact ⟨_,_,second35⟩
  · exact ⟨_,_,second36⟩
  · exact ⟨_,_,second37⟩
  · exact ⟨_,_,second38⟩
  · exact ⟨_,_,second39⟩
  · exact ⟨_,_,second40⟩
  · exact ⟨_,_,second41⟩
  · exact ⟨_,_,second42⟩
  · exact ⟨_,_,second43⟩
  · exact ⟨_,_,second44⟩
  · exact ⟨_,_,second45⟩
  · exact ⟨_,_,second46⟩
  · exact ⟨_,_,second47⟩
  · exact ⟨_,_,second48⟩
  · exact ⟨_,_,second49⟩
  · exact ⟨_,_,second50⟩
  · exact ⟨_,_,second51⟩
  · exact ⟨_,_,second52⟩
  · exact ⟨_,_,second53⟩
  · exact ⟨_,_,second54⟩
  · exact ⟨_,_,second55⟩
  · exact ⟨_,_,second56⟩
  · exact ⟨_,_,second57⟩
  · exact ⟨_,_,second58⟩
  · exact ⟨_,_,second59⟩
  · exact ⟨_,_,second60⟩
  · exact ⟨_,_,second61⟩
  · exact ⟨_,_,second62⟩
  · exact ⟨_,_,second63⟩
  · exact ⟨_,_,second64⟩
  · exact ⟨_,_,second65⟩
  · exact ⟨_,_,second66⟩
  · exact ⟨_,_,second67⟩
  · exact ⟨_,_,second68⟩
  · exact ⟨_,_,second69⟩
  · exact ⟨_,_,second70⟩
  · exact ⟨_,_,second71⟩
  · exact ⟨_,_,second72⟩
  · exact ⟨_,_,second73⟩
  · exact ⟨_,_,second74⟩
  · exact ⟨_,_,second75⟩
  · exact ⟨_,_,second76⟩
  · exact ⟨_,_,second77⟩
  · exact ⟨_,_,second78⟩
  · exact ⟨_,_,second79⟩
  · exact ⟨_,_,second80⟩
  · exact ⟨_,_,second81⟩
  · exact ⟨_,_,second82⟩
  · exact ⟨_,_,second83⟩
  · exact ⟨_,_,second84⟩
  · exact ⟨_,_,second85⟩
  · exact ⟨_,_,second86⟩
  · exact ⟨_,_,second87⟩
  · exact ⟨_,_,second88⟩
  · exact ⟨_,_,second89⟩
  · exact ⟨_,_,second90⟩
  · exact ⟨_,_,second91⟩
  · exact ⟨_,_,second92⟩
  · exact ⟨_,_,second93⟩
  · exact ⟨_,_,second94⟩
  · exact ⟨_,_,second95⟩
  · exact ⟨_,_,second96⟩
  · exact ⟨_,_,second97⟩
  · exact ⟨_,_,second98⟩
  · exact ⟨_,_,second99⟩
  · exact ⟨_,_,second100⟩
  · exact ⟨_,_,second101⟩
  · exact ⟨_,_,second102⟩
  · exact ⟨_,_,second103⟩
  · exact ⟨_,_,second104⟩
  · exact ⟨_,_,second105⟩
  · exact ⟨_,_,second106⟩
  · exact ⟨_,_,second107⟩
  · exact ⟨_,_,second108⟩
  · exact ⟨_,_,second109⟩
  · exact ⟨_,_,second110⟩
  · exact ⟨_,_,second111⟩
  · exact ⟨_,_,second112⟩
  · exact ⟨_,_,second113⟩
  · exact ⟨_,_,second114⟩
  · exact ⟨_,_,second115⟩
  · exact ⟨_,_,second116⟩
  · exact ⟨_,_,second117⟩
  · exact ⟨_,_,second118⟩
  · exact ⟨_,_,second119⟩
  · exact ⟨_,_,second120⟩
  · exact ⟨_,_,second121⟩
  · exact ⟨_,_,second122⟩
  · exact ⟨_,_,second123⟩
  · exact ⟨_,_,second124⟩
  · exact ⟨_,_,second125⟩
  · exact ⟨_,_,second126⟩
  · exact ⟨_,_,second127⟩
  · exact ⟨_,_,second128⟩
  · exact ⟨_,_,second129⟩
  · exact ⟨_,_,second130⟩
  · exact ⟨_,_,second131⟩
  · exact ⟨_,_,second132⟩
  · exact ⟨_,_,second133⟩
  · exact ⟨_,_,second134⟩
  · exact ⟨_,_,second135⟩
  · exact ⟨_,_,second136⟩
  · exact ⟨_,_,second137⟩
  · exact ⟨_,_,second138⟩

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8000 in
theorem all_candidates (c : Candidate) (hc : c ∈ hits) :
    ∃ m f, accept c m f = true := by
  obtain ⟨n,he⟩ := List.mem_iff_getElem?.mp hc
  have hn : n < hits.length := by
    apply Nat.lt_of_not_ge; intro h
    rw [List.getElem?_eq_none h] at he
    contradiction
  have hl : hits.length = 139 := by decide +kernel
  obtain ⟨m,f,h⟩ := all_indices n (hl ▸ hn)
  unfold checks at h
  rw [he] at h
  exact ⟨m,f,h⟩
end JD
