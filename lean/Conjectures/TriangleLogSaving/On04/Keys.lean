import Conjectures.TriangleLogSaving.On04.Foundation
import Conjectures.TriangleLogSaving.On04.Data

namespace ON04
open Finset OA07Frame OF02Frame OF05 OF04 OO02
open scoped Classical
noncomputable section

def vals (t : Bool) := if t then valuesTrue else valuesFalse
def probes (t : Bool) := if t then probesTrue else probesFalse

def key (t : Bool) (k x : ℕ) : ℕ :=
  if k = 1 then (if t then reduce1True x else reduce1False x)
  else if k = 2 then (if t then reduce2True x else reduce2False x)
  else x

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma listed (t : Bool) :
    (labels t).all (vals t).contains = true ∧ (vals t).all (labels t).contains = true := by
  cases t <;> decide +kernel

lemma vals_iff {x : ℕ} {t : Bool} : x ∈ vals t ↔ x ∈ labels t := by
  obtain ⟨ha,hb⟩ := listed t
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp hb x h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp ha x h)⟩

lemma in_vals {t : Bool} {e : Item} (h : e ∈ items t) : e.2 ∈ vals t :=
  vals_iff.mpr (List.mem_map.mpr ⟨e,h,rfl⟩)

def number (t : Bool) (k : ℕ) := ((vals t).map (key t k)).toFinset.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
lemma number_check (t : Bool) : number t 1 = (if t then 195 else 198) ∧
    number t 2 = (if t then 202 else 205) ∧ number t 3 = (if t then 203 else 206) := by
  cases t <;> decide +kernel

lemma num_keys (t : Bool) (k : ℕ) (_hk : 1 ≤ k) :
    ((labels t).map (key t k)).toFinset.card =
      (if t then (if k = 1 then 195 else if k = 2 then 202 else 203)
       else (if k = 1 then 198 else if k = 2 then 205 else 206)) := by
  have eq : ((labels t).map (key t k)).toFinset = ((vals t).map (key t k)).toFinset := by
    ext a
    simp only [List.mem_toFinset,List.mem_map,vals_iff]
  rw [eq]
  change number t k = _
  obtain ⟨h1,h2,h3⟩ := number_check t
  by_cases a : k = 1
  · subst k; simpa using h1
  by_cases b : k = 2
  · subst k; simpa using h2
  have h : key t k = key t 3 := by funext x; simp [key,a,b]
  have hn : number t k = number t 3 := by rw [number,h]; rfl
  rw [hn]
  simpa [a,b] using h3

end
end ON04
