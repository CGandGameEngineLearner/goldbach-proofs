import Conjectures.TriangleLogSaving.Ks05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop28 : goodRoot 28 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop29 : goodRoot 29 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop30 : goodRoot 30 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop31 : goodRoot 31 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop32 : goodRoot 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop33 : goodRoot 33 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop34 : goodRoot 34 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop35 : goodRoot 35 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop36 : goodRoot 36 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop37 : goodRoot 37 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop38 : goodRoot 38 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop39 : goodRoot 39 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop40 : goodRoot 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop41 : goodRoot 41 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop42 : goodRoot 42 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop43 : goodRoot 43 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop44 : goodRoot 44 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop45 : goodRoot 45 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop46 : goodRoot 46 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop47 : goodRoot 47 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop48 : goodRoot 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop49 : goodRoot 49 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop50 : goodRoot 50 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop51 : goodRoot 51 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root28 : ∀ i : Fin 24, goodRoot (28+i.val) = true := by
  intro i
  by_cases hk28 : 28+i.val = 28
  · rw [hk28]; exact baseTop28
  by_cases hk29 : 28+i.val = 29
  · rw [hk29]; exact baseTop29
  by_cases hk30 : 28+i.val = 30
  · rw [hk30]; exact baseTop30
  by_cases hk31 : 28+i.val = 31
  · rw [hk31]; exact baseTop31
  by_cases hk32 : 28+i.val = 32
  · rw [hk32]; exact baseTop32
  by_cases hk33 : 28+i.val = 33
  · rw [hk33]; exact baseTop33
  by_cases hk34 : 28+i.val = 34
  · rw [hk34]; exact baseTop34
  by_cases hk35 : 28+i.val = 35
  · rw [hk35]; exact baseTop35
  by_cases hk36 : 28+i.val = 36
  · rw [hk36]; exact baseTop36
  by_cases hk37 : 28+i.val = 37
  · rw [hk37]; exact baseTop37
  by_cases hk38 : 28+i.val = 38
  · rw [hk38]; exact baseTop38
  by_cases hk39 : 28+i.val = 39
  · rw [hk39]; exact baseTop39
  by_cases hk40 : 28+i.val = 40
  · rw [hk40]; exact baseTop40
  by_cases hk41 : 28+i.val = 41
  · rw [hk41]; exact baseTop41
  by_cases hk42 : 28+i.val = 42
  · rw [hk42]; exact baseTop42
  by_cases hk43 : 28+i.val = 43
  · rw [hk43]; exact baseTop43
  by_cases hk44 : 28+i.val = 44
  · rw [hk44]; exact baseTop44
  by_cases hk45 : 28+i.val = 45
  · rw [hk45]; exact baseTop45
  by_cases hk46 : 28+i.val = 46
  · rw [hk46]; exact baseTop46
  by_cases hk47 : 28+i.val = 47
  · rw [hk47]; exact baseTop47
  by_cases hk48 : 28+i.val = 48
  · rw [hk48]; exact baseTop48
  by_cases hk49 : 28+i.val = 49
  · rw [hk49]; exact baseTop49
  by_cases hk50 : 28+i.val = 50
  · rw [hk50]; exact baseTop50
  by_cases hk51 : 28+i.val = 51
  · rw [hk51]; exact baseTop51
  omega

end KAO
