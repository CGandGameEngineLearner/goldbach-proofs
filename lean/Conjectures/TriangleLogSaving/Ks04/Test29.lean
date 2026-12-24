import Conjectures.TriangleLogSaving.Ks04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop52 : goodRoot 52 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop53 : goodRoot 53 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop54 : goodRoot 54 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop55 : goodRoot 55 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop56 : goodRoot 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop57 : goodRoot 57 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop58 : goodRoot 58 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop59 : goodRoot 59 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop60 : goodRoot 60 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop61 : goodRoot 61 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop62 : goodRoot 62 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop63 : goodRoot 63 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop64 : goodRoot 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop65 : goodRoot 65 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop66 : goodRoot 66 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop67 : goodRoot 67 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop68 : goodRoot 68 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop69 : goodRoot 69 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop70 : goodRoot 70 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop71 : goodRoot 71 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop72 : goodRoot 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop73 : goodRoot 73 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop74 : goodRoot 74 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop75 : goodRoot 75 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop76 : goodRoot 76 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop77 : goodRoot 77 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop78 : goodRoot 78 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop79 : goodRoot 79 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop80 : goodRoot 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop81 : goodRoot 81 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop82 : goodRoot 82 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop83 : goodRoot 83 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop84 : goodRoot 84 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop85 : goodRoot 85 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop86 : goodRoot 86 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma baseTop87 : goodRoot 87 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
lemma root29 : ∀ i : Fin 36, goodRoot (52+i.val) = true := by
  intro i
  by_cases hk52 : 52+i.val = 52
  · rw [hk52]; exact baseTop52
  by_cases hk53 : 52+i.val = 53
  · rw [hk53]; exact baseTop53
  by_cases hk54 : 52+i.val = 54
  · rw [hk54]; exact baseTop54
  by_cases hk55 : 52+i.val = 55
  · rw [hk55]; exact baseTop55
  by_cases hk56 : 52+i.val = 56
  · rw [hk56]; exact baseTop56
  by_cases hk57 : 52+i.val = 57
  · rw [hk57]; exact baseTop57
  by_cases hk58 : 52+i.val = 58
  · rw [hk58]; exact baseTop58
  by_cases hk59 : 52+i.val = 59
  · rw [hk59]; exact baseTop59
  by_cases hk60 : 52+i.val = 60
  · rw [hk60]; exact baseTop60
  by_cases hk61 : 52+i.val = 61
  · rw [hk61]; exact baseTop61
  by_cases hk62 : 52+i.val = 62
  · rw [hk62]; exact baseTop62
  by_cases hk63 : 52+i.val = 63
  · rw [hk63]; exact baseTop63
  by_cases hk64 : 52+i.val = 64
  · rw [hk64]; exact baseTop64
  by_cases hk65 : 52+i.val = 65
  · rw [hk65]; exact baseTop65
  by_cases hk66 : 52+i.val = 66
  · rw [hk66]; exact baseTop66
  by_cases hk67 : 52+i.val = 67
  · rw [hk67]; exact baseTop67
  by_cases hk68 : 52+i.val = 68
  · rw [hk68]; exact baseTop68
  by_cases hk69 : 52+i.val = 69
  · rw [hk69]; exact baseTop69
  by_cases hk70 : 52+i.val = 70
  · rw [hk70]; exact baseTop70
  by_cases hk71 : 52+i.val = 71
  · rw [hk71]; exact baseTop71
  by_cases hk72 : 52+i.val = 72
  · rw [hk72]; exact baseTop72
  by_cases hk73 : 52+i.val = 73
  · rw [hk73]; exact baseTop73
  by_cases hk74 : 52+i.val = 74
  · rw [hk74]; exact baseTop74
  by_cases hk75 : 52+i.val = 75
  · rw [hk75]; exact baseTop75
  by_cases hk76 : 52+i.val = 76
  · rw [hk76]; exact baseTop76
  by_cases hk77 : 52+i.val = 77
  · rw [hk77]; exact baseTop77
  by_cases hk78 : 52+i.val = 78
  · rw [hk78]; exact baseTop78
  by_cases hk79 : 52+i.val = 79
  · rw [hk79]; exact baseTop79
  by_cases hk80 : 52+i.val = 80
  · rw [hk80]; exact baseTop80
  by_cases hk81 : 52+i.val = 81
  · rw [hk81]; exact baseTop81
  by_cases hk82 : 52+i.val = 82
  · rw [hk82]; exact baseTop82
  by_cases hk83 : 52+i.val = 83
  · rw [hk83]; exact baseTop83
  by_cases hk84 : 52+i.val = 84
  · rw [hk84]; exact baseTop84
  by_cases hk85 : 52+i.val = 85
  · rw [hk85]; exact baseTop85
  by_cases hk86 : 52+i.val = 86
  · rw [hk86]; exact baseTop86
  by_cases hk87 : 52+i.val = 87
  · rw [hk87]; exact baseTop87
  omega

end KAO
