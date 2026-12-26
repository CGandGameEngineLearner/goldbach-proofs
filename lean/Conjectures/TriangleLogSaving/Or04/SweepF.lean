import Conjectures.TriangleLogSaving.Or04.Weigh

namespace OR04.Cert

private lemma passed {lo n y : ℕ}
    (h : (List.range n).all (fun i => success false (lo+i)) = true)
    (hl : lo ≤ y) (hu : y < lo+n) : success false y = true := by
  have b : y-lo < n := by omega
  simpa only [Nat.add_sub_of_le hl] using
    (List.all_eq_true.mp h (y-lo) (List.mem_range.mpr b))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch0 :
    (List.range 6).all (fun i => success false (140+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch1 :
    (List.range 7).all (fun i => success false (146+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch2 :
    (List.range 6).all (fun i => success false (153+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch3 :
    (List.range 6).all (fun i => success false (159+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch4 :
    (List.range 6).all (fun i => success false (165+i)) = true := by decide +kernel

lemma sweepF {y : ℕ} (hl : 140 ≤ y) (hu : y < 171) : success false y = true := by
  by_cases h0 : y < 146
  · exact passed batch0 (by omega) (by omega)
  by_cases h1 : y < 153
  · exact passed batch1 (by omega) (by omega)
  by_cases h2 : y < 159
  · exact passed batch2 (by omega) (by omega)
  by_cases h3 : y < 165
  · exact passed batch3 (by omega) (by omega)
  exact passed batch4 (by omega) (by omega)

end OR04.Cert
