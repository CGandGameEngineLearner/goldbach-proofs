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
    (List.range 9).all (fun i => success false (99+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch1 :
    (List.range 9).all (fun i => success false (108+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch2 :
    (List.range 8).all (fun i => success false (117+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch3 :
    (List.range 7).all (fun i => success false (125+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch4 :
    (List.range 8).all (fun i => success false (132+i)) = true := by decide +kernel

lemma sweepE {y : ℕ} (hl : 99 ≤ y) (hu : y < 140) : success false y = true := by
  by_cases h0 : y < 108
  · exact passed batch0 (by omega) (by omega)
  by_cases h1 : y < 117
  · exact passed batch1 (by omega) (by omega)
  by_cases h2 : y < 125
  · exact passed batch2 (by omega) (by omega)
  by_cases h3 : y < 132
  · exact passed batch3 (by omega) (by omega)
  exact passed batch4 (by omega) (by omega)

end OR04.Cert
