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
    (List.range 44).all (fun i => success false (0+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch1 :
    (List.range 18).all (fun i => success false (44+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch2 :
    (List.range 14).all (fun i => success false (62+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch3 :
    (List.range 12).all (fun i => success false (76+i)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private lemma batch4 :
    (List.range 11).all (fun i => success false (88+i)) = true := by decide +kernel

lemma sweepD {y : ℕ} (hl : 0 ≤ y) (hu : y < 99) : success false y = true := by
  by_cases h0 : y < 44
  · exact passed batch0 (by omega) (by omega)
  by_cases h1 : y < 62
  · exact passed batch1 (by omega) (by omega)
  by_cases h2 : y < 76
  · exact passed batch2 (by omega) (by omega)
  by_cases h3 : y < 88
  · exact passed batch3 (by omega) (by omega)
  exact passed batch4 (by omega) (by omega)

end OR04.Cert
