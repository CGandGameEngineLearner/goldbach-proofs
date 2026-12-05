import FirstScan

namespace ButheAnchor.Seven.Extended

theorem tail_of_scan {c n : ℕ} {z : ℤ} (positive : 0<c) (limit : A/c≤1414213+n)
    (scan : ScanCert 1414213 n (-88) z) {q : ℕ} (lo : c≤q) (hi : q≤R) : TrueAt q := by
  by_cases t : 707107≤q
  · exact tail_values t hi
  · have base : (-88:ℤ)=mertens 1414213 :=
      (by decide +kernel : (-88:ℤ)=largeValue 707107).trans (tail_values (by decide) (by decide))
    apply seen_true (by omega) hi
    apply (scan muValue_correct (fun _ h => widePrime_sound h) base).2
    · exact (by decide : 1414213<A/707106).trans_le (Nat.div_le_div_left (by omega) (by omega))
    · exact (Nat.div_le_div_left lo positive).trans limit

end ButheAnchor.Seven.Extended
