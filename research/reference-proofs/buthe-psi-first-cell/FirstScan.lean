import WideBlock0000
import WideBlock0001
import WideBlock0002
import WideBlock0003
import TailValues
import TruePrime40

namespace ButheAnchor.Seven.Extended

private theorem initial : (-88:ℤ)=mertens 1414213 :=
  (by decide +kernel : (-88:ℤ)=largeValue 707107).trans (tail_values (by decide) (by decide))

private theorem through1563717 : ScanCert 1414213 149504 (-88) (-7) :=
  scan_join (n:=51200) (m:=98304) (z:=(-80))
    (scan_join (n:=2048) (m:=49152) (z:=(-20)) WideBlock0000.bound WideBlock0001.bound)
    (scan_join (n:=49152) (m:=49152) (z:=(-332)) WideBlock0002.bound WideBlock0003.bound)

theorem mertens1563717 : mertens 1563717=(-7) :=
  (through1563717 muValue_correct (fun _ h => widePrime_sound h) initial).1.symm

theorem tail639502 {q : ℕ} (lo : 639502 ≤ q) (hi : q ≤ R) : TrueAt q := by
  by_cases h : 707107 ≤ q
  · exact tail_values h hi
  · apply seen_true (by omega) hi
    apply (through1563717 muValue_correct (fun _ e => widePrime_sound e) initial).2
    · exact (by decide : 1414213<A/707106).trans_le
        (Nat.div_le_div_left (by omega) (by omega))
    · exact (Nat.div_le_div_left (a:=A) lo (by decide)).trans (by decide)

end ButheAnchor.Seven.Extended
