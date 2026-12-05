import WideBatch00
import WideBatch01
import WideBatch02
import WideBatch03
import DenseCut

namespace ButheAnchor.Seven.Extended

private theorem scanTo7658565 : ScanCert 1414213 6244352 (-88) (-210) :=
  scan_join (n:=3098624) (m:=3145728) (z:=281)
    (scan_join (n:=1525760) (m:=1572864) (z:=(-18)) WideBatch00.bound WideBatch01.bound)
    (scan_join (n:=1572864) (m:=1572864) (z:=261) WideBatch02.bound WideBatch03.bound)

theorem tail130573 {q : ℕ} (lo : 130573≤q) (hi : q≤R) : TrueAt q :=
  tail_of_scan (by decide) (by decide) scanTo7658565 lo hi

end ButheAnchor.Seven.Extended
