import Conjectures.Cuts.Refute49d428871f026481babf6370.Parity

/-! Seven three-point probes. In each of 21 pairs, fix which side of each
probe contains its isolated point. The certificate checks all four choices.
Instructions use common-point triples among the 169 retained rows. -/
namespace RH
open Finset OE OI

def queries : Finset (ℕ × ℕ × ℕ) := ([(50, 6, 96), (137, 136, 143), (158, 121, 160), (114, 27, 48), (165, 65, 130), (40, 22, 128), (27, 37, 49)] : List (ℕ × ℕ × ℕ)).toFinset

def rules (i : ℕ) : OI.Search.Triple :=
  ([(0, 9, 18), (0, 9, 25), (0, 9, 172), (0, 10, 18), (0, 12, 20), (0, 13, 45), (1, 11, 20), (1, 12, 20), (2, 12, 23), (2, 13, 14), (3, 9, 45), (3, 10, 19), (3, 10, 20), (3, 11, 18), (3, 12, 172), (3, 153, 172), (7, 12, 25), (8, 17, 18), (9, 25, 118), (10, 18, 116), (10, 41, 118), (11, 19, 116), (11, 25, 117), (11, 25, 119), (12, 117, 168), (12, 130, 172), (18, 86, 119), (18, 115, 118), (20, 40, 119), (20, 67, 120), (118, 147, 163), (119, 142, 161), (120, 149, 164)] : List OI.Search.Triple).getD i (0,0,0)

def yes (t : OI.Search.Triple) (p : Bool) : ℕ :=
  if p then 2^t.2.1 ||| 2^t.2.2 else 2^t.1

def script (x y : ℕ) (p q : Bool) : ℕ :=
  if x == 114 && y == 165 && !p && !q then 0x7d101c46c01a44e01444501d44201243c01f42c01b4217d101c46c01a44e01444501d4427df01a44e01444502043901f42c01b4217d101444501d44201243c01b4217d101444501d4427db02043901b4217d101444501d44201243c7db02043901b4217d101c46c01a44e01444501d4427df01a44e01444502043901f42c01b4217d101c46c01a44e01444501d44201243c01f42c01b4212177d101c46c01a44e01444501d4427d101c46c01a44e01444502043901f42c01842501b4217d101c46c01a44e01444501d44201243c01f42c01842501b4212167d101c46c01a44e01444501d44201243c0174337d101c46c01a44e01d4427df01a44e0204397d101c46c01a44e01d4427df01a44e0204390174337d101c46c01a44e01444501d4427df01a44e0144450204392127d101444501d44201243c7d101444501d4427db0204397d101444501d44201243c7db0204397d101c46c01a44e01444501d4427df01a44e0144450204397d101c46c01a44e01444501d44201243c2170174337d101c46c01a44e01444501d4427d101c46c01a44e0144450204397d101c46c01a44e01444501d44201243c21601642d7d101d44221201243c7d101d4427d10204392127d101d44221201243c7db02043921701743301842501b4217d101c46c01a44e01444501d44201243c0174337d101c46c01a44e01d4427df01a44e0204397d101c46c01a44e01d4427df01a44e0204390174337d101c46c01a44e01444501d4427df01a44e0144450204392127d101444501d44201243c7d101444501d4427db0204397d101444501d44201243c7db0204397d101c46c01a44e01444501d4427df01a44e0144450204397d101c46c01a44e01444501d44201243c2170174337d101c46c01a44e01444501d4427d101c46c01a44e0144450204397d101c46c01a44e01444501d44201243c21601642d7d101d44221201243c7d101d4427d10204392127d101d44221201243c7db02043921601642d01f42c7d101d44221201243c7d101d4427d10204392127d101d44221201243c7db0204392170174337d101d44221201243c7db02043901f42c01842501b4217d101c46c01a44e01d44201243c0174337d101c46c01a44e01d4427d101c46c01a44e01d4420174337d101c46c01a44e01d4422127d101c46c01a44e01d44201243c0174337d101c46c01a44e01d4427d101c46c01a44e01d44201243c21601642d0184257d101c46c01444501d44201243c0174337d101c46c01d4427d101c46c01d4420174337d101c46c01444501d4422127d101c46c01444501d44201243c0174337d101c46c01444501d4427d101c46c01444501d44201243c21601642d0184257d101c46c01a44e01444501d44201243c0174337d101c46c01a44e01d4427d101c46c01a44e01d4420174337d101c46c01a44e01444501d4422127d101c46c01a44e01444501d44201243c0174337d101c46c01a44e01444501d4427d101c46c01a44e01444501d44201243c21601642d7d101d44221201243c7d101d4422127d101d44221201243c2170174330184257d101c46c01444501d44201243c0174337d101c46c01d4427d101c46c01d4420174337d101c46c01444501d4422127d101c46c01444501d44201243c0174337d101c46c01444501d4427d101c46c01444501d44201243c21601642d0184257d101c46c01a44e01d44201243c0174337d101c46c01a44e01d4427d101c46c01a44e01d4420174337d101c46c01a44e01d4422127d101c46c01a44e01d44201243c0174337d101c46c01a44e01d4427d101c46c01a44e01d44201243c21601642d01842521301342201b4217d101c46c01a44e01d44201243c0184257d101c46c01444501d44201243c01f42c0184257d101c46c01a44e01444501d44201243c01f42c0184257d101c46c01444501d44201243c01f42c0184257d101c46c01a44e01d44201243c01842521301342201b4212150154177d101d4427d10204392172167d101d4427d102043921701743321601642d7d101d4427d10204392170174330184257d101d4427d102043921701743321601642d7d101d4427d102043921601642d01f42c7d101d4427d10204392170174337d101d4427d102043901f42c01842521501541701e40f002000 else
  if x == 27 && y == 40 && !p && q then 0x20900948a20800842020c00c41d00e00d000 else
  if x == 27 && y == 40 && p && !q then 0x20820900948a00842000421920d000 else
  if x == 40 && y == 165 && p && !q then 0x20b00b41200d20a000 else
  if x == 40 && y == 165 && !p && !q then 0x203003422005000 else
  if x == 40 && y == 165 && !p && q then 0x20300342200a000 else
  if x == 40 && y == 165 && p && q then 0x203003422205000 else
  if x == 40 && y == 50 && p && q then 0x20c00c41d000 else
  if x == 114 && y == 137 && p && !q then 0x20100143c000 else
  if x == 114 && y == 137 && !p && q then 0x20100143c000 else
  if x == 114 && y == 158 && p && !q then 0x20000040a000 else
  if x == 114 && y == 158 && !p && q then 0x20000040a000 else
  if x == 27 && y == 137 && !p && q then 0x21000e000 else
  if x == 114 && y == 165 && p && !q then 0x20a00e000 else
  if x == 114 && y == 165 && p && q then 0x20200a000 else
  if x == 27 && y == 165 && !p && !q then 0x20a00e000 else
  if x == 27 && y == 165 && p && !q then 0x20a004000 else
  if x == 27 && y == 137 && !p && !q then 0x1000f000 else
  if x == 27 && y == 165 && !p && q then 0xa204000 else
  if x == 27 && y == 165 && p && q then 0xa20e000 else
  if x == 50 && y == 137 && !p && q then 0x207000 else
  if x == 50 && y == 158 && !p && q then 0x211000 else
  if x == 50 && y == 158 && p && !q then 0x206000 else
  if x == 50 && y == 158 && p && q then 0x211000 else
  if x == 50 && y == 114 && p && q then 0x202000 else
  if x == 50 && y == 165 && p && !q then 0x206000 else
  if x == 50 && y == 165 && p && q then 0x206000 else
  if x == 40 && y == 50 && !p && q then 0x206000 else
  if x == 27 && y == 50 && p && !q then 0x207000 else
  if x == 137 && y == 158 && p && !q then 0x210000 else
  if x == 137 && y == 158 && p && q then 0x211000 else
  if x == 114 && y == 137 && p && q then 0x210000 else
  if x == 137 && y == 165 && p && !q then 0x210000 else
  if x == 137 && y == 165 && p && q then 0x210000 else
  if x == 40 && y == 137 && !p && q then 0x210000 else
  if x == 40 && y == 137 && p && q then 0x210000 else
  if x == 27 && y == 137 && p && q then 0x210000 else
  if x == 114 && y == 158 && p && q then 0x211000 else
  if x == 158 && y == 165 && p && !q then 0x211000 else
  if x == 158 && y == 165 && p && q then 0x211000 else
  if x == 40 && y == 158 && !p && q then 0x211000 else
  if x == 40 && y == 158 && p && q then 0x211000 else
  if x == 27 && y == 158 && !p && q then 0x211000 else
  if x == 27 && y == 158 && p && q then 0x211000 else
  if x == 40 && y == 114 && !p && q then 0x202000 else
  if x == 40 && y == 114 && p && q then 0x202000 else
  if x == 27 && y == 40 && p && q then 0x219000 else
  if x == 50 && y == 137 && !p && !q then 0x10000 else
  if x == 137 && y == 158 && !p && !q then 0x11000 else
  if x == 137 && y == 158 && !p && q then 0x10000 else
  if x == 137 && y == 165 && !p && !q then 0x10000 else
  if x == 137 && y == 165 && !p && q then 0x10000 else
  if x == 40 && y == 137 && !p && !q then 0x10000 else
  if x == 40 && y == 137 && p && !q then 0x10000 else
  if x == 27 && y == 137 && p && !q then 0x10000 else
  if x == 158 && y == 165 && !p && !q then 0x11000 else
  if x == 158 && y == 165 && !p && q then 0x11000 else
  if x == 40 && y == 158 && !p && !q then 0x11000 else
  if x == 40 && y == 158 && p && !q then 0x11000 else
  if x == 27 && y == 158 && !p && !q then 0x11000 else
  if x == 27 && y == 158 && p && !q then 0x11000 else
  if x == 27 && y == 40 && !p && !q then 0x19000 else
  if x == 27 && y == 114 && !p && q then 0xe000 else
  if x == 50 && y == 137 && p && !q then 0x7000 else
  if x == 50 && y == 137 && p && q then 0x7000 else
  if x == 50 && y == 158 && !p && !q then 0x6000 else
  if x == 50 && y == 114 && !p && q then 0x6000 else
  if x == 50 && y == 165 && !p && !q then 0x6000 else
  if x == 50 && y == 165 && !p && q then 0x6000 else
  if x == 40 && y == 50 && !p && !q then 0x6000 else
  if x == 40 && y == 50 && p && !q then 0x6000 else
  if x == 27 && y == 50 && !p && !q then 0x6000 else
  if x == 27 && y == 50 && !p && q then 0x7000 else
  if x == 27 && y == 50 && p && q then 0x7000 else
  if x == 50 && y == 114 && !p && !q then 0x2000 else
  if x == 50 && y == 114 && p && !q then 0x2000 else
  if x == 114 && y == 137 && !p && !q then 0x2000 else
  if x == 114 && y == 158 && !p && !q then 0x2000 else
  if x == 114 && y == 165 && !p && q then 0x2000 else
  if x == 40 && y == 114 && !p && !q then 0x2000 else
  if x == 40 && y == 114 && p && !q then 0x2000 else
  if x == 27 && y == 114 && p && !q then 0x2000 else
  if x == 27 && y == 114 && !p && !q then 0x0 else
  if x == 27 && y == 114 && p && q then 0x0 else
  0

def instr (x y : ℕ) (p q : Bool) (i : ℕ) := (script x y p q >>> (12*i)) % 4096

def test (t s : OI.Search.Triple) (p q : Bool) :=
  RH.Search.run rules (instr t.1 s.1 p q) conflict 40 1
    (yes t p ||| yes s q) (yes t (!p) ||| yes s (!q))

end RH
