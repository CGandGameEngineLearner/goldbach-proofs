import Conjectures.TriangleLogSaving.Or01.ScanBits

namespace OR01.Triples

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block18 : verify 18 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block17 : verify 17 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block16 : verify 16 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block15 : verify 15 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block14 : verify 14 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block13 : verify 13 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block12 : verify 12 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block11 : verify 11 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block10 : verify 10 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block9 : verify 9 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block8 : verify 8 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block7 : verify 7 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block6 : verify 6 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block5 : verify 5 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block4 : verify 4 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block3 : verify 3 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block2 : verify 2 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block1 : verify 1 = true := by decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 120000000 in
private lemma block0 : verify 0 = true := by decide +kernel

lemma verified (i : ℕ) (hi : i < 19) : verify i = true := by
  interval_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18

end OR01.Triples
