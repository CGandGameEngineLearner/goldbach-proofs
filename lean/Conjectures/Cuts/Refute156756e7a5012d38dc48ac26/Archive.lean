import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify2
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify5
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify10
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify16
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify22
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify29
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify36
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify44
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify53
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify63
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Verify70
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Sound

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards

def archive : List Output := [layer1, layer2, layer3, layer4, layer5, layer6, layer7, layer8, layer9, layer10, layer11, layer12, layer13, layer14, layer15, layer16, layer17, layer18, layer19, layer20, layer21, layer22, layer23, layer24, layer25, layer26, layer27, layer28, layer29, layer30, layer31, layer32, layer33, layer34, layer35, layer36, layer37, layer38, layer39, layer40, layer41, layer42, layer43, layer44, layer45, layer46, layer47, layer48, layer49, layer50, layer51, layer52, layer53, layer54, layer55, layer56, layer57, layer58, layer59, layer60, layer61, layer62, layer63, layer64, layer65, layer66, layer67, layer68, layer69, layer70]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem assembled : certified a0 archive :=
  certified_cons (s := layer1) layer1OK.down <|
  certified_cons (s := layer2) layer2OK.down <|
  certified_cons (s := layer3) layer3OK.down <|
  certified_cons (s := layer4) layer4OK.down <|
  certified_cons (s := layer5) layer5OK.down <|
  certified_cons (s := layer6) layer6OK.down <|
  certified_cons (s := layer7) layer7OK.down <|
  certified_cons (s := layer8) layer8OK.down <|
  certified_cons (s := layer9) layer9OK.down <|
  certified_cons (s := layer10) layer10OK.down <|
  certified_cons (s := layer11) layer11OK.down <|
  certified_cons (s := layer12) layer12OK.down <|
  certified_cons (s := layer13) layer13OK.down <|
  certified_cons (s := layer14) layer14OK.down <|
  certified_cons (s := layer15) layer15OK.down <|
  certified_cons (s := layer16) layer16OK.down <|
  certified_cons (s := layer17) layer17OK.down <|
  certified_cons (s := layer18) layer18OK.down <|
  certified_cons (s := layer19) layer19OK.down <|
  certified_cons (s := layer20) layer20OK.down <|
  certified_cons (s := layer21) layer21OK.down <|
  certified_cons (s := layer22) layer22OK.down <|
  certified_cons (s := layer23) layer23OK.down <|
  certified_cons (s := layer24) layer24OK.down <|
  certified_cons (s := layer25) layer25OK.down <|
  certified_cons (s := layer26) layer26OK.down <|
  certified_cons (s := layer27) layer27OK.down <|
  certified_cons (s := layer28) layer28OK.down <|
  certified_cons (s := layer29) layer29OK.down <|
  certified_cons (s := layer30) layer30OK.down <|
  certified_cons (s := layer31) layer31OK.down <|
  certified_cons (s := layer32) layer32OK.down <|
  certified_cons (s := layer33) layer33OK.down <|
  certified_cons (s := layer34) layer34OK.down <|
  certified_cons (s := layer35) layer35OK.down <|
  certified_cons (s := layer36) layer36OK.down <|
  certified_cons (s := layer37) layer37OK.down <|
  certified_cons (s := layer38) layer38OK.down <|
  certified_cons (s := layer39) layer39OK.down <|
  certified_cons (s := layer40) layer40OK.down <|
  certified_cons (s := layer41) layer41OK.down <|
  certified_cons (s := layer42) layer42OK.down <|
  certified_cons (s := layer43) layer43OK.down <|
  certified_cons (s := layer44) layer44OK.down <|
  certified_cons (s := layer45) layer45OK.down <|
  certified_cons (s := layer46) layer46OK.down <|
  certified_cons (s := layer47) layer47OK.down <|
  certified_cons (s := layer48) layer48OK.down <|
  certified_cons (s := layer49) layer49OK.down <|
  certified_cons (s := layer50) layer50OK.down <|
  certified_cons (s := layer51) layer51OK.down <|
  certified_cons (s := layer52) layer52OK.down <|
  certified_cons (s := layer53) layer53OK.down <|
  certified_cons (s := layer54) layer54OK.down <|
  certified_cons (s := layer55) layer55OK.down <|
  certified_cons (s := layer56) layer56OK.down <|
  certified_cons (s := layer57) layer57OK.down <|
  certified_cons (s := layer58) layer58OK.down <|
  certified_cons (s := layer59) layer59OK.down <|
  certified_cons (s := layer60) layer60OK.down <|
  certified_cons (s := layer61) layer61OK.down <|
  certified_cons (s := layer62) layer62OK.down <|
  certified_cons (s := layer63) layer63OK.down <|
  certified_cons (s := layer64) layer64OK.down <|
  certified_cons (s := layer65) layer65OK.down <|
  certified_cons (s := layer66) layer66OK.down <|
  certified_cons (s := layer67) layer67OK.down <|
  certified_cons (s := layer68) layer68OK.down <|
  certified_cons (s := layer69) layer69OK.down <|
  certified_cons (s := layer70) layer70OK.down <|
  certified_end lastOK.down

-- A hint encodes the divisor in its upper bits and the table in its low bit.
-- A zero divisor field requests a Fermat check.

end Shards
