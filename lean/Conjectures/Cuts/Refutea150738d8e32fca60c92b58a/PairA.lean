import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.Base
/- SPDX-License-Identifier: Apache-2.0
Part of the KT05 refutation; see the entry module for provenance. -/
namespace KAO
open Finset PairCert
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe0 : [0,1,2,3,4,5,6].all pairAt = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe1 : [7,8,9,10,11,12,13].all pairAt = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe2 : [14,15,16,17,18,19,20].all pairAt = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe3 : [21,22,23,24,25,26,27,28].all pairAt = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe4 : [29,30,31,32,33,34,35,36].all pairAt = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe5 : [37,38,39,40,41,42,43,44,45].all pairAt = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe6 : [46,47,48,49,50,51,52,53,54].all pairAt = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe7 : [55,56,57,58,59,60,61,62,63,64].all pairAt = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe8 : [65,66,67,68,69,70,71,72,73,74,75].all pairAt = true := by decide +kernel
end KAO
