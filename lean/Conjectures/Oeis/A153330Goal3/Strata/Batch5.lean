import Conjectures.Oeis.A153330Goal3.Strata.Fast

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Term
open Strata.Packed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup5_0 : Batch 5 table0 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup5_1 : Batch 5 table1 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup5_2 : Batch 5 table2 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup5_3 : Batch 5 table3 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup5_4 : Batch 5 table4 := ⟨by decide +kernel⟩

theorem slope5 : portion 5 caps = true :=
  combine 5 _ _ (combine 5 _ _ (combine 5 _ _ (combine 5 _ _ (zgroup5_0.ok) zgroup5_1.ok) zgroup5_2.ok) zgroup5_3.ok) zgroup5_4.ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup6_0 : Batch 6 table0 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup6_1 : Batch 6 table1 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup6_2 : Batch 6 table2 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup6_3 : Batch 6 table3 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup6_4 : Batch 6 table4 := ⟨by decide +kernel⟩

theorem slope6 : portion 6 caps = true :=
  combine 6 _ _ (combine 6 _ _ (combine 6 _ _ (combine 6 _ _ (zgroup6_0.ok) zgroup6_1.ok) zgroup6_2.ok) zgroup6_3.ok) zgroup6_4.ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup7_0 : Batch 7 table0 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup7_1 : Batch 7 table1 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup7_2 : Batch 7 table2 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup7_3 : Batch 7 table3 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup7_4 : Batch 7 table4 := ⟨by decide +kernel⟩

theorem slope7 : portion 7 caps = true :=
  combine 7 _ _ (combine 7 _ _ (combine 7 _ _ (combine 7 _ _ (zgroup7_0.ok) zgroup7_1.ok) zgroup7_2.ok) zgroup7_3.ok) zgroup7_4.ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup8_0 : Batch 8 table0 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup8_1 : Batch 8 table1 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup8_2 : Batch 8 table2 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup8_3 : Batch 8 table3 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup8_4 : Batch 8 table4 := ⟨by decide +kernel⟩

theorem slope8 : portion 8 caps = true :=
  combine 8 _ _ (combine 8 _ _ (combine 8 _ _ (combine 8 _ _ (zgroup8_0.ok) zgroup8_1.ok) zgroup8_2.ok) zgroup8_3.ok) zgroup8_4.ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup9_0 : Batch 9 table0 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup9_1 : Batch 9 table1 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup9_2 : Batch 9 table2 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup9_3 : Batch 9 table3 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup9_4 : Batch 9 table4 := ⟨by decide +kernel⟩

theorem slope9 : portion 9 caps = true :=
  combine 9 _ _ (combine 9 _ _ (combine 9 _ _ (combine 9 _ _ (zgroup9_0.ok) zgroup9_1.ok) zgroup9_2.ok) zgroup9_3.ok) zgroup9_4.ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup10_0 : Batch 10 table0 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup10_1 : Batch 10 table1 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup10_2 : Batch 10 table2 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup10_3 : Batch 10 table3 := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def zgroup10_4 : Batch 10 table4 := ⟨by decide +kernel⟩

theorem slope10 : portion 10 caps = true :=
  combine 10 _ _ (combine 10 _ _ (combine 10 _ _ (combine 10 _ _ (zgroup10_0.ok) zgroup10_1.ok) zgroup10_2.ok) zgroup10_3.ok) zgroup10_4.ok

end Strata.Term

end A153330Goal3Proof
