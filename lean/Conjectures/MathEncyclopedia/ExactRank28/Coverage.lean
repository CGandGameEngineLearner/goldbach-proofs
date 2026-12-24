import Conjectures.MathEncyclopedia.ExactRank28.PrimeTable
import Conjectures.MathEncyclopedia.ExactRank28.Dictionary
import Conjectures.MathEncyclopedia.ExactRank28.Columns0
import Conjectures.MathEncyclopedia.ExactRank28.R15
import Conjectures.MathEncyclopedia.ExactRank28.R16
import Conjectures.MathEncyclopedia.ExactRank28.R32
import Conjectures.MathEncyclopedia.ExactRank28.R33
import Conjectures.MathEncyclopedia.ExactRank28.R47
import Conjectures.MathEncyclopedia.ExactRank28.X18
import Conjectures.MathEncyclopedia.ExactRank28.X19

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/
/-
The integer relations were re-encoded and elimination recalculated for this proof.
Relation sources include Klagsbrun, Sherman and Weigandt and the Elkies rank 28
project by Touko Ursin. No license is claimed for the mathematical pairs.
Full provenance and licensing information appear in the entry file.
-/

namespace Elkies28.Cert.Stored
open Elkies28.Rel
noncomputable def target (i : Nat) := colId (PTable.entry i).1 (PTable.entry i).2
noncomputable def keyAt (x : Tree) (i : Nat) : Nat :=
  sl (get x 15 i) (Nat.mul 16 (Nat.land i 255)) 65535
noncomputable def hit (x : Tree) (i : Nat) : Bool :=
  let j := keyAt x i
  Nat.blt j 62295 && Nat.beq (colAt cc j) (target i)
noncomputable def hits (x : Tree) (lo : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun j ih => @Bool.rec (fun _ => Bool) false ih (hit x (Nat.add lo j)))
noncomputable def badHits (indices : List Nat) :=
  badCols.all fun c =>
    indices.any fun j => Nat.blt j 62295 && Nat.beq (colAt cc j) c
end Elkies28.Cert.Stored

namespace Elkies28.Cert.Stored
def sources : Tree := (.n (.n (.n (.n (.n cv0 cv1) (.n cv2 cv3)) (.n (.n cv4 cv5) (.n cv6 cv7))) (.n (.n (.n cv8 cv9) (.n cv10 cv11)) (.n (.n cv12 cv13) (.n cv14 cv15)))) (.n (.n (.n (.n cv16 cv17) (.n cv18 cv19)) (.n (.n cv20 cv21) (.n cv22 cv23))) (.n (.n (.n cv24 cv25) (.n cv26 cv27)) (.n (.n cv28 cv29) (.n cv30 cv31)))))
def badSources : List Nat := [9265, 5, 3, 4, 9266, 9267, 1, 2, 42637, 49055, 9268, 0, 34810, 48917, 9269, 6, 9270, 7]
theorem badAll : badHits badSources = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover0 : hits sources 0 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover4096 : hits sources 4096 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover8192 : hits sources 8192 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover12288 : hits sources 12288 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover16384 : hits sources 16384 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover20480 : hits sources 20480 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover24576 : hits sources 24576 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover28672 : hits sources 28672 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover32768 : hits sources 32768 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover36864 : hits sources 36864 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover40960 : hits sources 40960 4096 = true := by decide +kernel
set_option maxRecDepth 30000 in
theorem cover45056 : hits sources 45056 4054 = true := by decide +kernel
end Elkies28.Cert.Stored
