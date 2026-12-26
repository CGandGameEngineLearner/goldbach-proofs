import Conjectures.TriangleLogSaving.Oz03.Zp2Matrix
import Conjectures.TriangleLogSaving.Oz03.Zp2Cover
import Conjectures.TriangleLogSaving.Oz03.Zp2Checked
import Conjectures.TriangleLogSaving.Oz03.ZCross

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

namespace OZ03Rows2
open Finset Cover Gale

def df (j : ℕ) := frame (4171+j)

def aa (j : ℕ) := (df j).a.1
def bb (j : ℕ) := (df j).b.1
def cc (j : ℕ) := (df j).c.1
def ff (j r : ℕ) := frame (4208 + 3*j + r)

def pairOK (a b : ℕ) (f : Frame) : Bool :=
  Cover.valid f && Gale.eval f && decide (a ∈ f.foot) && decide (b ∈ f.foot)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem geometry :
    OZ03Ext.pool 2 ⊆ range 42 ∧
    ∀ j ∈ range 37, let a := aa j; let b := bb j; let c := cc j
    a ∈ I ∧ b ∈ I ∧ c ∈ I ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (df j).d.1 = c ∧ pairOK a b (ff j 0) = true ∧
    pairOK a c (ff j 1) = true ∧ pairOK b c (ff j 2) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem extra_test : ∀ k ∈ OZ03Ext.pool 2, ∀ j ∈ range 37,
    detCheck k (aa j) (bb j) (cc j) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
theorem avoid : ∀ k ∈ OZ03Ext.pool 2, ∀ j ∈ range 37,
    ∃ i ∈ ({aa j,bb j,cc j} : Finset ℕ),
      row i ≠ OW02.w k ∧
      ¬ ((row i ∩ OW02.w k).Nonempty ∧ ¬ row i ⊆ OW02.w k ∧ ¬ OW02.w k ⊆ row i) := by
  decide +kernel

end OZ03Rows2
