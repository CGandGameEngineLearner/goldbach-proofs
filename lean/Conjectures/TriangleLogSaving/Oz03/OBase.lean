import Conjectures.TriangleLogSaving.Oz01
import Conjectures.TriangleLogSaving.Oz03.ZMasks

namespace Z3
open Finset OV03 PairErasure OW02 OZ01
open scoped Classical
noncomputable section

def specials : Finset Rows := stars.powersetCard 2
def base4 (H : Rows) := (specials.filter fun P => P ⊆ H).biUnion blocks
def adjRows (H : Rows) : Rows :=
  if H = stars then leftRows ∪ rightRows
  else if w 18 ∈ H then leftRows else ∅
def extra4 (H : Rows) := (adjRows H).image fun U => insert U H
def all4 (H : Rows) := base4 H ∪ extra4 H
def extra5 := (leftRows ×ˢ rightRows).image fun p => stars ∪ {p.1,p.2}
def five := ((M ∪ stars).powersetCard 5).filter fun F =>
    ∃ m : ℕ → ℝ, Pos m ∧ ∀ C ∈ F, obs C m = 0
def survive := OZ03Ext.mixed.filter fun H => OZ03Ext.lost H = ∅
def n (j : ℕ) := (survive.filter fun H => (OU02.quads (M ∪ H)).card = j).card
def verdict := survive.card = 84 ∧ n 6 = 80 ∧ n 9 = 3 ∧
  (survive.filter fun H => (OU02.quads (M ∪ H)).card = 23) = {stars} ∧ five.card = 6
end
end Z3
