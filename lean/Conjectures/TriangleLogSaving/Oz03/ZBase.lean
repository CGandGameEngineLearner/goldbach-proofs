import Conjectures.TriangleLogSaving.Ow03.Free
import Conjectures.TriangleLogSaving.Ow03.Base
import Conjectures.TriangleLogSaving.Ou01.Bridge

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

namespace OZ03Ext
open PairErasure Finset OW02 OV01 OV03
open scoped Classical
noncomputable section

def mixed := (OU02.fixes.powersetCard 3).filter fun H => ¬ OW02.safe H
def ready3 := mixed.filter fun H => ∀ P ∈ H.powersetCard 2, OW02.unique P
def uniqueOn (G : Rows) := ∀ w v : ℕ → ℝ, Pos w → Pos v →
    (∀ U ∈ G, (obs U w)^2 = (obs U v)^2) → ∀ x ∈ D, w x = v x
def lost (H : Rows) := (M ∪ H).filter fun C => ¬uniqueOn ((M ∪ H).erase C)
def bad := ready3.filter fun H => (lost H).Nonempty
def covers := M.powerset.filter fun A => ∀ H ∈ bad, (lost H ∩ A).Nonempty
def req : Rows := {OU02.r 75,OU02.r 104,OU02.r 109,OU02.r 125,OU02.r 126,OU02.r 157}
def verdict := bad.card = 25 ∧ (∀ A ∈ covers, 8 ≤ A.card) ∧
  (covers.filter fun A => A.card = 8) =
    {req ∪ {OU02.r 46,OU02.r 112},req ∪ {OU02.r 46,OU02.r 128},
     req ∪ {OU02.r 108,OU02.r 112},req ∪ {OU02.r 108,OU02.r 128}}

def first (b : ℕ) := if b = 2 then 10 else 1
def second (b : ℕ) := if b = 0 then 10 else 25
def pair (b : ℕ) : Rows := {w (first b),w (second b)}
def pack (b k : ℕ) : Rows := insert (w k) (pair b)
def pool (b : ℕ) : Finset ℕ :=
  if b = 0 then {0,2,3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41} else
  if b = 1 then {0,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41} else
  {0,1,2,3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,22,23,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41}

def combos := (range 3).biUnion fun b => (pool b).image (pack b)
end
end OZ03Ext
