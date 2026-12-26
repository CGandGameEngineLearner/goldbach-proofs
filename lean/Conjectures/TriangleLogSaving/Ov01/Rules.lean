import Conjectures.TriangleLogSaving.Ov01.Overlap
import Conjectures.TriangleLogSaving.Ou01.Assembly

/- We compress the ten exact dependencies of OU01 (PairErasure)
   by taking three integer moments. Nonvanishing of their determinant
   excludes a triple. Passing this test only generates candidates.
   For every survivor the full ten equations will be met exactly. -/
namespace OV01
open PairErasure Finset

def moment (e i : ℕ) : ℤ :=
  ∑ a ∈ checks, ((a - 170 : ℕ) : ℤ)^e * z a i

def det (i j k : ℕ) : ℤ :=
  moment 1 i * (moment 2 j * moment 3 k - moment 2 k * moment 3 j) +
  moment 2 i * (moment 3 j * moment 1 k - moment 3 k * moment 1 j) +
  moment 3 i * (moment 1 j * moment 2 k - moment 1 k * moment 2 j)

def jump (i : ℕ) : ℤ := moment 2 i - moment 1 i

def pass (i j k : ℕ) : Bool :=
  (det i j k == 0) &&
  ((jump i == 0) || (jump j != 0) || (jump k != 0)) &&
  ((jump j == 0) || (jump k != 0) || (jump i != 0)) &&
  ((jump k == 0) || (jump i != 0) || (jump j != 0))

def ahead (i : ℕ) : List ℕ :=
  (List.range 181).filter fun j => decide (i < j) && edge i j

def pairs : List (ℕ × ℕ) :=
  (List.range 181).flatMap fun i =>
    (ahead i).map fun j => (i,j)

def tris : List (ℕ × ℕ × ℕ) :=
  pairs.flatMap fun p =>
    ((ahead p.2).filter fun k => edge p.1 k).map fun k => (p.1,p.2,k)

def doublets := pairs.filter fun p => tag.testBit p.1 && tag.testBit p.2
def triplets := tris.filter fun t => pass t.1 t.2.1 t.2.2

def certified (i j k : ℕ) : Prop :=
  (∀ a ∈ extra, z a i = z a j) ∧
  (k ∈ fam ∨ ∀ a ∈ extra, z a j = z a k) ∧
  (z 171 i ≠ z 171 j ∧ z 171 i ≠ z 171 k ∧ z 171 j ≠ z 171 k ∧ z 171 k ≠ 0) ∧
  parity i j k = true

instance (i j k : ℕ) : Decidable (certified i j k) := by unfold certified; infer_instance

end OV01
