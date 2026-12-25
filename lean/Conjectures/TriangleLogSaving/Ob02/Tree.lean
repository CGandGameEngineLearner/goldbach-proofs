import Conjectures.TriangleLogSaving.Ob02.Neighbors
import Conjectures.TriangleLogSaving.Ob02.Spectrum
namespace OBTwo
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
def eliminate (p : ZV) (i : ℕ) (q : ZV) : ZV := fun j => p i * q j - q i * p j
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
def descend (N : List ℕ) (i : ℕ) := (neighbors i).filter fun k => decide (k ∈ N)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
def safe : ℕ → List ℕ → List ZV → Bool
  | 0,N,_ => N.isEmpty
  | _+1,_,[] => false
  | n+1,N,p::ps => N.all fun i => decide (p i ≠ 0) &&
      safe n (descend N i) (ps.map (eliminate p i))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
def pass (i : ℕ) : Prop :=
  za i ≠ 0 ∧ safe 3 (neighbors i) ([zb,zc,zd].map (eliminate za i)) = true
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
instance (i : ℕ) : Decidable (pass i) := by unfold pass; infer_instance
end OBTwo
