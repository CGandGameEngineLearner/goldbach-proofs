import Conjectures.TriangleLogSaving.Ob02.NxData
import Conjectures.TriangleLogSaving.Ob02.Pack
namespace OBTwo
open Finset OBPack
def band (i : ℕ) := if i = 175 then D else R i
def cell (i x : ℕ) : ℤ := if x ∈ band i then 1 else 0
def atom (i x : ℕ) : ℤ := if i = x then 1 else 0
def book (i : ℕ) := ∑ x ∈ band i, B ^ x
def unitCode (x : ℕ) := B ^ x

structure Pivot where
 x : ℕ
 m : ℤ
 l : Sparse
 t : Sparse

def soundStep (v : Pivot) : Prop :=
  v.x < 171 ∧ v.m ≠ 0 ∧ (∀ p ∈ v.l, p.1 ∈ O) ∧
  mass v.l + mass ((v.x,v.m)::v.t) < B ∧
  mix book v.l = mix unitCode ((v.x,v.m)::v.t)
instance (v : Pivot) : Decidable (soundStep v) := by unfold soundStep; infer_instance
def allowed (v : Pivot) (done : List ℕ) : Prop :=
  ∀ p ∈ v.t, p.1 ∈ done
instance (v : Pivot) (done : List ℕ) : Decidable (allowed v done) := by unfold allowed; infer_instance
def okR (L : List Pivot) := ∀ v ∈ L, soundStep v
instance (L : List Pivot) : Decidable (okR L) := by unfold okR;infer_instance
def schedule : List Pivot → List ℕ → Bool
  | [], d => decide (∀ x : Fin 171, x.val ∈ d)
  | v::l, d => decide (allowed v d) && schedule l (v.x::d)
end OBTwo
