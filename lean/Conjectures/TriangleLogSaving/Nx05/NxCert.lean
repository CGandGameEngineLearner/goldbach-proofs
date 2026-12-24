import Conjectures.TriangleLogSaving.Nx05.NxData
namespace NXF
open Finset

def rel (z : ℕ → ℤ) (x : ℕ) :=
   (∑ i ∈ I, if x ∈ L i then -(z i) else z i) = 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
instance (z : ℕ → ℤ) (x : ℕ) : Decidable (rel z x) := by unfold rel;infer_instance

def logit (z : ℕ → ℤ) (i : ℕ) := (∑ x ∈ D, z x) - 2 * ∑ x ∈ R i, z x
def Fits (z d : ℕ → ℤ) (m M : ℤ) (S : Finset ℕ) :=
    (∀ x : Fin 171, m ≤ z x.val ∧ z x.val ≤ M ∧ |d x.val| ≤ 10000) ∧
    (∀ i : Fin 175, (logit d i.val ≠ 0 ↔ i.val ∈ S) ∧
       (i.val ∈ S → logit z i.val = 0))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
instance (z d : ℕ → ℤ) (m M : ℤ) (S : Finset ℕ) : Decidable (Fits z d m M S) := by
  unfold Fits; infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma hitTwo : Fits A B 1 160 {69,89} := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma hitThree : Fits C G 72 2250 {5,12,24} := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma colU : ∀ x : Fin 171, rel U x.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma colV : ∀ x : Fin 171, rel V x.val := by decide +kernel
end NXF
