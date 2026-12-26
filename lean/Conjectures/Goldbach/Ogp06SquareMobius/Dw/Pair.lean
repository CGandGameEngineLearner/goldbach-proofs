import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Kernel

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Pair.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! The two consecutive elimination steps for each relative block. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  (S : Set f.V) (i : f.I)

theorem insert_injective : Function.Injective (insertPair D m S i) := by
  intro X Y g
  have z := congrArg (slice i) g
  rw [read_insert,read_insert] at z
  funext j k
  exact Subtype.ext (congrFun (congrFun z j) k)

theorem insert_zero : insertPair D m S i 0 = 0 := rfl

theorem insert_delta (t : Bool) (X : Array2 (prior D m S i)) :
    delta D m (ax i t) (insertPair D m S i X) =
    insertPair D m S i (blockOp D (A D m S i) (f.pair i).P (f.pair i).odd t X) := by
  apply slice_injective i
  rw [slice_diff,read_insert,read_insert]
  funext j k
  exact (block_pass D _ (of_A D m S i) _ _ _ X j k).symm

theorem old_add (v : f.V) (x : f.Store p) :
    x ∈ old D m (insert v S) ↔ x ∈ old D m S ∧ delta D m v x = 0 := by
  rw [old_iff,old_iff,Set.forall_mem_insert,and_comm]

def Lifts (v : f.V) (r t : ℕ) :=
  ∀ x ∈ old D m S, tame D r x →
    ∃ y ∈ old D m S, tame D t y ∧ delta D m v y = x

variable {r t : ℕ}
theorem pair_u (b : ∀ a, ax i a ∉ S) (hp : 2 < p)
    (cost : (f.pair i).price r r ≤ t) :
    Lifts D m S (ax i true) r t := by
  intro x e h
  obtain ⟨n,v⟩ := h
  have a := read_size D m S i b e v
  obtain ⟨X,d,g⟩ := u_pre _ (f.pair i) _ (cost_A D m S i r) hp cost a
  have r' : r ≤ t := ((f.pair i).width_le r).trans
    ((Nat.le_add_right _ _).trans (((f.pair i).price_le r r).trans cost))
  refine ⟨_,insert_mem D m S i b X,⟨_,insert_size D m S i r' d⟩,?_⟩
  rw [insert_delta,block_true,g,insert_read]

theorem pair_y (b : ∀ a, ax i a ∉ S) (hp : 2 < p)
    (init : m f.root = 1) (past : ga f.root ∈ S) (cost : (f.pair i).price r r ≤ t) :
    Lifts D m (insert (ax i true) S) (ax i false) r t := by
  intro x a h
  obtain ⟨n,v⟩ := h
  obtain ⟨e,u⟩ := (old_add D m S _ _).mp a
  have d := read_size D m S i b e v
  have z : DU D (A D m S i) (f.pair i).P (f.pair i).odd (readPair D m S i b e) = 0 := by
    apply insert_injective D m S i
    rw [insert_zero,← block_true,← insert_delta,insert_read,u]
  obtain ⟨X,y,c,g⟩ := y_pre _ _ (f.pair i) _ (cost_A D m S i r) (cost_J D m S i r)
    (J_left D m S i init past) (J_right D m S i init past) hp cost d z
  have r' : r ≤ t := ((f.pair i).width_le r).trans
    ((Nat.le_add_right _ _).trans (((f.pair i).price_le r r).trans cost))
  refine ⟨insertPair D m S i X,(old_add D m S _ _).mpr
    ⟨insert_mem D m S i b X,?_⟩,⟨_,insert_size D m S i r' y⟩,?_⟩
  · rw [insert_delta,block_true,c,insert_zero]
  rw [insert_delta,block_false,g,insert_read]

end OGP.Dw.Family
