import Mathlib
import Conjectures.TriangleLogSaving.Hj05.Core
import Conjectures.TriangleLogSaving.Hj06.Realize
import Conjectures.TriangleLogSaving.Hj06.Complete

namespace H6

private theorem column_ok (i : ℕ) (hi : i < 127) (k : ℕ) (hk : k < 786432)
    (hq : (H5.qAt k).Prime) :
    (H5.fastCol i).testBit k = true ↔ H5.bit (H5.qAt k) (Nat.nth Nat.Prime i) = 1 := by
  obtain ⟨e,hp,hb⟩ := H5.primeAt_spec i hi
  rw [H5.fastCol_ok i hi, ← e]
  exact H5.column_spec _ hp hb k hk hq

private theorem evidence : Facts := by
  refine ⟨?_,?_,column_ok,?_,?_⟩
  · intro j hj hv
    rw [H5.dataP_ok] at hv
    exact (H5.sieveP_spec H5.per j hj).mp hv
  · intro k hk hv
    rw [H5.dataQ_ok] at hv
    exact (H5.sieveQ_spec H5.per k hk).mp hv
  · intro a b c ht
    obtain ⟨hu,hne,hw⟩ := H5.trio_spec a b c ht
    refine ⟨H5.entries a b c,hu,hne,hw,?_⟩
    intro k hk hq
    exact (H5.joint_spec H5.fastCol (by rfl) column_ok a b c ht k hk hq).mp
  · intro s m hm hm' ha hb
    exact (H5.tile_iff H5.split_disjoint s).mpr ⟨m,hm,hm',ha,hb⟩

end H6

theorem Conjectures.TriangleLogSaving.Hj06 : (open scoped Classical in
let bit := fun (q l : ℕ) =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = l % q then (0 : ℕ) else 1
let E := (Finset.Ico 1048576 2097152).filter fun n => Even n ∧ ¬ 3 ∣ n
let ps := fun (n : ℕ) => (Finset.Icc 5 524288).filter fun p =>
  Nat.Prime p ∧ Nat.Prime (n-p)
let lab := fun (p : ℕ) => p/2 % 4096
let test := fun (n p : ℕ) (U : Finset ℕ) =>
  Even (∑ i ∈ U, bit (n-p) (Nat.nth Nat.Prime i))
let tile := fun (A B : Finset ℕ) =>
  A.card = 64 ∧ B.card = 64 ∧
  ∀ r ∈ Finset.range 4096, ((A ×ˢ B).filter fun z => (z.1+z.2) % 4096 = r).card = 1
let lift := fun n (S : Finset ℕ) (f : ℕ → ℕ) =>
  ∀ x ∈ S, f x ∈ ps n ∧ lab (f x) = x
let full := fun n (S : Finset ℕ) (g : ℕ → ℕ) =>
  ∀ V ∈ (Finset.range 127).powerset, V.Nonempty → ∃ x ∈ S, ¬ test n (g x) V
∀ n ∈ E, ∃ A B : Finset ℕ, tile A B ∧
  (let S := A ∪ B
   ∃ U ∈ (Finset.range 127).powerset, U.Nonempty ∧ U.card ≤ 3 ∧
     ∃ f g : ℕ → ℕ, lift n S f ∧ lift n S g ∧
       (∀ x ∈ S, test n (f x) U) ∧ full n S g ∧
       (S.filter fun x => f x ≠ g x).card = 1)) := by
  exact H6.solve H6.evidence H6.pages_ok H6.complete
