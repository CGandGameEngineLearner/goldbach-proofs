import Conjectures.TriangleLogSaving.Dn03.Reduction
import Conjectures.TriangleLogSaving.Dn03.Combine
import Conjectures.TriangleLogSaving.Dn03.ForkSound
import Conjectures.TriangleLogSaving.Dn03.BoundAll
import Conjectures.TriangleLogSaving.Dn03.Cases0
import Conjectures.TriangleLogSaving.Dn03.Cases1
import Conjectures.TriangleLogSaving.Dn03.Cases2
import Conjectures.TriangleLogSaving.Dn03.Cases3
import Conjectures.TriangleLogSaving.Dn03.Cases4
import Conjectures.TriangleLogSaving.Dn03.Cases5
import Conjectures.TriangleLogSaving.Dn03.Cases6
import Conjectures.TriangleLogSaving.Dn03.Cases7
import Conjectures.TriangleLogSaving.Dn03.Cases8
import Conjectures.TriangleLogSaving.Dn03.Cases9

namespace DN03

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
lemma union_all : triples = part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 := by decide +kernel

theorem consistent : Check := by
  have counts : triples.all tripleTest = true := by
    rw [union_all]
    simp only [List.all_append, checkPart0, checkPart1, checkPart2, checkPart3, checkPart4, checkPart5, checkPart6, checkPart7, checkPart8, checkPart9, Bool.and_self]
  have small (j : ℕ) (hj : j ∈ A) : ∃ cert, lowOK (j % 15015) cert = true :=
    ⟨_,(readBits checkedRows hj).2.2⟩
  exact sufficient small fork_sound beneficiary (owner_ok checkedRows counts)

end DN03

theorem Conjectures.TriangleLogSaving.Dn03 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
let U := (S \ T) ∪ (T \ S)
(∃ h ∈ Finset.range k,
  (∀ j ∈ U, ∃ b ∈ A, b ≠ j ∧ ((j+h) % k = b ∨ (b+h) % k = j)) ∨
  (∀ j ∈ U, ∃ b ∈ A, b ≠ j ∧ (b+j) % k = h)) → G S = G T) := by
  exact DN03.reduction DN03.consistent
