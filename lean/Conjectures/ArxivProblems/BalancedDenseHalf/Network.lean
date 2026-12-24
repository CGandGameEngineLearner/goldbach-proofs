import Conjectures.ArxivProblems.BalancedDenseHalf.Flags

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

namespace Flag

def ids : List Index := [0,1,2,3,4,5]

def rank (f : Index → Index) :=
  (f 0).val + 6*(f 1).val + 36*(f 2).val + 216*(f 3).val +
    1296*(f 4).val + 7776*(f 5).val

def proper (p : ℕ) : Bool :=
  rank (decode p) == p &&
    ids.all fun i => ids.all fun j => (i == j) || !(decode p i == decode p j)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
theorem order_valid : order.all proper = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem order_chain : order.IsChain (· < ·) := by decide +kernel

set_option maxRecDepth 7000 in
theorem order_length : order.length = 720 := by decide +kernel

theorem order_nodup : order.Nodup := order_chain.pairwise.nodup

theorem rank_eq {p : ℕ} (h : p ∈ order) : rank (decode p) = p := by
  have ht : proper p = true := List.all_eq_true.mp order_valid p h
  simp only [proper,Bool.and_eq_true,beq_iff_eq] at ht
  exact ht.1

theorem decode_bijective {p : ℕ} (h : p ∈ order) : Function.Bijective (decode p) := by
  have ha (i : Index) : i ∈ ids := by fin_cases i <;> decide
  have ht : proper p = true := List.all_eq_true.mp order_valid p h
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j hij
  simp only [proper, Bool.and_eq_true,List.all_eq_true] at ht
  simpa [hij] using ht.2 i (ha i) j (ha j)

noncomputable section
open scoped Classical

def perm (p : ℕ) : Equiv.Perm Index :=
  if h : p ∈ order then Equiv.ofBijective _ (decode_bijective h) else Equiv.refl _

theorem perm_eq {p : ℕ} (h : p ∈ order) : ⇑(perm p) = decode p := by
  unfold perm; rw [dif_pos h]; rfl

theorem perm_injective : Set.InjOn perm ↑order.toFinset := by
  intro p hp q hq he
  replace hp := List.mem_toFinset.mp hp
  replace hq := List.mem_toFinset.mp hq
  have hh : decode p = decode q := by rw [← perm_eq hp,← perm_eq hq,he]
  exact (rank_eq hp).symm.trans ((congrArg rank hh).trans (rank_eq hq))

theorem perm_image : order.toFinset.image perm = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_iff.mpr perm_injective, List.toFinset_card_of_nodup order_nodup,
    order_length,Fintype.card_perm]
  norm_num [Index,Nat.factorial]

theorem gain_eq (B : Net) : gain B = ∑ σ : Equiv.Perm Index, value (act B σ) := by
  rw [← perm_image,Finset.sum_image perm_injective,List.sum_toFinset _ order_nodup]
  unfold gain
  apply congrArg List.sum
  exact List.map_congr_left fun p hp => by rw [perm_eq hp]

theorem gain_invariant (B : Net) (σ : Equiv.Perm Index) : gain (act B σ) = gain B := by
  rw [gain_eq,gain_eq]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

end
end Flag

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

namespace Flag

theorem bit_bound {r n : ℕ} (b : Bool) (h : n < r) : Nat.bit b n < 2*r := by
  cases b <;> simp [Nat.bit] <;> omega

theorem code_lt (B : Net) : code B < 32768 := by
  change code B < 2*(2*(2*(2*(2*(2*(2*(2*(2*(2*(2*(2*(2*(2*(2*(1)))))))))))))))
  unfold code
  iterate 15 apply bit_bound
  decide

theorem at_code (B : Net) {i j : Index} (h : i < j) :
    net (code B) i j = B i j := by
  fin_cases i <;> fin_cases j <;> try (exfalso; revert h; decide)
  · change (code B).testBit 0 = B 0 1
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (0)) = B 0 2
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (0)))) = B 0 3
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0))))))) = B 0 4
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0))))))))))) = B 0 5
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (0))) = B 1 2
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0))))) = B 1 3
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))))))) = B 1 4
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))))))))))) = B 1 5
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))))) = B 2 3
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0))))))))) = B 2 4
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0))))))))))))) = B 2 5
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))))))))) = B 3 4
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0)))))))))))))) = B 3 5
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]
  · change (code B).testBit (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (0))))))))))))))) = B 4 5
    simp only [code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]

theorem net_symm (m : ℕ) (i j : Index) : net m i j = net m j i := by
  unfold net address
  congr 1
  fin_cases i <;> fin_cases j <;> decide

def Symm (B : Net) := ∀ i j, B i j = B j i

theorem code_edge {B : Net} (hs : Symm B) {i j : Index} (h : i ≠ j) :
    net (code B) i j = B i j := by
  rcases lt_or_gt_of_ne h with h|h
  · exact at_code B h
  · rw [net_symm,at_code B h,hs j]

theorem value_congr {B C : Net} (hh : ∀ i j : Index, i ≠ j → B i j = C i j) :
    value B = value C := by
  simp only [value,root,wing,
    hh 0 1 (by decide),
    hh 0 2 (by decide),
    hh 1 2 (by decide),
    hh 0 3 (by decide),
    hh 1 3 (by decide),
    hh 2 3 (by decide),
    hh 0 4 (by decide),
    hh 1 4 (by decide),
    hh 2 4 (by decide),
    hh 3 4 (by decide),
    hh 0 5 (by decide),
    hh 1 5 (by decide),
    hh 2 5 (by decide),
    hh 3 5 (by decide)]

theorem gain_congr {B C : Net} (hb : Symm B) (hc : Symm C) (he : code B = code C) :
    gain B = gain C := by
  rw [gain_eq,gain_eq]
  refine Finset.sum_congr rfl fun σ _ => value_congr ?_
  intro i j hij
  have hn := σ.injective.ne hij
  unfold act
  rw [← code_edge hb hn,← code_edge hc hn,he]

theorem bit_in_fold (L : List ℕ) (m : ℕ)
    (h : (L.foldr Nat.lor 0).testBit m = true) : ∃ j ∈ L, j.testBit m = true := by
  induction L with
  | nil => simp at h
  | cons a l ih =>
    change (a ||| l.foldr Nat.lor 0).testBit m = true at h
    rw [Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨j,hj,hj'⟩ := ih h
    exact ⟨j,List.mem_cons_of_mem a hj,hj'⟩

theorem reached {m : ℕ} {B : Net} (hs : Symm B)
    (h : (marks (net m)).testBit (code B) = true) :
    gain B = gain (net m) := by
  obtain ⟨j,hj,ht⟩ := bit_in_fold _ _ h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at ht
  rw [← perm_eq hp] at ht
  have hv : Symm (act (net m) (perm p)) := fun i j => net_symm _ _ _
  exact (gain_congr hs hv ht.symm).trans (gain_invariant _ _)

end Flag

end BDH
