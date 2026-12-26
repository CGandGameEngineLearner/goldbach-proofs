import Conjectures.TriangleLogSaving.Pa05.OV.Cross
import Mathlib.Algebra.BigOperators.Ring.Finset

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

namespace Balance

/- The eight regions come in four complementary pairs P and N.
Give one unit to each member of a pair when both occur. In addition,
give one unit to each of the four P regions when all four occur,
and independently do the same for the four N regions. This makes
the mass difference identical in all pairs. -/

def region (A B C : Finset ℕ) (a b c : Bool) : Finset ℕ :=
  D.filter fun x => (x ∈ A ↔ a = true) ∧ (x ∈ B ↔ b = true) ∧ (x ∈ C ↔ c = true)

lemma outside {A B C : Finset ℕ} (a : A.card ≤ 56) (b : B.card ≤ 56)
    (c : C.card ≤ 56) : (region A B C false false false).Nonempty := by
  have h : ¬ D ⊆ A ∪ B ∪ C := by
    intro e
    have h1 := card_le_card e
    have h2 := card_union_le (A ∪ B) C
    have h3 := card_union_le A B
    rw [D,card_range] at h1
    omega
  obtain ⟨x,hx,h'⟩ := not_subset.mp h
  simp only [mem_union,not_or] at h'
  exact ⟨x, by simp [region,hx,h'.1.1,h'.1.2,h'.2]⟩

noncomputable def distribute (S : Finset ℕ) (v : ℝ) (x : ℕ) : ℝ :=
  if x ∈ S then v / S.card else 0

lemma readDistribute (S U : Finset ℕ) (v : ℝ) (sub : S ⊆ D)
    (zero : ¬ S.Nonempty → v = 0) (t : Bool) (sign : ∀ x ∈ S, x ∈ U ↔ t = true) :
    sc (distribute S v) U = if t then -v else v := by
  unfold sc
  rw [← sum_subset sub]
  · by_cases h : S.Nonempty
    · have n : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
      have e (x : ℕ) (hx : x ∈ S) :
          (if x ∈ U then -distribute S v x else distribute S v x) =
          (if t then -(v / S.card) else v / S.card) := by
        simp [distribute,hx,sign x hx]
      rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
      cases t <;> simp <;> field_simp
    · rw [not_nonempty_iff_eq_empty.mp h,zero h]
      simp
  · intro x _ hx
    simp [distribute,hx]

open scoped Classical in
noncomputable def flag (u : Prop) : ℝ := if u then 1 else 0

noncomputable def piece (P N : Finset ℕ) (p n : Prop) : ℕ → ℝ :=
  distribute P (flag (P.Nonempty ∧ N.Nonempty) + flag p) +
  distribute N (flag (P.Nonempty ∧ N.Nonempty) + flag n)

lemma flag_nonneg (p : Prop) : 0 ≤ flag p := by
  unfold flag
  split <;> norm_num

lemma distribute_nonneg (U : Finset ℕ) (v : ℝ) (h : 0 ≤ v) (x : ℕ) :
    0 ≤ distribute U v x := by
  unfold distribute
  split
  · exact div_nonneg h (Nat.cast_nonneg _)
  · exact le_rfl

lemma piece_nonneg (P N : Finset ℕ) (p n : Prop) (x : ℕ) : 0 ≤ piece P N p n x := by
  unfold piece
  exact add_nonneg (distribute_nonneg _ _ (add_nonneg (flag_nonneg _) (flag_nonneg _)) _)
    (distribute_nonneg _ _ (add_nonneg (flag_nonneg _) (flag_nonneg _)) _)

lemma distribute_pos (U : Finset ℕ) (p q : Prop) {x : ℕ} (h : x ∈ U)
    (e : p ∨ q) : 0 < distribute U (flag p + flag q) x := by
  have c : 0 < (U.card : ℝ) := by exact_mod_cast (card_pos.mpr (show U.Nonempty from ⟨x,h⟩))
  rw [distribute,ite_eq_left h]
  apply div_pos _ c
  rcases e with l|r
  · exact add_pos_of_pos_of_nonneg (by simp [flag,l]) (flag_nonneg _)
  · exact add_pos_of_nonneg_of_pos (flag_nonneg _) (by simp [flag,r])

lemma piece_pos (P N : Finset ℕ) (p n : Prop)
    (lp : P.Nonempty → N.Nonempty ∨ p)
    (ln : N.Nonempty → P.Nonempty ∨ n)
    {x : ℕ} (h : x ∈ P ∨ x ∈ N) : 0 < piece P N p n x := by
  rw [piece,Pi.add_apply]
  rcases h with h|h
  · have e : P.Nonempty := ⟨x,h⟩
    exact add_pos_of_pos_of_nonneg (distribute_pos _ _ _ h ((lp e).imp_left (And.intro e)))
      (distribute_nonneg _ _ (add_nonneg (flag_nonneg _) (flag_nonneg _)) _)
  · have e : N.Nonempty := ⟨x,h⟩
    exact add_pos_of_nonneg_of_pos
      (distribute_nonneg _ _ (add_nonneg (flag_nonneg _) (flag_nonneg _)) _)
      (distribute_pos _ _ _ h ((ln e).imp_left (fun f => ⟨f,e⟩)))

lemma sc_add (m n : ℕ → ℝ) (U : Finset ℕ) : sc (m+n) U = sc m U + sc n U := by
  unfold sc
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split <;> simp [add_comm]

lemma piece_read (P N : Finset ℕ) (p n : Prop) (hp : p → P.Nonempty)
    (hn : n → N.Nonempty) (hP : P ⊆ D) (hN : N ⊆ D)
    (U : Finset ℕ) (t : Bool)
    (sP : ∀ x ∈ P, x ∈ U ↔ t = true) (sN : ∀ x ∈ N, x ∈ U ↔ (!t) = true) :
    sc (piece P N p n) U = if t then flag n - flag p else flag p - flag n := by
  have zP (e : ¬P.Nonempty) : flag (P.Nonempty ∧ N.Nonempty) + flag p = 0 := by
    simp [flag,e,mt hp e]
  have zN (e : ¬N.Nonempty) : flag (P.Nonempty ∧ N.Nonempty) + flag n = 0 := by
    simp [flag,e,mt hn e]
  rw [piece,sc_add,readDistribute _ _ _ hP zP t sP,
    readDistribute _ _ _ hN zN (!t) sN]
  cases t <;> simp <;> ring

end Balance

open Balance in
set_option maxHeartbeats 2200000 in
lemma midpoint (i j k : ℕ) (hi : i ∈ I) (hj : j ∈ nbr i) (hk : k ∈ nbr i ∩ nbr j) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ sc m (r i) = 0 ∧ sc m (r j) = 0 ∧ sc m (r k) = 0 := by
  obtain ⟨hjI,hij,diJ,djI⟩ := crosses i hi j hj
  obtain ⟨hkI,hik,diK,dkI⟩ := crosses i hi k (mem_inter.mp hk).1
  obtain ⟨_,hjk,djK,dkJ⟩ := crosses j hjI k (mem_inter.mp hk).2
  let P0 := region (r i) (r j) (r k) false false false
  let N0 := region (r i) (r j) (r k) true true true
  let P1 := region (r i) (r j) (r k) false true true
  let N1 := region (r i) (r j) (r k) true false false
  let P2 := region (r i) (r j) (r k) true false true
  let N2 := region (r i) (r j) (r k) false true false
  let P3 := region (r i) (r j) (r k) true true false
  let N3 := region (r i) (r j) (r k) false false true
  have out : P0.Nonempty := outside (rowOK i hi).2 (rowOK j hjI).2 (rowOK k hkI).2
  have e01 : P0.Nonempty ∨ N1.Nonempty := Or.inl out
  have e02 : P0.Nonempty ∨ N2.Nonempty := Or.inl out
  have e03 : P0.Nonempty ∨ N3.Nonempty := Or.inl out
  have e10 : P1.Nonempty ∨ N0.Nonempty := by
    obtain ⟨x,hu,hv⟩ := hjk
    have hx := (rowOK j hjI).1 hu
    by_cases hc : x ∈ r i
    · exact Or.inr ⟨x, by simp [N0,region,hx,hu,hv,hc]⟩
    · exact Or.inl ⟨x, by simp [P1,region,hx,hu,hv,hc]⟩
  have e12 : P1.Nonempty ∨ N2.Nonempty := by
    obtain ⟨x,hu,hv⟩ := djI
    have hx := (rowOK j hjI).1 hu
    by_cases hc : x ∈ r k
    · exact Or.inl ⟨x, by simp [P1,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N2,region,hx,hu,hv,hc]⟩
  have e13 : P1.Nonempty ∨ N3.Nonempty := by
    obtain ⟨x,hu,hv⟩ := dkI
    have hx := (rowOK k hkI).1 hu
    by_cases hc : x ∈ r j
    · exact Or.inl ⟨x, by simp [P1,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N3,region,hx,hu,hv,hc]⟩
  have e20 : P2.Nonempty ∨ N0.Nonempty := by
    obtain ⟨x,hu,hv⟩ := hik
    have hx := (rowOK i hi).1 hu
    by_cases hc : x ∈ r j
    · exact Or.inr ⟨x, by simp [N0,region,hx,hu,hv,hc]⟩
    · exact Or.inl ⟨x, by simp [P2,region,hx,hu,hv,hc]⟩
  have e21 : P2.Nonempty ∨ N1.Nonempty := by
    obtain ⟨x,hu,hv⟩ := diJ
    have hx := (rowOK i hi).1 hu
    by_cases hc : x ∈ r k
    · exact Or.inl ⟨x, by simp [P2,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N1,region,hx,hu,hv,hc]⟩
  have e23 : P2.Nonempty ∨ N3.Nonempty := by
    obtain ⟨x,hu,hv⟩ := dkJ
    have hx := (rowOK k hkI).1 hu
    by_cases hc : x ∈ r i
    · exact Or.inl ⟨x, by simp [P2,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N3,region,hx,hu,hv,hc]⟩
  have e30 : P3.Nonempty ∨ N0.Nonempty := by
    obtain ⟨x,hu,hv⟩ := hij
    have hx := (rowOK i hi).1 hu
    by_cases hc : x ∈ r k
    · exact Or.inr ⟨x, by simp [N0,region,hx,hu,hv,hc]⟩
    · exact Or.inl ⟨x, by simp [P3,region,hx,hu,hv,hc]⟩
  have e31 : P3.Nonempty ∨ N1.Nonempty := by
    obtain ⟨x,hu,hv⟩ := diK
    have hx := (rowOK i hi).1 hu
    by_cases hc : x ∈ r j
    · exact Or.inl ⟨x, by simp [P3,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N1,region,hx,hu,hv,hc]⟩
  have e32 : P3.Nonempty ∨ N2.Nonempty := by
    obtain ⟨x,hu,hv⟩ := djK
    have hx := (rowOK j hjI).1 hu
    by_cases hc : x ∈ r i
    · exact Or.inl ⟨x, by simp [P3,region,hx,hu,hv,hc]⟩
    · exact Or.inr ⟨x, by simp [N2,region,hx,hu,hv,hc]⟩
  let p : Prop := P0.Nonempty ∧ P1.Nonempty ∧ P2.Nonempty ∧ P3.Nonempty
  let n : Prop := N0.Nonempty ∧ N1.Nonempty ∧ N2.Nonempty ∧ N3.Nonempty
  let m0 := piece P0 N0 p n
  have b0 := piece_read P0 N0 p n (fun h => h.1) (fun h => h.1)
    (filter_subset _ _) (filter_subset _ _)
  have g0 {x : ℕ} (h : x ∈ P0 ∨ x ∈ N0) : 0 < m0 x := by
    refine piece_pos P0 N0 p n ?_ ?_ h
    · intro u
      by_cases z : N0.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨u,e10.resolve_right z,e20.resolve_right z,e30.resolve_right z⟩
    · intro u
      by_cases z : P0.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨u,e01.resolve_left z,e02.resolve_left z,e03.resolve_left z⟩
  let m1 := piece P1 N1 p n
  have b1 := piece_read P1 N1 p n (fun h => h.2.1) (fun h => h.2.1)
    (filter_subset _ _) (filter_subset _ _)
  have g1 {x : ℕ} (h : x ∈ P1 ∨ x ∈ N1) : 0 < m1 x := by
    refine piece_pos P1 N1 p n ?_ ?_ h
    · intro u
      by_cases z : N1.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e01.resolve_right z,u,e21.resolve_right z,e31.resolve_right z⟩
    · intro u
      by_cases z : P1.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e10.resolve_left z,u,e12.resolve_left z,e13.resolve_left z⟩
  let m2 := piece P2 N2 p n
  have b2 := piece_read P2 N2 p n (fun h => h.2.2.1) (fun h => h.2.2.1)
    (filter_subset _ _) (filter_subset _ _)
  have g2 {x : ℕ} (h : x ∈ P2 ∨ x ∈ N2) : 0 < m2 x := by
    refine piece_pos P2 N2 p n ?_ ?_ h
    · intro u
      by_cases z : N2.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e02.resolve_right z,e12.resolve_right z,u,e32.resolve_right z⟩
    · intro u
      by_cases z : P2.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e20.resolve_left z,e21.resolve_left z,u,e23.resolve_left z⟩
  let m3 := piece P3 N3 p n
  have b3 := piece_read P3 N3 p n (fun h => h.2.2.2) (fun h => h.2.2.2)
    (filter_subset _ _) (filter_subset _ _)
  have g3 {x : ℕ} (h : x ∈ P3 ∨ x ∈ N3) : 0 < m3 x := by
    refine piece_pos P3 N3 p n ?_ ?_ h
    · intro u
      by_cases z : N3.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e03.resolve_right z,e13.resolve_right z,e23.resolve_right z,u⟩
    · intro u
      by_cases z : P3.Nonempty
      · exact Or.inl z
      · exact Or.inr ⟨e30.resolve_left z,e31.resolve_left z,e32.resolve_left z,u⟩
  refine ⟨m0 + m1 + m2 + m3, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Pi.add_apply]
    have z0 : 0 ≤ m0 x := piece_nonneg _ _ _ _ _
    have z1 : 0 ≤ m1 x := piece_nonneg _ _ _ _ _
    have z2 : 0 ≤ m2 x := piece_nonneg _ _ _ _ _
    have z3 : 0 ≤ m3 x := piece_nonneg _ _ _ _ _
    have cells : (x ∈ P0 ∨ x ∈ N0) ∨ (x ∈ P1 ∨ x ∈ N1) ∨
        (x ∈ P2 ∨ x ∈ N2) ∨ (x ∈ P3 ∨ x ∈ N3) := by
      by_cases u : x ∈ r i <;> by_cases v : x ∈ r j <;> by_cases w : x ∈ r k <;>
        simp [P0,N0,P1,N1,P2,N2,P3,N3,region,hx,u,v,w]
    rcases cells with h|h|h|h
    · linarith only [g0 h,z1,z2,z3]
    · linarith only [g1 h,z0,z2,z3]
    · linarith only [g2 h,z0,z1,z3]
    · linarith only [g3 h,z0,z1,z2]
  · rw [sc_add,sc_add,sc_add,
      b0 (r i) false (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.1),
      b1 (r i) false (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.1),
      b2 (r i) true (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.1),
      b3 (r i) true (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.1)]
    simp
    ring
  · rw [sc_add,sc_add,sc_add,
      b0 (r j) false (fun _ h => (mem_filter.mp h).2.2.1)
        (fun _ h => (mem_filter.mp h).2.2.1),
      b1 (r j) true (fun _ h => (mem_filter.mp h).2.2.1)
        (fun _ h => (mem_filter.mp h).2.2.1),
      b2 (r j) false (fun _ h => (mem_filter.mp h).2.2.1)
        (fun _ h => (mem_filter.mp h).2.2.1),
      b3 (r j) true (fun _ h => (mem_filter.mp h).2.2.1)
        (fun _ h => (mem_filter.mp h).2.2.1)]
    simp
  · rw [sc_add,sc_add,sc_add,
      b0 (r k) false (fun _ h => (mem_filter.mp h).2.2.2)
        (fun _ h => (mem_filter.mp h).2.2.2),
      b1 (r k) true (fun _ h => (mem_filter.mp h).2.2.2)
        (fun _ h => (mem_filter.mp h).2.2.2),
      b2 (r k) true (fun _ h => (mem_filter.mp h).2.2.2)
        (fun _ h => (mem_filter.mp h).2.2.2),
      b3 (r k) false (fun _ h => (mem_filter.mp h).2.2.2)
        (fun _ h => (mem_filter.mp h).2.2.2)]
    simp

end XFour
