import Conjectures.CenterManuscripts.GoelRationalQuotients.G22Finite

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat

theorem finite_power_period {M : Type} [Monoid M] [Fintype M] (x : M)
    {B n : ℕ} (hs : Fintype.card M ≤ B) (hn : B ≤ n) :
    x^(n+B.factorial) = x^n := by
  let F (i : Fin (B+1)) := x^i.val
  have h : Fintype.card M < Fintype.card (Fin (B+1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F h
  obtain ⟨i,j,hij,hb,eq⟩ : ∃ i j : ℕ, i < j ∧ j ≤ B ∧ x^i = x^j := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨a.val,b.val,h,Nat.le_of_lt_succ b.isLt,he⟩
    · exact ⟨b.val,a.val,h,Nat.le_of_lt_succ a.isLt,he.symm⟩
  have step (m : ℕ) (hm : i ≤ m) : x^(m+(j-i)) = x^m := by
    calc
      _ = x^((m-i)+j) := by congr 1; omega
      _ = x^((m-i)+i) := by rw [pow_add,pow_add x (m-i) i,eq]
      _ = _ := by rw [Nat.sub_add_cancel hm]
  have many (k : ℕ) : x^(n+(j-i)*k) = x^n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,step _ (by omega),ih]
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (m := j-i) (n := B) (by omega) (by omega)
  rw [hk,many]

theorem cross_dvd (p q : ℤ) {m B n : ℕ} (hm : 0 < m) (hs : m ≤ B) (hn : B ≤ n) :
    (m:ℤ) ∣ p^(n+B.factorial) * q^n - p^n * q^(n+B.factorial) := by
  let : NeZero m := ⟨hm.ne'⟩
  have h : Fintype.card (ZMod m) ≤ B := by rw [ZMod.card]; exact hs
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
  push_cast
  rw [finite_power_period _ h hn,finite_power_period _ h hn, sub_self]

variable {x y : ℚ} {s : List ℕ}

theorem good_int (s : List ℕ) (a : ℤ) : GoodDen s (a:ℚ) :=
  goodDen_iff.mpr fun v _ ↦ Place.abs_finite_le_one_of_isIntegral v (isIntegral_intCast _)

theorem GoodDen.mul (hx : GoodDen s x) (hy : GoodDen s y) : GoodDen s (x*y) := by
  rw [goodDen_iff]
  intro v hv
  rw [map_mul]
  exact (mul_le_of_le_one_left ((Place.finite v).abs.nonneg y) (hx.off hv)).trans (hy.off hv)

theorem GoodDen.add (hx : GoodDen s x) (hy : GoodDen s y) : GoodDen s (x+y) :=
  goodDen_iff.mpr fun v hv ↦ (Place.isNonarchimedean_abs_finite v x y).trans
    (max_le (hx.off hv) (hy.off hv))

theorem GoodDen.neg (hx : GoodDen s x) : GoodDen s (-x) :=
  goodDen_iff.mpr fun v hv ↦ by rw [AbsoluteValue.map_neg]; exact hx.off hv

theorem good_sum {ι : Type} (t : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ t, GoodDen s (f i)) : GoodDen s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using good_int s 0
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))
end SparseRat
