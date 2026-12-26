import Conjectures.Cuts.Refute49d428871f026481babf6370.HiLoad

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}


def Outside (x y z : ℕ) : Prop := z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x ^^^ y

lemma flip {x y z : ℕ} (h : Outside x y z) : Outside x y (z ^^^ x) := by
  obtain ⟨h0,hx,hy,hm⟩ := h
  refine ⟨fun e => hx (Nat.xor_eq_zero_iff.mp e),?_,?_,?_⟩
  · intro e
    apply h0
    simpa using congrArg (fun n => n ^^^ x) e
  · intro e
    apply hm
    simpa [Nat.xor_comm y x] using congrArg (fun n => n ^^^ x) e
  · intro e
    apply hy
    rw [Nat.xor_comm z] at e
    simpa using congrArg (fun n => x ^^^ n) e

lemma swap {x y z : ℕ} (h : Outside x y z) : Outside y x z :=
  ⟨h.1,h.2.2.1,h.2.1,by rw [Nat.xor_comm y]; exact h.2.2.2⟩

lemma some_out (h : O3.Model U Y S) (hz : (Z Y).card = 2) (x y : ℕ) :
    ∃ i < 16, Outside x y (Y i) := by
  by_contra! hh
  have hs : (∑ _i ∈ L,(1:ℕ)) ≤ (Z Y).card + (L.filter fun i => Y i = x).card +
      (L.filter fun i => Y i = y).card + (L.filter fun i => Y i = x ^^^ y).card := by
    simp only [Z,card_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hn := hh i (mem_range.mp hi)
    unfold Outside at hn
    split_ifs <;> first | decide | tauto
  have hl : (∑ _i ∈ L,(1:ℕ)) = 16 := by simp [L]
  have h1 := O3.Hi.fiber_count h x
  have h2 := O3.Hi.fiber_count h y
  have h3 := O3.Hi.fiber_count h (x ^^^ y)
  omega

def charge (Y : ℕ → ℕ) (n x y i : ℕ) :=
  count (Y i) + n * (if Y i = 0 then 1 else 0) +
  (n-count x) * (if Y i = x then 1 else 0) +
  (n-count y) * (if Y i = y then 1 else 0) +
  (n-count (x ^^^ y)) * (if Y i = x ^^^ y then 1 else 0)

lemma charge_min {n x y i : ℕ} (ho : Outside x y (Y i) → n ≤ count (Y i)) :
    n ≤ charge Y n x y i := by
  unfold charge
  by_cases h0 : Y i = 0
  · simp only [h0,ite_true,mul_one]; omega
  by_cases hx : Y i = x
  · simp only [hx,ite_true,mul_one]; omega
  by_cases hy : Y i = y
  · simp only [hy,ite_true,mul_one]; omega
  by_cases hs : Y i = x ^^^ y
  · simp only [hs,ite_true,mul_one]; omega
  have := ho ⟨h0,hx,hy,hs⟩
  omega

lemma charge_max (h : O3.Model U Y S) (hz : (Z Y).card = 2) (n x y : ℕ) :
    ∑ i ∈ L, charge Y n x y i ≤ 48 + n * 2 +
      (n-count x) * 2 + (n-count y) * 2 + (n-count (x ^^^ y)) * 2 := by
  have limit (v : ℕ) : (n-count v) * (L.filter fun i => Y i = v).card ≤ (n-count v)*2 :=
    Nat.mul_le_mul_left _ ((O3.Hi.fiber_count h v).trans hz.le)
  have hh := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (O3.Hi.total_le h) (Nat.mul_le_mul_left n hz.le))
      (limit x)) (limit y)) (limit (x ^^^ y))
  simp only [Z,card_filter,mul_sum,←sum_add_distrib] at hh
  exact hh

lemma two_small (h : O3.Model U Y S) (ok : Checked) (hz : (Z Y).card = 2) :
    ∃ i ∈ few Y 2, ∃ j ∈ few Y 2, Y i ≠ Y j := by
  by_contra! bad
  have sel : ∃ i ∈ few Y 3, count (Y i) ≤ 2 ∨ ¬(few Y 2).Nonempty := by
    by_cases ht : (few Y 2).Nonempty
    · obtain ⟨i,hi⟩ := ht
      exact ⟨i,few_mono Y (by decide : 2 ≤ 3) hi,Or.inl (mem_filter.mp hi).2.2⟩
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt (O3.Hi.plenty h hz))
    exact ⟨i,hi,Or.inr ht⟩
  obtain ⟨i,hi,hi'⟩ := sel
  obtain ⟨j,hj,hji⟩ := O3.Hi.out_of h (few Y 3) (filter_subset _ _) (O3.Hi.plenty h hz) (Y i)
  obtain ⟨hi1,_,hin,hic⟩ := O3.Hi.few_elem h hi
  obtain ⟨hj1,_,hjn,hjc⟩ := O3.Hi.few_elem h hj
  have hlarge (k : ℕ) (hk : k < 16) (hkn : Y k ≠ 0) (hne : Y k ≠ Y i) :
      3 ≤ count (Y k) := by
    by_contra! hl
    have ht : k ∈ few Y 2 := mem_filter.mpr ⟨mem_range.mpr hk,hkn,by omega⟩
    rcases hi' with hu|hu
    · exact hne (bad k ht i (mem_filter.mpr ⟨mem_range.mpr hi1,hin,hu⟩))
    exact hu ⟨k,ht⟩
  have hup := O3.Hi.count_pos h hi1 hin
  have hjp := hlarge j hj1 hjn hji
  have hxp : 3 ≤ count (Y i ^^^ Y j) := by
    rw [←h.yxor _ hi1 _ hj1]
    apply hlarge _ (lim hi1 hj1)
    · rw [h.yxor _ hi1 _ hj1]
      exact fun e => hji (Nat.xor_eq_zero_iff.mp e).symm
    rw [h.yxor _ hi1 _ hj1]
    intro e
    exact hjn (by simpa using congrArg (fun n => Y i ^^^ n) e)
  have hupper := charge_max h hz 4 (Y i) (Y j)
  have hxor := count_xor (Y i) (Y j)
  have hu : ∑ k ∈ L, charge Y 4 (Y i) (Y j) k ≤ 64 := by omega
  have hl (k : ℕ) (hk : k ∈ L) (ho : Outside (Y i) (Y j) (Y k)) :
      4 ≤ count (Y k) := by
    by_contra! hsmall
    have hb := no_third h ok hz hi hj hji.symm hi' k (mem_filter.mpr ⟨hk,ho.1,by omega⟩)
    rcases hb with hb|hb|hb
    · exact ho.2.2.1 hb
    · exact ho.2.1 hb
    · exact ho.2.2.2 hb
  have heq (k : ℕ) (hk : k < 16) (ho : Outside (Y i) (Y j) (Y k)) :
      count (Y k) = 4 := by
    have hk' : k ∈ L := mem_range.mpr hk
    apply le_antisymm _ (hl k hk' ho)
    by_contra! hb
    have hh : (∑ _k ∈ L, (4:ℕ)) < ∑ k ∈ L, charge Y 4 (Y i) (Y j) k := by
      apply sum_lt_sum (fun t ht => charge_min (hl t ht))
      exact ⟨k,hk',by unfold charge; omega⟩
    have hh' : (∑ _k ∈ L,(4:ℕ)) = 64 := by simp [L]
    omega
  obtain ⟨k,hk,ho⟩ := some_out h hz (Y i) (Y j)
  have hc := heq _ hk ho
  have hd := heq _ (lim hk hj1) (by rw [h.yxor _ hk _ hj1]; exact swap (flip (swap ho)))
  rw [h.yxor _ hk _ hj1] at hd
  have he := count_xor (Y k) (Y j)
  omega

end RH.Hi

