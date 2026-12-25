import Conjectures.TriangleLogSaving.Jg13.PairData

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K.PairCert
open Finset
def Admits (e x y : ℕ) (T : Finset ℕ) : Prop :=
  ∀ z ∈ T, ∀ i ∈ I, i ≠ e → (r i ∩ {x,y}).card = 1 → ∀ j ∈ I, j ≠ e → (r j ∩ {x,y}).card = 1 →
    fits z (r i) (r j) ∧ fits z (r i ∩ T) (r j ∩ T)
lemma world_bit {z : ℕ} (hz : z ∈ D) : world.testBit z = true := by
  have h : ∀ a : Fin 171, world.testBit a = true := by decide +kernel
  exact h ⟨z, mem_range.mp hz⟩

lemma one_ok {x y i : ℕ} (h : selectOne x y i = true) :
    i ∈ I ∧ (r i ∩ {x,y}).card = 1 := by
  simp only [selectOne, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi, ?_⟩
  have aux (a : ℕ) (ha : rb i &&& (2 ^ x ||| 2 ^ y) = 2 ^ a) : r i ∩ {x,y} = {a} := by
    ext z
    have h' := congrArg (fun n : ℕ => n.testBit z) ha
    change (rb i &&& (2 ^ x ||| 2 ^ y)).testBit z = (2 ^ a : ℕ).testBit z at h'
    have hh := congrArg (fun v : Bool => v = true) h'
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true,
       Bool.or_eq_true, decide_eq_true_eq, bit hi, eq_iff_iff] at hh
    simpa only [mem_inter, mem_insert, mem_singleton, eq_comm] using hh
  rcases h.2 with u | u
  · rw [aux x u, card_singleton]
  · rw [aux y u, card_singleton]

lemma pick {e : ℕ} (le : e < 175) (ls : List Run)
    (h : (common ls).testBit e = false) : ∃ l ∈ ls, (indices l).testBit e = false := by
  induction ls with
  | nil =>
    have a : ∀ t : Fin 175, (common []).testBit t = true := by decide +kernel
    have b : (common []).testBit e = true := a ⟨e, le⟩
    simp [b] at h
  | cons l ls ih =>
    rw [common, Nat.testBit_and, Bool.and_eq_false_iff] at h
    rcases h with a | b
    · exact ⟨l, List.mem_cons_self, a⟩
    obtain ⟨w, hw, q⟩ := ih b
    exact ⟨w, List.mem_cons_of_mem _ hw, q⟩

lemma shrink_ok {T : Finset ℕ} {m i j : ℕ} (ht : T ⊆ D)
    (hi : i ∈ I) (hj : j ∈ I) (hm : ∀ z ∈ T, m.testBit z = true)
    (h : ∀ z ∈ T, fits z (r i) (r j) ∧ fits z (r i ∩ T) (r j ∩ T)) :
    ∀ z ∈ T, (shrink m i j).testBit z = true := by
  intro z hz
  unfold shrink
  split
  · next hd =>
    have ds : Disjoint (r i ∩ T) (r j ∩ T) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have h' : (rb i &&& rb j &&& m).testBit x = true := by
        simp only [Nat.testBit_and, Bool.and_eq_true, bit hi, bit hj]
        exact ⟨⟨(mem_inter.mp hx).1, (mem_inter.mp hy).1⟩, hm _ (mem_inter.mp hx).2⟩
      simp [hd] at h'
    simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true, bit hi, bit hj]
    refine ⟨hm _ hz, ?_⟩
    exact (mem_union.mp ((h z hz).2.1 ds)).imp (fun x => (mem_inter.mp x).1) (fun y => (mem_inter.mp y).1)
  split
  · next he =>
    have hs : r i ⊆ r j := by
      intro x hx
      have hx' : (rb i &&& rb j).testBit x = true := by rw [he, bit hi]; exact hx
      rw [Nat.testBit_and, Bool.and_eq_true, bit hi, bit hj] at hx'
      exact hx'.2
    rcases (h z hz).1.2 hs with h' | h'
    · have hf := Bool.eq_false_iff.mpr (mt (bit hj z).mp h')
      simp [Nat.testBit_and, hm _ hz, Nat.testBit_or, Nat.testBit_xor, world_bit (ht hz), hf]
    · simp [Nat.testBit_and, hm _ hz, Nat.testBit_or, (bit hi z).mpr h']
  exact hm _ hz

lemma test_ok {e x y : ℕ} {T : Finset ℕ} (ht : T ⊆ D)
    (h : Admits e x y T) (l : Run) {m : ℕ} (hm : ∀ z ∈ T, m.testBit z = true)
    (he : (indices l).testBit (min e 174) = false)
    (hc : test x y m l = true) : T ⊆ ({x,y} : Finset ℕ) := by
  induction l generalizing m with
  | nil =>
    rw [test, beq_iff_eq] at hc
    intro z hz
    have a := hm z hz
    rw [hc, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow] at a
    simp only [decide_eq_true_eq] at a
    simpa only [mem_insert, mem_singleton, eq_comm] using a
  | cons q l ih =>
    rcases q with ⟨i, j⟩
    simp only [indices, Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow, decide_eq_false_iff_not] at he
    simp only [test, Bool.and_eq_true] at hc
    obtain ⟨⟨a, b⟩, c⟩ := hc
    obtain ⟨hi, hix⟩ := one_ok a
    obtain ⟨hj, hjx⟩ := one_ok b
    have li : i < 175 := mem_range.mp hi
    have lj : j < 175 := mem_range.mp hj
    exact ih (shrink_ok ht hi hj hm (fun z hz => h z hz i hi (by omega) hix j hj (by omega) hjx)) he.2 c

lemma chk_ok {e x y c : ℕ} {T : Finset ℕ} (ht : T ⊆ D) (h : Admits e x y T)
    (hc : chk x y c = true) : T ⊆ ({x,y} : Finset ℕ) := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨l, hl, he⟩ := pick (e := min e 174) (by omega) (decode c) (by rw [hc.1]; simp)
  exact test_ok ht h l (fun _ hz => world_bit (ht hz)) he (hc.2 l hl)

lemma check_mono {x y : ℕ} (hy : y ∈ D) (hlt : x < y)
    {v : ℕ} (h : checkRow x v) : ∃ c, chk x y c = true := by
  have hen : y < 171 := mem_range.mp hy
  have ha := h ⟨y - (x + 1), by omega⟩
  rw [show x + 1 + (⟨y - (x + 1), by omega⟩ : Fin (170 - x)).val = y from
      Nat.add_sub_of_le hlt] at ha
  exact ⟨_, ha⟩

end JG13K.PairCert
