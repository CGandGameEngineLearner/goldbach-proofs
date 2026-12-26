import Conjectures.TriangleLogSaving.Ol04.Branches
namespace OL.Verify
open Finset
open scoped Classical
theorem avoid_length (h : ℕ → Finset ℕ) (z t : ℕ) (J : List ℕ) :
    J.length ≤
      (J.filter fun i => decide (z ∉ h i ∧ t ∉ h i)).length +
      (J.filter fun i => decide (z ∈ h i)).length +
      (J.filter fun i => decide (t ∈ h i)).length := by
  induction J with
  | nil => simp
  | cons i J ih =>
    by_cases hzi : z ∈ h i <;> by_cases hti : t ∈ h i <;>
      simp only [List.length_cons, List.filter_cons, decide_eq_true_eq,
        hzi, hti, not_true_eq_false, not_false_eq_true, and_self, false_and,
        and_false, ite_true, ite_false] <;> omega

lemma sorted_cons {i : ℕ} {J : List ℕ} (hs : sorted (i :: J) = true) :
    i < 175 ∧ (∀ j ∈ J, i < j) ∧ (i :: J).Nodup ∧ (∀ j ∈ J, j < 175) := by
  induction J generalizing i with
  | nil => simpa [sorted] using hs
  | cons j J ih =>
    simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hj, hlo, hn, hhi⟩ := ih hs.2
    have hlt : ∀ k ∈ j :: J, i < k := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hs.1
      · exact lt_trans hs.1 (hlo k hk)
    refine ⟨lt_trans hs.1 hj, hlt,
      List.nodup_cons.mpr ⟨fun h => lt_irrefl _ (hlt i h), hn⟩, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hj
    · exact hhi k hk


theorem ordered {J : List ℕ} (h : sorted J = true) :
    J.Nodup ∧ ∀ i ∈ J, i ∈ I := by
  cases J with
  | nil => simp
  | cons j J =>
    obtain ⟨hj, _, hn, ht⟩ := sorted_cons h
    refine ⟨hn, fun i hi => mem_range.mpr ?_⟩
    rcases List.mem_cons.mp hi with rfl|hm
    · exact hj
    · exact ht _ hm

theorem level_spec (M : ℕ → ℕ) {z : ℕ} (hz : z ∈ D) (k : ℕ) (J : List ℕ) :
    (level k (J.map M)).testBit z = true ↔ k ≤ (J.filter fun i => (M i).testBit z).length := by
  induction J generalizing k with
  | nil => cases k <;> simp [level,dom_bit hz]
  | cons j J ih =>
    cases k with
    | zero => simp [level,dom_bit hz]
    | succ k =>
      simp only [List.map_cons,level,Nat.testBit_or,Nat.testBit_and,
        Bool.or_eq_true,Bool.and_eq_true,ih,List.filter_cons]
      cases hs : (M j).testBit z <;> simp; omega

theorem lower_count (M : ℕ → ℕ) {z : ℕ} (hz : z ∈ D) (J : List ℕ)
    (hn : J.Nodup) (P : ℕ → Prop) [DecidablePred P]
    (hs : ∀ i ∈ J, (M i).testBit z = true → i ∈ I ∧ P i)
    (hc : (level 2 (J.map M)).testBit z = true) : 2 ≤ (I.filter P).card := by
  have h := (level_spec M hz 2 J).mp hc
  rw [← List.toFinset_card_of_nodup (hn.filter _)] at h
  apply h.trans
  apply card_le_card
  intro i hi
  exact mem_filter.mpr (hs _ (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    (List.mem_filter.mp (List.mem_toFinset.mp hi)).2)

theorem upper_count {p : ℕ} {f : ℕ → ℕ} (hf : fits f p) {z : ℕ} (hz : z ∈ D)
    (J : List ℕ) (hi : ∀ i ∈ J, i ∈ I) :
    (J.filter fun i => decide (z ∈ row f i)).length ≤
      (J.filter fun i => (possible p i).testBit z).length := by
  induction J with
  | nil => simp
  | cons j J ih =>
    have le := ih (fun i h => hi i (List.mem_cons_of_mem _ h))
    by_cases hc : z ∈ row f j
    · have hb := poss_bit hf (hi j List.mem_cons_self) hz hc
      simp only [List.filter_cons,decide_eq_true_eq,hc,hb,ite_true,List.length_cons]
      omega
    · simp only [List.filter_cons,decide_eq_true_eq,hc,ite_false]
      split
      · simp only [List.length_cons]; omega
      · exact le

theorem unmask {x y z m : ℕ} (hz : z ∈ D) (hzx : z ≠ x) (hzy : z ≠ y)
    (h : m ||| (2^x ||| 2^y) = domain) : m.testBit z = true := by
  have he := congrArg (fun n : ℕ => n.testBit z) h
  simp only [Nat.testBit_or,Nat.testBit_two_pow,dom_bit hz] at he
  simpa [hzx,hzy,hzx.symm,hzy.symm] using he

theorem small {p x y z : ℕ} {J es : List ℕ} {f : ℕ → ℕ} (hf : fits f p)
    (hz : z ∈ D) (hzx : z ≠ x) (hzy : z ≠ y) (he : z ∉ es) (hi : ∀ i ∈ J, i ∈ I)
    (h : level (J.length / 2) (J.map (possible p)) &&&
      (domain ^^^ ((2^x ||| 2^y) ||| unionWords (es.map fun u => 2^u))) = 0) :
    (J.filter fun i => decide (z ∈ row f i)).length < J.length / 2 := by
  have bit : (unionWords (es.map fun u => 2^u)).testBit z = false := by
    clear h
    induction es with
    | nil => simp [unionWords]
    | cons i is ih =>
      simp only [List.mem_cons,not_or] at he
      simp only [List.map_cons,unionWords,Nat.testBit_or,Nat.testBit_two_pow,ih he.2]
      simp [Ne.symm he.1]
  apply lt_of_le_of_lt (upper_count hf hz J hi)
  apply lt_of_not_ge
  intro hh
  have hv := (level_spec (possible p) hz _ J).mpr hh
  have hc := congrArg (fun n : ℕ => n.testBit z) h
  simp only [Nat.testBit_and,hv,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,dom_bit hz,bit] at hc
  simp [hzx.symm,hzy.symm] at hc
end OL.Verify
