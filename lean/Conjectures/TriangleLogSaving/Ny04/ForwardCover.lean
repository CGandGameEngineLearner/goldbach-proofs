import Conjectures.TriangleLogSaving.Ny04.ForwardData
namespace XFour.Catalog
open Finset

def allow (p n : ℕ) : Prop :=
  can n p ∧ (p < 28 ∨ (row n).x ≠ 0 ∨
      (38 ≤ n ∧ (coeff n).p = 31 ∧ (coeff n).q = 138))
instance (p n : ℕ) : Decidable (allow p n) := by unfold allow; infer_instance

def collect (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: rest => (if allow p n then (row n).mask else 0) ||| collect p rest

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma coverage : ∀ p ∈ I,
    (2^(p+1)-1) ||| safeMask p ||| collect p (List.range 70) = 2^179-1 := by
  decide +kernel

lemma find {p q : ℕ} (s : List ℕ) (h : (collect p s).testBit q = true) :
    ∃ n ∈ s, allow p n ∧ can n q := by
  induction s with
  | nil => simp [collect] at h
  | cons n xs ih =>
    rw [collect, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with bit|bit
    · by_cases ok : allow p n
      · rw [ite_eq_left ok] at bit
        exact ⟨n,List.mem_cons_self,ok,bit⟩
      · simp [ok] at bit
    · obtain ⟨k,hk,a,b⟩ := ih bit
      exact ⟨k,List.mem_cons_of_mem _ hk,a,b⟩

lemma choose {p q : ℕ} (hp : p ∈ I) (hq : q ∈ I) (pq : p < q) (bad : ¬ goodPair p q) :
    ∃ n ∈ range 70, allow p n ∧ can n q := by
  have h := congrArg (fun k : ℕ => k.testBit q) (coverage p hp)
  have qlt : q < 179 := mem_range.mp hq
  have qge : ¬ q < p+1 := Nat.not_lt.mpr pq
  unfold goodPair at bad
  have h1 : (2^179-1 : ℕ).testBit q = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact qlt
  have h2 := h.trans h1
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h2
  obtain ⟨n,hn,left,right⟩ := find (p := p) (q := q) (List.range 70)
    (h2.resolve_left (not_or.mpr ⟨qge,bad⟩))
  exact ⟨n,mem_range.mpr (List.mem_range.mp hn),left,right⟩

end XFour.Catalog
