import Conjectures.TriangleLogSaving.Ot01.Matrix
import Conjectures.TriangleLogSaving.Ot01.Weigh

/- The zero-hit and one-hit masks extend the OR02 scan. Keeping original
   and added indices in disjoint ranges prevents double counting. -/
namespace OT01.Cert
open Finset
open scoped Classical

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma incident_ok :
    ∀ x ∈ D, (incident x).Nodup ∧
      ∀ i ∈ incident x, i ∈ I \ L ∧ (code i).testBit x = true := by
  decide +kernel

private lemma side {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    (fromPoint x y).Nodup ∧
      ∀ i ∈ fromPoint x y, i ∈ I \ L ∧ x ∈ r' i ∧ y ∉ r' i := by
  obtain ⟨nd,ok⟩ := incident_ok x hx
  refine ⟨nd.filter _,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := List.mem_filter.mp hi
  obtain ⟨c,d⟩ := ok _ a
  have all : i ∈ heavy 11 := mem_union_left _ c
  refine ⟨c,(code_iff all hx).mp d,fun h => ?_⟩
  simp [(code_iff all hy).mpr h] at b

private lemma selected {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    (core x y).Nodup ∧
      ∀ i ∈ core x y, i ∈ I \ L ∧ (x ∈ r' i ↔ y ∉ r' i) := by
  obtain ⟨a,h⟩ := side hx hy
  obtain ⟨b,k⟩ := side hy hx
  constructor
  · refine List.nodup_append.mpr ⟨a,b,?_⟩
    rintro i hi _ hj rfl
    exact (h i hi).2.2 (k i hj).2.1
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨m,p,q⟩ := h i hi
      exact ⟨m,by simp [p,q]⟩
    · obtain ⟨m,p,q⟩ := k i hi
      exact ⟨m,by simp [p,q]⟩

private lemma tally_cons (i : ℕ) (J : List ℕ) :
    tally (i :: J) =
      ((tally J).1 &&& separating i, (tally J).1 ||| ((tally J).2 &&& separating i)) := rfl

private lemma restart (extraRows base : List ℕ) :
    tally (extraRows ++ base) = walk extraRows (tally base) := by
  induction extraRows with
  | nil => rfl
  | cons i tail ih => rw [List.cons_append,tally_cons,ih,walk]

private lemma full_bit {z u : ℕ} (hz : z ∈ D) (hu : u ∈ D) :
    full.testBit (171*z+u) = true := by
  have lz : z < 171 := mem_range.mp hz
  have lu : u < 171 := mem_range.mp hu
  rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

private lemma separated {p q f : Prop} (h : f) :
    (p ↔ ¬q) ↔ ¬ (f ∧ (p ↔ q)) := by tauto

private lemma add_hit {P : Prop} (e : P) (k : ℕ) :
    ((k = 0 ∧ ¬P) ↔ k+1 = 0) ∧ ((k = 0 ∨ k ≤ 1 ∧ ¬P) ↔ k+1 ≤ 1) := by
  simp [e]

private lemma skip_hit {P : Prop} (e : ¬P) (k : ℕ) :
    ((k = 0 ∧ ¬P) ↔ k = 0) ∧ ((k = 0 ∨ k ≤ 1 ∧ ¬P) ↔ k ≤ 1) := by
  simp [e]
  omega

private lemma tally_ok {t : ℕ} {x y z u : ℕ} (hz : z ∈ D) (hu : u ∈ D)
    {J : List ℕ} (nd : J.Nodup)
    (sepJ : ∀ i ∈ J, i ∈ heavy t ∧ (x ∈ r' i ↔ y ∉ r' i)) :
    ((tally J).1.testBit (171*z+u) = true ↔ (J.toFinset.filter (edge x y z u)).card = 0) ∧
    ((tally J).2.testBit (171*z+u) = true ↔ (J.toFinset.filter (edge x y z u)).card ≤ 1) := by
  induction J with
  | nil => simp [tally,walk,full_bit hz hu]
  | cons i J ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b⟩ := ih nd (fun j hj => sepJ j (List.mem_cons_of_mem _ hj))
    obtain ⟨m,s⟩ := sepJ i List.mem_cons_self
    have fr : i ∉ J.toFinset.filter (edge x y z u) :=
      fun h => fresh (List.mem_toFinset.mp (mem_filter.mp h).1)
    have hs : (separating i).testBit (171*z+u) = true ↔ ¬edge x y z u i := by
      rw [sep_iff m hz hu,edge]
      exact separated s
    simp only [tally_cons,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
      a,b,hs,List.toFinset_cons,filter_insert]
    by_cases e : edge x y z u i
    · rw [ite_eq_left e,card_insert_of_notMem fr]
      exact add_hit e _
    · rw [ite_eq_right e]
      exact skip_hit e _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma bonus_ok : ∀ n ∈ budgets, ∀ k ∈ ({n,41} : Finset ℕ),
    (bonus k).Nodup ∧ ∀ i ∈ bonus k, i ∈ (ix n ∩ range 30).image (fun j => 175+j) := by
  decide +kernel

private lemma opposite {p q : Prop} : ¬(p ↔ q) → (p ↔ ¬q) := by tauto

private lemma add_rows {n k x y : ℕ} (hn : n ∈ budgets) (hk : k ∈ ({n,41} : Finset ℕ)) (hx : x ∈ D) (hy : y ∈ D) :
    (extra k x y).Nodup ∧ ∀ i ∈ extra k x y,
      175 ≤ i ∧ i ∈ heavy n ∧ (x ∈ r' i ↔ y ∉ r' i) := by
  obtain ⟨nodup,rows⟩ := bonus_ok n hn k hk
  refine ⟨nodup.filter _,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := List.mem_filter.mp hi
  have m : i ∈ heavy n := mem_union_right _ (rows i a)
  refine ⟨?_,m,opposite ?_⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (rows i a)
    exact Nat.le_add_right _ _
  · rw [← code_iff m hx,← code_iff m hy,← Bool.eq_iff_iff]
    exact bne_iff_ne.mp b

private lemma choose {n x y : ℕ} (hn : n ∈ budgets) (hx : x ∈ D) (hy : y ∈ D)
    (h : exactly x y = true) :
    ∃ J : List ℕ, J.Nodup ∧
      (∀ i ∈ J, i ∈ heavy n ∧ (x ∈ r' i ↔ y ∉ r' i)) ∧
      (tally J).2 = diagonal x y := by
  obtain ⟨nd,ok⟩ := selected hx hy
  have old {i} (hi : i ∈ core x y) : i ∈ heavy n ∧ (x ∈ r' i ↔ y ∉ r' i) :=
    ⟨mem_union_left _ (ok i hi).1,(ok i hi).2⟩
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact ⟨core x y,nd,fun _ hi => old hi,beq_iff_eq.mp h⟩
  · obtain ⟨k,hk,passed⟩ :
        ∃ k ∈ ({n,41} : Finset ℕ), (walk (extra k x y) (tally (core x y))).2 = diagonal x y := by
      rcases Bool.or_eq_true_iff.mp h with h|h
      · exact ⟨41, by simp, beq_iff_eq.mp h⟩
      · exact ⟨n, by simp, beq_iff_eq.mp (List.all_eq_true.mp h n
          (List.mem_range.mpr (mem_range.mp hn)))⟩
    obtain ⟨nd',ok'⟩ := add_rows hn hk hx hy
    refine ⟨extra k x y ++ core x y,List.nodup_append.mpr ⟨nd',nd,?_⟩,?_,?_⟩
    · rintro i hi _ hj rfl
      exact Nat.not_lt_of_ge (ok' i hi).1 (mem_range.mp (mem_sdiff.mp (ok i hj).1).1)
    · intro i hi
      rcases List.mem_append.mp hi with a|a
      · exact (ok' i a).2
      · exact old a
    · rw [restart]
      exact passed

lemma covers_of_check (h : ∀ y ∈ D, success y = true) : Covers := by
  intro n hn x hx y hy lt z hz u hu ne
  have checked := List.all_eq_true.mp (h y hy) x (List.mem_range.mpr lt)
  obtain ⟨J,nd,ok,eq⟩ := choose hn hx hy checked
  have denied : ¬ (tally J).2.testBit (171*z+u) = true := by
    have lx : x < 171 := mem_range.mp hx
    have ly : y < 171 := mem_range.mp hy
    have lu : u < 171 := mem_range.mp hu
    rw [eq,diagonal,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_two_pow,
      decide_eq_true_eq,decide_eq_true_eq]
    rintro e
    apply ne
    rcases e with e|e
    · have a : x = z := by omega
      have b : y = u := by omega
      rw [a,b]
    · have a : y = z := by omega
      have b : x = u := by omega
      rw [a,b,pair_comm]
  have low := mt (tally_ok hz hu nd ok).2.mpr denied
  have sub : J.toFinset ⊆ heavy n := fun i hi => (ok i (List.mem_toFinset.mp hi)).1
  exact (Nat.lt_of_not_ge low).trans_le (card_le_card (filter_subset_filter (edge x y z u) sub))

end OT01.Cert
