import Conjectures.TriangleLogSaving.Or02.Weigh

namespace OR02.Cert
open Finset
open scoped Classical

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma incident_ok :
    ∀ x ∈ D, (incident x).Nodup ∧
      ∀ i ∈ incident x, i ∈ heavy ∧ (code i).testBit x = true := by
  decide +kernel

private lemma side {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    (fromPoint x y).Nodup ∧
      ∀ i ∈ fromPoint x y, i ∈ heavy ∧ x ∈ r' i ∧ y ∉ r' i := by
  obtain ⟨nd,ok⟩ := incident_ok x hx
  refine ⟨nd.filter _,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := List.mem_filter.mp hi
  obtain ⟨c,d⟩ := ok _ a
  have v : i ∈ heavy ∪ light := mem_union_left _ c
  refine ⟨c,(code_iff v hx).mp d,fun h => ?_⟩
  simp [(code_iff v hy).mpr h] at b

private lemma selected {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    (core x y).Nodup ∧
      ∀ i ∈ core x y, i ∈ heavy ∧ (x ∈ r' i ↔ y ∉ r' i) := by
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

private lemma full_bit {z u : ℕ} (hz : z ∈ D) (hu : u ∈ D) :
    full.testBit (171*z+u) = true := by
  have lz : z < 171 := mem_range.mp hz
  have lu : u < 171 := mem_range.mp hu
  rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

private lemma separated {p q f : Prop} (h : f) :
    (p ↔ ¬q) ↔ ¬ (f ∧ (p ↔ q)) := by tauto

private lemma equivalent {p q : Prop} : (p ↔ q) ↔ ¬(p ↔ ¬q) := by tauto

private lemma already {p q : Prop} (h : ¬ p) : (true = true) ↔ ¬(p ∧ q) := by tauto

private lemma add_hit {P : Prop} (e : P) (k : ℕ) :
    ((k = 0 ∧ ¬P) ↔ k+1 = 0) ∧ ((k = 0 ∨ k ≤ 1 ∧ ¬P) ↔ k+1 ≤ 1) := by
  simp [e]

private lemma skip_hit {P : Prop} (e : ¬P) (k : ℕ) :
    ((k = 0 ∧ ¬P) ↔ k = 0) ∧ ((k = 0 ∨ k ≤ 1 ∧ ¬P) ↔ k ≤ 1) := by
  simp [e]
  omega

private lemma tally_ok {x y z u : ℕ} (hz : z ∈ D) (hu : u ∈ D)
    {J : List ℕ} (nd : J.Nodup)
    (sepJ : ∀ i ∈ J, i ∈ heavy ∧ (x ∈ r' i ↔ y ∉ r' i)) :
    ((tally J).1.testBit (171*z+u) = true ↔ (J.toFinset.filter (edge x y z u)).card = 0) ∧
    ((tally J).2.testBit (171*z+u) = true ↔ (J.toFinset.filter (edge x y z u)).card ≤ 1) := by
  induction J with
  | nil => simp [tally,full_bit hz hu]
  | cons i J ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b⟩ := ih nd (fun j hj => sepJ j (List.mem_cons_of_mem _ hj))
    obtain ⟨m,s⟩ := sepJ i List.mem_cons_self
    have fr : i ∉ J.toFinset.filter (edge x y z u) :=
      fun h => fresh (List.mem_toFinset.mp (mem_filter.mp h).1)
    have hs : (sep i).testBit (171*z+u) = true ↔ ¬edge x y z u i := by
      rw [sep_iff (mem_union_left light m) hz hu,edge]
      exact separated s
    simp only [tally,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
      a,b,hs,List.toFinset_cons,filter_insert]
    by_cases e : edge x y z u i
    · rw [ite_eq_left e,card_insert_of_notMem fr]
      exact add_hit e _
    · rw [ite_eq_right e]
      exact skip_hit e _

private lemma missed_iff {x y z u i : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hu : u ∈ D) (hi : i ∈ light) :
    (missed x y i).testBit (171*z+u) = true ↔ ¬edge x y z u i := by
  have m : i ∈ heavy ∪ light := mem_union_right _ hi
  have he : ((code i).testBit x == (code i).testBit y) = true ↔
      ¬ (x ∈ r' i ↔ y ∉ r' i) := by
    rw [beq_iff_eq,Bool.eq_iff_iff,code_iff m hx,code_iff m hy]
    exact equivalent
  rw [missed,edge]
  split
  · rename_i h
    rw [full_bit hz hu]
    exact already (he.mp h)
  · rename_i h
    rw [sep_iff m hz hu]
    exact separated (not_not.mp (mt he.mpr h))

private lemma twice {x y z u : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hu : u ∈ D) (h : ¬ (weak x y).testBit (171*z+u) = true) :
    2 ≤ (light.filter (edge x y z u)).card := by
  have a : 180 ∈ light := by decide
  have b : 183 ∈ light := by decide
  have c : 184 ∈ light := by decide
  simp only [weak,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
    missed_iff hx hy hz hu a,missed_iff hx hy hz hu b,missed_iff hx hy hz hu c] at h
  have pair {i j : ℕ} (hi : i ∈ light) (hj : j ∈ light) (ne : i ≠ j)
      (ei : edge x y z u i) (ej : edge x y z u j) :
      2 ≤ (light.filter (edge x y z u)).card :=
    one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,ei⟩,j,mem_filter.mpr ⟨hj,ej⟩,ne⟩
  by_cases ea : edge x y z u 180
  · by_cases eb : edge x y z u 183
    · exact pair a b (by decide) ea eb
    · exact pair a c (by decide) ea (by tauto)
  · exact pair b c (by decide) (by tauto) (by tauto)

lemma covers_of_check (h : ∀ y ∈ D, success y = true) : Covers := by
  intro x hx y hy lt z hz u hu ne
  have checked := List.all_eq_true.mp (h y hy) x (List.mem_range.mpr lt)
  have off : ¬ (failures x y).testBit (171*z+u) = true := by
    have lx : x < 171 := mem_range.mp hx
    have ly : y < 171 := mem_range.mp hy
    have lu : u < 171 := mem_range.mp hu
    rw [beq_iff_eq.mp checked,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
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
  obtain ⟨nd,ok⟩ := selected hx hy
  obtain ⟨a,b⟩ := tally_ok hz hu nd ok
  rw [failures,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,a,b] at off
  have sub : (core x y).toFinset ⊆ heavy :=
    fun i hi => (ok i (List.mem_toFinset.mp hi)).1
  have le := card_le_card (filter_subset_filter (edge x y z u) sub)
  by_cases n : 2 ≤ (heavy.filter (edge x y z u)).card
  · exact Or.inl n
  · have nz := mt Or.inl off
    exact Or.inr ⟨by omega,twice hx hy hz hu (fun hw => off (Or.inr ⟨by omega,hw⟩))⟩

end OR02.Cert
