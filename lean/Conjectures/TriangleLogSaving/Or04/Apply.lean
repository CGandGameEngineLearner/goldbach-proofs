import Conjectures.TriangleLogSaving.Or04.Weigh

/- The verified two-counter union calculation uses the same finite-set
   argument as OR02. Here both families have unit multiplicities. -/
namespace OR04.Cert
open Finset
open scoped Classical

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma incident_ok (t : Bool) :
    ∀ x ∈ D, (incident t x).Nodup ∧
      ∀ i ∈ incident t x, i ∈ heavy t ∧ (code i).testBit x = true := by
  cases t <;> decide +kernel

private lemma side (t : Bool) {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    (fromPoint t x y).Nodup ∧
      ∀ i ∈ fromPoint t x y, i ∈ heavy t ∧ x ∈ r' i ∧ y ∉ r' i := by
  obtain ⟨nd,ok⟩ := incident_ok t x hx
  refine ⟨nd.filter _,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := List.mem_filter.mp hi
  obtain ⟨c,d⟩ := ok _ a
  refine ⟨c,(code_iff c hx).mp d,fun h => ?_⟩
  simp [(code_iff c hy).mpr h] at b

private lemma selected (t : Bool) {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    (core t x y).Nodup ∧
      ∀ i ∈ core t x y, i ∈ heavy t ∧ (x ∈ r' i ↔ y ∉ r' i) := by
  obtain ⟨a,h⟩ := side t hx hy
  obtain ⟨b,k⟩ := side t hy hx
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

private lemma add_hit {P : Prop} (e : P) (k : ℕ) :
    ((k = 0 ∧ ¬P) ↔ k+1 = 0) ∧ ((k = 0 ∨ k ≤ 1 ∧ ¬P) ↔ k+1 ≤ 1) := by
  simp [e]

private lemma skip_hit {P : Prop} (e : ¬P) (k : ℕ) :
    ((k = 0 ∧ ¬P) ↔ k = 0) ∧ ((k = 0 ∨ k ≤ 1 ∧ ¬P) ↔ k ≤ 1) := by
  simp [e]
  omega

private lemma tally_ok {t : Bool} {x y z u : ℕ} (hz : z ∈ D) (hu : u ∈ D)
    {J : List ℕ} (nd : J.Nodup)
    (sepJ : ∀ i ∈ J, i ∈ heavy t ∧ (x ∈ r' i ↔ y ∉ r' i)) :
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
      rw [sep_iff m hz hu,edge]
      exact separated s
    simp only [tally,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
      a,b,hs,List.toFinset_cons,filter_insert]
    by_cases e : edge x y z u i
    · rw [ite_eq_left e,card_insert_of_notMem fr]
      exact add_hit e _
    · rw [ite_eq_right e]
      exact skip_hit e _

lemma covers_of_check
    (hex : ∀ {t : Bool} {x y z u : ℕ}, x ∈ D → y ∈ D → z ∈ D → u ∈ D →
      ({x,y} : Finset ℕ) ≠ {z,u} → ¬allowed t x y z u →
      (exempt t x y).testBit (171*z+u) = false)
    (h : ∀ t : Bool, ∀ y ∈ D, success t y = true) : Covers := by
  intro t x hx y hy lt z hz u hu ne na
  have checked := List.all_eq_true.mp (h t y hy) x (List.mem_range.mpr lt)
  have denied : ¬ (tally (core t x y)).2.testBit (171*z+u) = true := by
    have eq := congrArg (fun m : ℕ => m.testBit (171*z+u)) (beq_iff_eq.mp checked)
    change (((tally (core t x y)).2 ||| exempt t x y).testBit (171*z+u)) =
      (exempt t x y).testBit (171*z+u) at eq
    rw [Nat.testBit_or,hex hx hy hz hu ne na,Bool.or_false] at eq
    exact Bool.eq_false_iff.mp eq
  obtain ⟨nd,ok⟩ := selected t hx hy
  have low := mt (tally_ok hz hu nd ok).2.mpr denied
  have sub : (core t x y).toFinset ⊆ heavy t :=
    fun i hi => (ok i (List.mem_toFinset.mp hi)).1
  exact (Nat.lt_of_not_ge low).trans_le (card_le_card (filter_subset_filter (edge x y z u) sub))

end OR04.Cert
