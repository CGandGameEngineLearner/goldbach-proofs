import Mathlib.Data.Nat.Bits
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LP08
open Finset

abbrev Word := Finset (Fin 12)
abbrev Tracks := Fin 12 → ℕ

def decode (n : ℕ) : Word := univ.filter fun i => n.testBit i.val

lemma mem_decode {n : ℕ} {i : Fin 12} :
    i ∈ decode n ↔ n.testBit i.val = true := by simp [decode]

lemma decode_inj {x y : ℕ} (hx : x < 4096) (hy : y < 4096)
    (h : decode x = decode y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i < 12
  · rw [Bool.eq_iff_iff]
    exact (mem_decode (n:=x) (i:=⟨i,e⟩)).symm.trans (h ▸ mem_decode)
  have hp : 4096 ≤ (2:ℕ)^i :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 12 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (hx.trans_le hp),Nat.testBit_lt_two_pow (hy.trans_le hp)]

lemma has_code (w : Word) : ∃ x < 4096, decode x = w := by
  let U : Finset Word := (univ : Word).powerset
  have he : (range 4096).image decode = U := by
    refine eq_of_subset_of_card_le (fun x _ => mem_powerset.mpr (subset_univ x)) ?_
    rw [card_image_of_injOn (fun _ hx _ hy e =>
      decode_inj (mem_range.mp hx) (mem_range.mp hy) e),card_range]
    simp [U]
  have hw : w ∈ (range 4096).image decode := he.symm ▸ mem_powerset.mpr (subset_univ w)
  obtain ⟨n,hn,e⟩ := mem_image.mp hw
  exact ⟨n,mem_range.mp hn,e⟩

def read (v : Tracks) (t : ℕ) : Word := univ.filter fun i => (v i).testBit t

lemma mem_read {v : Tracks} {t : ℕ} {i : Fin 12} :
    i ∈ read v t ↔ (v i).testBit t = true := by simp [read]

inductive Rule where
  | no
  | yes
  | select (i : Fin 12) (u v : Rule)

def Rule.test (w : Fin 12 → Bool) : Rule → Bool
  | .no => false
  | .yes => true
  | .select i u v => bif w i then test w u else test w v

def Rule.walk (x : Tracks) : Rule → ℕ
  | .no => 0
  | .yes => (1 <<< 262144) - 1
  | .select i u v => (walk x v) ^^^ (x i &&& ((walk x u) ^^^ (walk x v)))

lemma Rule.correct (q : Rule) (x : Tracks) (t : ℕ) (ht : t < 262144) :
    (q.walk x).testBit t = q.test (fun i => (x i).testBit t) := by
  induction q with
  | no => simp [walk,test]
  | yes => simp [walk,test,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,ht]
  | select i u v ih ig =>
    rw [walk,test,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,ih,ig]
    cases (x i).testBit t <;> cases (u.test (fun i => (x i).testBit t)) <;>
      cases (v.test (fun i => (x i).testBit t)) <;> rfl

def permitted (q : Rule) (n : ℕ) : Bool := q.test (fun i => n.testBit i.val)

def limits (q : Rule) : Finset ℕ := (range 4096).filter fun n => permitted q n

def testUpper (q : Rule) : Bool :=
  let l := (List.range 4096).filter (permitted q)
  l.length == 3117 && l.all (fun n => decide ((decode n).card ≤ 10))

theorem limits_ok {q : Rule} (h : testUpper q = true) :
    (limits q).card = 3117 ∧ ∀ x ∈ limits q, (decode x).card ≤ 10 := by
  simp only [testUpper,Bool.and_eq_true,beq_iff_eq] at h
  have e : limits q = ((List.range 4096).filter (permitted q)).toFinset := by
    ext n
    simp [limits]
  rw [e,List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  exact ⟨h.1,fun n hn =>
    of_decide_eq_true (List.all_eq_true.mp h.2 n (List.mem_toFinset.mp hn))⟩

def noMiss (q : Rule) (x : Tracks) (n : ℕ) :=
  let m := (1 <<< (n+1)) - 1
  q.walk x &&& m == m

lemma upper_of_noMiss {q : Rule} {x : Tracks} {n t : ℕ} (hn : n ≤ 262143) (ht : t ≤ n)
    (h : noMiss q x n = true) : read x t ∈ (limits q).image decode := by
  have ha := congrArg (fun u : ℕ => u.testBit t) (beq_iff_eq.mp h :
    q.walk x &&& ((1 <<< (n+1))-1) = (1 <<< (n+1))-1)
  rw [Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show t < n+1 by omega),Bool.and_true,Rule.correct _ _ _ (by omega)] at ha
  obtain ⟨c,hc,he⟩ := has_code (read x t)
  refine mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_range.mpr hc,?_⟩,he⟩
  have hm : (fun i : Fin 12 => c.testBit i.val) = (fun i => (x i).testBit t) := by
    funext i
    rw [Bool.eq_iff_iff]
    exact (mem_decode (n:=c) (i:=i)).symm.trans (he ▸ mem_read)
  change permitted q c = true
  rw [permitted,hm]
  exact ha

theorem xor_cover (S : Finset Word) (hs : S.card = 3117) (t : Word) :
    ∃ a ∈ S, ∃ c ∈ S, t = (a \ c) ∪ (c \ a) := by
  let f : Word → Word := fun x => (x \ t) ∪ (t \ x)
  have action (x : Word) : t = (x \ f x) ∪ (f x \ x) := by
    ext i
    by_cases ha : i ∈ x <;> by_cases hb : i ∈ t <;> simp [f,ha,hb]
  have twice (x : Word) : f (f x) = x := by
    ext i
    by_cases ha : i ∈ x <;> by_cases hb : i ∈ t <;> simp [f,ha,hb]
  have hf : Function.Injective f := Function.LeftInverse.injective (g:=f) twice
  have hcard := card_union_add_card_inter S (S.image f)
  rw [card_image_of_injective _ hf,hs] at hcard
  have hu : S ∪ S.image f ⊆ (univ : Word).powerset :=
    fun w _ => mem_powerset.mpr (subset_univ w)
  have hub := card_le_card hu
  have hc : (univ : Word).powerset.card = 4096 := by simp
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (S ∩ S.image f).card by omega)
  obtain ⟨h1,h2⟩ := mem_inter.mp hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h2
  exact ⟨x,hx,f x,h1,action x⟩

end LP08
