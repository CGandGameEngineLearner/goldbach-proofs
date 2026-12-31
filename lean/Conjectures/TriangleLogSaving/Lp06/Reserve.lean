import Conjectures.TriangleLogSaving.Lp06.Band
open Finset
namespace BandProof
def rough (S : Finset ℕ) := ((rows S).filter fun x => x.minFac^5 ≤ N^2).card
def score (S : Finset ℕ) : ℤ := 30 * (rough S : ℤ) + 10 * (G S : ℤ) - 27 * (S.card : ℤ)
def stone (b : Bool) (j : ℕ) : Prop :=
  j ∈ A ∧ G {j} = (if b then 2 else 3) ∧ rough {j} = 0

namespace Reserve
def size (n : ℕ) : ℕ := 2^(52*2^n)
def left (n z : ℕ) := z % size n
def right (n z : ℕ) := z / size n
def idx (z : ℕ) := z % 2^32
def divisor (z : ℕ) := z / 2^32
def base (z : ℕ) := N/4+1+2*idx z
def six (z : ℕ) : List ℕ :=
  let x := base z
  [x / divisor z,x+H,x+2*H,N-x,N-(x+H),N-(x+2*H)]

def big : ℕ → ℕ → ℕ
  | 0,z => (six z).prod
  | n+1,z => big n (left n z) * big n (right n z)

def tiny : ℕ → ℕ → ℕ
  | 0,z => divisor z
  | n+1,z => tiny n (left n z) * tiny n (right n z)

def eligible (b : Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,lo,hi,z =>
    let d := divisor z
    let x := base z
    lo ≤ idx z && idx z < hi && idx z < k && x+2*H < N/2 &&
      (six z).all (fun r => decide (2 ≤ r ∧ r ≤ (2^18)^2)) &&
      (if b then 2 ≤ d && d ≤ (2^9)^2 && d * (x/d) == x && d < x/d &&
        N < d^3 && N^2 < d^5 else d == 1)
  | n+1,lo,hi,z =>
    let m := right n z
    let pivot := idx m
    eligible b n lo pivot (left n z) && eligible b n pivot hi m

def safe (x : ℕ) : Prop :=
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧
    x.sqrt ^ 2 ≠ x ∧ N^2 < x.minFac^5

lemma prime_safe {x : ℕ} (hl : N ≤ 4*x) (hu : x < N/2) (hq : (N-x).Prime)
    (hx : x.Prime) : safe x := by
  have big5 : N^2 < x^5 := by
    have hl' : 20747636910 ≤ x := by unfold N at hl; omega
    exact lt_of_lt_of_le (show N^2 < (20747636910:ℕ)^5 by decide)
      (Nat.pow_le_pow_left hl' _)
  unfold safe
  rw [hx.minFac_eq]
  refine ⟨hl,by omega,hq,(threshold hl).2.2,?_,big5⟩
  intro he
  exact (Nat.Prime.not_prime_pow (by decide : (2:ℕ) ≤ 2)) (show (x.sqrt ^ 2).Prime by rw [he]; exact hx)

lemma accept (z : ℕ) (b : Bool) (lo hi : ℕ)
    (h : eligible b 0 lo hi z = true)
    (hL : Nat.Coprime (big 0 z) (sweep 18 0))
    (hS : Nat.Coprime (tiny 0 z) (sweep 9 0)) :
    lo ≤ idx z ∧ idx z < hi ∧ stone b (idx z) := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hl,hr⟩,hk⟩,hm⟩,hu⟩,hc⟩
  refine ⟨hl,hr,?_⟩
  have hall (r : ℕ) (hn : r ∈ six z) : r.Prime := by
    have ht := of_decide_eq_true (List.all_eq_true.mp hu r hn)
    exact certify ht.1 ht.2 (List.dvd_prod hn) hL
  let x := base z
  have small : N ≤ 4*x := by unfold x base N; omega
  change x+2*H < N/2 at hm
  have first : (N-x).Prime := hall _ (by simp [six,x])
  have second : safe (x+H) :=
    prime_safe (by omega) (by omega) (hall _ (by simp [six,x])) (hall _ (by simp [six,x]))
  have third : safe (x+2*H) :=
    prime_safe (by omega) hm (hall _ (by simp [six,x])) (hall _ (by simp [six,x]))
  have spec : safe x ∧ (x.Prime ↔ b = false) := by
    cases b
    · have hd : divisor z = 1 := by simpa using hc
      have hx : x.Prime := hall _ (by simp [six,x,hd])
      exact ⟨prime_safe small (by omega) first hx, by simp [hx]⟩
    · simp only [↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨hd,hs⟩,hx⟩,hlt⟩,hf⟩,h5⟩
      have hp := certify hd hs (dvd_refl _) (show Nat.Coprime (divisor z) (sweep 9 0) from hS)
      have hj := pair_info hp (hall (base z / divisor z) (by simp [six])) hlt
      rw [hx] at hj
      have eq : x.minFac = divisor z := hj.1
      have hn : ¬x.Prime := hj.2.1
      refine ⟨⟨small,by omega,first,?_,fun he => hj.2.2 ⟨_,he⟩,?_⟩, by simp [hn]⟩
      · rwa [eq]
      · rwa [eq]
  have ce : col (idx z) = {x,x+H,x+2*H} := by
    ext y
    simp only [col,mem_image,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,hi,rfl⟩
      unfold x base
      have e : H = 2*k := by rfl
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
    · have e : H = 2*k := by rfl
      unfold x base
      rintro (rfl|rfl|rfl)
      · exact ⟨0,by decide,by omega⟩
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨2,by decide,by omega⟩
  have allsafe (y : ℕ) (hy : y ∈ col (idx z)) : safe y := by
    rw [ce] at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact spec.1
    · exact second
    · exact third
  refine ⟨mem_filter.mpr ⟨mem_range.mpr hk,fun y hy => ?_⟩,?_,?_⟩
  · obtain ⟨a,c,d,e,f,_⟩ := allsafe y hy
    exact ⟨a,c,d,e,f⟩
  · have h2 : (x+H).Prime := hall _ (by simp [six,x])
    have h3 : (x+2*H).Prime := hall _ (by simp [six,x])
    have hs : ({x+2*H} : Finset ℕ).filter Nat.Prime = {x+2*H} := by
      exact filter_eq_self.mpr (by simpa using h3)
    unfold G rows
    rw [singleton_biUnion,ce]
    cases b <;> simp [filter_insert,spec.2,h2,hs]
  · unfold rough rows
    rw [singleton_biUnion,card_eq_zero,filter_eq_empty_iff]
    exact fun y hy => not_le.mpr (allsafe y hy).2.2.2.2.2

def shelf (b : Bool) (lo hi m : ℕ) : Prop :=
  0 < m ∧ ∃ V : Finset ℕ, V.card = m ∧ ∀ j ∈ V, lo ≤ j ∧ j < hi ∧ stone b j

theorem join {b : Bool} {lo hi t u v : ℕ}
    (h₁ : shelf b lo t u) (h₂ : shelf b t hi v) : shelf b lo hi (u+v) := by
  obtain ⟨ju,J,hj,sj⟩ := h₁
  obtain ⟨kv,K,hk,sk⟩ := h₂
  have hd : Disjoint J K := disjoint_left.mpr fun i h k =>
    not_le.mpr (sj i h).2.1 (sk i k).1
  have ht : lo ≤ t ∨ J = ∅ := by
    rcases J.eq_empty_or_nonempty with hh|⟨i,hi⟩
    · exact Or.inr hh
    · exact .inl ((sj i hi).1.trans (sj i hi).2.1.le)
  have hu : t ≤ hi ∨ K = ∅ := by
    rcases K.eq_empty_or_nonempty with hh|⟨i,hi'⟩
    · exact Or.inr hh
    · exact .inl ((sk i hi').1.trans (sk i hi').2.1.le)
  refine ⟨by omega,J ∪ K,by rw [card_union_of_disjoint hd,hj,hk],?_⟩
  intro j h
  rcases mem_union.mp h with h|h
  · exact ⟨(sj j h).1,lt_of_lt_of_le (sj j h).2.1 (hu.resolve_right (by intro e; simp [e] at hk; omega)), (sj j h).2.2⟩
  · exact ⟨le_trans (ht.resolve_right (by intro e; simp [e] at hj; omega)) (sk j h).1,(sk j h).2⟩

theorem unpackStock {n lo hi z : ℕ} {b : Bool}
    (h : eligible b n lo hi z = true)
    (hL : Nat.Coprime (big n z) (sweep 18 0))
    (hS : Nat.Coprime (tiny n z) (sweep 9 0)) :
    shelf b lo hi (2^n) := by
  induction n generalizing lo hi z with
  | zero =>
    refine ⟨by simp,{idx z},by simp,?_⟩
    intro j hj
    rw [mem_singleton.mp hj]
    exact accept z b lo hi h hL hS
  | succ n ih =>
    rw [eligible,Bool.and_eq_true] at h
    rw [big,Nat.coprime_mul_iff_left] at hL
    rw [tiny,Nat.coprime_mul_iff_left] at hS
    rw [pow_succ,Nat.mul_two]
    exact join (ih h.1 hL.1 hS.1) (ih h.2 hL.2 hS.2)
end Reserve
end BandProof
