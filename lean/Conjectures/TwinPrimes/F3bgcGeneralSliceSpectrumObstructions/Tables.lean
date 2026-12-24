import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Pivots
-- SPDX-License-Identifier: Apache-2.0

/-
SPDX-License-Identifier: Apache-2.0
Counting independent prime choices. Each relevant degree has one
coordinate, and unused coordinates have a singleton domain.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter
open FlatThree

variable {n j L : ℕ} {F : R}

def Supply (n : ℕ) :=
  ∀ j ≤ n, n < 6*j → 3^j ≤ (2*n)*(primes j).card

theorem supply_large : ∃ N : ℕ, ∀ n ≥ N, Supply n := by
  obtain ⟨K,hK⟩ := uniform_params 1 100000 (by decide)
  refine ⟨6*(100000*K+1),fun n hn j hj hu => ?_⟩
  let k := j/100000
  have hs := (hK j k (by unfold k; omega) (by omega) (by unfold k; omega)).1
  have hk := hs.big
  have hl : 100000*k ≤ j := by unfold k; omega
  have he := (abs_le.mp (full_prime hs hl)).1
  have hp : (3:ℝ)^(j-6*k)*3 ≤ (3:ℝ)^j := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h : (3:ℝ)^j ≤ 2*(j:ℝ)*(primes j).card := by
    unfold primes
    have hn₀ : 0 ≤ (3:ℝ)^j := by positivity
    linarith only [he,hp,hn₀]
  exact (show 3^j ≤ 2*j*(primes j).card by exact_mod_cast h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj))

theorem primes_max (hn : 0 < n) : (primes n).card*n ≤ 3^n := by
  unfold primes
  exact_mod_cast SliceShift.prime_upper hn

abbrev Row (n : ℕ) := Fin (n+1) → R
def pool (n : ℕ) (k : Fin (n+1)) : Finset R :=
  if n < 6*k.val then primes k.val else {1}
def rows (n : ℕ) : Finset (Row n) := Fintype.piFinset (pool n)
def place (n j : ℕ) : Fin (n+1) := ⟨min j n,Nat.lt_succ_of_le (min_le_right _ _)⟩
def readRow (v : Row n) (j : ℕ) := v (place n j)

variable {v u : Row n}

theorem place_val (h : j ≤ n) : (place n j).val = j := min_eq_left h

theorem pool_place (h : j ≤ n) (ht : n < 6*j) : pool n (place n j) = primes j := by
  rw [pool,place_val h,ite_eq_left ht]

theorem Supply.rows (s : Supply n) : (Counter.rows n).Nonempty := by
  apply Fintype.piFinset_nonempty.mpr
  intro k
  unfold pool
  split
  · rename_i h
    have ht := s _ (Nat.le_of_lt_succ k.isLt) h
    apply card_pos.mp
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at ht
    exact (Nat.pow_pos (by decide : 0 < 3)).not_ge ht
  exact singleton_nonempty _

theorem rowTable (hv : v ∈ rows n) : Table n (readRow v) := by
  intro j hj ht
  have h := Fintype.mem_piFinset.mp hv (place n j)
  rwa [pool_place hj ht] at h

def locked (U : Finset (Fin (n+1))) (v : Row n) :=
  (rows n).filter fun u => ∀ k ∈ U, u k = v k

theorem locked_count (U : Finset (Fin (n+1))) (v : Row n)
    (hv : ∀ k ∈ U, v k ∈ pool n k) :
    (locked U v).card * (∏ k ∈ U, (pool n k).card) = (rows n).card := by
  let f (k : Fin (n+1)) := if k ∈ U then {v k} else pool n k
  have he : locked U v = Fintype.piFinset f := by
    ext u
    rw [locked,mem_filter,rows,Fintype.mem_piFinset,Fintype.mem_piFinset]
    constructor
    · rintro ⟨h₁,h₂⟩ k
      by_cases hk : k ∈ U
      · simp only [f,ite_eq_left hk,mem_singleton]; exact h₂ k hk
      simp only [f,ite_eq_right hk]; exact h₁ k
    intro hu
    have h (k : Fin (n+1)) (hk : k ∈ U) : u k = v k := by simpa [f,hk] using hu k
    refine ⟨fun k => ?_,h⟩
    by_cases hk : k ∈ U
    · rw [h _ hk]; exact hv k hk
    simpa [f,hk] using hu k
  rw [he,Fintype.card_piFinset,rows,Fintype.card_piFinset]
  have h₁ : ∏ k ∈ U, (f k).card = 1 :=
    prod_eq_one fun k hk => by simp [f,hk]
  have h₂ : ∏ k ∈ Uᶜ, (f k).card = ∏ k ∈ Uᶜ, (pool n k).card :=
    prod_congr rfl fun k hk => by simp [f,mem_compl.mp hk]
  rw [← prod_compl_mul_prod U (fun k => (f k).card),h₁,mul_one,h₂,prod_compl_mul_prod]

theorem rows_prime (hn : 0 < n) (hp : F ∈ primes n) :
    ((rows n).filter fun v => readRow v n = F).card * (primes n).card = (rows n).card := by
  have hl := pool_place (le_refl n) (by omega)
  have he : (rows n).filter (fun v => readRow v n = F) =
      locked {place n n} (fun _ => F) := by
    ext v
    rw [mem_filter,locked,mem_filter]
    simp [readRow]
  rw [he,← hl,← prod_singleton (fun k => (pool n k).card) (place n n)]
  refine locked_count _ _ ?_
  exact fun k hk => by rw [mem_singleton.mp hk,hl]; exact hp

variable {S B : Block} {P : Family} {m : I → ℕ}

def places (n : ℕ) (m : I → ℕ) (P : Family) : Finset (Fin (n+1)) :=
  P.image (fun B => place n (degreeOf m B))

theorem Labels.placeInj (a : Labels n S m) (t : Tiling S P) :
    Set.InjOn (fun B => place n (degreeOf m B)) (P : Set Block) := by
  intro B hb C hc he
  apply a.distinct _ (t.sub hb) _ (t.sub hc)
  have h := congrArg Fin.val he
  simpa only [place_val (a.range (t.sub hb) (t.pos _ hb)).1,
    place_val (a.range (t.sub hc) (t.pos _ hc)).1] using h

theorem Labels.supplyProd (a : Labels n S m) (s : Supply n) (t : Tiling S P) :
    3^n ≤ (2*n)^P.card * ∏ k ∈ places n m P, (pool n k).card := by
  have he : ∑ B ∈ P, degreeOf m B = n := (t.sum m).trans a.sum
  have h (B : Block) (hb : B ∈ P) : 3^(degreeOf m B) ≤
      (2*n) * (pool n (place n (degreeOf m B))).card := by
    obtain ⟨hl,hu⟩ := a.range (t.sub hb) (t.pos _ hb)
    rw [pool_place hl hu]
    exact s _ hl hu
  have hr := prod_le_prod h
  rw [prod_pow_eq_pow_sum,he,prod_mul_distrib,prod_const] at hr
  rw [places,prod_image (a.placeInj t)]
  exact hr


theorem Labels.tableCount (a : Labels n S m) (s : Supply n) (t : Tiling S P) (hv : v ∈ rows n)
    (Q : Finset (Row n)) (hQ : Q ⊆ rows n)
    (he : ∀ u ∈ Q, ∀ B ∈ P, stone m (readRow u) B = stone m (readRow v) B) :
    Q.card * 3^n ≤ (rows n).card * (2*n)^P.card := by
  have hsub : Q ⊆ locked (places n m P) v := by
    intro u hu
    refine mem_filter.mpr ⟨hQ hu,fun k hk => ?_⟩
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hk
    exact he _ hu B hb
  have hh := locked_count (places n m P) v (fun k _ => Fintype.mem_piFinset.mp hv k)
  apply (Nat.mul_le_mul (card_le_card hsub) (a.supplyProd s t)).trans
  rw [mul_left_comm,← hh,mul_comm _ ((2*n)^P.card)]

end GenThree.Counter
