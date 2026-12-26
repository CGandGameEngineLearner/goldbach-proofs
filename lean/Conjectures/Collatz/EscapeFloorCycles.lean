import Mathlib
import Conjectures.Collatz.PeakHarmonic
import Conjectures.Collatz.PeakBoundedK

namespace FloorCycleBound
open Finset Function

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

def N (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def O (a x : ℕ) := (range a).filter fun i => N i x % 2 = 1

def Near (x n : ℕ) :=
  (∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x) ∧
  max x (T^[n] x) ≤ 4 * min x (T^[n] x) ∧
    ∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x

def Law (C : ℕ) := ∀ x n : ℕ, 0 < x → Near x n → n^20 ≤ C*max x (T^[n] x)

def Gap (D : ℕ) := ∀ A K : ℕ, 0 < A → 0 < K →
  (K : ℝ) * Real.log 3 < (A : ℝ) * Real.log 2 →
  1 ≤ (D : ℝ) * (K : ℝ)^5 * ((A : ℝ)*Real.log 2 - (K : ℝ)*Real.log 3)

lemma N_eq (k x : ℕ) : N k x = T^[k] x := by
  unfold N
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',←ih]

lemma step (x : ℕ) : x ≤ 2*T x := by
  unfold T
  split <;> omega

lemma law_pos {C : ℕ} (h : Law C) : 0 < C := by
  have ht : T^[1] 1 = 2 := rfl
  have hnear : Near 1 1 := by
    refine ⟨?_,by rw [ht];decide,?_⟩
    · intro i j hij hj
      rw [show i=0 by omega,show j=1 by omega,ht]
      decide
    · intro i hi
      rw [ht]
      rcases show i = 0 ∨ i = 1 by omega with e|e <;> rw [e] <;> decide
  have hb := h 1 1 (by decide) hnear
  rw [ht,one_pow,show max 1 2 = 2 by decide] at hb
  omega

lemma short {A m C : ℕ} (hC : Law C) (hA : 0 < A) (hm : 0 < m)
    (hper : minimalPeriod T m = A) (hlo : ∀ j, m ≤ T^[j] m) :
    (A-1)^20 ≤ C*(2*m) := by
  have hr : T^[A] m = m := by rw [← hper, iterate_minimalPeriod]
  have he : T (T^[A-1] m) = m := by
    rw [←iterate_succ_apply' T, show (A-1).succ = A by omega,hr]
  have hu := step (T^[A-1] m)
  rw [he] at hu
  have hnear : Near m (A-1) := by
    unfold Near
    rw [min_eq_left (hlo _),max_eq_right (hlo _)]
    refine ⟨?_,by omega,fun i _ => hlo i⟩
    intro i j hij hj heq
    have hh : j < minimalPeriod T m := by omega
    exact hij.not_ge (le_of_lt_minimalPeriod_of_iterate_eq hh heq.symm)
  have hw := hC m (A-1) hm hnear
  rw [max_eq_right (hlo _)] at hw
  exact hw.trans (Nat.mul_le_mul_left C hu)

lemma harmonic {D x A m : ℕ} (hD : Gap D) (hx : 0 < x) (hA : 0 < A)
    (hret : N A x = x) (hlo : ∀ i, m ≤ N i x) (hm : 0 < m) (hk : 0 < (O A x).card) :
    m ≤ D*(O A x).card^6 := by
  let K := (O A x).card
  let R := ∑ i ∈ O A x, 1 / (N i x : ℝ)
  let L := (A : ℝ) - Real.log 3 / Real.log 2 * (K : ℝ)
  have hh : 0 < L ∧ R / 4 ≤ L * Real.log 2 ∧ L * Real.log 2 ≤ R / 3 :=
    Conjectures.Collatz.PeakHarmonic x A hx hA hret
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : L * Real.log 2 = (A : ℝ)*Real.log 2 - (K : ℝ)*Real.log 3 := by
    unfold L
    rw [sub_mul,mul_right_comm (Real.log 3 / _),div_mul_cancel₀ _ hp.ne',mul_comm (Real.log 3)]
  have hl : 0 < L * Real.log 2 := mul_pos hh.1 hp
  have hd := hD A K hA hk (sub_pos.mp (he ▸ hl))
  rw [←he] at hd
  have hsum : R * (m : ℝ) ≤ K := by
    unfold R
    rw [sum_mul]
    calc
      _ ≤ ∑ _ ∈ O A x, (1:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        have h1 : (m : ℝ) ≤ (N i x : ℝ) := by exact_mod_cast hlo i
        rw [one_div,inv_mul_eq_div]
        exact (div_le_one (by exact_mod_cast hm.trans_le (hlo i))).mpr h1
      _ = K := by simp [K]
  have hmp : 0 ≤ (m : ℝ) := by positivity
  have hres : (L*Real.log 2)*(m:ℝ) ≤ K := by
    have h1 := mul_le_mul_of_nonneg_right hh.2.2 hmp
    linarith [show 0 ≤ (K:ℝ) by positivity]
  have heq : (m:ℝ) ≤ D*(K:ℝ)^6 := by
    calc
      _ ≤ ((D:ℝ)*(K:ℝ)^5*(L*Real.log 2))*(m:ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hd hmp
      _ = (D:ℝ)*(K:ℝ)^5*((L*Real.log 2)*(m:ℝ)) := by ring
      _ ≤ (D:ℝ)*(K:ℝ)^5*(K:ℝ) := mul_le_mul_of_nonneg_left hres (by positivity)
      _ = _ := by ring
  exact_mod_cast heq

end FloorCycleBound

namespace FloorCycleBound
open Function Finset

lemma count_bound {C D A m K : ℕ} (hc : 0 < C) (hd : 0 < D) (ha : 0 < A) (hk : K ≤ A)
    (hl : (A-1)^20 ≤ C*(2*m)) (hu : m ≤ D*K^6) : K ≤ 2*C*D := by
  by_cases hb : A ≤ 2
  · have h : 1 ≤ C*D := Nat.mul_pos hc hd
    rw [mul_assoc]
    omega
  have hs : A ≤ (A-1)^2 := by
    have he : A-1+1=A := by omega
    have hi : 2 ≤ A-1 := by omega
    nlinarith
  have ht : A^7 ≤ (A-1)^20 := by
    have h := Nat.pow_le_pow_left hs 7
    rw [← pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hmain : A*A^6 ≤ (2*C*D)*A^6 := by
    calc
      _ = A^7 := by ring
      _ ≤ C*(2*m) := ht.trans hl
      _ ≤ C*(2*(D*A^6)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))))
      _ = _ := by ring
  exact hk.trans (Nat.le_of_mul_le_mul_right hmain (by positivity))

theorem bound {C D : ℕ} (hd : 0 < D) (hc : Law C) (hg : Gap D)
    {x a : ℕ} (hx : 0 < x) (ha : 0 < a) (he : T^[a] x = x) : x ≤ 12^(2*C*D) := by
  let A := minimalPeriod T x
  have hper : x ∈ periodicPts T := mk_mem_periodicPts ha he
  have hA : 0 < A := minimalPeriod_pos_of_mem_periodicPts hper
  have hret : N A x = x := (N_eq _ _).trans iterate_minimalPeriod
  have hup : x ≤ 12^(O A x).card := Conjectures.Collatz.PeakBoundedK x A hx hA hret
  apply hup.trans
  apply Nat.pow_le_pow_right (by decide)
  by_cases hk : (O A x).card = 0
  · omega
  obtain ⟨i,_,hi⟩ := exists_min_image (range A) (fun i => T^[i] x) ⟨0,mem_range.mpr hA⟩
  let m := T^[i] x
  have hlo (j : ℕ) : m ≤ T^[j] x := by
    have h := hi (j % A) (mem_range.mpr (Nat.mod_lt _ hA))
    exact h.trans_eq (iterate_mod_minimalPeriod_eq (f := T) (x := x))
  have hp (k : ℕ) : 0 < T^[k] x := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [iterate_succ_apply']
      have := step (T^[k] x)
      omega
  have hs : (A-1)^20 ≤ C*(2*m) := by
    apply short hc hA (hp i) (minimalPeriod_apply_iterate hper i)
    intro j
    rw [←iterate_add_apply]
    exact hlo _
  have hl := harmonic hg hx hA hret (m := m) (fun j => by rw [N_eq]; exact hlo j)
    (hp i) (Nat.pos_of_ne_zero hk)
  exact count_bound (law_pos hc) hd hA ((card_filter_le _ _).trans (card_range A).le) hs hl

end FloorCycleBound


theorem Conjectures.Collatz.EscapeFloorCycles : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let R : ℕ → ℕ → Prop := fun x n => S x n ∧ max x (T^[n] x) ≤ 4 * min x (T^[n] x) ∧ (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x); let H : ℕ → Prop := fun C => ∀ x n : ℕ, 0 < x → R x n → n ^ 20 ≤ C * max x (T^[n] x); ∀ C D : ℕ, 0 < D → H C → (∀ A K : ℕ, 0 < A → 0 < K → (K : ℝ) * Real.log 3 < (A : ℝ) * Real.log 2 → 1 ≤ (D : ℝ) * (K : ℝ) ^ 5 * ((A : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) → (∀ x a : ℕ, 0 < x → 0 < a → T^[a] x = x → x ≤ 12 ^ (2 * C * D)))) := by
  intro t0 s0 r0 h0 C D hd hc hg x a hx ha he
  exact FloorCycleBound.bound (C := C) hd hc hg (x := x) hx ha he
