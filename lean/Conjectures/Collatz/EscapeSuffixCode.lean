import Mathlib

namespace EscapeSuffix
open Finset

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
def W (x n : ℕ) := ((range n).filter (fun i => T^[i] x % 2 = 1)).card

lemma count_succ (x j : ℕ) : W x (j+1) = W x j + T^[j] x % 2 := by
  have h : j ∉ (range j).filter (fun i => T^[i] x % 2 = 1) := by simp
  unfold W
  rw [range_add_one, filter_insert]
  rcases Nat.mod_two_eq_zero_or_one (T^[j] x) with h0 | h1
  · simp [h0]
  · simp [h1, h]

lemma step (u : ℕ) : 3^(u % 2)*u ≤ 2*T u := by
  rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [T,h] <;> omega

lemma step_back (u M j : ℕ) (hm : M ≤ 2*T u) :
    (M-(j+1))*(2*T u) ≤ (M-j)*(3^(u % 2)*u) := by
  rcases Nat.mod_two_eq_zero_or_one u with h | h
  · have ht : 2*T u = u := by simp [T,h]; omega
    rw [ht,h,pow_zero,one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · have ht : 2*T u = 3*u+1 := by simp [T,h]; omega
    rw [ht,h,pow_one]
    by_cases hj : j < M
    · rw [show M-j = M-(j+1)+1 by omega]
      nlinarith only [show M-(j+1) ≤ 3*u by omega]
    · simp [show M-(j+1) = 0 by omega]

lemma lower (x j : ℕ) : 3^(W x j)*x ≤ 2^j*T^[j] x := by
  induction j with
  | zero => simp [W]
  | succ j ih =>
    rw [count_succ,pow_add (3:ℕ),pow_succ (2:ℕ),Function.iterate_succ_apply']
    nlinarith only [Nat.mul_le_mul_left (3^(T^[j] x % 2)) ih,
      Nat.mul_le_mul_left (2^j) (step (T^[j] x))]

lemma upper (x j M : ℕ) (hm : ∀ i, 0 < i → i ≤ j → M ≤ 2*T^[i] x) :
    (M-j)*2^j*T^[j] x ≤ M*3^(W x j)*x := by
  induction j with
  | zero => simp [W]
  | succ j ih =>
    have hs := hm (j+1) (by omega) le_rfl
    rw [Function.iterate_succ_apply'] at hs
    rw [count_succ,pow_add (3:ℕ),pow_succ (2:ℕ),Function.iterate_succ_apply']
    have hi := ih (fun i hp hi => hm i hp (by omega))
    nlinarith only [Nat.mul_le_mul_left (3^(T^[j] x % 2)) hi,
      Nat.mul_le_mul_left (2^j) (step_back _ M j hs)]

lemma sep {j : ℕ} (hj : 0 < j) (k : ℕ) : 2^j ≠ (3:ℕ)^k := by
  intro e
  have h : 2 ∣ (3:ℕ)^k := e ▸ dvd_pow_self (2:ℕ) hj.ne'
  exact Nat.not_even_iff_odd.mpr ((show Odd (3:ℕ) by decide).pow) (even_iff_two_dvd.mpr h)

lemma compare {x j M q : ℕ} (hx : 0 < x) (hb : j*2^j < M)
    (hm : ∀ i, 0 < i → i ≤ j → M ≤ 2*T^[i] x) (h : x ≤ q*T^[j] x) :
    2^j ≤ q*3^(W x j) := by
  by_contra! hq
  have hj : j ≤ M := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^j)).trans hb.le
  have he : (M-j)*2^j+j*2^j = M*2^j := by rw [← add_mul,Nat.sub_add_cancel hj]
  have hp := Nat.mul_le_mul_left M (show q*3^(W x j)+1 ≤ 2^j from hq)
  rw [mul_add,mul_one] at hp
  have hg : M*(q*3^(W x j)) < (M-j)*2^j := by omega
  nlinarith only [Nat.mul_le_mul_left ((M-j)*2^j) h, Nat.mul_le_mul_left q (upper _ _ _ hm),
    Nat.mul_lt_mul_of_pos_right hg hx]

lemma rise {x j M : ℕ} (hx : 0 < x) (hj : 0 < j) (hb : j*2^j < M)
    (hm : ∀ i, 0 < i → i ≤ j → M ≤ 2*T^[i] x) (h : x ≤ T^[j] x) :
    2^j < 3^(W x j) := by
  have hq := compare (q := 1) hx hb hm (by simpa using h)
  rw [one_mul] at hq
  exact hq.lt_of_ne (sep hj _)

lemma fall {x j : ℕ} (hx : 0 < x) (hj : 0 < j) (h : T^[j] x ≤ x) :
    3^(W x j) < 2^j := by
  have he := (lower x j).trans (Nat.mul_le_mul_left _ h)
  exact (Nat.le_of_mul_le_mul_right he hx).lt_of_ne (sep hj _).symm

lemma distinct {x n M : ℕ} (hb : n*2^n < M) (hm : ∀ i, i ≤ n → M ≤ 2*T^[i] x) :
    ∀ i j, i < j → j ≤ n → T^[i] x ≠ T^[j] x := by
  intro i j hij hj e
  have hi := hm i (by omega)
  have hp : 0 < T^[i] x := by omega
  have hh : T^[j-i] (T^[i] x) = T^[i] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ←e]
  have hm' : ∀ k, 0 < k → k ≤ j-i → M ≤ 2*T^[k] (T^[i] x) := by
    intro k _ hk
    rw [← Function.iterate_add_apply]
    exact hm _ (by omega)
  have hb' : (j-i)*2^(j-i) < M :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))) hb
  exact (rise hp (by omega) hb' hm' hh.ge).not_ge (fall hp (by omega) hh.le).le

end EscapeSuffix

open EscapeSuffix




theorem Conjectures.Collatz.EscapeSuffixCode : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let D : ℕ → ℕ → Prop := fun x n => S x n ∧ (∀ i : ℕ, i ≤ n → T^[n] x ≤ T^[i] x) ∧ x ≤ 4 * T^[n] x; ∀ n x : ℕ, 0 < n → 8 * n * 2 ^ n ≤ x → (D x n ↔ ((∀ j : ℕ, 0 < j → j ≤ n → 3 ^ W (T^[n - j] x) j < 2 ^ j) ∧ 2 ^ n ≤ 4 * 3 ^ W x n)))) := by
  intro t0 s0 w0 d0 n x hn hx
  change ((s0 x n ∧ (∀ i : ℕ, i ≤ n → T^[n] x ≤ T^[i] x) ∧ x ≤ 4*T^[n] x) ↔
    ((∀ j : ℕ, 0 < j → j ≤ n → 3^W (T^[n-j] x) j < 2^j) ∧ 2^n ≤ 4*3^W x n))
  let M := 4*(n*2^n)
  have hpos : 0 < n*2^n := by positivity
  have hM : n*2^n < M := by unfold M; omega
  have hx' : 2*M ≤ x := by unfold M; nlinarith
  have hxp : 0 < x := by omega
  have hb (j : ℕ) (hj : j ≤ n) : j*2^j < M :=
    lt_of_le_of_lt (Nat.mul_le_mul hj (Nat.pow_le_pow_right (by decide) hj)) hM
  have hend (j : ℕ) (hj : j ≤ n) : T^[j] (T^[n-j] x) = T^[n] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hj]
  constructor
  · rintro ⟨_, hm, hu⟩
    constructor
    · intro j hj h
      have h' := hm (n-j) (by omega)
      exact fall (by omega) hj ((hend j h).le.trans h')
    · refine compare hxp hM ?_ hu
      intro i _ hi
      have := hm i hi
      omega
  · rintro ⟨hp, hu⟩
    have hfin : x ≤ 4*T^[n] x := by
      have hl := lower x n
      apply Nat.le_of_mul_le_mul_left (show 2^n*x ≤ 2^n*(4*T^[n] x) from ?_) (by positivity)
      nlinarith only [Nat.mul_le_mul_right x hu, Nat.mul_le_mul_left 4 hl]
    have hm : ∀ j, j ≤ n → T^[n] x ≤ T^[n-j] x := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj
        by_cases h0 : j = 0
        · simp [h0]
        by_contra! ht
        have hy : 0 < T^[n-j] x := by
          have hl := lower x (n-j)
          have hr : 0 < 3^W x (n-j)*x := by positivity
          exact Nat.pos_of_mul_pos_left (hr.trans_le hl)
        have hseg : ∀ i, 0 < i → i ≤ j → M ≤ 2*T^[i] (T^[n-j] x) := by
          intro i hi hi'
          have hh := ih (j-i) (by omega) (by omega)
          rw [← Function.iterate_add_apply, show i+(n-j) = n-(j-i) by omega]
          omega
        have hr := rise hy (by omega) (hb j hj) hseg (ht.le.trans (hend j hj).ge)
        exact hr.not_ge (hp j (by omega) hj).le
    have hw (i : ℕ) (hi : i ≤ n) : T^[n] x ≤ T^[i] x := by
      simpa only [Nat.sub_sub_self hi] using hm (n-i) (by omega)
    refine ⟨distinct hM ?_, hw, hfin⟩
    intro i hi
    have := hw i hi
    omega
