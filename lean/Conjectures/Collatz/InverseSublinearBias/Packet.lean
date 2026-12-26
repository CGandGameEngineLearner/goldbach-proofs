import Conjectures.Collatz.InverseSublinearBias.Kernel
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
open Finset
namespace SubBias

variable {k n z r m j h a : ℕ} {p x D : ℝ}

lemma cop32 (m h : ℕ) : IsCoprime ((3:ℤ)^m) (2^h) :=
  IsCoprime.pow (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩)

lemma integral_iff (x : ℝ) (m : ℕ) (a : ℤ) (e : x*3^m = a) :
    (∃ b : ℤ, x = b) ↔ (3:ℤ)^m ∣ a := by
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨b,?_⟩
    rw [mul_comm]
    exact_mod_cast e.symm
  · rintro ⟨b,hb⟩
    refine ⟨b, mul_right_cancel₀ (show (3:ℝ)^m ≠ 0 by positivity) ?_⟩
    rw [e,hb,mul_comm]
    push_cast
    ring

lemma Level.up (hx : Level m x) (hk : m ≤ k) : Level k x := by
  obtain ⟨⟨i,hi⟩,hn⟩ := hx
  refine ⟨⟨i*3^(k-m),?_⟩,hn⟩
  push_cast
  rw [← hi,mul_assoc (2*x),← pow_add,Nat.add_sub_of_le hk]

lemma Level.branch (hx : Level m x) (r h a : ℕ) : Level (m+r) (branch r h x a) := by
  obtain ⟨⟨i,hi⟩,hn⟩ := hx
  have e : 2*SubBias.branch r h x a * 3^(m+r) = (↑(2^h*(i+2*a*3^m):ℤ):ℝ) := by
    push_cast
    rw [← hi,SubBias.branch,root,pow_add]
    field_simp
  refine ⟨⟨_,e⟩,fun b hb => ?_⟩
  have g := (integral_iff _ _ _ e).mp ⟨b,hb⟩
  have u := (cop32 m h).dvd_of_dvd_mul_left
    (dvd_trans (pow_dvd_pow (3:ℤ) (Nat.le_add_right m r)) g)
  have t : (3:ℤ)^m ∣ i := (dvd_add_left (dvd_mul_left _ _)).mp u
  obtain ⟨b',hb'⟩ := (integral_iff _ _ _ hi).mpr t
  exact hn b' hb'

/-- 对组内的全部频率同时估计。 -/
lemma packet (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 0 < r) (n z j : ℕ) (x : ℝ) :
    (∑ i ∈ range (3^r), fee p (j*r) n z (wave (root r x i))) ≤
      3^r * U p r n j x := by
  induction j generalizing x with
  | zero => simp [fee_zero,U]
  | succ j ih =>
    rw [Nat.succ_mul,U,kernel,mul_sum]
    refine (sum_le_sum (fun i _ =>
      fee_split hp hq (j*r) r n z (wave (root r x i)))).trans ?_
    rw [sum_comm]
    apply sum_le_sum
    intro h _
    rw [← mul_sum,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp hq ..)
    rw [row,mul_sum]
    apply sum_le_sum
    intro i _
    have e : flow r h (wave (root r x i)) = combWave r h (root r x i) (fun _ => 1) :=
      funext fun _ => flow_wave hr _ _ _
    rw [e,mul_left_comm]
    refine (fee_comb hp hq ..).trans ?_
    let f := fun l => fee p (j*r) n z (wave (root r (branch r h x i) l))
    calc
      _ ≤ cap r h (root r x i) * ∑ a ∈ range (3^r), f (2^h*a % 3^r) := by
        rw [mul_sum]
        apply sum_le_sum
        intro a ha
        rw [one_mul,root_wave]
        exact mul_le_mul_of_nonneg_right (cap_ge _ _ _ ha) (fee_nonneg hp hq _)
      _ ≤ _ := by
        rw [sum_permute]
        exact mul_le_mul_of_nonneg_left (ih _) (cap_nonneg ..)

def V (p : ℝ) (r n N : ℕ) (S x : ℝ) :=
  ∑ j ∈ range (N+1), (S+r*(j:ℝ))*U p r n j x

def Uniform (p D : ℝ) (r : ℕ) : Prop :=
  ∀ n N m : ℕ, ∀ x, Level m x → V p r n N (m+D) x ≤ (m+D)^2

def firstBound (r : ℕ) (C p : ℝ) : Prop :=
  ∀ k, r < k → k ≤ 2*r → ∀ a : ℕ, a % 3 ≠ 0 → ∀ n,
    (∑ h ∈ range (n+1), wt p k h * ‖coeff k h (root k 0 a)‖) ≤ C*p^6

lemma firstPoint (hk : r < k) (hu : k ≤ 2*r) (ha : a % 3 ≠ 0) (h : ℕ) :
    ∃ x, Level r x ∧ 2^h*root k 0 a = root r x 0 := by
  let x := (2:ℝ)^h*a/3^(k-r)
  have e : 2*x*3^(k-r) = (↑(2^(h+1)*(a:ℤ):ℤ):ℝ) := by
    push_cast
    unfold x
    rw [pow_succ]
    field_simp
  have hx : Level (k-r) x := by
    refine ⟨⟨_,e⟩, fun b hb => ?_⟩
    have g := (integral_iff _ _ _ e).mp ⟨b,hb⟩
    have h3 := dvd_trans (dvd_pow_self (3:ℤ) (show k-r ≠ 0 by omega))
      ((cop32 (k-r) (h+1)).dvd_of_dvd_mul_left g)
    have t : 3 ∣ a := by exact_mod_cast h3
    exact ha (Nat.mod_eq_zero_of_dvd t)
  refine ⟨x,hx.up (by omega),?_⟩
  unfold root x
  rw [zero_add,Nat.cast_zero,add_zero,div_div,← pow_add,Nat.sub_add_cancel hk.le,mul_div_assoc]

lemma firstFee (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 0 < r) (hd : 1 ≤ D)
    (hv : Uniform p D r) (hk : r < k) (hu : k ≤ 2*r) (n z N h a : ℕ) :
    (∑ j ∈ range (N+1), (4*(((j*r+k):ℕ):ℝ)+2) *
      fee p (j*r) n z (wave (2^h*root k 0 a))) * ‖mask a * coeff k h (root k 0 a)‖ ≤
      10*3^r*(r+D)^2*‖mask a * coeff k h (root k 0 a)‖ := by
  by_cases ha : a % 3 = 0
  · simp [mask,ha]
  obtain ⟨x,hx,ex⟩ := firstPoint hk hu ha h
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv n N r x hx) (by positivity))
  rw [V,mul_sum,ex]
  apply sum_le_sum
  intro j _
  rw [show 10*(3:ℝ)^r*((r+D+r*(j:ℝ))*U p r n j x) =
    10*(r+D+r*(j:ℝ))*(3^r*U p r n j x) by ring]
  refine mul_le_mul ?_ ?_ (fee_nonneg hp hq _) (by have hD := zero_le_one.trans hd; positivity)
  · push_cast
    have g : (k:ℝ) ≤ 2*r := by exact_mod_cast hu
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (Nat.cast_nonneg j)]
  · exact (single_le_sum (f:=fun i => fee p (j*r) n z (wave (root r x i)))
      (fun i _ => fee_nonneg hp hq _) (mem_range.mpr (by positivity : 0 < 3^r))).trans
      (packet hp hq hr ..)

variable {C : ℝ}

lemma blockSum (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 0 < r) (hd : 1 ≤ D)
    (hv : Uniform p D r) (hk : r < k) (hu : k ≤ 2*r) (hc : 0 ≤ C)
    (hf : firstBound r C p) (n N : ℕ) (hz : 0 < z) :
    (∑ j ∈ range (N+1), (4*(((j*r+k):ℕ):ℝ)+2)*mass p (j*r+k) n z) ≤
      3^(2*r) * (10*3^r*(r+D)^2*(C*p^6)) := by
  let f := fun j h a => (4*(((j*r+k):ℕ):ℝ)+2) *
    fee p (j*r) n z (wave (2^h*root k 0 a))
  let b := fun h a => ‖mask a * coeff k h (root k 0 a)‖
  let T := 10*3^r*((r:ℝ)+D)^2
  have ht : 0 ≤ T := by unfold T; positivity
  calc
    _ ≤ ∑ j ∈ range (N+1), ∑ a ∈ range (3^k), ∑ h ∈ range (n+1),
        wt p k h * (f j h a * b h a) := by
      apply sum_le_sum
      intro j _
      refine (mul_le_mul_of_nonneg_left (mass_split hp hq (hr.trans hk) hz (j*r) n)
        (by positivity)).trans ?_
      rw [sum_comm (s:=range (3^k)),mul_sum]
      apply sum_le_sum
      intro h _
      rw [mul_left_comm,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp hq ..)
      refine (mul_le_mul_of_nonneg_left (fee_comb hp hq ..) (by positivity)).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      unfold f b
      ring
    _ ≤ ∑ _a ∈ range (3^k), T*(C*p^6) := by
      rw [sum_comm]
      apply sum_le_sum
      intro a _
      rw [sum_comm]
      calc
        _ ≤ T * (∑ h ∈ range (n+1), wt p k h * b h a) := by
          rw [mul_sum]
          apply sum_le_sum
          intro h _
          rw [mul_left_comm,← mul_sum,← sum_mul]
          exact mul_le_mul_of_nonneg_left (firstFee hp hq hr hd hv hk hu n z N h a)
            (wt_nonneg hp hq ..)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ ht
          by_cases ha : a % 3 = 0
          · simp only [b,mask,ite_eq_left ha,zero_mul,norm_zero,mul_zero,sum_const_zero]
            positivity
          · simpa only [b,mask,ite_eq_right ha,one_mul] using hf k hk hu a ha n
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hu)
        (mul_nonneg ht (by positivity))

/-- 把首组的六阶界和所有后续分组的统一二次界接回硬截断。 -/
lemma combine (hp : 0 < p) (hq : p ≤ 1) (hr : 0 < r) {K : ℝ} (hk : 1 ≤ K)
    (hv : Uniform p (K/p) r) (hc : 0 ≤ C) (hf : firstBound r C p) :
    Bound r ((r:ℝ)*(3^(2*r)*(10*3^r*(r+K)^2*C))) p := by
  intro n k z hz
  let f := fun j : ℕ => (4*(j:ℝ)+2)*mass p j n z
  have hn (j : ℕ) : 0 ≤ f j := mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => mul_nonneg (wt_nonneg hp.le hq ..) (abs_nonneg _))
  have hd : 1 ≤ K/p := (one_le_div hp).mpr (hq.trans hk)
  let T := (3:ℝ)^(2*r) * (10*3^r*(r+K/p)^2*(C*p^6))
  calc
    _ ≤ ∑ i ∈ range ((k+1)*r), f (r+1+i) := by
      unfold expenses
      rw [sum_Ico_eq_sum_range]
      exact sum_le_sum_of_subset_of_nonneg
        (range_mono ((Nat.sub_le ..).trans (Nat.le_mul_of_pos_right (k+1) hr))) (fun i _ _ => hn _)
    _ ≤ ∑ _i ∈ range r, T := by
      rw [sum_flat,sum_comm]
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      simp_rw [show ∀ j : ℕ, r+1+(j*r+i) = j*r+(r+1+i) by intro; omega]
      exact blockSum hp.le hq hr hd hv (by omega : r < r+1+i) (by omega) hc hf n k hz
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      unfold T
      have hkp : 0 < K := by linarith
      calc
        _ = (r:ℝ)*(3^(2*r)*(10*3^r*(r*p+K)^2*C))*p^4 := by field_simp
        _ ≤ _ := by
          apply mul_le_mul _ (pow_le_pow_of_le_one hp.le hq (by decide : 2 ≤ 4)) (by positivity) (by positivity)
          gcongr
          exact mul_le_of_le_one_right (by positivity) hq

end SubBias
