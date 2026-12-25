import Mathlib

open Finset

namespace WeightedPeeling

/-- Local comparison for every prime factor. Only factors below nine
use the extra factor of two. -/
private lemma local_bound {p : ℕ} (hp : 2 ≤ p) :
    p^16 ≤ ((if p<9 then 2 else 1)*(p-1))^16 * p := by
  split
  next h =>
    exact (Nat.pow_le_pow_left (by omega : p ≤ 2*(p-1)) _).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  next h =>
    rw [one_mul]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8^16)
    calc
      _ = (8*p)^16 := by rw [mul_pow]
      _ ≤ (9*(p-1))^16 := Nat.pow_le_pow_left (by omega) _
      _ = 9^16*(p-1)^16 := mul_pow _ _ _
      _ ≤ (8^16*p)*(p-1)^16 :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

private lemma totient_bound {n : ℕ} (hn : 0 < n) :
    n^16 ≤ (2^9*n.totient)^16*n := by
  let S := n.primeFactors
  let d := ∏ p ∈ S, (p-1)
  have pos : 0 < d := prod_pos fun p hp => Nat.sub_pos_of_lt
    (Nat.prime_of_mem_primeFactors hp).one_lt
  have h := prod_le_prod (s:=S) (f:=fun p => p^16)
    (g:=fun p => ((if p<9 then 2 else 1)*(p-1))^16*p)
    (fun p hp => local_bound (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [prod_pow,prod_mul_distrib,prod_pow,prod_mul_distrib,
      ←prod_filter (fun p => p<9) (fun _ => 2),prod_const] at h
  have k : (S.filter fun p => p<9).card ≤ 9 := by
    rw [←card_range 9]
    exact card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have l := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have bound : (∏ p ∈ S,p)^16 ≤ (2^9*d)^16*n :=
    h.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) k)) _) l)
  apply Nat.le_of_mul_le_mul_right _ (show 0<d^16 by positivity)
  calc
    _ = (n.totient*(∏ p ∈ S,p))^16 := by rw [←mul_pow,Nat.totient_mul_prod_primeFactors]
    _ ≤ n.totient^16 * ((2^9*d)^16*n) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ bound
    _ = _ := by ring

private lemma term {n : ℕ} (hn : 0 < n) :
    (n:ℝ)^((3:ℝ)/4)/(n.totient:ℝ)^2 ≤
      (2:ℝ)^18 * (1/(n:ℝ)^((9:ℝ)/8)) := by
  have pos := Nat.totient_pos.mpr hn
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    ←Real.rpow_add (by positivity)]
  apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by positivity)
  rw [←Real.rpow_mul_natCast (by positivity),show ((3:ℝ)/4+9/8)*(↑(8:ℕ):ℝ)=↑(15:ℕ) by norm_num,
    Real.rpow_natCast]
  have e : n^15 ≤ (2^9*n.totient)^16 := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [←pow_succ]
    exact totient_bound hn
  have cast : (n:ℝ)^15 ≤ (2^9*(n.totient:ℝ))^16 := by exact_mod_cast e
  exact cast.trans_eq (by ring)

private lemma uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      ∑ i ∈ Icc 1 Q, (i:ℝ)^((3:ℝ)/4)/(i.totient:ℝ)^2 ≤ C := by
  let f := fun i : ℕ => 1/(i:ℝ)^((9:ℝ)/8)
  have hs : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have pos (i) : 0 ≤ f i := by unfold f;positivity
  refine ⟨2^18*(∑' i, f i)+1,by have po : 0 ≤ ∑' i, f i := tsum_nonneg pos;positivity,?_⟩
  intro Q _
  have h := hs.sum_le_tsum (Icc 1 Q) (fun i _ => pos i)
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun _ hi => term (mem_Icc.mp hi).1

end WeightedPeeling

namespace WeightedPeeling

private lemma second (B : Finset ℕ) (K f : ℕ → ℝ) (hK : ∀ i ∈ B, 0 ≤ K i) :
    (∑ i ∈ B, K i * f i)^2 ≤ (∑ i ∈ B, K i) * ∑ i ∈ B, K i * f i^2 := by
  have r (g : ℕ → ℝ) :
      ∑ i ∈ B, (Real.sqrt (K i))^2*g i = ∑ i ∈ B, K i*g i :=
    sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hK i hi)]
  have a := sum_mul_sq_le_sq_mul_sq B (fun i => Real.sqrt (K i))
    (fun i => Real.sqrt (K i)*f i)
  simp only [← mul_assoc, ← sq, mul_pow] at a
  rw [r f,r (fun i => f i^2),sum_congr rfl (fun i hi => Real.sq_sqrt (hK i hi))] at a
  exact a

private lemma fourth (B : Finset ℕ) (K f : ℕ → ℝ) (hK : ∀ i ∈ B, 0 ≤ K i) :
    (∑ i ∈ B, K i * f i)^4 ≤ (∑ i ∈ B, K i)^3 * ∑ i ∈ B, K i * f i^4 := by
  have a := pow_le_pow_left₀ (sq_nonneg _) (second B K f hK) 2
  have b := second B K (fun i => f i^2) hK
  rw [←pow_mul,mul_pow] at a
  simp only [← pow_mul,show 2*2=4 by decide] at b
  exact a.trans ((mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq (by ring))

private lemma complex (B M : Finset ℕ) (K : ℕ → ℝ) (G : ℕ → ℕ → ℂ)
    (hK : ∀ b ∈ B, 0 ≤ K b) :
    ∑ m ∈ M, ‖∑ b ∈ B, (K b:ℂ)*G b m‖^4 ≤
      (∑ b ∈ B, K b)^3 * ∑ b ∈ B, K b * ∑ m ∈ M, ‖G b m‖^4 := by
  conv_rhs => rhs; simp only [mul_sum]; rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  apply le_trans _ (fourth B K (fun b => ‖G b m‖) hK)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  exact le_of_eq (sum_congr rfl fun i hi => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hK i hi)])

private lemma restrict {I S : Finset ℕ} (sub : S ⊆ I) (f : ℕ → ℝ) {B : ℝ}
    (pos : 0 ≤ B) (h : ∑ i ∈ I, f i^4 ≤ B) :
    |∑ i ∈ S, f i| ≤ B^((1:ℝ)/4) * (S.card:ℝ)^((3:ℝ)/4) := by
  have l := fourth S (fun _ => 1) f (by simp)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at l
  have u : ∑ i ∈ S, f i^4 ≤ B :=
    (sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)).trans h
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [Even.pow_abs (by decide : Even 4),mul_pow,←Real.rpow_mul_natCast pos,
    ←Real.rpow_mul_natCast (by positivity),show (1:ℝ)/4*↑(4:ℕ)=1 by norm_num,
    show (3:ℝ)/4*↑(4:ℕ)=↑(3:ℕ) by norm_num,Real.rpow_one,Real.rpow_natCast,mul_comm B]
  exact l.trans (mul_le_mul_of_nonneg_left u (by positivity))

end WeightedPeeling

open WeightedPeeling

theorem Conjectures.Goldbach.RoughFourthMomentMinkowskiPeelingBridge : (by
  classical
  exact
    (∀ (B M : Finset ℕ) (K : ℕ → ℝ) (G : ℕ → ℕ → ℂ),
      (∀ b ∈ B, 0 ≤ K b) →
      ∑ m ∈ M, ‖∑ b ∈ B, (K b : ℂ) * G b m‖ ^ 4 ≤
        (∑ b ∈ B, K b) ^ 3 * ∑ b ∈ B, K b * ∑ m ∈ M, ‖G b m‖ ^ 4) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ Q : ℕ, 1 ≤ Q →
        ∑ e ∈ Finset.Icc 1 Q,
          ((e : ℝ) ^ ((3 : ℝ) / 4) / ((Nat.totient e : ℝ) ^ 2)) ≤ C₀) ∧
      (∀ (Q : ℕ) (H A : ℝ) (M : Finset ℕ) (b : ℕ → ℕ → ℂ),
        1 ≤ Q → 0 ≤ H → 0 ≤ A →
        (∀ e ∈ Finset.Icc 1 Q,
          ∑ m ∈ M.filter (fun m => e ∣ m), ‖b e m‖ ^ 4 ≤ (H / (e : ℝ)) * A) →
        ∑ m ∈ M,
          ‖∑ e ∈ (Finset.Icc 1 Q).filter (fun e => e ∣ m),
            (((e : ℝ) / ((Nat.totient e : ℝ) ^ 2) : ℝ) : ℂ) * b e m‖ ^ 4 ≤
          C₀ ^ 4 * H * A)) ∧
    (∀ (I S : Finset ℕ) (R₂ M_H E_maj E_rem : ℕ → ℝ) (H c B₄ B₂ : ℝ),
      S ⊆ I → 0 < H → 0 < c → 0 ≤ B₄ → 0 ≤ B₂ →
      (∀ m ∈ I, R₂ m = M_H m + E_maj m + E_rem m) →
      (∀ m ∈ I, c * H ≤ M_H m) →
      (∑ m ∈ I, (E_maj m) ^ 4 ≤ B₄) →
      (∑ m ∈ I, (E_rem m) ^ 2 ≤ B₂) →
      (((I.filter (fun m => R₂ m ≤ 0)).card : ℝ) ≤
          (16 / (c * H) ^ 4) * B₄ + (4 / (c * H) ^ 2) * B₂) ∧
      (|∑ m ∈ S, E_maj m| ≤
          B₄ ^ ((1 : ℝ) / 4) * ((S.card : ℝ) ^ ((3 : ℝ) / 4))) ∧
      (B₄ ^ ((1 : ℝ) / 4) * ((S.card : ℝ) ^ ((3 : ℝ) / 4)) +
          |∑ m ∈ S, E_rem m| < ∑ m ∈ S, M_H m →
        ∃ m ∈ S, 0 < R₂ m))) := by
  classical
  refine ⟨WeightedPeeling.complex,?_,?_⟩
  · obtain ⟨C,hC,cap⟩ := WeightedPeeling.uniform
    refine ⟨C,hC,cap,?_⟩
    intro Q H A M b q h a bound
    let B := Icc 1 Q
    let K := fun e : ℕ => (e:ℝ)^((3:ℝ)/4)/(e.totient:ℝ)^2
    let G := fun e m : ℕ => if e ∣ m then (((e:ℝ)^((1:ℝ)/4):ℝ):ℂ)*b e m else 0
    have price (e) (he : e ∈ B) : ∑ m ∈ M, ‖G e m‖^4 ≤ H*A := by
      have pe : 0 < (e:ℝ) := by exact_mod_cast (mem_Icc.mp he).1
      have w : (∑ m ∈ M, ‖G e m‖^4) = e*∑ m ∈ M.filter (fun m => e ∣ m), ‖b e m‖^4 := by
        rw [sum_filter,mul_sum]
        refine sum_congr rfl fun m _ => ?_
        unfold G
        split
        · rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg (by positivity),←Real.rpow_mul_natCast pe.le,
            show (1:ℝ)/4*↑(4:ℕ)=1 by norm_num,Real.rpow_one]
        · simp
      rw [w]
      exact (mul_le_mul_of_nonneg_left (bound e he) pe.le).trans_eq (by field_simp)
    have coef (m) :
        (∑ e ∈ B.filter (fun e => e ∣ m), (((e:ℝ)/(e.totient:ℝ)^2:ℝ):ℂ)*b e m) =
        ∑ e ∈ B, (K e:ℂ) * G e m := by
      rw [sum_filter]
      refine sum_congr rfl fun e he => ?_
      have pe : 0 < (e:ℝ) := by exact_mod_cast (mem_Icc.mp he).1
      unfold G K
      split
      · rw [←mul_assoc,←Complex.ofReal_mul,div_mul_eq_mul_div,←Real.rpow_add (by positivity),
          show (3:ℝ)/4+1/4=1 by norm_num,Real.rpow_one]
      · simp
    change (∑ m ∈ M, ‖∑ e ∈ B.filter (fun e => e ∣ m),
      (((e:ℝ)/(e.totient:ℝ)^2:ℝ):ℂ)*b e m‖^4) ≤ _
    simp_rw [coef]
    have pos (e) : 0 ≤ K e := by unfold K;positivity
    have tot : 0 ≤ ∑ e ∈ B, K e := sum_nonneg fun i _ => pos i
    apply (WeightedPeeling.complex B M K G (fun e _ => pos e)).trans
    have go := sum_le_sum (s:=B) (fun e he => mul_le_mul_of_nonneg_left (price e he) (pos e))
    rw [←sum_mul] at go
    apply (mul_le_mul_of_nonneg_left go (pow_nonneg tot 3)).trans
    rw [←mul_assoc,←pow_succ,mul_assoc (C^4)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ tot (cap Q q) _) (by positivity)
  intro I S R M E F H c U V sub ph pc pu pv decomp lower l4 l2
  have p := mul_pos pc ph
  have res := WeightedPeeling.restrict sub E pu l4
  refine ⟨?_,res,?_⟩
  · let a := 16/(c*H)^4
    let b := 4/(c*H)^2
    have pa : 0 ≤ a := by unfold a;positivity
    have pb : 0 ≤ b := by unfold b;positivity
    let T := I.filter (fun i => R i ≤ 0)
    have point (i) (hi : i ∈ T) : 1 ≤ a*E i^4 + b*F i^2 := by
      obtain ⟨m,s⟩ := mem_filter.mp hi
      rcases le_or_gt (c*H/2) (-E i) with x|x
      · apply le_add_of_le_of_nonneg _ (by positivity)
        unfold a
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        linarith only [pow_le_pow_left₀ (by positivity) x 4]
      · have u : c*H/2 ≤ -F i := by linarith [lower i m,decomp i m]
        apply le_add_of_nonneg_of_le (by positivity)
        unfold b
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        linarith only [pow_le_pow_left₀ (by positivity) u 2]
    have x := sum_le_sum point
    rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←mul_sum,←mul_sum] at x
    exact x.trans (add_le_add (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)).trans l4) pa)
      (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)).trans l2) pb))
  intro small
  by_contra! none
  have x := sum_nonpos none
  rw [sum_congr rfl (fun i hi => decomp i (sub hi)),sum_add_distrib,sum_add_distrib] at x
  linarith only [small,x,(abs_le.mp res).1,neg_abs_le (∑ i ∈ S, F i)]
