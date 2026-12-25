import Mathlib

open Finset
private lemma embedSum {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) (i : α → β) (r : β → α)
    (H : ∀ x ∈ s, i x ∈ t ∧ r (i x) = x ∧ f x = g (i x))
    (N : ∀ y ∈ t, 0 ≤ g y) : s.sum f ≤ t.sum g := by
  have sub : s.image i ⊆ t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (H x hx).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun y hy _ => N y hy))
  rw [sum_image (show Set.InjOn i ↑s from fun x hx y hy e =>
    (H x hx).2.1.symm.trans ((congrArg r e).trans (H y hy).2.1))]
  exact le_of_eq (sum_congr rfl fun x hx => (H x hx).2.2)

set_option maxHeartbeats 800000 in

theorem Conjectures.Goldbach.RoughEvenPredCoprimePrincipalCorrection : (by
  classical
  exact
    (∀ Q : ℕ, 1 ≤ Q →
      (∑ h ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (Nat.totient h : ℝ)) ≤
        ∏ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (1 + (1 : ℝ) / ((p : ℝ) - 1))) ∧
    (∀ Q u : ℕ, 1 ≤ Q → 1 ≤ u →
      (∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Squarefree d ∧ 1 < Nat.gcd d u),
          (1 : ℝ) / (Nat.totient d : ℝ)) ≤
        (∑ p ∈ u.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) *
          (∑ h ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (Nat.totient h : ℝ))) ∧
    (∀ (u : ℕ) (L : ℝ), 1 ≤ u → 2 ≤ L → (∀ p ∈ u.primeFactors, L ^ (20 : ℕ) ≤ (p : ℝ)) →
      (u.primeFactors.card : ℝ) ≤ Real.log (u : ℝ) / (20 * Real.log L) ∧
      (∑ p ∈ u.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) ≤
        (2 / L ^ (20 : ℕ)) * (u.primeFactors.card : ℝ)) ∧
    (∀ (m : ℕ) (e : Fin m → ℕ),
      let a : (Fin m → ℕ) → ℚ := fun f => 1 / (∏ i : Fin m, (Nat.factorial (f i) : ℚ))
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => 1 ≤ e i), a (Function.update e i (e i - 1))) =
        ((∑ i : Fin m, e i : ℕ) : ℚ) * a e)) := by
  classical
  have pos (p : ℕ) (hp : p.Prime) : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  refine ⟨?_,?_,?_,?_⟩
  · intro Q _
    let P := (Icc 1 Q).filter Nat.Prime
    let w := fun p : ℕ => (1:ℝ)/((p:ℝ)-1)
    have E (S : Finset ℕ) : (∏ p ∈ S, (1+w p)) = ∑ T ∈ S.powerset, ∏ p ∈ T, w p := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S hp ih =>
        rw [prod_insert hp, sum_powerset_insert hp, ih, add_mul, one_mul, mul_sum]
        apply congrArg (_ + ·)
        exact sum_congr rfl fun T ht => (prod_insert (show p ∉ T from fun h => hp (mem_powerset.mp ht h))).symm
    rw [E P]
    apply embedSum _ _ _ _ Nat.primeFactors (fun T => ∏ p ∈ T, p)
    · intro n hn
      obtain ⟨hn,hs⟩ := mem_filter.mp hn
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      have eq : (∏ p ∈ n.primeFactors, p) = n := Nat.prod_primeFactors_of_squarefree hs
      refine ⟨mem_powerset.mpr ?_,eq,?_⟩
      · intro p hp
        obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,(Nat.le_of_dvd lo d).trans hi⟩,pr⟩
      · have h := Nat.totient_mul_prod_primeFactors n
        rw [eq] at h
        have phi : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
          apply mul_right_cancel₀ (show n ≠ 0 by omega)
          simpa only [mul_comm] using h
        rw [phi,Nat.cast_prod]
        unfold w
        rw [prod_div_distrib,prod_const_one]
        congr 1
        exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.pos,Nat.cast_one]
    · intro T ht
      exact prod_nonneg fun p hp => (one_div_pos.mpr (pos p (mem_filter.mp (mem_powerset.mp ht hp)).2)).le
  · intro Q u _ hu
    rw [sum_mul_sum, ← sum_product' ]
    let p := fun d : ℕ => (Nat.gcd d u).minFac
    apply embedSum _ _ _ _ (fun d => (p d,d / p d)) (fun z => z.1*z.2)
    · intro d hd
      obtain ⟨hd,hs,hg⟩ := mem_filter.mp hd
      obtain ⟨lo,hi⟩ := mem_Icc.mp hd
      have pr : (p d).Prime := Nat.minFac_prime (by omega)
      have dv : p d ∣ Nat.gcd d u := Nat.minFac_dvd _
      have dd := dv.trans (Nat.gcd_dvd_left d u)
      have eq := Nat.mul_div_cancel' dd
      have hh : 0 < d / p d := Nat.div_pos (Nat.le_of_dvd lo dd) pr.pos
      refine ⟨mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv.trans (Nat.gcd_dvd_right d u),by omega⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hh,(Nat.div_le_self _ _).trans hi⟩,hs.squarefree_of_dvd (Nat.div_dvd_of_dvd dd)⟩⟩,eq,?_⟩
      have cp : Nat.Coprime (p d) (d / p d) := by
        apply pr.coprime_iff_not_dvd.mpr
        intro h
        have sqd : p d * p d ∣ d := (Nat.mul_dvd_mul_left (p d) h).trans (dvd_of_eq eq)
        exact pr.ne_one (Nat.isUnit_iff.mp (hs (p d) sqd))
      have e := Nat.totient_mul cp
      rw [eq,Nat.totient_prime pr] at e
      dsimp only
      rw [e,Nat.cast_mul,Nat.cast_sub pr.pos,Nat.cast_one,one_div_mul_one_div]
    · intro z hz
      have := pos z.1 (Nat.mem_primeFactors.mp (mem_product.mp hz).1).1
      positivity
  · intro u L hu hL h
    have l : 1 < L := by linarith
    have t : 0 < L^20 := by positivity
    constructor
    · have he : (∏ p ∈ u.primeFactors, (p : ℝ)) ≤ u := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u)
      have b := Real.log_le_log (prod_pos fun p hp => t.trans_le (h p hp)) he
      rw [Real.log_prod (fun p hp => (t.trans_le (h p hp)).ne')] at b
      apply (le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos l))).mpr
      refine le_trans ?_ b
      have c := sum_le_sum (s := u.primeFactors) (fun p hp => Real.log_le_log t (h p hp))
      simpa [Real.log_pow] using c
    · have c : (∑ p ∈ u.primeFactors, (1:ℝ)/((p:ℝ)-1)) ≤ ∑ _p ∈ u.primeFactors, 2/L^20 := by
        apply sum_le_sum
        intro p hp
        have pr := (Nat.mem_primeFactors.mp hp).1
        have pp : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
        exact (div_le_div_iff₀ (pos p pr) t).mpr (by linarith [h p hp])
      simpa [mul_comm] using c
  · intro m e a
    rw [Nat.cast_sum,sum_mul,sum_filter]
    apply sum_congr rfl
    intro i hi
    split
    next h =>
      have ep : (0:ℚ) < e i := by exact_mod_cast h
      have fac : (e i).factorial = e i * (e i - 1).factorial := by
        simpa [Nat.sub_add_cancel h] using Nat.factorial_succ (e i - 1)
      unfold a
      rw [← mul_prod_erase univ _ hi,← mul_prod_erase univ (fun j => ((e j).factorial:ℚ)) hi,
        Function.update_self,fac,Nat.cast_mul]
      have er : (∏ j ∈ univ.erase i, ((Function.update e i (e i-1) j).factorial:ℚ)) =
          ∏ j ∈ univ.erase i, ((e j).factorial:ℚ) := by
        exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [er,mul_assoc,one_div,one_div,mul_inv_rev (↑(e i) : ℚ),mul_left_comm (↑(e i) : ℚ),mul_inv_cancel₀ ep.ne',mul_one]
    next h => simp [show e i = 0 by omega]
