import Mathlib
open Finset ArithmeticFunction
private theorem rough_triangle_le (a : ℕ) : (a+1)*(a+2)/2 ≤ 3^a := by
  have H (a : ℕ) : (a+1)*(a+2) ≤ 2*3^a := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [pow_succ]
      calc
        _ ≤ (a+2)*(3*(a+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3*((a+1)*(a+2)) := by ring
        _ ≤ 3*(2*3^a) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  have hh := H a
  omega
private theorem rough_pair_count (m : ℕ) (hm : m ≠ 0) :
    (((m.divisors) ×ˢ (m.divisors)).filter (fun t => t.1*t.2 ∣ m)).card =
      ∑ d ∈ m.divisors, d.divisors.card := by
  classical
  rw [← card_sigma]
  apply card_nbij (fun t : ℕ×ℕ => (⟨t.1*t.2,t.1⟩ : Sigma fun _ : ℕ => ℕ))
  · intro t ht
    have htd := (mem_filter.mp ht).2
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨htd,hm⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,ne_zero_of_dvd_ne_zero hm htd⟩⟩
  · intro a ha b hb h
    have hs : a.1=b.1 := by exact Sigma.ext_iff.mp h |>.2 |> eq_of_heq
    have ht : a.1*a.2=b.1*b.2 := congrArg Sigma.fst h
    have ha0 : a.1 ≠ 0 := ne_zero_of_dvd_ne_zero hm (Nat.dvd_of_mem_divisors (mem_product.mp (mem_filter.mp ha).1).1)
    exact Prod.ext hs (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) (by rwa [← hs] at ht))
  · intro d hd
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hd
    have hd' := Nat.dvd_of_mem_divisors h₁
    have hx := Nat.dvd_of_mem_divisors h₂
    have hu := Nat.mul_div_cancel' hx
    have h₃ : d.2 ∣ m := hx.trans hd'
    have h₄ : d.1/d.2 ∣ m := by
      apply dvd_trans _ hd'
      refine ⟨d.2,?_⟩
      rw [mul_comm,hu]
    refine ⟨(d.2,d.1/d.2),mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₃,hm⟩,Nat.mem_divisors.mpr ⟨h₄,hm⟩⟩,by rw [hu];exact hd'⟩,?_⟩
    exact Sigma.ext hu (by rfl)

private theorem rough_factor_count (W n : ℕ) (hn : 1 ≤ n) :
    (by
      classical
      exact let cnt : ℕ := (((Nat.divisors n) ×ˢ (Nat.divisors n)).filter
          (fun t : ℕ × ℕ => t.1 * t.2 ∣ n ∧
            (∀ p : ℕ, Nat.Prime p → p ≤ W → ¬ p ∣ t.1 ∧ ¬ p ∣ t.2))).card
    cnt = ∏ p ∈ n.primeFactors.filter (fun p => W < p),
          ((padicValNat p n + 1) * (padicValNat p n + 2) / 2) ∧
        cnt ≤ 3 ^ (∑ p ∈ n.primeFactors.filter (fun p => W < p), padicValNat p n)) := by
  classical
  dsimp only
  let P := n.primeFactors.filter (fun p => W < p)
  let f := n.factorization.filter (fun p => W < p)
  let m := f.prod (fun p a => p^a)
  have hn0 : n ≠ 0 := by omega
  have hfP : f.support=P := by simp [f,P]
  have hfact : m.factorization = f := Nat.factorization_prod_pow_eq_self (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (hfP ▸ hp)).1)
  have hm0 : m ≠ 0 := by
    unfold m Finsupp.prod
    apply prod_ne_zero_iff.mpr
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp (hfP ▸ hp)).1).ne_zero
  have hfn : f ≤ n.factorization := by
    intro p
    by_cases H : W < p <;> simp [f,H]
  have hmn : m ∣ n := (Nat.factorization_le_iff_dvd hm0 hn0).mp (hfact ▸ hfn)
  have hfilter : (((n.divisors) ×ˢ (n.divisors)).filter (fun t => t.1*t.2 ∣ n ∧
        (∀ p : ℕ, Nat.Prime p → p ≤ W → ¬ p ∣ t.1 ∧ ¬ p ∣ t.2))) =
      (((m.divisors) ×ˢ (m.divisors)).filter (fun t => t.1*t.2 ∣ m)) := by
    ext t
    simp only [mem_filter,mem_product,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨h1,_⟩,⟨h2,_⟩⟩,hprod,hrough⟩
      have h0 : t.1*t.2 ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hprod
      have hdvd : t.1*t.2 ∣ m := (Nat.factorization_le_iff_dvd h0 hm0).mp (by
        rw [hfact]
        intro p
        by_cases hp : W < p
        · simpa [f,Finsupp.filter_apply,hp] using ((Nat.factorization_le_iff_dvd h0 hn0).mpr hprod) p
        · have hzero : (t.1*t.2).factorization p = 0 := by
            rw [Nat.factorization_eq_zero_iff]
            by_cases hpr : Nat.Prime p
            · exact Or.inr (Or.inl (fun hd => (hpr.dvd_mul.mp hd).elim (hrough p hpr (by omega)).1 (hrough p hpr (by omega)).2))
            · exact Or.inl hpr
          simp [hzero])
      exact ⟨⟨⟨(dvd_mul_right _ _).trans hdvd,hm0⟩,⟨(dvd_mul_left _ _).trans hdvd,hm0⟩⟩,hdvd⟩
    · rintro ⟨⟨⟨h1,_⟩,⟨h2,_⟩⟩,hprod⟩
      refine ⟨⟨⟨h1.trans hmn,hn0⟩,⟨h2.trans hmn,hn0⟩⟩,hprod.trans hmn,?_⟩
      intro p hp hW
      have H : m.factorization p = 0 := by rw [hfact]; simp [f,show ¬W<p by omega]
      have hnd : ¬p∣m := by
        have h := (Nat.factorization_eq_zero_iff m p).mp H
        tauto
      exact ⟨fun h => hnd (h.trans h1),fun h => hnd (h.trans h2)⟩
  rw [hfilter,rough_pair_count m hm0]
  let F := ArithmeticFunction.zeta * ArithmeticFunction.sigma 0
  have hF : F.IsMultiplicative := isMultiplicative_zeta.mul isMultiplicative_sigma
  have hsum : (∑ d ∈ m.divisors,d.divisors.card) = F m := by
    unfold F; rw [zeta_mul_apply]
    simp [sigma_zero_apply]
  have hpow (p k : ℕ) (hp : p.Prime) : F (p^k) = (k+1)*(k+2)/2 := by
    unfold F
    rw [zeta_mul_apply,Nat.divisors_prime_pow hp,sum_map]
    simp only [Function.Embedding.coeFn_mk,sigma_zero_apply_prime_pow hp]
    simp_rw [← Nat.add_comm 1]
    rw [sum_add_distrib,sum_range_id]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    have hE : (k+1)*(k+2) = (k+1)*k+2*(k+1) := by ring
    rw [Nat.add_comm 1 k,Nat.add_sub_cancel,show 1+(k+1)=k+2 by omega,hE]
    change (k+1)+(k+1)*k/2 = ((k+1)*k+2*(k+1))/2
    omega
  rw [hsum]
  have hFprod := hF.multiplicative_factorization F hm0
  rw [hfact] at hFprod
  unfold Finsupp.prod at hFprod
  rw [hfP] at hFprod
  have he : F m = ∏ p ∈ P, (padicValNat p n+1)*(padicValNat p n+2)/2 := by
    rw [hFprod]
    apply prod_congr rfl
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    change F (p^(f p)) = _
    rw [hpow _ _ hpr]
    have H : f p = padicValNat p n := by
      simp [f,(mem_filter.mp hp).2,Nat.factorization_def n hpr,padicValNat,Nat.fst_maxPowDvdDiv]
    rw [H]
  refine ⟨he,?_⟩
  rw [he,← prod_pow_eq_pow_sum]
  exact prod_le_prod fun p hp => rough_triangle_le _

theorem Conjectures.Goldbach.RoughEvenPredRoughFactorAndTotientRatio : (by
  classical
  exact
    ((∀ (K M : ℕ) (P : Fin K → Finset ℕ),
        (∀ i, (P i).Nonempty) → (∀ i, ∀ p ∈ P i, Nat.Prime p) →
        (∏ i : Fin K,
          (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ (-(M : ℤ)) *
            (∑ f : Fin M → {p // p ∈ P i}, ∏ r : Fin M, (1 : ℝ) / ((f r).val : ℝ))) = 1) ∧
      (∀ W n : ℕ, 1 ≤ n →
        let cnt : ℕ := (((Nat.divisors n) ×ˢ (Nat.divisors n)).filter
          (fun t => t.1 * t.2 ∣ n ∧
            (∀ p : ℕ, Nat.Prime p → p ≤ W → ¬ p ∣ t.1 ∧ ¬ p ∣ t.2))).card
        cnt = ∏ p ∈ n.primeFactors.filter (fun p => W < p),
          ((padicValNat p n + 1) * (padicValNat p n + 2) / 2) ∧
        cnt ≤ 3 ^ (∑ p ∈ n.primeFactors.filter (fun p => W < p), padicValNat p n))) ∧
    ((∀ h k : ℕ, 1 ≤ h → 1 ≤ k → Nat.totient h * Nat.totient k ≤ Nat.totient (h * k)) ∧
      (∀ h : ℕ, 1 ≤ h → Squarefree h →
        (1 : ℝ) / (Nat.totient h : ℝ) =
          (1 / (h : ℝ)) * ∏ p ∈ h.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)))) ∧
    (∀ C x : ℕ, 1 ≤ C → 1 ≤ x →
      ((∑ v ∈ Finset.Icc 1 (C * x), (C * x) / v : ℕ) : ℝ) ≤
        ((C * x : ℕ) : ℝ) *
          ∑ v ∈ Finset.Icc 1 (C * x), ∑ r ∈ Finset.Icc 1 ((C * x) / v),
            (1 : ℝ) / ((v * r : ℕ) : ℝ)) ∧
    ((∀ F f : ℕ, 1 ≤ F → F < f → f ≤ 2 * F →
        (1 : ℝ) / (Nat.totient f : ℝ) < (1 / (F : ℝ)) * ((f : ℝ) / (Nat.totient f : ℝ))) ∧
      (∀ (F : ℕ) (A : ℕ → ℝ), 1 ≤ F → (∀ f, 0 ≤ A f) →
        (∑ f ∈ Finset.Ioc F (2 * F), A f / (Nat.totient f : ℝ)) ≤
          (1 / (F : ℝ)) * ∑ f ∈ Finset.Ioc F (2 * F), ((f : ℝ) / (Nat.totient f : ℝ)) * A f))) := by
  classical
  refine ⟨⟨?_,rough_factor_count⟩,⟨?_,?_⟩,?_,⟨?_,?_⟩⟩
  · intro K M P hP hpr
    apply prod_eq_one
    intro i _
    have hpos : 0 < ∑ p ∈ P i, (1:ℝ)/(p:ℝ) := by
      apply sum_pos (fun p hp => by have := (hpr i p hp).pos; positivity) (hP i)
    have hsum : (∑ f : Fin M → {p // p ∈ P i}, ∏ r : Fin M, (1:ℝ)/(f r).val) =
        (∑ p ∈ P i, (1:ℝ)/(p:ℝ))^M := by
      have H := Fintype.prod_sum (fun (_ : Fin M) (p : {p // p ∈ P i}) => (1:ℝ)/(p.val:ℝ))
      rw [← H]
      simp
      congr 1
      exact Finset.sum_attach (P i) (fun p : ℕ => (p:ℝ)⁻¹)
    rw [hsum,zpow_neg,zpow_natCast,inv_mul_cancel₀ (pow_ne_zero _ hpos.ne')]
  · intro h k hh hk
    have H := Nat.totient_gcd_mul_totient_mul h k
    have hL : (Nat.gcd h k).totient ≤ Nat.gcd h k := Nat.totient_le _
    have hhg : 0 < Nat.gcd h k := Nat.gcd_pos_of_pos_left _ (by omega)
    have HM := Nat.mul_le_mul_right ((h*k).totient) hL
    rw [H] at HM
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_comm,mul_left_comm,mul_assoc] using HM) hhg
  · intro h hh hsq
    have h0 : h ≠ 0 := by omega
    have hP := Nat.totient_mul_prod_primeFactors h
    rw [Nat.prod_primeFactors_of_squarefree hsq] at hP
    have hEq : h.totient = ∏ p ∈ h.primeFactors, (p-1) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0)
      exact hP.trans (Nat.mul_comm _ _)
    have h1 : (h:ℝ) ≠ 0 := by exact_mod_cast h0
    have hF : (h.totient:ℝ) = ∏ p ∈ h.primeFactors, ((p:ℝ)-1) := by
      rw [hEq,Nat.cast_prod]
      exact prod_congr rfl (fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le)
    have hR : (h:ℝ) = ∏ p ∈ h.primeFactors, (p:ℝ) := by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
    rw [hF,hR,one_div,one_div,← prod_inv_distrib,← prod_inv_distrib,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p:ℝ)-1 ≠ 0 by linarith,show (p:ℝ) ≠ 0 by linarith]; ring
  · intro C x hC hx
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    rw [mul_sum]
    have H : (((C*x)/v : ℕ):ℝ) = ∑ r ∈ Icc 1 ((C*x)/v), (1:ℝ) := by simp
    rw [H]
    apply sum_le_sum
    intro r hr
    have hv0 : 0 < v := by have := (mem_Icc.mp hv).1; omega
    have hr0 : 0 < r := by have := (mem_Icc.mp hr).1; omega
    have hvr : v*r ≤ C*x := by
      have hh := Nat.mul_le_mul_left v (mem_Icc.mp hr).2
      exact hh.trans (by simpa [mul_comm] using Nat.div_mul_le_self (C*x) v)
    have hreal : (v:ℝ)*(r:ℝ) ≤ (C:ℝ)*(x:ℝ) := by exact_mod_cast hvr
    rw [one_div, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using hreal)
  · intro F f hF hf h2
    have hF0 : (0:ℝ) < F := by exact_mod_cast (show 0<F by omega)
    have ht : (0:ℝ)<f.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<f by omega)
    have hff : (F:ℝ)<f := by exact_mod_cast hf
    field_simp
    linarith
  · intro F A hF hA
    rw [mul_sum]
    apply sum_le_sum
    intro f hf
    have hff := (mem_Ioc.mp hf).1
    have hF0 : (0:ℝ)<F := by exact_mod_cast (show 0<F by omega)
    have ht : (0:ℝ)<f.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<f by omega)
    have hff' : (F:ℝ)<f := by exact_mod_cast hff
    have h : (1:ℝ)/f.totient ≤ (1/(F:ℝ))*((f:ℝ)/f.totient) := by
      field_simp
      linarith
    have H := mul_le_mul_of_nonneg_left h (hA f)
    convert H using 1 <;> ring
