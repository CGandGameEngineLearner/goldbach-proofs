import Mathlib

set_option maxHeartbeats 1300000 in
theorem Conjectures.CenterManuscripts.MazurFormalKernelTorsion : (by
  classical
  exact ∀ (p : ℕ) [Fact (Nat.Prime p)], 2 < p → let A := PadicInt p; ∀ (G : Type) [AddCommGroup G] (d : ℕ), let V := Fin d → A; ∀ (z : G → V) (B : V →ₗ[A] V →ₗ[A] V), Function.Injective z → z 0 = 0 → (∀ x i, (p:A) ∣ z x i) → (∀ (k : ℕ), 0 < k → ∀ x y, (∀ i, (p:A)^k ∣ z x i) → (∀ i, (p:A)^k ∣ z y i) → ∀ i, (p:A)^(3*k) ∣ z (x+y) i - z x i - z y i - B (z x) (z y) i) → ∀ (x : G) (m : ℕ), 0 < m → m • x = 0 → x = 0) := by
  intro p hp hp2 A G _ d V z B hinj h0 h1 hstep
  have divB (k j : ℕ) (x y : V) (hx : ∀ i, (p:A)^k ∣ x i) (hy : ∀ i, (p:A)^j ∣ y i)
      (i : Fin d) : (p:A)^(k+j) ∣ B x y i := by
    choose u hu using hx
    choose v hv using hy
    have ex : x = (p:A)^k • u := funext hu
    have ey : y = (p:A)^j • v := funext hv
    rw [ex,ey,B.map_smul,LinearMap.smul_apply,map_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_add]
    exact dvd_mul_right _ _
  have primeCase (q : ℕ) (hq : q.Prime) (x : G) (hx : q • x = 0) : x = 0 := by
    have lift (k : ℕ) (hk : 0 < k) (h : ∀ i, (p:A)^k ∣ z x i) :
        ∀ i, (p:A)^(k+1) ∣ z x i := by
      have db (i) : (p:A)^(2*k) ∣ B (z x) (z x) i := by
        rw [two_mul]; exact divB _ _ _ _ h h i
      have expansion (n : ℕ) :
          (∀ i, (p:A)^k ∣ z (n • x) i) ∧
          (∀ i, (p:A)^(3*k) ∣ z (n • x) i - (n:A)*z x i -
            (n.choose 2:A)*B (z x) (z x) i) := by
        induction n with
        | zero => simp [h0,V]
        | succ n ih =>
          have approx (i : Fin d) : (p:A)^(2*k) ∣ z (n • x) i - (n:A)*z x i := by
            simpa only [sub_add_cancel] using dvd_add
              ((pow_dvd_pow (p:A) (by omega : 2*k ≤ 3*k)).trans (ih.2 i))
              (dvd_mul_of_dvd_right (db i) (n.choose 2:A))
          have e (i : Fin d) := divB (2*k) k (z (n • x) - (n:A) • z x) (z x) approx h i
          have out (i) : (p:A)^(3*k) ∣ z ((n+1) • x) i - ((n+1:ℕ):A)*z x i -
                ((n+1).choose 2:A)*B (z x) (z x) i := by
            have be := e i
            rw [show 2*k+k=3*k by omega,map_sub,LinearMap.sub_apply,Pi.sub_apply,
              map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul] at be
            have he := dvd_add (dvd_add (hstep k hk (n • x) x ih.1 h i) (ih.2 i)) be
            rw [succ_nsmul, Nat.choose_succ_succ, Nat.choose_one_right]
            push_cast
            convert he using 1
            ring
          refine ⟨?_,out⟩
          intro i
          have h₁ := (pow_dvd_pow (p:A) (by omega : k ≤ 3*k)).trans (out i)
          have h₂ := dvd_mul_of_dvd_right ((pow_dvd_pow (p:A) (by omega : k ≤ 2*k)).trans (db i))
            ((n+1).choose 2:A)
          simpa only [sub_add_cancel] using dvd_add (dvd_add h₁ h₂)
            (dvd_mul_of_dvd_right (h i) ((n+1:ℕ):A))
      intro i
      have e := (expansion q).2 i
      rw [hx,h0,Pi.zero_apply,zero_sub] at e
      by_cases he : p = q
      · subst q
        have hc : (p:A) ∣ (p.choose 2:A) := by
          obtain ⟨n,hn⟩ := hq.dvd_choose_self (by decide) hp2
          exact ⟨n,by rw [hn,Nat.cast_mul]⟩
        have ha := (pow_dvd_pow (p:A) (by omega : k+2 ≤ 3*k)).trans e
        have hb : (p:A)^(k+2) ∣ (p.choose 2:A)*B (z x) (z x) i := by
          apply (pow_dvd_pow (p:A) (by omega : k+2 ≤ 1+2*k)).trans
          rw [pow_add,pow_one]
          exact mul_dvd_mul hc (db i)
        have hneg := dvd_add ha hb
        rw [sub_add_cancel, dvd_neg,pow_succ',mul_dvd_mul_iff_left
          (show (p:A) ≠ 0 by exact_mod_cast hq.ne_zero)] at hneg
        exact hneg
      · have ha := (pow_dvd_pow (p:A) (by omega : k+1 ≤ 3*k)).trans e
        have hb := dvd_mul_of_dvd_right ((pow_dvd_pow (p:A)
          (by omega : k+1 ≤ 2*k)).trans (db i)) (q.choose 2:A)
        have hneg := dvd_add ha hb
        rw [sub_add_cancel,dvd_neg] at hneg
        have cop : IsCoprime (p:A) (q:A) := by
          have hcp := (Nat.coprime_primes hp.out hq).mpr he
          simpa only [map_natCast] using IsCoprime.map (Nat.Coprime.isCoprime hcp) (Int.castRingHom A)
        exact cop.pow_left.dvd_of_dvd_mul_left hneg
    have all (k : ℕ) : ∀ i, (p:A)^k ∣ z x i := by
      induction k with
      | zero => simp
      | succ k ih =>
        by_cases hk : k = 0
        · subst k; simpa using h1 x
        · exact lift k (by omega) ih
    apply hinj
    rw [h0]
    funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [Pi.zero_apply,map_zero,← RingHom.mem_ker,PadicInt.ker_toZModPow]
    exact Ideal.mem_span_singleton.mpr (all n i)
  intro x m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hx
    by_cases h : m = 1
    · simpa [h] using hx
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd h
    have hn : 0 < m/q := Nat.div_pos (Nat.le_of_dvd hm dq) hq.pos
    apply ih (m/q) (Nat.div_lt_self hm hq.one_lt) hn
    apply primeCase q hq
    rw [← mul_smul,Nat.mul_div_cancel' dq,hx]
