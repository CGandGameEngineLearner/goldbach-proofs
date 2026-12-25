import Mathlib
theorem Conjectures.Goldbach.RoughEvenPredInvariantCoreAndCrtCharacter : (by
  classical
  exact
    (∀ m mp h hp z zk rho xi1 xi2 xi3 : ℝ,
      0 < m → 0 < mp → 0 < h → 0 < hp → z = mp * h → zk = m * hp →
      (z : ℂ) ^ (Complex.I * ((rho + xi3 : ℝ) : ℂ)) *
        (zk : ℂ) ^ (-Complex.I * (rho : ℂ)) *
        (mp : ℂ) ^ (Complex.I * ((xi2 - rho : ℝ) : ℂ)) *
        (m : ℂ) ^ (Complex.I * ((xi1 + rho : ℝ) : ℂ)) =
      (h : ℂ) ^ (Complex.I * (rho : ℂ)) *
        (hp : ℂ) ^ (-Complex.I * (rho : ℂ)) *
        (z : ℂ) ^ (Complex.I * (xi3 : ℂ)) *
        (mp : ℂ) ^ (Complex.I * (xi2 : ℂ)) *
        (m : ℂ) ^ (Complex.I * (xi1 : ℂ))) ∧
    (∀ (Z z : ℝ) (ψ : ℝ → ℝ), 0 < z → 0 < Z → ψ (z / Z) = (Z / z) * ((z / Z) * ψ (z / Z))) ∧
    ((∀ f h : ℕ, 1 ≤ f → 1 ≤ h → Nat.Coprime f h → Nat.totient (f * h) = Nat.totient f * Nat.totient h) ∧
      (∀ p r h : ℕ,
        (if Nat.Coprime (p * r) h then (1 : ℂ) else 0) =
          (if Nat.Coprime p h then (1 : ℂ) else 0) * (if Nat.Coprime r h then (1 : ℂ) else 0))) ∧
    (∀ W m h : ℕ, 1 ≤ m → 1 ≤ h → (∀ p : ℕ, Nat.Prime p → p ∣ m → W < p) →
      (∀ p : ℕ, Nat.Prime p → p ≤ W → padicValNat p (m * h) = padicValNat p h) ∧
      (∏ p ∈ (Finset.Icc 2 W).filter Nat.Prime, p ^ (padicValNat p (m * h))) =
        (∏ p ∈ (Finset.Icc 2 W).filter Nat.Prime, p ^ (padicValNat p h)))) := by
  classical
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  · intro m mp h hp z zk rho xi1 xi2 xi3 hm hmp hh hhp hz hzk
    have hz0 : 0 < z := by rw [hz];positivity
    have hzk0 : 0 < zk := by rw [hzk];positivity
    have nm : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
    have nmp : (mp:ℂ)≠0 := by exact_mod_cast hmp.ne'
    have nh : (h:ℂ)≠0 := by exact_mod_cast hh.ne'
    have nhp : (hp:ℂ)≠0 := by exact_mod_cast hhp.ne'
    have nz : (z:ℂ)≠0 := by exact_mod_cast hz0.ne'
    have nzk : (zk:ℂ)≠0 := by exact_mod_cast hzk0.ne'
    have HZ : Complex.log (z:ℂ)=Complex.log (mp:ℂ)+Complex.log (h:ℂ) := by
      rw [hz,Complex.ofReal_mul,Complex.log_ofReal_mul hmp nh,Complex.ofReal_log hmp.le]
    have HK : Complex.log (zk:ℂ)=Complex.log (m:ℂ)+Complex.log (hp:ℂ) := by
      rw [hzk,Complex.ofReal_mul,Complex.log_ofReal_mul hm nhp,Complex.ofReal_log hm.le]
    simp only [Complex.cpow_def_of_ne_zero nm,Complex.cpow_def_of_ne_zero nmp,Complex.cpow_def_of_ne_zero nh,
      Complex.cpow_def_of_ne_zero nhp,Complex.cpow_def_of_ne_zero nz,Complex.cpow_def_of_ne_zero nzk,←Complex.exp_add]
    rw [HZ,HK]
    congr 1
    push_cast
    ring
  · intro Z z ψ hz hZ
    field_simp
  · intro f h _ _ H
    exact Nat.totient_mul H
  · intro p r h
    by_cases H : p.Coprime h
    · by_cases K : r.Coprime h
      · have T : (p*r).Coprime h := Nat.coprime_mul_iff_left.mpr ⟨H,K⟩
        simp only [ite_eq_left T,ite_eq_left H,ite_eq_left K,mul_one]
      · have T : ¬ (p*r).Coprime h := fun T=>K (Nat.coprime_mul_iff_left.mp T).2
        simp only [ite_eq_right T,ite_eq_left H,ite_eq_right K,mul_zero]
    · have T : ¬ (p*r).Coprime h := fun T=>H (Nat.coprime_mul_iff_left.mp T).1
      simp only [ite_eq_right T,ite_eq_right H,zero_mul]
  · intro W m h hm hh hrough
    have step (p:ℕ) (hp:p.Prime) (hpW:p ≤ W) : padicValNat p (m*h)=padicValNat p h := by
      let : Fact p.Prime := ⟨hp⟩
      have hn : ¬ p ∣ m := fun hd=> (not_lt_of_ge hpW) (hrough p hp hd)
      simp only [padicValNat,Nat.fst_maxPowDvdDiv]
      rw [Nat.multiplicity_mul (show m≠0 by omega) (show h≠0 by omega),(show multiplicity p m=0 by rw [Nat.multiplicity_eq_factorization hp,Nat.factorization_eq_zero_of_not_dvd hn]),zero_add]
    refine ⟨step,?_⟩
    apply Finset.prod_congr rfl
    intro p hp
    rw [step p (Finset.mem_filter.mp hp).2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2]
