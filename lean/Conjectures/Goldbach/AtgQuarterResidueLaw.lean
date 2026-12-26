import Mathlib

open scoped BigOperators
open MeasureTheory intervalIntegral Finset

private noncomputable def aq_model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0

private noncomputable def aq_wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)

private theorem aq_cos_integral (k : ℤ) :
    (∫ t in (0:ℝ)..(1/4:ℝ), Real.cos (2*Real.pi*(2*(k:ℝ))*t)) =
      if k=0 then (1/4:ℝ) else 0 := by
  by_cases hk : k=0
  · simp [hk]
  · have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    have hc : 2*Real.pi*(2*(k:ℝ)) ≠ 0 := by exact mul_ne_zero (by positivity) (mul_ne_zero (by norm_num) hkn)
    rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
    simp only [mul_zero, Real.sin_zero, sub_zero, if_neg hk, smul_eq_mul]
    rw [show 2*Real.pi*(2*(k:ℝ))*(1/4)=(k:ℝ)*Real.pi by ring,Real.sin_int_mul_pi,mul_zero]

private theorem aq_one_pair (n x y : ℕ) (hn : Even n) (hx : Nat.Coprime x 30) (hy : Nat.Coprime y 30) :
    (∫ t in (0:ℝ)..(1/4:ℝ), Real.cos (2*Real.pi*((x:ℝ)+(y:ℝ)-(n:ℝ))*t)) =
      if x+y=n then (1/4:ℝ) else 0 := by
  have hxodd : x % 2=1 := by
    have h2 : Nat.Coprime x 2 := hx.coprime_dvd_right (by decide : 2∣30)
    obtain ⟨a,ha⟩ := Nat.coprime_two_right.mp h2
    omega
  have hyodd : y % 2=1 := by
    have h2 : Nat.Coprime y 2 := hy.coprime_dvd_right (by decide : 2∣30)
    obtain ⟨a,ha⟩ := Nat.coprime_two_right.mp h2
    omega
  obtain ⟨k,hk⟩ : ∃ k : ℤ, (x:ℤ)+(y:ℤ)-(n:ℤ)=2*k := by
    obtain ⟨a,ha⟩ := hn
    refine ⟨((x:ℤ)+(y:ℤ)-(n:ℤ))/2,by omega⟩
  have hr : (x:ℝ)+(y:ℝ)-(n:ℝ)=2*(k:ℝ) := by exact_mod_cast hk
  rw [hr,aq_cos_integral]
  have hif : k=0 ↔ x+y=n := by omega
  simp [hif]

private theorem aq_term_re (n x y : ℕ) (f : ℕ→ℝ) (t : ℝ) :
    (((f x:ℂ)*Complex.exp (2*Real.pi*Complex.I*x*t)) *
       ((f y:ℂ)*Complex.exp (2*Real.pi*Complex.I*y*t)) *
       Complex.exp (-2*Real.pi*Complex.I*n*t)).re =
      (f x * f y) * Real.cos (2*Real.pi*((x:ℝ)+(y:ℝ)-(n:ℝ))*t) := by
  have he : (2*(Real.pi:ℂ)*Complex.I*x*t) + (2*(Real.pi:ℂ)*Complex.I*y*t) +
      (-2*(Real.pi:ℂ)*Complex.I*n*t) =
      (((2*Real.pi*((x:ℝ)+(y:ℝ)-(n:ℝ))*t:ℝ):ℂ)*Complex.I) := by push_cast; ring
  rw [show ((f x:ℂ)*Complex.exp (2*Real.pi*Complex.I*x*t)) *
       ((f y:ℂ)*Complex.exp (2*Real.pi*Complex.I*y*t)) *
       Complex.exp (-2*Real.pi*Complex.I*n*t) =
      ((f x:ℂ)*(f y:ℂ))*(Complex.exp (2*Real.pi*Complex.I*x*t) *
        Complex.exp (2*Real.pi*Complex.I*y*t)*Complex.exp (-2*Real.pi*Complex.I*n*t)) by ring,
      ← Complex.exp_add, ← Complex.exp_add, he,← Complex.ofReal_mul,Complex.mul_re]
  simp [Complex.exp_re]

private theorem aq_integral_pair (n x y : ℕ) (hn : Even n) :
    (∫ t in (0:ℝ)..(1/4:ℝ), (aq_model x * aq_model y) *
      Real.cos (2*Real.pi*((x:ℝ)+(y:ℝ)-(n:ℝ))*t)) =
      if x.Coprime 30 ∧ y.Coprime 30 ∧ x+y=n then (225/64:ℝ) else 0 := by
  by_cases hx : x.Coprime 30 <;> by_cases hy : y.Coprime 30
  · rw [intervalIntegral.integral_const_mul,aq_one_pair n x y hn hx hy]
    by_cases hxy : x+y=n
    · rw [if_pos hxy, if_pos ⟨hx,hy,hxy⟩]
      simp only [aq_model,if_pos hx,if_pos hy]
      norm_num
    · rw [if_neg hxy, if_neg (by exact fun h => hxy h.2.2)]
      ring
  · simp [aq_model,hx,hy]
  · simp [aq_model,hx,hy]
  · simp [aq_model,hx,hy]

private theorem aq_full_count (n : ℕ) (hn : Even n) :
    (∫ t in (0:ℝ)..(1/4:ℝ),
      (aq_wave n aq_model t * aq_wave n aq_model t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re) =
      (225/64:ℝ)*((Finset.Icc 3 (n-3)).filter fun x => x.Coprime 30 ∧ (n-x).Coprime 30).card := by
  classical
  let R := Finset.Icc 3 (n-3)
  let G (x y : ℕ) (t : ℝ) := (aq_model x * aq_model y) *
      Real.cos (2*Real.pi*((x:ℝ)+(y:ℝ)-(n:ℝ))*t)
  have hp (t : ℝ) :
      (aq_wave n aq_model t * aq_wave n aq_model t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re =
      ∑ x ∈ R,∑ y ∈ R,G x y t := by
    unfold aq_wave
    simp only [Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [aq_term_re n y x aq_model t]
    unfold G
    rw [mul_comm (aq_model y) (aq_model x),add_comm (y:ℝ) (x:ℝ)]
  simp_rw [hp]
  have hg (x y : ℕ) : Continuous (G x y) := by unfold G; fun_prop
  have hsum (x : ℕ) : Continuous (fun t => ∑ y ∈ R,G x y t) :=
    continuous_finsetSum R (fun y hy => hg x y)
  rw [intervalIntegral.integral_finsetSum (fun x hx => (hsum x).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun y hy => (hg _ y).intervalIntegrable _ _)]
  simp_rw [G,aq_integral_pair _ _ _ hn]
  have hinner (x : ℕ) (hx : x∈R) :
      (∑ y ∈ R, if x.Coprime 30 ∧ y.Coprime 30 ∧ x+y=n then (225/64:ℝ) else 0) =
      if x.Coprime 30 ∧ (n-x).Coprime 30 then (225/64:ℝ) else 0 := by
    have hx' := Finset.mem_Icc.mp hx
    have hnx : n-x ∈ R := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    rw [← Finset.sum_erase_add _ _ hnx]
    have hz : (∑ y ∈ R.erase (n-x), if x.Coprime 30 ∧ y.Coprime 30 ∧ x+y=n then (225/64:ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hne := (Finset.mem_erase.mp hy).1
      have hxy : ¬ x+y=n := by omega
      simp [hxy]
    rw [hz,zero_add]
    have hxy : x+(n-x)=n := by omega
    simp [hxy]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_ite]
  simp [mul_comm,R]

open Finset

private def aq_K (n : ℕ) :=
  ((Finset.range 30).filter fun b => b.Coprime 30 ∧ (n % 30+30-b).Coprime 30).card

private def aq_P (n x : ℕ) : Prop := x.Coprime 30 ∧ (n % 30+30-x % 30).Coprime 30

private instance aq_P_decidable (n x : ℕ) : Decidable (aq_P n x) := by
  unfold aq_P; infer_instance

private def aq_C (n : ℕ) :=
  ((Finset.Icc 3 (n-3)).filter fun x => x.Coprime 30 ∧ (n-x).Coprime 30).card

private theorem aq_gcd_mod (x : ℕ) : x.Coprime 30 ↔ (x % 30).Coprime 30 := by
  unfold Nat.Coprime
  rw [show x.gcd 30 = (x % 30).gcd 30 by rw [Nat.gcd_comm x 30, Nat.gcd_rec]]

private theorem aqP_equiv (n x : ℕ) (hx : x ≤ n) :
    aq_P n x ↔ x.Coprime 30 ∧ (n-x).Coprime 30 := by
  unfold aq_P
  rw [aq_gcd_mod (n % 30+30-x % 30), aq_gcd_mod (n-x)]
  have hmod : ((n % 30 + 30 - x % 30) % 30) = (n-x) % 30 := by omega
  rw [hmod]

private theorem aqP_period (n q x : ℕ) : aq_P n (30*q+x) ↔ aq_P n x := by
  unfold aq_P
  rw [aq_gcd_mod (30*q+x), aq_gcd_mod x]
  simp

private theorem aqK_bounds (n : ℕ) (he : Even n) : 3 ≤ aq_K n ∧ aq_K n ≤ 8 := by
  unfold aq_K
  have hmod : n % 30 < 30 := Nat.mod_lt _ (by decide)
  have hp : n % 30 % 2 = 0 := by obtain ⟨k,hk⟩ := he; omega
  have hfin : ∀ r : Fin 30, r.val % 2 = 0 →
      3 ≤ ((Finset.range 30).filter fun b => b.Coprime 30 ∧ (r.val+30-b).Coprime 30).card ∧
      ((Finset.range 30).filter fun b => b.Coprime 30 ∧ (r.val+30-b).Coprime 30).card ≤ 8 := by
    decide
  exact hfin ⟨n % 30,hmod⟩ hp

private theorem aq_range_blocks (n q : ℕ) :
    ((Finset.range (30*q)).filter (aq_P n)).card = q * aq_K n := by
  have hk : ((Finset.range 30).filter (aq_P n)).card = aq_K n := by
    unfold aq_K
    congr 1
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 30*(q+1) = 30*q+30 by omega]
    rw [Finset.card_filter, Finset.sum_range_add]
    have hp : ∀ x : ℕ, (if aq_P n (30*q+x) then (1:ℕ) else 0) = if aq_P n x then 1 else 0 := by
      intro x
      simp only [aqP_period]
    simp_rw [hp, ← Finset.card_filter, ih,hk]
    rw [Nat.add_mul,one_mul]

private theorem aq_count_bounds (n : ℕ) (hn : 40003 ≤ n) (he : Even n) :
    3 ≤ aq_K n ∧ |(aq_C n : ℝ) - (aq_K n:ℝ)*(n:ℝ)/30| ≤ 20 := by
  classical
  have hk := aqK_bounds n he
  refine ⟨hk.1,?_⟩
  let q := n/30
  let m := n % 30
  let A := (Finset.range n).filter (aq_P n)
  let B := (Finset.Icc 3 (n-3)).filter (aq_P n)
  have hB : B.card = aq_C n := by
    unfold B aq_C
    congr 1
    ext x
    simp only [mem_filter, mem_Icc]
    by_cases hx : 3≤x ∧ x≤n-3
    · simp [hx, aqP_equiv n x (by omega)]
    · simp [hx]
  have hlow : q*aq_K n ≤ A.card := by
    rw [← aq_range_blocks n q]
    apply card_le_card
    intro x hx
    change x ∈ (Finset.range n).filter (aq_P n)
    simp only [mem_filter,mem_range] at hx ⊢
    exact ⟨by dsimp [q] at hx; omega,hx.2⟩
  have hup : A.card ≤ (q+1)*aq_K n := by
    rw [← aq_range_blocks n (q+1)]
    apply card_le_card
    intro x hx
    change x ∈ (Finset.range n).filter (aq_P n) at hx
    simp only [mem_filter,mem_range] at hx ⊢
    exact ⟨by dsimp [q]; omega,hx.2⟩
  have hBA : B ⊆ A := by
    intro x hx
    simp only [B,A,mem_filter,mem_Icc,mem_range] at hx ⊢
    exact ⟨by omega,hx.2⟩
  have hd : A \ B ⊆ (Finset.range n) \ Finset.Icc 3 (n-3) := by
    intro x hx
    simp only [mem_sdiff,A,B,mem_filter,mem_Icc,mem_range] at hx ⊢
    exact ⟨hx.1.1,fun hh => hx.2 ⟨hh,hx.1.2⟩⟩
  have hall : (Finset.Icc 3 (n-3)) ⊆ Finset.range n := by
    intro x hx
    simp only [mem_Icc,mem_range] at hx ⊢
    omega
  have hdiff := card_le_card hd
  rw [card_sdiff, card_sdiff, inter_eq_left.mpr hBA, inter_eq_left.mpr hall,card_range,Nat.card_Icc] at hdiff
  have hAB := card_le_card hBA
  have hBupper : B.card ≤ (q+1)*aq_K n := hAB.trans hup
  have hBlower : q*aq_K n ≤ B.card+5 := by omega
  have hq : (n:ℝ) = 30*(q:ℝ)+(m:ℝ) := by
    exact_mod_cast (show n = 30*q+m by dsimp [q,m]; omega)
  have hm : (m:ℝ) < 30 := by exact_mod_cast Nat.mod_lt n (by decide : 0<30)
  have hm0 : 0≤(m:ℝ) := by positivity
  have hK0 : 0≤(aq_K n:ℝ) := by positivity
  have hK8 : (aq_K n:ℝ)≤8 := by exact_mod_cast hk.2
  have hkfrac0 : 0≤ (aq_K n:ℝ)*(m:ℝ)/30 := by positivity
  have hkfrac8 : (aq_K n:ℝ)*(m:ℝ)/30 ≤ 8 := by
    nlinarith [mul_le_mul_of_nonneg_left hm.le hK0]
  have hl : (q:ℝ)*(aq_K n:ℝ) ≤ (B.card:ℝ)+5 := by exact_mod_cast hBlower
  have hu : (B.card:ℝ) ≤ ((q:ℝ)+1)*(aq_K n:ℝ) := by exact_mod_cast hBupper
  rw [← hB, hq, abs_le]
  constructor <;> linarith

theorem Conjectures.Goldbach.AtgQuarterResidueLaw : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let full (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  let K (n : ℕ) := ((Finset.range 30).filter fun b => b.Coprime 30 ∧ (n % 30+30-b).Coprime 30).card
  exact Ev fun n => 3 ≤ K n ∧ |full n model model - (225/64:ℝ) * (K n:ℝ) * n / 30| ≤ 100) := by
  classical
  refine ⟨40003, le_rfl, ?_⟩
  intro n hn he
  change 3 ≤ aq_K n ∧
    |(∫ t in (0:ℝ)..(1/4:ℝ), (aq_wave n aq_model t * aq_wave n aq_model t *
       Complex.exp (-2*Real.pi*Complex.I*n*t)).re) - (225/64:ℝ)*(aq_K n:ℝ)*n/30| ≤ 100
  have hcnt := aq_count_bounds n hn he
  refine ⟨hcnt.1,?_⟩
  rw [aq_full_count n he]
  change |(225/64:ℝ)*(aq_C n:ℝ) - (225/64:ℝ)*(aq_K n:ℝ)*(n:ℝ)/30| ≤ 100
  rw [show (225/64:ℝ)*(aq_C n:ℝ) - (225/64:ℝ)*(aq_K n:ℝ)*(n:ℝ)/30 =
    (225/64:ℝ)*((aq_C n:ℝ)-(aq_K n:ℝ)*(n:ℝ)/30) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤225/64)]
  linarith [hcnt.2]
