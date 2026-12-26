import Mathlib


theorem Conjectures.Goldbach.SurplusAffineRows : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ∀ N : ℕ, 4 ≤ N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let w : ℕ → ℝ := fun d => max (-t Z d) 0
    let H : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * w d
    let R := br (H U) (H C)
    let Q := (Finset.Icc 1 N).filter fun (a : ℕ) => a.Coprime N ∧ (a:ℝ) < N/Z
    R = (∑ a ∈ Q, ∑ b₀ ∈ Q.filter (fun b₀ => a.Coprime b₀),
      ∑ x ∈ X.filter (fun x => a ∣ x ∧ b₀ ∣ (N-x) ∧ Z < ((x/a:ℕ):ℝ) ∧ Z < (((N-x)/b₀:ℕ):ℝ)),
        μ (x/a) * μ ((N-x)/b₀) * C ((N-x)/b₀) * w (x/a) * w ((N-x)/b₀)) / M) := by
  classical
  intro δ _ _ ε _ _ N hN L c Z σ M lo X br μ A h C U t w H R Q
  have hZ : 0 < Z := Real.rpow_pos_of_pos (by positivity) _
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have eq (n : ℕ) (hn : 0 < n) (hn' : n ≤ N) (hc : n.Coprime N) (f : ℕ → ℝ) :
      H f n = ∑ a ∈ Q.filter (fun a => a ∣ n ∧ Z < ((n/a:ℕ):ℝ)),
        μ (n/a) * f (n/a) * w (n/a) := by
    unfold H
    rw [← Nat.sum_div_divisors]
    symm
    apply Finset.sum_subset
    · intro a ha
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2.1,hn.ne'⟩
    intro a ha hx
    have hd := (Nat.mem_divisors.mp ha).1
    have hpos := Nat.pos_of_dvd_of_pos hd hn
    have hp := Nat.div_pos (Nat.le_of_dvd hn hd) hpos
    have hq : ((n/a:ℕ):ℝ) ≤ Z := by
      by_contra! hlt
      apply hx
      refine Finset.mem_filter.mpr ⟨?_,hd,hlt⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,(Nat.le_of_dvd hn hd).trans hn'⟩,
        hc.of_dvd_left hd, (lt_div_iff₀ hZ).mpr ?_⟩
      apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by exact_mod_cast hpos : (0:ℝ)<a))
      exact_mod_cast (show a * (n / a) ≤ N by simpa [Nat.mul_div_cancel' hd])
    have hw : w (n/a) = 0 := by
      apply max_eq_right
      exact neg_nonpos.mpr (div_nonneg (Real.log_nonneg
        ((one_le_div (by positivity : (0:ℝ) < ((n/a:ℕ):ℝ))).mpr hq)) hL.le)
    simp [hw]
  unfold R br
  congr 1
  have swap (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
      (∑ i ∈ s, ∑ x ∈ X, f i x) = ∑ x ∈ X, ∑ i ∈ s, f i x := Finset.sum_comm
  simp_rw [Finset.sum_filter (s := X), swap]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx',hxc,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hx'
  have hxn : x ≤ N := by omega
  have hcop := (Nat.coprime_sub_self_right hxn).mpr hxc
  rw [eq x (by omega) hxn hxc, eq (N-x) (by omega) (by omega)
    ((Nat.coprime_self_sub_left hxn).mpr hxc)]
  rw [Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_filter (s := Q)]
  by_cases ha : a ∣ x ∧ Z < ((x/a:ℕ):ℝ)
  · rw [if_pos ha, Finset.mul_sum, Finset.sum_filter (s := Q)]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∣ N-x
    · have hab := (hcop.of_dvd_left ha.1).of_dvd_right hb
      simp only [ha.1,ha.2,hb,hab,true_and,U,ite_true]
      split <;> ring
    · simp [hb]
  · rw [if_neg ha]
    symm
    apply Finset.sum_eq_zero
    intro b _
    by_cases h : a ∣ x
    · have h' : ¬ Z < ((x/a:ℕ):ℝ) := fun q => ha ⟨h,q⟩
      simp [h']
    · simp [h]
