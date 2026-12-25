import Mathlib
open Finset
private lemma variation (n : ℕ) (u : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    |u i - u j| ≤ ∑ a : Fin n, |u a.succ - u a.castSucc| := by
  induction n with
  | zero => simp [show i = j by exact Fin.ext (by omega)]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun a => u a.succ)
    have e : (0 : Fin (n+1)).castSucc = 0 := rfl
    rw [e]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp only [sub_self,abs_zero]; positivity
    · rename_i b
      rw [abs_sub_comm]
      exact (abs_sub_le _ (u (0 : Fin (n+1)).succ) _).trans
        ((add_le_add (h b 0) le_rfl).trans_eq (add_comm ..))
    · rename_i a
      exact (abs_sub_le _ (u (0 : Fin (n+1)).succ) _).trans
        ((add_le_add (h a 0) le_rfl).trans_eq (add_comm ..))
    · rename_i a b
      exact (h a b).trans (le_add_of_nonneg_left (abs_nonneg _))

private lemma harmonicBound (X : ℕ) : (∑ d ∈ Icc 1 X, (1:ℝ)/d) ≤ 1 + Real.log X := by
  simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log X
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.RoughDivisorSquareMeanAndShortSobolev : (by
  classical
  exact
    (∀ (N : ℕ) (f : Fin (N + 1) → ℂ) (k : Fin (N + 1)),
      1 ≤ N →
      ‖f k‖ ^ 2 ≤
        (1 / ((N + 1 : ℕ) : ℝ)) * (∑ j : Fin (N + 1), ‖f j‖ ^ 2) +
          2 * Real.sqrt (∑ j : Fin (N + 1), ‖f j‖ ^ 2) *
            Real.sqrt (∑ j : Fin N, ‖f j.succ - f j.castSucc‖ ^ 2)) ∧
    (∀ (k X : ℕ), 1 ≤ k → 1 ≤ X →
      let tauK : ℕ → ℕ := fun n =>
        ((Fintype.piFinset (fun _ : Fin k => n.divisors)).filter
          (fun d => ∏ i : Fin k, d i = n)).card
      ∑ n ∈ Finset.Icc 1 X, (tauK n : ℝ) / (n : ℝ) ≤
        (∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ k ∧
      (∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ)) ^ k ≤
        (1 + Real.log (X : ℝ)) ^ k) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ 2) ≤
        C * (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 3)) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro N f k _
    let D := fun j : Fin N => ‖f j.succ - f j.castSucc‖
    let S := ∑ j, ‖f j‖ ^ 2
    let T := ∑ j, D j ^ 2
    have cs (e : Fin N → Fin (N+1)) (he : Function.Injective e) :
        (∑ j, ‖f (e j)‖ * D j) ≤ Real.sqrt S * Real.sqrt T := by
      have h : (∑ j, ‖f (e j)‖ ^ 2) ≤ S := by
        unfold S
        exact sum_le_sum_of_injOn e he.injOn (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
      rw [← Real.sqrt_mul (by unfold S; positivity)]
      apply Real.le_sqrt_of_sq_le
      exact (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖f (e j)‖) D).trans
        (mul_le_mul_of_nonneg_right h (by positivity))
    obtain ⟨m,hm,hmin⟩ := exists_min_image univ (fun j => ‖f j‖ ^ 2) univ_nonempty
    have av : ‖f m‖ ^ 2 ≤ 1 / ((N+1:ℕ):ℝ) * S := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,S] using
        (sum_le_sum hmin)
    have v := variation N (fun j => ‖f j‖ ^ 2) k m
    have w : (∑ j : Fin N, |‖f j.succ‖ ^ 2 - ‖f j.castSucc‖ ^ 2|) ≤
        ∑ j : Fin N, (‖f j.succ‖ * D j + ‖f j.castSucc‖ * D j) := by
      apply sum_le_sum
      intro j _
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),← add_mul]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (by positivity)
    rw [sum_add_distrib] at w
    have z := (le_abs_self _).trans (v.trans (w.trans (add_le_add (cs Fin.succ (by intro a b h; simpa using h)) (cs Fin.castSucc (by intro a b h; simpa using h)))))
    change ‖f k‖ ^ 2 ≤ 1 / ((N+1:ℕ):ℝ) * S + 2 * Real.sqrt S * Real.sqrt T
    linarith
  · intro k X _ _ tauK
    refine ⟨?_,pow_le_pow_left₀ (by positivity) (harmonicBound X) k⟩
    let R := Icc 1 X
    let B := Fintype.piFinset (fun _ : Fin k => R)
    let P := fun d : Fin k → ℕ => ∏ i, d i
    let W := fun d : Fin k → ℕ => (1:ℝ) / P d
    calc
      _ ≤ ∑ n ∈ R, ∑ d ∈ B, if P d = n then W d else 0 := by
        apply sum_le_sum
        intro n hn
        rw [← sum_filter]
        let A := (Fintype.piFinset (fun _ : Fin k => n.divisors)).filter (fun d => P d = n)
        have sub : A ⊆ B.filter (fun d => P d = n) := by
          intro d hd
          obtain ⟨h,e⟩ := mem_filter.mp hd
          refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,e⟩
          have t : d i ∈ n.divisors := Fintype.mem_piFinset.mp h i
          exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors t,(Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.mem_divisors.mp t).1).trans (mem_Icc.mp hn).2⟩
        refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold W; positivity))
        change (A.card:ℝ) / n = _
        rw [sum_congr (s₁:=A) rfl (g:=fun _ => (1:ℝ)/n) (by intro d hd; unfold W; rw [(mem_filter.mp hd).2]),sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ ∑ d ∈ B, W d := by
        rw [sum_comm]
        apply sum_le_sum
        intro d _
        rw [sum_ite_eq]
        split <;> first | exact le_rfl | unfold W; positivity
      _ = _ := by
        let e := fun d : Fin k → ↥R => fun i => (d i).val
        have he : Function.Injective e := by
          intro a b h
          exact funext fun i => Subtype.ext (congrFun h i)
        have eq : B = univ.image e := by
          ext d
          constructor
          · intro hd
            exact mem_image.mpr ⟨fun i => ⟨d i,Fintype.mem_piFinset.mp hd i⟩,mem_univ _,rfl⟩
          · intro hd
            obtain ⟨a,_,rfl⟩ := mem_image.mp hd
            exact Fintype.mem_piFinset.mpr fun i => (a i).property
        have hh : (∑ m : R, (1:ℝ)/m.val) = ∑ m ∈ Icc 1 X, (1:ℝ)/m := R.sum_attach (fun m => (1:ℝ)/m)
        rw [eq,sum_image he.injOn,← hh,Fintype.sum_pow]
        simp [W,P,e,prod_inv_distrib]
  · refine ⟨27,by norm_num,?_⟩
    intro X hX
    let R := Icc 1 X
    let B := R ×ˢ (R ×ˢ R)
    let p := fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2
    let H := ∑ m ∈ R, (1:ℝ)/m
    have bound : H ≤ 3 * Real.log ((X:ℝ)+2) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
      rw [Real.log_inv] at h
      have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
      linarith [show H ≤ 1 + Real.log X from harmonicBound X,
        Real.log_le_log (by linarith : (0:ℝ)<X) (show (X:ℝ) ≤ X+2 by linarith),
        Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ X+2 by linarith)]
    calc
      _ ≤ ∑ n ∈ R, ∑ t ∈ B, if p t ∣ n then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro n hn
        have hn' := (mem_Icc.mp hn).1
        have inside (d : ℕ) (hd : d ∣ n) : d ∈ R := mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos hd hn',(Nat.le_of_dvd hn' hd).trans (mem_Icc.mp hn).2⟩
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        suffices h : n.divisors.card ^ 2 ≤ (B.filter (fun t => p t ∣ n)).card by exact_mod_cast h
        let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun q => (Nat.gcd q.1 q.2,q.1 / Nat.gcd q.1 q.2,q.2 / Nat.gcd q.1 q.2)
        have hf : Function.Injective f := by
          let g : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.1 * t.2.1,t.1 * t.2.2)
          have hi : Function.LeftInverse g f := by
            rintro ⟨x,y⟩
            dsimp only [f,g]
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x y),Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)]
          exact hi.injective
        rw [sq,← card_product,← card_image_of_injective _ hf]
        apply card_le_card
        rw [image_subset_iff]
        rintro ⟨x,y⟩ hxy
        obtain ⟨hx,hy⟩ := mem_product.mp hxy
        have a : x ∣ n := (Nat.mem_divisors.mp hx).1
        have b : y ∣ n := (Nat.mem_divisors.mp hy).1
        dsimp only [f,p]
        refine mem_filter.mpr ⟨mem_product.mpr ⟨inside _ ((Nat.gcd_dvd_left x y).trans a),mem_product.mpr ⟨inside _ ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y)).trans a),inside _ ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y)).trans b)⟩⟩,?_⟩
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x y),← Nat.mul_div_assoc _ (Nat.gcd_dvd_right x y),← Nat.lcm_eq_mul_div]
        exact Nat.lcm_dvd a b
      _ ≤ ∑ t ∈ B, (X:ℝ) / p t := by
        rw [sum_comm]
        apply sum_le_sum
        intro t _
        have er : R = Ioc 0 X := by ext i; simp [R,Nat.lt_iff_add_one_le]
        rw [← sum_filter,er,sum_const,nsmul_eq_mul,mul_one,Nat.Ioc_filter_dvd_card_eq_div]
        exact Nat.cast_div_le
      _ = (X:ℝ) * H ^ 3 := by
        unfold B H
        simp only [sum_product,p,pow_succ,pow_zero,one_mul,sum_mul,mul_sum]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro c _
        simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
        ring
      _ ≤ (X:ℝ) * (3 * Real.log ((X:ℝ)+2)) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold H; positivity) bound 3) (by positivity)
      _ = _ := by ring
