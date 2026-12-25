import Mathlib

open scoped BigOperators
open Finset

private theorem schur_weighted (m n : ℕ) (M : Fin m → Fin n → ℝ)
  (w1 : Fin m → ℝ) (w2 : Fin n → ℝ) (R C : ℝ)
  (f : Fin m → ℝ) (g : Fin n → ℝ)
  (hw1 : ∀ i, 0 < w1 i) (hw2 : ∀ j, 0 < w2 j) (hR : 0 ≤ R) (hC : 0 ≤ C)
  (hr : ∀ i, (∑ j : Fin n, |M i j| *w2 j) ≤ R*w1 i)
  (hc : ∀ j, (∑ i : Fin m, |M i j| *w1 i) ≤ C*w2 j) :
  |∑ i : Fin m, ∑ j : Fin n, f i*M i j*g j| ≤
    Real.sqrt (R*C) * Real.sqrt (∑ i : Fin m, (f i)^2) *
      Real.sqrt (∑ j : Fin n, (g j)^2) := by
  classical
  let U := (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n))
  let A : Fin m × Fin n → ℝ := fun x => |f x.1| * Real.sqrt (|M x.1 x.2| * w2 x.2 / w1 x.1)
  let D : Fin m × Fin n → ℝ := fun x => |g x.2| * Real.sqrt (|M x.1 x.2| * w1 x.1 / w2 x.2)
  have ha (i : Fin m) (j : Fin n) : 0 ≤ |M i j| * w2 j / w1 i :=
    div_nonneg (mul_nonneg (abs_nonneg _) (hw2 j).le) (hw1 i).le
  have hd (i : Fin m) (j : Fin n) : 0 ≤ |M i j| * w1 i / w2 j :=
    div_nonneg (mul_nonneg (abs_nonneg _) (hw1 i).le) (hw2 j).le
  have hprod (x : Fin m × Fin n) : |f x.1*M x.1 x.2*g x.2| = A x * D x := by
    rw [abs_mul,abs_mul]
    unfold A D
    have he : (|M x.1 x.2| * w2 x.2 / w1 x.1) *
      (|M x.1 x.2| * w1 x.1 / w2 x.2) = |M x.1 x.2| * |M x.1 x.2| := by
      field_simp [(hw1 x.1).ne', (hw2 x.2).ne']
    calc
      _ = (|f x.1| * |g x.2|) * Real.sqrt (|M x.1 x.2| * |M x.1 x.2|) := by rw [Real.sqrt_mul_self (abs_nonneg _)]; ring
      _ = _ := by rw [← he, Real.sqrt_mul (ha _ _)]; ring
  have hAsq : (∑ x ∈ U, (A x)^2) ≤ R*(∑ i : Fin m, (f i)^2) := by
    unfold U
    rw [Finset.sum_product,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ = ((f i)^2 / w1 i) * (∑ j : Fin n, |M i j| *w2 j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        unfold A
        dsimp
        rw [mul_pow, sq_abs, Real.sq_sqrt (ha i j)]
        ring
      _ ≤ ((f i)^2 / w1 i) * (R*w1 i) :=
        mul_le_mul_of_nonneg_left (hr i) (div_nonneg (sq_nonneg _) (hw1 i).le)
      _ = _ := by field_simp [(hw1 i).ne']
  have hDsq : (∑ x ∈ U, (D x)^2) ≤ C*(∑ j : Fin n, (g j)^2) := by
    unfold U
    rw [Finset.sum_product,Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    calc
      _ = ((g j)^2 / w2 j) * (∑ i : Fin m, |M i j| *w1 i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        unfold D
        dsimp
        rw [mul_pow, sq_abs, Real.sq_sqrt (hd i j)]
        ring
      _ ≤ ((g j)^2 / w2 j) * (C*w2 j) :=
        mul_le_mul_of_nonneg_left (hc j) (div_nonneg (sq_nonneg _) (hw2 j).le)
      _ = _ := by field_simp [(hw2 j).ne']
  have hsum : (∑ i : Fin m, ∑ j : Fin n, f i*M i j*g j) = ∑ x ∈ U,f x.1*M x.1 x.2*g x.2 := by
    symm
    exact Finset.sum_product _ _ _
  rw [hsum]
  calc
    _ ≤ ∑ x ∈ U, |f x.1*M x.1 x.2*g x.2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ U, A x*D x := Finset.sum_congr rfl fun x _ => hprod x
    _ ≤ Real.sqrt (∑ x ∈ U, (A x)^2)*Real.sqrt (∑ x ∈ U, (D x)^2) := Real.sum_mul_le_sqrt_mul_sqrt U A D
    _ ≤ Real.sqrt (R*(∑ i : Fin m,(f i)^2))*Real.sqrt (C*(∑ j : Fin n,(g j)^2)) :=
      mul_le_mul (Real.sqrt_le_sqrt hAsq) (Real.sqrt_le_sqrt hDsq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hR,Real.sqrt_mul hC,Real.sqrt_mul hR]; ring

private theorem ghost_norm (q ρ η V : ℝ) (hq : 0<q) (hr : 0<ρ) (he : 0<η) (hV : 0<V) (hqr : q<ρ^2) :
  let v0 : ℝ := η*max 1 V*ρ/(ρ^2-q)
  0<v0 ∧
    (∀ h : ℕ,
      (∑ a ∈ Finset.range (h+1), (Nat.choose h a:ℝ)*(q/ρ^2)^(h-a)*(η/(ρ*v0))^a)
      = (q/ρ^2+η/(ρ*v0))^h ∧ (q/ρ^2+η/(ρ*v0))^h ≤ 1) ∧
    q/ρ^2+η*V/(ρ*v0) ≤ 1 := by
  dsimp only
  let A := max (1:ℝ) V
  let v0 := η*A*ρ/(ρ^2-q)
  have hA : 1 ≤ A := le_max_left _ _
  have hVA : V ≤ A := le_max_right _ _
  have hv0 : 0<v0 := div_pos (mul_pos (mul_pos he (by linarith)) hr) (sub_pos.mpr hqr)
  have hz : 0 ≤ η/(ρ*v0) := div_nonneg he.le (mul_nonneg hr.le hv0.le)
  have hnorm : η/(ρ*v0)*A = 1-q/ρ^2 := by
    dsimp [v0]
    field_simp [hr.ne',he.ne',show A≠0 by linarith, (sub_pos.mpr hqr).ne'] <;> ring
  have h1 := mul_le_mul_of_nonneg_left hA hz
  have h2 := mul_le_mul_of_nonneg_left hVA hz
  have hc : 0 ≤ q/ρ^2+η/(ρ*v0) := add_nonneg (div_nonneg hq.le (sq_nonneg _)) hz
  have hc' : q/ρ^2+η/(ρ*v0) ≤ 1 := by linarith
  change 0<v0 ∧ _ ∧ _
  refine ⟨hv0, ?_, ?_⟩
  · intro h
    change _ = (q/ρ^2+η/(ρ*v0))^h ∧ _ ≤ 1
    constructor
    · rw [add_comm (q/ρ^2), add_pow]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    · exact pow_le_one₀ hc hc'
  · change q/ρ^2+η*V/(ρ*v0) ≤ 1
    rw [mul_div_right_comm]
    linarith


open scoped BigOperators
open Finset
private theorem pd_dvd_subsets (P S : Finset ℕ) (m : ℕ)
  (hP : ∀ p ∈ P, Nat.Prime p) (hS : S ⊆ P) :
    (∏ p ∈ S, p) ∣ m ↔ S ⊆ P.filter (fun p => p ∣ m) := by
  constructor
  · intro h p hp
    exact Finset.mem_filter.mpr ⟨hS hp, dvd_trans (Finset.dvd_prod_of_mem id hp) h⟩
  · intro h
    have hpair : (↑S : Set ℕ).Pairwise (Function.onFun IsCoprime (fun p : ℕ => (p:ℤ))) := by
      intro x hx y hy hxy
      change IsCoprime (x:ℤ) (y:ℤ)
      rw [Nat.isCoprime_iff_coprime, (hP x (hS hx)).coprime_iff_not_dvd]
      intro hd
      exact hxy (((hP y (hS hy)).dvd_iff_eq (hP x (hS hx)).ne_one).mp hd).symm
    have hi : (∏ p ∈ S, (p:ℤ)) ∣ (m:ℤ) := Finset.prod_dvd_of_coprime hpair (by
      intro p hp
      exact_mod_cast (Finset.mem_filter.mp (h hp)).2)
    rw [← Nat.cast_prod] at hi
    exact_mod_cast hi


private theorem omega_multiple (R d : ℕ) (hd : 0<d) :
    (((Finset.Icc 1 R).filter (fun m => d∣m)).card:ℝ) ≤ (R:ℝ)/(d:ℝ) := by
  classical
  let A := (Finset.Icc 1 R).filter (fun m => d∣m)
  let B := A.image (fun m => m / d)
  have hc : B.card = A.card := Finset.card_image_iff.mpr (by
    intro x hx y hy he
    change x/d=y/d at he
    have hx' := Nat.div_mul_cancel (Finset.mem_filter.mp hx).2
    have hy' := Nat.div_mul_cancel (Finset.mem_filter.mp hy).2
    rw [he] at hx'
    omega)
  have hsub : B ⊆ Finset.Icc 1 (R/d) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hI,hdvd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hI
    have hmd := Nat.div_mul_cancel hdvd
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra h
      have hz : m/d=0 := Nat.eq_zero_of_not_pos h
      rw [hz,zero_mul] at hmd
      omega
    · exact Nat.div_le_div_right hu
  have hcard := Finset.card_le_card hsub
  rw [hc,Nat.card_Icc] at hcard
  have hcard' : A.card ≤ R/d := by simpa using hcard
  exact le_trans (by exact_mod_cast hcard') Nat.cast_div_le

private theorem omega_point (P : Finset ℕ) (B : ℝ) (n : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    B^((P.filter (fun p => p∣n)).card) =
      ∑ S ∈ P.powerset, if (∏ p ∈ S,p) ∣ n then (B-1)^S.card else 0 := by
  classical
  let D := P.filter (fun p => p∣n)
  have hD : D.powerset = P.powerset.filter (fun S => (∏ p ∈ S,p)∣n) := by
    ext S
    simp only [Finset.mem_powerset,Finset.mem_filter]
    constructor
    · intro h
      have hS : S ⊆ P := h.trans (Finset.filter_subset _ _)
      exact ⟨hS, (pd_dvd_subsets P S n hP hS).mpr h⟩
    · rintro ⟨hS,hdiv⟩
      exact (pd_dvd_subsets P S n hP hS).mp hdiv
  calc
    _ = ∏ p ∈ D, (1+(B-1)) := by rw [show 1+(B-1)=B by ring,Finset.prod_const]
    _ = ∑ S ∈ D.powerset, ∏ p ∈ S, (B-1) := Finset.prod_one_add _
    _ = _ := by
      rw [hD, ← Finset.sum_filter]
      simp only [Finset.prod_const]

private theorem omega_moment (P : Finset ℕ) (R : ℕ) (B : ℝ) (hP : ∀ p ∈ P,Nat.Prime p) (hB : 1≤B) :
    (∑ n ∈ Finset.Icc 1 R, B^((P.filter (fun p => p∣n)).card)) ≤
      (R:ℝ) * ∏ p ∈ P, (1+(B-1)/(p:ℝ)) := by
  classical
  rw [Finset.prod_one_add]
  calc
    _ = ∑ n ∈ Finset.Icc 1 R, ∑ S ∈ P.powerset, if (∏ p ∈ S,p)∣n then (B-1)^S.card else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact omega_point P B n hP
    _ = ∑ S ∈ P.powerset, (((Finset.Icc 1 R).filter (fun m => (∏ p ∈ S,p)∣m)).card:ℝ) * (B-1)^S.card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ S ∈ P.powerset, ((R:ℝ)/((∏ p ∈ S,p : ℕ):ℝ))*(B-1)^S.card := by
      apply Finset.sum_le_sum
      intro S hS
      have hprod : 0<∏ p ∈ S,p := Finset.prod_pos (fun p hp => (hP p ((Finset.mem_powerset.mp hS) hp)).pos)
      exact mul_le_mul_of_nonneg_right (omega_multiple R _ hprod) (pow_nonneg (sub_nonneg.mpr hB) _)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      push_cast
      rw [Finset.prod_div_distrib,Finset.prod_const]
      ring

private theorem omega_term (u h0 : ℕ) :
    (16:ℝ)^u * (if h0≤u then (1:ℝ) else 0) ≤ (2:ℝ)^(-(h0:ℤ))*(32:ℝ)^u := by
  rw [zpow_neg,zpow_natCast]
  by_cases h : h0≤u
  · rw [if_pos h,mul_one,← div_eq_inv_mul,le_div_iff₀ (by positivity : (0:ℝ)<2^h0)]
    calc
      _ ≤ (16:ℝ)^u * (2:ℝ)^u := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  · rw [if_neg h,mul_zero]
    positivity

private theorem omega_tail (P : Finset ℕ) (R h0 : ℕ) (hP : ∀ p ∈ P,Nat.Prime p) :
    (∑ n ∈ Finset.Icc 1 R, if h0 ≤ (P.filter (fun p => p∣n)).card then (16:ℝ)^((P.filter (fun p => p∣n)).card) else 0) ≤
      (2:ℝ)^(-(h0:ℤ))*(R:ℝ)*∏ p ∈ P,(1+(31:ℝ)/(p:ℝ)) := by
  classical
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 R, (2:ℝ)^(-(h0:ℤ))*(32:ℝ)^((P.filter (fun p => p∣n)).card) := by
      apply Finset.sum_le_sum
      intro n hn
      simpa only [mul_ite,mul_one,mul_zero] using omega_term ((P.filter (fun p => p∣n)).card) h0
    _ = (2:ℝ)^(-(h0:ℤ))*(∑ n ∈ Finset.Icc 1 R, (32:ℝ)^((P.filter (fun p => p∣n)).card)) := by rw [Finset.mul_sum]
    _ ≤ (2:ℝ)^(-(h0:ℤ))*((R:ℝ)*∏ p ∈ P,(1+(32-1:ℝ)/(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (omega_moment P R 32 hP (by norm_num)) (by positivity)
    _ = _ := by norm_num; ring



theorem Conjectures.Goldbach.RoughSchurGhostNormAndOmegaMoment : (by
  classical
  exact
    (∀ (m n : ℕ) (M : Fin m → Fin n → ℝ) (w1 : Fin m → ℝ) (w2 : Fin n → ℝ)
        (R C : ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ),
      (∀ i, 0 < w1 i) → (∀ j, 0 < w2 j) → 0 ≤ R → 0 ≤ C →
      (∀ i, (∑ j : Fin n, |M i j| * w2 j) ≤ R * w1 i) →
      (∀ j, (∑ i : Fin m, |M i j| * w1 i) ≤ C * w2 j) →
      |∑ i : Fin m, ∑ j : Fin n, f i * M i j * g j| ≤
        Real.sqrt (R * C) * Real.sqrt (∑ i : Fin m, (f i) ^ 2) * Real.sqrt (∑ j : Fin n, (g j) ^ 2)) ∧
    (∀ (q ρ η V : ℝ), 0 < q → 0 < ρ → 0 < η → 0 < V → q < ρ ^ 2 →
      let v0 : ℝ := η * max 1 V * ρ / (ρ ^ 2 - q)
      0 < v0 ∧
      (∀ h : ℕ,
        (∑ a ∈ Finset.range (h + 1), (Nat.choose h a : ℝ) * (q / ρ ^ 2) ^ (h - a) * (η / (ρ * v0)) ^ a) =
          (q / ρ ^ 2 + η / (ρ * v0)) ^ h ∧
        (q / ρ ^ 2 + η / (ρ * v0)) ^ h ≤ 1) ∧
      q / ρ ^ 2 + η * V / (ρ * v0) ≤ 1) ∧
    (∀ (P : Finset ℕ) (R : ℕ) (B : ℝ), (∀ p ∈ P, Nat.Prime p) → 1 ≤ B →
      let ωP : ℕ → ℕ := fun n => (P.filter (fun p => p ∣ n)).card
      (∑ n ∈ Finset.Icc 1 R, B ^ (ωP n)) ≤
        (R : ℝ) * ∏ p ∈ P, (1 + (B - 1) / (p : ℝ))) ∧
    ((∀ u h0 : ℕ,
        (16 : ℝ) ^ u * (if h0 ≤ u then (1 : ℝ) else 0) ≤
          (2 : ℝ) ^ (-(h0 : ℤ)) * (32 : ℝ) ^ u) ∧
      (∀ (P : Finset ℕ) (R h0 : ℕ), (∀ p ∈ P, Nat.Prime p) →
        let ωP : ℕ → ℕ := fun n => (P.filter (fun p => p ∣ n)).card
        (∑ n ∈ Finset.Icc 1 R, if h0 ≤ ωP n then (16 : ℝ) ^ (ωP n) else 0) ≤
          (2 : ℝ) ^ (-(h0 : ℤ)) * (R : ℝ) * ∏ p ∈ P, (1 + (31 : ℝ) / (p : ℝ))))) := by
  classical
  exact ⟨schur_weighted, ghost_norm, omega_moment, ⟨omega_term, omega_tail⟩⟩
