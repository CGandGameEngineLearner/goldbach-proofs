import Mathlib

namespace FirstDropAux

theorem core (z : ℝ) (hz : 0 < z) (j : ℕ) (Vs Js : ℕ → ℕ)
    (hV : ∀ i, Vs (i + 1) = if Vs i % 2 = 0 then Vs i / 2 else (3 * Vs i + 1) / 2)
    (hJ0 : Js 0 = 0) (hJ : ∀ i, Js (i + 1) = Js i + if Vs i % 2 = 1 then 1 else 0)
    (hpre : ∀ i < j, z ≤ (3 : ℝ) ^ (Js i) / 2 ^ i) :
    ∀ i ≤ j, (3 : ℝ) ^ (Js i) / 2 ^ i * (Vs 0 : ℝ) ≤ (Vs i : ℝ) ∧
      (Vs i : ℝ) ≤ (3 : ℝ) ^ (Js i) / 2 ^ i * ((Vs 0 : ℝ) + (Js i : ℝ) / (2 * z)) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [hJ0]
  | succ i ih =>
    intro hi
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hdi : z ≤ (3 : ℝ) ^ (Js i) / 2 ^ i := hpre i (by omega)
    set D : ℝ := (3 : ℝ) ^ (Js i) / 2 ^ i with hD
    have hDpos : 0 < D := by rw [hD]; positivity
    rcases Nat.mod_two_eq_zero_or_one (Vs i) with h | h
    · have hv : (Vs (i + 1) : ℝ) = (Vs i : ℝ) / 2 := by
        rw [hV i, if_pos h]
        have h2 : 2 ∣ Vs i := Nat.dvd_of_mod_eq_zero h
        rw [Nat.cast_div h2 (by norm_num)]
        norm_num
      have hj : Js (i + 1) = Js i := by
        rw [hJ i, if_neg (by omega), add_zero]
      have hd1 : (3 : ℝ) ^ (Js (i + 1)) / 2 ^ (i + 1) = D / 2 := by
        rw [hj, hD, pow_succ]
        field_simp
      rw [hv, hd1, hj]
      constructor
      · nlinarith
      · nlinarith
    · have hv : (Vs (i + 1) : ℝ) = (3 * (Vs i : ℝ) + 1) / 2 := by
        rw [hV i, if_neg (by omega)]
        have h2 : 2 ∣ 3 * Vs i + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        rw [Nat.cast_div h2 (by norm_num)]
        push_cast
        ring
      have hj : Js (i + 1) = Js i + 1 := by
        rw [hJ i, if_pos h]
      have hd1 : (3 : ℝ) ^ (Js (i + 1)) / 2 ^ (i + 1) = 3 / 2 * D := by
        rw [hj, hD, pow_succ, pow_succ]
        field_simp
      rw [hv, hd1, hj]
      have key : (1 : ℝ) / 2 ≤ 3 / 2 * D / (2 * z) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have e1 : 3 / 2 * D * ((Vs 0 : ℝ) + ((Js i + 1 : ℕ) : ℝ) / (2 * z)) =
          3 / 2 * (D * ((Vs 0 : ℝ) + (Js i : ℝ) / (2 * z))) + 3 / 2 * D / (2 * z) := by
        push_cast
        field_simp
        ring
      constructor
      · nlinarith
      · rw [e1]
        nlinarith

theorem three_le (J k : ℕ) (h : 3 ^ J < 2 ^ k) : 3 * J ≤ 2 * k := by
  by_contra hcon
  push Not at hcon
  have h1 : (3 ^ J) ^ 3 < (2 ^ k) ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
  have h2 : 3 ^ (2 * k + 1) ≤ 3 ^ (3 * J) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (2 ^ k) ^ 3 = 8 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h4 : (3 ^ J) ^ 3 = 3 ^ (3 * J) := by
    rw [← pow_mul, mul_comm]
  have h5 : 3 ^ (2 * k + 1) = 3 * 9 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have h6 : 8 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) _
  generalize (3 ^ J) ^ 3 = A at h1 h4
  generalize (2 ^ k) ^ 3 = B at h1 h3
  generalize 3 ^ (2 * k + 1) = C at h2 h5
  generalize 3 ^ (3 * J) = E at h2 h4
  generalize 8 ^ k = P at h3 h6
  generalize 9 ^ k = Q at h5 h6
  omega

end FirstDropAux

theorem Conjectures.Collatz.ImageFirstDrop : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let d : ℕ → ℕ → ℝ := fun j x => (3 : ℝ) ^ J j x / 2 ^ j; let F : ℝ → ℕ → ℕ → Prop := fun z j x => d j x < z ∧ ∀ i < j, z ≤ d i x; ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ j x y : ℕ, F z j x → F z j y → J j x = J j y ∧ z / 2 ≤ d j x ∧ d j x * x ≤ (V j x : ℝ) ∧ (V j x : ℝ) ≤ d j x * x + (j : ℝ) / 3)) := by
  intro T V J d F z hz hz1 j x y hx hy
  have hVs : ∀ w i, V (i + 1) w = if V i w % 2 = 0 then V i w / 2 else (3 * V i w + 1) / 2 :=
    fun w i => rfl
  have hJs : ∀ w i, J (i + 1) w = J i w + if V i w % 2 = 1 then 1 else 0 := by
    intro w i
    simp only [J, Finset.card_filter, Finset.sum_range_succ]
  have hJ0 : ∀ w, J 0 w = 0 := by
    intro w
    simp [J]
  have hd : ∀ i w, d i w = (3 : ℝ) ^ (J i w) / 2 ^ i := fun i w => rfl
  obtain ⟨hxlt, hxpre⟩ := hx
  obtain ⟨hylt, hypre⟩ := hy
  have hj : j ≠ 0 := by
    rintro rfl
    rw [hd, hJ0] at hxlt
    norm_num at hxlt
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have half : ∀ w, d (k + 1) w < z → z ≤ d k w → z / 2 ≤ d (k + 1) w := by
    intro w h1 h2
    rw [hd] at h1 h2 ⊢
    rw [hJs] at h1 ⊢
    have hp : (0 : ℝ) < (3 : ℝ) ^ (J k w) / 2 ^ k := by positivity
    split_ifs at h1 ⊢ with hodd
    · exfalso
      have e : (3 : ℝ) ^ (J k w + 1) / 2 ^ (k + 1) = 3 / 2 * ((3 : ℝ) ^ (J k w) / 2 ^ k) := by
        rw [pow_succ, pow_succ]
        field_simp
      rw [e] at h1
      linarith
    · have e : (3 : ℝ) ^ (J k w + 0) / 2 ^ (k + 1) = ((3 : ℝ) ^ (J k w) / 2 ^ k) / 2 := by
        rw [add_zero, pow_succ]
        field_simp
      rw [e]
      linarith
  have hxhalf := half x hxlt (hxpre k (by omega))
  have hyhalf := half y hylt (hypre k (by omega))
  have hcx := (FirstDropAux.core z hz (k + 1) (fun i => V i x) (fun i => J i x) (hVs x) (hJ0 x)
    (hJs x) (fun i hi => by rw [← hd]; exact hxpre i hi) (k + 1) le_rfl)
  refine ⟨?_, hxhalf, ?_, ?_⟩
  · rw [hd] at hxlt hylt hxhalf hyhalf
    have h2 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h3 : 3 * (3 : ℝ) ^ (J (k + 1) x) ≤ (3 : ℝ) ^ (J (k + 1) y) := by
        calc 3 * (3 : ℝ) ^ (J (k + 1) x) = (3 : ℝ) ^ (J (k + 1) x + 1) := by rw [pow_succ]; ring
          _ ≤ (3 : ℝ) ^ (J (k + 1) y) := pow_le_pow_right₀ (by norm_num) hlt
      have h4 : 3 * ((3 : ℝ) ^ (J (k + 1) x) / 2 ^ (k + 1)) ≤ (3 : ℝ) ^ (J (k + 1) y) / 2 ^ (k + 1) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right h3 h2.le
      linarith
    · have h3 : 3 * (3 : ℝ) ^ (J (k + 1) y) ≤ (3 : ℝ) ^ (J (k + 1) x) := by
        calc 3 * (3 : ℝ) ^ (J (k + 1) y) = (3 : ℝ) ^ (J (k + 1) y + 1) := by rw [pow_succ]; ring
          _ ≤ (3 : ℝ) ^ (J (k + 1) x) := pow_le_pow_right₀ (by norm_num) hlt
      have h4 : 3 * ((3 : ℝ) ^ (J (k + 1) y) / 2 ^ (k + 1)) ≤ (3 : ℝ) ^ (J (k + 1) x) / 2 ^ (k + 1) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right h3 h2.le
      linarith
  · rw [hd]
    exact hcx.1
  · have hup := hcx.2
    rw [hd] at hxlt ⊢
    have hDz : (3 : ℝ) ^ (J (k + 1) x) / 2 ^ (k + 1) / z ≤ 1 := (div_le_one hz).mpr hxlt.le
    have hnat : 3 ^ (J (k + 1) x) < 2 ^ (k + 1) := by
      have h2 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      have h5 : (3 : ℝ) ^ (J (k + 1) x) < 2 ^ (k + 1) := by
        have := lt_of_lt_of_le hxlt hz1
        rwa [div_lt_one h2] at this
      exact_mod_cast h5
    have hJle := FirstDropAux.three_le (J (k + 1) x) (k + 1) hnat
    have hJr : (J (k + 1) x : ℝ) * 3 ≤ 2 * ((k : ℝ) + 1) := by
      have : J (k + 1) x * 3 ≤ 2 * (k + 1) := by omega
      exact_mod_cast this
    have hJ0' : (0 : ℝ) ≤ (J (k + 1) x : ℝ) := Nat.cast_nonneg _
    have hV0 : (V 0 x : ℝ) = (x : ℝ) := rfl
    rw [hV0] at hup
    have hDpos : (0 : ℝ) < (3 : ℝ) ^ (J (k + 1) x) / 2 ^ (k + 1) := by positivity
    push_cast
    generalize (3 : ℝ) ^ (J (k + 1) x) / 2 ^ (k + 1) = D at hup hxlt hDpos hDz ⊢
    generalize (J (k + 1) x : ℝ) = Jr at hup hJr hJ0' ⊢
    generalize (V (k + 1) x : ℝ) = Vr at hup ⊢
    have key : D * (Jr / (2 * z)) ≤ Jr / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hxlt.le hJ0']
    have e : D * ((x : ℝ) + Jr / (2 * z)) = D * x + D * (Jr / (2 * z)) := by ring
    rw [e] at hup
    linarith
