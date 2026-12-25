import Mathlib

namespace GridWeightAux

private theorem abelBound (w u v : ℕ → ℝ) (N : ℕ) (d B : ℝ)
    (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hv : ∀ i < N, 0 ≤ v i ∧ v i ≤ B ∧ v i * w i = 1)
    (hm : ∀ i : ℕ, i+1 < N → v i ≤ v (i+1))
    (hp : ∀ k ≤ N, |∑ i ∈ Finset.range k, w i * u i| ≤ d) :
    ∀ k ≤ N, |∑ i ∈ Finset.range k, u i| ≤ 2*B*d := by
  let E (k : ℕ) := ∑ i ∈ Finset.range k, w i * u i
  let S (k : ℕ) := ∑ i ∈ Finset.range k, u i
  have hE (k : ℕ) : E (k+1) = E k + w k * u k := by simp [E, Finset.sum_range_succ]
  have hS (k : ℕ) : S (k+1) = S k + u k := by simp [S, Finset.sum_range_succ]
  have hid (k : ℕ) (hk : k < N) : v k * (w k * u k) = u k := by
    rw [← mul_assoc, (hv k hk).2.2, one_mul]
  have haux (k : ℕ) (hk : k < N) :
      |S (k+1) - v k * E (k+1)| ≤ (v k-v 0)*d := by
    induction k with
    | zero =>
      rw [hS, hE]
      have hS0 : S 0 = 0 := by simp [S]
      have hE0 : E 0 = 0 := by simp [E]
      rw [hS0, hE0, zero_add, zero_add, hid 0 hk, sub_self, abs_zero, sub_self, zero_mul]
    | succ k ih =>
      have hkk : k < N := by omega
      have hle := hm k hk
      have heq : S (k+1+1) - v (k+1) * E (k+1+1) =
          (S (k+1) - v k * E (k+1)) + (v k - v (k+1))*E (k+1) := by
        rw [hS (k+1), hE (k+1), mul_add, hid (k+1) hk]
        ring
      rw [heq]
      calc
        _ ≤ |S (k+1)-v k*E (k+1)| + |(v k-v (k+1))*E (k+1)| := abs_add_le _ _
        _ ≤ (v k-v 0)*d + (v (k+1)-v k)*d := by
          apply add_le_add (ih hkk)
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          exact mul_le_mul_of_nonneg_left (hp (k+1) (by omega)) (sub_nonneg.mpr hle)
        _ = _ := by ring
  intro k hk
  cases k with
  | zero => simp [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB) hd]
  | succ k =>
    have hk' : k < N := by omega
    have hvk := hv k hk'
    have hv0 := (hv 0 (by omega)).1
    change |S (k+1)| ≤ _
    calc
      _ = |(S (k+1)-v k*E (k+1)) + v k*E (k+1)| := by ring_nf
      _ ≤ |S (k+1)-v k*E (k+1)| + |v k*E (k+1)| := abs_add_le _ _
      _ ≤ (v k-v 0)*d + v k*d := by
        apply add_le_add (haux k hk')
        rw [abs_mul, abs_of_nonneg hvk.1]
        exact mul_le_mul_of_nonneg_left (hp (k+1) hk) hvk.1
      _ ≤ 2*B*d := by
        have h : (v k-v 0)+v k ≤ 2*B := by linarith [hvk.2.1]
        nlinarith [mul_le_mul_of_nonneg_right h hd]

private noncomputable def gb (U n : ℕ) : ℝ := Real.log ((n : ℝ) / U) / Real.log 2
private noncomputable def gG (f : ℕ → ℝ) (U : ℕ) (x : ℝ) :=
  ∑ n ∈ Finset.Ico U (2*U), f n * (min x (gb U (n+1)) - min x (gb U n))
private noncomputable def gH (f : ℕ → ℝ) (U : ℕ) (x : ℝ) :=
  gG f U (Int.fract x) - Int.fract x * gG f U 1

private theorem gridBound (f : ℕ → ℝ) (U : ℕ) (hU : 0 < U) (d : ℝ) (hd : 0 ≤ d)
    (hH : ∀ x : ℝ, |gH f U x| ≤ d) (y : ℕ) (hy : U ≤ y) (hy' : y ≤ 2*U) :
    |(∑ n ∈ Finset.Ico U y, f n) - ((y : ℝ)-U)*gG f U 1| ≤ 4*(U : ℝ)*d := by
  have hUr : (0 : ℝ) < U := by exact_mod_cast hU
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    exact h
  let b := gb U
  have hstart : b U = 0 := by simp [b, gb, hUr.ne']
  have hend : b (2*U) = 1 := by
    dsimp [b, gb]
    push_cast
    rw [show (2 : ℝ)*U/U = 2 by field_simp, div_self hlog2.ne']
  have hb {n m : ℕ} (hn : U ≤ n) (hnm : n ≤ m) : b n ≤ b m := by
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    dsimp [b, gb]
    apply div_le_div_of_nonneg_right _ hlog2.le
    apply Real.log_le_log
    · positivity
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hnm) hUr.le
  have hbstrict {n m : ℕ} (hn : U ≤ n) (hnm : n < m) : b n < b m := by
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    dsimp [b, gb]
    apply div_lt_div_of_pos_right _ hlog2
    apply Real.log_lt_log
    · positivity
    · exact div_lt_div_of_pos_right (by exact_mod_cast hnm) hUr
  have hmesh (z : ℕ) (hz : U ≤ z) (hz' : z ≤ 2*U) :
      gG f U (b z) = ∑ n ∈ Finset.Ico U z, f n * (b (n+1)-b n) := by
    change (∑ n ∈ Finset.Ico U (2*U), f n * (min (b z) (b (n+1))-min (b z) (b n))) = _
    have hsub : Finset.Ico U z ⊆ Finset.Ico U (2*U) := by
      intro n hn
      have h := Finset.mem_Ico.mp hn
      exact Finset.mem_Ico.mpr ⟨h.1, by omega⟩
    calc
      _ = ∑ n ∈ Finset.Ico U z, f n * (min (b z) (b (n+1))-min (b z) (b n)) := by
        symm
        apply Finset.sum_subset hsub
        intro n hn hnot
        have h := Finset.mem_Ico.mp hn
        have hzn : z ≤ n := by
          by_contra! hlt
          exact hnot (Finset.mem_Ico.mpr ⟨h.1,hlt⟩)
        rw [min_eq_left (hb hz (by omega : z ≤ n+1)), min_eq_left (hb hz hzn), sub_self, mul_zero]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n hn
        have h := Finset.mem_Ico.mp hn
        rw [min_eq_right (hb (by omega : U ≤ n+1) (by omega : n+1 ≤ z)),
          min_eq_right (hb h.1 h.2.le)]
  let a (n : ℕ) := b (n+1)-b n
  have haexpr (n : ℕ) (hn : U ≤ n) :
      a n = Real.log (((n : ℝ)+1)/(n : ℝ)) / Real.log 2 := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
    dsimp [a,b,gb]
    push_cast
    rw [Real.log_div (by positivity : (n : ℝ)+1 ≠ 0) hUr.ne',
      Real.log_div hnpos.ne' hUr.ne', Real.log_div (by positivity : (n : ℝ)+1 ≠ 0) hnpos.ne']
    ring
  have halower (n : ℕ) (hn : U ≤ n) (hn' : n < 2*U) :
      1/(2*(U:ℝ)) ≤ a n := by
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < n/((n:ℝ)+1) by positivity)
    rw [Real.log_div hnpos.ne' (by positivity : (n : ℝ)+1 ≠ 0)] at hlog
    have he : (n:ℝ)/((n:ℝ)+1)-1 = -1/((n:ℝ)+1) := by field_simp; ring
    rw [he, neg_div] at hlog
    have hlow : 1/((n:ℝ)+1) ≤ Real.log (((n:ℝ)+1)/(n:ℝ)) := by
      rw [Real.log_div (by positivity : (n : ℝ)+1 ≠ 0) hnpos.ne']
      linarith
    have hle : (n:ℝ)+1 ≤ 2*(U:ℝ) := by exact_mod_cast (show n+1≤2*U by omega)
    have hlow' := (one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1) hle).trans hlow
    rw [haexpr n hn]
    apply (le_div_iff₀ hlog2).2
    exact (mul_le_of_le_one_right (by positivity) hlog2le).trans hlow'
  have hamono (n : ℕ) (hn : U ≤ n) : a (n+1) ≤ a n := by
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    rw [haexpr (n+1) (by omega), haexpr n hn]
    push_cast
    apply div_le_div_of_nonneg_right _ hlog2.le
    apply Real.log_le_log
    · positivity
    · apply (div_le_div_iff₀ (by positivity : 0 < (n:ℝ)+1) hnpos).2
      nlinarith
  let μ := gG f U 1
  let w (i : ℕ) := a (U+i)
  let u (i : ℕ) := f (U+i)-μ
  let v (i : ℕ) := 1/w i
  have hwl (i : ℕ) (hi : i < U) : 1/(2*(U:ℝ)) ≤ w i := halower _ (by omega) (by omega)
  have hwp (i : ℕ) (hi : i < U) : 0 < w i := lt_of_lt_of_le (by positivity) (hwl i hi)
  have hv (i : ℕ) (hi : i < U) : 0 ≤ v i ∧ v i ≤ 2*(U:ℝ) ∧ v i*w i = 1 := by
    have hp := hwp i hi
    have h1 := (div_le_iff₀ (by positivity : 0 < 2*(U:ℝ))).1 (hwl i hi)
    refine ⟨by dsimp [v]; positivity, ?_, ?_⟩
    · dsimp [v]
      exact (div_le_iff₀ hp).2 (by rwa [mul_comm])
    · dsimp [v]
      field_simp
  have hm (i : ℕ) (hi : i+1 < U) : v i ≤ v (i+1) := by
    dsimp [v]
    apply one_div_le_one_div_of_le (hwp _ hi)
    exact hamono (U+i) (by omega)
  have htel (k : ℕ) : (∑ i ∈ Finset.range k, w i) = b (U+k) := by
    induction k with
    | zero => simpa using hstart.symm
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change b (U+k) + (b (U+k+1)-b (U+k)) = b (U+(k+1))
      rw [← Nat.add_assoc]
      ring
  have hweighted (k : ℕ) (hk : k ≤ U) :
      (∑ i ∈ Finset.range k, w i*u i) = gG f U (b (U+k)) - b (U+k)*μ := by
    rw [hmesh (U+k) (by omega) (by omega), Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel_left]
    calc
      _ = (∑ i ∈ Finset.range k, f (U+i)*w i) - μ*(∑ i ∈ Finset.range k, w i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [u]
        ring
      _ = _ := by rw [htel, mul_comm μ (b (U+k))]
  have hp (k : ℕ) (hk : k ≤ U) : |∑ i ∈ Finset.range k, w i*u i| ≤ d := by
    rw [hweighted k hk]
    by_cases he : k = U
    · rw [he, show U+U=2*U by omega, hend]
      simpa [μ] using hd
    · have hb0 : 0 ≤ b (U+k) := by rw [← hstart]; exact hb (by omega) (by omega)
      have hb1 : b (U+k) < 1 := by rw [← hend]; exact hbstrict (by omega) (by omega)
      have hh := hH (b (U+k))
      unfold gH at hh
      rw [Int.fract_eq_self.mpr ⟨hb0,hb1⟩] at hh
      exact hh
  have hf := abelBound w u v U d (2*(U:ℝ)) hd (by positivity) hv hm hp (y-U) (by omega)
  have hEq : (∑ i ∈ Finset.range (y-U), u i) =
      (∑ n ∈ Finset.Ico U y, f n)-((y:ℝ)-U)*μ := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_Ico_eq_sum_range, Nat.cast_sub hy]
  rw [hEq] at hf
  exact hf.trans_eq (by ring)

end GridWeightAux

theorem Conjectures.Collatz.GridRemoveLogWeight : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let f : ℕ → ℕ → ℝ := fun t n => if R n t then 1 else 0; let V : ℕ → ℕ → ℕ := fun t U => cnt (5 * U) (fun i => f t (U + i + 1) ≠ f t (U + i)); let b : ℕ → ℕ → ℝ := fun U n => Real.log ((n : ℝ) / U) / Real.log 2; let G : ℕ → ℕ → ℝ → ℝ := fun t U x => ∑ n ∈ Finset.Ico U (2 * U), f t n * (min x (b U (n + 1)) - min x (b U n)); let H : ℕ → ℕ → ℝ → ℝ := fun t U x => G t U (Int.fract x) - Int.fract x * G t U 1; ∀ t U : ℕ, 0 < U → ∀ d : ℝ, 0 ≤ d → (∀ x : ℝ, |H t U x| ≤ d) → ∀ y : ℕ, U ≤ y → y ≤ 2 * U → |(∑ n ∈ Finset.Ico U y, f t n) - ((y : ℝ) - U) * G t U 1| ≤ 4 * U * d)) := by
  classical
  intro T Tn cnt R f V b G H t U hU d hd hH y hy hy'
  exact GridWeightAux.gridBound (f t) U hU d hd hH y hy hy' 
