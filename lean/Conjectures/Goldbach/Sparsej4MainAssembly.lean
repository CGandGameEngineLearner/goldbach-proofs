import Mathlib

private theorem dyad : (∀ (s : Finset ℕ) (x : ℕ → ℝ) (v C : ℝ), 0 < v → v ≤ 1 → 0 ≤ C →
  let f := fun t : ℝ => t^(1/5 : ℝ) * Real.log (3/t)^(4/5 : ℝ)
  (∀ i : ℕ, ∑ j ∈ s with v/2^(i+1) < |x j| ∧ |x j| ≤ v/2^i, x j^2 ≤ C * f (v/2^i)) →
  ∑ j ∈ s with |x j| ≤ v, x j^2 ≤ C * f v / (1-(1/2:ℝ)^(1/5:ℝ))^2) := by
  classical
  intro s x v C hv hv' hC f H
  let q := (1/2:ℝ)^(1/5:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let L := Real.log (3/v)
  have hl : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hv]; linarith)
  have hL : 0 < L := lt_of_lt_of_le (Real.log_pos (by norm_num)) hl
  have hfv : 0 ≤ f v := by change 0 ≤ v^(_ : ℝ) * L^(_ : ℝ); positivity
  have hfi (i : ℕ) : f (v/2^i) ≤ f v * (i+1 : ℝ) * q^i := by
    have eq : Real.log (3 / (v / 2^i)) = L + (i:ℝ) * Real.log 2 := by
      rw [show 3 / (v / 2^i) = (3/v)*2^i by field_simp, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have ei : (v / 2^i)^(1/5 : ℝ) = v^(1/5:ℝ)*q^i := by
      rw [show v / 2^i = v*(1/2)^i by rw [one_div,inv_pow,div_eq_mul_inv],Real.mul_rpow hv.le (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2), mul_comm (i:ℝ) (1/5),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    have hb : (L + (i:ℝ)*Real.log 2)^(4/5:ℝ) ≤ ((i:ℝ)+1) * L^(4/5:ℝ) := by
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc
        _ ≤ (((i:ℝ)+1)*L)^(4/5:ℝ) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        _ ≤ _ := by
          rw [Real.mul_rpow (by positivity) hL.le]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by simp) (by norm_num)) (by positivity)
    dsimp only [f]
    rw [ei,eq]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ v^(1/5:ℝ)*q^i)).trans_eq (by unfold L; ring)
  let P (i : ℕ) := q^i * (1 + i*(1-q)) / (1-q)^2
  have step (i : ℕ) : P i - P (i+1) = ((i:ℝ)+1) * q^i := by
    dsimp [P];push_cast;rw [pow_succ];field_simp [sub_ne_zero.mpr hq'.ne'];ring
  let T (i : ℕ) := ∑ j ∈ s with |x j| ≤ v/2^i, x j^2
  have mon (i : ℕ) : T i ≤ C*f v*(P i - P (i+1)) + T (i+1) := by
    have hs : v / 2^(i+1) ≤ v / 2^i := by rw [pow_succ];gcongr; nlinarith [show (0:ℝ)<2^i by positivity]
    have e := Finset.sum_filter_add_sum_filter_not (s.filter (fun j => |x j| ≤ v/2^i)) (fun j => v/2^(i+1) < |x j|) (fun j => x j ^ 2)
    have aux (j : ℕ) : (|x j| ≤ v/2^i ∧ |x j| ≤ v/2^(i+1)) ↔ |x j| ≤ v/2^(i+1) := ⟨And.right, fun h => ⟨h.trans hs,h⟩⟩
    simp only [Finset.filter_filter,not_lt,aux] at e
    dsimp only [T]
    rw [← e]
    apply add_le_add_left
    rw [step]
    simp_rw [and_comm (a := |x _| ≤ _)]
    exact (H i).trans ((mul_le_mul_of_nonneg_left (hfi i) hC).trans_eq (by ring))
  have many (i : ℕ) : T 0 ≤ C*f v*(P 0 - P i) + T i := by
    induction i with
    | zero => simp
    | succ i ih => linarith only [ih,mon i]
  have enough (t : Finset ℕ) : ∃ n : ℕ, ∀ i ≥ n, ∀ j ∈ t, |x j| ≤ v/2^i → x j = 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert j t _ ih =>
      obtain ⟨n,hn⟩ := ih
      by_cases he : x j = 0
      · exact ⟨n, fun i hi k hk hk' => by rcases Finset.mem_insert.mp hk with rfl | hk; exact he; exact hn i hi k hk hk'⟩
      obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (v / |x j|) (by norm_num : (1:ℝ)<2)
      refine ⟨max n m, fun i hi k hk hk' => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hk
      · have lt := hm.trans_le (pow_le_pow_right₀ (by norm_num) (le_of_max_le_right hi))
        rw [div_lt_iff₀ (abs_pos.mpr he)] at lt
        rw [le_div_iff₀ (by positivity)] at hk'
        linarith
      · exact hn i (le_of_max_le_left hi) k hk hk'
  obtain ⟨n,hn⟩ := enough s
  have ht : T n = 0 := Finset.sum_eq_zero (by
    intro j hj
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hj
    simp [hn n le_rfl j a b])
  have pp : 0 ≤ P n := by unfold P;have := sub_pos.mpr hq';positivity
  have h := many n
  rw [ht,add_zero] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ pp) (mul_nonneg hC hfv))
  simpa [T,P,q,div_eq_mul_inv,mul_assoc] using hh

theorem Conjectures.Goldbach.Sparsej4MainAssembly : (∀ (s : Finset ℕ) (b : Finset ℕ) (F : ℕ → ℕ → ℝ) (a x y u w R main tail : ℕ → ℝ) (v C : ℝ),
  0 < v → v ≤ 1 → 0 ≤ C →
  let rate : ℝ → ℝ := fun t => t ^ (1 / 5 : ℝ) * Real.log (3 / t) ^ (4 / 5 : ℝ)
  let decay : ℝ := (1 / 2 : ℝ) ^ (1 / 5 : ℝ)
  let loss : ℝ := 6 * C / (1 - decay) ^ 2 + 4 * C
  (∀ i : ℕ, ∑ j ∈ b with v / 2 ^ (i + 1) < |x j| ∧ |x j| ≤ v / 2 ^ i, x j ^ 2 ≤ C * rate (v / 2 ^ i)) →
  (∀ j ∈ b, |x j| ≤ v) →
  (∀ i : ℕ, ∑ j ∈ b with v / 2 ^ (i + 1) < |y j| ∧ |y j| ≤ v / 2 ^ i, y j ^ 2 ≤ C * rate (v / 2 ^ i)) →
  (∀ j ∈ b, |y j| ≤ v) →
  (∑ j ∈ b, u j ≤ C * rate v / (1 - decay) ^ 2) →
  (∑ j ∈ b, w j ≤ C * rate v / (1 - decay) ^ 2) →
  (∀ j ∈ b, a j ^ 2 ≤ x j * y j + u j + w j) →
  (∀ j ∈ b, ∀ k ∈ b, ∑ i ∈ s, F i j * F i k = if j = k then (s.card : ℝ) else 0) →
  (∀ i ∈ s, R i - main i = (∑ j ∈ b, a j * F i j) + tail i) →
  (∑ i ∈ s, tail i ^ 2 ≤ (s.card : ℝ) * (2 * C * rate v)) →
  (∑ i ∈ s, (R i - main i) ^ 2 ≤ (s.card : ℝ) * (loss * rate v)) ∧
  (∀ ε : ℝ, 0 < ε → (((s.filter fun i => ε ≤ |R i - main i|).card : ℝ) ≤ (s.card : ℝ) * (loss * rate v) / ε ^ 2))) := by
  classical
  intro s b F a x y u w R main tail v C hv hv' hC rate decay loss hx hx' hy hy' hu hw ha hF hR ht
  have dx := dyad b x v C hv hv' hC hx
  have dy := dyad b y v C hv hv' hC hy
  rw [Finset.filter_true_of_mem hx'] at dx
  rw [Finset.filter_true_of_mem hy'] at dy
  let M := C * rate v / (1-decay)^2
  change (∑ j ∈ b, x j ^ 2) ≤ M at dx
  change (∑ j ∈ b, y j ^ 2) ≤ M at dy
  change (∑ j ∈ b, u j) ≤ M at hu
  change (∑ j ∈ b, w j) ≤ M at hw
  have aa : ∑ j ∈ b, a j ^ 2 ≤ 3*M := by
    have hs := Finset.sum_le_sum (s := b) (f := fun j => a j ^ 2)
      (g := fun j => (x j ^ 2 + y j ^ 2)/2 + u j + w j)
      (fun j hj => by nlinarith [ha j hj, sq_nonneg (x j - y j)])
    simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hs
    linarith
  let Z (i : ℕ) := ∑ j ∈ b, a j * F i j
  have zz : ∑ i ∈ s, Z i ^ 2 = (s.card : ℝ) * ∑ j ∈ b, a j ^ 2 := by
    dsimp only [Z]
    simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
    simp_rw [show ∀ i k, a j * F i j * (a k * F i k) = a j * a k * (F i j * F i k) from fun _ _ => by ring, ← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [hF j hj j hj,if_pos rfl];ring
    · intro k hk ne
      rw [hF j hj k hk,if_neg ne.symm,mul_zero]
  have hh : ∑ i ∈ s, (R i - main i)^2 ≤ (s.card : ℝ) * (loss * rate v) := by
    have hh := Finset.sum_le_sum (s := s) (f := fun i => (R i - main i)^2)
      (g := fun i => 2 * Z i^2 + 2 * tail i^2) (fun i hi => by
        rw [hR i hi]
        change (Z i + tail i)^2 ≤ _
        nlinarith [sq_nonneg (Z i - tail i)])
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,zz] at hh
    have hh' := mul_le_mul_of_nonneg_left aa (Nat.cast_nonneg (α := ℝ) s.card)
    dsimp only [loss, M] at *
    simp only [div_eq_mul_inv] at *
    linarith only [ht,hh,hh']
  refine ⟨hh, fun ε he => (le_div_iff₀ (by positivity : 0 < ε^2)).mpr ?_⟩
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ hh
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun i => ε ≤ |R i - main i|) s) (fun i _ _ => sq_nonneg (R i - main i)))
  apply Finset.sum_le_sum
  intro i hi
  simpa using pow_le_pow_left₀ he.le (Finset.mem_filter.mp hi).2 2
