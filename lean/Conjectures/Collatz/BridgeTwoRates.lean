import Conjectures.Collatz.BandLogRounding
import Conjectures.Collatz.BridgeMassCutoff

/- SPDX-License-Identifier: Apache-2.0
Adapted logarithmic telescoping, correction and orbit cutoff from newkingbol,
Conjectures.Collatz.BridgeMassCutoff (87f5c5f15). We compare the two
different truncation scales by BandLogRounding. -/
open Finset
namespace RateCompare
private noncomputable def inc (z : ℕ) : ℝ := Real.log ((3 * (z : ℝ) + 1) / (3 * (z : ℝ)))

private theorem correction (S : Finset ℕ) (m : ℕ) (hm : 3 ≤ m)
    (hs : ∀ z ∈ S, m ≤ z ∧ z % 2 = 1) :
    (∑ z ∈ S, (1 / (3 * (z : ℝ)) - inc z)) ≤ 1 / (8 * (m : ℝ)) := by
  induction S using Finset.induction_on_min generalizing m with
  | empty => rw [sum_empty]; positivity
  | insert a S lt ih =>
    obtain ⟨ma, odd⟩ := hs a (mem_insert_self _ _)
    have tail := ih (a+2) (by omega) (by
      intro z hz
      have hz' := hs z (mem_insert_of_mem hz)
      have := lt z hz
      omega)
    push_cast at tail
    have ap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have lo : 1 / (3 * (a : ℝ) + 1) ≤ inc a := by
      unfold inc
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      field_simp
      linarith
    have diff : 1 / (3 * (a : ℝ)) - 1 / (3 * (a : ℝ) + 1) ≤
        1 / (8 * (a : ℝ)) - 1 / (8 * ((a : ℝ)+2)) := by
      field_simp
      linarith only [show (3 : ℝ) ≤ a by exact_mod_cast (show 3 ≤ a by omega)]
    have mono : 1 / (8 * (a : ℝ)) ≤ 1 / (8 * (m : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    rw [sum_insert (fun ha => (lt_irrefl a) (lt a ha))]
    linarith only [lo, diff, tail, mono]

private theorem floor_bound (z k h b : ℕ) (hz : 0 < z) (hk : 0 < k)
    (hh : 0 < h) (hb : 0 < b) :
    let v := (8*k*h)/(3*b*z)
    let u := (b : ℝ) / (8 * (k : ℝ) * (h : ℝ))
    u * (v : ℝ) ≤ 1 / (3 * (z : ℝ)) ∧ inc z ≤ u * (v : ℝ) + u := by
  intro v u
  have left : (v : ℝ) * (3 * (b : ℝ) * z) ≤ 8 * (k : ℝ) * h := by
    exact_mod_cast Nat.div_mul_le_self (8*k*h) (3*b*z)
  have right : 8 * (k : ℝ) * h < (v : ℝ) * (3 * (b : ℝ) * z) + 3 * (b : ℝ) * z := by
    exact_mod_cast (Nat.lt_div_mul_add (a := 8*k*h) (b := 3*b*z) (by positivity))
  constructor
  · unfold u
    field_simp
    linarith only [left]
  · unfold inc u
    refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
    field_simp
    linarith only [right]

private theorem log_step (u v : ℕ) (hu : 0 < u)
    (hv : v = if u % 2 = 0 then u / 2 else (3 * u + 1) / 2) :
    Real.log (v : ℝ) - Real.log (u : ℝ) + Real.log 2 =
      if u % 2 = 1 then Real.log 3 + inc u else 0 := by
  have h : (0 : ℝ) < u := by exact_mod_cast hu
  by_cases he : u % 2 = 0
  · rw [ite_eq_left he] at hv
    rw [ite_eq_right (show u % 2 ≠ 1 by omega)]
    have eq : (v : ℝ) = (u : ℝ) / 2 := by
      rw [eq_div_iff (by norm_num)]
      exact_mod_cast (show v * 2 = u by omega)
    rw [eq, Real.log_div (by positivity) (by norm_num)]
    ring
  · rw [ite_eq_right he] at hv
    rw [ite_eq_left (show u % 2 = 1 by omega)]
    have eq : (v : ℝ) = (3 * (u : ℝ) + 1) / 2 := by
      rw [eq_div_iff (by norm_num)]
      exact_mod_cast (show v * 2 = 3 * u + 1 by omega)
    unfold inc
    rw [eq, Real.log_div (by positivity) (by norm_num),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    ring


private theorem orbit_limit (T : ℕ → ℕ) (X : ℕ → ℕ → ℕ)
    (defT : ∀ y, T y = if y % 2 = 0 then y / 2 else (3*y+1)/2)
    (zero : ∀ y, X 0 y = y) (step : ∀ n y, X (n+1) y = T (X n y))
    (H : ℕ)
    (cutoff : ∀ h, H ≤ h → 3 ≤ h → h % 4 = 3 → ∀ n,
      0 < n → X n (T h) = h → (∀ i < n, h < X i (T h)) → False) :
    ∃ M : ℕ, ∀ x k : ℕ, 1 ≤ x → 0 < k → X k x = x → x ≤ M := by
  classical
  have add (i j x : ℕ) : X (i+j) x = X j (X i x) := by
    induction j with
    | zero => rw [Nat.add_zero, zero]
    | succ j ih => rw [Nat.add_succ, step, ih, step]
  have periodic (h : ℕ) :
      ∃ B : ℕ, (∃ k, 0 < k ∧ X k h = h) → ∀ i, X i h ≤ B := by
    by_cases ret : ∃ k, 0 < k ∧ X k h = h
    · obtain ⟨k,hk,eq⟩ := ret
      refine ⟨(range k).sup (fun j => X j h), fun _ i => ?_⟩
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        by_cases hi : i < k
        · exact le_sup (f := fun j => X j h) (mem_range.mpr hi)
        · have shift := add k (i-k) h
          rw [show k+(i-k) = i by omega, eq] at shift
          exact shift.le.trans (ih (i-k) (by omega))
    · exact ⟨0, fun r => (ret r).elim⟩
  choose B bound using periodic
  refine ⟨(range (H+3)).sup B, ?_⟩
  intro z k hz hk returnZ
  have pos (i : ℕ) : 0 < X i z := by
    induction i with
    | zero => rw [zero]; exact hz
    | succ i ih => rw [step, defT]; split <;> omega
  have somePoint : ∃ h : ℕ, ∃ i, X i z = h := ⟨z, 0, zero z⟩
  let h := Nat.find somePoint
  obtain ⟨i,hi⟩ : ∃ i, X i z = h := Nat.find_spec somePoint
  have least (j : ℕ) : h ≤ X j z := Nat.find_min' somePoint ⟨j, rfl⟩
  have hp : 0 < h := hi ▸ pos i
  have ret : X k h = h := by
    rw [← hi, ← add, Nat.add_comm i k, add, returnZ]
  have lower (j : ℕ) : h ≤ X j h := by
    have eq := add i j z
    rw [hi] at eq
    exact (least (i+j)).trans eq.le
  have small : h < H+3 := by
    by_contra! big
    have h1 := lower 1
    have h2 := lower 2
    rw [step, zero] at h1
    rw [step, step, zero] at h2
    have odd : h % 2 = 1 := by
      rw [defT] at h1
      split at h1 <;> omega
    have val : T h = (3*h+1)/2 := by rw [defT, ite_eq_right (by omega)]
    have hm : h % 4 = 3 := by
      rw [defT (T h), val] at h2
      split at h2 <;> omega
    have start (j : ℕ) : X (1+j) h = X j (T h) := by rw [add, step, zero]
    have hits : ∃ n : ℕ, X n (T h) = h := by
      refine ⟨k-1, ?_⟩
      rw [← start, show 1+(k-1) = k by omega, ret]
    let n := Nat.find hits
    have hn : X n (T h) = h := Nat.find_spec hits
    have np : 0 < n := by
      by_contra! h0
      rw [show n = 0 by omega, zero] at hn
      omega
    apply cutoff h (by omega) (by omega) hm n np hn
    intro j hj
    have hj' := lower (1+j)
    rw [start] at hj'
    exact lt_of_le_of_ne hj' (Ne.symm (Nat.find_min hits hj))
  have repeatZ (a : ℕ) : X (a*k) z = z := by
    induction a with
    | zero => rw [zero_mul, zero]
    | succ a ih => rw [Nat.succ_mul, add, ih, returnZ]
  have back : X (i*k-i) h = z := by
    have ik : i ≤ i*k := Nat.le_mul_of_pos_right i hk
    have eq := add i (i*k-i) z
    rw [Nat.add_sub_of_le ik, repeatZ, hi] at eq
    exact eq.symm
  have hb := bound h ⟨k,hk,ret⟩ (i*k-i)
  rw [back] at hb
  exact hb.trans (le_sup (f := B) (mem_range.mpr small))


private theorem co1 (x y l : ℝ) (hl : 1 ≤ l) (hc : |x-y| ≤ 3/16) :
    1/(1+16*y^2) ≤ 4*l^2*(1/(1+16*(l*x)^2)) := by
  have he : (x-y)^2 ≤ (3/16:ℝ)^2 := by rw [← sq_abs (x-y)]; gcongr
  have h2 : 1 + 16*x^2 ≤ 4*(1+16*y^2) := by nlinarith only [he,sq_nonneg (x-2*y),sq_nonneg y]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg l),show 1 ≤ l^2 by nlinarith]

private theorem co2 (x y l : ℝ) (hc : |x-y| ≤ 3/16) (h0 : 1/(1+16*y^2) ≤ 1/2) :
    l^2*(1/(1+16*(l*x)^2)) ≤ 32*(1/(1+16*y^2)) := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h0
  have hy : 1/4 ≤ |y| := by nlinarith [sq_abs y,abs_nonneg y]
  have t := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at t
  have hxy : |y| ≤ 4*|x| := by linarith
  have hs : y^2 ≤ 16*x^2 := by
    nlinarith only [sq_abs x,sq_abs y,mul_self_le_mul_self (abs_nonneg y) hxy]
  have h2 : 1+16*y^2 ≤ 32*(16*x^2) := by nlinarith
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg l)]

end RateCompare
open RateCompare

set_option maxHeartbeats 1800000 in
theorem Conjectures.Collatz.BridgeTwoRates : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let L : ℕ → ℕ := fun h => Nat.log 2 h + 1;
    let Arc : ℕ → ℕ → ℕ → Prop := fun h x n =>
      h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X x n = h ∧ (∀ i < n, h < X x i);
    let R : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t =>
      ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2);
    let O : ℕ × ℕ → Finset ℕ := fun z =>
      (Finset.range (z.2 + 1)).filter (fun i => X z.1 i % 2 = 1);
    let Z : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z =>
      let s := h ^ 20
      let q := ∑ i ∈ O z, s / (3 * X z.1 i)
      (h : ℝ) * (((O z).card : ℝ) * Real.log 3 + (q : ℝ) / (s : ℝ) -
        (a z.1 : ℝ) * Real.log 2);
    let M : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
      ∑ z ∈ R h t, 1 / (1 + 16 * ((L h : ℝ) * Z h a z) ^ 2);
    let Van : (ℕ → ℕ → (ℕ → ℕ) → ℝ) → Prop := fun f =>
      ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 →
        ∀ (t : ℕ) (a : ℕ → ℕ), f h t a ≤ ε;
    let M₀ : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
      ∑ z ∈ R h t,
        let k := (O z).card
        let s := 8 * k * h
        let q := ∑ i ∈ O z, s / (3 * X z.1 i)
        let d := (h : ℝ) * ((k : ℝ) * Real.log 3 + (q : ℝ) / (s : ℝ) - (a z.1 : ℝ) * Real.log 2)
        1 / (1 + 16 * d ^ 2);
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    ((Van M ↔ F) ∧ (Van (fun h t a => (L h : ℝ) ^ 2 * M h t a) ↔ Van M₀)))) := by
  classical
  intro T Y L Arc R O' Z M Van M₀ F
  let X (i x : ℕ) := Y x i
  have step (i x : ℕ) : X (i+1) x = T (X i x) := Function.iterate_succ_apply' T i x
  let O (x n : ℕ) := O' (x,n)
  let s₀ (h : ℕ) (z : ℕ × ℕ) := 8 * (O' z).card * h
  let Z₀ (h : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ) :=
    (h:ℝ) * (((O' z).card:ℝ)*Real.log 3 + ((∑ i ∈ O' z, s₀ h z / (3 * Y z.1 i) : ℕ):ℝ) /
      (s₀ h z : ℝ) - (a z.1:ℝ) * Real.log 2)
  let W₀ (h : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ) := 1/(1+16*(Z₀ h a z)^2)
  let W (h : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ) := 1/(1+16*((L h:ℝ)*Z h a z)^2)
  have cut : F ↔ ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 →
      ∀ (t : ℕ) (a : ℕ → ℕ), M₀ h t a ≤ 1/2 := by
    have old := Conjectures.Collatz.BridgeMassCutoff
    have e (i x : ℕ) : Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i = X i x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [step]; exact congrArg T ih
    dsimp only at old
    dsimp only [T] at e
    simp only [e,Nat.cast_one,one_mul,mul_one] at old
    dsimp only [F,M₀]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact old
  obtain ⟨H, small⟩ := Conjectures.Collatz.BandLogRounding 1 (1/16) (by norm_num)
  have close (h x n : ℕ) (a : ℕ → ℕ) (above : H ≤ h) (hh : 3 ≤ h) (hm : h % 4 = 3)
      (arc : Arc h x n) :
      |Z h a (x,n) - Z₀ h a (x,n)| ≤ 3/16 ∧
      (2*x = 3*h+1 → a x = n+1 → |(L h:ℝ)*Z h a (x,n)| ≤ 1/16) := by
    obtain ⟨hx, _, _, _, endx, first⟩ := arc
    change X n x = h at endx
    have hh' : 0 < h := by omega
    have ge (i : ℕ) (hi : i ≤ n) : h ≤ X i x := by
      rcases hi.eq_or_lt with rfl | hi
      · exact endx.ge
      · exact (first i hi).le
    have mem (i : ℕ) (hi : i ∈ O x n) : i ≤ n ∧ X i x % 2 = 1 := by
      exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1),(mem_filter.mp hi).2⟩
    have unique (i j : ℕ) (ij : i < j) (jn : j ≤ n) (eq : X i x = X j x) : False := by
      have shift (d : ℕ) : X (i+d) x = X (j+d) x := by
        induction d with
        | zero => exact eq
        | succ d ih => rw [Nat.add_succ,Nat.add_succ,step,step,ih]
      have eq' := shift (n-j)
      rw [show j+(n-j) = n by omega, endx] at eq'
      exact (first (i+(n-j)) (by omega)).ne eq'.symm
    have inj : Set.InjOn (fun i => X i x) ↑(O x n) := by
      intro i hi j hj eq
      rcases lt_trichotomy i j with hlt|heq|hgt
      · exact (unique i j hlt (mem j hj).1 eq).elim
      · exact heq
      · exact (unique j i hgt (mem i hi).1 eq.symm).elim
    have corr := correction ((O x n).image (fun i => X i x)) h hh (by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact ⟨ge i (mem i hi).1, (mem i hi).2⟩)
    rw [sum_image inj, sum_sub_distrib] at corr
    have logId :
        (∑ i ∈ range (n+1), (Real.log (X (i+1) x : ℝ) - Real.log (X i x : ℝ) + Real.log 2)) =
        ∑ i ∈ O x n, (Real.log 3 + inc (X i x)) := by
      dsimp only [O,O']
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      have hi' := ge i (Nat.le_of_lt_succ (mem_range.mp hi))
      exact log_step (X i x) (X (i+1) x) (by omega) (step i x)
    rw [sum_add_distrib, sum_range_sub (fun i => Real.log (X i x : ℝ)),
        sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at logId
    have endl : Real.log (X (n+1) x : ℝ) = Real.log (3 * (h : ℝ) + 1) - Real.log 2 := by
      have last : X (n+1) x = T h := by rw [step,endx]
      have eq : (X (n+1) x : ℝ) = (3 * (h : ℝ) + 1) / 2 := by
        rw [last, eq_div_iff (by norm_num)]
        exact_mod_cast (show T h * 2 = 3 * h + 1 by unfold T; split <;> omega)
      rw [eq, Real.log_div (by positivity) (by norm_num)]
    rw [endl, show X 0 x = x by rfl] at logId
    let k := (O x n).card
    let v (i : ℕ) := (8*k*h)/(3*X i x)
    let u := 1 / (8 * (k : ℝ) * (h : ℝ))
    have hk : 0 < k := card_pos.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr (by omega),by
      change X n x % 2 = 1; rw [endx]; omega⟩⟩
    have per (i : ℕ) (hi : i ∈ O x n) :
        u * (v i : ℝ) ≤ 1 / (3 * (X i x : ℝ)) ∧ inc (X i x) ≤ u * (v i : ℝ) + u := by
      simpa only [mul_one, Nat.cast_one] using
        floor_bound (X i x) k h 1 (hh'.trans_le (ge i (mem i hi).1)) hk hh' (by decide)
    have lower := sum_le_sum (s := O x n) (fun i hi => (per i hi).1)
    have upper := sum_le_sum (s := O x n) (fun i hi => (per i hi).2)
    have uf : ((O x n).card : ℝ) * u = 1 / (8 * (h : ℝ)) := by
      change (k : ℝ) * u = _
      unfold u
      field_simp
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, uf] at upper
    let d := (∑ i ∈ O x n, inc (X i x))
    let d0 := ∑ i ∈ O x n, u * (v i : ℝ)
    let d1 := ((∑ i ∈ O x n, h^20/(3*X i x) : ℕ):ℝ)/(h:ℝ)^20
    have b0 : |(h:ℝ)*(d-d0)| ≤ 1/8 := by
      rw [abs_mul, abs_of_pos (show (0:ℝ)<h by positivity), ← le_div_iff₀' (by positivity)]
      rw [show (1/8:ℝ)/(h:ℝ) = 1/(8*h) by field_simp,abs_le]
      unfold d d0
      constructor <;> linarith only [upper, lower, corr]
    have hS : Set.InjOn (Y x) (Set.Iic n) := by
      intro i hi j hj eq
      rcases lt_trichotomy i j with hlt|heq|hgt
      · exact (unique i j hlt hj eq).elim
      · exact heq
      · exact (unique j i hgt hi eq.symm).elim
    have b1 : (L h:ℝ) * |(h:ℝ)*(d-d1)| ≤ 1/16 := by
      have b := small h x n above hh' (by omega) hS (O x n)
        (fun i hi => ⟨(mem i hi).1,ge i (mem i hi).1⟩)
      have ee : d = ∑ i ∈ O x n, Real.log (1 + 1/(3*(Y x i:ℝ))) := by
        apply sum_congr rfl
        intro i hi
        have hi' := hh'.trans_le (ge i (mem i hi).1)
        unfold inc
        change Real.log _ = Real.log (1+1/(3*(X i x:ℝ)))
        congr 1
        field_simp
      rw [abs_mul, abs_of_pos (show (0:ℝ)<h by positivity), ← mul_assoc, ee]
      rw [pow_one] at b
      exact b
    have b2 : |(h:ℝ)*(d-d1)| ≤ 1/16 :=
      le_trans (le_mul_of_one_le_left (abs_nonneg _) (show (1:ℝ) ≤ L h by exact_mod_cast Nat.succ_pos _)) b1
    have z0 : Z₀ h a (x,n) = h * (((O x n).card:ℝ)*Real.log 3 + d0 - (a x:ℝ)*Real.log 2) := by
      unfold d0
      rw [← mul_sum, ← Nat.cast_sum]
      dsimp only [Z₀,s₀]
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      change (h:ℝ) * (_ + ((∑ i ∈ O x n, v i:ℕ):ℝ)/(8*(k:ℝ)*h) - _) = _
      unfold u
      ring
    have z1 : Z h a (x,n) = h * (((O x n).card:ℝ)*Real.log 3 + d1 - (a x:ℝ)*Real.log 2) := by
      dsimp only [Z,d1]
      rw [Nat.cast_pow]
    rw [z0,z1]
    constructor
    · rw [abs_le] at b0 b2 ⊢
      constructor <;> linarith only [b0,b2]
    · intro e ea
      have ee : (3*(h:ℝ)+1) = 2*(x:ℝ) := by exact_mod_cast e.symm
      have xpos : 0 < x := by omega
      rw [ee,Real.log_mul (by norm_num) (by positivity)] at logId
      have lc : ((O x n).card:ℝ)*Real.log 3 + d1 - (a x:ℝ)*Real.log 2 = -(d-d1) := by
        rw [ea]
        unfold d
        linarith only [logId]
      rw [lc,mul_neg,mul_neg,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact b1
  have below (h t : ℕ) (a : ℕ → ℕ) (hH : H ≤ h) (hh : 3 ≤ h) (hm : h % 4 = 3) :
      M₀ h t a ≤ 4*((L h:ℝ)^2*M h t a) := by
    change (∑ z ∈ R h t, W₀ h a z) ≤ 4*((L h:ℝ)^2*(∑ z ∈ R h t, W h a z))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    rintro ⟨x,n⟩ hz
    rw [← mul_assoc]
    exact co1 _ _ (L h) (by exact_mod_cast Nat.succ_pos _) (close h x n a hH hh hm (mem_filter.mp hz).2).1
  have aboveBd (h t : ℕ) (a : ℕ → ℕ) (hH : H ≤ h) (hh : 3 ≤ h) (hm : h % 4 = 3)
      (hm0 : M₀ h t a ≤ 1/2) : (L h:ℝ)^2*M h t a ≤ 32*M₀ h t a := by
    change (L h:ℝ)^2*(∑ z ∈ R h t, W h a z) ≤ 32*(∑ z ∈ R h t, W₀ h a z)
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    rintro ⟨x,n⟩ hz
    have single : W₀ h a (x,n) ≤ 1/2 :=
      (single_le_sum (f := W₀ h a) (fun z _ => by unfold W₀; positivity) hz).trans hm0
    exact co2 _ _ (L h) (close h x n a hH hh hm (mem_filter.mp hz).2).1 single
  constructor
  · constructor
    · intro van
      obtain ⟨H1,small1⟩ := van (1/2) (by norm_num)
      apply orbit_limit T X (fun _ => rfl) (fun _ => rfl) step (max H H1)
      intro h hH hh hm n np endx first
      have facts : h < T h ∧ T h < 2*h ∧ T h % 2 = 1 ∧ 2 * T h = 3*h+1 := by
        unfold T
        split <;> omega
      obtain ⟨hx, hx', odd, eq⟩ := facts
      have arc : Arc h (T h) n := ⟨hx,hx',odd,np,endx,first⟩
      have mem : (T h,n) ∈ R h n := by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioo.mpr ⟨hx,hx'⟩, mem_Icc.mpr ⟨np,le_rfl⟩⟩, arc⟩
      let a : ℕ → ℕ := fun _ => n+1
      have e := (close h (T h) n a (by omega) hh hm arc).2 eq rfl
      have large : 1/2 < W h a (T h,n) := by
        unfold W
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith only [sq_abs ((L h:ℝ)*Z h a (T h,n)),mul_self_le_mul_self (abs_nonneg _) e]
      have term : W h a (T h,n) ≤ ∑ z ∈ R h n, W h a z :=
        single_le_sum (f := W h a) (fun z _ => by unfold W; positivity) mem
      exact large.not_ge (term.trans (small1 h (by omega) hh hm n a))
    · intro hf
      obtain ⟨H1,small1⟩ := cut.mp hf
      intro ε he
      obtain ⟨k,hk⟩ := exists_nat_gt (16/ε)
      refine ⟨max H (max H1 (2^k)),?_⟩
      intro h hH hh hm t a
      have hp : k ≤ L h := (Nat.le_log_of_pow_le (by decide) (by omega : 2^k ≤ h)).trans (Nat.le_succ _)
      have l : (k:ℝ) ≤ L h := by exact_mod_cast hp
      have e : 16 < ε * (L h:ℝ) := by
        rw [div_lt_iff₀' he] at hk
        exact hk.trans_le (mul_le_mul_of_nonneg_left l he.le)
      have bd := small1 h (by omega) hh hm t a
      have v := aboveBd h t a (by omega) hh hm bd
      have hl : (1:ℝ) ≤ L h := by exact_mod_cast Nat.succ_pos _
      apply le_of_mul_le_mul_left _ (show 0 < (L h:ℝ)^2 by positivity)
      nlinarith only [e,v,bd,mul_le_mul_of_nonneg_left (show (L h:ℝ) ≤ (L h:ℝ)^2 by nlinarith) he.le]
  · constructor
    · intro van ε he
      obtain ⟨H1,small1⟩ := van (ε/4) (by positivity)
      refine ⟨max H H1,?_⟩
      intro h hH hh hm t a
      have e := small1 h (by omega) hh hm t a
      exact (below h t a (by omega) hh hm).trans (by linarith only [e])
    · intro van ε he
      obtain ⟨H1,small1⟩ := van (min (ε/32) (1/2)) (by positivity)
      refine ⟨max H H1,?_⟩
      intro h hH hh hm t a
      have e := le_min_iff.mp (small1 h (by omega) hh hm t a)
      exact (aboveBd h t a (by omega) hh hm e.2).trans (by linarith only [e.1])
