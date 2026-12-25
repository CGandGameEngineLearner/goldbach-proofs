import Mathlib
import Conjectures.Collatz.PeakLog
import Conjectures.Collatz.PeakHarmonic
import Conjectures.Collatz.PeakPoints

private def T0 (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def X0 : ℕ → ℕ → ℕ := fun t x =>
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => T0 y) t

private def O0 : ℕ → ℕ → Finset ℕ := fun t x =>
  (Finset.range t).filter (fun i => X0 i x % 2 = 1)

private def W0 : ℕ → ℕ → ℕ := fun t x => (O0 t x).card

private def C0 : ℕ → ℕ → Prop := fun x A =>
  0 < x ∧ 0 < A ∧ X0 A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X0 j x ≠ x

private noncomputable def a0 : ℝ := Real.log 3 / Real.log 2

private noncomputable def D0 : ℕ → ℕ → ℝ := fun A x =>
  (A : ℝ) - a0 * (W0 A x : ℝ)

private def Btm0 : ℕ → ℕ → Prop := fun x A =>
  C0 x A ∧ ∀ i < A, x ≤ X0 i x

private def Cy0 : ℕ × ℕ → Prop := fun z => Btm0 z.1 z.2

private def K0 : ℕ × ℕ → ℕ := fun z => W0 z.2 z.1

private noncomputable def d0 : ℕ × ℕ → ℝ := fun z => D0 z.2 z.1

private def g0 : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K0 z)

private lemma T0_pos {y : ℕ} (hy : 0 < y) : 0 < T0 y := by
  unfold T0
  split_ifs with h
  · have h2 : 2 ≤ y := by omega
    exact Nat.div_pos (by omega) (by norm_num)
  · have h4 : 4 ≤ 3 * y + 1 := by omega
    exact Nat.div_pos (by omega) (by norm_num)

private lemma X0_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < X0 t x := by
  induction t with
  | zero => simpa [X0] using hx
  | succ t ih =>
    change 0 < T0 (X0 t x)
    exact T0_pos ih

private lemma X0_zero (x : ℕ) : X0 0 x = x := rfl

private lemma X0_succ (t x : ℕ) : X0 (t + 1) x = T0 (X0 t x) := rfl

private lemma X0_add (m n x : ℕ) : X0 (m + n) x = X0 n (X0 m x) := by
  induction n with
  | zero => simp [X0]
  | succ n ih =>
    have h : m + (n + 1) = (m + n) + 1 := by omega
    rw [h, X0_succ, ih]
    change T0 (X0 n (X0 m x)) = X0 (n + 1) (X0 m x)
    rw [X0_succ]

private lemma X0_mul_period {x A : ℕ} (h : X0 A x = x) (q : ℕ) :
    X0 (q * A) x = x := by
  induction q with
  | zero => simp [X0]
  | succ q ih =>
    have hq : (q + 1) * A = q * A + A := by ring
    rw [hq, X0_add, ih, h]

private lemma X0_shift {x A : ℕ} (h : X0 A x = x) (n : ℕ) :
    X0 (n + A) x = X0 n x := by
  induction n with
  | zero => simpa [X0] using h
  | succ n ih =>
    have hn : n + 1 + A = (n + A) + 1 := by omega
    rw [hn, X0_succ, ih, ← X0_succ]

private lemma X0_mod_period {x A : ℕ} (h : X0 A x = x) (n : ℕ) :
    X0 n x = X0 (n % A) x := by
  have hmain : ∀ q r : ℕ, X0 (q * A + r) x = X0 r x := by
    intro q r
    induction q with
    | zero => simp [X0]
    | succ q ih =>
      have hq : (q + 1) * A + r = (q * A + r) + A := by ring
      rw [hq, X0_shift h, ih]
  have hcomm : n / A * A + n % A = n := by
    have := Nat.div_add_mod n A
    have hc : n / A * A = A * (n / A) := by ring
    omega
  calc X0 n x = X0 (n / A * A + n % A) x := by rw [hcomm]
    _ = X0 (n % A) x := hmain (n / A) (n % A)

private lemma btm_ge {x A : ℕ} (h : Btm0 x A) (n : ℕ) : x ≤ X0 n x := by
  rw [X0_mod_period h.1.2.2.1 n]
  by_cases hn : n % A = 0
  · rw [hn]
    simp [X0]
  · exact h.2 (n % A) (Nat.mod_lt n h.1.2.1)

private lemma cycle_state_inj {x A : ℕ} (h : Btm0 x A) :
    Set.InjOn (fun i => X0 i x) (↑(Finset.range A) : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  change X0 i x = X0 j x at heq
  have hmin := h.1.2.2.2
  have hret := h.1.2.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : X0 (i + (A - j)) x = x := by
      have h1 : X0 (i + (A - j)) x = X0 (A - j) (X0 i x) := X0_add i (A - j) x
      have h2 : X0 (j + (A - j)) x = x := by
        rw [Nat.add_sub_of_le (le_of_lt hj), hret]
      rw [h1, heq, ← X0_add]
      exact h2
    exact hmin (i + (A - j)) (by omega) (by omega) he
  · have he : X0 (j + (A - i)) x = x := by
      have h1 : X0 (j + (A - i)) x = X0 (A - i) (X0 j x) := X0_add j (A - i) x
      have h2 : X0 (i + (A - i)) x = x := by
        rw [Nat.add_sub_of_le (le_of_lt hi), hret]
      rw [h1, ← heq, ← X0_add]
      exact h2
    exact hmin (j + (A - i)) (by omega) (by omega) he

private lemma period_unique {x A A' : ℕ} (h : C0 x A) (h' : C0 x A') : A = A' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h'.2.2.2 A h.2.1 hlt h.2.2.1
  · exact h.2.2.2 A' h'.2.1 hgt h'.2.2.1

private lemma cycle_min_eq {x A x' A' : ℕ} (h : Btm0 x A) (h' : Btm0 x' A')
    {i j : ℕ} (hi : i < A) (hj : j < A') (heq : X0 i x = X0 j x') : x = x' := by
  have e1 : x' = X0 (i + (A' - j)) x := by
    have h'1 : X0 (A' - j) (X0 j x') = x' := by
      rw [← X0_add j (A' - j), Nat.add_sub_of_le (le_of_lt hj), h'.1.2.2.1]
    calc x' = X0 (A' - j) (X0 j x') := h'1.symm
      _ = X0 (A' - j) (X0 i x) := by rw [← heq]
      _ = X0 (i + (A' - j)) x := (X0_add i (A' - j) x).symm
  have e2 : x = X0 (j + (A - i)) x' := by
    have h1 : X0 (A - i) (X0 i x) = x := by
      rw [← X0_add i (A - i), Nat.add_sub_of_le (le_of_lt hi), h.1.2.2.1]
    calc x = X0 (A - i) (X0 i x) := h1.symm
      _ = X0 (A - i) (X0 j x') := by rw [heq]
      _ = X0 (j + (A - i)) x' := (X0_add j (A - i) x').symm
  have hle1 : x ≤ x' := by rw [e1]; exact btm_ge h (i + (A' - j))
  have hle2 : x' ≤ x := by rw [e2]; exact btm_ge h' (j + (A - i))
  omega

private lemma cycle_D_nonneg {x A : ℕ} (hC : C0 x A) : 0 ≤ D0 A x := by
  have hx1 : 1 ≤ x := hC.1
  have hA : 0 < A := hC.2.1
  have hXA : X0 A x = x := hC.2.2.1
  have hph := Conjectures.Collatz.PeakHarmonic
  dsimp only at hph
  have h := hph x A hx1 hA hXA
  exact le_of_lt h.1

private lemma cycle_log (x A : ℕ) (hC : C0 x A) :
    D0 A x * Real.log 2 = ∑ i ∈ O0 A x, Real.log (1 + 1 / (3 * (X0 i x : ℝ))) := by
  have hx : 1 ≤ x := hC.1
  have hret : X0 A x = x := hC.2.2.1
  have hpl := Conjectures.Collatz.PeakLog
  dsimp only at hpl
  have h0 := hpl x A hx
  have h : Real.log (X0 A x : ℝ) - Real.log (x : ℝ) + D0 A x * Real.log 2 =
      ∑ i ∈ O0 A x, Real.log (1 + 1 / (3 * (X0 i x : ℝ))) := h0
  rw [hret] at h
  have hzero : Real.log (x : ℝ) - Real.log (x : ℝ) = 0 := by ring
  rw [hzero, zero_add] at h
  exact h

private lemma rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpne : p ≠ 0) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow hpne]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsub := Real.rpow_add_le_add_rpow hfa hfs hp0 hp1
      have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      linarith

private lemma log_term_bound {y : ℕ} (hy : 0 < y) :
    Real.log (1 + 1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) ≤ (y : ℝ) ^ (-(19/20) : ℝ) := by
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hpos : 0 < 1 + 1 / (3 * (y : ℝ)) := by positivity
  have hlog_le : Real.log (1 + 1 / (3 * (y : ℝ))) ≤ 1 / (3 * (y : ℝ)) := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog_nn : 0 ≤ Real.log (1 + 1 / (3 * (y : ℝ))) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (3 * (y : ℝ)) by positivity])
  have hp0 : (0 : ℝ) ≤ 19/20 := by norm_num
  have h1 : Real.log (1 + 1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) ≤
      (1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) :=
    Real.rpow_le_rpow hlog_nn hlog_le hp0
  have hle : 1 / (3 * (y : ℝ)) ≤ 1 / (y : ℝ) := by
    apply one_div_le_one_div_of_le hyR
    linarith
  have h2 : (1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) ≤ (1 / (y : ℝ)) ^ (19/20 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hle hp0
  have h3 : (1 / (y : ℝ)) ^ (19/20 : ℝ) = (y : ℝ) ^ (-(19/20) : ℝ) := by
    rw [one_div, Real.inv_rpow hyR.le, ← Real.rpow_neg hyR.le]
  linarith

private lemma cycle_moment_ineq {z : ℕ × ℕ} (hz : Cy0 z) :
    (d0 z) ^ (19/20 : ℝ) ≤ (Real.log 2) ^ (-(19/20 : ℝ)) *
      ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by
  have hC : C0 z.1 z.2 := hz.1
  have hx : 0 < z.1 := hC.1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcyc := cycle_log z.1 z.2 hC
  let e : ℕ → ℝ := fun i => Real.log (1 + 1 / (3 * (X0 i z.1 : ℝ)))
  have he_nonneg : ∀ i ∈ O0 z.2 z.1, 0 ≤ e i := by
    intro i _
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (3 * (X0 i z.1 : ℝ)) := by positivity
    linarith
  have hsum_nonneg : 0 ≤ ∑ i ∈ O0 z.2 z.1, e i := Finset.sum_nonneg he_nonneg
  have hd : d0 z = (∑ i ∈ O0 z.2 z.1, e i) / Real.log 2 := by
    have hdz : d0 z = D0 z.2 z.1 := rfl
    rw [hdz, eq_div_iff hlog2.ne']
    linarith
  have hp0 : (0 : ℝ) ≤ 19/20 := by norm_num
  have hp1 : (19/20 : ℝ) ≤ 1 := by norm_num
  have hpne : (19/20 : ℝ) ≠ 0 := by norm_num
  have hdr : (d0 z) ^ (19/20 : ℝ) =
      (∑ i ∈ O0 z.2 z.1, e i) ^ (19/20 : ℝ) * (Real.log 2) ^ (-(19/20) : ℝ) := by
    rw [hd, Real.div_rpow hsum_nonneg hlog2.le (19/20), div_eq_mul_inv,
      ← Real.rpow_neg hlog2.le (19/20)]
  rw [hdr]
  have hsub := rpow_sum_le (O0 z.2 z.1) e he_nonneg hp0 hp1 hpne
  have hstep : ∑ i ∈ O0 z.2 z.1, e i ^ (19/20 : ℝ) ≤
      ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) :=
    Finset.sum_le_sum (fun i hi => log_term_bound (X0_pos hx i))
  calc (∑ i ∈ O0 z.2 z.1, e i) ^ (19/20 : ℝ) * (Real.log 2) ^ (-(19/20) : ℝ)
      ≤ (∑ i ∈ O0 z.2 z.1, e i ^ (19/20 : ℝ)) * (Real.log 2) ^ (-(19/20) : ℝ) := by
        apply mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hlog2.le _)
    _ ≤ (∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ)) * (Real.log 2) ^ (-(19/20) : ℝ) := by
        apply mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hlog2.le _)
    _ = (Real.log 2) ^ (-(19/20) : ℝ) *
          ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by ring

private lemma geom_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : ℕ) :
    ∑ t ∈ Finset.range L, q ^ t ≤ 1 / (1 - q) := by
  have h1 : (1 - q) * ∑ t ∈ Finset.range L, q ^ t = 1 - q ^ L := by
    induction L with
    | zero => simp
    | succ L ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have h2 : (1 - q) * ∑ t ∈ Finset.range L, q ^ t ≤ 1 := by
    rw [h1]
    have : 0 ≤ q ^ L := pow_nonneg hq0 L
    linarith
  have hpos : 0 < 1 - q := by linarith
  rw [le_div_iff₀ hpos]
  linarith [mul_comm (1 - q) (∑ t ∈ Finset.range L, q ^ t)]

private lemma sum_rpow_le_of_periodic :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Finset ℕ,
      (∀ y ∈ Y, 0 < y ∧ ∃ k : ℕ, 0 < k ∧ X0 k y = y) →
      ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ C := by
  have hpp := Conjectures.Collatz.PeakPoints
  dsimp only at hpp
  obtain ⟨r, c, hr1, hr20, hcpos, hcount⟩ := hpp
  have hcount' : ∀ t : ℕ, ∀ s : Finset ℕ,
      (∀ x ∈ s, 1 ≤ x ∧ x ≤ 2 ^ t ∧ ∃ k : ℕ, 0 < k ∧ X0 k x = x) →
      (s.card : ℝ) ≤ c * r ^ t := by
    intro t s hs
    apply hcount t s
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hs x hx
    exact ⟨h1, h2, h3⟩
  have hrpos : 0 < r := by linarith
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (19/20 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  let q : ℝ := r * (2 : ℝ) ^ (-(19/20 : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have h2pow : ((2 : ℝ) ^ (19/20 : ℝ)) ^ 20 = (2 : ℝ) ^ 19 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (19/20 : ℝ)) 20, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq1 : q < 1 := by
    have hpow : r ^ 20 < ((2 : ℝ) ^ (19/20 : ℝ)) ^ 20 := by
      rw [h2pow]
      exact hr20
    have hrlt : r < (2 : ℝ) ^ (19/20 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 20 h2p.le hpow
    have hqeq : q = r / (2 : ℝ) ^ (19/20 : ℝ) := by
      dsimp [q]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [hqeq, div_lt_one h2p]
    exact hrlt
  have hCpos : 0 < c * r / (1 - q) := by positivity
  refine ⟨c * r / (1 - q), hCpos, ?_⟩
  intro Y hY
  let B := Y.sup id
  let L := Nat.log2 B + 1
  let sh : ℕ → Finset ℕ := fun t => Y.filter (fun y => 2 ^ t ≤ y ∧ y < 2 ^ (t + 1))
  have hBL : B < 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
    rw [← Nat.log2_eq_log_two] at h
    simpa [L] using h
  have hYeq : Y = (Finset.range L).biUnion sh := by
    apply Finset.Subset.antisymm
    · intro y hy
      have hyB : y ≤ B := Finset.le_sup (f := id) hy
      have hypos : 0 < y := (hY y hy).1
      have hyL : y < 2 ^ L := lt_of_le_of_lt hyB hBL
      have hlow : 2 ^ (Nat.log2 y) ≤ y := Nat.log2_self_le (by omega)
      have hhigh : y < 2 ^ ((Nat.log2 y) + 1) := by
        have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) y
        rwa [← Nat.log2_eq_log_two] at h
      have hltL : Nat.log2 y < L := by
        by_contra hge
        have hge' : L ≤ Nat.log2 y := by omega
        have h2 := (Nat.le_log2 (n := y) (k := L) (by omega)).mp hge'
        omega
      exact Finset.mem_biUnion.mpr ⟨Nat.log2 y, Finset.mem_range.mpr hltL,
        Finset.mem_filter.mpr ⟨hy, hlow, hhigh⟩⟩
    · intro y hy
      obtain ⟨t, _, hyt⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_filter.mp hyt).1
  have hdisj : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint sh := by
    intro t ht s hs hne
    show Disjoint (sh t) (sh s)
    rw [Finset.disjoint_left]
    intro y hyt hys
    simp only [Finset.mem_coe, Finset.mem_range] at ht hs
    simp only [sh, Finset.mem_filter] at hyt hys
    rcases lt_or_gt_of_ne hne with hts | hst
    · have h1 : 2 ^ (t + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have h1 : 2 ^ (s + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsum_eq : ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ)) =
      ∑ t ∈ Finset.range L, ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) := by
    conv_lhs => rw [hYeq]
    exact Finset.sum_biUnion hdisj
  have hconv : ∀ t : ℕ, ((2 : ℝ) ^ t) ^ (-(19/20 : ℝ)) = ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
    intro t
    have h1 : ((2 : ℝ) ^ t) ^ (-(19/20 : ℝ)) = (2 : ℝ) ^ ((t : ℝ) * (-(19/20 : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_mul (by norm_num)]
    have h2 : ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t = (2 : ℝ) ^ ((-(19/20 : ℝ)) * (t : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(19/20 : ℝ))) t, ← Real.rpow_mul (by norm_num)]
    rw [h1, h2]
    congr 1
    ring
  have hshell : ∀ t ∈ Finset.range L,
      ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ c * r * q ^ t := by
    intro t ht
    have htL : t < L := Finset.mem_range.mp ht
    have hcard : ((sh t).card : ℝ) ≤ c * r ^ (t + 1) := by
      apply hcount' (t + 1) (sh t)
      intro y hy
      have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
      obtain ⟨hy1, hper⟩ := hY y hyY
      refine ⟨by omega, ?_, hper⟩
      have : y < 2 ^ (t + 1) := (Finset.mem_filter.mp hy).2.2
      omega
    have hterm : ∀ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
      intro y hy
      have h2t : (2 : ℝ) ^ t ≤ (y : ℝ) := by
        have h : 2 ^ t ≤ y := (Finset.mem_filter.mp hy).2.1
        exact_mod_cast h
      have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have hle : (y : ℝ) ^ (-(19/20 : ℝ)) ≤ ((2 : ℝ) ^ t) ^ (-(19/20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos h2t (by norm_num)
      rwa [hconv t] at hle
    have hsum_term : ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤
        ((sh t).card : ℝ) * ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
      have := Finset.sum_le_sum (fun y hy => hterm y hy)
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hmono : c * r ^ (t + 1) ≤ c * r ^ (t + 1) := le_refl _
    calc ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ))
        ≤ ((sh t).card : ℝ) * ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := hsum_term
      _ ≤ (c * r ^ (t + 1)) * ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
          apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = c * r * q ^ t := by
          dsimp [q]
          rw [pow_succ, mul_pow]
          ring
  calc ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ))
      = ∑ t ∈ Finset.range L, ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) := hsum_eq
    _ ≤ ∑ t ∈ Finset.range L, c * r * q ^ t := Finset.sum_le_sum hshell
    _ = c * r * ∑ t ∈ Finset.range L, q ^ t := by rw [Finset.mul_sum]
    _ ≤ c * r * (1 / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left (geom_range_le hq0 hq1 L) (by positivity)
    _ = c * r / (1 - q) := by ring

private lemma moment_bound :
    ∃ V : ℝ, 0 < V ∧ ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy0 z) →
      ∑ z ∈ S, (d0 z) ^ (19/20 : ℝ) ≤ V := by
  obtain ⟨Cm, hCmpos, hCm⟩ := sum_rpow_le_of_periodic
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Cm * (Real.log 2) ^ (-(19/20 : ℝ)), by positivity, ?_⟩
  intro S hS
  have hstep1 : ∑ z ∈ S, (d0 z) ^ (19/20 : ℝ) ≤
      ∑ z ∈ S, (Real.log 2) ^ (-(19/20 : ℝ)) *
        ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) :=
    Finset.sum_le_sum (fun z hz => cycle_moment_ineq (hS z hz))
  have hstep2 : ∑ z ∈ S, (Real.log 2) ^ (-(19/20 : ℝ)) *
        ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ)
      = (Real.log 2) ^ (-(19/20) : ℝ) *
        ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by
    rw [Finset.mul_sum]
  have hdouble : ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) ≤ Cm := by
    let I : Finset ((z : ℕ × ℕ) × ℕ) := S.sigma (fun z => O0 z.2 z.1)
    let phi : ((z : ℕ × ℕ) × ℕ) → ℕ := fun x => X0 x.2 x.1.1
    let psi : ℕ → ℝ := fun y => (y : ℝ) ^ (-(19/20 : ℝ))
    have hsum1 : ∑ x ∈ I, psi (phi x) =
        ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by
      have := Finset.sum_sigma S (fun z : ℕ × ℕ => O0 z.2 z.1) (fun x => psi (phi x))
      simpa [I, psi, phi] using this
    have hinj : Set.InjOn phi ↑I := by
      intro x hx y hy heq
      obtain ⟨z, i⟩ := x
      obtain ⟨z', j⟩ := y
      simp only [Finset.mem_coe, I, Finset.mem_sigma] at hx hy
      obtain ⟨hzS, hiO⟩ := hx
      obtain ⟨hz'S, hjO⟩ := hy
      have hi : i < z.2 := Finset.mem_range.mp (Finset.mem_filter.mp hiO).1
      have hj : j < z'.2 := Finset.mem_range.mp (Finset.mem_filter.mp hjO).1
      have hBz : Btm0 z.1 z.2 := hS z hzS
      have hBz' : Btm0 z'.1 z'.2 := hS z' hz'S
      have heq' : X0 i z.1 = X0 j z'.1 := heq
      have hxeq : z.1 = z'.1 := cycle_min_eq hBz hBz' hi hj heq'
      have hAeq : z.2 = z'.2 := by
        rw [← hxeq] at hBz'
        exact period_unique hBz.1 hBz'.1
      have hzz : z = z' := by
        cases z; cases z'; simp_all
      subst hzz
      have hij : i = j := by
        apply cycle_state_inj hBz
        · simp [hi]
        · simp [hj]
        · exact heq'
      subst hij
      rfl
    have hYper : ∀ y ∈ I.image phi, 0 < y ∧ ∃ k : ℕ, 0 < k ∧ X0 k y = y := by
      intro y hy
      obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z, i⟩ := x
      simp only [I, Finset.mem_sigma] at hxI
      obtain ⟨hzS, hiO⟩ := hxI
      have hBz : Btm0 z.1 z.2 := hS z hzS
      obtain ⟨hzCo, hminz⟩ := hBz
      have hx0 : 0 < z.1 := hzCo.1
      have hA0 : 0 < z.2 := hzCo.2.1
      have hret0 : X0 z.2 z.1 = z.1 := hzCo.2.2.1
      refine ⟨X0_pos hx0 i, ⟨z.2, hA0, ?_⟩⟩
      change X0 z.2 (X0 i z.1) = X0 i z.1
      have h1 : X0 z.2 (X0 i z.1) = X0 (i + z.2) z.1 := (X0_add i z.2 z.1).symm
      have h2 : X0 (i + z.2) z.1 = X0 (z.2 + i) z.1 := by rw [Nat.add_comm]
      have h3 : X0 (z.2 + i) z.1 = X0 i (X0 z.2 z.1) := X0_add z.2 i z.1
      rw [h1, h2, h3, hret0]
    calc ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ)
        = ∑ x ∈ I, psi (phi x) := hsum1.symm
      _ = ∑ y ∈ I.image phi, psi y := (Finset.sum_image hinj).symm
      _ ≤ Cm := hCm (I.image phi) hYper
  calc ∑ z ∈ S, (d0 z) ^ (19/20 : ℝ)
      ≤ ∑ z ∈ S, (Real.log 2) ^ (-(19/20 : ℝ)) *
          ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := hstep1
    _ = (Real.log 2) ^ (-(19/20 : ℝ)) *
          ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := hstep2
    _ ≤ (Real.log 2) ^ (-(19/20 : ℝ)) * Cm :=
        mul_le_mul_of_nonneg_left hdouble (Real.rpow_nonneg hlog2.le _)
    _ = Cm * (Real.log 2) ^ (-(19/20 : ℝ)) := by ring

set_option maxHeartbeats 800000 in
theorem Conjectures.Collatz.RidgeMoment : (by
  classical
  exact (
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t;
    let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1);
    let W : ℕ → ℕ → ℕ := fun t x => (O t x).card;
    let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x;
    let a : ℝ := Real.log 3 / Real.log 2;
    let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ);
    let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x;
    let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2;
    let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1;
    let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1;
    let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z);
    ∃ V : ℝ, 0 < V ∧ ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z) → (∑ z ∈ S, (d z) ^ (19 / 20 : ℝ)) ≤ V)) := by
  dsimp only
  change ∃ V : ℝ, 0 < V ∧ ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy0 z) →
    (∑ z ∈ S, (d0 z) ^ (19 / 20 : ℝ)) ≤ V
  exact moment_bound
