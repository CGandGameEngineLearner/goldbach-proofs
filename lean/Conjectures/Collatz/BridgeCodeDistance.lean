import Mathlib

open scoped BigOperators

namespace CollatzBCD

private def TT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def XX (t x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => TT y) t

private def ArcC (h x n : ℕ) : Prop :=
  h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ XX n x = h ∧ ∀ i < n, h < XX i x

private noncomputable def OO (x n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter (fun i => XX i x % 2 = 1)

private lemma XX_zero (x : ℕ) : XX 0 x = x := rfl

private lemma XX_succ (t x : ℕ) : XX (t + 1) x = TT (XX t x) := rfl

private lemma XX_add (a b x : ℕ) : XX (a + b) x = XX a (XX b x) := by
  induction a with
  | zero => simp [XX]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    change TT (XX (a + b) x) = TT (XX a (XX b x))
    rw [ih]

private lemma XX_add' (a b x : ℕ) : XX (a + b) x = XX b (XX a x) := by
  rw [add_comm]; exact XX_add b a x

private lemma TT_pos {y : ℕ} (hy : 1 ≤ y) : 1 ≤ TT y := by
  unfold TT
  split_ifs with h
  · omega
  · omega

private lemma XX_pos {x : ℕ} (hx : 1 ≤ x) : ∀ t : ℕ, 1 ≤ XX t x := by
  intro t
  induction t with
  | zero => simpa [XX] using hx
  | succ t ih =>
    rw [XX_succ]
    exact TT_pos ih

private lemma TT_even {y : ℕ} (h : y % 2 = 0) : TT y = y / 2 := by
  unfold TT
  rw [if_pos h]

private lemma TT_odd {y : ℕ} (h : y % 2 = 1) : TT y = (3 * y + 1) / 2 := by
  unfold TT
  rw [if_neg (by omega)]

private lemma two_mul_TT_even {y : ℕ} (h : y % 2 = 0) : 2 * TT y = y := by
  rw [TT_even h]; omega

private lemma two_mul_TT_odd {y : ℕ} (h : y % 2 = 1) : 2 * TT y = 3 * y + 1 := by
  rw [TT_odd h]; omega

private lemma OO_mem {x n i : ℕ} : i ∈ OO x n ↔ i ≤ n ∧ XX i x % 2 = 1 := by
  unfold OO
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact ⟨by omega, h.2⟩
  · intro h; exact ⟨by omega, h.2⟩

private lemma XX_distinct {h x n i j : ℕ} (ha : ArcC h x n) (hi : i < j) (hj : j ≤ n) :
    XX i x ≠ XX j x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  intro heq
  have hpt : ∀ t : ℕ, XX (i + t) x = XX (j + t) x := by
    intro t
    have e1 : XX (i + t) x = XX t (XX i x) := XX_add' i t x
    have e2 : XX (j + t) x = XX t (XX j x) := XX_add' j t x
    rw [e1, e2, heq]
  have hval := hpt (n - j)
  have hidx : i + (n - j) < n := by omega
  have hsum : j + (n - j) = n := by omega
  rw [hsum, h5] at hval
  have := h6 (i + (n - j)) hidx
  omega

private lemma OO_le {x n i : ℕ} (hi : i ∈ OO x n) : i ≤ n := (OO_mem.mp hi).1

private lemma OO_odd {x n i : ℕ} (hi : i ∈ OO x n) : XX i x % 2 = 1 := (OO_mem.mp hi).2

private lemma OO_ge {h x n i : ℕ} (ha : ArcC h x n) (hi : i ∈ OO x n) : h ≤ XX i x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  have hle := OO_le hi
  rcases lt_or_eq_of_le hle with hlt | heq
  · have := h6 i hlt; omega
  · rw [heq, h5]

private lemma OO_nonempty {h x n : ℕ} (ha : ArcC h x n) (hodd : h % 2 = 1) :
    n ∈ OO x n := by
  rw [OO_mem]
  exact ⟨le_refl n, by rw [ha.2.2.2.2.1]; exact hodd⟩

private lemma OO_card_pos {h x n : ℕ} (ha : ArcC h x n) (hodd : h % 2 = 1) :
    1 ≤ (OO x n).card :=
  Finset.card_pos.mpr ⟨n, OO_nonempty ha hodd⟩


private noncomputable def cval (x n : ℕ) : ℝ :=
  ∑ i ∈ OO x n, Real.log (1 + 1 / (3 * (XX i x : ℝ)))

private noncomputable def Lval (x n : ℕ) : ℝ :=
  ∑ i ∈ OO x n, 1 / (3 * (XX i x : ℝ))

private noncomputable def Ival (k h x n : ℕ) : ℕ :=
  ∑ i ∈ OO x n, (8 * k * h) / (3 * XX i x)

private lemma log_TT_even {y : ℕ} (hy : 1 ≤ y) (h : y % 2 = 0) :
    Real.log (TT y : ℝ) = Real.log (y : ℝ) - Real.log 2 := by
  have hy2 : y = 2 * (y / 2) := by omega
  have hy2r : (y : ℝ) = 2 * ((y / 2 : ℕ) : ℝ) := by exact_mod_cast hy2
  rw [TT_even h]
  have hhalf : ((y / 2 : ℕ) : ℝ) = (y : ℝ) / 2 := by linarith
  rw [hhalf, Real.log_div (by positivity) (by norm_num)]

private lemma log_TT_odd {y : ℕ} (hy : 1 ≤ y) (h : y % 2 = 1) :
    Real.log (TT y : ℝ) =
      Real.log 3 + Real.log (y : ℝ) + Real.log (1 + 1 / (3 * (y : ℝ))) - Real.log 2 := by
  have hy2 : 3 * y + 1 = 2 * ((3 * y + 1) / 2) := by omega
  have hcast : (((3 * y + 1) / 2 : ℕ) : ℝ) = (3 * (y : ℝ) + 1) / 2 := by
    have h2 := congrArg (fun t : ℕ => (t : ℝ)) hy2
    push_cast at h2
    linarith
  rw [TT_odd h, hcast]
  rw [Real.log_div (by positivity) (by norm_num : (2 : ℝ) ≠ 0)]
  have hpos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hfac : (3 : ℝ) * (y : ℝ) + 1 = (3 * (y : ℝ)) * (1 + 1 / (3 * (y : ℝ))) := by
    field_simp
  rw [hfac, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity)]

private lemma arc_identity {h x n : ℕ} (hh : 3 ≤ h) (hmod : h % 4 = 3) (ha : ArcC h x n) :
    cval x n = ((n : ℝ) + 1) * Real.log 2 + Real.log (((3 * h + 1) / 2 : ℕ) : ℝ)
      - Real.log (x : ℝ) - ((OO x n).card : ℝ) * Real.log 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  have hhodd : h % 2 = 1 := by omega
  have hx1 : 1 ≤ x := by omega
  let f : ℕ → ℝ := fun i => Real.log (XX i x : ℝ)
  have htel : ∑ i ∈ Finset.range (n + 1), (f (i + 1) - f i) = f (n + 1) - f 0 :=
    Finset.sum_range_sub f (n + 1)
  have hpt : ∀ i ∈ Finset.range (n + 1),
      (f (i + 1) - f i) = -Real.log 2 +
        (if XX i x % 2 = 1 then Real.log 3 + Real.log (1 + 1 / (3 * (XX i x : ℝ))) else 0) := by
    intro i _
    have h1i : 1 ≤ XX i x := XX_pos hx1 i
    have hstep : XX (i + 1) x = TT (XX i x) := XX_succ i x
    dsimp only [f]
    rw [hstep]
    rcases Nat.mod_two_eq_zero_or_one (XX i x) with he | ho
    · rw [log_TT_even h1i he]
      rw [if_neg (by omega : ¬ XX i x % 2 = 1)]
      ring
    · rw [log_TT_odd h1i ho]
      rw [if_pos ho]
      ring
  rw [Finset.sum_congr rfl hpt] at htel
  have hsum : ∑ i ∈ Finset.range (n + 1),
      (-Real.log 2 + (if XX i x % 2 = 1 then
        Real.log 3 + Real.log (1 + 1 / (3 * (XX i x : ℝ))) else 0)) =
      -(((n + 1 : ℕ)) : ℝ) * Real.log 2 + ((OO x n).card : ℝ) * Real.log 3 + cval x n := by
    rw [Finset.sum_add_distrib]
    have hconst : ∑ _i ∈ Finset.range (n + 1), (-Real.log 2 : ℝ) = -(((n + 1 : ℕ)) : ℝ) * Real.log 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hconst]
    have hif : ∑ i ∈ Finset.range (n + 1), (if XX i x % 2 = 1 then
        Real.log 3 + Real.log (1 + 1 / (3 * (XX i x : ℝ))) else 0) =
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => XX i x % 2 = 1),
          (Real.log 3 + Real.log (1 + 1 / (3 * (XX i x : ℝ)))) := by
      rw [Finset.sum_filter]
    rw [hif]
    have hOO : (Finset.range (n + 1)).filter (fun i => XX i x % 2 = 1) = OO x n := by
      unfold OO
      rfl
    rw [hOO]
    rw [Finset.sum_add_distrib]
    have hcard : ∑ i ∈ OO x n, Real.log 3 = ((OO x n).card : ℝ) * Real.log 3 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard]
    simp only [cval]
    ring
  rw [hsum] at htel
  have hfn1 : f (n + 1) = Real.log (((3 * h + 1) / 2 : ℕ) : ℝ) := by
    dsimp only [f]
    rw [XX_succ, h5, TT_odd hhodd]
  have hf0 : f 0 = Real.log (x : ℝ) := by
    dsimp only [f]
    rw [XX_zero]
  rw [hfn1, hf0] at htel
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  linarith [htel]


private lemma sum_Ico_telescope (h M : ℕ) (hh : 2 ≤ h) (hM : h ≤ M) :
    ∑ u ∈ Finset.Ico h (M + 1), (1 : ℝ) / ((u : ℝ) * ((u : ℝ) - 1)) =
      1 / ((h : ℝ) - 1) - 1 / (M : ℝ) := by
  have hrew : ∀ u ∈ Finset.Ico h (M + 1),
      (1 : ℝ) / ((u : ℝ) * ((u : ℝ) - 1)) = 1 / ((u : ℝ) - 1) - 1 / (u : ℝ) := by
    intro u hu
    have hu2 : 2 ≤ u := le_trans hh (Finset.mem_Ico.mp hu).1
    have huR : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
    have h1 : (u : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (u : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_Ico_eq_sum_range]
  have hN : M + 1 - h = (M - h) + 1 := by omega
  rw [hN]
  let G : ℕ → ℝ := fun k => 1 / (((h + k : ℕ) : ℝ) - 1)
  have hstep : ∀ k : ℕ, (1 : ℝ) / (((h + k : ℕ) : ℝ) - 1) - 1 / ((h + k : ℕ) : ℝ) =
      G k - G (k + 1) := by
    intro k
    have hk : ((h + (k + 1) : ℕ) : ℝ) - 1 = ((h + k : ℕ) : ℝ) := by push_cast; ring
    simp only [G, hk]
  rw [Finset.sum_congr rfl (fun k _ => hstep k), Finset.sum_range_sub' G (M - h + 1)]
  have h0 : G 0 = 1 / ((h : ℝ) - 1) := by simp [G]
  have hM' : h + (M - h + 1) = M + 1 := by omega
  have hlast : G (M - h + 1) = 1 / (M : ℝ) := by
    simp only [G, hM']
    congr 1
    push_cast
    ring
  rw [h0, hlast]

private lemma sum_inv_sq_le {h : ℕ} (hh : 2 ≤ h) (S : Finset ℕ) (hS : ∀ u ∈ S, h ≤ u) :
    ∑ u ∈ S, (1 : ℝ) / (u : ℝ)^2 ≤ 1 / ((h : ℝ) - 1) := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE]
    simp only [Finset.sum_empty]
    have h2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have h3 : (0 : ℝ) < (h : ℝ) - 1 := by linarith
    exact (by positivity : (0 : ℝ) < 1 / ((h : ℝ) - 1)).le
  · set M := S.max' hne with hMdef
    have hMle : ∀ u ∈ S, u ≤ M := fun u hu => Finset.le_max' S u hu
    have hMge : h ≤ M := by
      obtain ⟨u, hu⟩ := hne
      exact le_trans (hS u hu) (hMle u hu)
    have hsub : S ⊆ Finset.Ico h (M + 1) := by
      intro u hu
      exact Finset.mem_Ico.mpr ⟨hS u hu, by have := hMle u hu; omega⟩
    have step1 : ∑ u ∈ S, (1 : ℝ) / (u : ℝ)^2 ≤
        ∑ u ∈ Finset.Ico h (M + 1), (1 : ℝ) / (u : ℝ)^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro u _ _
      positivity
    have step2 : ∑ u ∈ Finset.Ico h (M + 1), (1 : ℝ) / (u : ℝ)^2 ≤
        ∑ u ∈ Finset.Ico h (M + 1), (1 : ℝ) / ((u : ℝ) * ((u : ℝ) - 1)) := by
      apply Finset.sum_le_sum
      intro u hu
      have hu2 : 2 ≤ u := le_trans hh (Finset.mem_Ico.mp hu).1
      have huR : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
      have hpos : (0 : ℝ) < (u : ℝ) := by linarith
      have hpos1 : (0 : ℝ) < (u : ℝ) - 1 := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have step3 : ∑ u ∈ Finset.Ico h (M + 1), (1 : ℝ) / ((u : ℝ) * ((u : ℝ) - 1)) =
        1 / ((h : ℝ) - 1) - 1 / (M : ℝ) := sum_Ico_telescope h M hh hMge
    have step4 : 1 / ((h : ℝ) - 1) - 1 / (M : ℝ) ≤ 1 / ((h : ℝ) - 1) := by
      have hM2 : 2 ≤ M := le_trans hh hMge
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hle : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
    calc ∑ u ∈ S, (1 : ℝ) / (u : ℝ)^2
        ≤ ∑ u ∈ Finset.Ico h (M + 1), (1 : ℝ) / (u : ℝ)^2 := step1
      _ ≤ ∑ u ∈ Finset.Ico h (M + 1), (1 : ℝ) / ((u : ℝ) * ((u : ℝ) - 1)) := step2
      _ = 1 / ((h : ℝ) - 1) - 1 / (M : ℝ) := step3
      _ ≤ 1 / ((h : ℝ) - 1) := step4

private lemma OO_inv_sq_le {h x n : ℕ} (hh : 2 ≤ h) (ha : ArcC h x n) :
    ∑ i ∈ OO x n, (1 : ℝ) / (XX i x : ℝ)^2 ≤ 1 / ((h : ℝ) - 1) := by
  classical
  have hinj : Set.InjOn (fun i => XX i x) ↑(OO x n) := by
    intro i hi j hj heq
    simp only [Finset.mem_coe] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact XX_distinct ha hlt (OO_le hj) heq
    · exact XX_distinct ha hlt (OO_le hi) heq.symm
  let S : Finset ℕ := (OO x n).image (fun i => XX i x)
  have hsum : ∑ i ∈ OO x n, (1 : ℝ) / (XX i x : ℝ)^2 = ∑ u ∈ S, (1 : ℝ) / (u : ℝ)^2 := by
    rw [← Finset.sum_image (f := fun u : ℕ => (1 : ℝ) / (u : ℝ)^2) hinj]
  rw [hsum]
  apply sum_inv_sq_le hh
  intro u hu
  simp only [S, Finset.mem_image] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  exact OO_ge ha hi

private lemma cval_le_Lval (x n : ℕ) : cval x n ≤ Lval x n := by
  unfold cval Lval
  apply Finset.sum_le_sum
  intro i hi
  have hodd := OO_odd hi
  have h1 : (1 : ℝ) ≤ (XX i x : ℝ) := by exact_mod_cast (by omega : 1 ≤ XX i x)
  have hpos : (0 : ℝ) < 1 + 1 / (3 * (XX i x : ℝ)) := by positivity
  have := Real.log_le_sub_one_of_pos hpos
  have hsub : 1 + 1 / (3 * (XX i x : ℝ)) - 1 = 1 / (3 * (XX i x : ℝ)) := by ring
  linarith

private lemma Lval_sub_cval_le (x n : ℕ) :
    Lval x n - cval x n ≤ (1 / 18 : ℝ) * ∑ i ∈ OO x n, (1 : ℝ) / (XX i x : ℝ)^2 := by
  unfold Lval cval
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hodd := OO_odd hi
  have h1 : (1 : ℝ) ≤ (XX i x : ℝ) := by exact_mod_cast (by omega : 1 ≤ XX i x)
  set t : ℝ := 1 / (3 * (XX i x : ℝ)) with htdef
  have ht : 0 ≤ t := by positivity
  have hl := Real.le_log_one_add_of_nonneg ht
  have h2 : t - t^2 / 2 ≤ 2 * t / (t + 2) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < t + 2)]
    nlinarith [pow_nonneg ht 3]
  have hlow : t - t^2 / 2 ≤ Real.log (1 + t) := le_trans h2 hl
  have hsq : (1 : ℝ) / (XX i x : ℝ)^2 = 9 * t^2 := by
    rw [htdef]; field_simp; ring
  have hcoef : (1 / 18 : ℝ) * (9 * t^2) = t^2 / 2 := by ring
  rw [hsq, hcoef]
  linarith

private lemma Lval_sub_Ival {h x n k : ℕ} (hk : k = (OO x n).card) (hk1 : 1 ≤ k)
    (hh : 1 ≤ h) :
    0 ≤ Lval x n - (Ival k h x n : ℝ) / (8 * (k : ℝ) * (h : ℝ)) ∧
      Lval x n - (Ival k h x n : ℝ) / (8 * (k : ℝ) * (h : ℝ)) < 1 / (8 * (h : ℝ)) := by
  have hterm : ∀ i ∈ OO x n,
      0 ≤ 1 / (3 * (XX i x : ℝ)) - ((8 * k * h) / (3 * XX i x) : ℕ) / (8 * (k : ℝ) * (h : ℝ)) ∧
      1 / (3 * (XX i x : ℝ)) - ((8 * k * h) / (3 * XX i x) : ℕ) / (8 * (k : ℝ) * (h : ℝ))
        < 1 / (8 * (k : ℝ) * (h : ℝ)) := by
    intro i hi
    have hodd := OO_odd hi
    have hu1 : 1 ≤ XX i x := by omega
    have huR : (0 : ℝ) < (XX i x : ℝ) := by exact_mod_cast (by omega : 0 < XX i x)
    set A : ℕ := 8 * k * h with hAdef
    set B : ℕ := 3 * XX i x with hBdef
    have hB : 0 < B := by omega
    have hA : 0 < A := by
      have hk' : 0 < k := hk1
      simp only [A]
      positivity
    have hdm : B * (A / B) + A % B = A := Nat.div_add_mod A B
    have hr : A % B < B := Nat.mod_lt A hB
    have hcast : (A : ℝ) = (B : ℝ) * ((A / B : ℕ) : ℝ) + ((A % B : ℕ) : ℝ) := by
      have h := congrArg (fun t : ℕ => (t : ℝ)) hdm
      push_cast at h
      linarith
    have hAeq : (A : ℝ) = 8 * (k : ℝ) * (h : ℝ) := by
      simp only [A]; push_cast; ring
    have hBeq : (B : ℝ) = 3 * (XX i x : ℝ) := by
      simp only [B]; push_cast; ring
    have hq : 1 / (3 * (XX i x : ℝ)) - ((A / B : ℕ) : ℝ) / (8 * (k : ℝ) * (h : ℝ)) =
        ((A % B : ℕ) : ℝ) / ((A : ℝ) * (B : ℝ)) := by
      have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
      have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
      rw [← hAeq, ← hBeq]
      field_simp
      linarith [hcast]
    have hterm' : ((8 * k * h) / (3 * XX i x) : ℕ) = A / B := by
      simp only [A, B]
    rw [hterm', hq]
    constructor
    · positivity
    · have hAB : (0 : ℝ) < (A : ℝ) * (B : ℝ) := by positivity
      have hlt : ((A % B : ℕ) : ℝ) < (B : ℝ) := by exact_mod_cast hr
      have h1 : ((A % B : ℕ) : ℝ) / ((A : ℝ) * (B : ℝ)) < (B : ℝ) / ((A : ℝ) * (B : ℝ)) :=
        div_lt_div_of_pos_right hlt hAB
      have h2 : (B : ℝ) / ((A : ℝ) * (B : ℝ)) = 1 / (8 * (k : ℝ) * (h : ℝ)) := by
        rw [hAeq]
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
        have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
        field_simp
      linarith
  have hsum_eq : ∑ i ∈ OO x n, (1 / (3 * (XX i x : ℝ)) -
      ((8 * k * h) / (3 * XX i x) : ℕ) / (8 * (k : ℝ) * (h : ℝ))) =
      Lval x n - (Ival k h x n : ℝ) / (8 * (k : ℝ) * (h : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    have hA' : ∑ i ∈ OO x n, (1 : ℝ) / (3 * (XX i x : ℝ)) = Lval x n := rfl
    have hB' : ∑ i ∈ OO x n, ((8 * k * h) / (3 * XX i x) : ℕ) / (8 * (k : ℝ) * (h : ℝ)) =
        (Ival k h x n : ℝ) / (8 * (k : ℝ) * (h : ℝ)) := by
      unfold Ival
      push_cast
      rw [Finset.sum_div]
    rw [hA', hB']
  constructor
  · rw [← hsum_eq]
    exact Finset.sum_nonneg (fun i hi => (hterm i hi).1)
  · rw [← hsum_eq]
    have hne : (OO x n).Nonempty := Finset.card_pos.mp (by omega : 0 < (OO x n).card)
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun i hi => (hterm i hi).2)
    have hconst : ∑ _i ∈ OO x n, (1 : ℝ) / (8 * (k : ℝ) * (h : ℝ)) =
        ((OO x n).card : ℝ) * (1 / (8 * (k : ℝ) * (h : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hlt
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hsimp : ((OO x n).card : ℝ) * (1 / (8 * (k : ℝ) * (h : ℝ))) = 1 / (8 * (h : ℝ)) := by
      rw [← hk]
      field_simp
    rw [hsimp] at hlt
    exact hlt

private lemma cval_sub_Ival_abs {h x n k : ℕ} (hh : 3 ≤ h) (ha : ArcC h x n)
    (hk : k = (OO x n).card) (hk1 : 1 ≤ k) :
    |cval x n - (Ival k h x n : ℝ) / (8 * (k : ℝ) * (h : ℝ))| < 1 / (8 * (h : ℝ)) := by
  have hhR : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have h1 : cval x n ≤ Lval x n := cval_le_Lval x n
  have h2 : Lval x n - cval x n ≤ (1 / 18 : ℝ) * ∑ i ∈ OO x n, (1 : ℝ) / (XX i x : ℝ)^2 :=
    Lval_sub_cval_le x n
  have h3 : ∑ i ∈ OO x n, (1 : ℝ) / (XX i x : ℝ)^2 ≤ 1 / ((h : ℝ) - 1) :=
    OO_inv_sq_le (by omega : 2 ≤ h) ha
  have h4 := Lval_sub_Ival hk hk1 (by omega : 1 ≤ h)
  have hprod : (1 / 18 : ℝ) * ∑ i ∈ OO x n, (1 : ℝ) / (XX i x : ℝ)^2 ≤
      (1 / 18 : ℝ) * (1 / ((h : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hbound : (1 / 18 : ℝ) * (1 / ((h : ℝ) - 1)) < 1 / (8 * (h : ℝ)) := by
    have hh1 : (0 : ℝ) < (h : ℝ) - 1 := by linarith
    have he1 : (1 / 18 : ℝ) * (1 / ((h : ℝ) - 1)) = 1 / (18 * ((h : ℝ) - 1)) := by
      field_simp
    rw [he1, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb1 : Lval x n - cval x n < 1 / (8 * (h : ℝ)) := by linarith
  have hb2 : Lval x n - (Ival k h x n : ℝ) / (8 * (k : ℝ) * (h : ℝ)) < 1 / (8 * (h : ℝ)) := h4.2
  have hle2 : (Ival k h x n : ℝ) / (8 * (k : ℝ) * (h : ℝ)) ≤ Lval x n := by linarith [h4.1]
  rw [abs_lt]
  constructor <;> linarith


private lemma cval_gap {h x n y m : ℕ} (hh : 3 ≤ h) (hmod : h % 4 = 3)
    (hx : ArcC h x n) (hy : ArcC h y m)
    (hne : x ≠ y ∨ n ≠ m) (hk : (OO x n).card = (OO y m).card) :
    1 / (h : ℝ) < |cval x n - cval y m| := by
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hy
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have e1 := arc_identity hh hmod ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  have e2 := arc_identity hh hmod ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩
  have hcard : ((OO y m).card : ℝ) = ((OO x n).card : ℝ) := by rw [hk]
  have hdiff : cval x n - cval y m =
      ((n : ℝ) - (m : ℝ)) * Real.log 2 + (Real.log (y : ℝ) - Real.log (x : ℝ)) := by
    rw [e1, e2, hcard]
    ring
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hxL : (x : ℝ) ≤ 2 * (h : ℝ) - 1 := by
    have hxle : x ≤ 2 * h - 1 := by omega
    have hcast : ((2 * h - 1 : ℕ) : ℝ) = 2 * (h : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * h := by omega
      rw [Nat.cast_sub h1]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hxle
  have hyL : (y : ℝ) ≤ 2 * (h : ℝ) - 1 := by
    have hyle : y ≤ 2 * h - 1 := by omega
    have hcast : ((2 * h - 1 : ℕ) : ℝ) = 2 * (h : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * h := by omega
      rw [Nat.cast_sub h1]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hyle
  have hxG : (h : ℝ) + 2 ≤ (x : ℝ) := by
    have hle : h + 2 ≤ x := by omega
    exact_mod_cast hle
  have hyG : (h : ℝ) + 2 ≤ (y : ℝ) := by
    have hle : h + 2 ≤ y := by omega
    exact_mod_cast hle
  have hhR : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hnum : 1 / (h : ℝ) < 5 / (2 * (h : ℝ) + 4) := by
    rw [div_lt_div_iff₀ hhpos (by positivity : (0:ℝ) < 2*(h:ℝ)+4)]
    nlinarith only [hhR]
  have hfrac : 1 - (2*(h:ℝ)-1)/(2*(h:ℝ)+4) = 5/(2*(h:ℝ)+4) := by
    have hden : (2*(h:ℝ)+4) ≠ 0 := by positivity
    have hsub' : (2*(h:ℝ)+4) - (2*(h:ℝ)-1) = 5 := by ring
    calc 1 - (2*(h:ℝ)-1)/(2*(h:ℝ)+4) = (2*(h:ℝ)+4)/(2*(h:ℝ)+4) - (2*(h:ℝ)-1)/(2*(h:ℝ)+4) := by
          rw [div_self hden]
      _ = 5/(2*(h:ℝ)+4) := by rw [← sub_div, hsub']
  rcases lt_trichotomy n m with hlt | heq | hgt
  · -- n < m
    set d : ℕ := m - n with hddef
    have hd1 : 1 ≤ d := by omega
    have hdn : (n : ℝ) + (d : ℝ) = (m : ℝ) := by
      have h : n + (m - n) = m := Nat.add_sub_cancel' (le_of_lt hlt)
      have h2 := congrArg (fun t : ℕ => (t : ℝ)) h
      push_cast at h2
      linarith
    have hlogpow : Real.log ((2 : ℝ)^d) = (d : ℝ) * Real.log 2 := Real.log_pow 2 d
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ)^d := by
      have h1 : (2:ℝ)^1 ≤ (2:ℝ)^d := pow_le_pow_right₀ (by norm_num) hd1
      simpa using h1
    have hpowpos : (0:ℝ) < (2:ℝ)^d := by positivity
    have hEq : cval x n - cval y m = - Real.log (((x : ℝ) * (2:ℝ)^d) / (y : ℝ)) := by
      rw [hdiff]
      have hnm : (n : ℝ) - (m : ℝ) = -(d : ℝ) := by linarith
      rw [hnm, neg_mul, ← hlogpow]
      have hlogdiv : Real.log (((x : ℝ) * (2:ℝ)^d) / (y : ℝ)) =
          Real.log (x:ℝ) + Real.log ((2:ℝ)^d) - Real.log (y:ℝ) := by
        rw [Real.log_div (by positivity) (ne_of_gt hypos),
          Real.log_mul (ne_of_gt hxpos) (ne_of_gt hpowpos)]
      rw [hlogdiv]
      ring
    have hle1 : (2*(x:ℝ))/(y:ℝ) ≤ ((x:ℝ)*(2:ℝ)^d)/(y:ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hypos)
      have hmul : (2:ℝ) * (x:ℝ) ≤ (2:ℝ)^d * (x:ℝ) := mul_le_mul_of_nonneg_right hpow2 (le_of_lt hxpos)
      linarith
    have hgt1 : (1:ℝ) < (2*(x:ℝ))/(y:ℝ) := by
      rw [lt_div_iff₀ hypos]
      nlinarith only [hxG, hyL, hhpos]
    have hlogpos : 0 < Real.log (((x : ℝ) * (2:ℝ)^d) / (y : ℝ)) := by
      apply Real.log_pos
      linarith
    rw [hEq, abs_neg, abs_of_pos hlogpos]
    have hstep1 : Real.log ((2*(x:ℝ))/(y:ℝ)) ≤ Real.log (((x:ℝ)*(2:ℝ)^d)/(y:ℝ)) :=
      Real.log_le_log (by positivity) hle1
    have hstep2 : 1 - (y:ℝ)/(2*(x:ℝ)) ≤ Real.log ((2*(x:ℝ))/(y:ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := (2*(x:ℝ))/(y:ℝ)) (by positivity)
      rw [inv_div] at h
      exact h
    have hyx : (y:ℝ)/(2*(x:ℝ)) ≤ (2*(h:ℝ)-1)/(2*(h:ℝ)+4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have step1 : (y:ℝ) * (2*(h:ℝ)+4) ≤ (2*(h:ℝ)-1) * (2*(h:ℝ)+4) :=
        mul_le_mul_of_nonneg_right hyL (by positivity)
      have step2 : (2*(h:ℝ)-1) * (2*(h:ℝ)+4) ≤ (2*(h:ℝ)-1) * (2*(x:ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hb : (1:ℝ)/(h:ℝ) < 1 - (y:ℝ)/(2*(x:ℝ)) := by linarith only [hyx, hfrac, hnum]
    linarith only [hstep1, hstep2, hb]
  · -- n = m
    have hxy : x ≠ y := by
      rcases hne with h | h
      · exact h
      · exact absurd heq h
    have hEq : cval x n - cval y m = Real.log (y:ℝ) - Real.log (x:ℝ) := by
      rw [hdiff, heq]
      ring
    rw [hEq]
    rcases lt_or_gt_of_ne hxy with hlt2 | hgt2
    · -- x < y
      have hsub : (2:ℝ) ≤ (y:ℝ) - (x:ℝ) := by
        have h2 : x + 2 ≤ y := by omega
        have h3 : (x:ℝ) + 2 ≤ (y:ℝ) := by exact_mod_cast h2
        linarith
      have hlog : Real.log (y:ℝ) - Real.log (x:ℝ) = Real.log ((y:ℝ)/(x:ℝ)) := by
        rw [Real.log_div (ne_of_gt hypos) (ne_of_gt hxpos)]
      have hpos : (0:ℝ) < Real.log ((y:ℝ)/(x:ℝ)) := by
        apply Real.log_pos
        rw [lt_div_iff₀ hxpos]
        linarith
      rw [hlog, abs_of_pos hpos]
      have h1 : 1 - (x:ℝ)/(y:ℝ) ≤ Real.log ((y:ℝ)/(x:ℝ)) := by
        have h := Real.one_sub_inv_le_log_of_pos (x := (y:ℝ)/(x:ℝ)) (by positivity)
        rw [inv_div] at h
        exact h
      have h2 : (1:ℝ)/(h:ℝ) < 1 - (x:ℝ)/(y:ℝ) := by
        have he : 1 - (x:ℝ)/(y:ℝ) = ((y:ℝ) - (x:ℝ))/(y:ℝ) := by
          rw [sub_div, div_self (ne_of_gt hypos)]
        rw [he, div_lt_div_iff₀ hhpos hypos]
        have hmul : 2 * (h:ℝ) ≤ ((y:ℝ) - (x:ℝ)) * (h:ℝ) := by
          have := mul_le_mul_of_nonneg_right hsub (le_of_lt hhpos)
          linarith
        linarith only [hmul, hyL, hhpos]
      linarith only [h1, h2]
    · -- y < x
      have hsub : (2:ℝ) ≤ (x:ℝ) - (y:ℝ) := by
        have h2 : y + 2 ≤ x := by omega
        have h3 : (y:ℝ) + 2 ≤ (x:ℝ) := by exact_mod_cast h2
        linarith
      have hlog : Real.log (y:ℝ) - Real.log (x:ℝ) = - Real.log ((x:ℝ)/(y:ℝ)) := by
        rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hypos)]
        ring
      have hpos : (0:ℝ) < Real.log ((x:ℝ)/(y:ℝ)) := by
        apply Real.log_pos
        rw [lt_div_iff₀ hypos]
        linarith
      rw [hlog, abs_neg, abs_of_pos hpos]
      have h1 : 1 - (y:ℝ)/(x:ℝ) ≤ Real.log ((x:ℝ)/(y:ℝ)) := by
        have h := Real.one_sub_inv_le_log_of_pos (x := (x:ℝ)/(y:ℝ)) (by positivity)
        rw [inv_div] at h
        exact h
      have h2 : (1:ℝ)/(h:ℝ) < 1 - (y:ℝ)/(x:ℝ) := by
        have he : 1 - (y:ℝ)/(x:ℝ) = ((x:ℝ) - (y:ℝ))/(x:ℝ) := by
          rw [sub_div, div_self (ne_of_gt hxpos)]
        rw [he, div_lt_div_iff₀ hhpos hxpos]
        have hmul : 2 * (h:ℝ) ≤ ((x:ℝ) - (y:ℝ)) * (h:ℝ) := by
          have := mul_le_mul_of_nonneg_right hsub (le_of_lt hhpos)
          linarith
        linarith only [hmul, hxL, hhpos]
      linarith only [h1, h2]
  · -- m < n
    set d : ℕ := n - m with hddef
    have hd1 : 1 ≤ d := by omega
    have hdn : (m : ℝ) + (d : ℝ) = (n : ℝ) := by
      have h : m + (n - m) = n := Nat.add_sub_cancel' (le_of_lt hgt)
      have h2 := congrArg (fun t : ℕ => (t : ℝ)) h
      push_cast at h2
      linarith
    have hlogpow : Real.log ((2 : ℝ)^d) = (d : ℝ) * Real.log 2 := Real.log_pow 2 d
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ)^d := by
      have h1 : (2:ℝ)^1 ≤ (2:ℝ)^d := pow_le_pow_right₀ (by norm_num) hd1
      simpa using h1
    have hpowpos : (0:ℝ) < (2:ℝ)^d := by positivity
    have hEq : cval x n - cval y m = Real.log (((y : ℝ) * (2:ℝ)^d) / (x : ℝ)) := by
      rw [hdiff]
      have hnm : (n : ℝ) - (m : ℝ) = (d : ℝ) := by linarith
      rw [hnm, ← hlogpow]
      have hlogdiv : Real.log (((y : ℝ) * (2:ℝ)^d) / (x : ℝ)) =
          Real.log (y:ℝ) + Real.log ((2:ℝ)^d) - Real.log (x:ℝ) := by
        rw [Real.log_div (by positivity) (ne_of_gt hxpos),
          Real.log_mul (ne_of_gt hypos) (ne_of_gt hpowpos)]
      rw [hlogdiv]
      ring
    have hle1 : (2*(y:ℝ))/(x:ℝ) ≤ ((y:ℝ)*(2:ℝ)^d)/(x:ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hxpos)
      have hmul : (2:ℝ) * (y:ℝ) ≤ (2:ℝ)^d * (y:ℝ) := mul_le_mul_of_nonneg_right hpow2 (le_of_lt hypos)
      linarith
    have hgt1 : (1:ℝ) < (2*(y:ℝ))/(x:ℝ) := by
      rw [lt_div_iff₀ hxpos]
      nlinarith only [hyG, hxL, hhpos]
    have hlogpos : 0 < Real.log (((y : ℝ) * (2:ℝ)^d) / (x : ℝ)) := by
      apply Real.log_pos
      linarith
    rw [hEq, abs_of_pos hlogpos]
    have hstep1 : Real.log ((2*(y:ℝ))/(x:ℝ)) ≤ Real.log (((y:ℝ)*(2:ℝ)^d)/(x:ℝ)) :=
      Real.log_le_log (by positivity) hle1
    have hstep2 : 1 - (x:ℝ)/(2*(y:ℝ)) ≤ Real.log ((2*(y:ℝ))/(x:ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := (2*(y:ℝ))/(x:ℝ)) (by positivity)
      rw [inv_div] at h
      exact h
    have hxy' : (x:ℝ)/(2*(y:ℝ)) ≤ (2*(h:ℝ)-1)/(2*(h:ℝ)+4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have step1 : (x:ℝ) * (2*(h:ℝ)+4) ≤ (2*(h:ℝ)-1) * (2*(h:ℝ)+4) :=
        mul_le_mul_of_nonneg_right hxL (by positivity)
      have step2 : (2*(h:ℝ)-1) * (2*(h:ℝ)+4) ≤ (2*(h:ℝ)-1) * (2*(y:ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hb : (1:ℝ)/(h:ℝ) < 1 - (x:ℝ)/(2*(y:ℝ)) := by linarith only [hxy', hfrac, hnum]
    linarith only [hstep1, hstep2, hb]

end CollatzBCD

open CollatzBCD

theorem Conjectures.Collatz.BridgeCodeDistance : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let D : ℕ → ℕ → ℕ := fun h x => Nat.dist ((3 * h + 1) / 2) x; ∀ h x n : ℕ, 3 ≤ h → h % 4 = 3 → Arc h x n → ∀ y m : ℕ, Arc h y m → (x ≠ y ∨ n ≠ m) → (O x n).card = (O y m).card → let k := (O x n).card; let I : ℕ → ℕ → ℕ := fun u l => ∑ i ∈ O u l, (8 * k * h) / (3 * X i u); 6 * k < Nat.dist (I x n) (I y m) ∧ (∀ w : ℕ, Nat.dist (I x n) w ≤ 3 * k → 3 * k < Nat.dist (I y m) w))) := by
  classical
  dsimp only
  change (∀ h x n : ℕ, 3 ≤ h → h % 4 = 3 → ArcC h x n → ∀ y m : ℕ, ArcC h y m →
      (x ≠ y ∨ n ≠ m) → (OO x n).card = (OO y m).card →
      let k := (OO x n).card;
      let I : ℕ → ℕ → ℕ := fun u l => ∑ i ∈ OO u l, (8 * k * h) / (3 * XX i u);
      6 * k < Nat.dist (I x n) (I y m) ∧
        (∀ w : ℕ, Nat.dist (I x n) w ≤ 3 * k → 3 * k < Nat.dist (I y m) w))
  intro h x n hh hmod hx y m hy hne hk
  dsimp only
  set k := (OO x n).card with hkdef
  have hky : k = (OO y m).card := by rw [hkdef]; exact hk
  have hodd : h % 2 = 1 := by omega
  have hk1 : 1 ≤ k := by rw [hkdef]; exact OO_card_pos hx hodd
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hDpos : (0 : ℝ) < 8 * (k : ℝ) * (h : ℝ) := by positivity
  have hgap := cval_gap hh hmod hx hy hne hk
  have hex := cval_sub_Ival_abs hh hx hkdef hk1
  have hey := cval_sub_Ival_abs hh hy hky hk1
  have hdist_eq : (Nat.dist (Ival k h x n) (Ival k h y m) : ℝ) =
      |(Ival k h x n : ℝ) - (Ival k h y m : ℝ)| := by
    rcases le_total (Ival k h x n) (Ival k h y m) with hle | hle
    · have hle' : (Ival k h x n : ℝ) ≤ (Ival k h y m : ℝ) := by exact_mod_cast hle
      rw [Nat.dist_eq_sub_of_le hle, Nat.cast_sub hle, abs_of_nonpos (by linarith)]
      ring
    · have hle' : (Ival k h y m : ℝ) ≤ (Ival k h x n : ℝ) := by exact_mod_cast hle
      rw [Nat.dist_eq_sub_of_le_right hle, Nat.cast_sub hle, abs_of_nonneg (by linarith)]
  have hreal : 6 * (k : ℝ) < |(Ival k h x n : ℝ) - (Ival k h y m : ℝ)| := by
    set A : ℝ := (Ival k h x n : ℝ) / (8 * (k : ℝ) * (h : ℝ)) with hAdef
    set B : ℝ := (Ival k h y m : ℝ) / (8 * (k : ℝ) * (h : ℝ)) with hBdef
    have hAx : |cval x n - A| < 1 / (8 * (h : ℝ)) := hex
    have hBy : |B - cval y m| < 1 / (8 * (h : ℝ)) := by
      rw [abs_sub_comm]; exact hey
    have htri : |cval x n - cval y m| ≤
        |cval x n - A| + |A - B| + |B - cval y m| := by
      have t1 := abs_add_le (cval x n - A) ((A - B) + (B - cval y m))
      have t2 := abs_add_le (A - B) (B - cval y m)
      have heq : cval x n - cval y m = (cval x n - A) + ((A - B) + (B - cval y m)) := by ring
      rw [heq]
      linarith only [t1, t2]
    have h1 : 1 / (h : ℝ) < |A - B| + 1 / (8 * (h : ℝ)) + 1 / (8 * (h : ℝ)) := by
      linarith only [hgap, htri, hAx, hBy]
    have h2 : 1 / (h : ℝ) - (1 / (8 * (h : ℝ)) + 1 / (8 * (h : ℝ))) = 3 / (4 * (h : ℝ)) := by
      field_simp
      ring
    have hAB : 3 / (4 * (h : ℝ)) < |A - B| := by linarith only [h1, h2]
    have hABeq : |A - B| = |(Ival k h x n : ℝ) - (Ival k h y m : ℝ)| / (8 * (k : ℝ) * (h : ℝ)) := by
      have : A - B = ((Ival k h x n : ℝ) - (Ival k h y m : ℝ)) / (8 * (k : ℝ) * (h : ℝ)) := by
        simp only [A, B]; ring
      rw [this, abs_div, abs_of_pos hDpos]
    rw [hABeq] at hAB
    have hmul : 3 / (4 * (h : ℝ)) * (8 * (k : ℝ) * (h : ℝ)) = 6 * (k : ℝ) := by
      field_simp
      ring
    have := (lt_div_iff₀ hDpos).mp hAB
    linarith only [this, hmul]
  have hmain : 6 * k < Nat.dist (Ival k h x n) (Ival k h y m) := by
    rw [← hdist_eq] at hreal
    exact_mod_cast hreal
  have hmain2 : ∀ w : ℕ, Nat.dist (Ival k h x n) w ≤ 3 * k →
      3 * k < Nat.dist (Ival k h y m) w := by
    intro w hw
    by_contra hcon
    push_neg at hcon
    rw [Nat.dist_comm] at hcon
    have htri := Nat.dist.triangle_inequality (Ival k h x n) w (Ival k h y m)
    omega
  exact ⟨hmain, hmain2⟩
