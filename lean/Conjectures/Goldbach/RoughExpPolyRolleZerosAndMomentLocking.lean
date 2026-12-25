import Mathlib

private lemma card_roots_le_succ_deriv (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (S : Finset ℝ) (hS : ∀ y ∈ S, f y = 0) (k : ℕ)
    (hderiv : ∀ T : Finset ℝ, (∀ y ∈ T, deriv f y = 0) → T.card ≤ k) :
    S.card ≤ k + 1 := by
  by_cases h0 : S.card ≤ 1
  · omega
  · set L : List ℝ := S.sort (· ≤ ·)
    have hlen : L.length = S.card := S.length_sort (· ≤ ·)
    have hsorted : L.Pairwise (· < ·) :=
      ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
    have hmem : ∀ i (hi : i < L.length), L[i] ∈ S := by
      intro i hi
      exact (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hlt_idx : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] := by
      intro i j hi hj hij
      exact List.pairwise_iff_getElem.mp hsorted i j hi hj hij
    have hex : ∀ i : Fin (L.length - 1),
        ∃ z : ℝ, L[i.1]'(by omega) < z ∧ z < L[i.1 + 1]'(by omega) ∧ deriv f z = 0 := by
      intro i
      have hlt : L[i.1]'(by omega) < L[i.1 + 1]'(by omega) :=
        hlt_idx i.1 (i.1 + 1) (by omega) (by omega) (by omega)
      have hfeq : f (L[i.1]'(by omega)) = f (L[i.1 + 1]'(by omega)) := by
        rw [hS _ (hmem i.1 (by omega)), hS _ (hmem (i.1 + 1) (by omega))]
      rcases exists_deriv_eq_zero hlt hf.continuous.continuousOn hfeq with ⟨z, ⟨hz1, hz2⟩, hz0⟩
      exact ⟨z, hz1, hz2, hz0⟩
    choose g hg using hex
    have hinj : Function.Injective g := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : g i < L[i.1 + 1]'(by omega) := (hg i).2.1
        have h2 : L[i.1 + 1]'(by omega) ≤ L[j.1]'(by omega) := by
          by_cases he : i.1 + 1 = j.1
          · simp [he]
          · exact (hlt_idx (i.1 + 1) j.1 (by omega) (by omega) (by omega)).le
        have h3 : L[j.1]'(by omega) < g j := (hg j).1
        linarith
      · have h1 : g j < L[j.1 + 1]'(by omega) := (hg j).2.1
        have h2 : L[j.1 + 1]'(by omega) ≤ L[i.1]'(by omega) := by
          by_cases he : j.1 + 1 = i.1
          · simp [he]
          · exact (hlt_idx (j.1 + 1) i.1 (by omega) (by omega) (by omega)).le
        have h3 : L[i.1]'(by omega) < g i := (hg i).1
        linarith
    let T : Finset ℝ := Finset.univ.image g
    have hTcard : T.card = L.length - 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hTzero : ∀ y ∈ T, deriv f y = 0 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact (hg i).2.2
    have hle := hderiv T hTzero
    omega

private lemma affine_roots_le_one (a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0)
    (S : Finset ℝ) (hS : ∀ y ∈ S, a * y + b = 0) : S.card ≤ 1 := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hne.resolve_left (by simp)
    have hempty : S = ∅ := by
      ext y
      simp only [Finset.notMem_empty, iff_false]
      intro hy
      have := hS y hy
      simp at this
      exact hb this
    simp [hempty]
  · refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    have h1 := hS x hx
    have h2 := hS y hy
    have : a * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha
    · linarith

private lemma exp_poly_roots_le (M : ℕ) :
    ∀ (a b : Fin (M + 1) → ℝ),
      (∃ i : Fin (M + 1), a i ≠ 0 ∨ b i ≠ 0) →
      ∀ S : Finset ℝ,
        (∀ y ∈ S, ∑ i : Fin (M + 1), (a i * y + b i) * Real.exp ((i : ℝ) * y) = 0) →
        S.card ≤ 2 * M + 1 := by
  induction M with
  | zero =>
    intro a b ⟨i, hi⟩ S hS
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    refine affine_roots_le_one (a 0) (b 0) hi S ?_
    intro y hy
    simpa [Fin.sum_univ_one] using hS y hy
  | succ M ih =>
    intro a b hne S hS
    by_cases htail : ∃ i : Fin (M + 1), a i.succ ≠ 0 ∨ b i.succ ≠ 0
    · let g : ℝ → ℝ := fun y =>
        ∑ i : Fin (M + 2), (a i * y + b i) * Real.exp ((i : ℝ) * y)
      have hterm_deriv : ∀ (c d r y : ℝ),
          HasDerivAt (fun x : ℝ => (c * x + d) * Real.exp (r * x))
            ((r * c * y + (c + r * d)) * Real.exp (r * y)) y := by
        intro c d r y
        have h1 : HasDerivAt (fun x : ℝ => c * x + d) c y := by
          simpa using ((hasDerivAt_id y).const_mul c).add_const d
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (r * x)) (r * Real.exp (r * y)) y := by
          simpa [mul_comm] using ((hasDerivAt_id y).const_mul r).exp
        convert h1.mul h2 using 1
        ring
      have hg_deriv : ∀ y : ℝ, HasDerivAt g
          (∑ i : Fin (M + 2), ((i : ℝ) * a i * y + (a i + (i : ℝ) * b i)) * Real.exp ((i : ℝ) * y)) y := by
        intro y
        exact HasDerivAt.fun_sum fun i _ => hterm_deriv (a i) (b i) (i : ℝ) y
      have hg_diff : Differentiable ℝ g := fun y => (hg_deriv y).differentiableAt
      let g1 : ℝ → ℝ := fun y =>
        ∑ i : Fin (M + 2), ((i : ℝ) * a i * y + (a i + (i : ℝ) * b i)) * Real.exp ((i : ℝ) * y)
      have hg1_eq : deriv g = g1 := by
        funext y
        exact (hg_deriv y).deriv
      have hg1_deriv : ∀ y : ℝ, HasDerivAt g1
          (∑ i : Fin (M + 2),
            ((i : ℝ) * ((i : ℝ) * a i) * y + ((i : ℝ) * a i + (i : ℝ) * (a i + (i : ℝ) * b i))) *
              Real.exp ((i : ℝ) * y)) y := by
        intro y
        exact HasDerivAt.fun_sum fun i _ =>
          hterm_deriv ((i : ℝ) * a i) (a i + (i : ℝ) * b i) (i : ℝ) y
      have hg1_diff : Differentiable ℝ g1 := fun y => (hg1_deriv y).differentiableAt
      let a' : Fin (M + 1) → ℝ := fun i => ((i.1 + 1 : ℕ) : ℝ) ^ 2 * a i.succ
      let b' : Fin (M + 1) → ℝ := fun i =>
        2 * ((i.1 + 1 : ℕ) : ℝ) * a i.succ + ((i.1 + 1 : ℕ) : ℝ) ^ 2 * b i.succ
      have hne' : ∃ i : Fin (M + 1), a' i ≠ 0 ∨ b' i ≠ 0 := by
        rcases htail with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        have hpos : ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        by_cases ha : a i.succ = 0
        · right
          have hb : b i.succ ≠ 0 := hi.resolve_left (by simp [ha])
          dsimp only [b']
          rw [ha]
          simp only [mul_zero, zero_add]
          exact mul_ne_zero (pow_ne_zero 2 hpos) hb
        · left
          dsimp only [a']
          exact mul_ne_zero (pow_ne_zero 2 hpos) ha
      have h2_bound : ∀ U : Finset ℝ, (∀ y ∈ U, deriv g1 y = 0) → U.card ≤ 2 * M + 1 := by
        intro U hU
        refine ih a' b' hne' U ?_
        intro y hy
        have h0 := hU y hy
        rw [(hg1_deriv y).deriv, Fin.sum_univ_succ] at h0
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, zero_add, Real.exp_zero, mul_one] at h0
        have hfac : ∑ i : Fin (M + 1), (a' i * y + b' i) * Real.exp ((i : ℝ) * y) * Real.exp y = 0 := by
          convert h0 using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [a', b']
          have hexp : Real.exp ((i.succ : ℝ) * y) = Real.exp ((i : ℝ) * y) * Real.exp y := by
            rw [← Real.exp_add]
            congr 1
            simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring
          rw [hexp]
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
          ring
        rw [← Finset.sum_mul] at hfac
        exact (mul_eq_zero.mp hfac).resolve_right (Real.exp_ne_zero y)
      have h1_bound : ∀ T : Finset ℝ, (∀ y ∈ T, deriv g y = 0) → T.card ≤ 2 * M + 2 := by
        intro T hT
        rw [hg1_eq] at hT
        exact card_roots_le_succ_deriv g1 hg1_diff T hT (2 * M + 1) h2_bound
      exact card_roots_le_succ_deriv g hg_diff S hS (2 * M + 2) h1_bound
    · push Not at htail
      have h0 : a 0 ≠ 0 ∨ b 0 ≠ 0 := by
        rcases hne with ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact hi
        | succ j =>
          exfalso
          rcases hi with h1 | h1
          · exact h1 (htail j).1
          · exact h1 (htail j).2
      have hcard : S.card ≤ 1 := by
        refine affine_roots_le_one (a 0) (b 0) h0 S ?_
        intro y hy
        have := hS y hy
        rw [Fin.sum_univ_succ] at this
        have hzero : ∑ i : Fin (M + 1), (a i.succ * y + b i.succ) * Real.exp ((i.succ : ℝ) * y) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [(htail i).1, (htail i).2]
          ring
        rw [hzero, add_zero] at this
        simpa using this
      omega

private lemma iteratedDeriv_pow_nat (r n : ℕ) (x : ℝ) :
    iteratedDeriv r (fun y : ℝ => y ^ n) x =
      if r ≤ n then ((Nat.descFactorial n r : ℕ) : ℝ) * x ^ (n - r) else 0 := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun y : ℝ => y ^ n) =
        fun y : ℝ => if r ≤ n then ((Nat.descFactorial n r : ℕ) : ℝ) * y ^ (n - r) else 0 := by
      funext y
      exact ih y
    rw [hfun]
    by_cases h1 : r + 1 ≤ n
    · have hr : r ≤ n := by omega
      simp only [h1, hr, if_true]
      have hd : HasDerivAt (fun y : ℝ => ((Nat.descFactorial n r : ℕ) : ℝ) * y ^ (n - r))
          (((Nat.descFactorial n r : ℕ) : ℝ) * (((n - r : ℕ) : ℝ) * x ^ (n - r - 1))) x :=
        (hasDerivAt_pow (n - r) x).const_mul _
      rw [hd.deriv]
      have hsub : n - r - 1 = n - (r + 1) := by omega
      rw [hsub, Nat.descFactorial_succ, Nat.cast_mul]
      ring
    · simp only [h1, if_false]
      by_cases hr : r ≤ n
      · have heq : r = n := by omega
        subst heq
        simp only [le_refl, if_true, Nat.sub_self, pow_zero, mul_one, deriv_const]
      · simp only [hr, if_false, deriv_const]

private lemma iteratedDeriv_rpow_pos (r : ℕ) (c x : ℝ) (hx : 0 < x) :
    iteratedDeriv r (fun y : ℝ => y ^ c) x =
      (∏ i ∈ Finset.range r, (c - (i : ℝ))) * x ^ (c - (r : ℝ)) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r (fun y : ℝ => y ^ c) =ᶠ[nhds x]
        (fun y : ℝ => (∏ i ∈ Finset.range r, (c - (i : ℝ))) * y ^ (c - (r : ℝ))) := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hx] with y hy
      exact ih y hy
    have hd : HasDerivAt (fun y : ℝ => (∏ i ∈ Finset.range r, (c - (i : ℝ))) * y ^ (c - (r : ℝ)))
        ((∏ i ∈ Finset.range r, (c - (i : ℝ))) * ((c - (r : ℝ)) * x ^ (c - (r : ℝ) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
    rw [(hd.congr_of_eventuallyEq hev).deriv, Finset.prod_range_succ]
    have hexp : c - (r : ℝ) - 1 = c - ((r + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]
    ring

theorem Conjectures.Goldbach.RoughExpPolyRolleZerosAndMomentLocking : (by
  let wronskian (j : ℕ) (c x : ℝ) : Matrix (Fin j) (Fin j) ℝ :=
    Matrix.of fun r col =>
      if col.1 + 1 < j then
        iteratedDeriv (r.1 + 1) (fun y : ℝ => y ^ (col.1 + 1)) x
      else
        iteratedDeriv (r.1 + 1) (fun y : ℝ => y ^ c) x
  exact
    (∀ (M : ℕ) (a b : Fin (M + 1) → ℝ),
      (∃ i : Fin (M + 1), a i ≠ 0 ∨ b i ≠ 0) →
      ∀ S : Finset ℝ,
        (∀ y ∈ S, ∑ i : Fin (M + 1), (a i * y + b i) * Real.exp ((i : ℝ) * y) = 0) →
        S.card ≤ 2 * M + 1) ∧
    (∀ (d s H : ℕ) (m : ℝ) (F : ℝ → ℝ) (a eta : Fin d → ℝ),
      1 ≤ d → 1 ≤ s → 1 ≤ H →
      (∀ j : Fin d, 0 < a j) →
      (∀ j : Fin d, 0 ≤ eta j) →
      (∀ (j : Fin d) (h : ℕ), h ≤ H →
        |F (m + (h : ℝ)) - F m - ∑ i ∈ Finset.range (j.1 + 1),
          (if hi : i < d then a ⟨i, hi⟩ else 0) * (h : ℝ) ^ (i + 1)| ≤
          eta j * a j * (H : ℝ) ^ (j.1 + 2)) →
      (∀ j : Fin d, 2 * (s : ℝ) * eta j * (H : ℝ) ^ (j.1 + 2) + 2 * (s : ℝ) / a j < 1) →
      ∀ (h h' : Fin s → ℕ),
        (∀ r, h r ≤ H ∧ h' r ≤ H) →
        |∑ r : Fin s, F (m + (h r : ℝ)) - ∑ r : Fin s, F (m + (h' r : ℝ))| ≤ 2 * (s : ℝ) →
        ∀ j : Fin d, ∑ r : Fin s, (h r : ℤ) ^ (j.1 + 1) = ∑ r : Fin s, (h' r : ℤ) ^ (j.1 + 1)) ∧
    ((∀ (j : ℕ) (c x : ℝ), 2 ≤ j → 1 < c → 0 < x →
      (wronskian j c x).det =
        (∏ i ∈ Finset.range j, (Nat.factorial i : ℝ)) *
          (∏ i ∈ Finset.range j, (c - (i : ℝ))) * x ^ (c - (j : ℝ)) ∧
      ((j : ℝ) - 1 < c → 0 < (wronskian j c x).det)) ∧
      (∀ (c t : ℝ), 1 ≤ c → 0 < t → 4 * t < 1 →
        0 < (1 - 2 * c * t / (Nat.floor c : ℝ)) / ((Nat.floor c : ℝ) + 1)))) := by
  let wronskian (j : ℕ) (c x : ℝ) : Matrix (Fin j) (Fin j) ℝ :=
    Matrix.of fun r col =>
      if col.1 + 1 < j then
        iteratedDeriv (r.1 + 1) (fun y : ℝ => y ^ (col.1 + 1)) x
      else
        iteratedDeriv (r.1 + 1) (fun y : ℝ => y ^ c) x
  refine ⟨exp_poly_roots_le, ?_, ?_, ?_⟩
  · intro d s H m F a eta _hd _hs _hH ha _heta hrem hsmall h h' hbd hFdiff
    have main : ∀ k : ℕ, ∀ (hk : k < d),
        ∑ r : Fin s, (h r : ℤ) ^ (k + 1) = ∑ r : Fin s, (h' r : ℤ) ^ (k + 1) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        let j : Fin d := ⟨k, hk⟩
        have hprev : ∀ i ∈ Finset.range k,
            ∑ r : Fin s, (h r : ℝ) ^ (i + 1) = ∑ r : Fin s, (h' r : ℝ) ^ (i + 1) := by
          intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          have hiz := ih i hik (lt_trans hik hk)
          have := congrArg (fun z : ℤ => (z : ℝ)) hiz
          simpa using this
        let R : Fin s → ℝ := fun r =>
          F (m + (h r : ℝ)) - F m -
            ∑ i ∈ Finset.range (k + 1), (if hi : i < d then a ⟨i, hi⟩ else 0) * (h r : ℝ) ^ (i + 1)
        let R' : Fin s → ℝ := fun r =>
          F (m + (h' r : ℝ)) - F m -
            ∑ i ∈ Finset.range (k + 1), (if hi : i < d then a ⟨i, hi⟩ else 0) * (h' r : ℝ) ^ (i + 1)
        have hsum_R : |∑ r : Fin s, R r| ≤ (s : ℝ) * (eta j * a j * (H : ℝ) ^ (k + 2)) := by
          calc |∑ r : Fin s, R r| ≤ ∑ r : Fin s, |R r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin s, (eta j * a j * (H : ℝ) ^ (k + 2)) :=
            Finset.sum_le_sum fun r _ => hrem j (h r) (hbd r).1
          _ = (s : ℝ) * (eta j * a j * (H : ℝ) ^ (k + 2)) := by simp
        have hsum_R' : |∑ r : Fin s, R' r| ≤ (s : ℝ) * (eta j * a j * (H : ℝ) ^ (k + 2)) := by
          calc |∑ r : Fin s, R' r| ≤ ∑ r : Fin s, |R' r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin s, (eta j * a j * (H : ℝ) ^ (k + 2)) :=
            Finset.sum_le_sum fun r _ => hrem j (h' r) (hbd r).2
          _ = (s : ℝ) * (eta j * a j * (H : ℝ) ^ (k + 2)) := by simp
        have hdiff_eq :
            a j * (∑ r : Fin s, (h r : ℝ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℝ) ^ (k + 1)) =
            (∑ r : Fin s, F (m + (h r : ℝ)) - ∑ r : Fin s, F (m + (h' r : ℝ))) -
              (∑ r : Fin s, R r - ∑ r : Fin s, R' r) := by
          have hS1 : ∑ r : Fin s, R r =
              ∑ r : Fin s, F (m + (h r : ℝ)) - (s : ℝ) * F m -
                ∑ i ∈ Finset.range (k + 1),
                  (if hi : i < d then a ⟨i, hi⟩ else 0) * ∑ r : Fin s, (h r : ℝ) ^ (i + 1) := by
            dsimp only [R]
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
          have hS2 : ∑ r : Fin s, R' r =
              ∑ r : Fin s, F (m + (h' r : ℝ)) - (s : ℝ) * F m -
                ∑ i ∈ Finset.range (k + 1),
                  (if hi : i < d then a ⟨i, hi⟩ else 0) * ∑ r : Fin s, (h' r : ℝ) ^ (i + 1) := by
            dsimp only [R']
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
          rw [hS1, hS2, Finset.sum_range_succ, Finset.sum_range_succ]
          have hcancel :
              ∑ i ∈ Finset.range k,
                (if hi : i < d then a ⟨i, hi⟩ else 0) * ∑ r : Fin s, (h r : ℝ) ^ (i + 1) =
              ∑ i ∈ Finset.range k,
                (if hi : i < d then a ⟨i, hi⟩ else 0) * ∑ r : Fin s, (h' r : ℝ) ^ (i + 1) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hprev i hi]
          rw [hcancel, dif_pos hk]
          dsimp only [j]
          ring
        have hΔ_abs :
            a j * |∑ r : Fin s, (h r : ℝ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℝ) ^ (k + 1)| ≤
              2 * (s : ℝ) + 2 * (s : ℝ) * eta j * a j * (H : ℝ) ^ (k + 2) := by
          have hl : |a j * (∑ r : Fin s, (h r : ℝ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℝ) ^ (k + 1))| =
              a j * |∑ r : Fin s, (h r : ℝ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℝ) ^ (k + 1)| := by
            rw [abs_mul, abs_of_pos (ha j)]
          rw [← hl, hdiff_eq]
          have htri1 := abs_sub
            (∑ r : Fin s, F (m + (h r : ℝ)) - ∑ r : Fin s, F (m + (h' r : ℝ)))
            (∑ r : Fin s, R r - ∑ r : Fin s, R' r)
          have htri2 := abs_sub (∑ r : Fin s, R r) (∑ r : Fin s, R' r)
          linarith
        have hlt1 : |∑ r : Fin s, (h r : ℝ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℝ) ^ (k + 1)| < 1 := by
          have haj : 0 < a j := ha j
          have hsj := hsmall j
          have hdiv : |∑ r : Fin s, (h r : ℝ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℝ) ^ (k + 1)| ≤
              2 * (s : ℝ) * eta j * (H : ℝ) ^ (k + 2) + 2 * (s : ℝ) / a j := by
            rw [show 2 * (s : ℝ) * eta j * (H : ℝ) ^ (k + 2) + 2 * (s : ℝ) / a j =
              (2 * (s : ℝ) + 2 * (s : ℝ) * eta j * a j * (H : ℝ) ^ (k + 2)) / a j by
              field_simp [haj.ne']; ring]
            exact (le_div_iff₀ haj).mpr (by linarith)
          exact lt_of_le_of_lt hdiv hsj
        have hcast : (((∑ r : Fin s, (h r : ℤ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℤ) ^ (k + 1) : ℤ)) : ℝ) =
            ∑ r : Fin s, (h r : ℝ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℝ) ^ (k + 1) := by
          push_cast
          rfl
        rw [← hcast] at hlt1
        have hz : |(∑ r : Fin s, (h r : ℤ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℤ) ^ (k + 1) : ℤ)| < 1 := by
          exact_mod_cast hlt1
        have hzero : ∑ r : Fin s, (h r : ℤ) ^ (k + 1) - ∑ r : Fin s, (h' r : ℤ) ^ (k + 1) = 0 := by
          have := abs_lt.mp hz
          omega
        omega
    intro j
    exact main j.1 j.2
  · intro j c x hj _hc hx
    have hbt : (wronskian j c x).BlockTriangular id := by
      intro r col hlt
      have hlt' : col.1 < r.1 := hlt
      have hcol : col.1 + 1 < j := by omega
      dsimp only [wronskian, Matrix.of_apply]
      rw [if_pos hcol, iteratedDeriv_pow_nat]
      have hnr : ¬ r.1 + 1 ≤ col.1 + 1 := by omega
      rw [if_neg hnr]
    have hdet : (wronskian j c x).det =
        (∏ i ∈ Finset.range j, (Nat.factorial i : ℝ)) *
          (∏ i ∈ Finset.range j, (c - (i : ℝ))) * x ^ (c - (j : ℝ)) := by
      rw [Matrix.det_of_upperTriangular hbt]
      have hlast : (Finset.univ : Finset (Fin j)) =
          insert ⟨j - 1, by omega⟩ (Finset.univ.erase ⟨j - 1, by omega⟩) :=
        (Finset.insert_erase (Finset.mem_univ _)).symm
      rw [hlast, Finset.prod_insert (Finset.notMem_erase _ _)]
      have hdiag_last : wronskian j c x ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ =
          (∏ i ∈ Finset.range j, (c - (i : ℝ))) * x ^ (c - (j : ℝ)) := by
        dsimp only [wronskian, Matrix.of_apply]
        have hnot : ¬ (j - 1) + 1 < j := by omega
        rw [if_neg hnot, iteratedDeriv_rpow_pos ((j - 1) + 1) c x hx]
        have hj_eq : (j - 1) + 1 = j := by omega
        rw [hj_eq]
      have hdiag_rest :
          ∏ i ∈ (Finset.univ : Finset (Fin j)).erase ⟨j - 1, by omega⟩, wronskian j c x i i =
          ∏ i ∈ Finset.range j, (Nat.factorial i : ℝ) := by
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin j)).erase ⟨j - 1, by omega⟩,
            wronskian j c x i i = (Nat.factorial (i.1 + 1) : ℝ) := by
          intro i hi
          have hne : i.1 ≠ j - 1 := by
            intro heq
            exact (Finset.ne_of_mem_erase hi) (Fin.ext heq)
          have hlt : i.1 + 1 < j := by omega
          dsimp only [wronskian, Matrix.of_apply]
          rw [if_pos hlt, iteratedDeriv_pow_nat, if_pos le_rfl, Nat.sub_self, pow_zero, mul_one,
              Nat.descFactorial_self]
        rw [Finset.prod_congr rfl hterm]
        have hprod_eq :
            ∏ i ∈ (Finset.univ : Finset (Fin j)).erase ⟨j - 1, by omega⟩, (Nat.factorial (i.1 + 1) : ℝ) =
            ∏ k ∈ Finset.range (j - 1), (Nat.factorial (k + 1) : ℝ) := by
          refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i hi
            have hne : i.1 ≠ j - 1 := fun heq => (Finset.ne_of_mem_erase hi) (Fin.ext heq)
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ _ i₂ _ heq
            exact Fin.ext heq
          · intro k hk
            have hklt : k < j - 1 := Finset.mem_range.mp hk
            refine ⟨⟨k, by omega⟩, ?_, rfl⟩
            exact Finset.mem_erase.mpr ⟨by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega, Finset.mem_univ _⟩
          · intro _ _
            rfl
        rw [hprod_eq]
        have hrng : ∏ i ∈ Finset.range j, (Nat.factorial i : ℝ) =
            (Nat.factorial 0 : ℝ) * ∏ k ∈ Finset.range (j - 1), (Nat.factorial (k + 1) : ℝ) := by
          have hj_eq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj_eq]
          rw [Finset.prod_range_succ']
          ring
        rw [hrng, Nat.factorial_zero, Nat.cast_one, one_mul]
      rw [hdiag_last, hdiag_rest]
      ring
    refine ⟨hdet, fun hcgt => ?_⟩
    rw [hdet]
    have hp1 : 0 < ∏ i ∈ Finset.range j, (Nat.factorial i : ℝ) :=
      Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos i
    have hp2 : 0 < ∏ i ∈ Finset.range j, (c - (i : ℝ)) := by
      refine Finset.prod_pos fun i hi => ?_
      have hilt : i < j := Finset.mem_range.mp hi
      have : (i : ℝ) ≤ (j : ℝ) - 1 := by
        have : i + 1 ≤ j := hilt
        have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
        linarith
      linarith
    have hp3 : 0 < x ^ (c - (j : ℝ)) := Real.rpow_pos_of_pos hx _
    exact mul_pos (mul_pos hp1 hp2) hp3
  · intro c t hc ht h4t
    have hd1 : (1 : ℝ) ≤ (Nat.floor c : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.lt_floor_add_one c
        rw [h0] at this
        norm_num at this
        linarith)
    have hclt : c < (Nat.floor c : ℝ) + 1 := Nat.lt_floor_add_one c
    have hcle : c < 2 * (Nat.floor c : ℝ) := by linarith
    have hnum : 0 < 1 - 2 * c * t / (Nat.floor c : ℝ) := by
      have hdpos : 0 < (Nat.floor c : ℝ) := by linarith
      have : 2 * c * t < (Nat.floor c : ℝ) := by
        have h1 : 2 * c * t < 2 * (2 * (Nat.floor c : ℝ)) * t := by nlinarith
        have h2 : 4 * t * (Nat.floor c : ℝ) < (Nat.floor c : ℝ) := by nlinarith
        linarith
      have : 2 * c * t / (Nat.floor c : ℝ) < 1 := (div_lt_one hdpos).mpr this
      linarith
    exact div_pos hnum (by linarith)
