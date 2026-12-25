import Mathlib
import Conjectures.Collatz.PeakLog

private def T0 (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def X0 : ℕ → ℕ → ℕ := fun t x =>
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => T0 y) t

private def O0 : ℕ → ℕ → Finset ℕ := fun t x =>
  (Finset.range t).filter (fun i => X0 i x % 2 = 1)

private def W0 : ℕ → ℕ → ℕ := fun t x => (O0 t x).card

private noncomputable def D0 : ℕ → ℕ → ℝ := fun A x =>
  (A : ℝ) - (Real.log 3 / Real.log 2) * (W0 A x : ℝ)

private noncomputable def h0fn : ℕ → ℕ → ℝ := fun i x =>
  Real.log (X0 i x : ℝ) / Real.log 2

private noncomputable def c0 : ℕ → ℕ → ℝ := fun i x =>
  Real.log (1 + 1 / (3 * (X0 i x : ℝ))) / Real.log 2

private def J0 : ℕ → ℕ → ℕ → Finset ℕ := fun x s e =>
  (Finset.Ico s e).filter (fun i => X0 i x % 2 = 1)

private lemma log2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private lemma T0_pos (x : ℕ) (hx : 0 < x) : 0 < T0 x := by
  unfold T0
  split_ifs with h
  · have hx2 : 2 ≤ x := by
      have hmod : x % 2 = 0 := h
      omega
    exact Nat.div_pos (by omega) (by norm_num)
  · have hx1 : 1 ≤ x := hx
    have h3 : 4 ≤ 3 * x + 1 := by omega
    exact Nat.div_pos (by omega) (by norm_num)

private lemma X0_pos (t x : ℕ) (hx : 0 < x) : 0 < X0 t x := by
  induction t with
  | zero => simpa [X0] using hx
  | succ t ih =>
    rw [show X0 (t + 1) x = T0 (X0 t x) from rfl]
    exact T0_pos _ ih

private lemma X0_zero (x : ℕ) : X0 0 x = x := rfl

private lemma X0_succ (t x : ℕ) : X0 (t + 1) x = T0 (X0 t x) := rfl

private lemma X0_add (a b x : ℕ) : X0 (a + b) x = X0 a (X0 b x) := by
  induction a with
  | zero => simp [X0]
  | succ a ih =>
    have hadd : a + 1 + b = (a + b) + 1 := by omega
    rw [hadd, X0_succ]
    change T0 (X0 (a + b) x) = X0 (a + 1) (X0 b x)
    rw [ih, X0_succ]

private lemma X0_mul_period (A x : ℕ) (hA : X0 A x = x) :
    ∀ q : ℕ, X0 (A * q) x = x := by
  intro q
  induction q with
  | zero => simp [X0]
  | succ q ih =>
    have hq : A * (q + 1) = A * q + A := by ring
    rw [hq, X0_add, hA, ih]

private lemma X0_mod_period (A x : ℕ) (hApos : 0 < A) (hA : X0 A x = x) (i : ℕ) :
    X0 i x = X0 (i % A) x := by
  have hdiv : A * (i / A) + i % A = i := Nat.div_add_mod i A
  have hcomm : i % A + A * (i / A) = i := by omega
  calc X0 i x = X0 (i % A + A * (i / A)) x := by rw [hcomm]
    _ = X0 (i % A) (X0 (A * (i / A)) x) := X0_add (i % A) (A * (i / A)) x
    _ = X0 (i % A) x := by rw [X0_mul_period A x hA (i / A)]

private lemma c0_nonneg (i x : ℕ) (hx : 0 < x) : 0 ≤ c0 i x := by
  have hX : 0 < X0 i x := X0_pos i x hx
  have hXr : (0 : ℝ) < (X0 i x : ℝ) := by exact_mod_cast hX
  have hden : (0 : ℝ) < 3 * (X0 i x : ℝ) := by positivity
  have hinv : (0 : ℝ) < 1 / (3 * (X0 i x : ℝ)) := by positivity
  have hlog : (0 : ℝ) ≤ Real.log (1 + 1 / (3 * (X0 i x : ℝ))) := by
    exact Real.log_nonneg (by linarith)
  unfold c0
  exact div_nonneg hlog (le_of_lt log2_pos)

private lemma hPeakLog (x t : ℕ) (hx : 1 ≤ x) :
    Real.log (X0 t x : ℝ) - Real.log (x : ℝ) + D0 t x * Real.log 2
      = ∑ i ∈ O0 t x, Real.log (1 + 1 / (3 * (X0 i x : ℝ))) := by
  have h := Conjectures.Collatz.PeakLog
  dsimp only at h
  exact h x t hx

private lemma hPeakLog_div (x t : ℕ) (hx : 0 < x) :
    h0fn t x - h0fn 0 x + D0 t x = ∑ i ∈ O0 t x, c0 i x := by
  have hx1 : 1 ≤ x := hx
  have h := hPeakLog x t hx1
  have h2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  have := congrArg (fun z => z / Real.log 2) h
  have hR : (Real.log (X0 t x : ℝ) - Real.log (x : ℝ) + D0 t x * Real.log 2) / Real.log 2
      = h0fn t x - h0fn 0 x + D0 t x := by
    have hx0 : X0 0 x = x := rfl
    unfold h0fn
    rw [hx0]
    field_simp
  have hL : (∑ i ∈ O0 t x, Real.log (1 + 1 / (3 * (X0 i x : ℝ)))) / Real.log 2
      = ∑ i ∈ O0 t x, c0 i x := by
    rw [Finset.sum_div]
    unfold c0
    rfl
  rwa [hR, hL] at this

private lemma O0_mono (t1 t2 x : ℕ) (h : t1 ≤ t2) : O0 t1 x ⊆ O0 t2 x := by
  intro i hi
  simp only [O0, Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨by omega, hi.2⟩

private lemma h_rel (x i0 i1 : ℕ) (hx : 0 < x) (h01 : i0 ≤ i1) :
    h0fn i1 x - h0fn i0 x
      = (Real.log 3 / Real.log 2) * ((W0 i1 x : ℝ) - (W0 i0 x : ℝ))
        - ((i1 : ℝ) - (i0 : ℝ))
        + ∑ i ∈ O0 i1 x \ O0 i0 x, c0 i x := by
  have h1 := hPeakLog_div x i1 hx
  have h0 := hPeakLog_div x i0 hx
  have hsub : O0 i0 x ⊆ O0 i1 x := O0_mono i0 i1 x h01
  have hsdiff := Finset.sum_sdiff hsub (f := fun i => c0 i x)
  -- hsdiff : sum over O1\O0 + sum over O0 = sum over O1
  have hD : D0 i1 x - D0 i0 x
      = ((i1 : ℝ) - (i0 : ℝ)) - (Real.log 3 / Real.log 2) * ((W0 i1 x : ℝ) - (W0 i0 x : ℝ)) := by
    unfold D0
    ring
  have hsum : (∑ i ∈ O0 i1 x, c0 i x) - (∑ i ∈ O0 i0 x, c0 i x)
      = ∑ i ∈ O0 i1 x \ O0 i0 x, c0 i x := by linarith
  linarith

private lemma cycle_sum_D (x A : ℕ) (hx : 0 < x) (hA : X0 A x = x) :
    D0 A x = ∑ i ∈ O0 A x, c0 i x := by
  have hx1 : 1 ≤ x := hx
  have h := hPeakLog x A hx1
  rw [hA] at h
  have h0 : Real.log (x : ℝ) - Real.log (x : ℝ) = 0 := by ring
  rw [h0, zero_add] at h
  have h2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  have := congrArg (fun z => z / Real.log 2) h
  have hR : D0 A x * Real.log 2 / Real.log 2 = D0 A x := by field_simp
  have hL : (∑ i ∈ O0 A x, Real.log (1 + 1 / (3 * (X0 i x : ℝ)))) / Real.log 2
      = ∑ i ∈ O0 A x, c0 i x := by
    rw [Finset.sum_div]
    unfold c0
    rfl
  rwa [hR, hL] at this

private lemma D0_nonneg (x A : ℕ) (hx : 0 < x) (hA : X0 A x = x) :
    0 ≤ D0 A x := by
  rw [cycle_sum_D x A hx hA]
  exact Finset.sum_nonneg (fun i hi => c0_nonneg i x hx)

private lemma finset_card_le_of_int_diam {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) (hf : Set.InjOn f ↑s) {V : ℝ} (hVnn : 0 ≤ V)
    (hV : ∀ a ∈ s, ∀ b ∈ s, |(f a : ℝ) - (f b : ℝ)| ≤ V) :
    (s.card : ℝ) ≤ V + 1 := by
  by_cases hne : s.Nonempty
  · obtain ⟨amin, hamin_mem, hmin⟩ := Finset.exists_min_image s f hne
    let g : α → ℕ := fun a => Int.toNat (f a - f amin)
    have hg_nonneg : ∀ a ∈ s, 0 ≤ f a - f amin := by
      intro a ha
      exact sub_nonneg.mpr (hmin a ha)
    have hginj : Set.InjOn g ↑s := by
      intro a ha b hb hab
      have ha' : 0 ≤ f a - f amin := hg_nonneg a ha
      have hb' : 0 ≤ f b - f amin := hg_nonneg b hb
      have hga : ((g a : ℕ) : ℤ) = f a - f amin := by
        simp only [g]
        exact Int.toNat_of_nonneg ha'
      have hgb : ((g b : ℕ) : ℤ) = f b - f amin := by
        simp only [g]
        exact Int.toNat_of_nonneg hb'
      have hcast : ((g a : ℕ) : ℤ) = ((g b : ℕ) : ℤ) := by exact_mod_cast hab
      rw [hga, hgb] at hcast
      have hfab : f a = f b := by linarith
      exact hf ha hb hfab
    let T : Finset ℕ := s.image g
    have hTcard : T.card = s.card := by
      symm
      refine Finset.card_bij (fun a _ => g a) ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      · intro a ha b hb h
        exact hginj ha hb h
      · intro t ht
        rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
    have hTne : T.Nonempty := by
      rcases hne with ⟨a, ha⟩
      exact ⟨g a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    let M : ℕ := T.max' hTne
    have hM_mem : M ∈ T := Finset.max'_mem T hTne
    have hM_le : ∀ t ∈ T, t ≤ M := fun t ht => Finset.le_max' T t ht
    have hM_bound : (M : ℝ) ≤ V := by
      rcases Finset.mem_image.mp hM_mem with ⟨a, ha, haM⟩
      have hsub := hV a ha amin hamin_mem
      have hnon : 0 ≤ f a - f amin := hg_nonneg a ha
      have habs : |(f a : ℝ) - (f amin : ℝ)| = (f a : ℝ) - (f amin : ℝ) := by
        rw [abs_of_nonneg]
        exact_mod_cast hnon
      have hgaZ : ((g a : ℕ) : ℤ) = f a - f amin := by
        simp only [g]
        exact Int.toNat_of_nonneg hnon
      have hga_cast : (g a : ℝ) = (f a : ℝ) - (f amin : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hgaZ
        push_cast at this
        exact this
      have hgaM : g a = M := haM
      rw [hgaM] at hga_cast
      linarith
    have hTsub : T ⊆ Finset.range (M + 1) := by
      intro t ht
      have := hM_le t ht
      exact Finset.mem_range.mpr (by omega)
    have hcard_le : T.card ≤ M + 1 := by
      have hle := Finset.card_le_card hTsub
      simpa using hle
    have hreal : (s.card : ℝ) ≤ (M : ℝ) + 1 := by
      have h1 : (T.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcard_le
      rwa [hTcard] at h1
    linarith
  · have hzero : s.card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hzero]
    simp only [Nat.cast_zero]
    linarith

set_option maxHeartbeats 1000000 in
theorem Conjectures.Collatz.RidgeArc : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t;
    let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1);
    let W : ℕ → ℕ → ℕ := fun t x => (O t x).card;
    let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x;
    let a : ℝ := Real.log 3 / Real.log 2;
    let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ);
    let h : ℕ → ℕ → ℝ := fun i x => Real.log (X i x : ℝ) / Real.log 2;
    let J : ℕ → ℕ → ℕ → Finset ℕ := fun x s e => (Finset.Ico s e).filter (fun i => X i x % 2 = 1);
    ∀ x A : ℕ, C x A → ∀ s e : ℕ, s ≤ e → e ≤ s + A → ∀ p q : ℕ, 0 < q → Nat.Coprime p q → ∀ y u : ℝ, 0 ≤ u →
      let L : ℝ := ((J x s e).card : ℝ);
      (((J x s e).filter (fun i => y ≤ h i x ∧ h i x ≤ y + u)).card : ℝ) ≤
        L * (u + 1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)|) + (q : ℝ) * (1 + D A x))) := by
  dsimp only
  intro x A hC s e hse hseA p q hq hcop y u hu
  rcases hC with ⟨hx, hApos, hAx, _hAmin⟩
  change (((J0 x s e).filter (fun i => y ≤ h0fn i x ∧ h0fn i x ≤ y + u)).card : ℝ) ≤
    ((J0 x s e).card : ℝ) * (u + 1 / (q : ℝ) + |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|)
      + (q : ℝ) * (1 + D0 A x)
  let S : Finset ℕ := J0 x s e
  let Lnat : ℕ := S.card
  have hS_mem : ∀ i, i ∈ S ↔ s ≤ i ∧ i < e ∧ X0 i x % 2 = 1 := by
    intro i
    simp only [S, J0, Finset.mem_filter, Finset.mem_Ico]
    tauto
  let eJ : Fin Lnat ≃o S := Finset.orderIsoOfFin S rfl
  let iFun : ℕ → ℕ := fun r => if hr : r < Lnat then (eJ ⟨r, hr⟩ : ℕ) else 0
  have hiFun_of_lt : ∀ r (hr : r < Lnat), iFun r = (eJ ⟨r, hr⟩ : ℕ) := by
    intro r hr
    simp only [iFun, dif_pos hr]
  have hiFun_fin : ∀ k : Fin Lnat, iFun k.val = (eJ k : ℕ) := by
    intro k
    rw [hiFun_of_lt k.val k.isLt]
  have hiFun_mem : ∀ r (hr : r < Lnat), iFun r ∈ S := by
    intro r hr
    rw [hiFun_of_lt r hr]
    exact (eJ ⟨r, hr⟩).property
  have hiFun_mono : ∀ r1 r2, r1 < Lnat → r2 < Lnat → r1 ≤ r2 → iFun r1 ≤ iFun r2 := by
    intro r1 r2 h1 h2 hle
    rw [hiFun_of_lt r1 h1, hiFun_of_lt r2 h2]
    exact eJ.monotone (Fin.mk_le_mk.mpr hle)
  have hiFun_strictMono : ∀ r1 r2, r2 < Lnat → r1 < r2 → iFun r1 < iFun r2 := by
    intro r1 r2 h2 hlt
    have h1 : r1 < Lnat := lt_trans hlt h2
    rw [hiFun_of_lt r1 h1, hiFun_of_lt r2 h2]
    exact eJ.strictMono (Fin.mk_lt_mk.mpr hlt)
  have hiFun_inj : ∀ r1 r2, r1 < Lnat → r2 < Lnat → iFun r1 = iFun r2 → r1 = r2 := by
    intro r1 r2 h1 h2 hEq
    rw [hiFun_of_lt r1 h1, hiFun_of_lt r2 h2] at hEq
    have hsub : eJ ⟨r1, h1⟩ = eJ ⟨r2, h2⟩ := Subtype.ext hEq
    have hfin := eJ.injective hsub
    exact congrArg Fin.val hfin
  let Ccum : ℕ → ℝ := fun n => ∑ r ∈ Finset.range n, c0 (iFun r) x
  have hCcum_zero : Ccum 0 = 0 := by simp only [Ccum, Finset.range_zero, Finset.sum_empty]
  have hCcum_succ : ∀ n, Ccum (n + 1) = Ccum n + c0 (iFun n) x := by
    intro n
    simp only [Ccum, Finset.sum_range_succ]
  have hCcum_mono : ∀ n m, n ≤ m → Ccum n ≤ Ccum m := by
    intro n m hnm
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_subset_range.mpr hnm
    · intro r hr hrn
      exact c0_nonneg (iFun r) x hx
  have hCcum_le_D : Ccum Lnat ≤ D0 A x := by
    have hsumS : Ccum Lnat = ∑ j ∈ S, c0 j x := by
      have himg : (Finset.range Lnat).image iFun = S := by
        ext j
        constructor
        · intro hj
          rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
          rw [Finset.mem_range] at hr
          exact hiFun_mem r hr
        · intro hj
          let z : S := ⟨j, hj⟩
          let r : Fin Lnat := eJ.symm z
          have hrL : r.val < Lnat := r.isLt
          refine Finset.mem_image.mpr ⟨r.val, Finset.mem_range.mpr hrL, ?_⟩
          rw [hiFun_of_lt r.val hrL]
          have hz : eJ r = z := eJ.apply_symm_apply z
          exact congrArg (fun w : S => (w : ℕ)) hz
      have hinj : Set.InjOn iFun ↑(Finset.range Lnat) := by
        intro r1 hr1 r2 hr2 hEq
        simp only [Finset.mem_coe, Finset.mem_range] at hr1 hr2
        exact hiFun_inj r1 r2 hr1 hr2 hEq
      have hsum_image := Finset.sum_image (s := Finset.range Lnat) (g := iFun)
        (f := fun j => c0 j x) hinj
      rw [himg] at hsum_image
      exact hsum_image.symm
    let φ : ℕ → ℕ := fun j => j % A
    have hφ_inj : Set.InjOn φ ↑S := by
      intro j1 hj1 j2 hj2 hEq
      have hm1 := (hS_mem j1).mp hj1
      have hm2 := (hS_mem j2).mp hj2
      have hlt1 : j1 < j2 + A := by omega
      have hlt2 : j2 < j1 + A := by omega
      have hdiv1 : A * (j1 / A) + j1 % A = j1 := Nat.div_add_mod j1 A
      have hdiv2 : A * (j2 / A) + j2 % A = j2 := Nat.div_add_mod j2 A
      have hp_le_q : j1 / A ≤ j2 / A := by
        by_contra hnot
        have hq : j2 / A + 1 ≤ j1 / A := by omega
        have hmul : A * (j2 / A + 1) ≤ A * (j1 / A) := Nat.mul_le_mul_left A hq
        have hring : A * (j2 / A + 1) = A * (j2 / A) + A := by ring
        have hmodr : j1 % A = j2 % A := by simpa only [φ] using hEq
        omega
      have hq_le_p : j2 / A ≤ j1 / A := by
        by_contra hnot
        have hp : j1 / A + 1 ≤ j2 / A := by omega
        have hmul : A * (j1 / A + 1) ≤ A * (j2 / A) := Nat.mul_le_mul_left A hp
        have hring : A * (j1 / A + 1) = A * (j1 / A) + A := by ring
        have hmodr : j1 % A = j2 % A := by simpa only [φ] using hEq
        omega
      have hp : j1 / A = j2 / A := by omega
      have hmul_eq : A * (j1 / A) = A * (j2 / A) := by rw [hp]
      have hmodr : j1 % A = j2 % A := by simpa only [φ] using hEq
      omega
    have hφ_sub : S.image φ ⊆ O0 A x := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, hjS, rfl⟩
      have hm := (hS_mem j).mp hjS
      simp only [O0, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact Nat.mod_lt j hApos
      · rw [← X0_mod_period A x hApos hAx j]
        exact hm.2.2
    have hφ_sum : ∑ j ∈ S, c0 j x = ∑ r ∈ S.image φ, c0 r x := by
      rw [Finset.sum_image (s := S) (g := φ) (f := fun r => c0 r x) hφ_inj]
      apply Finset.sum_congr rfl
      intro j hj
      unfold c0
      rw [X0_mod_period A x hApos hAx j]
    have hleO : ∑ r ∈ S.image φ, c0 r x ≤ ∑ r ∈ O0 A x, c0 r x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hφ_sub
      intro r hrO hrn
      exact c0_nonneg r x hx
    calc Ccum Lnat = ∑ j ∈ S, c0 j x := hsumS
      _ = ∑ r ∈ S.image φ, c0 r x := hφ_sum
      _ ≤ ∑ r ∈ O0 A x, c0 r x := hleO
      _ = D0 A x := (cycle_sum_D x A hx hAx).symm
  have hO_diff : ∀ k1 k2 : Fin Lnat, k1.val ≤ k2.val →
      O0 (iFun k2.val) x \ O0 (iFun k1.val) x
        = (Finset.Ico k1.val k2.val).image iFun := by
    intro k1 k2 hle
    ext j
    constructor
    · intro hj
      simp only [O0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hj
      have hj_lt_i2 : j < iFun k2.val := hj.1.1
      have hj_odd : X0 j x % 2 = 1 := hj.1.2
      have hj_ge_i1 : iFun k1.val ≤ j := by
        by_contra hnot
        have hlt' : j < iFun k1.val := by omega
        have hmem : j ∈ O0 (iFun k1.val) x := by
          simp only [O0, Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt', hj_odd⟩
        exact hj.2 ⟨hlt', hj_odd⟩
      have hi1_ge_s : s ≤ iFun k1.val := ((hS_mem _).mp (hiFun_mem k1.val k1.isLt)).1
      have hi2_lt_e : iFun k2.val < e := ((hS_mem _).mp (hiFun_mem k2.val k2.isLt)).2.1
      have hjS : j ∈ S := by
        rw [hS_mem]
        exact ⟨by omega, by omega, hj_odd⟩
      let z : S := ⟨j, hjS⟩
      let r : Fin Lnat := eJ.symm z
      have hrL : r.val < Lnat := r.isLt
      have hir : iFun r.val = j := by
        rw [hiFun_of_lt r.val hrL]
        have hz : eJ r = z := eJ.apply_symm_apply z
        exact congrArg (fun w : S => (w : ℕ)) hz
      have hk1_le_r : k1 ≤ r := by
        have hsub : eJ k1 ≤ eJ r := by
          change ((eJ k1 : S) : ℕ) ≤ ((eJ r : S) : ℕ)
          rw [← hiFun_fin k1, ← hiFun_fin r, hir]
          exact hj_ge_i1
        have := eJ.symm.monotone hsub
        rwa [eJ.symm_apply_apply, eJ.symm_apply_apply] at this
      have hr_le_k2 : r ≤ k2 := by
        have hsub : eJ r ≤ eJ k2 := by
          change ((eJ r : S) : ℕ) ≤ ((eJ k2 : S) : ℕ)
          rw [← hiFun_fin r, ← hiFun_fin k2, hir]
          exact le_of_lt hj_lt_i2
        have := eJ.symm.monotone hsub
        rwa [eJ.symm_apply_apply, eJ.symm_apply_apply] at this
      have hr_ne_k2 : r ≠ k2 := by
        intro hEq
        rw [hEq] at hir
        omega
      have hval_le : r.val ≤ k2.val := hr_le_k2
      have hval_ne : r.val ≠ k2.val := fun h => hr_ne_k2 (Fin.ext h)
      have hr_lt_k2 : r.val < k2.val := lt_of_le_of_ne hval_le hval_ne
      refine Finset.mem_image.mpr ⟨r.val, ?_, hir⟩
      simp only [Finset.mem_Ico]
      exact ⟨hk1_le_r, hr_lt_k2⟩
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      simp only [Finset.mem_Ico] at hr
      have hrL : r < Lnat := lt_of_lt_of_le hr.2 (le_of_lt k2.isLt)
      have hmemS : iFun r ∈ S := hiFun_mem r hrL
      have hm := (hS_mem _).mp hmemS
      have hi1_le : iFun k1.val ≤ iFun r := hiFun_mono k1.val r k1.isLt hrL hr.1
      have hir_lt_i2 : iFun r < iFun k2.val := hiFun_strictMono r k2.val k2.isLt hr.2
      have hmem2 : iFun r ∈ O0 (iFun k2.val) x := by
        simp only [O0, Finset.mem_filter, Finset.mem_range]
        exact ⟨hir_lt_i2, hm.2.2⟩
      have hmem1 : iFun r ∉ O0 (iFun k1.val) x := by
        intro h1
        simp only [O0, Finset.mem_filter, Finset.mem_range] at h1
        have : iFun r < iFun k1.val := h1.1
        omega
      exact Finset.mem_sdiff.mpr ⟨hmem2, hmem1⟩
  have hO_card_diff : ∀ k1 k2 : Fin Lnat, k1.val ≤ k2.val →
      (O0 (iFun k2.val) x \ O0 (iFun k1.val) x).card = k2.val - k1.val := by
    intro k1 k2 hle
    rw [hO_diff k1 k2 hle]
    have hinj : Set.InjOn iFun ↑(Finset.Ico k1.val k2.val) := by
      intro r1 hr1 r2 hr2 hEq
      simp only [Finset.mem_coe, Finset.mem_Ico] at hr1 hr2
      have h1 : r1 < Lnat := lt_of_lt_of_le hr1.2 (le_of_lt k2.isLt)
      have h2 : r2 < Lnat := lt_of_lt_of_le hr2.2 (le_of_lt k2.isLt)
      exact hiFun_inj r1 r2 h1 h2 hEq
    have hcard : (Finset.Ico k1.val k2.val).card = ((Finset.Ico k1.val k2.val).image iFun).card := by
      refine Finset.card_bij (fun r _ => iFun r) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
      · intro r1 hr1 r2 hr2 hEq
        exact hinj hr1 hr2 hEq
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
        exact ⟨r, hr, rfl⟩
    rw [← hcard, Nat.card_Ico]
  have hO_sum_diff : ∀ k1 k2 : Fin Lnat, k1.val ≤ k2.val →
      ∑ j ∈ O0 (iFun k2.val) x \ O0 (iFun k1.val) x, c0 j x = Ccum k2.val - Ccum k1.val := by
    intro k1 k2 hle
    rw [hO_diff k1 k2 hle]
    have hinj : Set.InjOn iFun ↑(Finset.Ico k1.val k2.val) := by
      intro r1 hr1 r2 hr2 hEq
      simp only [Finset.mem_coe, Finset.mem_Ico] at hr1 hr2
      have h1 : r1 < Lnat := lt_of_lt_of_le hr1.2 (le_of_lt k2.isLt)
      have h2 : r2 < Lnat := lt_of_lt_of_le hr2.2 (le_of_lt k2.isLt)
      exact hiFun_inj r1 r2 h1 h2 hEq
    rw [Finset.sum_image (s := Finset.Ico k1.val k2.val) (g := iFun) (f := fun j => c0 j x) hinj]
    have hsplit : ∑ r ∈ Finset.Ico k1.val k2.val, c0 (iFun r) x
        = (∑ r ∈ Finset.range k2.val, c0 (iFun r) x) - (∑ r ∈ Finset.range k1.val, c0 (iFun r) x) := by
      have hsub := Finset.sum_sdiff (s₁ := Finset.range k1.val) (s₂ := Finset.range k2.val)
        (f := fun r => c0 (iFun r) x) (by intro r hr; simp only [Finset.mem_range] at hr ⊢; omega)
      have hdiff : Finset.range k2.val \ Finset.range k1.val = Finset.Ico k1.val k2.val := by
        ext r
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hdiff] at hsub
      linarith
    rw [hsplit]
  have h_rank_rel : ∀ k1 k2 : Fin Lnat, k1.val ≤ k2.val →
      h0fn (iFun k2.val) x - h0fn (iFun k1.val) x
        = (Real.log 3 / Real.log 2) * ((k2.val - k1.val : ℕ) : ℝ)
          - ((iFun k2.val : ℝ) - (iFun k1.val : ℝ))
          + (Ccum k2.val - Ccum k1.val) := by
    intro k1 k2 hle
    have hi_le : iFun k1.val ≤ iFun k2.val := hiFun_mono k1.val k2.val k1.isLt k2.isLt hle
    have hr := h_rel x (iFun k1.val) (iFun k2.val) hx hi_le
    have hWcast : (W0 (iFun k2.val) x : ℝ) - (W0 (iFun k1.val) x : ℝ)
        = ((W0 (iFun k2.val) x - W0 (iFun k1.val) x : ℕ) : ℝ) := by
      unfold W0
      rw [Nat.cast_sub (Finset.card_le_card (O0_mono _ _ x hi_le))]
    have hWdiff : W0 (iFun k2.val) x - W0 (iFun k1.val) x = k2.val - k1.val := by
      unfold W0
      have hsub : O0 (iFun k1.val) x ⊆ O0 (iFun k2.val) x := O0_mono _ _ x hi_le
      have hcard := Finset.card_sdiff_of_subset hsub
      have hc := hO_card_diff k1 k2 hle
      omega
    have hsumdiff := hO_sum_diff k1 k2 hle
    rw [hr, hWcast, hWdiff, hsumdiff]
  let bandF : Finset (Fin Lnat) :=
    Finset.univ.filter (fun k => y ≤ h0fn (iFun k.val) x ∧ h0fn (iFun k.val) x ≤ y + u)
  have hband_card_eq : bandF.card = (S.filter (fun i => y ≤ h0fn i x ∧ h0fn i x ≤ y + u)).card := by
    refine Finset.card_bij (fun k _ => iFun k.val) ?_ ?_ ?_
    · intro k hk
      simp only [bandF, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_filter.mpr ⟨hiFun_mem k.val k.isLt, hk⟩
    · intro k1 hk1 k2 hk2 hEq
      apply Fin.ext
      exact hiFun_inj k1.val k2.val k1.isLt k2.isLt hEq
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiS, hband⟩
      let z : S := ⟨i, hiS⟩
      let k : Fin Lnat := eJ.symm z
      have hz : eJ k = z := eJ.apply_symm_apply z
      have hval : (eJ k : ℕ) = i := congrArg (fun w : S => (w : ℕ)) hz
      refine ⟨k, ?_, ?_⟩
      · simp only [bandF, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiFun_fin k, hval]
        exact hband
      · rw [hiFun_fin k, hval]
  have hJband : ((J0 x s e).filter (fun i => y ≤ h0fn i x ∧ h0fn i x ≤ y + u)).card = bandF.card := by
    rw [hband_card_eq]
  rw [hJband]
  change (bandF.card : ℝ) ≤ (Lnat : ℝ) * (u + 1 / (q : ℝ) + |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|)
    + (q : ℝ) * (1 + D0 A x)
  have hDnn : 0 ≤ D0 A x := D0_nonneg x A hx hAx
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases hu1 : 1 ≤ u
  · have hcard_le : (bandF.card : ℝ) ≤ (Lnat : ℝ) := by
      have hle := Finset.card_le_card (Finset.subset_univ bandF)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      exact_mod_cast hle
    have h1 : 0 ≤ 1 / (q : ℝ) := by positivity
    have h2 : 0 ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)| := abs_nonneg _
    have h3 : 0 ≤ (q : ℝ) * (1 + D0 A x) := by positivity
    have hLnn : 0 ≤ (Lnat : ℝ) := by positivity
    have hLu : (Lnat : ℝ) ≤ (Lnat : ℝ) * u := by nlinarith
    have htarget : (Lnat : ℝ) * u ≤ (Lnat : ℝ) * (u + 1 / (q : ℝ) + |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|)
        + (q : ℝ) * (1 + D0 A x) := by
      have hprod1 : 0 ≤ (Lnat : ℝ) * (1 / (q : ℝ)) := mul_nonneg hLnn h1
      have hprod2 : 0 ≤ (Lnat : ℝ) * |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)| := mul_nonneg hLnn h2
      nlinarith
    linarith
  · have hu_lt1 : u < 1 := by linarith
    let B : ℕ := (Lnat + q - 1) / q
    have hdivB := Nat.div_add_mod (Lnat + q - 1) q
    have hremB := Nat.mod_lt (Lnat + q - 1) hq
    have hBq_comm : B * q = q * B := by ring
    have hdivB' : B * q + (Lnat + q - 1) % q = Lnat + q - 1 := by
      rw [hBq_comm]
      exact hdivB
    have hL_le_Bq : Lnat ≤ B * q := by
      have hq1 : 1 ≤ q := hq
      omega
    have hBq_lt : B * q < Lnat + q := by omega
    let Mlen : ℕ → ℕ := fun b => min (b * q) Lnat
    let st : ℕ → ℕ := fun b => b * q
    let en : ℕ → ℕ := fun b => min ((b + 1) * q) Lnat
    let rlen : ℕ → ℕ := fun b => en b - st b
    let Eb : ℕ → ℝ := fun b => Ccum (en b - 1) - Ccum (st b)
    let absdiff : ℝ := |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|
    have hst_lt : ∀ b, b < B → st b < Lnat := by
      intro b hb
      have hb1 : b + 1 ≤ B := by omega
      have hmul : (b + 1) * q ≤ B * q := Nat.mul_le_mul_right q hb1
      have hring : (b + 1) * q = b * q + q := by ring
      dsimp only [st]
      omega
    have hst_le_en : ∀ b, b < B → st b ≤ en b := by
      intro b hb
      have hstLt := hst_lt b hb
      dsimp only [en]
      apply le_min
      · dsimp only [st]
        rw [show (b + 1) * q = b * q + q by ring]
        omega
      · dsimp only [st] at hstLt ⊢
        exact le_of_lt hstLt
    have hrlen_pos : ∀ b, b < B → 0 < rlen b := by
      intro b hb
      have hstLt := hst_lt b hb
      dsimp only [rlen, en]
      apply Nat.sub_pos_of_lt
      apply lt_min
      · dsimp only [st]
        rw [show (b + 1) * q = b * q + q by ring]
        omega
      · dsimp only [st]
        exact hstLt
    have hrlen_le_q : ∀ b, b < B → rlen b ≤ q := by
      intro b hb
      dsimp only [rlen, en]
      have h1 : min ((b + 1) * q) Lnat ≤ (b + 1) * q := min_le_left _ _
      have h2 : st b = b * q := rfl
      have h3 : (b + 1) * q = b * q + q := by ring
      omega
    have hMlen_eq_st : ∀ b, b < B → Mlen b = st b := by
      intro b hb
      have hstLt := hst_lt b hb
      dsimp only [Mlen, st]
      exact min_eq_left (le_of_lt hstLt)
    have hMlen_succ : ∀ b, Mlen (b + 1) = en b := fun b => rfl
    have hMlen_B : Mlen B = Lnat := by
      dsimp only [Mlen]
      exact min_eq_right hL_le_Bq
    have hMlen_0 : Mlen 0 = 0 := by simp only [Mlen, Nat.zero_mul, min_eq_left (Nat.zero_le _)]
    have hMlen_mono : ∀ a b, a ≤ b → Mlen a ≤ Mlen b := by
      intro a b hab
      dsimp only [Mlen]
      have hmul : a * q ≤ b * q := Nat.mul_le_mul_right q hab
      by_cases hbL : b * q ≤ Lnat
      · have haL : a * q ≤ Lnat := le_trans hmul hbL
        rw [min_eq_left haL, min_eq_left hbL]
        exact hmul
      · rw [min_eq_right (le_of_not_ge hbL)]
        exact min_le_right _ _
    have hEb_nonneg : ∀ b, b < B → 0 ≤ Eb b := by
      intro b hb
      have hp := hrlen_pos b hb
      have hstLt := hst_lt b hb
      have hle : st b ≤ en b - 1 := by
        dsimp only [rlen] at hp
        omega
      have hmono := hCcum_mono (st b) (en b - 1) hle
      dsimp only [Eb]
      linarith
    have hk_block_props : ∀ b, b < B → ∀ k : Fin Lnat, k.val / q = b →
        st b ≤ k.val ∧ k.val < en b := by
      intro b hb k hkq
      have hdivk := Nat.div_add_mod k.val q
      have hremk := Nat.mod_lt k.val hq
      have hqk : q * (k.val / q) = q * b := by rw [hkq]
      have hqb : b * q = q * b := by ring
      constructor
      · dsimp only [st]
        omega
      · dsimp only [en]
        apply lt_min
        · rw [show (b + 1) * q = b * q + q by ring]
          omega
        · exact k.isLt
    have hblock_bound : ∀ b ∈ Finset.range B,
        ((bandF.filter (fun k => k.val / q = b)).card : ℝ)
          ≤ (q : ℝ) * u + (rlen b : ℝ) * absdiff + (q : ℝ) * Eb b + 1 := by
      intro b hb_range
      rw [Finset.mem_range] at hb_range
      let blkB : Finset (Fin Lnat) := bandF.filter (fun k => k.val / q = b)
      have hstLt : st b < Lnat := hst_lt b hb_range
      have hstFin : Fin Lnat := ⟨st b, hstLt⟩
      let zF : Fin Lnat → ℤ := fun k =>
        (p : ℤ) * ((k.val - st b : ℕ) : ℤ) - (q : ℤ) * ((iFun k.val : ℤ) - (iFun (st b) : ℤ))
      let V : ℝ := (q : ℝ) * u + (rlen b : ℝ) * absdiff + (q : ℝ) * Eb b
      have hVnn : 0 ≤ V := by
        have hEb := hEb_nonneg b hb_range
        have hrle_nn : (0 : ℝ) ≤ (rlen b : ℝ) := by positivity
        have habs_nn : 0 ≤ absdiff := abs_nonneg _
        dsimp only [V]
        have h1 : 0 ≤ (q : ℝ) * u := mul_nonneg (le_of_lt hqR) hu
        have h2 : 0 ≤ (rlen b : ℝ) * absdiff := mul_nonneg hrle_nn habs_nn
        have h3 : 0 ≤ (q : ℝ) * Eb b := mul_nonneg (le_of_lt hqR) hEb
        linarith
      have hno_lt : ∀ a c : Fin Lnat, st b ≤ a.val → a.val < en b →
          st b ≤ c.val → c.val < en b → a.val < c.val → zF a = zF c → False := by
        intro a c ha_st ha_en hc_st hc_en hac hEq
        let j1 : ℕ := a.val - st b
        let j2 : ℕ := c.val - st b
        let d : ℕ := j2 - j1
        have hdpos : 0 < d := by dsimp only [d, j1, j2]; omega
        have hdlt : d < q := by
          have hrle := hrlen_le_q b hb_range
          dsimp only [rlen, en] at hrle
          have ha_st' : b * q ≤ a.val := by simpa only [st] using ha_st
          have hc_st' : b * q ≤ c.val := by simpa only [st] using hc_st
          have hc_en' : c.val < min ((b + 1) * q) Lnat := by simpa only [en] using hc_en
          have hd_eq : d = c.val - a.val := by
            dsimp only [d, j1, j2]
            omega
          rw [hd_eq]
          omega
        have hi_le : iFun a.val ≤ iFun c.val := hiFun_mono a.val c.val a.isLt c.isLt (le_of_lt hac)
        let e : ℕ := iFun c.val - iFun a.val
        have hie : iFun c.val = iFun a.val + e := by dsimp only [e]; omega
        have hj2' : (c.val - st b : ℕ) = (a.val - st b) + d := by dsimp only [d, j1, j2]; omega
        have hsub : (p : ℤ) * (d : ℤ) = (q : ℤ) * (e : ℤ) := by
          have hz0 : zF c - zF a = 0 := sub_eq_zero.mpr hEq.symm
          simp only [zF] at hz0
          rw [hj2', hie] at hz0
          push_cast at hz0
          ring_nf at hz0
          linarith
        have hsubNat : p * d = q * e := by exact_mod_cast hsub
        have hdvd : q ∣ p * d := ⟨e, hsubNat⟩
        have hqdvd : q ∣ d := hcop.symm.dvd_of_dvd_mul_left hdvd
        exact Nat.not_dvd_of_pos_of_lt hdpos hdlt hqdvd
      have hz_inj : Set.InjOn zF ↑blkB := by
        intro k1 hk1 k2 hk2 hzEq
        simp only [blkB, bandF, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        have hk1prop := hk_block_props b hb_range k1 hk1.2
        have hk2prop := hk_block_props b hb_range k2 hk2.2
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hno_lt k1 k2 hk1prop.1 hk1prop.2 hk2prop.1 hk2prop.2 hlt hzEq
        · exact hno_lt k2 k1 hk2prop.1 hk2prop.2 hk1prop.1 hk1prop.2 hgt hzEq.symm
      have hzrel : ∀ k : Fin Lnat, k.val / q = b → (zF k : ℝ) =
          (q : ℝ) * (h0fn (iFun k.val) x - h0fn (iFun (st b)) x)
            - ((k.val - st b : ℕ) : ℝ) * ((q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ))
            - (q : ℝ) * (Ccum k.val - Ccum (st b)) := by
        intro k hkq
        have hkprop := hk_block_props b hb_range k hkq
        have hrel := h_rank_rel (⟨st b, hstLt⟩ : Fin Lnat) k (by simpa using hkprop.1)
        have hrelR : h0fn (iFun k.val) x - h0fn (iFun (st b)) x
            = (Real.log 3 / Real.log 2) * ((k.val - st b : ℕ) : ℝ)
              - ((iFun k.val : ℝ) - (iFun (st b) : ℝ))
              + (Ccum k.val - Ccum (st b)) := by
          simpa using hrel
        simp only [zF]
        push_cast
        rw [hrelR]
        ring
      have hz_diam : ∀ k1 ∈ blkB, ∀ k2 ∈ blkB,
          |(zF k1 : ℝ) - (zF k2 : ℝ)| ≤ V := by
        intro k1 hk1 k2 hk2
        simp only [blkB, bandF, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        have hk1prop := hk_block_props b hb_range k1 hk1.2
        have hk2prop := hk_block_props b hb_range k2 hk2.2
        have hz1 := hzrel k1 hk1.2
        have hz2 := hzrel k2 hk2.2
        have hz_diff_eq : (zF k1 : ℝ) - (zF k2 : ℝ)
            = (q : ℝ) * (h0fn (iFun k1.val) x - h0fn (iFun k2.val) x)
              - (((k1.val - st b : ℕ) : ℝ) - ((k2.val - st b : ℕ) : ℝ))
                * ((q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ))
              - (q : ℝ) * (Ccum k1.val - Ccum k2.val) := by
          rw [hz1, hz2]
          ring
        have hband1 : y ≤ h0fn (iFun k1.val) x ∧ h0fn (iFun k1.val) x ≤ y + u := hk1.1
        have hband2 : y ≤ h0fn (iFun k2.val) x ∧ h0fn (iFun k2.val) x ≤ y + u := hk2.1
        have hh : |h0fn (iFun k1.val) x - h0fn (iFun k2.val) x| ≤ u := by
          rw [abs_le]
          constructor <;> linarith [hband1.1, hband1.2, hband2.1, hband2.2]
        have hj1_lt : k1.val - st b < rlen b := by
          dsimp only [rlen]; omega
        have hj2_lt : k2.val - st b < rlen b := by
          dsimp only [rlen]; omega
        have hjabs : |((k1.val - st b : ℕ) : ℝ) - ((k2.val - st b : ℕ) : ℝ)| ≤ (rlen b : ℝ) := by
          rw [abs_le]
          constructor
          · have h1 : (0 : ℝ) ≤ ((k1.val - st b : ℕ) : ℝ) := by positivity
            have h2 : ((k2.val - st b : ℕ) : ℝ) < (rlen b : ℝ) := by exact_mod_cast hj2_lt
            linarith
          · have h1 : (0 : ℝ) ≤ ((k2.val - st b : ℕ) : ℝ) := by positivity
            have h2 : ((k1.val - st b : ℕ) : ℝ) < (rlen b : ℝ) := by exact_mod_cast hj1_lt
            linarith
        have hlow1 : st b ≤ k1.val := hk1prop.1
        have hup1 : k1.val ≤ en b - 1 := by
          have hp := hrlen_pos b hb_range
          dsimp only [rlen] at hp
          omega
        have hlow2 : st b ≤ k2.val := hk2prop.1
        have hup2 : k2.val ≤ en b - 1 := by
          have hp := hrlen_pos b hb_range
          dsimp only [rlen] at hp
          omega
        have hc1lo : Ccum (st b) ≤ Ccum k1.val := hCcum_mono _ _ hlow1
        have hc1hi : Ccum k1.val ≤ Ccum (en b - 1) := hCcum_mono _ _ hup1
        have hc2lo : Ccum (st b) ≤ Ccum k2.val := hCcum_mono _ _ hlow2
        have hc2hi : Ccum k2.val ≤ Ccum (en b - 1) := hCcum_mono _ _ hup2
        have hcabs : |Ccum k1.val - Ccum k2.val| ≤ Eb b := by
          rw [abs_le]
          constructor <;> dsimp only [Eb] <;> linarith
        have hA : (0 : ℝ) ≤ (q : ℝ) := le_of_lt hqR
        have htri : |(zF k1 : ℝ) - (zF k2 : ℝ)|
            ≤ (q : ℝ) * |h0fn (iFun k1.val) x - h0fn (iFun k2.val) x|
              + |((k1.val - st b : ℕ) : ℝ) - ((k2.val - st b : ℕ) : ℝ)| * absdiff
              + (q : ℝ) * |Ccum k1.val - Ccum k2.val| := by
          rw [hz_diff_eq]
          let A1 : ℝ := (q : ℝ) * (h0fn (iFun k1.val) x - h0fn (iFun k2.val) x)
          let B1 : ℝ := (((k1.val - st b : ℕ) : ℝ) - ((k2.val - st b : ℕ) : ℝ))
            * ((q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ))
          let C1 : ℝ := (q : ℝ) * (Ccum k1.val - Ccum k2.val)
          have h1 : |A1 - B1 - C1| ≤ |A1| + |B1| + |C1| := by
            have h12 : |A1 - B1| ≤ |A1| + |B1| := by
              have := abs_add_le A1 (-B1)
              simpa [sub_eq_add_neg, abs_neg] using this
            have h123 : |(A1 - B1) - C1| ≤ |A1 - B1| + |C1| := by
              have := abs_add_le (A1 - B1) (-C1)
              simpa [sub_eq_add_neg, abs_neg] using this
            linarith
          have hA1 : |A1| = (q : ℝ) * |h0fn (iFun k1.val) x - h0fn (iFun k2.val) x| := by
            simp only [A1, abs_mul, abs_of_pos hqR]
          have hB1 : |B1| = |((k1.val - st b : ℕ) : ℝ) - ((k2.val - st b : ℕ) : ℝ)| * absdiff := by
            simp only [B1, abs_mul, absdiff, mul_comm]
          have hC1 : |C1| = (q : ℝ) * |Ccum k1.val - Ccum k2.val| := by
            simp only [C1, abs_mul, abs_of_pos hqR]
          change |A1 - B1 - C1| ≤ (q : ℝ) * |h0fn (iFun k1.val) x - h0fn (iFun k2.val) x|
              + |((k1.val - st b : ℕ) : ℝ) - ((k2.val - st b : ℕ) : ℝ)| * absdiff
              + (q : ℝ) * |Ccum k1.val - Ccum k2.val|
          rw [← hA1, ← hB1, ← hC1]
          exact h1
        have hterm1 : (q : ℝ) * |h0fn (iFun k1.val) x - h0fn (iFun k2.val) x| ≤ (q : ℝ) * u :=
          mul_le_mul_of_nonneg_left hh hA
        have hterm2 : |((k1.val - st b : ℕ) : ℝ) - ((k2.val - st b : ℕ) : ℝ)| * absdiff
            ≤ (rlen b : ℝ) * absdiff := mul_le_mul_of_nonneg_right hjabs (abs_nonneg _)
        have hterm3 : (q : ℝ) * |Ccum k1.val - Ccum k2.val| ≤ (q : ℝ) * Eb b :=
          mul_le_mul_of_nonneg_left hcabs hA
        dsimp only [V]
        linarith
      have hcard_le := finset_card_le_of_int_diam blkB zF hz_inj hVnn hz_diam
      dsimp only [V] at hcard_le
      exact hcard_le
    have hband_sum : (bandF.card : ℝ) = ∑ b ∈ Finset.range B,
        ((bandF.filter (fun k => k.val / q = b)).card : ℝ) := by
      have hmaps : Set.MapsTo (fun k : Fin Lnat => k.val / q) ↑bandF ↑(Finset.range B) := by
        intro k hk
        simp only [Finset.mem_coe, Finset.mem_range]
        have hkval : k.val < Lnat := k.isLt
        have hlt : k.val < B * q := lt_of_lt_of_le hkval hL_le_Bq
        have hlt' : k.val < q * B := by rwa [mul_comm] at hlt
        exact Nat.div_lt_of_lt_mul hlt'
      have hcard := Finset.card_eq_sum_card_fiberwise (s := bandF)
        (f := fun k : Fin Lnat => k.val / q) (t := Finset.range B) hmaps
      have hcast := congrArg (fun z : ℕ => (z : ℝ)) hcard
      push_cast at hcast
      exact hcast
    have hsum_rlen : ∑ b ∈ Finset.range B, (rlen b : ℝ) = (Lnat : ℝ) := by
      have hstep : ∀ b ∈ Finset.range B,
          (rlen b : ℝ) = (Mlen (b + 1) : ℝ) - (Mlen b : ℝ) := by
        intro b hb
        rw [Finset.mem_range] at hb
        have hEqNat : rlen b = Mlen (b + 1) - Mlen b := by
          have hstEq := hMlen_eq_st b hb
          rw [hstEq, hMlen_succ b]
        rw [hEqNat]
        have hmono : Mlen b ≤ Mlen (b + 1) := hMlen_mono b (b + 1) (by omega)
        rw [Nat.cast_sub hmono]
      calc ∑ b ∈ Finset.range B, (rlen b : ℝ)
          = ∑ b ∈ Finset.range B, ((Mlen (b + 1) : ℝ) - (Mlen b : ℝ)) :=
              Finset.sum_congr rfl hstep
        _ = (Mlen B : ℝ) - (Mlen 0 : ℝ) := Finset.sum_range_sub (fun b : ℕ => (Mlen b : ℝ)) B
        _ = (Lnat : ℝ) := by rw [hMlen_B, hMlen_0]; norm_num
    have hsum_Eb : ∑ b ∈ Finset.range B, Eb b ≤ D0 A x := by
      have hstep : ∀ b ∈ Finset.range B,
          Eb b ≤ Ccum (Mlen (b + 1)) - Ccum (Mlen b) := by
        intro b hb
        rw [Finset.mem_range] at hb
        have hstEq := hMlen_eq_st b hb
        have henEq : Mlen (b + 1) = en b := hMlen_succ b
        have hmono1 : Ccum (en b - 1) ≤ Ccum (en b) := hCcum_mono _ _ (Nat.sub_le _ _)
        have hle1 := sub_le_sub_right hmono1 (Ccum (st b))
        have hCeq2 : Ccum (en b) = Ccum (Mlen (b + 1)) := by rw [hMlen_succ b]
        have hCeq1 : Ccum (st b) = Ccum (Mlen b) := by rw [hstEq]
        rw [hCeq2, hCeq1] at hle1
        dsimp only [Eb]
        rw [hCeq1]
        exact hle1
      have hsum := Finset.sum_le_sum hstep
      have htele : ∑ b ∈ Finset.range B, (Ccum (Mlen (b + 1)) - Ccum (Mlen b))
          = Ccum (Mlen B) - Ccum (Mlen 0) := Finset.sum_range_sub (fun b : ℕ => Ccum (Mlen b)) B
      rw [htele, hMlen_B, hMlen_0, hCcum_zero, sub_zero] at hsum
      exact le_trans hsum hCcum_le_D
    have hsum_le : (bandF.card : ℝ) ≤
        ∑ b ∈ Finset.range B, ((q : ℝ) * u + (rlen b : ℝ) * absdiff + (q : ℝ) * Eb b + 1) := by
      rw [hband_sum]
      exact Finset.sum_le_sum (fun b hb => hblock_bound b hb)
    have hRHS_eq : ∑ b ∈ Finset.range B,
          ((q : ℝ) * u + (rlen b : ℝ) * absdiff + (q : ℝ) * Eb b + 1)
        = (B : ℝ) * ((q : ℝ) * u) + (Lnat : ℝ) * absdiff
          + (q : ℝ) * (∑ b ∈ Finset.range B, Eb b) + (B : ℝ) := by
      have hterm1 : ∑ b ∈ Finset.range B, ((q : ℝ) * u) = (B : ℝ) * ((q : ℝ) * u) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hterm2 : ∑ b ∈ Finset.range B, ((rlen b : ℝ) * absdiff) = (Lnat : ℝ) * absdiff := by
        rw [← Finset.sum_mul, hsum_rlen]
      have hterm3 : ∑ b ∈ Finset.range B, ((q : ℝ) * Eb b) = (q : ℝ) * (∑ b ∈ Finset.range B, Eb b) := by
        rw [Finset.mul_sum]
      have hterm4 : ∑ b ∈ Finset.range B, (1 : ℝ) = (B : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp
      have hsplit : ∑ b ∈ Finset.range B, ((q : ℝ) * u + (rlen b : ℝ) * absdiff + (q : ℝ) * Eb b + 1)
          = (∑ b ∈ Finset.range B, ((q : ℝ) * u)) + (∑ b ∈ Finset.range B, ((rlen b : ℝ) * absdiff))
            + (∑ b ∈ Finset.range B, ((q : ℝ) * Eb b)) + (∑ b ∈ Finset.range B, (1 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [hsplit, hterm1, hterm2, hterm3, hterm4]
    have hmain_bound : (bandF.card : ℝ) ≤
        (B : ℝ) * ((q : ℝ) * u) + (Lnat : ℝ) * absdiff + (q : ℝ) * D0 A x + (B : ℝ) := by
      rw [hRHS_eq] at hsum_le
      have hqEb : (q : ℝ) * (∑ b ∈ Finset.range B, Eb b) ≤ (q : ℝ) * D0 A x :=
        mul_le_mul_of_nonneg_left hsum_Eb (le_of_lt hqR)
      linarith
    let δ : ℕ := B * q - Lnat
    have hBq_eq : Lnat + δ = B * q := by dsimp only [δ]; omega
    have hδ_lt_q : δ < q := by dsimp only [δ]; omega
    have hδ_le : δ ≤ q - 1 := by omega
    have hBqR : (B : ℝ) * (q : ℝ) = (Lnat : ℝ) + (δ : ℝ) := by exact_mod_cast hBq_eq.symm
    have hδ_ltR : (δ : ℝ) < (q : ℝ) := by exact_mod_cast hδ_lt_q
    have h_final_alg : (B : ℝ) * ((q : ℝ) * u) + (B : ℝ)
        ≤ (Lnat : ℝ) * u + (Lnat : ℝ) / (q : ℝ) + (q : ℝ) := by
      have hBexpr : (B : ℝ) = ((Lnat : ℝ) + (δ : ℝ)) / (q : ℝ) := by
        field_simp
        linarith
      rw [hBexpr]
      have h1 : (((Lnat : ℝ) + (δ : ℝ)) / (q : ℝ)) * ((q : ℝ) * u)
          = (Lnat : ℝ) * u + (δ : ℝ) * u := by
        field_simp
      have h2 : ((Lnat : ℝ) + (δ : ℝ)) / (q : ℝ) = (Lnat : ℝ) / (q : ℝ) + (δ : ℝ) / (q : ℝ) := by
        ring
      rw [h1, h2]
      have hδnn : (0 : ℝ) ≤ (δ : ℝ) := by positivity
      have hδu : (δ : ℝ) * u ≤ (δ : ℝ) := by nlinarith
      have hδleR : (δ : ℝ) ≤ (q : ℝ) - 1 := by
        have h1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          have hcast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
            have hnat : (q - 1) + 1 = q := Nat.sub_add_cancel (Nat.succ_le_of_lt hq)
            exact_mod_cast hnat
          linarith
        rw [← h1]
        exact_mod_cast hδ_le
      have hδq_lt : (δ : ℝ) / (q : ℝ) < 1 := by
        rw [div_lt_iff₀ hqR]
        linarith
      linarith
    have h_final : (bandF.card : ℝ) ≤
        (Lnat : ℝ) * (u + 1 / (q : ℝ) + absdiff) + (q : ℝ) * (1 + D0 A x) := by
      have hcomb : (B : ℝ) * ((q : ℝ) * u) + (Lnat : ℝ) * absdiff + (q : ℝ) * D0 A x + (B : ℝ)
          ≤ (Lnat : ℝ) * u + (Lnat : ℝ) / (q : ℝ) + (Lnat : ℝ) * absdiff
            + (q : ℝ) + (q : ℝ) * D0 A x := by
        linarith [h_final_alg]
      have htarget_eq : (Lnat : ℝ) * u + (Lnat : ℝ) / (q : ℝ) + (Lnat : ℝ) * absdiff
            + (q : ℝ) + (q : ℝ) * D0 A x
          = (Lnat : ℝ) * (u + 1 / (q : ℝ) + absdiff) + (q : ℝ) * (1 + D0 A x) := by
        ring
      rw [htarget_eq] at hcomb
      linarith
    simpa only [absdiff] using h_final
