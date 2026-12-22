import Mathlib

open Filter MeasureTheory Set
open scoped Topology ENNReal

theorem Conjectures.Goldbach.BsdClosureRadcomSeedC03cLimit :
    ∀ {ι : Type*} {l : Filter ι} {μ : ι → MeasureTheory.Measure ℝ}
      {ν : MeasureTheory.Measure ℝ},
      (∀ i, MeasureTheory.IsFiniteMeasureOnCompacts (μ i)) →
      MeasureTheory.IsFiniteMeasureOnCompacts ν →
      MeasureTheory.NullSingletonClass ν →
      (∀ ⦃a b : ℝ⦄, a < b →
        Filter.Tendsto (fun i => (μ i).real (Set.Ioc a b)) l
          (nhds (ν.real (Set.Ioc a b)))) →
      ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        Filter.Tendsto (fun i => ∫ x, f x ∂(μ i)) l (nhds (∫ x, f x ∂ν)) := by
  classical
  intro ι l μ ν hμ hν hν0 hconv f hfcont hcf

  obtain ⟨R, hRpos, hsub_ball⟩ :=
    hcf.isCompact.isBounded.subset_ball_lt 0 (0 : ℝ)
  let A : ℝ := -R
  let B : ℝ := R
  have hA_lt_B : A < B := by
    dsimp [A, B]
    linarith
  have hsupp_Ioc : Function.support f ⊆ Set.Ioc A B := by
    intro x hx
    have hx_t : x ∈ tsupport f := subset_tsupport f hx
    have hx_ball : x ∈ Metric.ball (0 : ℝ) R := hsub_ball hx_t
    rw [Metric.mem_ball, Real.dist_eq] at hx_ball
    have hx_abs : |x| < R := by simpa using hx_ball
    rw [abs_lt] at hx_abs
    exact ⟨by dsimp [A]; linarith [hx_abs.1], by dsimp [B]; linarith [hx_abs.2]⟩

  rw [Metric.tendsto_nhds]
  intro η hη
  let mν : ℝ := ν.real (Set.Ioc A B)
  have hmν_nonneg : 0 ≤ mν := measureReal_nonneg
  let C : ℝ := mν + 1
  have hCpos : 0 < C := by
    dsimp [C]
    linarith
  let ε : ℝ := η / (3 * C)
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  have hεC : ε * C = η / 3 := by
    dsimp [ε]
    field_simp [hCpos.ne']

  have hbound_event : ∀ᶠ i in l, (μ i).real (Set.Ioc A B) ≤ C := by
    have hlim := hconv hA_lt_B
    have hev := (tendsto_order.1 hlim).2 C (by dsimp [C]; linarith)
    filter_upwards [hev] with i hi
    exact le_of_lt hi

  have hunif : UniformContinuousOn f (Set.Icc A B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hfcont.continuousOn
  have hunif' := Metric.uniformContinuousOn_iff_le.1 hunif ε hεpos
  obtain ⟨δ, hδpos, hδ⟩ := hunif'

  have hBsubA : 0 < B - A := sub_pos.mpr hA_lt_B
  obtain ⟨N, hNgt⟩ := exists_nat_gt ((B - A) / δ)
  have hNpos : 0 < N := by
    have hNpos_real : (0 : ℝ) < (N : ℝ) :=
      lt_trans (div_pos hBsubA hδpos) hNgt
    exact_mod_cast hNpos_real
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
  let step : ℝ := (B - A) / (N : ℝ)
  have hstep_pos : 0 < step := by
    dsimp [step]
    exact div_pos hBsubA (by exact_mod_cast hNpos)
  have hstep_lt_delta : step < δ := by
    have h1 : B - A < (N : ℝ) * δ := by
      have := (div_lt_iff₀ hδpos).mp hNgt
      linarith
    rw [show step = (B - A) / (N : ℝ) from rfl]
    rw [div_lt_iff₀ (by exact_mod_cast hNpos)]
    linarith
  let x : ℕ → ℝ := fun k => A + (k : ℝ) * step
  have hx0 : x 0 = A := by simp [x]
  have hmulN : (N : ℝ) * step = B - A := by
    dsimp [step]
    field_simp [hNne]
  have hxN : x N = B := by
    dsimp [x]
    rw [hmulN]
    ring
  have hx_succ : ∀ k : ℕ, x (k + 1) = x k + step := by
    intro k
    dsimp [x]
    push_cast
    ring
  have hx_lt_succ : ∀ k : ℕ, x k < x (k + 1) := by
    intro k
    rw [hx_succ]
    linarith
  have hxmono : Monotone x := by
    intro i j hij
    dsimp [x]
    have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hmul : (i : ℝ) * step ≤ (j : ℝ) * step :=
      mul_le_mul_of_nonneg_right hijR hstep_pos.le
    linarith
  have hxA_le : ∀ k : ℕ, A ≤ x k := by
    intro k
    dsimp [x]
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    have := mul_nonneg hk0 hstep_pos.le
    linarith
  have hx_le_B : ∀ {k : ℕ}, k ≤ N → x k ≤ B := by
    intro k hk
    dsimp [x]
    have hkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hmul : (k : ℝ) * step ≤ (N : ℝ) * step :=
      mul_le_mul_of_nonneg_right hkR hstep_pos.le
    calc A + (k : ℝ) * step ≤ A + (N : ℝ) * step := by linarith
      _ = x N := rfl
      _ = B := hxN
  have hstep_sub : ∀ k : ℕ, x (k + 1) - x k = step := by
    intro k
    rw [hx_succ]
    ring

  let s : ℕ → Set ℝ := fun k => Set.Ioc (x k) (x (k + 1))
  have hdisj : Set.PairwiseDisjoint ((Finset.range N : Finset ℕ) : Set ℕ) s := by
    intro i hi j hj hij
    simpa [s, Nat.succ_eq_add_one] using
      (hxmono.pairwise_disjoint_on_Ioc_succ hij)
  have hsubset_AB : ∀ k ∈ Finset.range N, s k ⊆ Set.Ioc A B := by
    intro k hk y hy
    have hklt : k < N := Finset.mem_range.mp hk
    have hk1le : k + 1 ≤ N := by omega
    have hxk_ge : A ≤ x k := hxA_le k
    have hxk1_le : x (k + 1) ≤ B := hx_le_B hk1le
    exact ⟨lt_of_le_of_lt hxk_ge hy.1, hy.2.trans hxk1_le⟩
  have hunion : (⋃ k ∈ Finset.range N, s k) = Set.Ioc A B := by
    apply Set.Subset.antisymm
    · intro y hy
      simp only [Set.mem_iUnion] at hy
      rcases hy with ⟨k, hk, hyk⟩
      exact hsubset_AB k hk hyk
    · intro y hy
      have hsub := Ioc_subset_biUnion_Ioc N x
      have hy' : y ∈ Set.Ioc (x 0) (x N) := by
        simpa [hx0, hxN] using hy
      simpa [s] using hsub hy'

  have interval_error :
      ∀ (ρ : Measure ℝ), IsFiniteMeasureOnCompacts ρ →
        ∀ k ∈ Finset.range N,
          |(∫ y in s k, f y ∂ρ) - f (x k) * ρ.real (s k)|
            ≤ ε * ρ.real (s k) := by
    intro ρ hρfin k hk
    haveI : IsFiniteMeasureOnCompacts ρ := hρfin
    have hklt : k < N := Finset.mem_range.mp hk
    have hk1le : k + 1 ≤ N := by omega
    have hk_le : k ≤ N := by omega
    have hxk_Icc : x k ∈ Set.Icc A B := ⟨hxA_le k, hx_le_B hk_le⟩
    have hIoc_Icc : s k ⊆ Set.Icc A B := by
      intro y hy
      exact ⟨le_trans (hxA_le k) (le_of_lt hy.1), hy.2.trans (hx_le_B hk1le)⟩
    have hosc : ∀ y ∈ s k, ‖f y - f (x k)‖ ≤ ε := by
      intro y hy
      have hy_Icc : y ∈ Set.Icc A B := hIoc_Icc hy
      have hdist_le : dist y (x k) ≤ δ := by
        rw [Real.dist_eq]
        have hy_gt : x k < y := hy.1
        have hy_le : y ≤ x (k + 1) := hy.2
        have hnonneg : 0 ≤ y - x k := le_of_lt (sub_pos.mpr hy_gt)
        rw [abs_of_nonneg hnonneg]
        calc y - x k ≤ x (k + 1) - x k := by linarith
          _ = step := hstep_sub k
          _ ≤ δ := le_of_lt hstep_lt_delta
      have hfd : dist (f y) (f (x k)) ≤ ε :=
        hδ y hy_Icc (x k) hxk_Icc hdist_le
      simpa [Real.dist_eq, Real.norm_eq_abs] using hfd
    have hρ_int : Integrable f ρ := hfcont.integrable_of_hasCompactSupport hcf
    have hρ_s_lt : ρ (s k) < (⊤ : ℝ≥0∞) :=
      measure_Ioc_lt_top
    have hρ_s_ne : ρ (s k) ≠ ⊤ := hρ_s_lt.ne
    have hconst_int : IntegrableOn (fun _ : ℝ => f (x k)) (s k) ρ :=
      integrableOn_const hρ_s_ne
    have hsub_int :
        (∫ y in s k, (f y - f (x k)) ∂ρ) =
          (∫ y in s k, f y ∂ρ) - f (x k) * ρ.real (s k) := by
      rw [integral_sub hρ_int.integrableOn hconst_int, setIntegral_const, smul_eq_mul]
      ring
    calc
      |(∫ y in s k, f y ∂ρ) - f (x k) * ρ.real (s k)|
          = |∫ y in s k, (f y - f (x k)) ∂ρ| := by rw [hsub_int]
      _ ≤ ε * ρ.real (s k) := by
        have hnorm := norm_setIntegral_le_of_norm_le_const
          (f := fun y : ℝ => f y - f (x k)) (μ := ρ) (s := s k) (C := ε)
          measure_Ioc_lt_top hosc
        simpa [Real.norm_eq_abs] using hnorm

  have partition_bound :
      ∀ (ρ : Measure ℝ), IsFiniteMeasureOnCompacts ρ →
        |(∫ y, f y ∂ρ) -
          ∑ k ∈ Finset.range N, f (x k) * ρ.real (s k)|
          ≤ ε * ρ.real (Set.Ioc A B) := by
    intro ρ hρfin
    haveI : IsFiniteMeasureOnCompacts ρ := hρfin
    have hρ_int : Integrable f ρ := hfcont.integrable_of_hasCompactSupport hcf
    have hInt_eq : (∫ y, f y ∂ρ) = ∫ y in Set.Ioc A B, f y ∂ρ := by
      rw [← integral_indicator (s := Set.Ioc A B) (f := f) (μ := ρ) measurableSet_Ioc,
        Set.indicator_eq_self.2 hsupp_Ioc]
    have hpart_int :
        (∫ y in Set.Ioc A B, f y ∂ρ) =
          ∑ k ∈ Finset.range N, ∫ y in s k, f y ∂ρ := by
      rw [← hunion]
      exact integral_biUnion_finset (Finset.range N)
        (fun k _ => measurableSet_Ioc) hdisj
        (fun k _ => hρ_int.integrableOn)
    have hmeasure_sum :
        ρ.real (Set.Ioc A B) = ∑ k ∈ Finset.range N, ρ.real (s k) := by
      rw [← hunion]
      exact measureReal_biUnion_finset hdisj
        (fun k _ => measurableSet_Ioc)
        (fun k _ => measure_Ioc_lt_top.ne)
    have hdiff_eq :
        (∫ y, f y ∂ρ) -
            ∑ k ∈ Finset.range N, f (x k) * ρ.real (s k)
          = ∑ k ∈ Finset.range N,
              ((∫ y in s k, f y ∂ρ) - f (x k) * ρ.real (s k)) := by
      rw [hInt_eq, hpart_int, Finset.sum_sub_distrib]
    calc
      |(∫ y, f y ∂ρ) -
          ∑ k ∈ Finset.range N, f (x k) * ρ.real (s k)|
          = |∑ k ∈ Finset.range N,
              ((∫ y in s k, f y ∂ρ) - f (x k) * ρ.real (s k))| := by
        rw [hdiff_eq]
      _ ≤ ∑ k ∈ Finset.range N,
            |(∫ y in s k, f y ∂ρ) - f (x k) * ρ.real (s k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, ε * ρ.real (s k) := by
        refine Finset.sum_le_sum ?_
        intro k hk
        exact interval_error ρ hρfin k hk
      _ = ε * ∑ k ∈ Finset.range N, ρ.real (s k) := by
        rw [Finset.mul_sum]
      _ = ε * ρ.real (Set.Ioc A B) := by
        rw [hmeasure_sum]

  have hS_tendsto :
      Tendsto (fun i => ∑ k ∈ Finset.range N, f (x k) * (μ i).real (s k))
        l (nhds (∑ k ∈ Finset.range N, f (x k) * ν.real (s k))) := by
    refine tendsto_finsetSum (Finset.range N) ?_
    intro k hk
    exact Filter.Tendsto.const_mul (f (x k)) (hconv (hx_lt_succ k))

  have hS_event : ∀ᶠ i in l,
      dist (∑ k ∈ Finset.range N, f (x k) * (μ i).real (s k))
        (∑ k ∈ Finset.range N, f (x k) * ν.real (s k)) < η / 3 :=
    (Metric.tendsto_nhds.1 hS_tendsto (η / 3) (by positivity))

  have hν_mass_le : ν.real (Set.Ioc A B) ≤ C := by
    dsimp [C]
    linarith

  filter_upwards [hbound_event, hS_event] with i hi_mass hi_Sdist
  let Ii : ℝ := ∫ y, f y ∂(μ i)
  let Iν : ℝ := ∫ y, f y ∂ν
  let Si : ℝ := ∑ k ∈ Finset.range N, f (x k) * (μ i).real (s k)
  let Sν : ℝ := ∑ k ∈ Finset.range N, f (x k) * ν.real (s k)
  have hμb : |Ii - Si| ≤ ε * (μ i).real (Set.Ioc A B) :=
    partition_bound (μ i) (hμ i)
  have hνb : |Iν - Sν| ≤ ε * ν.real (Set.Ioc A B) :=
    partition_bound ν hν
  have h1 : dist Ii Si ≤ η / 3 := by
    calc dist Ii Si = |Ii - Si| := Real.dist_eq _ _
      _ ≤ ε * (μ i).real (Set.Ioc A B) := hμb
      _ ≤ ε * C := mul_le_mul_of_nonneg_left hi_mass hεpos.le
      _ = η / 3 := hεC
  have h2 : dist Si Sν < η / 3 := by
    simpa [Si, Sν, Real.dist_eq] using hi_Sdist
  have h3 : dist Sν Iν ≤ η / 3 := by
    calc dist Sν Iν = |Sν - Iν| := Real.dist_eq _ _
      _ = |Iν - Sν| := abs_sub_comm _ _
      _ ≤ ε * ν.real (Set.Ioc A B) := hνb
      _ ≤ ε * C := mul_le_mul_of_nonneg_left hν_mass_le hεpos.le
      _ = η / 3 := hεC
  have htri : dist Ii Iν ≤ dist Ii Si + dist Si Sν + dist Sν Iν := by
    calc dist Ii Iν ≤ dist Ii Si + dist Si Iν := dist_triangle Ii Si Iν
      _ ≤ dist Ii Si + (dist Si Sν + dist Sν Iν) := by
        have hmid := dist_triangle Si Sν Iν
        linarith
      _ = dist Ii Si + dist Si Sν + dist Sν Iν := by ring
  have hsum_lt : dist Ii Si + dist Si Sν + dist Sν Iν < η := by
    linarith
  exact lt_of_le_of_lt htri hsum_lt
