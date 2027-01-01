import Mathlib

open Filter MeasureTheory Topology
theorem Conjectures.LanglandsBridges.V4BSiegelGlobalResidualPeriod : (by
  classical
  exact
    ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
      (u : X → G) (ψ : X → ℂ) (K : Subgroup G) (m : ℕ),
    let I := Fin m
    let pairs := {p : I × I // p.1 < p.2}
    let near := nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ
    let W := fun f : G → ℂ => ∫ x, ψ x * f (u x) ∂μ
    ∀ (E : ℂ → G → ℂ) (C : Finset I → ℂ → ℂ)
      (num den : I → ℂ → ℂ) (D : I → ℂ) (L : pairs → ℂ → ℂ) (c : ℂ),
    let A := fun i t => num i t / den i t
    let main := fun t : ℂ => c * (∏ i : I, A i t / A i (t+1)) *
      ∏ p : pairs, L p t / (L p (t+1) * L p 1)
    let lead := c * (∏ i : I, (num i 1 / D i) / A i 2) * ∏ p : pairs, (L p 2)⁻¹
    0 < m → Continuous u → Continuous ψ → IsOpen (K : Set G) →
    (∀ t g k, k ∈ K → E t (g*k) = E t g) →
    (∀ g, ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      ∀ᶠ t in near, R t = (t-1)^m * E t g) →
    (∀ᶠ t in near, W (E t) = ∑ J : Finset I, C J t) →
    (∀ J : Finset I, J ≠ Finset.univ → ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      ∀ᶠ t in near, R t = (t-1)^J.card * C J t) →
    (∀ᶠ t in near, C Finset.univ t = main t) → c ≠ 0 →
    (∀ i, ContinuousAt (num i) 1 ∧ num i 1 ≠ 0 ∧ den i 1 = 0 ∧
      HasDerivAt (den i) (D i) 1 ∧ D i ≠ 0 ∧ ContinuousAt (A i) 2 ∧ A i 2 ≠ 0) →
    (∀ p, ContinuousAt (L p) 1 ∧ L p 1 ≠ 0 ∧ ContinuousAt (L p) 2 ∧ L p 2 ≠ 0) →
    ∃ R : G → ℂ, (∀ g, Filter.Tendsto (fun t : ℂ => (t-1)^m * E t g) near (nhds (R g))) ∧
      (∀ g k, k ∈ K → R (g*k) = R g) ∧
      (∀ B : Set G, IsCompact B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in near, ∀ g ∈ B, ‖(t-1)^m * E t g - R g‖ < ε) ∧
      (∀ φ : X → ℂ, Continuous φ →
        Filter.Tendsto (fun t : ℂ => (t-1)^m * (∫ x, φ x * E t (u x) ∂μ)) near
          (nhds (∫ x, φ x * R (u x) ∂μ))) ∧
      W R = lead ∧ lead ≠ 0 ∧ R ≠ 0 ∧
      ∃ x : X, R (u x) ≠ 0 ∧ ∀ j : ℕ, j < m →
        ¬ ∃ z : ℂ, Filter.Tendsto (fun t : ℂ => (t-1)^j * E t (u x)) near (nhds z)) := by
  classical
  intro G X _ _ _ _ _ _ _ μ _ u ψ K m I pairs near W E C num den D L c A main lead hm hu hp hk he ha hw hj hmain hc hd hl
  choose F hF eF using ha
  let R := fun g => F g 1
  have lim (g) : Tendsto (fun t : ℂ => (t-1)^m * E t g) near (𝓝 (R g)) :=
    ((hF g).continuousAt.continuousWithinAt.tendsto).congr' (eF g)
  have ri (g k) (h : k ∈ K) : R (g*k) = R g :=
    tendsto_nhds_unique (lim _) ((lim g).congr (fun t => by rw [he _ _ k h]))
  let O := fun g : G => {y : G | g⁻¹*y ∈ K}
  have op (g) : IsOpen (O g) := hk.preimage (continuous_const.mul continuous_id)
  have uni (B : Set G) (hb : IsCompact B) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in near, ∀ g ∈ B, ‖(t-1)^m * E t g - R g‖ < ε := by
    obtain ⟨T,hT⟩ := hb.elim_finite_subcover O op fun x _ => Set.mem_iUnion.mpr ⟨x,by simp [O]⟩
    have hh : ∀ᶠ t in near, ∀ g ∈ (T : Set G), ‖(t-1)^m * E t g - R g‖ < ε :=
      (eventually_all_finite T.finite_toSet).mpr fun g _ => by
        simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp (lim g) ε hε)
    filter_upwards [hh] with t ht g hg
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hT hg)
    obtain ⟨hx,h⟩ := Set.mem_iUnion.mp hx
    simpa only [mul_inv_cancel_left] using
      (show ‖(t-1)^m * E t (x*(x⁻¹*g)) - R (x*(x⁻¹*g))‖ < ε by
        rw [he _ _ _ h,ri _ _ h]; exact ht x hx)
  have ct (f : G → ℂ) (hf : ∀ g k, k ∈ K → f (g*k) = f g) : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro g
    apply continuousAt_const.congr
    filter_upwards [(op g).mem_nhds (by simp [O])] with y hy
    exact (show f y = f g by simpa using hf g _ hy).symm
  have it (φ : X → ℂ) (hφ : Continuous φ) :
      Tendsto (fun t : ℂ => (t-1)^m * (∫ x, φ x * E t (u x) ∂μ)) near
          (𝓝 (∫ x, φ x * R (u x) ∂μ)) := by
    simp_rw [← integral_const_mul]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * (1 + ‖R (u x)‖))
    · exact Eventually.of_forall fun t => (continuous_const.mul (hφ.mul ((ct _ (he t)).comp hu))).aestronglyMeasurable
    · filter_upwards [uni _ (isCompact_range hu) 1 one_pos] with t ht
      apply ae_of_all
      intro x
      rw [mul_left_comm,norm_mul]
      exact mul_le_mul_of_nonneg_left (by
        have h := norm_sub_norm_le ((t-1)^m * E t (u x)) (R (u x))
        linarith [ht (u x) ⟨x,rfl⟩]) (norm_nonneg _)
    · exact (hφ.norm.mul (continuous_const.add ((ct _ ri).comp hu).norm)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact ae_of_all _ fun x => (tendsto_const_nhds.mul (lim (u x))).congr fun t => mul_left_comm _ _ _
  have idt : Tendsto (fun t : ℂ => t) near (𝓝 1) := nhdsWithin_le_nhds
  have shift : Tendsto (fun t : ℂ => t+1) near (𝓝 2) := by simpa [one_add_one_eq_two] using idt.add_const 1
  have lm : Tendsto (fun t : ℂ => (t-1)^m * main t) near (𝓝 lead) := by
    have h1 (i : I) : Tendsto (fun t => (t-1)*(A i t/A i (t+1))) near (𝓝 ((num i 1 / D i) / A i 2)) := by
      obtain ⟨hn,_,hz,hder,hne,hA,hA'⟩ := hd i
      apply (((hn.tendsto.comp idt).div (hasDerivAt_iff_tendsto_slope.mp hder) hne).div (hA.tendsto.comp shift) hA').congr
      intro t
      simp only [Pi.div_apply,Function.comp_apply,slope_def_field,hz,sub_zero,A,div_div_eq_mul_div]
      ring
    have h2 (p : pairs) : Tendsto (fun t => L p t / (L p (t+1) * L p 1)) near (𝓝 (L p 2)⁻¹) := by
      obtain ⟨a,b,h,d⟩ := hl p
      rw [show (L p 2)⁻¹ = L p 1 / (L p 2 * L p 1) by field_simp]
      exact (a.tendsto.comp idt).div ((h.tendsto.comp shift).mul_const (L p 1)) (mul_ne_zero d b)
    apply ((tendsto_const_nhds (x := c) |>.mul (tendsto_finsetProd Finset.univ fun i _ => h1 i)).mul
      (tendsto_finsetProd Finset.univ fun p _ => h2 p)).congr
    intro t
    simp only [main,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,I,Fintype.card_fin]
    ring
  have lower (j : ℕ) (hj' : j < m) (f : ℂ → ℂ) (z : ℂ)
      (h : Tendsto (fun t => (t-1)^j * f t) near (𝓝 z)) :
      Tendsto (fun t => (t-1)^m * f t) near (𝓝 0) := by
    have e := ((idt.sub_const 1).pow (m-j)).mul h
    rw [sub_self,zero_pow (by omega : m-j ≠ 0),zero_mul] at e
    exact e.congr fun t => by simp only [← mul_assoc,← pow_add,Nat.sub_add_cancel hj'.le]
  have sumlim (J : Finset I) : Tendsto (fun t : ℂ => (t-1)^m * C J t) near
      (𝓝 (if J = Finset.univ then lead else 0)) := by
    split
    · subst J
      exact lm.congr' (hmain.mono fun t h => congrArg (fun z => (t-1)^m * z) h.symm)
    next h =>
      obtain ⟨r,hr,er⟩ := hj J h
      have lt : J.card < m := by simpa [I] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
      exact lower _ lt _ (r 1) (hr.continuousAt.continuousWithinAt.tendsto.congr' er)
  have wl : W R = lead := by
    have e := tendsto_finsetSum Finset.univ fun J _ => sumlim J
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
    exact tendsto_nhds_unique (it ψ hp) (e.congr' (hw.mono fun t h => by rw [← Finset.mul_sum,← h]))
  have nz : lead ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero (div_ne_zero (hd i).2.1 (hd i).2.2.2.2.1) (hd i).2.2.2.2.2.2))
    exact Finset.prod_ne_zero_iff.mpr fun p _ => inv_ne_zero (hl p).2.2.2
  have ex : ∃ x, R (u x) ≠ 0 := by
    by_contra! h
    exact nz (by rw [← wl]; simp [W,h])
  obtain ⟨x,hx⟩ := ex
  refine ⟨R,lim,ri,uni,it,wl,nz,fun h => hx (by rw [h];rfl),x,hx,?_⟩
  rintro j hj' ⟨z,hz⟩
  exact hx (tendsto_nhds_unique (lim _) (lower j hj' _ z hz))
