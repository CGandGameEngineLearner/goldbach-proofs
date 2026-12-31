import Mathlib

lemma cv_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H J : Subgroup G)
    (hJ : IsOpen (J : Set G)) (s : Set (DoubleCoset.Quotient (H : Set G) (J : Set G))) :
    IsOpen {x : G | DoubleCoset.mk H J x ∈ s} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (J : Set G), ?_, hJ.preimage (continuous_const.mul continuous_id),
    by simp⟩
  intro y hy
  have h : DoubleCoset.mk H J x = DoubleCoset.mk H J y :=
    DoubleCoset.eq.2 ⟨1, H.one_mem, x⁻¹ * y, hy, by group⟩
  change DoubleCoset.mk H J y ∈ s
  rw [← h]
  exact hx

lemma cv_left {G : Type} [Group G] (H J : Subgroup G) {h : G} (hh : h ∈ H) (x : G) :
    DoubleCoset.mk H J (h * x) = DoubleCoset.mk H J x :=
  (DoubleCoset.eq.2 ⟨h, hh, 1, J.one_mem, by group⟩ : DoubleCoset.mk H J x = _).symm

lemma cv_right {G : Type} [Group G] (H J : Subgroup G) {k : G} (hk : k ∈ J) (x : G) :
    DoubleCoset.mk H J (x * k) = DoubleCoset.mk H J x :=
  (DoubleCoset.eq.2 ⟨1, H.one_mem, k, hk, by group⟩ : DoubleCoset.mk H J x = _).symm

/-- 紧集在局部常值的双陪集映射下的像有限。 -/
lemma sg_fin {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H J : Subgroup G)
    (hJ : IsOpen (J : Set G)) (a : G) (C : Set G) (hC : IsCompact C) :
    ((fun x => DoubleCoset.mk H J (a * x)) '' C).Finite := by
  refine hC.induction_on (p := fun S => ((fun x => DoubleCoset.mk H J (a * x)) '' S).Finite)
    (by simp) (fun S T hST hT => hT.subset (Set.image_mono hST))
    (fun S T hS hT => by rw [Set.image_union]; exact hS.union hT) ?_
  intro x _
  have hm : Continuous fun x' : G => a * x' := continuous_const.mul continuous_id
  have ho := (cv_open H J hJ {DoubleCoset.mk H J (a * x)}).preimage hm
  refine ⟨{x' | DoubleCoset.mk H J (a * x') ∈ ({DoubleCoset.mk H J (a * x)} : Set _)},
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds rfl), ?_⟩
  refine (Set.finite_singleton (DoubleCoset.mk H J (a * x))).subset ?_
  rintro _ ⟨x', hx', rfl⟩
  exact hx'

/-- 紧集共轭的一致单位邻域。 -/
lemma sg_tube {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G)
    (hJ : IsOpen (J : Set G)) (C : Set G) (hC : IsCompact C) :
    ∀ᶠ v in nhds (1 : G), ∀ x ∈ C, x⁻¹ * v * x ∈ J := by
  refine hC.eventually_forall_of_forall_eventually fun x _ => ?_
  have h1 : Continuous fun z : G × G => z.2⁻¹ * z.1 * z.2 := by fun_prop
  exact (hJ.preimage h1).mem_nhds (by simp)

/-- 有理修正后局部坐标一致有界。 -/
lemma sg_bound {N B E : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SeminormedAddCommGroup E]
    (away : N →* B) (loc : N → E) (ha : Continuous away) (hl : Continuous loc) (S : Set N)
    (hd : Dense (away '' S)) (O : Set B) (hO : IsOpen O) (h1 : (1 : B) ∈ O) (K : Set N)
    (hK : IsCompact K) :
    ∃ R : ℝ, ∀ c ∈ K, ∃ γ ∈ S, away (γ⁻¹ * c) ∈ O ∧ ‖loc (γ⁻¹ * c)‖ ≤ R := by
  refine hK.induction_on
    (p := fun K => ∃ R : ℝ, ∀ c ∈ K, ∃ γ ∈ S, away (γ⁻¹ * c) ∈ O ∧ ‖loc (γ⁻¹ * c)‖ ≤ R)
    ⟨0, fun c hc => hc.elim⟩ ?_ ?_ ?_
  · rintro K L hKL ⟨R, hR⟩
    exact ⟨R, fun c hc => hR c (hKL hc)⟩
  · rintro K L ⟨R, hR⟩ ⟨R', hR'⟩
    refine ⟨max R R', ?_⟩
    rintro c (hc | hc)
    · obtain ⟨γ, h, h2, h3⟩ := hR c hc
      exact ⟨γ, h, h2, h3.trans (le_max_left _ _)⟩
    · obtain ⟨γ, h, h2, h3⟩ := hR' c hc
      exact ⟨γ, h, h2, h3.trans (le_max_right _ _)⟩
  · intro c _
    have ho : IsOpen {β : B | β⁻¹ * away c ∈ O} :=
      hO.preimage (continuous_inv.mul continuous_const)
    obtain ⟨_, hβ, γ, hγ, rfl⟩ := hd.inter_open_nonempty _ ho ⟨away c, by simpa using h1⟩
    have hm : Continuous fun c' : N => γ⁻¹ * c' := continuous_const.mul continuous_id
    refine ⟨{c' | away (γ⁻¹ * c') ∈ O} ∩ {c' | ‖loc (γ⁻¹ * c')‖ < ‖loc (γ⁻¹ * c)‖ + 1},
      mem_nhdsWithin_of_mem_nhds (Filter.inter_mem ((hO.preimage (ha.comp hm)).mem_nhds ?_)
        ((isOpen_lt (hl.comp hm).norm continuous_const).mem_nhds ?_)),
      ‖loc (γ⁻¹ * c)‖ + 1, fun c' hc' => ⟨γ, hγ, hc'.1, le_of_lt hc'.2⟩⟩
    · change away (γ⁻¹ * c) ∈ O
      rw [map_mul, map_inv]
      exact hβ
    · change ‖loc (γ⁻¹ * c)‖ < ‖loc (γ⁻¹ * c)‖ + 1
      linarith

theorem Conjectures.LanglandsBridges.BridgeV1SiegelContractionUniformCuspSupport : (by
  classical
  exact
    ∀ (G Z : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (H J : Subgroup G) (r : ℕ) (t : (Fin r → ℕ) → G),
      let Y := DoubleCoset.Quotient (H : Set G) (J : Set G)
      let cl := DoubleCoset.mk H J
      ∀ (deg : Y → Z) (N : Fin r → Subgroup G)
        (F : Type) [NormedField F] (ϖ : F) (m : Fin r → ℕ)
        (w : ∀ i, Fin (m i) → Fin r → ℕ)
        (B : Fin r → Type) [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)]
        [∀ i, IsTopologicalGroup (B i)]
        (away : ∀ i, ↥(N i) →* B i) (loc : ∀ i, ↥(N i) → (Fin (m i) → F))
        (conj : ∀ i, (Fin r → ℕ) → ↥(N i) → ↥(N i)),
      IsOpen (J : Set G) → ϖ ≠ 0 → ‖ϖ‖ < 1 →
      (∀ i a, 0 < w i a i) →
      (∀ i, Topology.IsEmbedding (fun x => (loc i x, away i x))) →
      (∀ i, loc i 1 = 0) →
      (∀ i, Dense (away i '' {x : ↥(N i) | x.val ∈ H})) →
      (∀ i n x, (conj i n x).val = (t n)⁻¹ * x.val * t n ∧
        away i (conj i n x) = away i x ∧
        ∀ a, loc i (conj i n x) a = ϖ ^ (∑ j, w i a j * n j) * loc i x a) →
      (∀ z : Z, ∃ C : Set G, IsCompact C ∧
        ∀ y, deg y = z → ∃ n, ∃ x ∈ C, y = cl (t n * x)) →
      ∀ (D : Fin r → Type) [∀ i, MeasurableSpace (D i)]
        (μ : ∀ i, MeasureTheory.Measure (D i)) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
        (u : ∀ i, D i → ↥(N i)),
      (∀ i, IsCompact (Set.range (u i))) →
      let ct := fun i (f : Y → ℂ) (g : G) => ∫ b, f (cl ((u i b).val * g)) ∂(μ i)
      (∀ C : Set G, IsCompact C → ∃ M : ℕ,
        ∀ i (n : Fin r → ℕ), M ≤ n i → ∀ x ∈ C,
          (∀ b, ∃ γ : ↥(N i), γ.val ∈ H ∧
            (t n * x)⁻¹ * (γ.val⁻¹ * (u i b).val) * (t n * x) ∈ J) ∧
          ∀ f : Y → ℂ, ct i f (t n * x) = f (cl (t n * x))) ∧
      ∀ z : Z, ∃ A : Finset Y, ∀ f : Y → ℂ,
        (∀ i, ct i f = 0) → ∀ y, deg y = z → f y ≠ 0 → y ∈ A) := by
  classical
  intro G Z _ _ _ H J r t Y cl deg N F _ ϖ m w B _ _ _ away loc conj hJ hϖ0 hϖ hw hemb hloc1 hdense
    hconj hcov D _ μ _ u hu ct
  have main : ∀ C : Set G, IsCompact C → ∃ M : ℕ,
        ∀ i (n : Fin r → ℕ), M ≤ n i → ∀ x ∈ C,
          (∀ b, ∃ γ : ↥(N i), γ.val ∈ H ∧
            (t n * x)⁻¹ * (γ.val⁻¹ * (u i b).val) * (t n * x) ∈ J) := by
    intro C hC
    have hone : ∀ i, ∃ M : ℕ, ∀ (n : Fin r → ℕ), M ≤ n i → ∀ x ∈ C,
          (∀ b, ∃ γ : ↥(N i), γ.val ∈ H ∧
            (t n * x)⁻¹ * (γ.val⁻¹ * (u i b).val) * (t n * x) ∈ J) := by
      intro i
      have hc := (hemb i).continuous
      have hV : ∀ᶠ v : ↥(N i) in nhds 1, ∀ x ∈ C, x⁻¹ * v.val * x ∈ J :=
        (continuous_subtype_val.tendsto (1 : ↥(N i))).eventually (sg_tube J hJ C hC)
      rw [(hemb i).nhds_eq_comap] at hV
      obtain ⟨U, hU, hUV⟩ := hV
      have h1 : ((loc i 1, away i 1) : (Fin (m i) → F) × B i) = (0, 1) := by
        rw [hloc1, map_one]
      rw [h1, nhds_prod_eq] at hU
      obtain ⟨U1, hU1, U2, hU2, hU12⟩ := Filter.mem_prod_iff.1 hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU1
      obtain ⟨O, hOU, hO, hO1⟩ := mem_nhds_iff.1 hU2
      obtain ⟨R, hR⟩ := sg_bound (away i) (loc i) (continuous_snd.comp hc) (continuous_fst.comp hc)
        _ (hdense i) O hO hO1 _ (hu i)
      have hR0 : 0 < |R| + 1 := by positivity
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε hR0) hϖ
      rw [lt_div_iff₀ hR0] at hM
      refine ⟨M, fun n hn x hx b => ?_⟩
      obtain ⟨γ, hγ, h2, h3⟩ := hR (u i b) ⟨b, rfl⟩
      refine ⟨γ, hγ, ?_⟩
      obtain ⟨c1, c2, c3⟩ := hconj i n (γ⁻¹ * u i b)
      have h4 : conj i n (γ⁻¹ * u i b) ∈ {v : ↥(N i) | ∀ x ∈ C, x⁻¹ * v.val * x ∈ J} := by
        apply hUV
        apply hU12
        refine ⟨hεU ?_, hOU ?_⟩
        · rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
          intro a
          change ‖loc i (conj i n (γ⁻¹ * u i b)) a‖ < ε
          rw [c3 a, norm_mul, norm_pow]
          have h5 : M ≤ ∑ j, w i a j * n j :=
            calc M ≤ n i := hn
              _ ≤ w i a i * n i := Nat.le_mul_of_pos_left _ (hw i a)
              _ ≤ _ := Finset.single_le_sum (f := fun j => w i a j * n j)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have h6 : ‖loc i (γ⁻¹ * u i b) a‖ ≤ |R| + 1 :=
            (norm_le_pi_norm _ a).trans (h3.trans ((le_abs_self R).trans (by linarith)))
          exact (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hϖ.le h5) h6 (norm_nonneg _)
            (pow_nonneg (norm_nonneg _) _)).trans_lt hM
        · change away i (conj i n (γ⁻¹ * u i b)) ∈ O
          rw [c2]
          exact h2
      have h7 := h4 x hx
      rw [c1] at h7
      have h8 : (t n * x)⁻¹ * (γ.val⁻¹ * (u i b).val) * (t n * x) =
          x⁻¹ * ((t n)⁻¹ * (γ⁻¹ * u i b : ↥(N i)).val * t n) * x := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [h8]
      exact h7
    choose M hM using hone
    exact ⟨Finset.univ.sup M, fun i n hn =>
      hM i n ((Finset.le_sup (f := M) (Finset.mem_univ i)).trans hn)⟩
  have main2 : ∀ C : Set G, IsCompact C → ∃ M : ℕ,
        ∀ i (n : Fin r → ℕ), M ≤ n i → ∀ x ∈ C,
          (∀ b, ∃ γ : ↥(N i), γ.val ∈ H ∧
            (t n * x)⁻¹ * (γ.val⁻¹ * (u i b).val) * (t n * x) ∈ J) ∧
          ∀ f : Y → ℂ, ct i f (t n * x) = f (cl (t n * x)) := by
    intro C hC
    obtain ⟨M, hM⟩ := main C hC
    refine ⟨M, fun i n hn x hx => ⟨hM i n hn x hx, fun f => ?_⟩⟩
    have h1 : ∀ b, f (cl ((u i b).val * (t n * x))) = f (cl (t n * x)) := by
      intro b
      obtain ⟨γ, hγ, hj⟩ := hM i n hn x hx b
      congr 1
      have h2 : (u i b).val * (t n * x) =
          γ.val * ((t n * x) * ((t n * x)⁻¹ * (γ.val⁻¹ * (u i b).val) * (t n * x))) := by
        group
      rw [h2]
      exact (cv_left H J hγ _).trans (cv_right H J hj _)
    change ∫ b, f (cl ((u i b).val * (t n * x))) ∂(μ i) = _
    simp only [h1]
    simp
  refine ⟨main2, fun z => ?_⟩
  obtain ⟨C, hC, hCz⟩ := hcov z
  obtain ⟨M, hM⟩ := main2 C hC
  have hfin : (⋃ n ∈ Set.Icc (0 : Fin r → ℕ) (fun _ => M),
      (fun x => DoubleCoset.mk H J (t n * x)) '' C).Finite :=
    (Set.finite_Icc _ _).biUnion fun n _ => sg_fin H J hJ (t n) C hC
  refine ⟨hfin.toFinset, fun f hf y hy hfy => ?_⟩
  obtain ⟨n, x, hx, rfl⟩ := hCz y hy
  rw [Set.Finite.mem_toFinset]
  refine Set.mem_iUnion₂.2 ⟨n, ⟨fun j => Nat.zero_le _, fun j => ?_⟩, x, hx, rfl⟩
  by_contra hj
  apply hfy
  rw [← (hM j n (le_of_lt (not_le.1 hj)) x hx).2 f, hf j]
  rfl
