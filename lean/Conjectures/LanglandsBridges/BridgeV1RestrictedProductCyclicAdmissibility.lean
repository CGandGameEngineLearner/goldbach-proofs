import Mathlib

/-! `si_*` helpers reproduced from `Conjectures.LanglandsBridges.BridgeV1SingularInductionAllPlaces`,
`pt_box` from `Conjectures.LanglandsBridges.BridgeV1HyperspecialLevelAndParabolicTransfer`. -/

/-- moving part of a representation restricted to a subgroup -/
def siN {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (L : Subgroup G) : Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ k ∈ L, ∃ u, IsLocallyConstant (fun a => ρ a u) ∧ y = ρ k u - u}

theorem si_inv {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (L : Subgroup G)
    (hL : IsCompact (L : Set G)) (x : V) (hx : ∀ k ∈ L, ρ k x = x) (h : x ∈ siN ρ L) : x = 0 := by
  classical
  by_contra hne
  obtain ⟨l, hl⟩ : ∃ l : V →ₗ[ℂ] ℂ, l x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne ((Module.forall_dual_apply_eq_zero_iff ℂ x).1 hc)
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  let _ : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  let μ : MeasureTheory.Measure L := MeasureTheory.Measure.haarMeasure ⊤
  have hint : ∀ u, IsLocallyConstant (fun a => ρ a u) →
      MeasureTheory.Integrable (fun k : L => l (ρ (k⁻¹ : L).val u)) μ := by
    intro u hu
    have h1 : IsLocallyConstant (fun k : L => l (ρ (k⁻¹ : L).val u)) :=
      (hu.comp_continuous (f := fun k : L => (k⁻¹ : L).val)
        (continuous_subtype_val.comp continuous_inv)).comp l
    exact h1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key : ∀ y ∈ siN ρ L, MeasureTheory.Integrable (fun k : L => l (ρ (k⁻¹ : L).val y)) μ ∧
      ∫ k : L, l (ρ (k⁻¹ : L).val y) ∂μ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, hk, u, hu, rfl⟩ := hy
      have h1 := hint u hu
      have h2 : ∀ j : L, l (ρ (j⁻¹ : L).val (ρ k u)) = l (ρ (((⟨k, hk⟩ : L)⁻¹ * j)⁻¹ : L).val u) := by
        intro j
        rw [← mul_apply_eq_comp, ← map_mul]
        congr 3
        simp
      have h3 : MeasureTheory.Integrable (fun j : L => l (ρ (j⁻¹ : L).val (ρ k u))) μ := by
        simp only [h2]
        exact h1.comp_mul_left (⟨k, hk⟩ : L)⁻¹
      have h4 : ∫ j : L, l (ρ (j⁻¹ : L).val (ρ k u)) ∂μ = ∫ j : L, l (ρ (j⁻¹ : L).val u) ∂μ := by
        simp only [h2]
        exact MeasureTheory.integral_mul_left_eq_self (fun j : L => l (ρ (j⁻¹ : L).val u)) _
      simp only [map_sub]
      exact ⟨h3.sub h1, by rw [MeasureTheory.integral_sub h3 h1, h4, sub_self]⟩
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add]
      exact ⟨ha.1.add hb.1, by rw [MeasureTheory.integral_add ha.1 hb.1, ha.2, hb.2, zero_add]⟩
    | smul c a _ ha =>
      simp only [map_smul]
      exact ⟨ha.1.smul c, by rw [MeasureTheory.integral_smul, ha.2, smul_zero]⟩
  have h1 := (key x h).2
  have h2 : ∀ k : L, l (ρ (k⁻¹ : L).val x) = l x := fun k => by rw [hx _ (k⁻¹).2]
  simp only [h2, MeasureTheory.integral_const, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · have h3 : μ Set.univ = 1 := MeasureTheory.Measure.haarMeasure_self (K₀ := ⊤)
    rw [MeasureTheory.measureReal_def, h3] at h1
    simp at h1
  · exact hl h1

/-- Hecke sum against the moving part -/
theorem si_hecke {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (L : Subgroup G) (a : G) (m : ℕ)
    (t : Fin m → G)
    (ht : ∀ z, z ∈ DoubleCoset.doubleCoset a L L ↔ ∃ i, (t i)⁻¹ * z ∈ L) (y : V)
    (hy : ∀ k ∈ L, ρ k y = y) (hs : IsLocallyConstant (fun b => ρ b y)) :
    ρ a y - (m : ℂ)⁻¹ • ∑ j, ρ (t j) y ∈ siN ρ L := by
  have hm : (m : ℂ) ≠ 0 := by
    obtain ⟨i, _⟩ := (ht a).1 (DoubleCoset.mem_doubleCoset.2 ⟨1, L.one_mem, 1, L.one_mem, by simp⟩)
    exact Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero (fun h => by subst h; exact i.elim0)).ne'
  have h1 : ∀ j, ρ (t j) y - ρ a y ∈ siN ρ L := by
    intro j
    obtain ⟨k, hk, k', hk', e⟩ := DoubleCoset.mem_doubleCoset.1
      ((ht (t j)).2 ⟨j, by rw [inv_mul_cancel]; exact L.one_mem⟩)
    refine Submodule.subset_span ⟨k, hk, ρ a y, ?_, ?_⟩
    · have h2 := hs.comp_continuous (f := fun b : G => b * a) (continuous_id.mul continuous_const)
      simpa only [Function.comp_def, map_mul, mul_apply_eq_comp] using h2
    · rw [e, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hy k' hk']
  have h2 : ρ a y - (m : ℂ)⁻¹ • ∑ j, ρ (t j) y =
      -((m : ℂ)⁻¹ • ∑ j, (ρ (t j) y - ρ a y)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm, one_smul, neg_sub]
  rw [h2]
  exact (siN ρ L).neg_mem ((siN ρ L).smul_mem _ ((siN ρ L).sum_mem fun j _ => h1 j))

theorem si_smooth {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (s : V) (J : Subgroup G)
    (hopen : IsOpen (J : Set G)) (hJ : ∀ j ∈ J, ρ j s = s) :
    ∀ x ∈ Submodule.span ℂ (Set.range (fun a => ρ a s)), IsLocallyConstant (fun a => ρ a x) := by
  have hs : IsLocallyConstant (fun a => ρ a s) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    have ho := hopen.preimage (continuous_const.mul continuous_id : Continuous (fun b : G => a⁻¹ * b))
    filter_upwards [ho.mem_nhds (show a ∈ (fun b : G => a⁻¹ * b) ⁻¹' (J : Set G) by simp)] with b hb
    calc
      ρ b s = ρ (a * (a⁻¹ * b)) s := by rw [mul_inv_cancel_left]
      _ = ρ a s := by rw [map_mul, mul_apply_eq_comp, hJ (a⁻¹ * b) hb]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    simpa only [Function.comp_def, map_mul, mul_apply_eq_comp] using
      hs.comp_continuous (f := fun a : G => a * b) (continuous_id.mul continuous_const)
  | zero => simp only [map_zero]; exact IsLocallyConstant.const 0
  | add x y _ _ hx hy => simp only [map_add]; exact hx.comp₂ hy (· + ·)
  | smul c x _ hx => simp only [map_smul]; exact hx.comp (c • ·)

open scoped Topology in
theorem pt_box {X : Type} (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (K : ∀ i, Subgroup (G i))
    (O : Set (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite)) (hO : IsOpen O)
    (h1 : 1 ∈ O) :
    ∃ (F : Finset X) (W : ∀ i, Set (G i)), (∀ i, IsOpen (W i) ∧ 1 ∈ W i) ∧
      ∀ a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite,
        (∀ i, a i ∈ K i) → (∀ i ∈ F, a i ∈ W i) → a ∈ O := by
  classical
  let m := RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hm : Continuous m := RestrictedProduct.isEmbedding_structureMap.continuous
  let e : ∀ i, (K i : Set (G i)) := fun i => ⟨1, (K i).one_mem⟩
  have he : e ∈ m ⁻¹' O := by
    have : m e = 1 := RestrictedProduct.ext _ _ fun i => rfl
    change m e ∈ O
    rw [this]; exact h1
  obtain ⟨F, u, hu, hF⟩ := isOpen_pi_iff.1 (hO.preimage hm) e he
  have hW : ∀ i, ∃ W : Set (G i), IsOpen W ∧ 1 ∈ W ∧
      (i ∈ F → ∀ (x : G i) (hx : x ∈ (K i : Set (G i))), x ∈ W → (⟨x, hx⟩ : (K i : Set (G i))) ∈ u i) := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨W, hW, hWu⟩ := isOpen_induced_iff.1 (hu i hi).1
      refine ⟨W, hW, ?_, fun _ x hx hxW => ?_⟩
      · have h2 := (hu i hi).2
        rw [← hWu] at h2
        exact h2
      · rw [← hWu]; exact hxW
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h => absurd h hi⟩
  choose W hWo hW1 hWu using hW
  refine ⟨F, W, fun i => ⟨hWo i, hW1 i⟩, fun a ha haW => ?_⟩
  have h2 : (fun i => ⟨a i, ha i⟩ : ∀ i, (K i : Set (G i))) ∈ m ⁻¹' O :=
    hF fun i hi => hWu i hi _ _ (haW i hi)
  exact h2

theorem ra_fin {A E : Type} [Group A] (Γ M : Subgroup A)
    [Module (MvPolynomial E ℂ) (DoubleCoset.Quotient (Γ : Set A) (M : Set A) →₀ ℂ)]
    [IsScalarTower ℂ (MvPolynomial E ℂ) (DoubleCoset.Quotient (Γ : Set A) (M : Set A) →₀ ℂ)]
    [Module.Finite (MvPolynomial E ℂ) (DoubleCoset.Quotient (Γ : Set A) (M : Set A) →₀ ℂ)]
    (m : E → ℕ) (t : ∀ h, Fin (m h) → A) (χ : E → ℂ)
    (hX : ∀ h a, (MvPolynomial.X h : MvPolynomial E ℂ) •
      (Finsupp.single (DoubleCoset.mk Γ M a) (1 : ℂ) :
        DoubleCoset.Quotient (Γ : Set A) (M : Set A) →₀ ℂ) =
      ∑ j, Finsupp.single (DoubleCoset.mk Γ M (a * t h j)) (1 : ℂ)) :
    ∃ S : Finset A, ∀ y : A → ℂ, (∀ γ ∈ Γ, ∀ a, y (γ * a) = y a) →
      (∀ k ∈ M, ∀ a, y (a * k) = y a) → (∀ h a, ∑ j, y (a * t h j) = χ h * y a) →
      (∀ a ∈ S, y a = 0) → y = 0 := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := MvPolynomial E ℂ)
    (M := DoubleCoset.Quotient (Γ : Set A) (M : Set A) →₀ ℂ)
  refine ⟨T.biUnion fun z => z.support.image fun q => q.out, fun y hyΓ hyM hyX hy0 => ?_⟩
  let L : (DoubleCoset.Quotient (Γ : Set A) (M : Set A) →₀ ℂ) →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ fun q => y q.out
  have hL : ∀ a, L (Finsupp.single (DoubleCoset.mk Γ M a) (1 : ℂ)) = y a := by
    intro a
    change Finsupp.linearCombination ℂ _ (Finsupp.single _ (1 : ℂ)) = _
    rw [Finsupp.linearCombination_single, one_smul]
    obtain ⟨h, hh, k, hk, e⟩ := DoubleCoset.mk_out_eq_mul Γ M a
    rw [e, hyM k hk, hyΓ h hh]
  have hLX : ∀ h z, L ((MvPolynomial.X h : MvPolynomial E ℂ) • z) = χ h * L z := by
    intro h z
    induction z using Finsupp.induction_linear with
    | zero => rw [smul_zero, map_zero, mul_zero]
    | add z z' h1 h2 => rw [smul_add, map_add, map_add, h1, h2, mul_add]
    | single q r =>
      obtain ⟨a, rfl⟩ : ∃ a, DoubleCoset.mk Γ M a = q := Quotient.exists_rep q
      have h1 : (Finsupp.single (DoubleCoset.mk Γ M a) r :
          DoubleCoset.Quotient (Γ : Set A) (M : Set A) →₀ ℂ) =
          r • Finsupp.single (DoubleCoset.mk Γ M a) (1 : ℂ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, smul_comm, map_smul L r, map_smul L r, hX, map_sum, hL,
        Finset.sum_congr rfl fun j _ => hL _, hyX, smul_eq_mul, smul_eq_mul]
      ring
  have hLp : ∀ (p : MvPolynomial E ℂ) z, L z = 0 → L (p • z) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro z hz
      have h2 : (MvPolynomial.C a : MvPolynomial E ℂ) • z = a • z :=
        algebraMap_smul (MvPolynomial E ℂ) a z
      rw [h2, map_smul, hz, smul_zero]
    | add p q hp hq => intro z hz; rw [add_smul, map_add, hp z hz, hq z hz, zero_add]
    | mul_X p h hp =>
      intro z hz
      rw [mul_smul]
      exact hp _ (by rw [hLX, hz, mul_zero])
  have hLT : ∀ z ∈ T, L z = 0 := by
    intro z hz
    change Finsupp.linearCombination ℂ _ z = 0
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    have h1 : y q.out = 0 := hy0 _ (Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image_of_mem _ hq⟩)
    change z q • y q.out = 0
    rw [h1, smul_zero]
  funext a
  have h1 : (Finsupp.single (DoubleCoset.mk Γ M a) (1 : ℂ) :
      DoubleCoset.Quotient (Γ : Set A) (M : Set A) →₀ ℂ) ∈
      Submodule.span (MvPolynomial E ℂ) (T : Set _) := by rw [hT]; trivial
  have h2 : ∀ z ∈ Submodule.span (MvPolynomial E ℂ)
      (T : Set (DoubleCoset.Quotient (Γ : Set A) (M : Set A) →₀ ℂ)), L z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hLT z hz
    | zero => exact map_zero L
    | add z z' _ _ h1 h2 => rw [map_add, h1, h2, zero_add]
    | smul p z _ h => exact hLp p z h
  rw [← hL a]
  exact h2 _ h1

/-- fixed vectors of a commuting local factor in a cyclic module -/
theorem ra_loc {G A V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group A] [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ A V) (l : G →* A) (K : Subgroup G)
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hdec : ∀ a : A, ∃ (x : G) (b : A), a = l x * b ∧ ∀ z, l z * b = b * l z)
    (m : G → ℕ) (p : ∀ h, Fin (m h) → G) (χ : G → ℂ)
    (hp : ∀ h x, x ∈ DoubleCoset.doubleCoset h (K : Set G) (K : Set G) ↔ ∃ j, (p h j)⁻¹ * x ∈ K)
    (f : V) (hf : ∀ k ∈ K, σ (l k) f = f) (hχ : ∀ h, ∑ j, σ (l (p h j)) f = χ h • f)
    (y : V) (hy : y ∈ Submodule.span ℂ (Set.range (fun a => σ a f)))
    (hyK : ∀ k ∈ K, σ (l k) y = y) (h : G) : ∑ j, σ (l (p h j)) y = χ h • y := by
  classical
  let ρ : Representation ℂ G V := σ.comp l
  have hρ : ∀ x v, ρ x v = σ (l x) v := fun _ _ => rfl
  let E : Submodule ℂ V := ⟨⟨⟨{y | (∀ k ∈ K, ρ k y = y) ∧ ∀ h, ∑ j, ρ (p h j) y = χ h • y},
      fun {x y} hx hy => ⟨fun k hk => by rw [map_add, hx.1 k hk, hy.1 k hk], fun h => by
        rw [Finset.sum_congr rfl fun j _ => map_add _ _ _, Finset.sum_add_distrib, hx.2, hy.2,
          smul_add]⟩⟩,
      ⟨fun k _ => map_zero _, fun h => by
        rw [Finset.sum_congr rfl fun j _ => map_zero _, Finset.sum_const_zero, smul_zero]⟩⟩,
      fun c x hx => ⟨fun k hk => by rw [map_smul, hx.1 k hk], fun h => by
        rw [Finset.sum_congr rfl fun j _ => map_smul _ _ _, ← Finset.smul_sum, hx.2, smul_comm]⟩⟩
  have hle : Submodule.span ℂ (Set.range (fun a => σ a f)) ≤ E ⊔ siN ρ K := by
    apply Submodule.span_le.2
    rintro _ ⟨a, rfl⟩
    obtain ⟨x, b, rfl, hb⟩ := hdec a
    have hcomm : ∀ z v, ρ z (σ b v) = σ b (ρ z v) := by
      intro z v
      have h1 := congrArg (fun a => σ a v) (hb z)
      change σ (l z * b) v = σ (b * l z) v at h1
      rw [map_mul, map_mul] at h1
      exact h1
    have h1 : σ b f ∈ E := by
      refine ⟨fun k hk => ?_, fun h => ?_⟩
      · rw [hcomm, hρ, hf k hk]
      · rw [Finset.sum_congr rfl fun j _ => hcomm _ _, ← map_sum]
        exact (congrArg (σ b) (hχ h)).trans (map_smul _ _ _)
    have h2 : IsLocallyConstant fun z => ρ z (σ b f) :=
      si_smooth ρ (σ b f) K hKo h1.1 _ (Submodule.subset_span ⟨1, by
        change ρ 1 (σ b f) = _
        rw [map_one]; rfl⟩)
    have h3 := si_hecke ρ K x (m x) (p x) (hp x) (σ b f) h1.1 h2
    rw [h1.2 x] at h3
    have h4 : σ (l x * b) f = ((m x : ℂ)⁻¹ • χ x • σ b f) +
        (ρ x (σ b f) - (m x : ℂ)⁻¹ • χ x • σ b f) := by
      rw [add_sub_cancel, map_mul]; rfl
    change σ (l x * b) f ∈ _
    rw [h4]
    exact Submodule.add_mem_sup (E.smul_mem _ (E.smul_mem _ h1)) h3
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hle hy)
  have hv0 : v = 0 := by
    refine si_inv ρ K hKc v (fun k hk => ?_) hv
    have h1 := hyK k hk
    rw [← huv, map_add] at h1
    have h2 := hu.1 k hk
    rw [hρ] at h2
    rw [h2] at h1
    exact add_left_cancel h1
  have hyu : y = u := by
    rw [← huv, hv0]
    simp
  rw [hyu]
  exact hu.2 h

theorem Conjectures.LanglandsBridges.BridgeV1RestrictedProductCyclicAdmissibility : (by
  classical
  exact
    ∀ (X I : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
      U.Infinite →
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      ∀ (Γ J : Subgroup A) (σ : Representation ℂ A (A → ℂ))
        (n : I → ℕ) (g : ∀ t, Fin (n t) → A) (w : ∀ t, Fin (n t) → ℂ) (c : I → ℂ),
      let fixed := fun (L : Subgroup A) (f : A → ℂ) => ∀ k ∈ L, σ k f = f
      let cyc := fun f : A → ℂ => Submodule.span ℂ (Set.range (fun a => σ a f))
      let eig := fun f : A → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ fixed J f ∧
        ∀ t, ∑ j, w t j • σ (g t j) f = c t • f
      let pts := fun L : Subgroup A => DoubleCoset.Quotient (Γ : Set A) (L : Set A)
      let δ := fun (L : Subgroup A) (a : A) => Finsupp.single (DoubleCoset.mk Γ L a) (1 : ℂ)
      IsOpen (J : Set A) → IsCompact (J : Set A) →
      (∀ a ∈ J, ∀ i ∈ U, a i ∈ K i) →
      (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ J) →
      (∀ a f x, σ a f x = f (x*a)) →
      ∀ (test : ∀ i : U, G i.val → I)
        (p : ∀ (i : U) (h : G i.val), Fin (n (test i h)) → G i.val),
      (∀ i h, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h (K i.val) (K i.val))
          (∃ j, (p i h j)⁻¹*x ∈ K i.val)) ∧
        (∀ j k, (p i h j)⁻¹*p i h k ∈ K i.val → j = k) ∧
        ∀ j, g (test i h) j = loc i.val (p i h j) ∧ w (test i h) j = 1) →
      (∀ (L : Subgroup A), L ≤ J → IsOpen (L : Set A) →
        ∀ i : U, (∀ k ∈ K i.val, loc i.val k ∈ L) →
        ∃ (_ : Module (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ))
          (_ : IsScalarTower ℂ (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ)),
          Module.Finite (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ) ∧
          ∀ h a, (MvPolynomial.X h : MvPolynomial (G i.val) ℂ) • δ L a =
            ∑ j, δ L (a * loc i.val (p i h j))) →
      (∀ i : U, ∀ f, eig f → ∀ y ∈ cyc f,
        (∀ k ∈ K i.val, σ (loc i.val k) y = y) →
        ∀ h, (∑ j, σ (loc i.val (p i h j)) y) = c (test i h) • y) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
        ∃ (i : U) (D : Submodule ℂ (A → ℂ)) (S : Finset A),
          (∀ k ∈ K i.val, loc i.val k ∈ L) ∧ FiniteDimensional ℂ D ∧
          (∀ f, eig f → ∀ y ∈ cyc f, fixed L y → y ∈ D) ∧
          (∀ y ∈ D, (∀ a ∈ S, y a = 0) → y = 0)) ∧
      ∀ f, eig f → ∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
        ∃ D : Submodule ℂ (A → ℂ), FiniteDimensional ℂ D ∧
          ∀ y, Iff (y ∈ D) (y ∈ cyc f ∧ fixed L y)) := by
  classical
  intro X I G _ _ _ _ K U A loc hUinf hK Γ J σ n g w c fixed cyc eig pts δ hJo hJc hJK hKJ hσ test p hp hmod
  have hle : ∀ (i : X) (x : G i) (i' : X), loc i x i' = Pi.mulSingle i x i' := fun _ _ _ => rfl
  have hdec : ∀ (i : X) (a : A), ∃ (x : G i) (b : A), a = loc i x * b ∧ ∀ z, loc i z * b = b * loc i z := by
    intro i a
    refine ⟨a i, (loc i (a i))⁻¹ * a, (mul_inv_cancel_left _ _).symm, fun z => ?_⟩
    refine RestrictedProduct.ext _ _ fun i' => ?_
    change Pi.mulSingle i z i' * ((Pi.mulSingle i (a i) i')⁻¹ * a i') =
      ((Pi.mulSingle i (a i) i')⁻¹ * a i') * Pi.mulSingle i z i'
    by_cases h : i' = i
    · subst h
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, inv_mul_cancel, one_mul, mul_one]
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, one_mul, mul_one]
  have h1 : ∀ i : U, ∀ f, eig f → ∀ y ∈ cyc f, (∀ k ∈ K i.val, σ (loc i.val k) y = y) →
      ∀ h, (∑ j, σ (loc i.val (p i h j)) y) = c (test i h) • y := by
    intro i f hf y hy hyK h
    refine ra_loc σ (loc i.val) (K i.val) (hK i.val).1 (hK i.val).2 (hdec i.val)
      (fun h => n (test i h)) (p i) (fun h => c (test i h)) (fun h => (hp i h).1) f
      (fun k hk => hf.2.1 _ (hKJ i.val i.2 k hk)) (fun h => ?_) y hy hyK h
    rw [← hf.2.2 (test i h)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [((hp i h).2.2 j).1, ((hp i h).2.2 j).2, one_smul]
  have h2 : ∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
        ∃ (i : U) (D : Submodule ℂ (A → ℂ)) (S : Finset A),
          (∀ k ∈ K i.val, loc i.val k ∈ L) ∧ FiniteDimensional ℂ D ∧
          (∀ f, eig f → ∀ y ∈ cyc f, fixed L y → y ∈ D) ∧
          (∀ y ∈ D, (∀ a ∈ S, y a = 0) → y = 0) := by
    intro L hLo _
    obtain ⟨F, W, hW, hF⟩ := pt_box G K (L : Set A) hLo L.one_mem
    obtain ⟨i, hiU, hiF⟩ := hUinf.exists_notMem_finset F
    have hiL : ∀ k ∈ K i, loc i k ∈ L := by
      intro k hk
      refine hF _ (fun i' => ?_) fun i' hi' => ?_
      · rw [hle]
        by_cases h : i' = i
        · subst h; rw [Pi.mulSingle_eq_same]; exact hk
        · rw [Pi.mulSingle_eq_of_ne h]; exact (K i').one_mem
      · have h : i' ≠ i := fun h => hiF (h ▸ hi')
        rw [hle, Pi.mulSingle_eq_of_ne h]; exact (hW i').2
    have hiM : ∀ k ∈ K i, loc i k ∈ L ⊓ J := fun k hk => ⟨hiL k hk, hKJ i hiU k hk⟩
    obtain ⟨m1, m2, m3, hX⟩ := hmod (L ⊓ J) inf_le_right (hLo.inter hJo) ⟨i, hiU⟩ hiM
    obtain ⟨S, hS⟩ := ra_fin Γ (L ⊓ J) (fun h => n (test ⟨i, hiU⟩ h))
      (fun h j => loc i (p ⟨i, hiU⟩ h j)) (fun h => c (test ⟨i, hiU⟩ h)) hX
    let D : Submodule ℂ (A → ℂ) := ⟨⟨⟨{y | (∀ γ ∈ Γ, ∀ a, y (γ * a) = y a) ∧
        (∀ k ∈ L ⊓ J, ∀ a, y (a * k) = y a) ∧ ∀ h a, ∑ j, y (a * loc i (p ⟨i, hiU⟩ h j)) =
          c (test ⟨i, hiU⟩ h) * y a},
        fun {x y} hx hy => ⟨fun γ hγ a => congrArg₂ (· + ·) (hx.1 γ hγ a) (hy.1 γ hγ a),
          fun k hk a => congrArg₂ (· + ·) (hx.2.1 k hk a) (hy.2.1 k hk a), fun h a => by
            change ∑ j, (x _ + y _) = _ * (x a + y a)
            rw [Finset.sum_add_distrib, hx.2.2, hy.2.2, mul_add]⟩⟩,
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun h a => by
          change ∑ j, (0 : ℂ) = _ * 0
          rw [Finset.sum_const_zero, mul_zero]⟩⟩,
        fun r x hx => ⟨fun γ hγ a => congrArg (r * ·) (hx.1 γ hγ a),
          fun k hk a => congrArg (r * ·) (hx.2.1 k hk a), fun h a => by
            change ∑ j, r * x _ = _ * (r * x a)
            rw [← Finset.mul_sum, hx.2.2]; ring⟩⟩
    have hD : ∀ y ∈ D, (∀ a ∈ S, y a = 0) → y = 0 := fun y hy h0 => hS y hy.1 hy.2.1 hy.2.2 h0
    refine ⟨⟨i, hiU⟩, D, S, hiL, ?_, ?_, hD⟩
    · let ev : D →ₗ[ℂ] (S → ℂ) :=
        { toFun := fun y a => y.val a.val
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine FiniteDimensional.of_injective ev ((injective_iff_map_eq_zero ev).2 fun y hy => ?_)
      exact Subtype.ext (hD y.val y.2 fun a ha => congrFun hy ⟨a, ha⟩)
    · intro f hf y hy hyL
      have hΓ : ∀ y ∈ Submodule.span ℂ (Set.range (fun a => σ a f)), ∀ γ ∈ Γ, ∀ a, y (γ * a) = y a := by
        intro y hy γ hγ
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨b, rfl⟩ := hy
          intro a
          change σ b f (γ * a) = σ b f a
          rw [hσ, hσ, mul_assoc]
          exact hf.1 γ hγ _
        | zero => intro a; rfl
        | add x y _ _ hx hy => intro a; exact congrArg₂ (· + ·) (hx a) (hy a)
        | smul r x _ hx => intro a; exact congrArg (r * ·) (hx a)
      refine ⟨hΓ y hy, fun k hk a => ?_, fun h a => ?_⟩
      · exact (hσ k y a).symm.trans (congrFun (hyL k hk.1) a)
      · have h3 := congrFun (h1 ⟨i, hiU⟩ f hf y hy (fun k hk => hyL _ (hiL k hk)) h) a
        rw [Finset.sum_apply] at h3
        exact (Finset.sum_congr rfl fun j _ => (hσ _ _ _).symm).trans h3
  refine ⟨h1, h2, fun f hf L hLo hLc => ?_⟩
  obtain ⟨i, D, S, _, hDf, hD, _⟩ := h2 L hLo hLc
  let D' : Submodule ℂ (A → ℂ) := cyc f ⊓ ⟨⟨⟨{y | ∀ k ∈ L, σ k y = y},
      fun {x y} hx hy k hk => by rw [map_add, hx k hk, hy k hk]⟩, fun k _ => map_zero _⟩,
      fun c x hx k hk => by rw [map_smul, hx k hk]⟩
  exact ⟨D', Submodule.finiteDimensional_of_le fun y hy => hD f hf y hy.1 hy.2, fun y => Iff.rfl⟩
