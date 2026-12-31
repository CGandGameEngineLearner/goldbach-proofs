import Mathlib
import Conjectures.LanglandsBridges.DanusInducedSimpleRealization
import Conjectures.LanglandsBridges.EisensteinEvaluationJetSubquotient
import Conjectures.LanglandsBridges.EisensteinFamilyRegularJets

/-! The block up to `bq_singular` is the verified proof of
`Conjectures.LanglandsBridges.BridgeV1SingularInductionAllPlaces`, reproduced as a helper. -/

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

theorem si_orbit {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (x : V) (hx : IsLocallyConstant (fun a => ρ a x)) :
    ∃ O : Finset V, O.Nonempty ∧ (∀ z ∈ O, ∃ k ∈ K, z = ρ k x) ∧
      ∀ k ∈ K, ρ k (∑ z ∈ O, z) = ∑ z ∈ O, z := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : (Set.range (fun k : K => ρ k.val x)).Finite :=
    (hx.comp_continuous (f := fun k : K => k.val) continuous_subtype_val).range_finite
  refine ⟨h1.toFinset, ⟨ρ 1 x, by simp only [Set.Finite.mem_toFinset]; exact ⟨1, rfl⟩⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, rfl⟩ := h1.mem_toFinset.1 hz
    exact ⟨k, k.2, rfl⟩
  · intro k hk
    rw [map_sum]
    refine Finset.sum_bij' (fun z _ => ρ k z) (fun z _ => ρ k⁻¹ z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨j, rfl⟩ := h1.mem_toFinset.1 hz
      exact h1.mem_toFinset.2 ⟨⟨k, hk⟩ * j, by simp only [Subgroup.coe_mul, map_mul]; rfl⟩
    · intro z hz
      obtain ⟨j, rfl⟩ := h1.mem_toFinset.1 hz
      exact h1.mem_toFinset.2 ⟨⟨k, hk⟩⁻¹ * j, by simp only [Subgroup.coe_mul, map_mul]; rfl⟩
    · intro z _
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    · intro z _
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    · intro z _; rfl

/-- fixed vectors of a compact open subgroup in the induced module -/
theorem si_coindfin {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (P : Subgroup G) (τ : Representation ℂ (↥P) V)
    (hP : IsClosed (P : Set G))
    (hadm : ∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧ ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x))
    (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (d : ℕ)
    (a : Fin d → G) (ha : ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val) :
    ∃ F : Submodule ℂ (Representation.coindV P.subtype τ), FiniteDimensional ℂ F ∧
      ∀ y, y ∈ F ↔ ∀ k ∈ K, Representation.coind P.subtype τ k y = y := by
  classical
  let Ki : Fin d → Subgroup (↥P) := fun i =>
    K.comap ((MulAut.conj (a i)⁻¹).toMonoidHom.comp P.subtype)
  have hKi : ∀ i (p : ↥P), p ∈ Ki i ↔ (a i)⁻¹ * p.val * a i ∈ K := by
    intro i p
    change (a i)⁻¹ * p.val * ((a i)⁻¹)⁻¹ ∈ K ↔ _
    rw [inv_inv]
  have hD : ∀ i, ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
      ∀ x, Iff (x ∈ D) (∀ k ∈ Ki i, τ k x = x) := by
    intro i
    have hset : (Ki i : Set (↥P)) =
        Subtype.val ⁻¹' ((fun z : G => (a i)⁻¹ * z * a i) ⁻¹' (K : Set G)) := by
      ext p; exact hKi i p
    apply hadm
    · rw [hset]
      exact (hKo.preimage ((continuous_const.mul continuous_id).mul continuous_const)).preimage
        continuous_subtype_val
    · rw [hset]
      apply hP.isClosedEmbedding_subtypeVal.isCompact_preimage
      have h2 : (fun z : G => (a i)⁻¹ * z * a i) ⁻¹' (K : Set G) =
          (fun z : G => a i * z * (a i)⁻¹) '' (K : Set G) := by
        ext z
        constructor
        · intro hz
          exact ⟨_, hz, by simp [mul_assoc]⟩
        · rintro ⟨k, hk, rfl⟩
          simpa [mul_assoc] using hk
      rw [h2]
      exact hKc.image ((continuous_const.mul continuous_id).mul continuous_const)
  choose D hDf hDm using hD
  let F : Submodule ℂ (Representation.coindV P.subtype τ) :=
    ⟨⟨⟨{y | ∀ k ∈ K, Representation.coind P.subtype τ k y = y},
      fun {x y} hx hy k hk => by rw [map_add, hx k hk, hy k hk]⟩, fun k _ => map_zero _⟩,
      fun c x hx k hk => by rw [map_smul, hx k hk]⟩
  have hr : ∀ y ∈ F, ∀ x, ∀ k ∈ K, y.val (x * k) = y.val x := fun y hy x k hk =>
    congrArg (fun f : Representation.coindV P.subtype τ => f.val x) (hy k hk)
  have he : ∀ (y : Representation.coindV P.subtype τ) (p : ↥P) x,
      y.val (p.val * x) = τ p (y.val x) := fun y p x => y.property p x
  let E : F →ₗ[ℂ] (∀ i, D i) := LinearMap.pi fun i =>
    { toFun := fun y => ⟨y.val.val (a i), (hDm i _).2 fun p hp => by
          rw [← he, show p.val * a i = a i * ((a i)⁻¹ * p.val * a i) by group]
          exact hr _ y.2 _ _ ((hKi i p).1 hp)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : Function.Injective E := by
    intro y y' hy
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨i, p, k, rfl⟩ := ha x
    have h0 : y.val.val (a i) = y'.val.val (a i) := congrArg Subtype.val (congrFun hy i)
    rw [hr _ y.2 _ _ k.2, hr _ y'.2 _ _ k.2, he, he, h0]
  exact ⟨F, FiniteDimensional.of_injective E hE, fun y => Iff.rfl⟩

/-- picking one copy -/
theorem si_pick {G A W : Type} [Group G] [AddCommGroup A] [Module ℂ A] [AddCommGroup W]
    [Module ℂ W] (σ : Representation ℂ G A) (π : Representation ℂ G W) (B : Submodule ℂ A)
    (hW : ∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) (N : ℕ)
    (S : Submodule ℂ ((Fin N → A) × W)) (hB : ∀ r ∈ S, ∀ i, r.1 i ∈ B)
    (hS : ∀ r ∈ S, ∀ h, ((fun i => σ h (r.1 i)), π h r.2) ∈ S)
    (h0 : ∀ r ∈ S, r.1 = 0 → r.2 = 0) (hne : ∃ r ∈ S, r.2 ≠ 0) :
    ∃ (Z₁ : Submodule ℂ A) (e : Z₁ →ₗ[ℂ] W), Z₁ ≤ B ∧
      (∀ a, ∀ f ∈ Z₁, σ a f ∈ Z₁) ∧ Function.Surjective e ∧
      ∀ a (f h : Z₁), h.val = σ a f.val → e h = π a (e f) := by
  classical
  let Qk : ℕ → Prop := fun k => ∃ r ∈ S, (∀ j : Fin N, j.val < k → r.1 j = 0) ∧ r.2 ≠ 0
  have hN : ¬ Qk N := by
    rintro ⟨r, hr, h1, h2⟩
    exact h2 (h0 r hr (funext fun j => h1 j j.2))
  have hQ0 : Qk 0 := by
    obtain ⟨r, hr, h⟩ := hne
    exact ⟨r, hr, fun j hj => absurd hj (Nat.not_lt_zero _), h⟩
  have hex : ∃ k, ¬ Qk k := ⟨N, hN⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero (fun h => by
    have := Nat.find_spec hex
    rw [h] at this
    exact this hQ0)
  have hk1 : ¬ Qk (k + 1) := by rw [← hk]; exact Nat.find_spec hex
  have hk0 : Qk k := not_not.1 (Nat.find_min hex (by omega))
  have hkN : k < N := by
    have : Nat.find hex ≤ N := Nat.find_min' hex hN
    omega
  let S' : Submodule ℂ (A × W) := by
    refine ⟨⟨⟨{x | ∃ r ∈ S, (∀ j : Fin N, j.val < k → r.1 j = 0) ∧ r.1 ⟨k, hkN⟩ = x.1 ∧ r.2 = x.2},
      ?_⟩, ⟨0, S.zero_mem, fun _ _ => rfl, rfl, rfl⟩⟩, ?_⟩
    · rintro x y ⟨r, hr, h1, h2, h3⟩ ⟨r', hr', h1', h2', h3'⟩
      refine ⟨r + r', S.add_mem hr hr', fun j hj => ?_, ?_, ?_⟩
      · change r.1 j + r'.1 j = 0
        rw [h1 j hj, h1' j hj, zero_add]
      · change r.1 _ + r'.1 _ = x.1 + y.1
        rw [h2, h2']
      · change r.2 + r'.2 = x.2 + y.2
        rw [h3, h3']
    · rintro c x ⟨r, hr, h1, h2, h3⟩
      refine ⟨c • r, S.smul_mem c hr, fun j hj => ?_, ?_, ?_⟩
      · change c • r.1 j = 0
        rw [h1 j hj, smul_zero]
      · change c • r.1 _ = c • x.1
        rw [h2]
      · change c • r.2 = c • x.2
        rw [h3]
  have hS'0 : ∀ x ∈ S', x.1 = 0 → x.2 = 0 := by
    rintro x ⟨r, hr, h1, h2, h3⟩ hx
    by_contra hc
    refine hk1 ⟨r, hr, fun j hj => ?_, by rw [h3]; exact hc⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact h1 j h
    · have : j = ⟨k, hkN⟩ := Fin.ext h
      rw [this, h2, hx]
  have hS's : ∀ x ∈ S', ∀ h, (σ h x.1, π h x.2) ∈ S' := by
    rintro x ⟨r, hr, h1, h2, h3⟩ h
    refine ⟨_, hS r hr h, fun j hj => ?_, ?_, ?_⟩
    · change σ h (r.1 j) = 0
      rw [h1 j hj, map_zero]
    · change σ h (r.1 _) = σ h x.1
      rw [h2]
    · change π h r.2 = π h x.2
      rw [h3]
  have hg : S'.toLinearPMap.graph = S' := Submodule.toLinearPMap_graph_eq S' (fun x hx h => hS'0 x hx h)
  have hmem : ∀ x : S'.toLinearPMap.domain, (x.val, S'.toLinearPMap x) ∈ S' := fun x => by
    have := S'.toLinearPMap.mem_graph x
    rwa [hg] at this
  have hdom : ∀ x ∈ S', ∃ y : S'.toLinearPMap.domain, y.val = x.1 ∧ S'.toLinearPMap y = x.2 := by
    intro x hx
    rw [← hg] at hx
    exact (LinearPMap.mem_graph_iff _).1 hx
  have huniq : ∀ (a : A) (b c : W), (a, b) ∈ S' → (a, c) ∈ S' → b = c := by
    intro a b c h1 h2
    exact sub_eq_zero.1 (hS'0 _ (S'.sub_mem h1 h2) (sub_self a))
  refine ⟨S'.toLinearPMap.domain, S'.toLinearPMap.toFun, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, _, h2, _⟩ := hmem ⟨x, hx⟩
    have h3 : r.1 ⟨k, hkN⟩ = x := h2
    rw [← h3]
    exact hB r hr _
  · intro a f hf
    obtain ⟨y, hy, _⟩ := hdom _ (hS's _ (hmem ⟨f, hf⟩) a)
    have h3 : y.val = σ a f := hy
    rw [← h3]
    exact y.2
  · obtain ⟨r, hr, h1, h2⟩ := hk0
    have hx : (r.1 ⟨k, hkN⟩, r.2) ∈ S' := ⟨r, hr, h1, rfl, rfl⟩
    have h4 : ⊤ ≤ LinearMap.range S'.toLinearPMap.toFun := by
      rw [← hW _ h2]
      apply Submodule.span_le.2
      rintro _ ⟨a, rfl⟩
      obtain ⟨y, _, hy⟩ := hdom _ (hS's _ hx a)
      exact ⟨y, hy⟩
    exact LinearMap.range_eq_top.1 (top_le_iff.1 h4)
  · intro a f h e
    refine huniq h.val _ _ (hmem h) ?_
    have h5 := hS's _ (hmem f) a
    rw [e]
    exact h5

/-- iterated difference annihilation -/
theorem si_diff {Y Z E : Type} [AddCommGroup Y] [Module ℂ Y] (Δ : Z → ℕ → Module.End ℂ Y)
    (hc : ∀ z a z' b, Commute (Δ z a) (Δ z' b)) (D : ℕ → E → Y)
    (hd : ∀ z i u, ∑ a ∈ Finset.range (i+1), Δ z a (D (i-a) u) = 0) :
    ∀ i u (l : List Z), i + 1 ≤ l.length → (l.map fun z => Δ z 0).prod (D i u) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u l hl
    cases l with
    | nil => simp at hl
    | cons z l =>
      have hl' : i ≤ l.length := by simpa using hl
      have hcl : ∀ a, Commute (l.map fun z => Δ z 0).prod (Δ z a) := fun a => by
        apply Commute.list_prod_left
        intro x hx
        obtain ⟨z', _, rfl⟩ := List.mem_map.1 hx
        exact hc _ _ _ _
      rw [List.map_cons, List.prod_cons, ← (hcl 0).eq, mul_apply_eq_comp]
      have h1 := hd z i u
      rw [Finset.sum_range_succ'] at h1
      have h2 : Δ z 0 (D i u) = -∑ a ∈ Finset.range i, Δ z (a+1) (D (i-(a+1)) u) :=
        eq_neg_of_add_eq_zero_right h1
      rw [h2, map_neg, map_sum, Finset.sum_eq_zero, neg_zero]
      intro a ha
      have ha' := Finset.mem_range.1 ha
      rw [← mul_apply_eq_comp, (hcl (a+1)).eq, mul_apply_eq_comp,
        ih (i-(a+1)) (by omega) u l (by omega), map_zero]

theorem si_stab {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (s : V) : ∀ x ∈ Submodule.span ℂ (Set.range (fun a => ρ a s)), ∀ a,
      ρ a x ∈ Submodule.span ℂ (Set.range (fun a => ρ a s)) := by
  intro x hx a
  have h : Submodule.span ℂ (Set.range (fun a => ρ a s)) ≤
      (Submodule.span ℂ (Set.range (fun a => ρ a s))).comap (ρ a) := by
    apply Submodule.span_le.2
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨a * b, by simp only [map_mul, mul_apply_eq_comp]⟩
  exact h hx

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

theorem bq_singular : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let R := Representation.coind P.subtype τ
      IsOpen (J : Set G) → v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →

      (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
        ∃ (d : ℕ) (a : Fin d → G), ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      IsClosed (P : Set G) →
      ∀ (L Γ : Subgroup G), L ≤ J → IsCompact (L : Set G) → IsOpen (L : Set G) →
      ∀ (B : Submodule ℂ (G → ℂ)) (σ : Representation ℂ G (G → ℂ)),
      (∀ a f x, σ a f x = f (x * a)) →
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧
        IsLocallyConstant (fun a => σ a f)) →
      ∀ (m : G → ℕ) (t : ∀ a, Fin (m a) → G),
      (∀ a, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a L L) (∃ i, (t a i)⁻¹ * z ∈ L)) ∧
        (∀ i j, (t a i)⁻¹ * t a j ∈ L → i = j)) →
      ∀ (d : ℕ) (ι : (Fin d → ℂ) →ₗ[ℂ] Representation.coindV P.subtype τ),
      Function.Injective ι →
      (∀ y, Iff (y ∈ LinearMap.range ι) (∀ k ∈ L, R k y = y)) →
      ∀ (O : Type) [CommRing O] [Algebra ℂ O] (ev : O →ₐ[ℂ] ℂ)
        (arc : O →ₐ[ℂ] PowerSeries ℂ) (F : (Fin d → ℂ) →ₗ[ℂ] (G → O))
        (T : G → ℕ → Module.End ℂ (Fin d → ℂ)),
      (∀ p, arc p = 0 → ev p = 0) →
      Function.Injective (fun u => fun x => ev (F u x)) →
      let C := fun (i : ℕ) (u : Fin d → ℂ) (x : G) => PowerSeries.coeff i (arc (F u x))
      ∀ (Q : Type) (Y Z : Q → Type) [∀ q, AddCommGroup (Y q)] [∀ q, Module ℂ (Y q)]
        (ct : ∀ q, (G → ℂ) →ₗ[ℂ] Y q) (Δ : ∀ q, Z q → ℕ → Module.End ℂ (Y q)),
      (∀ f : G → ℂ, (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) → (∀ k ∈ L, σ k f = f) →
        (∀ q, ∃ b : ℕ, ∀ z : Fin b → Z q,
          (List.ofFn (fun j => Δ q (z j) 0)).prod (ct q f) = 0) → f ∈ B) →
      (∀ q z a z' b, Commute (Δ q z a) (Δ q z' b)) →
      (∀ i u, (∀ γ ∈ Γ, ∀ x, C i u (γ*x) = C i u x) ∧ ∀ k ∈ L, σ k (C i u) = C i u) →
      (∀ q z i u, ∑ a ∈ Finset.range (i+1), Δ q z a (ct q (C (i-a) u)) = 0) →
      (∀ a u, ι (T a 0 u) = ∑ i, R (t a i) (ι u)) →
      (∀ a i u, (∑ j, σ (t a j) (C i u)) =
        ∑ b ∈ Finset.range (i+1), C (i-b) (T a b u)) →
      ∃ s : Representation.coindV P.subtype τ,
        s.val 1 = v ∧ s ≠ 0 ∧ (∀ j ∈ J, R j s = s) ∧
        (∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) ∧
        (∀ i, ∑ l, w i l • R (g i l) s = c i • s) ∧
      let U := Submodule.span ℂ (Set.range (fun a => R a s))
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = R a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ i, ∑ l, w i l • π (g i l) v = c i • v) ∧
        (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x)) ∧
        ∃ (Z₁ : Submodule ℂ (G → ℂ)) (e : Z₁ →ₗ[ℂ] W), Z₁ ≤ B ∧
          (∀ a, ∀ f ∈ Z₁, σ a f ∈ Z₁) ∧ Function.Surjective e ∧
          ∀ a (f h : Z₁), h.val = σ a f.val → e h = π a (e f)) := by
  classical
  intro G V I _ _ _ _ _ _ P J H τ v n g w c R hopen hv hfix hfac hnorm hg hperm heig hcos hadm hPcl
    L Γ hLJ hLc hLo B σ hσ hB m t ht d ι hι hιr O _ _ ev arc F T hker hinj C Q Y Z _ _ ct Δ
    hauto hcomm hC hdiff hT0 hT
  obtain ⟨s, hs1, hs0, hsJ, hsupp, hseig, W, iW, mW, π, q, v', hq, hqe, ⟨xs, hxs, hqs⟩, hv', hsm,
    hsimple, hvJ, hveig⟩ := Conjectures.LanglandsBridges.DanusInducedSimpleRealization G V I P J H τ v
      n g w c hopen hv hfix hfac hnorm hg hperm heig
  refine ⟨s, hs1, hs0, hsJ, hsupp, hseig, W, iW, mW, π, q, v', hq, hqe, ⟨xs, hxs, hqs⟩, hv', hsm,
    hsimple, hvJ, hveig, ?_, ?_⟩
  · intro K hKo hKc
    obtain ⟨e, a, ha⟩ := hcos K hKo hKc
    obtain ⟨F0, hF0, hF0m⟩ := si_coindfin P τ hPcl hadm K hKo hKc e a ha
    have hUst := si_stab R s
    let D : Submodule ℂ W := ⟨⟨⟨{y | ∀ k ∈ K, π k y = y},
      fun {x y} hx hy k hk => by rw [map_add, hx k hk, hy k hk]⟩, fun k _ => map_zero _⟩,
      fun c x hx k hk => by rw [map_smul, hx k hk]⟩
    refine ⟨D, ?_, fun x => Iff.rfl⟩
    let FU : Submodule ℂ (Representation.coindV P.subtype τ) :=
      F0 ⊓ Submodule.span ℂ (Set.range (fun a => R a s))
    have hFU : FiniteDimensional ℂ FU := Submodule.finiteDimensional_of_le (inf_le_left : FU ≤ F0)
    let f : FU →ₗ[ℂ] W := q.comp (Submodule.inclusion inf_le_right)
    have hle : D ≤ LinearMap.range f := by
      intro y hy
      obtain ⟨x, rfl⟩ := hq y
      have hxs := si_smooth R s J hopen hsJ x.val x.2
      obtain ⟨N, hN, hN1, hN2⟩ := si_orbit R K hKc x.val hxs
      have hNU : ∀ z ∈ N, ∃ z' : Submodule.span ℂ (Set.range (fun a => R a s)), z'.val = z ∧ q z' = q x := by
        intro z hz
        obtain ⟨k, hk, rfl⟩ := hN1 z hz
        exact ⟨⟨R k x.val, hUst _ x.2 k⟩, rfl, (hqe k x _ rfl).trans (hy k hk)⟩
      choose! z' hz' hqz' using hNU
      have hc : (N.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.card_pos.ne'
      have h3 : (∑ z ∈ N, z' z).val ∈ F0 := by
        rw [hF0m, Submodule.coe_sum, Finset.sum_congr rfl hz']
        exact hN2
      refine ⟨(N.card : ℂ)⁻¹ • ⟨(∑ z ∈ N, z' z).val, h3, (∑ z ∈ N, z' z).2⟩, ?_⟩
      rw [map_smul]
      change (N.card : ℂ)⁻¹ • q (∑ z ∈ N, z' z) = q x
      rw [map_sum, Finset.sum_congr rfl hqz', Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact Submodule.finiteDimensional_of_le hle
  -- automorphy of all coefficients
  have hCB : ∀ i u, C i u ∈ B := by
    intro i u
    refine hauto _ (hC i u).1 (hC i u).2 fun q => ⟨i+1, fun z => ?_⟩
    have h1 := si_diff (Δ q) (fun z a z' b => hcomm q z a z' b) (fun i u => ct q (C i u))
      (fun z i u => hdiff q z i u) i u (List.ofFn z) (by simp)
    rwa [List.map_ofFn] at h1
  obtain ⟨N, -, -, -, D, p, hp, hDB, hDC, hDH⟩ :=
    Conjectures.LanglandsBridges.EisensteinEvaluationJetSubquotient O G G d ev arc F B
      (fun a => ∑ j, σ (t a j)) T hker hinj hCB (fun a i u => by
        rw [LinearMap.sum_apply]; exact hT a i u)
  have hUst := si_stab R s
  let U : Submodule ℂ (Representation.coindV P.subtype τ) := Submodule.span ℂ (Set.range (fun a => R a s))
  let D1 : Submodule ℂ D := U.comap (ι.comp p)
  let φ : D1 →ₗ[ℂ] W := q.comp ((ι.comp p).restrict (p := D1) (q := U) fun x hx => hx)
  have hφ : ∀ (y : D1) (x : U), x.val = ι (p y.val) → φ y = q x := fun y x h =>
    congrArg q (Subtype.ext h.symm)
  have hfixD : ∀ (y : D) i, ∀ k ∈ L, σ k (y.val i) = y.val i := by
    intro y i k hk
    obtain ⟨u, _, hu⟩ := hDC y
    rw [hu, map_sum]
    exact Finset.sum_congr rfl fun a _ => (hC _ _).2 k hk
  have hsmD : ∀ (y : D) i, IsLocallyConstant (fun a => σ a (y.val i)) := fun y i =>
    (hB _ (hDB y i)).2.2
  have hfixφ : ∀ y : D1, ∀ k ∈ L, π k (φ y) = φ y := by
    intro y k hk
    exact (hqe k ⟨ι (p y.val), y.2⟩ ⟨ι (p y.val), y.2⟩
      (((hιr _).1 ⟨p y.val, rfl⟩ k hk).symm)).symm
  have hheck : ∀ (a : G) (y : D1), ∃ z : D1, (∀ i, z.val.val i = ∑ j, σ (t a j) (y.val.val i)) ∧
      φ z = ∑ j, π (t a j) (φ y) := by
    intro a y
    obtain ⟨z, hz1, hz2⟩ := hDH a y.val
    have h1 : ι (p z) = ∑ j, R (t a j) (ι (p y.val)) := by rw [hz1]; exact hT0 a _
    have h2 : ι (p z) ∈ U := by
      rw [h1]
      exact U.sum_mem fun j _ => hUst _ y.2 _
    refine ⟨⟨z, h2⟩, fun i => (hz2 i).trans (LinearMap.sum_apply _ _ _), ?_⟩
    have h3 : φ ⟨z, h2⟩ = q (∑ j, (⟨R (t a j) (ι (p y.val)), hUst _ y.2 _⟩ : U)) :=
      hφ _ _ (by rw [Submodule.coe_sum]; exact h1.symm)
    rw [h3, map_sum]
    exact Finset.sum_congr rfl fun j _ => hqe (t a j) ⟨ι (p y.val), y.2⟩ _ rfl
  obtain ⟨y0, hy0⟩ : ∃ y0 : D1, φ y0 = v' := by
    obtain ⟨u, hu⟩ := (hιr s).2 fun k hk => hsJ k (hLJ hk)
    obtain ⟨y, hy⟩ := hp u
    have h1 : ι (p y) = s := by rw [hy, hu]
    refine ⟨⟨y, ?_⟩, ?_⟩
    · change ι (p y) ∈ U
      rw [h1, ← hxs]
      exact xs.2
    · rw [← hqs]
      exact hφ _ _ (hxs.trans h1.symm)
  let S : Submodule ℂ ((Fin (N+1) → (G → ℂ)) × W) := Submodule.span ℂ
    {r | ∃ a, ∃ y : D1, r = ((fun i => σ a (y.val.val i)), π a (φ y))}
  have hkey : ∀ r ∈ S, ∀ h, ∃ z : D1, (∀ i, σ h (r.1 i) - z.val.val i ∈ siN σ L) ∧
      π h r.2 - φ z ∈ siN π L := by
    intro r hr h
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨a, y, rfl⟩ := hr
      obtain ⟨z, hz1, hz2⟩ := hheck (h * a) y
      refine ⟨((m (h * a) : ℕ) : ℂ)⁻¹ • z, fun i => ?_, ?_⟩
      · have h1 := si_hecke σ L (h * a) (m (h * a)) (t (h * a)) (ht (h * a)).1 (y.val.val i)
          (hfixD y.val i) (hsmD y.val i)
        rw [← hz1 i, map_mul, mul_apply_eq_comp] at h1
        exact h1
      · have h1 := si_hecke π L (h * a) (m (h * a)) (t (h * a)) (ht (h * a)).1 (φ y)
          (hfixφ y) (hsm _)
        rw [← hz2, map_mul, mul_apply_eq_comp] at h1
        rw [map_smul]
        exact h1
    | zero =>
      refine ⟨0, fun i => ?_, ?_⟩
      · change σ h 0 - 0 ∈ _
        rw [map_zero, sub_zero]; exact Submodule.zero_mem _
      · change π h 0 - φ 0 ∈ _
        rw [map_zero, map_zero, sub_zero]; exact Submodule.zero_mem _
    | add r r' _ _ h1 h2 =>
      obtain ⟨z, a1, a2⟩ := h1
      obtain ⟨z', b1, b2⟩ := h2
      refine ⟨z + z', fun i => ?_, ?_⟩
      · change σ h (r.1 i + r'.1 i) - (z.val.val i + z'.val.val i) ∈ _
        rw [map_add, add_sub_add_comm]
        exact Submodule.add_mem _ (a1 i) (b1 i)
      · change π h (r.2 + r'.2) - φ (z + z') ∈ _
        rw [map_add, map_add, add_sub_add_comm]
        exact Submodule.add_mem _ a2 b2
    | smul c r _ h1 =>
      obtain ⟨z, a1, a2⟩ := h1
      refine ⟨c • z, fun i => ?_, ?_⟩
      · change σ h (c • r.1 i) - c • z.val.val i ∈ _
        rw [map_smul, ← smul_sub]
        exact Submodule.smul_mem _ _ (a1 i)
      · change π h (c • r.2) - φ (c • z) ∈ _
        rw [map_smul, map_smul, ← smul_sub]
        exact Submodule.smul_mem _ _ a2
  have hv'L : ∀ k ∈ L, π k v' = v' := fun k hk => hvJ k (hLJ hk)
  refine si_pick σ π B hsimple (N+1) S ?_ ?_ ?_ ?_
  · intro r hr i
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨a, y, rfl⟩ := hr
      exact (hB _ (hDB y.val i)).1 a
    | zero => exact B.zero_mem
    | add r r' _ _ h1 h2 => exact B.add_mem h1 h2
    | smul c r _ h1 => exact B.smul_mem c h1
  · intro r hr h
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨a, y, rfl⟩ := hr
      refine Submodule.subset_span ⟨h * a, y, ?_⟩
      simp only [map_mul, mul_apply_eq_comp]
    | zero =>
      convert S.zero_mem using 1
      exact Prod.ext (funext fun i => map_zero (σ h)) (map_zero (π h))
    | add r r' _ _ h1 h2 =>
      convert S.add_mem h1 h2 using 1
      exact Prod.ext (funext fun i => map_add (σ h) _ _) (map_add (π h) _ _)
    | smul c r _ h1 =>
      convert S.smul_mem c h1 using 1
      exact Prod.ext (funext fun i => map_smul (σ h) _ _) (map_smul (π h) _ _)
  · intro r hr h1
    by_contra hne
    have h2 : ∀ h, π h r.2 ∈ siN π L := by
      intro h
      obtain ⟨z, hz1, hz2⟩ := hkey r hr h
      have h3 : z = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        refine si_inv σ L hLc _ (hfixD z.val i) ?_
        have h4 := hz1 i
        rw [h1] at h4
        change σ h 0 - _ ∈ _ at h4
        rw [map_zero, zero_sub] at h4
        exact (Submodule.neg_mem_iff _).1 h4
      rw [h3, map_zero, sub_zero] at hz2
      exact hz2
    have h3 : v' ∈ siN π L := by
      have h4 : ⊤ ≤ siN π L := by
        rw [← hsimple _ hne]
        apply Submodule.span_le.2
        rintro _ ⟨a, rfl⟩
        exact h2 a
      exact h4 trivial
    exact hv' (si_inv π L hLc v' hv'L h3)
  · refine ⟨_, Submodule.subset_span ⟨1, y0, rfl⟩, ?_⟩
    change π 1 (φ y0) ≠ 0
    rw [map_one, hy0]
    exact hv'

/-! Separation of Laurent monomials on an open set, following
`Conjectures.LanglandsBridges.EisensteinFamilyRegularJets`. -/
open scoped Topology in
theorem bq_sepmono {n : ℕ} (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (U : Set (Fin n → ℂ)) (ho : IsOpen U)
    (hne : U.Nonempty) (hnz : ∀ x ∈ U, ∀ j, x j ≠ 0)
    (h : ∀ x ∈ U, ∑ a ∈ s, c a * ∏ j, x j ^ a j = 0) :
    ∀ a ∈ s, c a = 0 := by
  classical
  induction s using Finset.induction_on generalizing c U with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := hne
    have hrest (b) (hb : b ∈ s) : c b = 0 := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (show b ≠ a by rintro rfl; contradiction)
      let T (q : ℝ) (z : Fin n → ℂ) (i : Fin n) := if i = j then (q : ℂ) * z i else z i
      have ht : Continuous (fun q => T q x) := by
        apply continuous_pi
        intro i
        by_cases hij : i = j <;> simp [T, hij] <;> fun_prop
      have hlim : ∀ᶠ q in 𝓝[>] (1 : ℝ), T q x ∈ U :=
        by
          have h1 : T 1 x = x := by funext i; simp [T]
          exact (ht.continuousWithinAt).eventually (ho.mem_nhds (show T 1 x ∈ U by rw [h1]; exact hx))
      obtain ⟨q,hq,hqx⟩ := (Filter.Eventually.and (show ∀ᶠ q in 𝓝[>] (1 : ℝ), (1 : ℝ) < q from self_mem_nhdsWithin) hlim).exists
      change (1 : ℝ) < q at hq
      have htc : Continuous (T q) := by
        apply continuous_pi
        intro i
        by_cases hij : i = j <;> simp [T, hij] <;> fun_prop
      have hscale (z : Fin n → ℂ) (d : Fin n → ℤ) :
          (∏ i, T q z i ^ d i) = (q : ℂ) ^ d j * ∏ i, z i ^ d i := by
        have hh : (q : ℂ) ^ d j = ∏ i : Fin n, if i = j then (q : ℂ) ^ d i else 1 := by simp
        rw [hh, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hij : i = j <;> simp [T, hij, mul_zpow]
      have hc := ih (fun d => c d * ((q : ℂ) ^ d j - (q : ℂ) ^ a j))
        (U ∩ T q ⁻¹' U) (ho.inter (ho.preimage htc)) ⟨x,hx,hqx⟩
        (fun z hz => hnz z hz.1) (by
          intro z hz
          have h₁ := h z hz.1
          have h₂ := h (T q z) hz.2
          have hh := congrArg₂ (· - ·) h₂ (congrArg ((q : ℂ) ^ a j * ·) h₁)
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha] at hh
          simp only [hscale, mul_zero, sub_zero] at hh
          rw [← zero_add (∑ d ∈ s, c d * ((q : ℂ) ^ d j - (q : ℂ) ^ a j) * ∏ i, z i ^ d i)]
          refine Eq.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)) hh
          · ring
          · intro d _; ring) b hb
      refine (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr ?_)
      intro he
      apply hj
      apply (zpow_right_strictMono₀ hq).injective
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_zpow] using he
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hds
    · have he := h x hx
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun b hb => by rw [hrest b hb, zero_mul])] at he
      have hz : c d * (∏ i, x i ^ d i) = 0 := by simpa using he
      exact (mul_eq_zero.mp hz).resolve_right (Finset.prod_ne_zero_iff.mpr
        fun i _ => zpow_ne_zero _ (hnz x hx i))
    · exact hrest d hds

theorem bq_dense {N : ℕ} {Ω : Set (Fin N → ℂ)} {O : Type} [CommRing O] [Algebra ℂ O]
    (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hnz : ∀ (x : Ω) (j : Fin N), x.val j ≠ 0)
    (hev : ∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
      ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j)
    (r : O) (h : ∀ x, ev x r = 0) : r = 0 := by
  classical
  obtain ⟨a, rfl⟩ := e.surjective r
  have he : ∑ v ∈ a.coeff.support, AddMonoidAlgebra.single v (a.coeff v) = a :=
    AddMonoidAlgebra.sum_coeff_single a
  have hh := bq_sepmono a.coeff.support a.coeff Ω ho hne (fun x hx => hnz ⟨x, hx⟩) (by
    intro x hx
    have h' := h ⟨x, hx⟩
    rw [← he, map_sum, map_sum] at h'
    simpa only [hev] using h')
  rw [← he, Finset.sum_eq_zero (fun v hv => by rw [hh v hv]; simp), map_zero]

theorem bq_eig {Y : Type} [AddCommGroup Y] [Module ℂ Y] {b : ℕ} (T : Fin b → Module.End ℂ Y)
    (hT : ∀ i j, Commute (T i) (T j)) (h k : Fin b → ℂ) (hhk : ∀ i, h i ≠ k i) (s : Finset (Fin b)) :
    ∀ (a : Y) (c : Fin b → Y), (∀ i, T i a = h i • a) → (∀ i, T i (c i) = k i • c i) →
      a + ∑ i ∈ s, c i = 0 → a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a c _ _ h0; rwa [Finset.sum_empty, add_comm, zero_add] at h0
  | insert j s hj ih =>
    intro a c ha hc h0
    let S : Module.End ℂ Y := T j - k j • 1
    have hS : ∀ y, S y = T j y - k j • y := fun y => rfl
    have hcom : ∀ i y, T i (S y) = S (T i y) := fun i y => by
      rw [hS, hS, map_sub, map_smul]
      congr 1
      exact congrArg (fun f : Module.End ℂ Y => f y) (hT i j).eq
    have h1 : S a = (h j - k j) • a := by rw [hS, ha, sub_smul]
    have h2 : S (c j) = 0 := by rw [hS, hc, sub_self]
    have h3 := ih (S a) (fun i => S (c i)) (fun i => by rw [hcom, ha, map_smul])
      (fun i => by rw [hcom, hc, map_smul]) (by
        rw [Finset.sum_insert hj] at h0
        have h4 := congrArg S h0
        rw [map_add, map_add, h2, zero_add, map_sum, map_zero] at h4
        exact h4)
    rw [h1] at h3
    exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (hhk j))

/-- the formal arc at `pt` on the line through the chamber point -/
theorem bq_arc {N : ℕ} {O : Type} [CommRing O] [Algebra ℂ O]
    (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (pt ev : O →ₐ[ℂ] ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, x j ≠ 0)
    (hev : ∀ (v : Fin N → ℤ) (c : ℂ), ev (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x j ^ v j) :
    ∃ arc : O →ₐ[ℂ] PowerSeries ℂ, (∀ p, PowerSeries.coeff 0 (arc p) = pt p) ∧
      ∀ p, arc p = 0 → ev p = 0 := by
  classical
  let z : Fin N → ℂ := fun j => pt (e (AddMonoidAlgebra.single (Pi.single j 1) 1))
  have hz : ∀ j, z j ≠ 0 := by
    intro j h
    have h1 : z j * pt (e (AddMonoidAlgebra.single (-Pi.single j 1) 1)) = 1 := by
      change pt _ * pt _ = 1
      rw [← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
      exact (congrArg pt (map_one e)).trans (map_one pt)
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  let l : Fin N → Polynomial ℂ := fun j => Polynomial.C (z j) + Polynomial.X * Polynomial.C (x j - z j)
  have hl0 : ∀ j, PowerSeries.constantCoeff (l j : PowerSeries ℂ) = z j := by
    intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    simp [l]
  have hl1 : ∀ j, (l j).eval 1 = x j := by
    intro j
    simp [l]
  have hU : ∀ j, IsUnit (l j : PowerSeries ℂ) := fun j =>
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hl0]; exact (hz j).isUnit)
  choose U hUl using hU
  let μ : Multiplicative (Fin N → ℤ) →* PowerSeries ℂ :=
    { toFun := fun v => ((∏ j, U j ^ (Multiplicative.toAdd v j) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
      map_one' := by
        rw [Finset.prod_eq_one fun j _ => ?_, Units.val_one]
        exact zpow_zero _
      map_mul' := fun a b => by
        rw [← Units.val_mul, ← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun j _ => zpow_add _ _ _ }
  let arc0 : AddMonoidAlgebra ℂ (Fin N → ℤ) →ₐ[ℂ] PowerSeries ℂ := AddMonoidAlgebra.lift ℂ _ _ μ
  have harc0 : ∀ v c, arc0 (AddMonoidAlgebra.single v c) =
      c • ((∏ j, U j ^ v j : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := fun v c =>
    AddMonoidAlgebra.lift_single _ _ _
  refine ⟨arc0.comp (e.symm : O →ₐ[ℂ] _), fun p => ?_, fun p hp => ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective p
    change PowerSeries.coeff 0 (arc0 (e.symm (e p))) = _
    rw [e.symm_apply_apply]
    let χ0 : Multiplicative (Fin N → ℤ) →* ℂ :=
      { toFun := fun v => pt (e (AddMonoidAlgebra.single (Multiplicative.toAdd v) 1))
        map_one' := (congrArg pt (map_one e)).trans (map_one pt)
        map_mul' := fun a b => by
          rw [← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]; rfl }
    have hχ : ∀ v : Fin N → ℤ, pt (e (AddMonoidAlgebra.single v 1)) = ∏ j, z j ^ v j := by
      intro v
      have h1 : v = ∑ j, v j • (Pi.single j 1 : Fin N → ℤ) := by
        conv_lhs => rw [← Finset.univ_sum_single v]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      have h2 : Multiplicative.ofAdd v = ∏ j, (Multiplicative.ofAdd (Pi.single j 1 : Fin N → ℤ)) ^ v j := by
        conv_lhs => rw [h1, ofAdd_sum]
        rfl
      have h3 := congrArg (fun w => (χ0.toHomUnits w : ℂ)) h2
      change χ0 (Multiplicative.ofAdd v) = _ at h3
      refine Eq.trans h3 ?_
      rw [map_prod, Units.coe_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add p p' h h' => rw [map_add, map_add, map_add, map_add, h, h']
    | single v c =>
      have h1 : AddMonoidAlgebra.single v c = c • (AddMonoidAlgebra.single v 1 : AddMonoidAlgebra ℂ (Fin N → ℤ)) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [harc0, map_smul, h1, map_smul, map_smul, hχ, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        Units.coe_prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have h2 : ∀ w : ℤ, PowerSeries.constantCoeff ((U j ^ w : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = z j ^ w := by
        intro w
        have h3 := map_zpow (Units.map (PowerSeries.constantCoeff (R := ℂ) : PowerSeries ℂ →* ℂ)) (U j) w
        have h4 := congrArg Units.val h3
        rw [Units.val_zpow_eq_zpow_val] at h4
        refine Eq.trans h4 ?_
        congr 1
        change PowerSeries.constantCoeff (U j : PowerSeries ℂ) = _
        rw [hUl, hl0]
      exact h2 _
  · obtain ⟨p, rfl⟩ := e.surjective p
    have hp' : arc0 p = 0 := by
      have : arc0 (e.symm (e p)) = 0 := hp
      rwa [e.symm_apply_apply] at this
    let q : Polynomial ℂ := ∏ j, l j
    have hq : (q : PowerSeries ℂ) = ((∏ j, U j : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
      rw [Units.coe_prod]
      exact (map_prod Polynomial.coeToPowerSeries.ringHom l Finset.univ).trans
        (Finset.prod_congr rfl fun j _ => (hUl j).symm)
    have hq1 : q.eval 1 = ∏ j, x j := by
      rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun j _ => hl1 j
    have key : ∀ p : AddMonoidAlgebra ℂ (Fin N → ℤ), ∃ (K : ℕ) (P : Polynomial ℂ),
        (P : PowerSeries ℂ) = arc0 p * (q : PowerSeries ℂ) ^ K ∧ P.eval 1 = ev (e p) * (q.eval 1) ^ K := by
      intro p
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, 0, by rw [map_zero, zero_mul, Polynomial.coe_zero], by
          rw [map_zero, map_zero, zero_mul, Polynomial.eval_zero]⟩
      | add p p' h h' =>
        obtain ⟨K, P, h1, h2⟩ := h
        obtain ⟨K', P', h1', h2'⟩ := h'
        refine ⟨K + K', P * q ^ K' + P' * q ^ K, ?_, ?_⟩
        · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
            Polynomial.coe_pow, h1, h1', map_add]
          ring
        · rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_pow, h2, h2', map_add, map_add]
          ring
      | single v c =>
        let K : ℕ := ∑ j, (v j).natAbs
        have hK : ∀ j, 0 ≤ v j + K := by
          intro j
          have h1 : (v j).natAbs ≤ K := Finset.single_le_sum (f := fun j => (v j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        have hK' : ∀ j, ((v j + K).toNat : ℤ) = v j + K := fun j => Int.toNat_of_nonneg (hK j)
        refine ⟨K, Polynomial.C c * ∏ j, l j ^ (v j + K).toNat, ?_, ?_⟩
        · rw [harc0, hq, smul_mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Finset.prod_pow,
            ← Finset.prod_mul_distrib, Polynomial.coe_mul, Polynomial.coe_C, PowerSeries.smul_eq_C_mul]
          congr 1
          rw [Units.coe_prod]
          refine (map_prod Polynomial.coeToPowerSeries.ringHom _ Finset.univ).trans
            (Finset.prod_congr rfl fun j _ => ?_)
          rw [map_pow]
          change (l j : PowerSeries ℂ) ^ _ = _
          rw [← hUl, ← Units.val_pow_eq_pow_val, ← zpow_natCast, hK', zpow_add, zpow_natCast]
        · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, hev, hq1, mul_assoc,
            ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Polynomial.eval_pow, hl1, ← zpow_natCast, hK', zpow_add₀ (hx j), zpow_natCast]
    obtain ⟨K, P, h1, h2⟩ := key p
    rw [hp', zero_mul] at h1
    have h3 : P = 0 := Polynomial.coe_injective ℂ (h1.trans Polynomial.coe_zero.symm)
    rw [h3, Polynomial.eval_zero] at h2
    refine (mul_eq_zero.mp h2.symm).resolve_right (pow_ne_zero _ ?_)
    rw [hq1]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hx j

theorem Conjectures.LanglandsBridges.BridgeV1ChamberToGlobalQuotient : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let R := Representation.coind P.subtype τ
      IsOpen (J : Set G) → v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →

      (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
        ∃ (d : ℕ) (a : Fin d → G), ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      IsClosed (P : Set G) →
      ∀ (L Γ : Subgroup G), L ≤ J → IsCompact (L : Set G) → IsOpen (L : Set G) →
      ∀ (B : Submodule ℂ (G → ℂ)) (σ : Representation ℂ G (G → ℂ)),
      (∀ a f x, σ a f x = f (x * a)) →
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧
        IsLocallyConstant (fun a => σ a f)) →
      ∀ (m : G → ℕ) (t : ∀ a, Fin (m a) → G),
      (∀ a, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a L L) (∃ i, (t a i)⁻¹ * z ∈ L)) ∧
        (∀ i j, (t a i)⁻¹ * t a j ∈ L → i = j)) →
      ∀ (d : ℕ) (ι : (Fin d → ℂ) →ₗ[ℂ] Representation.coindV P.subtype τ),
      Function.Injective ι →
      (∀ y, Iff (y ∈ LinearMap.range ι) (∀ k ∈ L, R k y = y)) →
      ∀ (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
        [CommRing O] [IsDomain O] [Algebra ℂ O]
        (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
        (pt : O →ₐ[ℂ] ℂ) (A M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M]
        (row : A → M) (rhs : A → O) (test : Fin d → G → M) (E : Fin d → Ω → G → ℂ)
        (Q : Type) (r : Q → ℕ) (β : Q → Type),
      let Z := fun q : Q => Fin (r q) → ℤ
      ∀ θ : (q : Q) → β q → Z q → (G →₀ ℂ),
        IsOpen Ω → Ω.Nonempty →
        (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
        (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
          ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) →
        let solves : {F : Type} → [Field F] → (O →+* F) → (M → F) → Prop :=
          fun {_} [_] φ u =>
            (∀ a d : M, u (a + d) = u a + u d) ∧
            (∀ (a : O) (d : M), u (a • d) = φ a * u d) ∧
            (∀ w : A, u (row w) = φ (rhs w))
        let kills := fun (q : Q) (s : ℕ) (h : Fin s → Z q → ℂ) (v : G → ℂ) =>
          ∀ (j : β q) (a : Fin s → Z q) (z : Z q),
            (List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
              (fun (g : Z q → ℂ) (p : Z q × ℂ) (u : Z q) => g (u + p.1) - p.2 * g u)
              (fun u => Finsupp.linearCombination ℂ v (θ q j u)) z = 0
        (∀ x : Ω, ∃ u : M → ℂ,
          solves (ev x).toRingHom u ∧
          (∀ v : M → ℂ, solves (ev x).toRingHom v → v = u) ∧
          (∀ (i : Fin d) (a : G), u (test i a) = E i x a)) →
        (∀ (i : Fin d) (q : Q), ∃ (s : ℕ) (χ : Fin s → (Multiplicative (Z q) →* Oˣ)),
          ∀ x : Ω, kills q s
            (fun l a => ev x (χ l (Multiplicative.ofAdd a) : O)) (E i x)) →
        (∀ f : G → ℂ, (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) → (∀ k ∈ L, σ k f = f) →
          (∀ q, ∃ (b : ℕ) (η : Fin b → (Multiplicative (Z q) →* ℂˣ)),
            kills q b (fun l a => (η l (Multiplicative.ofAdd a) : ℂ)) f) → f ∈ B) →
        let F := fun (x : Ω) (u : Fin d → ℂ) => ∑ i, u i • E i x
        ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (ct : (G → ℂ) →ₗ[ℂ] Y)
          (b : ℕ) (main : Ω → (Fin d → ℂ) →ₗ[ℂ] Y)
          (aux : Ω → Fin b → (Fin d → ℂ) →ₗ[ℂ] Y)
          (T : Fin b → Module.End ℂ Y) (h k : Fin b → O),
        (∀ i j, Commute (T i) (T j)) → (∀ i, h i ≠ k i) →
        (∀ x, Function.Injective (main x)) →
        (∀ x u, ct (F x u) = main x u + ∑ i, aux x i u) →
        (∀ x i u, T i (main x u) = ev x (h i) • main x u ∧
          T i (aux x i u) = ev x (k i) • aux x i u) →
        (∀ x u, (∀ γ ∈ Γ, ∀ a, F x u (γ*a) = F x u a) ∧ ∀ l ∈ L, σ l (F x u) = F x u) →
        ∀ Hk : G → Matrix (Fin d) (Fin d) O,
        (∀ a x u, (∑ j, σ (t a j) (F x u)) = F x (((Hk a).map (ev x)).mulVec u)) →
        (∀ a u, ι (((Hk a).map pt).mulVec u) = ∑ j, R (t a j) (ι u)) →
      ∃ s : Representation.coindV P.subtype τ,
        s.val 1 = v ∧ s ≠ 0 ∧ (∀ j ∈ J, R j s = s) ∧
        (∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) ∧
        (∀ i, ∑ l, w i l • R (g i l) s = c i • s) ∧
      let U := Submodule.span ℂ (Set.range (fun a => R a s))
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = R a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ i, ∑ l, w i l • π (g i l) v = c i • v) ∧
        (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x)) ∧
        ∃ (Z₁ : Submodule ℂ (G → ℂ)) (e : Z₁ →ₗ[ℂ] W), Z₁ ≤ B ∧
          (∀ a, ∀ f ∈ Z₁, σ a f ∈ Z₁) ∧ Function.Surjective e ∧
          ∀ a (f h : Z₁), h.val = σ a f.val → e h = π a (e f)) := by
  classical
  intro G V I _ _ _ _ _ _ P J H τ v n g w c R hJo hv0 hPJ hH hHJ hgH hperm hsum hcoset hadm hPc L Γ hLJ hLc hLo
    B σ hσ hB m t ht d ι hιi hιr N Ω O _ _ _ e ev pt A M _ _ _ row rhs test E Q r β Z θ hΩo hΩn hΩz hev
    solves kills hsol hchi hcrit F Y _ _ ct b main aux T h k hTc hhk hmi hct hTm hinv Hk hHk hpt
  have dense : ∀ p : O, (∀ x, ev x p = 0) → p = 0 := bq_dense e ev hΩo hΩn hΩz hev
  have ext : ∀ p q : O, (∀ x, ev x p = ev x q) → p = q := fun p q hpq =>
    sub_eq_zero.mp (dense _ fun x => by rw [map_sub, hpq, sub_self])
  -- a chamber point separating the constant terms
  obtain ⟨x₀, hx₀⟩ : ∃ x : Ω, ev x (∏ i, (h i - k i)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hhk i)) (dense _ hcon)
  have hsep : ∀ i, ev x₀ (h i) ≠ ev x₀ (k i) := by
    intro i hi
    rw [map_prod] at hx₀
    exact Finset.prod_ne_zero_iff.mp hx₀ i (Finset.mem_univ i) (by rw [map_sub, hi, sub_self])
  have hFinj : ∀ u, F x₀ u = 0 → u = 0 := by
    intro u hu
    have h1 := hct x₀ u
    rw [hu, map_zero] at h1
    have h2 := bq_eig T hTc (fun i => ev x₀ (h i)) (fun i => ev x₀ (k i)) hsep Finset.univ
      (main x₀ u) (fun i => aux x₀ i u) (fun i => (hTm x₀ i u).1) (fun i => (hTm x₀ i u).2) h1.symm
    exact hmi x₀ (h2.trans (map_zero _).symm)
  obtain ⟨f, -, hreg⟩ := Conjectures.LanglandsBridges.EisensteinFamilyRegularJets N Ω O (FractionRing O) e ev G Q
    (Fin d) A M row rhs test E r β θ hΩo hΩn hΩz hev hsol hchi
  obtain ⟨p, Yl, -, hp0, -, hYE, hjet⟩ := hreg x₀
  obtain ⟨arc, harc0, harc⟩ := bq_arc e pt (ev x₀) x₀.val (hΩz x₀) (hev x₀)
  let Fl : (Fin d → ℂ) →ₗ[ℂ] (G → O) :=
    { toFun := fun u x => ∑ i, u i • Yl (test i x)
      map_add' := fun u u' => funext fun x => by
        change ∑ i, (u i + u' i) • Yl (test i x) = ∑ i, u i • Yl (test i x) + ∑ i, u' i • Yl (test i x)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
      map_smul' := fun a u => funext fun x => by
        change ∑ i, (a * u i) • Yl (test i x) = a • ∑ i, u i • Yl (test i x)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _ }
  have hFl : ∀ u x, Fl u x = ∑ i, u i • Yl (test i x) := fun _ _ => rfl
  have hF : ∀ x u a, F x u a = ∑ i, u i * E i x a := by
    intro x u a
    change (∑ i, u i • E i x) a = _
    rw [Finset.sum_apply]; rfl
  have hev1 : ∀ x u a, ev x (Fl u a) = ev x p * F x u a := by
    intro x u a
    rw [hFl, map_sum, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hYE, smul_eq_mul]; ring
  have hinj : Function.Injective (fun u => fun x => ev x₀ (Fl u x)) := by
    have h1 : ∀ u, (∀ x, ev x₀ (Fl u x) = 0) → u = 0 := by
      intro u hu
      refine hFinj u (funext fun a => ?_)
      have h2 := hu a
      rw [hev1] at h2
      exact (mul_eq_zero.mp h2).resolve_left hp0
    intro u u' huu
    refine sub_eq_zero.mp (h1 _ fun x => ?_)
    rw [map_sub, Pi.sub_apply, map_sub]
    exact sub_eq_zero.mpr (congrFun huu x)
  let C := fun (i : ℕ) (u : Fin d → ℂ) (x : G) => PowerSeries.coeff i (arc (Fl u x))
  have hCinv : ∀ i u, (∀ γ ∈ Γ, ∀ x, C i u (γ*x) = C i u x) ∧ ∀ k ∈ L, σ k (C i u) = C i u := by
    intro i u
    refine ⟨fun γ hγ x => ?_, fun l hl => funext fun x => ?_⟩
    · have h1 : Fl u (γ*x) = Fl u x := ext _ _ fun y => by
        rw [hev1, hev1, (hinv y u).1 γ hγ]
      change PowerSeries.coeff i (arc (Fl u (γ*x))) = PowerSeries.coeff i (arc (Fl u x))
      rw [h1]
    · have h1 : Fl u (x*l) = Fl u x := ext _ _ fun y => by
        rw [hev1, hev1, ← hσ l (F y u) x, (hinv y u).2 l hl]
      rw [hσ]
      change PowerSeries.coeff i (arc (Fl u (x*l))) = PowerSeries.coeff i (arc (Fl u x))
      rw [h1]
  have hCB : ∀ i u, C i u ∈ B := by
    intro i u
    refine hcrit _ (hCinv i u).1 (hCinv i u).2 fun q => ?_
    obtain ⟨s, η, hη⟩ := hjet arc i q
    refine ⟨s, η, ?_⟩
    have h1 : C i u = fun a => ∑ j, u j * PowerSeries.coeff i (arc (Yl (test j a))) := by
      funext a
      change PowerSeries.coeff i (arc (Fl u a)) = _
      rw [hFl, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
    rw [h1]
    exact hη u
  let Tl : G → ℕ → Module.End ℂ (Fin d → ℂ) := fun a b =>
    Matrix.toLin' ((Hk a).map fun y => PowerSeries.coeff b (arc y))
  have hTl : ∀ a b u, Tl a b u = ((Hk a).map fun y => PowerSeries.coeff b (arc y)).mulVec u := fun a b u =>
    Matrix.toLin'_apply _ _
  have hheck : ∀ a u x, ∑ j, Fl u (x * t a j) = ∑ l, (∑ i, u i • Hk a l i) * Yl (test l x) := by
    intro a u x
    refine ext _ _ fun y => ?_
    have h1 := congrFun (hHk a y u) x
    rw [Finset.sum_apply] at h1
    rw [map_sum, map_sum, Finset.sum_congr rfl fun j _ => hev1 y u (x * t a j), ← Finset.mul_sum]
    have h2 : ∑ j, F y u (x * t a j) = F y (((Hk a).map (ev y)).mulVec u) x := by
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => (hσ _ _ _).symm
    rw [h2, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hYE, map_sum]
    have h3 : ((Hk a).map (ev y)).mulVec u l = ∑ i, ev y (u i • Hk a l i) := by
      change ∑ i, ev y (Hk a l i) * u i = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [h3]; ring
  refine bq_singular G V I P J H τ v n g w c hJo hv0 hPJ hH hHJ hgH hperm hsum hcoset hadm hPc L Γ hLJ hLc hLo
    B σ hσ hB m t ht d ι hιi hιr O (ev x₀) arc Fl Tl harc hinj Unit (fun _ => (G → ℂ) ⧸ B) (fun _ => Unit)
    (fun _ => B.mkQ) (fun _ _ a => if a = 0 then 1 else 0) ?_ ?_ hCinv ?_ ?_ ?_
  · intro f _ _ h3
    obtain ⟨b, hb⟩ := h3 ()
    have h4 := hb fun _ => ()
    have h5 : (List.ofFn fun _ : Fin b => (if (0 : ℕ) = 0 then 1 else 0 : Module.End ℂ ((G → ℂ) ⧸ B))).prod = 1 := by
      rw [if_pos rfl, List.ofFn_const, List.prod_replicate, one_pow]
    have h6 : B.mkQ f = 0 := by
      have h7 := h4
      rw [h5] at h7
      exact h7
    exact (Submodule.Quotient.mk_eq_zero B).mp h6
  · intro _ _ a _ b
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.zero_left _
    · exact Commute.zero_left _
  · intro _ _ i u
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : B.mkQ (C (i-a) u) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr (hCB _ _)
    exact (congrArg _ h1).trans (map_zero _)
  · intro a u
    rw [hTl, ← hpt]
    congr 2
    exact Matrix.ext fun i j => harc0 _
  · intro a i u
    funext x
    rw [Finset.sum_apply, Finset.sum_apply]
    have h1 : ∑ j, σ (t a j) (C i u) x = PowerSeries.coeff i (arc (∑ j, Fl u (x * t a j))) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => hσ _ _ _
    refine h1.trans ?_
    rw [hheck, map_sum, map_sum]
    have h2 : ∀ b, C (i-b) (Tl a b u) x = ∑ l, (Tl a b u l) * PowerSeries.coeff (i-b) (arc (Yl (test l x))) := by
      intro b
      change PowerSeries.coeff (i-b) (arc (Fl _ x)) = _
      rw [hFl, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun b _ => (h2 b).symm)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q => PowerSeries.coeff p (arc (∑ i, u i • Hk a l i)) * PowerSeries.coeff q (arc (Yl (test l x))))]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [hTl]
    change _ = ∑ i, PowerSeries.coeff b (arc (Hk a l i)) * u i
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
