import Mathlib

theorem fo_char {A : Type} [CommGroup A] [Finite A] (P : Subgroup A) [Fintype P] (φ : P → ℂ)
    (h : ∀ χ : A →* ℂˣ, (∃ p : P, χ p.val ≠ 1) → ∑ s : P, (χ s.val : ℂ) * φ s = 0) (q : P) :
    φ q = φ 1 := by
  classical
  have := Fintype.ofFinite (Additive A)
  let X : AddChar (Additive A) ℂ → (A →* ℂˣ) := fun ψ => MonoidHom.toHomUnits
    { toFun := fun a => ψ (Additive.ofMul a)
      map_one' := ψ.map_zero_eq_one
      map_mul' := fun a b => ψ.map_add_eq_mul _ _ }
  have hX : ∀ ψ a, ((X ψ a : ℂˣ) : ℂ) = ψ (Additive.ofMul a) := fun ψ a => rfl
  let g : AddChar (Additive A) ℂ → ℂ := fun ψ => ∑ s : P, (X ψ s.val : ℂ) * φ s
  have key : ∀ q : P, (Fintype.card (Additive A) : ℂ) * φ q = ∑ ψ, g ψ := by
    intro q
    have h1 : ∀ ψ, g ψ = ∑ s : P, ψ (Additive.ofMul s.val - Additive.ofMul q.val) * φ s := by
      intro ψ
      have h2 : ∀ s : P, ψ (Additive.ofMul s.val - Additive.ofMul q.val) * φ s =
          ((X ψ q.val)⁻¹ : ℂˣ).val * ((X ψ s.val : ℂ) * φ s) := by
        intro s
        have h3 : Additive.ofMul s.val - Additive.ofMul q.val =
            Additive.ofMul (s.val * q.val⁻¹) := by
          rw [ofMul_mul, ofMul_inv, sub_eq_add_neg]
        rw [h3, ← hX, map_mul, map_inv, Units.val_mul]
        ring
      rw [Finset.sum_congr rfl fun s _ => h2 s, ← Finset.mul_sum]
      show g ψ = _ * g ψ
      by_cases h4 : ∃ p : P, X ψ p.val ≠ 1
      · rw [show g ψ = 0 from h _ h4, mul_zero]
      · push Not at h4
        rw [h4 q, inv_one, Units.val_one, one_mul]
    rw [Finset.sum_congr rfl fun ψ _ => h1 ψ, Finset.sum_comm]
    have h5 : ∀ s : P, ∑ ψ : AddChar (Additive A) ℂ,
        ψ (Additive.ofMul s.val - Additive.ofMul q.val) * φ s =
        if s = q then (Fintype.card (Additive A) : ℂ) * φ s else 0 := by
      intro s
      rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite]
      by_cases h6 : s = q
      · subst h6
        simp
      · have h7 : Additive.ofMul s.val - Additive.ofMul q.val ≠ 0 := fun h8 =>
          h6 (Subtype.ext (Additive.ofMul.injective (sub_eq_zero.1 h8)))
        simp [h6, h7]
    rw [Finset.sum_congr rfl fun s _ => h5 s, Finset.sum_ite_eq']
    simp
  have hc : (Fintype.card (Additive A) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact mul_left_cancel₀ hc ((key q).trans (key 1).symm)

theorem Conjectures.LanglandsBridges.BridgeV2FullLevelCharacterObstruction : (by
  classical
  exact
    ∀ (E Q : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
      (K : Subgroup E) (β : E →* Q) (f : E → ℂ),
    IsCompact (K : Set E) → Continuous β → IsLocallyConstant f →
    (∀ k ∈ K, β k = 1 → ∀ x, f (x*k) = f x) →
    (∃ J : Subgroup E, IsOpen (J : Set E) ∧ ∀ k ∈ J, ∀ x, f (x*k) = f x) →
    (∃ k ∈ K, ∃ x, f (x*k) ≠ f x) →
    ∃ (χ : Q →* ℂˣ) (g : E → ℂ),
      IsLocallyConstant χ ∧ (∃ m : ℕ, 0 < m ∧ ∀ z, χ z ^ m = 1) ∧
      (∃ k ∈ K, χ (β k) ≠ 1) ∧
      g ∈ Submodule.span ℂ (Set.range (fun k : K => fun x : E => f (x*k.val))) ∧
      (∀ k ∈ K, ∀ x, g (x*k) = (χ (β k) : ℂ)⁻¹ * g x) ∧
      let h := fun x => (χ (β x) : ℂ) * g x
      h ≠ 0 ∧ IsLocallyConstant h ∧ (∀ k ∈ K, ∀ x, h (x*k) = h x) ∧
      (∀ a, β a = 1 → (∀ x, f (a*x) = f x) → ∀ x, h (a*x) = h x) ∧
      (∀ (n : ℕ) (r : Fin n → E) (c : Fin n → ℂ) (b : ℂ) (z : Q),
        (∀ i, β (r i) = z) → (∀ i, ∀ k ∈ K, Commute (r i) k) →
        (∀ x, ∑ i, c i * f (x*r i) = b * f x) →
        ∀ x, ∑ i, c i * h (x*r i) = (χ z : ℂ) * b * h x) ∧
      (∀ (A : Type) [MeasurableSpace A] (μ : MeasureTheory.Measure A) (u : A → E),
        (∀ a, β (u a) = 1) →
        (∀ x, MeasureTheory.Integrable (fun a => f (u a*x)) μ) →
        (∀ x, (∫ a, f (u a*x) ∂μ) = 0) →
        ∀ x, (∫ a, h (u a*x) ∂μ) = 0)) := by
  classical
  intro E Q _ _ _ _ _ _ _ _ _ K β f hKc hβ hf hKβ hJ hne
  obtain ⟨J, hJo, hJf⟩ := hJ
  obtain ⟨k0, hk0, x0, hx0⟩ := hne
  let S : Subgroup E :=
    { carrier := {z | ∀ x, f (x*z) = f x}
      one_mem' := fun x => by rw [mul_one]
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha x => by
        have h1 := ha (x * a⁻¹)
        rw [inv_mul_cancel_right] at h1
        exact h1.symm }
  have hSo : IsOpen (S : Set E) := Subgroup.isOpen_mono (H₁ := J) (H₂ := S) (fun k hk => hJf k hk) hJo
  have hC : IsClosed (β '' ((K : Set E) \ S)) := ((hKc.diff hSo).image hβ).isClosed
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (β '' ((K : Set E) \ S))ᶜ) hC.isOpen_compl (by
      rintro ⟨k, ⟨hk, hkS⟩, h1⟩
      exact hkS (hKβ k hk h1))
  have hUo : IsOpen (U.toSubgroup : Set Q) := U.toOpenSubgroup.isOpen
  have hUS : ∀ k ∈ K, β k ∈ U.toSubgroup → ∀ x, f (x*k) = f x := by
    intro k hk h
    by_contra h1
    exact hU h ⟨k, ⟨hk, h1⟩, rfl⟩
  have hfin : Finite (Q ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ hUo
  let π : Q →* Q ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
  let P : Subgroup (Q ⧸ U.toSubgroup) := K.map (π.comp β)
  have hPf : Fintype P := Fintype.ofFinite P
  have hsec : ∀ q : P, ∃ k ∈ K, π (β k) = q.val := fun q => q.2
  choose s hsK hsq using hsec
  have hfs : ∀ k ∈ K, ∀ k' ∈ K, π (β k) = π (β k') → ∀ x, f (x*k) = f (x*k') := by
    intro k hk k' hk' h x
    have h1 : k'⁻¹ * k ∈ K := K.mul_mem (K.inv_mem hk') hk
    have h2 : β (k'⁻¹ * k) ∈ U.toSubgroup := by
      rw [map_mul, map_inv]
      exact QuotientGroup.eq.1 h.symm
    have h3 := hUS _ h1 h2 (x * k')
    rw [← h3]
    congr 1
    group
  obtain ⟨θ, ⟨p1, hp1⟩, hθ⟩ : ∃ θ : (Q ⧸ U.toSubgroup) →* ℂˣ, (∃ p : P, θ p.val ≠ 1) ∧
      ∑ q : P, (θ q.val : ℂ) * f (x0 * s q) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := fo_char P (fun q => f (x0 * s q)) (fun χ h => hcon χ h) ⟨π (β k0), k0, hk0, rfl⟩
    apply hx0
    rw [hfs k0 hk0 (s ⟨π (β k0), k0, hk0, rfl⟩) (hsK _)
      (hsq ⟨π (β k0), k0, hk0, rfl⟩).symm]
    refine h1.trans ?_
    refine hUS _ (hsK 1) ?_ x0
    exact (QuotientGroup.eq_one_iff _).1 (hsq 1)
  let χ : Q →* ℂˣ := θ.comp π
  let g : E → ℂ := fun x => ∑ q : P, (θ q.val : ℂ) * f (x * s q)
  have hχl : IsLocallyConstant χ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have h1 : (fun y => z⁻¹ * y) ⁻¹' (U.toSubgroup : Set Q) ∈ nhds z :=
      (hUo.preimage (continuous_const_mul z⁻¹)).mem_nhds (by
        show z⁻¹ * z ∈ U.toSubgroup
        rw [inv_mul_cancel]
        exact U.toSubgroup.one_mem)
    filter_upwards [h1] with y hy
    exact congrArg θ (QuotientGroup.eq.2 hy).symm
  have hgl : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h2 : ∀ᶠ y in nhds x, ∀ q : P, f (y * s q) = f (x * s q) := by
      rw [Filter.eventually_all]
      intro q
      exact (IsLocallyConstant.iff_eventually_eq _).1
        (hf.comp_continuous (continuous_mul_const (s q))) x
    filter_upwards [h2] with y hy
    exact Finset.sum_congr rfl fun q _ => by rw [hy q]
  have hgK : ∀ k ∈ K, ∀ x, g (x*k) = (χ (β k) : ℂ)⁻¹ * g x := by
    intro k hk x
    let κ : P := ⟨π (β k), k, hk, rfl⟩
    show ∑ q : P, (θ q.val : ℂ) * f (x * k * s q) = _ * ∑ q : P, (θ q.val : ℂ) * f (x * s q)
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft κ) _ _ fun q => ?_
    have h1 : f (x * k * s q) = f (x * s (κ * q)) := by
      rw [mul_assoc]
      refine hfs _ (K.mul_mem hk (hsK q)) _ (hsK _) ?_ x
      rw [hsq, map_mul, map_mul, hsq]
      rfl
    have h2 : (θ (κ * q).val : ℂ) = (χ (β k) : ℂ) * (θ q.val : ℂ) := by
      rw [← Units.val_mul]
      exact congrArg Units.val (map_mul θ κ.val q.val)
    show _ = _ * ((θ (κ * q).val : ℂ) * f (x * s (κ * q)))
    rw [h1, h2, mul_assoc, inv_mul_cancel_left₀ (χ (β k)).ne_zero]
  refine ⟨χ, g, hχl, ⟨Nat.card (Q ⧸ U.toSubgroup), Nat.card_pos, fun z => ?_⟩, ?_, ?_, hgK, ?_⟩
  · show θ (π z) ^ _ = 1
    rw [← map_pow, pow_card_eq_one', map_one]
  · obtain ⟨k, hk, h⟩ := p1.2
    refine ⟨k, hk, ?_⟩
    show θ (π (β k)) ≠ 1
    have h' : π (β k) = p1.val := h
    rw [h']
    exact hp1
  · have h1 : g = ∑ q : P, (θ q.val : ℂ) • (fun x : E => f (x * s q)) := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [h1]
    exact Submodule.sum_mem _ fun q _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s q, hsK q⟩, rfl⟩)
  · intro h
    have hh : ∀ x, h x = (χ (β x) : ℂ) * g x := fun x => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 x0
      exact mul_ne_zero (χ (β x0)).ne_zero hθ h1
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (hχl.comp_continuous hβ) x,
        (IsLocallyConstant.iff_eventually_eq _).1 hgl x] with y h1 h2
      have h1' : χ (β y) = χ (β x) := h1
      rw [hh, hh, h1', h2]
    · intro k hk x
      rw [hh, hh, hgK k hk, map_mul, map_mul, Units.val_mul, mul_assoc,
        mul_inv_cancel_left₀ (χ (β k)).ne_zero]
    · intro a ha hfa x
      rw [hh, hh, map_mul, ha, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by rw [mul_assoc, hfa]
    · intro n r c b z hr hcomm hc x
      have h1 : ∀ i, c i * h (x * r i) = ((χ (β x) : ℂ) * (χ z : ℂ)) *
          ∑ q : P, (θ q.val : ℂ) * (c i * f (x * s q * r i)) := by
        intro i
        rw [hh, map_mul, hr, map_mul, Units.val_mul]
        have h2 : g (x * r i) = ∑ q : P, (θ q.val : ℂ) * f (x * s q * r i) :=
          Finset.sum_congr rfl fun q _ => by
            rw [mul_assoc, (hcomm i (s q) (hsK q)).eq, ← mul_assoc]
        rw [h2, mul_left_comm, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, Finset.sum_comm, hh]
      have h3 : ∑ q : P, ∑ i, (θ q.val : ℂ) * (c i * f (x * s q * r i)) = b * g x := by
        show _ = b * ∑ q : P, (θ q.val : ℂ) * f (x * s q)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum, hc, mul_left_comm]
      rw [h3]
      ring
    · intro A _ μ u hu hint hz x
      have h1 : (fun a => h (u a * x)) = fun a => (χ (β x) : ℂ) *
          ∑ q : P, (θ q.val : ℂ) * f (u a * (x * s q)) := by
        funext a
        rw [hh, map_mul, hu, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun q _ => by rw [mul_assoc]
      rw [h1, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _
        fun q _ => (hint (x * s q)).const_mul _]
      rw [Finset.sum_eq_zero fun q _ => by rw [MeasureTheory.integral_const_mul, hz, mul_zero],
        mul_zero]
