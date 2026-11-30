import New.Colmez.UnitSquareClasses
import New.Colmez.ThetaContinuous

/-!
# The theta series summed over `u ∈ μ² \ K^×`

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.1: `θ(g, Φ)_K = ∑_{u ∈ μ² \ K^×} θ(g, u, Φ)`
(`AdelicWeilDatum.classTheta`, with representatives `Quotient.out`). For a pure tensor
`Φ = ⊗ φ_v` that is standard outside a finite set `S` of finite places, whose factors at `S` have
bounded support in `u` (the slices `φ_w(·, u)` vanish unless `|u|_w` is in a finite set), and a
subgroup `μ` of finite index of the units:

* `theta_eq_zero_of_slice`: `θ(g, u, Φ) = 0` if a slice `φ_w(·, u / det g_w)` vanishes;
* `exists_finset_classes_theta`: near `g₀` only the classes `u` in ONE finite set contribute;
* **`summable_classTheta_ptVec`**: the sum over `u` converges (it is a finite sum);
* **`continuous_classTheta_ptVec`**: `g ↦ θ(g, Φ)_K` is continuous on `GL₂(𝔸_K)`;
* **`classTheta_ratGL_mul`**: `θ(γ g, Φ)_K = θ(g, Φ)_K` for `γ ∈ GL₂(K)`, if `Φ` is fixed by the
  central elements `α · 1`, `α ∈ μ`.

Consumer: the outer and inner theta series of a pseudo-theta series
(`KeyLemmaPseudoTheta.lean`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function Topology

/-- `r(g) Φ (x, u) = 0` if the slice of `Φ` at `u / det g` vanishes. -/
lemma WeilDatum.simRepGL_apply_eq_zero {K : Type*} [Field K] [NumberField K] {w : FinPlace K}
    {n : Type*} [Fintype n] (D : WeilDatum K w n) (g : GL (Fin 2) (LocField w))
    (Φ : simSpace K w n) (x : n → LocField w) {u : (LocField w)ˣ}
    (h : simSlice Φ ((GeneralLinearGroup.det g)⁻¹ * u) = 0) :
    (D.simRepGL g Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (x, u) = 0 := by
  rw [WeilDatum.simRepGL_apply]
  change ((D.scale u).weilRep (gl2ToSL g)
    (simSlice (D.RD (GeneralLinearGroup.det g) Φ) u) : (n → LocField w) → ℂ) x = 0
  rw [WeilDatum.slice_RD, h, smul_zero, map_zero]
  rfl

namespace AdelicWeilDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n : Type}
  [Fintype n] (𝒟 : AdelicWeilDatum K n) {s : n → Kˣ}

/-- `θ(g, u, Φ) = 0` for a pure tensor `Φ = ⊗ φ_v` if at some finite place `w` the slice of `φ_w`
at `u / det g_w` vanishes. -/
theorem theta_eq_zero_of_slice (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ)
    {φ : ∀ v, 𝒟.space v} (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v) (w : FinPlace K)
    (h : simSlice (φ (.inl w))
      ((GeneralLinearGroup.det (evalFiniteGL K w g))⁻¹ * locUnit w u) = 0) :
    𝒟.theta g u (ptVec hφ) = 0 := by
  unfold theta
  rw [weilRep_ptVec]
  have h0 : ∀ x : n → K, (ptVec (eventually_rep (placeProj K) 𝒟.locRep 𝒟.finite_moved g hφ) :
      (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) = 0 := fun x ↦ by
    change pureTensor (fun v ↦ ((𝒟.locRep v (placeProj K v g) (φ v) : 𝒟.space v) :
      placeVar K n v → ℂ)) (ratPoint x u) = 0
    rw [pureTensor_eq_mul_rest _ (.inl w)]
    have h1 : ((𝒟.locRep (.inl w) (placeProj K (.inl w) g) (φ (.inl w)) : 𝒟.space (.inl w)) :
        placeVar K n (.inl w) → ℂ) (ratPoint x u (.inl w)) = 0 :=
      (𝒟.fin w).simRepGL_apply_eq_zero (evalFiniteGL K w g) (φ (.inl w)) _ h
    rw [h1, zero_mul]
  simp only [h0, tsum_zero]

variable (μ : Subgroup (𝓞 K)ˣ)

/-- **Near `g₀` only finitely many classes of `u` contribute to the theta series**: there is a
finite set `F` of classes modulo `μ²` such that `θ(g, u, Φ) = 0` for the representative `u` of
every class outside `F` and every `g` with `det (g₀⁻¹ g)` a unit at all finite places. -/
theorem exists_finset_classes_theta [μ.FiniteIndex] (S : Finset (FinPlace K))
    {φ : ∀ v, 𝒟.space v} (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v)
    (hstd : ∀ w, w ∉ S → φ (.inl w) = stdSim K w n)
    (husupp : ∀ w ∈ S, ∃ T : Set (WithZero (Multiplicative ℤ)), T.Finite ∧
      ∀ u' : (LocField w)ˣ, simSlice (φ (.inl w)) u' ≠ 0 → Valued.v (u' : LocField w) ∈ T)
    (g₀ : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    ∃ F : Finset (Kˣ ⧸ unitSquares K μ), ∀ g : GL (Fin 2) (AdeleRing (𝓞 K) K),
      (∀ w : FinPlace K, Valued.v
        ((GeneralLinearGroup.det (evalFiniteGL K w (g₀⁻¹ * g)) : (LocField w)ˣ) : LocField w) = 1) →
      ∀ q, q ∉ F → 𝒟.theta g q.out (ptVec hφ) = 0 := by
  classical
  choose! T hTfin hT using husupp
  set a : FinPlace K → WithZero (Multiplicative ℤ) := fun w ↦ Valued.v
    ((GeneralLinearGroup.det (evalFiniteGL K w g₀) : (LocField w)ˣ) : LocField w) with ha
  have ha0 : ∀ w, a w ≠ 0 := fun w h0 ↦ Units.ne_zero _ ((map_eq_zero _).1 h0)
  set T' : FinPlace K → Set (WithZero (Multiplicative ℤ)) := fun w ↦
    if w ∈ S then (fun t ↦ a w * t) '' T w else {a w} with hT'
  have hT'fin : ∀ w, (T' w).Finite := by
    intro w
    by_cases hw : w ∈ S
    · rw [hT']
      simp only [hw, ↓reduceIte]
      exact (hTfin w hw).image _
    · rw [hT']
      simp only [hw, ↓reduceIte]
      exact Set.finite_singleton _
  have hT'1 : {w | ¬ T' w ⊆ {1}}.Finite := by
    refine ((S.finite_toSet).union (finite_not_integralGL K g₀)).subset fun w hw ↦ ?_
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have hwS : w ∉ S := hcon.1
    have hint : IsIntegralAt K w g₀ := not_not.1 hcon.2
    refine hw ?_
    rw [hT']
    simp only [hwS, ↓reduceIte]
    rw [ha]
    simp only [hint.2]
    exact subset_rfl
  have hF := finite_classes_of_valued_mem K μ T' hT'fin hT'1
  refine ⟨hF.toFinset, fun g hg q hq ↦ ?_⟩
  have hnot : ¬ ∀ w : FinPlace K, Valued.v (algebraMap K (LocField w) ((q.out : Kˣ) : K)) ∈ T' w :=
    fun hall ↦ hq (by
      rw [Set.Finite.mem_toFinset]
      exact ⟨q.out, QuotientGroup.out_eq' q, hall⟩)
  rw [not_forall] at hnot
  obtain ⟨w, hw⟩ := hnot
  refine 𝒟.theta_eq_zero_of_slice g q.out hφ w ?_
  have hdet : Valued.v
      ((GeneralLinearGroup.det (evalFiniteGL K w g) : (LocField w)ˣ) : LocField w) = a w := by
    have hgw : evalFiniteGL K w g = evalFiniteGL K w g₀ * evalFiniteGL K w (g₀⁻¹ * g) := by
      rw [← map_mul, mul_inv_cancel_left]
    rw [hgw, map_mul, Units.val_mul, map_mul, hg w, mul_one]
  have hval : Valued.v ((((GeneralLinearGroup.det (evalFiniteGL K w g))⁻¹ * locUnit w q.out :
      (LocField w)ˣ)) : LocField w) =
      (a w)⁻¹ * Valued.v (algebraMap K (LocField w) ((q.out : Kˣ) : K)) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hdet]
    rfl
  by_cases hwS : w ∈ S
  · by_contra hne
    have h1 := hT w hwS _ hne
    rw [hval] at h1
    refine hw ?_
    rw [hT']
    simp only [hwS, ↓reduceIte]
    exact ⟨_, h1, mul_inv_cancel_left₀ (ha0 w) _⟩
  · rw [hstd w hwS]
    refine simSlice_stdSim_of_not_unit fun h1 ↦ hw ?_
    rw [hval] at h1
    rw [hT']
    simp only [hwS, ↓reduceIte]
    rw [Set.mem_singleton_iff]
    calc Valued.v (algebraMap K (LocField w) ((q.out : Kˣ) : K))
        = a w * ((a w)⁻¹ * Valued.v (algebraMap K (LocField w) ((q.out : Kˣ) : K))) :=
          (mul_inv_cancel_left₀ (ha0 w) _).symm
      _ = a w := by rw [h1, mul_one]

/-- **The theta series summed over `u ∈ μ² \ K^×`** (Yuan–Zhang §6.1). -/
def classTheta (Φ : 𝒟.schwartz) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℂ :=
  ∑' q : Kˣ ⧸ unitSquares K μ, 𝒟.theta g q.out Φ

omit [NumberField.IsTotallyReal K] in
lemma det_inv_mul_self_valued (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (w : FinPlace K) :
    Valued.v ((GeneralLinearGroup.det (evalFiniteGL K w (g⁻¹ * g)) : (LocField w)ˣ) :
      LocField w) = 1 := by
  rw [inv_mul_cancel, map_one, map_one, Units.val_one, map_one]

/-- **The sum over `u ∈ μ² \ K^×` converges**: it has finitely many nonzero terms. -/
theorem summable_classTheta_ptVec [μ.FiniteIndex] (S : Finset (FinPlace K))
    {φ : ∀ v, 𝒟.space v} (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v)
    (hstd : ∀ w, w ∉ S → φ (.inl w) = stdSim K w n)
    (husupp : ∀ w ∈ S, ∃ T : Set (WithZero (Multiplicative ℤ)), T.Finite ∧
      ∀ u' : (LocField w)ˣ, simSlice (φ (.inl w)) u' ≠ 0 → Valued.v (u' : LocField w) ∈ T)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    Summable fun q : Kˣ ⧸ unitSquares K μ ↦ 𝒟.theta g q.out (ptVec hφ) := by
  obtain ⟨F, hF⟩ := 𝒟.exists_finset_classes_theta μ S hφ hstd husupp g
  exact summable_of_ne_finset_zero (s := F) fun q hq ↦
    hF g (det_inv_mul_self_valued g) q hq

/-- **The theta series `θ(g, Φ)_K` is continuous on `GL₂(𝔸_K)`**. -/
theorem continuous_classTheta_ptVec [μ.FiniteIndex] (hrat : 𝒟.IsRational s)
    (S : Finset (FinPlace K)) {φ : ∀ v, 𝒟.space v} (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v)
    (hstd : ∀ w, w ∉ S → φ (.inl w) = stdSim K w n)
    (hur : ∀ w, w ∉ S → (𝒟.fin w).IsUnramified)
    (hsm : ∀ w ∈ S, ∃ U : Set (GL (Fin 2) (LocField w)), U ∈ 𝓝 1 ∧
      ∀ κ ∈ U, (𝒟.fin w).simRepGL κ (φ (.inl w)) = φ (.inl w))
    (hreal : ∀ v, φ (.inr v) = (𝒟.real v).stdSim)
    (husupp : ∀ w ∈ S, ∃ T : Set (WithZero (Multiplicative ℤ)), T.Finite ∧
      ∀ u' : (LocField w)ˣ, simSlice (φ (.inl w)) u' ≠ 0 → Valued.v (u' : LocField w) ∈ T) :
    Continuous (𝒟.classTheta μ (ptVec hφ)) := by
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  obtain ⟨F, hF⟩ := 𝒟.exists_finset_classes_theta μ S hφ hstd husupp g₀
  have hN : ∀ᶠ g in 𝓝 g₀, ∀ w, w ∉ (∅ : Finset (FinPlace K)) → IsIntegralAt K w (g₀⁻¹ * g) := by
    have hc : ContinuousAt (fun g : GL (Fin 2) (AdeleRing (𝓞 K) K) ↦ g₀⁻¹ * g) g₀ :=
      (continuous_const.mul continuous_id).continuousAt
    have h1 := integralGL_mem_nhds K ∅ (fun _ ↦ Set.univ) (fun w hw ↦ absurd hw (by simp))
    rw [← inv_mul_cancel g₀] at h1
    filter_upwards [hc.preimage_mem_nhds h1] with g hg
    exact hg.2
  have hcont : Continuous fun g : GL (Fin 2) (AdeleRing (𝓞 K) K) ↦
      ∑ q ∈ F, 𝒟.theta g q.out (ptVec hφ) :=
    continuous_finsetSum _ fun q _ ↦
      𝒟.continuous_theta_ptVec hrat S hφ hstd hur hsm hreal q.out
  refine hcont.continuousAt.congr ?_
  filter_upwards [hN] with g hg
  exact (tsum_eq_sum fun q hq ↦ hF g (fun w ↦ (hg w (by simp)).2) q hq).symm

variable [Algebra K Ω] {m : ℕ} {δ : Kˣ}

/-- The partial theta series depends on `u` only modulo `μ²`, if `Φ` is fixed by the central
elements `α · 1`, `α ∈ μ`. -/
theorem theta_congr_class (hrat : 𝒟.IsRational s) (hdisc : 𝒟.HasDisc m δ) (Φ : 𝒟.schwartz)
    (hμ : ∀ e ∈ μ, 𝒟.weilRep
      (ratGL K (gl2Z (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))) Φ = Φ)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) {u u' : Kˣ}
    (h : (QuotientGroup.mk u : Kˣ ⧸ unitSquares K μ) = QuotientGroup.mk u') :
    𝒟.theta g u Φ = 𝒟.theta g u' Φ := by
  rw [QuotientGroup.eq] at h
  obtain ⟨_, ⟨e, he, rfl⟩, hsq⟩ := h
  have hu' : u' = Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e *
      Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e * u := by
    have h2 : (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) ^ 2 = u⁻¹ * u' := hsq
    rw [← pow_two, h2, mul_comm]
    exact (mul_inv_cancel_left u u').symm
  rw [hu', theta_sq_mul hrat hdisc _ g u Φ (hμ e he)]

/-- **`θ(γ g, Φ)_K = θ(g, Φ)_K` for `γ ∈ GL₂(K)`**, if `Φ` is fixed by the central elements
`α · 1`, `α ∈ μ`. -/
theorem classTheta_ratGL_mul (hrat : 𝒟.IsRational s) (hdisc : 𝒟.HasDisc m δ) (Φ : 𝒟.schwartz)
    (hμ : ∀ e ∈ μ, 𝒟.weilRep
      (ratGL K (gl2Z (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))) Φ = Φ)
    (γ : GL (Fin 2) K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    𝒟.classTheta μ Φ (ratGL K γ * g) = 𝒟.classTheta μ Φ g := by
  unfold classTheta
  have h1 : ∀ q : Kˣ ⧸ unitSquares K μ, 𝒟.theta (ratGL K γ * g) q.out Φ =
      𝒟.theta g ((Equiv.mulLeft (QuotientGroup.mk (GeneralLinearGroup.det γ)⁻¹ :
        Kˣ ⧸ unitSquares K μ)) q).out Φ := by
    intro q
    rw [theta_ratGL_mul hrat hdisc]
    refine 𝒟.theta_congr_class μ hrat hdisc Φ hμ g ?_
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rfl
  rw [tsum_congr h1]
  exact (Equiv.mulLeft (QuotientGroup.mk (GeneralLinearGroup.det γ)⁻¹ :
    Kˣ ⧸ unitSquares K μ)).tsum_eq fun q ↦ 𝒟.theta g q.out Φ

end AdelicWeilDatum

end ERH.Colmez
