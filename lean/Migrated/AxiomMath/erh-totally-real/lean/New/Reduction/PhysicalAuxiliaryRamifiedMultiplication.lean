import New.Reduction.PhysicalGoodPrimeCartier

/-! # CM multiplication of the signed frame at the auxiliary prime -/

noncomputable section

open New New.Space New.Variety New.MarkedFrame New.Arakelov NumberField MvPowerSeries
  CategoryTheory AlgebraicGeometry ERH.ThetaModel ERH.VacuumDescent
  ERH.VacuumDescent.CubicalFibreModel
open Filter New.Raynaud ERH.CMDieudonne
open scoped Classical MonoidalCategory Topology MvPowerSeries.WithPiTopology

namespace ERH.JointStageRealization

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

section Logarithms

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

omit [Fintype I] in
private lemma exp_zero_series : expSubst (0 : MvPowerSeries I ℂ_[p]) = 1 := by
  rw [expSubst, PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one, map_one]

/-- Centered logarithms whose exponentials are integral after pullback to the given disk. -/
private def chartLogs (Z : I → MvPowerSeries I ℂ_[p]) (z₀ : ∀ i, constantCoeff (Z i) = 0) :
    AddSubgroup (MvPowerSeries I ℂ_[p]) where
  carrier := {f | constantCoeff f = 0 ∧ (expSubst f).subst Z ∈ seriesToCp.range}
  zero_mem' := by
    refine ⟨map_zero _, ?_⟩
    rw [exp_zero_series, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero z₀), map_one]
    exact one_mem _
  add_mem' := by
    rintro f g ⟨f₀,hf⟩ ⟨g₀,hg⟩
    refine ⟨by simp [f₀,g₀], ?_⟩
    rw [expSubst_add f f₀ g₀, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero z₀), map_mul]
    simpa only [coe_substAlgHom] using mul_mem hf hg
  neg_mem' := by
    rintro f ⟨f₀,G,eq⟩
    have hs := hasSubst_of_constantCoeff_zero z₀
    have g₁ : constantCoeff G = 1 := by
      apply Subtype.ext
      change constantCoeff (seriesToCp G) = 1
      rw [eq, subst_expSubst f₀ hs, expSubst,
        constantCoeff_subst_of_constantCoeff_eq_zero _ (constantCoeff_subst_eq_zero hs z₀ f₀)]
      simp
    refine ⟨by simp [f₀], G.invOfUnit 1, ?_⟩
    have hprod : (expSubst (-f)).subst Z * seriesToCp G = 1 := by
      rw [eq, ← coe_substAlgHom hs, ← map_mul, ← expSubst_add (-f) (by simp [f₀]) f₀,
        neg_add_cancel, exp_zero_series, map_one]
    have h := congrArg (· * seriesToCp (G.invOfUnit 1)) hprod
    simpa only [mul_assoc, ← map_mul, mul_invOfUnit G 1 g₁, map_one, mul_one, one_mul] using h.symm

private theorem chartLogs_half {Z : I → MvPowerSeries I ℂ_[p]}
    (z₀ : ∀ i, constantCoeff (Z i) = 0) (hp : p.Coprime 2)
    {f : MvPowerSeries I ℂ_[p]} (f₀ : constantCoeff f = 0)
    (h : (2 : ℂ_[p]) • f ∈ chartLogs Z z₀) : f ∈ chartLogs Z z₀ := by
  have hs := hasSubst_of_constantCoeff_zero z₀
  refine ⟨f₀, ?_⟩
  rw [subst_expSubst f₀ hs]
  apply expSubst_mem_range_of_pow hp (constantCoeff_subst_eq_zero hs z₀ f₀)
  have h2 : (2 : ℂ_[p]) • f = f + f := by rw [← one_add_one_eq_two, add_smul, one_smul]
  obtain ⟨_,h⟩ := h
  rw [h2, expSubst_add f f₀ f₀, ← coe_substAlgHom hs, map_mul, coe_substAlgHom hs,
    subst_expSubst f₀ hs, ← sq] at h
  exact h

omit [Fintype I] in
/-- The degree bound on powers of a centered series makes the exponential continuous in all
centered coefficients. This also applies after a fixed centered change of parameters. -/
private theorem continuous_exp_centered {X : Type*} [TopologicalSpace X]
    (f : X → MvPowerSeries I ℂ_[p]) (hf : Continuous f) (h₀ : ∀ x, constantCoeff (f x) = 0) :
    Continuous (fun x ↦ expSubst (f x)) := by
  apply continuous_pi
  intro d
  change Continuous fun x ↦ coeff d (expSubst (f x))
  have eq (x) : coeff d (expSubst (f x)) = ∑ n ∈ Finset.range (d.degree + 1),
      PowerSeries.coeff n (PowerSeries.exp ℂ_[p]) * coeff d (f x ^ n) := by
    rw [expSubst, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (h₀ x))]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (d.degree + 1)) (by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra! hge
      apply hn
      dsimp only
      have ord := MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero n (h₀ x)
      rw [coeff_of_lt_order (lt_of_lt_of_le (show (d.degree : ℕ∞) < (n : ℕ∞) by exact_mod_cast (show d.degree < n by omega)) ord), smul_zero])]
    rfl
  simp_rw [eq]
  exact continuous_finsetSum _ fun n _ ↦ continuous_const.mul
    ((WithPiTopology.continuous_coeff _ _).comp (hf.pow n))

private theorem chartLogs_of_nat_limit {Z : I → MvPowerSeries I ℂ_[p]}
    (z₀ : ∀ i, constantCoeff (Z i) = 0) {L : MvPowerSeries I ℂ_[p]} (hL : constantCoeff L = 0)
    (hNat : ∀ n : ℕ, rescale (fun _ ↦ (n : ℂ_[p])) L - (n : ℂ_[p]) ^ 2 • L ∈ chartLogs Z z₀)
    {q : ℂ_[p]} (hq : q ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[p]))) :
    rescale (fun _ ↦ q) L - q ^ 2 • L ∈ chartLogs Z z₀ := by
  let F (q : ℂ_[p]) := rescale (fun _ ↦ q) L - q ^ 2 • L
  have h₀ (q) : constantCoeff (F q) = 0 := by simp [F,constantCoeff_rescale_mv,hL]
  have hc : Continuous F := by
    apply continuous_pi
    intro d
    change Continuous fun q ↦ coeff d (F q)
    simp only [F, map_sub, coeff_smul, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    fun_prop
  have he := (New.continuous_subst_of_constantCoeff_eq_zero z₀).comp (continuous_exp_centered F hc h₀)
  refine ⟨h₀ q, mem_range_seriesToCp_iff.2 fun d ↦ ?_⟩
  apply closure_minimal (t := {q : ℂ_[p] | ‖coeff d ((expSubst (F q)).subst Z)‖ ≤ 1}) ?_
    (isClosed_le (((WithPiTopology.continuous_coeff _ _).comp he).norm) continuous_const) hq
  rintro _ ⟨n,rfl⟩
  exact mem_range_seriesToCp_iff.1 (hNat n).2 d

end Logarithms

/-- The characteristic function of the ramified rows is a limit of actual integral CM actions. -/
private theorem exists_ramified_projectors (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    ∃ b : ℕ → 𝓞 (P.E s), ∀ j : P.Φ s, Tendsto (fun n ↦ ιₚ (Φ j (b n : P.E s))) atTop
      (𝓝 (if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 1 else 0)) := by
  let W := (finPlacesAbove (P.E s) P.d).filter fun w ↦ AuxPrimeDieudonne.rEInt P s ∈ w.asIdeal
  choose b hb using fun w : FinPlace (P.E s) ↦
    exists_placeIdempotent_seq_tendsto (E := P.E s) (p := P.d) w
  refine ⟨fun n ↦ ∑ w ∈ W, b w n, fun j ↦ ?_⟩
  let wj := placeOfEmb (ιₚ.comp (Φ j))
  have hw : wj ∈ W ↔ ‖ιₚ (Φ j (P.rE s))‖ < 1 := by
    have above : wj ∈ finPlacesAbove (P.E s) P.d :=
      (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)
    simp only [W, Finset.mem_filter, above, true_and]
    exact AuxPrimeDieudonne.rEInt_mem_placeOfEmb_iff P s _
  have lim := tendsto_finsetSum W fun w _ ↦ hb w (Φ j)
  convert lim using 1
  · ext n
    simp
  · congr 1
    change (if ‖ιₚ (Φ j (P.rE s))‖ < 1 then (1 : ℂ_[P.d]) else 0) =
      ∑ w ∈ W, if wj = w then 1 else 0
    simp [← hw]

private theorem restrict_cm_limit (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {T Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]}
    (t₀ : ∀ j, constantCoeff (T j) = 0) (z₀ : ∀ j, constantCoeff (Z j) = 0)
    (tz : ∀ j, (T j).subst Z = MvPowerSeries.X j) (zt : ∀ j, (Z j).subst T = MvPowerSeries.X j)
    (cm : ∀ (a : 𝓞 (P.E s)) j, ∃ H : MvPowerSeries (P.Φ s) (valRingCp P.d),
      rescale (fun l ↦ ιₚ (Φ l (a : P.E s))) (T j) = (seriesToCp H).subst T)
    (c₀ : P.Φ s → ℂ_[P.d]) (b : ℕ → 𝓞 (P.E s))
    (hb : ∀ j : P.Φ s, Tendsto (fun n ↦ ιₚ (Φ j (b n : P.E s))) atTop (𝓝 (c₀ j)))
    {F : MvPowerSeries (P.Φ s) ℂ_[P.d]} (hF : F.subst Z ∈ seriesToCp.range) :
    (rescale c₀ F).subst Z ∈ seriesToCp.range := by
  apply subst_rescale_mem_seriesToCp_of_tendsto F Z z₀ _ _ hb
  intro n
  let c (j : P.Φ s) := ιₚ (Φ j (b n : P.E s))
  choose H hH using cm (b n)
  have hs := hasSubst_of_constantCoeff_zero t₀
  have hz := hasSubst_of_constantCoeff_zero z₀
  have hZt : (fun j ↦ (Z j).subst T) = MvPowerSeries.X := funext zt
  have hTz : (fun j ↦ (T j).subst Z) = MvPowerSeries.X := funext tz
  have eval (j) : (rescale c (T j)).subst Z = seriesToCp (H j) := by
    rw [show rescale c (T j) = _ from hH j, subst_comp_subst_apply hs hz, hTz, MvPowerSeries.subst_self, id_eq]
  have h₀ (j) : constantCoeff (H j) = 0 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp (H j)) = 0
    rw [← eval]
    exact constantCoeff_subst_eq_zero hz z₀ ((constantCoeff_rescale_mv _ _).trans (t₀ j))
  obtain ⟨G,hG⟩ := hF
  have rep : F = (seriesToCp G).subst T := by
    rw [hG, subst_comp_subst_apply hz hs, hZt, MvPowerSeries.subst_self, id_eq]
  refine ⟨G.subst H, ?_⟩
  change seriesToCp (G.subst H) = (rescale c F).subst Z
  rw [rep, Tate.RescaleSubst.rescale_subst c hs,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (fun j ↦ (constantCoeff_rescale_mv _ _).trans (t₀ j))) hz,
    show (fun j ↦ (rescale c (T j)).subst Z) = (fun j ↦ seriesToCp (H j)) from funext eval,
    seriesToCp, map_subst (hasSubst_of_constantCoeff_zero h₀)]

/-- An integral comparison remains integral after restricting its Lie coordinates to the
ramified rows, even when the original étale parameters mix the rows. -/
theorem restrict_ramified_comparison (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {T Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]}
    (t₀ : ∀ j, constantCoeff (T j) = 0) (z₀ : ∀ j, constantCoeff (Z j) = 0)
    (tz : ∀ j, (T j).subst Z = MvPowerSeries.X j) (zt : ∀ j, (Z j).subst T = MvPowerSeries.X j)
    (cm : ∀ (a : 𝓞 (P.E s)) j, ∃ H : MvPowerSeries (P.Φ s) (valRingCp P.d),
      rescale (fun l ↦ ιₚ (Φ l (a : P.E s))) (T j) = (seriesToCp H).subst T)
    {F : MvPowerSeries (P.Φ s) ℂ_[P.d]} (hF : F.subst Z ∈ seriesToCp.range) :
    ((rescale (fun j ↦ if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 1 else 0) F).subst Z) ∈ seriesToCp.range := by
  obtain ⟨b, hb⟩ := exists_ramified_projectors P s
  exact restrict_cm_limit P s t₀ z₀ tz zt cm _ b hb hF

/-- The cube and symmetric doubling comparisons for the unit representing the specified
section on this chart. The equality fixes its scale as well as its line. -/
def HasIntegralSignedFrame {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (Z : I → MvPowerSeries I ℂ_[p]) (F : MvPowerSeries I ℂ_[p]) : Prop :=
  ∃ (z₀ : ∀ i, constantCoeff (Z i) = 0) (u : (MvPowerSeries I ℂ_[p])ˣ),
    u.val = F ∧ CubicalMultiplication.HasIntegralCube Z z₀ u ∧
      CubicalMultiplication.HasIntegralDoubling Z z₀ u ∧
      (CubicalMultiplication.scalarFrame Z z₀ u (-1) / CubicalMultiplication.multipleFrame Z z₀ u 1).val ∈
        seriesToCp.range

private theorem doubling_of_physical_log {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    {Z : I → MvPowerSeries I ℂ_[p]} (z₀ : ∀ i, constantCoeff (Z i) = 0)
    (u : (MvPowerSeries I ℂ_[p])ˣ) (one : constantCoeff u.val = 1) (hp : p.Coprime 2)
    (law : (expSubst ((2 : ℂ_[p]) •
      (rescale (fun _ ↦ (2 : ℂ_[p])) (mvLogOf u.val) - (4 : ℂ_[p]) • mvLogOf u.val))).subst Z ∈
        seriesToCp.range) : CubicalMultiplication.HasIntegralDoubling Z z₀ u := by
  let L := mvLogOf u.val
  let D := rescale (fun _ : I ↦ (2 : ℂ_[p])) L - (4 : ℂ_[p]) • L
  have l₀ : constantCoeff L = 0 := constantCoeff_mvLogOf one
  have d₀ : constantCoeff D = 0 := by simp [D, constantCoeff_rescale_mv, l₀]
  obtain ⟨_, Q, repr⟩ := chartLogs_half z₀ hp d₀ ⟨by simp [d₀], law⟩
  have hs := hasSubst_of_constantCoeff_zero z₀
  have q₀ : constantCoeff Q = 1 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp Q) = 1
    rw [repr, Cubical.constantCoeff_subst_of_zero z₀, expSubst,
      constantCoeff_subst_of_constantCoeff_eq_zero _ d₀]
    simp
  let q := (isUnit_iff_constantCoeff.mpr (q₀ ▸ isUnit_one)).unit
  have hq : q.val = Q := IsUnit.unit_spec _
  have e₄ : expSubst ((4 : ℂ_[p]) • L) = u.val ^ 4 := by
    simpa only [← Nat.cast_smul_eq_nsmul ℂ_[p], Nat.cast_ofNat, expSubst_mvLogOf one, L] using
      New.expSubst_nsmul l₀ 4
  have product : expSubst D * u.val ^ 4 = rescale (fun _ ↦ (2 : ℂ_[p])) u.val := by
    rw [← e₄, ← expSubst_add D d₀ (by simp [l₀]), sub_add_cancel,
      ← rescale_expSubst _ l₀, expSubst_mvLogOf one]
  refine ⟨q, ?_⟩
  rw [eq_comm, div_eq_iff_eq_mul, eq_comm]
  apply Units.ext
  change seriesToCp q.val * (CubicalMultiplication.multipleFrame Z z₀ u 1).val ^ 4 =
    (CubicalMultiplication.multipleFrame Z z₀ u 2).val
  rw [hq, repr, CubicalMultiplication.multipleFrame_val, CubicalMultiplication.multipleFrame_val]
  simp only [one_smul]
  rw [← subst_pow hs, ← subst_mul hs, product, subst_rescale_eq _ hs]
  simp only [← Nat.cast_smul_eq_nsmul ℂ_[p], Nat.cast_ofNat]

open CubicalMultiplication in
private theorem symmetry_of_physical_log {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    {Z : I → MvPowerSeries I ℂ_[p]} (z₀ : ∀ i, constantCoeff (Z i) = 0)
    (u : (MvPowerSeries I ℂ_[p])ˣ) (one : constantCoeff u.val = 1)
    (law : (expSubst (mvLogOf u.val - rescale (fun _ ↦ (-1 : ℂ_[p])) (mvLogOf u.val))).subst Z ∈
      seriesToCp.range) : (scalarFrame Z z₀ u (-1) / multipleFrame Z z₀ u 1).val ∈ seriesToCp.range := by
  let L := mvLogOf u.val
  let N := rescale (fun _ : I ↦ (-1 : ℂ_[p])) L
  have l₀ : constantCoeff L = 0 := constantCoeff_mvLogOf one
  have n₀ : constantCoeff N = 0 := (constantCoeff_rescale_mv _ _).trans l₀
  have h : L - N ∈ chartLogs Z z₀ := ⟨by simp [l₀, n₀], law⟩
  have neg : N - L ∈ chartLogs Z z₀ := by simpa only [neg_sub] using (chartLogs Z z₀).neg_mem h
  obtain ⟨_, q, repr⟩ := neg
  have expL : expSubst L = u.val := expSubst_mvLogOf one
  have product : expSubst (N - L) * u.val = rescale (fun _ ↦ (-1 : ℂ_[p])) u.val := by
    rw [← expL, ← expSubst_add (N - L) (by simp [l₀, n₀]) l₀, sub_add_cancel, rescale_expSubst _ l₀]
  have hs := hasSubst_of_constantCoeff_zero z₀
  refine ⟨q, ?_⟩
  apply (multipleFrame Z z₀ u 1).isUnit.mul_right_inj.mp
  change (multipleFrame Z z₀ u 1).val * seriesToCp q =
    (multipleFrame Z z₀ u 1 * (scalarFrame Z z₀ u (-1) / multipleFrame Z z₀ u 1)).val
  rw [mul_div_cancel, scalarFrame_val, multipleFrame_val]
  simp only [one_smul]
  rw [repr, ← subst_mul hs, mul_comm u.val, product, subst_rescale_eq _ hs]

/-- Pull both comparisons back along a centered integral substitution of the logarithm.
The pulled-back doubling quotient is the image of the original integral unit. -/
theorem HasIntegralSignedFrame.subst {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    {Z : I → MvPowerSeries I ℂ_[p]} {F : MvPowerSeries I ℂ_[p]}
    (frame : HasIntegralSignedFrame Z F) (ψ : I → MvPowerSeries I (valRingCp p))
    (ψ₀ : ∀ i, constantCoeff (ψ i) = 0) :
    HasIntegralSignedFrame (fun i ↦ (Z i).subst (fun j ↦ seriesToCp (ψ j))) F := by
  obtain ⟨z₀, u, hu, cube, doubling, symmetry⟩ := frame
  let Ψ (i) := seriesToCp (ψ i)
  let Z' (i) := (Z i).subst Ψ
  have hs := hasSubst_of_constantCoeff_zero ψ₀
  have hΨ : HasSubst Ψ := hs.map _
  have z'₀ (i) : constantCoeff (Z' i) = 0 :=
    constantCoeff_subst_eq_zero hΨ (fun j ↦ congrArg Subtype.val (ψ₀ j)) (z₀ i)
  let pull := Units.map (substAlgHom (R := ℂ_[p]) hΨ).toMonoidHom
  have mult (n : ℕ) : pull (CubicalMultiplication.multipleFrame Z z₀ u n) =
      CubicalMultiplication.multipleFrame Z' z'₀ u n := by
    apply Units.ext
    change substAlgHom hΨ (CubicalMultiplication.multipleFrame Z z₀ u n).val = _
    rw [substAlgHom_apply, CubicalMultiplication.multipleFrame_val, CubicalMultiplication.multipleFrame_val,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (fun i ↦ by simp [z₀])) hΨ]
    congr 1
    funext i
    simpa only [substAlgHom_apply, Z'] using map_nsmul (substAlgHom hΨ) n (Z i)
  have scalar (c : ℂ_[p]) : pull (CubicalMultiplication.scalarFrame Z z₀ u c) =
      CubicalMultiplication.scalarFrame Z' z'₀ u c := by
    apply Units.ext
    change substAlgHom hΨ (CubicalMultiplication.scalarFrame Z z₀ u c).val = _
    rw [substAlgHom_apply, CubicalMultiplication.scalarFrame_val, CubicalMultiplication.scalarFrame_val,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun i ↦ by simp [smul_eq_C_mul, z₀]) hΨ]
    exact congrArg u.val.subst (funext fun i ↦ subst_smul hΨ c (Z i))
  refine ⟨z'₀, u, hu, hasIntegralCube_of_integralEquiv Z Z' z₀ z'₀ ψ ψ₀ (fun _ ↦ rfl) u cube, ?_, ?_⟩
  · obtain ⟨D, hD⟩ := doubling
    refine ⟨Units.map (substAlgHom hs).toMonoidHom D, ?_⟩
    have commute : Units.map seriesToCp.toMonoidHom (Units.map (substAlgHom hs).toMonoidHom D) =
        pull (Units.map seriesToCp.toMonoidHom D) := by
      apply Units.ext
      change seriesToCp (substAlgHom hs D.val) = substAlgHom hΨ (seriesToCp D.val)
      simp only [substAlgHom_apply, seriesToCp, map_subst hs, Ψ]
    rw [commute, hD, map_div, map_pow, mult, mult]
  · obtain ⟨S, repr⟩ := symmetry
    refine ⟨S.subst ψ, ?_⟩
    have eqn : pull (CubicalMultiplication.scalarFrame Z z₀ u (-1) / CubicalMultiplication.multipleFrame Z z₀ u 1) =
        CubicalMultiplication.scalarFrame Z' z'₀ u (-1) / CubicalMultiplication.multipleFrame Z' z'₀ u 1 := by
      rw [map_div, scalar, mult]
    rw [← eqn]
    change seriesToCp (S.subst ψ) = substAlgHom hΨ
      (CubicalMultiplication.scalarFrame Z z₀ u (-1) / CubicalMultiplication.multipleFrame Z z₀ u 1).val
    rw [substAlgHom_apply, ← repr]
    exact map_subst hs S

/-- In the strict coordinates of the signed section, the corrected pullback by an integral CM
endomorphism is an integral unit. The correction uses its actual Rosati norm in the CM field. -/
theorem physicalAuxiliaryCMChart (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let U := R.model.U.map α
    let L := mvLogOf U
    let A (b : 𝓞 (P.E s)) := rescale (fun j ↦ ιₚ (Φ j (b : P.E s))) L
    ∃ (T Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
      (J : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ t : P.Φ s → ℂ_[P.d], (∀ j, ‖t j‖ ≤ ‖(P.exists_splitWildExitScale s P.d j).choose‖) →
        ∀ j, rescale t (T j) ∈ seriesToCp.range) ∧
      (∃ Gp : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d),
        (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T j) = (seriesToCp (Gp j)).subst T) ∧
        let κ := IsLocalRing.ResidueField (valRingCp P.d)
        let res := IsLocalRing.residue (valRingCp P.d)
        FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Gp j).map res)) ∧
        Module.finrank κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Gp j).map res)) ≤
          P.d ^ AuxPrimeDieudonne.auxOrbitHeight P s) ∧
      (CubicalMultiplication.HasIntegralAddition Z ∧ HasIntegralSignedFrame Z U) ∧
      (∀ j, constantCoeff (T j) = 0) ∧ (∀ j, constantCoeff (Z j) = 0) ∧
      (∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) ∧
      (∀ j, (T j).subst Z = MvPowerSeries.X j) ∧ (∀ j, (Z j).subst T = MvPowerSeries.X j) ∧
      (∀ (b : 𝓞 (P.E s)) (j : P.Φ s), ∃ H : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun l ↦ ιₚ (Φ l (b : P.E s))) (T j) = (seriesToCp H).subst T) ∧
      (∀ j, ((R.model.X j).map α).subst Z = seriesToCp (J j)) ∧
      (U.subst Z * seriesToCp ((R.integralVacuumSectionSeries.map
        (ringOfIntegersToValRingCp P.d)).subst J) =
        ((R.model.a • (stdSpace (P.E s) Unit).jetSeriesPi R.model.s_upper
          (stdSpace (P.E s) Unit).vacElem).map ιₚ).subst (fun q ↦ Z q.1)) ∧
      constantCoeff U = 1 ∧
      (∀ b : 𝓞 (P.E s), let δ := b * star b
        (expSubst ((2 : ℂ_[P.d]) • A b - (A (δ + 1) - A δ - L))).subst Z ∈
          seriesToCp.range) ∧
      (∀ n : ℕ, (expSubst ((2 : ℂ_[P.d]) •
        (A (n : 𝓞 (P.E s)) - ((n ^ 2 : ℕ) : ℂ_[P.d]) • L))).subst Z ∈ seriesToCp.range) := by
  intro R α U L A
  let S := R.modelStage
  obtain ⟨V,z,aff,et,land,x,hx,coords,_,i,hi,hU,_⟩ :=
    exists_modelStage_signedChart_of_jointStageRealization (p := P.d) R
  obtain ⟨int, prim⟩ := (ConjugateHostEndpoint.h_eig_modelStage_iff_padic_primitive_X_columns R).mp
    (physical_hasPrimitiveAxes P s) P.d
  let β := New.Parameters.embValRingToValRingCp (p := P.d)
  have bounds (i j : P.Φ s) : ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1 := by
    rw [coords i, coeff_map]
    exact int i j
  have units (j : P.Φ s) : ∃ i : P.Φ s, ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ = 1 := by
    obtain ⟨i,h⟩ := prim j
    exact ⟨i, by rw [coords i, coeff_map]; exact h⟩
  obtain ⟨T,Z,Z₀,J,Jinv,Gp,t₀,t₁,z₀,tz,zt,z₀₀,inv₀,_,j₀,⟨_,inverseReading⟩,_,read,z_eq,addition,endo,pmul,dim,regular⟩ :=
    AuxPrimeDieudonne.exists_aux_formalGroup_of_primitive_etaleChart S R.model.s_upper aff et land x hx bounds units
  have coord (j : P.Φ s) : ((R.model.X j).map α).subst Z = seriesToCp (J j) := by
    rw [← coords j, read j, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero t₀)
      (hasSubst_of_constantCoeff_zero z₀), show (fun l ↦ (T l).subst Z) = MvPowerSeries.X from funext tz,
      MvPowerSeries.subst_self, id_eq]
  have scaled (t : P.Φ s → ℂ_[P.d]) (bound : ∀ j, ‖t j‖ ≤ ‖(P.exists_splitWildExitScale s P.d j).choose‖)
      (j : P.Φ s) : rescale t (T j) ∈ seriesToCp.range := by
    choose A hA using physicalParameters_integral_at_localScales P s P.d t bound
    have zero (l) : constantCoeff (chartParam z β x l) = 0 := by
      rw [read l,Cubical.constantCoeff_subst_of_zero t₀,seriesToCp,constantCoeff_map,j₀,map_zero]
    have repr (l) : rescale t (chartParam z β x l) = seriesToCp (A l) := by rw [coords l,hA]
    have a₀ (l) : constantCoeff (A l) = 0 := by
      apply Subtype.ext
      exact (congrArg constantCoeff (repr l)).symm.trans ((constantCoeff_rescale_mv _ _).trans (zero l))
    refine ⟨(Jinv j).subst A, ?_⟩
    rw [inverseReading j,Tate.RescaleSubst.rescale_subst _ (hasSubst_of_constantCoeff_zero zero),
      funext repr,seriesToCp,map_subst (hasSubst_of_constantCoeff_zero a₀)]
  let par := S.parallelogram
  let powers := R.modelStage_powers
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
    (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
    (powers.signedDivisor S.lattice par)
  let lin : (P.Φ s → ℂ) →ₗ[ℂ] (P.Φ s × Unit → ℂ) :=
    { toFun := fun v j ↦ R.model.s_upper j.1 * v j.1
      map_add' := fun v w ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
  let uC := (MvPowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff (R.model.U.map R.model.K.val.toRingHom)) by
      rw [constantCoeff_map, isUnit_iff_ne_zero]
      exact (map_ne_zero _).mpr R.model.hU₀)).unit
  have huC : uC.val = R.model.U.map R.model.K.val.toRingHom := IsUnit.unit_spec _
  let u := Units.map (MvPowerSeries.map ιₚ).toMonoidHom uC
  have hu : u.val = U := by change (MvPowerSeries.map ιₚ) uC.val = _; rw [huC, MvPowerSeries.map_map]
  obtain ⟨hiC,q,t₃,hq,hqi,hti,match₀⟩ :=
    exists_matchedTriplePoint_of_etaleChart S par powers R.model.s_upper aff et land x hx i hi
  have readC : ∀ v, alongLine v uC.val =
      taylorAtZero (fun c : ℂ ↦ chart.basis (c • lin v) i / chart.basis 0 i) := by
    rw [huC]
    exact hU
  have cube₀ : CubicalMultiplication.HasIntegralCube Z₀ z₀₀ u :=
    chart.hasIntegralCube_of_markedPoints Z₀ z₀₀ (AuxPrimeRamified.three_le_d P) par i hiC lin uC
      readC q hq hqi t₃ hti (match₀ Z₀ z₀₀ inv₀)
  have cube := ERH.hasIntegralCube_of_integralEquiv Z₀ Z z₀₀ z₀ J j₀ z_eq u cube₀
  obtain ⟨one,sym,ros⟩ := exists_sym_and_rosati_of_markedStage S par powers R.model.s_upper x hx i hi
    uC readC Z z₀ regular
  have nat (n : ℕ) : (expSubst ((2 : ℂ_[P.d]) •
      (A (n : 𝓞 (P.E s)) - ((n ^ 2 : ℕ) : ℂ_[P.d]) • L))).subst Z ∈ seriesToCp.range := by
    have H := exists_endomorphism_comparison_of_cube_sym_rosati T Z t₀ z₀ tz zt endo u one cube sym ros
      (fun j : Fin 0 ↦ j.elim0) (n : 𝓞 (P.E s)) (n^2) 0 (fun _ ↦ 0)
      (by simp [sq, star_natCast])
    simpa only [hu, Int.cast_zero, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero] using H
  have castNat (n : ℕ) (j : P.Φ s) : ιₚ (Φ j ((n : 𝓞 (P.E s)) : P.E s)) = (n : ℂ_[P.d]) := by simp
  have twice : A (2 : 𝓞 (P.E s)) = rescale (fun _ ↦ (2 : ℂ_[P.d])) L := by
    apply congrArg (fun a : P.Φ s → ℂ_[P.d] ↦ rescale a L)
    funext i
    exact castNat 2 i
  have double := doubling_of_physical_log z₀ u one
    ((Nat.coprime_primes P.d_prime Nat.prime_two).2 (by have := AuxPrimeRamified.three_le_d P; omega))
    (by simpa only [hu, Nat.reducePow, Nat.cast_ofNat, twice, L] using nat 2)
  have inversion := symmetry_of_physical_log z₀ u one (by
    obtain ⟨Sgn, _, comparison⟩ := sym
    refine ⟨Sgn, ?_⟩
    change (expSubst (rescale (fun j : P.Φ s ↦ ιₚ (Φ j ((1 : 𝓞 (P.E s)) : P.E s))) (mvLogOf u.val) -
      rescale (fun j : P.Φ s ↦ ιₚ (Φ j ((-1 : 𝓞 (P.E s)) : P.E s))) (mvLogOf u.val))).subst Z = _ at comparison
    have atOne : (fun j : P.Φ s ↦ ιₚ (Φ j ((1 : 𝓞 (P.E s)) : P.E s))) = 1 := by funext j; simp
    have atNeg : (fun j : P.Φ s ↦ ιₚ (Φ j ((-1 : 𝓞 (P.E s)) : P.E s))) = fun _ ↦ (-1 : ℂ_[P.d]) := by
      funext j; simp
    simpa only [atOne, atNeg, rescale_one, RingHom.id_apply] using comparison.symm)
  refine ⟨T, Z, J, scaled, ⟨Gp, pmul, dim⟩, ⟨addition, z₀, u, hu, cube, double, inversion⟩,
    t₀, z₀, t₁, tz, zt, endo, coord, physicalVacuum_in_integralChart P s P.d Z J z₀ j₀ coord,
    hu ▸ one, ?_, nat⟩
  intro b δ
  have H := exists_endomorphism_comparison_of_cube_sym_rosati T Z t₀ z₀ tz zt endo u one cube sym ros
      (fun _ : Fin 1 ↦ δ) b 0 0 (fun _ ↦ 1) (by simp [δ])
  simpa only [hu, Nat.cast_zero, zero_smul, sub_zero, pow_zero, Nat.cast_one, one_smul,
      Fin.sum_univ_one, Int.cast_one] using H


/-- The signed frame and its integral CM comparisons on the physical chart. -/
theorem physicalAuxiliaryCMComparison (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let U := R.model.U.map α
    let L := mvLogOf U
    let A (b : 𝓞 (P.E s)) := rescale (fun j ↦ ιₚ (Φ j (b : P.E s))) L
    ∃ (T Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
      (J : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ j, constantCoeff (T j) = 0) ∧ (∀ j, constantCoeff (Z j) = 0) ∧
      (∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) ∧
      (∀ j, (T j).subst Z = MvPowerSeries.X j) ∧ (∀ j, (Z j).subst T = MvPowerSeries.X j) ∧
      (∀ (b : 𝓞 (P.E s)) (j : P.Φ s), ∃ H : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun l ↦ ιₚ (Φ l (b : P.E s))) (T j) = (seriesToCp H).subst T) ∧
      (∀ j, ((R.model.X j).map α).subst Z = seriesToCp (J j)) ∧
      (U.subst Z * seriesToCp ((R.integralVacuumSectionSeries.map
        (ringOfIntegersToValRingCp P.d)).subst J) =
        ((R.model.a • (stdSpace (P.E s) Unit).jetSeriesPi R.model.s_upper
          (stdSpace (P.E s) Unit).vacElem).map ιₚ).subst (fun q ↦ Z q.1)) ∧
      constantCoeff U = 1 ∧
      (∀ b : 𝓞 (P.E s), let δ := b * star b
        (expSubst ((2 : ℂ_[P.d]) • A b - (A (δ + 1) - A δ - L))).subst Z ∈
          seriesToCp.range) ∧
      (∀ n : ℕ, (expSubst ((2 : ℂ_[P.d]) •
        (A (n : 𝓞 (P.E s)) - ((n ^ 2 : ℕ) : ℂ_[P.d]) • L))).subst Z ∈ seriesToCp.range) := by
  obtain ⟨T,Z,J,_,_,_,h⟩ := physicalAuxiliaryCMChart P s
  exact ⟨T,Z,J,h⟩

/-- The ramified-face multiplication quotient of the physical normalized frame is an integral
unit in the auxiliary formal parameters. The norm in the logarithm is the actual image of δ.
Each tuple of complex auxiliary radii uses the same unit and the same signed frame. -/
theorem physicalRamifiedMultiplicationChart (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let U := R.model.U.map α
    let F := rescale (fun j ↦ if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 1 else 0) (mvLogOf U)
    let V := AuxPrimeRamified.ramQ P s • F - rescale (fun _ ↦ AuxPrimeRamified.ramPi P s) F
    ∃ (T Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
      (J : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d))
      (H : MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∃ Gp : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d),
        (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T j) = (seriesToCp (Gp j)).subst T) ∧
        let κ := IsLocalRing.ResidueField (valRingCp P.d)
        let res := IsLocalRing.residue (valRingCp P.d)
        FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Gp j).map res)) ∧
        Module.finrank κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Gp j).map res)) ≤
          P.d ^ AuxPrimeDieudonne.auxOrbitHeight P s) ∧
      (CubicalMultiplication.HasIntegralAddition Z ∧ HasIntegralSignedFrame Z U) ∧
      (∀ j, ((R.model.X j).map α).subst Z = seriesToCp (J j)) ∧
      (∀ j, constantCoeff (T j) = 0) ∧ (∀ j, constantCoeff (Z j) = 0) ∧
      (∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) ∧
      (∀ j, (T j).subst Z = MvPowerSeries.X j) ∧ (∀ j, (Z j).subst T = MvPowerSeries.X j) ∧
      (∀ b : 𝓞 (P.E s), ∀ j, ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun l ↦ ιₚ (Φ l (b : P.E s))) (T j) = (seriesToCp G).subst T) ∧
      (U.subst Z * seriesToCp ((R.integralVacuumSectionSeries.map
        (ringOfIntegersToValRingCp P.d)).subst J) =
        ((R.model.a • (stdSpace (P.E s) Unit).jetSeriesPi R.model.s_upper
          (stdSpace (P.E s) Unit).vacElem).map ιₚ).subst (fun q ↦ Z q.1)) ∧
      constantCoeff H = 1 ∧ (expSubst V).subst Z = seriesToCp H ∧
      ∀ r : P.Φ s → ℂ_[P.d],
        rescale r V = mvLogOf ((seriesToCp H).subst (fun j ↦ rescale r (T j))) := by
  intro R α U F V
  let L := mvLogOf U
  let mask (j : P.Φ s) : ℂ_[P.d] := if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 1 else 0
  let D (c : ℂ_[P.d]) := rescale (fun _ : P.Φ s ↦ c) F
  let A (b : 𝓞 (P.E s)) := rescale (fun j ↦ ιₚ (Φ j (b : P.E s))) L
  let π := AuxPrimeRamified.ramPi P s
  let q := AuxPrimeRamified.ramQ P s
  obtain ⟨T,Z,J,_,fin,add, t₀,z₀,t₁,tz,zt,endo,coord,signed,U₁,cmp,nat⟩ := physicalAuxiliaryCMChart P s
  have hL : constantCoeff L = 0 := constantCoeff_mvLogOf U₁
  have hF : constantCoeff F = 0 := (constantCoeff_rescale_mv _ _).trans hL
  let S := chartLogs Z z₀
  have restrict {G : MvPowerSeries (P.Φ s) ℂ_[P.d]} (h₀ : constantCoeff G = 0)
      (h : (expSubst G).subst Z ∈ seriesToCp.range) : rescale mask G ∈ S := by
    refine ⟨(constantCoeff_rescale_mv _ _).trans h₀, ?_⟩
    rw [← rescale_expSubst _ h₀]
    exact restrict_ramified_comparison P s t₀ z₀ tz zt endo h
  have sm (c : ℂ_[P.d]) (G : MvPowerSeries (P.Φ s) ℂ_[P.d]) :
      rescale mask (c • G) = c • rescale mask G := by
    ext d
    simp only [coeff_rescale, coeff_smul]
    ring
  have proj (b : 𝓞 (P.E s)) (c : ℂ_[P.d])
      (hc : ∀ j : AuxPrimeRamified.RamRow P s, ιₚ (Φ j.val (b : P.E s)) = c) :
      rescale mask (A b) = D c := by
    change rescale mask (rescale _ L) = rescale (fun _ ↦ c) (rescale mask L)
    rw [rescale_rescale, rescale_rescale]
    apply congrArg (fun w ↦ rescale w L)
    funext j
    by_cases hj : ‖ιₚ (Φ j (P.rE s))‖ < 1
    · simp [mask,hj,hc ⟨j,hj⟩]
    · simp [mask,hj]
  have hp : P.d.Coprime 2 := (Nat.coprime_primes P.d_prime Nat.prime_two).2
    (by have := AuxPrimeRamified.three_le_d P; omega)
  have nn (n : ℕ) : D (n : ℂ_[P.d]) - (n : ℂ_[P.d]) ^ 2 • F ∈ S := by
    have hh := restrict (G := (2 : ℂ_[P.d]) • (A n - ((n^2 : ℕ) : ℂ_[P.d]) • L))
      (by simp [A,constantCoeff_rescale_mv,hL]) (nat n)
    have pn := proj (n : 𝓞 (P.E s)) (n : ℂ_[P.d]) (by intro j; simp)
    rw [sm, map_sub, pn, sm, Nat.cast_pow] at hh
    exact chartLogs_half z₀ hp (by simp [D,constantCoeff_rescale_mv,hF]) hh
  let b := P.rEInt s
  let δ := b * star b
  have hb (j : AuxPrimeRamified.RamRow P s) : ιₚ (Φ j.val (b : P.E s)) = π := by
    simpa [b] using (AuxPrimeRamified.ramPi_eq P s j).symm
  have hδ (j : AuxPrimeRamified.RamRow P s) : ιₚ (Φ j.val (δ : P.E s)) = q := by
    have hs : star b = -b := P.star_rEInt
    change ιₚ (Φ j.val ((b * star b : 𝓞 (P.E s)) : P.E s)) = q
    rw [hs]
    push_cast
    simp only [map_mul,map_neg,hb j]
    linear_combination -(AuxPrimeRamified.ramPi_sq P s)
  have hδ1 (j : AuxPrimeRamified.RamRow P s) : ιₚ (Φ j.val ((δ + 1 : 𝓞 (P.E s)) : P.E s)) = q + 1 := by
    push_cast
    simp only [map_add,map_one,hδ j]
  have hC := restrict (G := (2 : ℂ_[P.d]) • A b - (A (δ+1) - A δ - L))
    (by simp [A,constantCoeff_rescale_mv,hL]) (cmp b)
  rw [map_sub, sm, proj _ _ hb, map_sub, map_sub, proj _ _ hδ1, proj _ _ hδ] at hC
  have hq := chartLogs_of_nat_limit z₀ hF nn (AuxPrimeRamified.ramQ_mem_closure_nat P s)
  have hq1 := chartLogs_of_nat_limit z₀ hF nn (AuxPrimeRamified.ramQ_add_one_mem_closure_nat P s)
  change D q - q^2 • F ∈ S at hq
  change D (q+1) - (q+1)^2 • F ∈ S at hq1
  change (2 : ℂ_[P.d]) • D π - (D (q+1) - D q - F) ∈ S at hC
  have V₀ : constantCoeff V = 0 := by simp [V,constantCoeff_rescale_mv,hF]
  have h2V : (2 : ℂ_[P.d]) • V ∈ S := by
    convert S.neg_mem (S.add_mem hC (S.sub_mem hq1 hq)) using 1
    change (2 : ℂ_[P.d]) • (q • F - D π) = _
    module
  obtain ⟨_,H,hH⟩ := chartLogs_half z₀ hp V₀ h2V
  have H₁ : constantCoeff H = 1 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp H) = 1
    rw [hH, subst_expSubst V₀ (hasSubst_of_constantCoeff_zero z₀), expSubst,
      constantCoeff_subst_of_constantCoeff_eq_zero _ (constantCoeff_subst_eq_zero
        (hasSubst_of_constantCoeff_zero z₀) z₀ V₀)]
    simp
  refine ⟨T,Z,J,H,fin,add,coord,t₀,z₀,t₁,tz,zt,endo,signed,H₁,hH.symm,fun r ↦ ?_⟩
  have rep : expSubst V = (seriesToCp H).subst T := by
    rw [hH, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero z₀)
      (hasSubst_of_constantCoeff_zero t₀), show (fun j ↦ (Z j).subst T) = MvPowerSeries.X from funext zt,
      MvPowerSeries.subst_self, id_eq]
  rw [← Tate.RescaleSubst.rescale_subst r (hasSubst_of_constantCoeff_zero t₀), ← rep,
    rescale_expSubst r V₀, mvLogOf_expSubst ((constantCoeff_rescale_mv _ _).trans V₀)]

/-- The integral ramified multiplication unit and its identity at every physical scale. -/
theorem physicalRamifiedMultiplicationUnit (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let U := R.model.U.map α
    let F := rescale (fun j ↦ if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 1 else 0) (mvLogOf U)
    let V := AuxPrimeRamified.ramQ P s • F - rescale (fun _ ↦ AuxPrimeRamified.ramPi P s) F
    ∃ (T Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
      (J : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d))
      (H : MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ j, constantCoeff (T j) = 0) ∧ (∀ j, constantCoeff (Z j) = 0) ∧
      (∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) ∧
      (∀ j, (T j).subst Z = MvPowerSeries.X j) ∧ (∀ j, (Z j).subst T = MvPowerSeries.X j) ∧
      (∀ b : 𝓞 (P.E s), ∀ j, ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun l ↦ ιₚ (Φ l (b : P.E s))) (T j) = (seriesToCp G).subst T) ∧
      (U.subst Z * seriesToCp ((R.integralVacuumSectionSeries.map
        (ringOfIntegersToValRingCp P.d)).subst J) =
        ((R.model.a • (stdSpace (P.E s) Unit).jetSeriesPi R.model.s_upper
          (stdSpace (P.E s) Unit).vacElem).map ιₚ).subst (fun q ↦ Z q.1)) ∧
      constantCoeff H = 1 ∧ (expSubst V).subst Z = seriesToCp H ∧
      ∀ r : P.Φ s → ℂ_[P.d],
        rescale r V = mvLogOf ((seriesToCp H).subst (fun j ↦ rescale r (T j))) := by
  obtain ⟨T,Z,J,H,_,_,_,h⟩ := physicalRamifiedMultiplicationChart P s
  exact ⟨T,Z,J,H,h⟩

open AuxPrimeDieudonne

private theorem chartLogs_tendsto {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
    {Z : I → MvPowerSeries I ℂ_[p]} (z₀ : ∀ j, constantCoeff (Z j) = 0)
    {f : ℕ → MvPowerSeries I ℂ_[p]} {g : MvPowerSeries I ℂ_[p]}
    (hm : ∀ n, f n ∈ chartLogs Z z₀) (g₀ : constantCoeff g = 0)
    (lim : Tendsto f atTop (𝓝 g)) : g ∈ chartLogs Z z₀ := by
  let C := {h : MvPowerSeries I ℂ_[p] // constantCoeff h = 0}
  let seq (n : ℕ) : C := ⟨f n, (hm n).1⟩
  let dst : C := ⟨g, g₀⟩
  have ls : Tendsto seq atTop (𝓝 dst) := tendsto_subtype_rng.mpr lim
  have ce := continuous_exp_centered (fun h : C ↦ h.val) continuous_subtype_val (fun h ↦ h.property)
  have lc := ((New.continuous_subst_of_constantCoeff_eq_zero z₀).comp ce).continuousAt.tendsto.comp ls
  refine ⟨g₀, mem_range_seriesToCp_iff.2 fun d ↦ ?_⟩
  exact le_of_tendsto ((tendsto_pi_nhds.1 lc) d).norm
    (Eventually.of_forall fun n ↦ mem_range_seriesToCp_iff.1 (hm n).2 d)

private theorem continuous_rescale_weights {I : Type} {p : ℕ} [Fact p.Prime]
    (F : MvPowerSeries I ℂ_[p]) : Continuous (fun a : I → ℂ_[p] ↦ rescale a F) := by
  apply continuous_pi
  intro d
  change Continuous fun a : I → ℂ_[p] ↦ coeff d (rescale a F)
  simp only [coeff_rescale, Finsupp.prod]
  fun_prop

private theorem teichmuller_mem_closure_nat {p : ℕ} [hp : Fact p.Prime] (z : (ZMod p)ˣ) :
    (teichmullerZMod p z : ℂ_[p]) ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[p])) := by
  let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp p))
  let v : valRingCp p := ⟨(teichmullerZMod p z : ℂ_[p]), teichmullerLift_mem φ z⟩
  let m := (z : ZMod p).val
  have hred : IsLocalRing.residue (valRingCp p) (m : valRingCp p) = IsLocalRing.residue (valRingCp p) v := by
    rw [map_natCast, show IsLocalRing.residue (valRingCp p) v = φ (z : ZMod p) from
      teichmullerLift_residue φ z, ← ZMod.natCast_zmod_val (z : ZMod p), map_natCast]
  have hpow : (v : ℂ_[p]) ^ (p - 1) = 1 := by
    simpa only [v, teichmullerZMod, ZMod.card, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val (teichmullerLift_pow_card_sub_one φ z)
  have hunit : ‖(v : ℂ_[p])‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_ne_zero_of_lt hp.out.one_lt)).1
      ((norm_pow _ _).symm.trans (hpow ▸ norm_one))
  have fixed : (v : ℂ_[p]) ^ p = v := by
    calc _ = (v : ℂ_[p]) ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
         _ = v := by rw [pow_succ,hpow,one_mul]
  have lim := New.tendsto_pow_pow_of_residue_eq (x := (m : valRingCp p)) (y := v)
    (dvd_refl p) hred (by simpa using hunit)
    (fun i ↦ by simpa using Function.iterate_fixed (f := fun w : ℂ_[p] ↦ w ^ p) fixed i)
  apply mem_closure_iff_seq_limit.2
  exact ⟨fun n ↦ ((m ^ p ^ n : ℕ) : ℂ_[p]), fun n ↦ ⟨_,rfl⟩, by simpa [v] using lim⟩

/-- On the unramified face, the signed physical frame has an integral similitude quotient
in the strict integral chart. The norm identity for the torus weights is required only
at the unramified embeddings. The same chart serves every element of the torus. -/
theorem physicalUnramifiedTorusComparison (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let L := mvLogOf (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let mask (j : P.Φ s) : ℂ_[P.d] := if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 0 else 1
    let F := rescale mask L
    let T := (physicalAuxiliaryCMChart P s).choose
    ∀ (η : auxFullTorus P s) (z : (ZMod P.d)ˣ),
      (∀ j : P.Φ s, ¬ ‖ιₚ (Φ j (P.rE s))‖ < 1 →
        embAuxTorusWeight P s (Φ j) η * embAuxTorusWeight P s ((starRingEnd ℂ).comp (Φ j)) η =
          teichmullerZMod P.d z) →
      ∃ H : MvPowerSeries (P.Φ s) (valRingCp P.d), constantCoeff H = 1 ∧
        (seriesToCp H).subst T = expSubst (rescale (fun j ↦ (embAuxTorusWeight P s (Φ j) η : ℂ_[P.d])) F -
          (teichmullerZMod P.d z : ℂ_[P.d]) • F) := by
  intro R L mask F T η z norm
  obtain ⟨Z,J,_,_,_,t₀,z₀,_,tz,zt,endo,_,_,U₁,cmp,nat⟩ := (physicalAuxiliaryCMChart P s).choose_spec
  let S := chartLogs Z z₀
  let q : ℂ_[P.d] := teichmullerZMod P.d z
  let w (σ : P.E s →+* ℂ) : ℂ_[P.d] := embAuxTorusWeight P s σ η
  let read (a : 𝓞 (P.E s)) (j : P.Φ s) := ιₚ (Φ j (a : P.E s))
  let D (c : ℂ_[P.d]) := rescale (fun _ : P.Φ s ↦ c) F
  have hL : constantCoeff L = 0 := constantCoeff_mvLogOf U₁
  have hF : constantCoeff F = 0 := (constantCoeff_rescale_mv _ _).trans hL
  obtain ⟨e,he⟩ := exists_ramified_projectors P s
  have he' (j : P.Φ s) : Tendsto (fun n ↦ read (1 - e n) j) atTop (𝓝 (mask j)) := by
    have lim := (tendsto_const_nhds (x := (1 : ℂ_[P.d]))).sub (he j)
    convert lim using 1
    · ext n; simp [read]
    · by_cases h : ‖ιₚ (Φ j (P.rE s))‖ < 1 <;> simp [mask,h]
  have restrict {G : MvPowerSeries (P.Φ s) ℂ_[P.d]} (zero : constantCoeff G = 0)
      (mem : (expSubst G).subst Z ∈ seriesToCp.range) : rescale mask G ∈ S := by
    refine ⟨(constantCoeff_rescale_mv _ _).trans zero, ?_⟩
    rw [← rescale_expSubst _ zero]
    exact restrict_cm_limit P s t₀ z₀ tz zt endo mask (fun n ↦ 1 - e n) he' mem
  have sm (c : ℂ_[P.d]) (G : MvPowerSeries (P.Φ s) ℂ_[P.d]) :
      rescale mask (c • G) = c • rescale mask G := by
    ext d
    simp only [coeff_rescale, coeff_smul]
    ring
  have swap (a : P.Φ s → ℂ_[P.d]) : rescale mask (rescale a L) = rescale a F := by
    rw [show F = rescale mask L from rfl, rescale_rescale, rescale_rescale, mul_comm]
  have hp : P.d.Coprime 2 := (Nat.coprime_primes P.d_prime Nat.prime_two).2
    (by have := AuxPrimeRamified.three_le_d P; omega)
  have nn (n : ℕ) : D (n : ℂ_[P.d]) - (n : ℂ_[P.d]) ^ 2 • F ∈ S := by
    have H := restrict (G := (2 : ℂ_[P.d]) • (rescale (read n) L - ((n^2 : ℕ) : ℂ_[P.d]) • L))
      (by simp [constantCoeff_rescale_mv,hL]) (nat n)
    rw [sm,map_sub,swap,sm,Nat.cast_pow] at H
    apply chartLogs_half z₀ hp (by simp [D,constantCoeff_rescale_mv,hF])
    simpa [read] using H
  obtain ⟨x,hx⟩ := exists_auxFullTorus_seq_tendsto P s η
  let δ (n : ℕ) := x n * star (x n)
  let v (j : P.Φ s) := w (Φ j) * w ((starRingEnd ℂ).comp (Φ j))
  have lδ (j : P.Φ s) : Tendsto (fun n ↦ read (δ n) j) atTop (𝓝 (v j)) := by
    convert (hx (Φ j)).mul (hx ((starRingEnd ℂ).comp (Φ j))) using 1
    ext n
    change ιₚ (Φ j ((x n : P.E s) * star (x n : P.E s))) = _
    rw [map_mul,map_mul,map_star_complex]
    rfl
  have cR := continuous_rescale_weights F
  have limδ := cR.continuousAt.tendsto.comp (tendsto_pi_nhds.2 lδ)
  have limx := cR.continuousAt.tendsto.comp (tendsto_pi_nhds.2 (fun j : P.Φ s ↦ hx (Φ j)))
  have lδ1 (j : P.Φ s) : Tendsto (fun n ↦ read (δ n + 1) j) atTop (𝓝 (v j + 1)) := by
    simpa [read]
      using (lδ j).add (tendsto_const_nhds (x := (1 : ℂ_[P.d])))
  have limδ1 := cR.continuousAt.tendsto.comp (tendsto_pi_nhds.2 lδ1)
  let cmpLog (n : ℕ) := (2 : ℂ_[P.d]) • rescale (read (x n)) F -
    (rescale (read (δ n + 1)) F - rescale (read (δ n)) F - F)
  have mem (n : ℕ) : cmpLog n ∈ S := by
    have h := restrict (G := (2 : ℂ_[P.d]) • rescale (read (x n)) L -
        (rescale (read (δ n + 1)) L - rescale (read (δ n)) L - L))
      (by simp [constantCoeff_rescale_mv,hL]) (cmp (x n))
    simpa only [map_sub,sm,swap] using h
  have face (a : P.Φ s → ℂ_[P.d]) (c : ℂ_[P.d])
      (ha : ∀ j, ¬ ‖ιₚ (Φ j (P.rE s))‖ < 1 → a j = c) : rescale a F = D c := by
    change rescale a (rescale mask L) = rescale (fun _ ↦ c) (rescale mask L)
    rw [rescale_rescale,rescale_rescale]
    apply congrArg (fun r ↦ rescale r L)
    funext j
    by_cases hj : ‖ιₚ (Φ j (P.rE s))‖ < 1 <;> simp [mask,hj,Pi.mul_apply,ha]
  have eqv (j) (h : ¬ ‖ιₚ (Φ j (P.rE s))‖ < 1) : v j = q := congrArg Units.val (norm j h)
  have H := chartLogs_tendsto z₀ mem (by simp [constantCoeff_rescale_mv,hF])
    ((limx.const_smul (2 : ℂ_[P.d])).sub ((limδ1.sub limδ).sub tendsto_const_nhds))
  change (2 : ℂ_[P.d]) • rescale (fun j ↦ w (Φ j)) F -
      (rescale (fun j ↦ v j + 1) F - rescale v F - F) ∈ S at H
  rw [face v q eqv,face (fun j ↦ v j + 1) (q+1) (fun j h ↦ by rw [eqv j h])] at H
  have cq := teichmuller_mem_closure_nat z
  have cq1 : q + 1 ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[P.d])) := by
    obtain ⟨y,hy,lim⟩ := mem_closure_iff_seq_limit.1 cq
    refine mem_closure_iff_seq_limit.2 ⟨fun n ↦ y n + 1,fun n ↦ ?_,lim.add tendsto_const_nhds⟩
    obtain ⟨m,hm⟩ := hy n
    exact ⟨m+1,by rw [Nat.cast_add,Nat.cast_one,hm]⟩
  have hq := chartLogs_of_nat_limit z₀ hF nn cq
  have hq1 := chartLogs_of_nat_limit z₀ hF nn cq1
  let G := rescale (fun j ↦ w (Φ j)) F - q • F
  have g₀ : constantCoeff G = 0 := by simp [G,constantCoeff_rescale_mv,hF]
  have two : (2 : ℂ_[P.d]) • G ∈ S := by
    convert S.add_mem H (S.sub_mem hq1 hq) using 1
    change (2 : ℂ_[P.d]) • (rescale _ F - q • F) =
      (2 : ℂ_[P.d]) • rescale _ F - (D (q+1) - D q - F) +
      ((D (q+1) - (q+1)^2 • F) - (D q - q^2 • F))
    module
  obtain ⟨_,H,hH⟩ := chartLogs_half z₀ hp g₀ two
  refine ⟨H, ?_, ?_⟩
  · apply Subtype.ext
    change constantCoeff (seriesToCp H) = 1
    rw [hH, Cubical.constantCoeff_subst_of_zero z₀, expSubst,
      constantCoeff_subst_of_constantCoeff_eq_zero _ g₀]
    simp
  · rw [hH,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero z₀)
      (hasSubst_of_constantCoeff_zero t₀), funext zt, MvPowerSeries.subst_self]
    rfl

/-- The physical unramified similitude quotient is integral throughout the closed
auxiliary exit polydisk, including all the local Cartier scales. -/
theorem physicalUnramifiedSimilitude_at_localScales (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (t : P.Φ s → ℂ_[P.d]) (ht : ∀ j, ‖t j‖ ≤ ‖(P.exists_splitWildExitScale s P.d j).choose‖)
    (η : auxFullTorus P s) (z : (ZMod P.d)ˣ)
    (norm : ∀ j : P.Φ s, ¬ ‖ιₚ (Φ j (P.rE s))‖ < 1 →
      embAuxTorusWeight P s (Φ j) η * embAuxTorusWeight P s ((starRingEnd ℂ).comp (Φ j)) η =
        teichmullerZMod P.d z) :
    let R := (JointStageRealization.exists_physical P s).choose
    let L := mvLogOf (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let F := rescale (fun j ↦ if ‖ιₚ (Φ j (P.rE s))‖ < 1 then 0 else 1) L
    let G := rescale (fun j ↦ (embAuxTorusWeight P s (Φ j) η : ℂ_[P.d])) F - (teichmullerZMod P.d z : ℂ_[P.d]) • F
    rescale t (expSubst G) ∈ seriesToCp.range := by
  intro R L F G
  let T := (physicalAuxiliaryCMChart P s).choose
  obtain ⟨_,_,scaled,_,_,zero,_⟩ := (physicalAuxiliaryCMChart P s).choose_spec
  obtain ⟨H,_,rep⟩ := physicalUnramifiedTorusComparison P s η z norm
  choose Y hY using scaled t ht
  have y₀ (j) : constantCoeff (Y j) = 0 := by
    apply Subtype.ext
    exact (congrArg constantCoeff (hY j)).trans ((constantCoeff_rescale_mv _ _).trans (zero j))
  refine ⟨H.subst Y,?_⟩
  change seriesToCp (H.subst Y) = rescale t (expSubst G)
  rw [← rep,Tate.RescaleSubst.rescale_subst _ (hasSubst_of_constantCoeff_zero zero),
    ← funext hY,seriesToCp,map_subst (hasSubst_of_constantCoeff_zero y₀)]

end ERH.JointStageRealization
