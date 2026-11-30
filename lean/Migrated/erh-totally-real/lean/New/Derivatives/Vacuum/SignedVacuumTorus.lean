import New.Derivatives.Vacuum.IntegralVacuum
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.VectorBundle.Basic

/-!
# The signed theta line on the half-ideal torus

The inverse branches of the quotient projection are the local coordinates. Changing
branches by a lattice vector multiplies the fibre coordinate by its Appell–Humbert
factor. In these coordinates the vacuum section is the entire Weil theta function.
-/

noncomputable section

open New NumberField Complex Filter Topology

namespace ERH.VacuumDescent.AppellHumbertLine

variable {V : Type*} [FinComplexSpace V] {L : Submodule ℤ V}
  {B : ThetaTori.LatticeForm L} {χ : V → ℂ}

/-- The multiplier taking the coordinate over `z` to the coordinate over `z + l`. -/
def factor (B : RealComplexForm V) (χ : V → ℂ) (l z : V) : ℂ :=
  χ l * exp (B l z + B l l / 2)

variable (h : IsAppellHumbert B χ)

include h in
theorem factor_zero (z : V) : factor B χ 0 z = 1 := by
  have hc := h.semicharacter 0 L.zero_mem 0 L.zero_mem
  simp only [zero_add, map_zero, ofReal_zero, mul_zero,
    exp_zero, mul_one] at hc
  have hn := h.ne_zero L.zero_mem
  simp [factor, (mul_left_cancel₀ hn (show χ 0 * χ 0 = χ 0 * 1 by simpa using hc.symm))]

include h in
/-- The semicharacter phase cancels precisely the skew part of the form in the cocycle. -/
theorem factor_add {l m : V} (hl : l ∈ L) (hm : m ∈ L) (z : V) :
    factor B χ (l + m) z = factor B χ m (z + l) * factor B χ l z := by
  have he : Real.pi * I * B.riemannForm m l +
      (B (l + m) z + B (l + m) (l + m) / 2) =
      (B m (z + l) + B m m / 2) + (B l z + B l l / 2) := by
    simp only [map_add, _root_.add_apply]
    linear_combination -(h.sub_eq_riemannForm m l) / 2
  unfold factor
  rw [h.semicharacter l hl m hm, mul_assoc (χ l * χ m), ← exp_add, he, exp_add]
  ring

variable (L) [DiscreteTopology L]

private theorem localHomeomorph : IsLocalHomeomorph (QuotientAddGroup.mk (s := L.toAddSubgroup)) :=
  IsAddQuotientCoveringMap.isLocalHomeomorph _ _
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm ⟨inferInstanceAs (DiscreteTopology L)⟩)

/-- An inverse branch for the quotient map around each point of the universal cover. -/
def sheet (z : V) : OpenPartialHomeomorph V (V ⧸ L.toAddSubgroup) :=
  (localHomeomorph L z).choose

private theorem sheet_spec (z : V) :
    z ∈ (sheet L z).source ∧
    QuotientAddGroup.mk (s := L.toAddSubgroup) = (sheet L z : V → V ⧸ L.toAddSubgroup) :=
  (localHomeomorph L z).choose_spec

theorem sheet_apply (i z : V) : sheet L i z = QuotientAddGroup.mk z :=
  congrFun (sheet_spec L i).2.symm z

theorem lift_projects (i : V) {x : V ⧸ L.toAddSubgroup} (hx : x ∈ (sheet L i).target) :
    QuotientAddGroup.mk ((sheet L i).symm x) = x := by
  rw [← sheet_apply L i, (sheet L i).right_inv hx]

variable {L}

private theorem displacement_mem (i j : V) {x : V ⧸ L.toAddSubgroup}
    (hi : x ∈ (sheet L i).target) (hj : x ∈ (sheet L j).target) :
    (sheet L j).symm x - (sheet L i).symm x ∈ L :=
  QuotientAddGroup.eq_iff_sub_mem.mp ((lift_projects L j hj).trans (lift_projects L i hi).symm)

include h in
private theorem factor_between (i j k : V) {x : V ⧸ L.toAddSubgroup}
    (hi : x ∈ (sheet L i).target) (hj : x ∈ (sheet L j).target) (hk : x ∈ (sheet L k).target) :
    factor B χ ((sheet L k).symm x - (sheet L j).symm x) ((sheet L j).symm x) *
      factor B χ ((sheet L j).symm x - (sheet L i).symm x) ((sheet L i).symm x) =
    factor B χ ((sheet L k).symm x - (sheet L i).symm x) ((sheet L i).symm x) := by
  simpa only [sub_add_sub_cancel', add_sub_cancel] using
    (factor_add h (displacement_mem i j hi hj) (displacement_mem j k hj hk) ((sheet L i).symm x)).symm

private theorem center_mem (x : V ⧸ L.toAddSubgroup) : x ∈ (sheet L x.out).target := by
  have hx := (sheet L x.out).map_source (sheet_spec L x.out).1
  rwa [sheet_apply, QuotientAddGroup.out_eq'] at hx

private theorem continuous_factor_between (i j : V) :
    ContinuousOn (fun x ↦ factor B χ ((sheet L j).symm x - (sheet L i).symm x) ((sheet L i).symm x))
      ((sheet L i).target ∩ (sheet L j).target) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let U := (sheet L i).target ∩ (sheet L j).target
  let u (x : U) := (sheet L i).symm x
  let v (x : U) := (sheet L j).symm x
  have hu : Continuous u := (sheet L i).continuousOn_invFun.comp_continuous continuous_subtype_val
    fun x ↦ x.prop.1
  have hv : Continuous v := (sheet L j).continuousOn_invFun.comp_continuous continuous_subtype_val
    fun x ↦ x.prop.2
  let d (x : U) : L := ⟨v x - u x, displacement_mem i j x.prop.1 x.prop.2⟩
  have hd : Continuous d := (hv.sub hu).subtype_mk _
  have hc : Continuous (fun x : U ↦ χ (d x)) :=
    (continuous_of_discreteTopology (f := fun l : L ↦ χ l)).comp hd
  change Continuous (fun x : U ↦ χ (d x) * exp (B (v x - u x) (u x) + B (v x - u x) (v x - u x) / 2))
  have hb := B.continuous.comp (hv.sub hu)
  exact hc.mul (Complex.continuous_exp.comp ((hb.clm_apply hu).add ((hb.clm_apply (hv.sub hu)).div_const 2)))

/-- The complex line over the period torus glued by the signed factors. -/
def bundle : VectorBundleCore ℂ (V ⧸ L.toAddSubgroup) ℂ V where
  baseSet i := (sheet L i).target
  isOpen_baseSet i := (sheet L i).open_target
  indexAt x := x.out
  mem_baseSet_at := center_mem
  coordChange i j x := factor B χ ((sheet L j).symm x - (sheet L i).symm x) ((sheet L i).symm x) •
    ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x _ a := by simp [factor_zero h]
  continuousOn_coordChange i j := (continuous_factor_between (B := B) (χ := χ) i j).smul continuousOn_const
  coordChange_comp i j k x hx a := by
    change _ * (_ * a) = _ * a
    rw [← mul_assoc, factor_between h i j k hx.1.1 hx.1.2 hx.2]

variable {f : V → ℂ}

/-- In the reference sheet of a torus point the coefficient is the theta value at its lift. -/
def descend (hf : f ∈ B.thetaSpace χ) (x : V ⧸ L.toAddSubgroup) : (bundle h).Fiber x :=
  (⟨f, hf⟩ : B.thetaSpace χ).val ((sheet L x.out).symm x)

/-- Reading the descended section in any sheet gives the theta value on that sheet. -/
theorem localTriv_descend (hf : f ∈ B.thetaSpace χ) (i : V) {x : V ⧸ L.toAddSubgroup}
    (hx : x ∈ (sheet L i).target) :
    ((bundle h).localTriv i ⟨x, descend h hf x⟩).2 = f ((sheet L i).symm x) := by
  let u := (sheet L x.out).symm x
  let v := (sheet L i).symm x
  have ht := apply_add_of_mem_thetaSpace hf (displacement_mem x.out i (center_mem x) hx) u
  change factor B χ (v - u) u * f u = f v
  simpa [u, v, factor] using ht.symm

/-- Continuity of the section into the total space with its glued bundle topology. -/
theorem continuous_descend (hf : f ∈ B.thetaSpace χ) :
    Continuous (fun x ↦ Bundle.TotalSpace.mk' ℂ x (descend h hf x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let i := x.out
  have hx : x ∈ (sheet L i).target := center_mem x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have hc := (differentiable_of_mem_thetaSpace hf).continuous.continuousAt.comp
    ((sheet L i).continuousOn_invFun.continuousAt ((sheet L i).open_target.mem_nhds hx))
  apply hc.congr
  filter_upwards [(sheet L i).open_target.mem_nhds hx] with y hy
  exact (localTriv_descend h hf i hy).symm

/-- In the cover coordinate the section has its original analytic coefficient at every point,
including its zeros. -/
theorem pullback_descend (hf : f ∈ B.thetaSpace χ) (i : V) {z : V} (hz : z ∈ (sheet L i).source) :
    ((bundle h).localTriv i ⟨QuotientAddGroup.mk z, descend h hf (QuotientAddGroup.mk z)⟩).2 = f z := by
  rw [← sheet_apply L i, localTriv_descend h hf i ((sheet L i).map_source hz), (sheet L i).left_inv hz]

theorem analyticAt_descend (hf : f ∈ B.thetaSpace χ) (i : V) {z : V} (hz : z ∈ (sheet L i).source) :
    AnalyticAt ℂ (fun w ↦ ((bundle h).localTriv i
      ⟨QuotientAddGroup.mk w, descend h hf (QuotientAddGroup.mk w)⟩).2) z :=
  (analyticAt_of_eventually_differentiableAt (.of_forall (differentiable_of_mem_thetaSpace hf))).congr <|
    ((sheet L i).open_source.eventually_mem hz).mono fun _ hw ↦ (pullback_descend h hf i hw).symm

/-- On an overlap the two inverse branches differ locally by a fixed period. -/
theorem lift_eq_add_period (i : V) {z : V}
    (hz : QuotientAddGroup.mk z ∈ (sheet L i).target) :
    ∃ l ∈ L, ∀ᶠ w in 𝓝 z, (sheet L i).symm (QuotientAddGroup.mk w) = w + l := by
  let l := (sheet L i).symm (QuotientAddGroup.mk z) - z
  have hl : l ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp (lift_projects L i hz)
  have hs : z + l ∈ (sheet L i).source := by simpa [l] using (sheet L i).map_target hz
  have hn : ∀ᶠ w in 𝓝 z, w + l ∈ (sheet L i).source :=
    (continuous_id.add_const l).continuousAt ((sheet L i).open_source.mem_nhds hs)
  refine ⟨l, hl, hn.mono fun w hw ↦ ?_⟩
  have he : sheet L i (w + l) = QuotientAddGroup.mk w := by
    rw [sheet_apply, QuotientAddGroup.mk_add_of_mem _ hl]
  rw [← he, (sheet L i).left_inv hw]

/-- The holomorphic change of fibre coordinates in the universal-cover coordinate. -/
theorem analyticAt_change (i j : V) {z : V}
    (hi : QuotientAddGroup.mk z ∈ (sheet L i).target)
    (hj : QuotientAddGroup.mk z ∈ (sheet L j).target) :
    AnalyticAt ℂ (fun w ↦ (bundle h).coordChange i j (QuotientAddGroup.mk w) 1) z := by
  obtain ⟨l, _, hl⟩ := lift_eq_add_period i hi
  obtain ⟨m, _, hm⟩ := lift_eq_add_period j hj
  have hd : Differentiable ℂ (fun w : V ↦ factor B χ (m - l) (w + l)) := by
    unfold factor
    fun_prop
  apply (analyticAt_of_eventually_differentiableAt (.of_forall hd)).congr
  filter_upwards [hl, hm] with w hw hw'
  change factor B χ (m - l) (w + l) = factor B χ _ _ * 1
  rw [hw, hw', add_sub_add_left_eq_sub, mul_one]

/-- Read a fibre coordinate above the specified lift of a torus point. -/
def coefficient (s : ∀ x, (bundle h).Fiber x) (z : V) : ℂ :=
  ((bundle h).localTriv z ⟨QuotientAddGroup.mk z, s (QuotientAddGroup.mk z)⟩).2

private theorem coefficient_eq (s : ∀ x, (bundle h).Fiber x) {x : V ⧸ L.toAddSubgroup}
    {z : V} (hz : QuotientAddGroup.mk z = x) :
    coefficient h s z =
      factor B χ (z - (sheet L x.out).symm x) ((sheet L x.out).symm x) * id (α := ℂ) (s x) := by
  subst x
  change factor B χ ((sheet L z).symm (QuotientAddGroup.mk z) - _) _ * _ = _
  have he := (sheet L z).left_inv (sheet_spec L z).1
  rw [sheet_apply] at he
  rw [he]
  rfl

/-- Coefficients at two lifts differ by the signed factor, for every section. -/
theorem coefficient_add (s : ∀ x, (bundle h).Fiber x) (z : V) {l : V} (hl : l ∈ L) :
    coefficient h s (z + l) = factor B χ l z * coefficient h s z := by
  let x : V ⧸ L.toAddSubgroup := QuotientAddGroup.mk z
  let u := (sheet L x.out).symm x
  have hd : z - u ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp (lift_projects L x.out (center_mem x)).symm
  rw [coefficient_eq h s (x := x) (QuotientAddGroup.mk_add_of_mem z hl),
    coefficient_eq h s (x := x) (z := z) rfl, ← mul_assoc]
  congr 1
  have hsum : z + l - u = (z - u) + l := by abel
  change factor B χ (z + l - u) u = _
  rw [hsum, factor_add h hd hl, add_sub_cancel]

theorem coefficient_descend (hf : f ∈ B.thetaSpace χ) :
    coefficient h (descend h hf) = f :=
  funext fun z ↦ pullback_descend h hf z (sheet_spec L z).1

/-- A section is determined by its coefficient on the universal cover. -/
theorem coefficient_injective : Function.Injective (coefficient h) := by
  intro s t he
  funext x
  let z := (sheet L x.out).symm x
  have hp : QuotientAddGroup.mk z = x := lift_projects L x.out (center_mem x)
  have hx := congrFun he z
  change id (α := ℂ) (s x) = id (α := ℂ) (t x)
  simpa [coefficient_eq h s hp, coefficient_eq h t hp, z, factor_zero h] using hx

private theorem coefficient_in_chart (s : ∀ x, (bundle h).Fiber x) (i : V) {z : V}
    (hz : z ∈ (sheet L i).source) :
    coefficient h s z = ((bundle h).localTriv i ⟨QuotientAddGroup.mk z, s (QuotientAddGroup.mk z)⟩).2 := by
  have he := (sheet L i).left_inv hz
  rw [sheet_apply] at he
  rw [coefficient_eq h s (z := z) rfl]
  change _ = factor B χ ((sheet L i).symm (QuotientAddGroup.mk z) - _) _ * _
  rw [he]
  rfl

/-- Holomorphy of the coefficient on the cover is exactly holomorphy of the section
in all bundle charts. -/
theorem differentiable_coefficient_iff (s : ∀ x, (bundle h).Fiber x) :
    Differentiable ℂ (coefficient h s) ↔ ∀ i z, z ∈ (sheet L i).source →
      AnalyticAt ℂ (fun w ↦ ((bundle h).localTriv i
        ⟨QuotientAddGroup.mk w, s (QuotientAddGroup.mk w)⟩).2) z := by
  have he (i z : V) (hz : z ∈ (sheet L i).source) :
      coefficient h s =ᶠ[𝓝 z] fun w ↦ ((bundle h).localTriv i
        ⟨QuotientAddGroup.mk w, s (QuotientAddGroup.mk w)⟩).2 :=
    ((sheet L i).open_source.eventually_mem hz).mono fun _ hw ↦ coefficient_in_chart h s i hw
  constructor
  · exact fun hs i z hz ↦ (analyticAt_of_eventually_differentiableAt (.of_forall hs)).congr (he i z hz)
  · intro hs z
    have hz := (sheet_spec L z).1
    exact ((hs z z hz).congr (he z z hz).symm).differentiableAt

/-- Holomorphic sections on the torus correspond to the entire functions with the
Appell–Humbert transformation law. The coefficient is taken at every lift. -/
def sectionsEquiv :
    {s : ∀ x, (bundle h).Fiber x // Differentiable ℂ (coefficient h s)} ≃ B.thetaSpace χ where
  toFun s := ⟨coefficient h s.val, s.prop, fun l hl z ↦ coefficient_add h s.val z hl⟩
  invFun f := ⟨descend h f.prop, by rw [coefficient_descend]; exact differentiable_of_mem_thetaSpace f.prop⟩
  left_inv s := by
    apply Subtype.ext
    apply coefficient_injective h
    exact coefficient_descend h ⟨s.prop, fun l hl z ↦ coefficient_add h s.val z hl⟩
  right_inv f := Subtype.ext (coefficient_descend h f.prop)

section Physical

open New.Space New.ThetaTori
open scoped nonZeroDivisors

variable (E : Type) [Field E] [CMType E] [WeilData E]

local notation "W" => InfinitePlace E × Unit → ℂ
local notation "Λ" => realLattice E Unit
local notation "H" => fockForm (InfinitePlace E × Unit)
local notation "β" => cmActionFock E Unit (traceOneStarInt E)
local notation "ε" => canonicalMultiplier H β

/-- The actual signed line over the rank-one physical period torus. -/
def signedLine : VectorBundleCore ℂ (W ⧸ (Λ).toAddSubgroup) ℂ W :=
  bundle (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit))

private theorem vacuum_mem : entireTheta (stdSpace E Unit).vacElem ∈
    RealComplexForm.thetaSpace (L := Λ) ε H :=
  (mem_thetaSpace_iff_isThetaFunction (cmActionFock_traceOneStarInt E Unit)).2
    (stdSpace E Unit).isThetaFunction_vacElem

/-- The signed Weil vacuum as a section of the line on the quotient. -/
def vacuumSection (x : W ⧸ (Λ).toAddSubgroup) : (signedLine E).Fiber x :=
  descend (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)) (vacuum_mem E) x

/-- In every covering chart the coefficient is literally Team C's entire vacuum. -/
theorem vacuumSection_pullback (i : W) {z : W} (hz : z ∈ (sheet Λ i).source) :
    ((signedLine E).localTriv i ⟨QuotientAddGroup.mk z, vacuumSection E (QuotientAddGroup.mk z)⟩).2 =
      entireTheta (stdSpace E Unit).vacElem z :=
  pullback_descend _ (vacuum_mem E) i hz

theorem vacuumSection_ne_zero : ∃ x, vacuumSection E x ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp (stdSpace E Unit).entireTheta_vacElem_ne_zero
  refine ⟨QuotientAddGroup.mk z, fun h0 ↦ hz ?_⟩
  have hloc := vacuumSection_pullback E z (sheet_spec Λ z).1
  rw [h0] at hloc
  change (_ : ℂ) * 0 = _ at hloc
  change entireTheta (stdSpace E Unit).vacElem z = (0 : ℂ)
  simpa only [mul_zero] using hloc.symm

/-- Every holomorphic section of the signed line is a unique scalar multiple of the
descended Weil vacuum. -/
theorem existsUnique_vacuumSection_scalar (s : ∀ x, (signedLine E).Fiber x)
    (hs : Differentiable ℂ (coefficient (isAppellHumbert_realLattice
      (cmActionFock_traceOneStarInt E Unit)) s)) (hs0 : s ≠ 0) :
    ∃! c : ℂ, c ≠ 0 ∧ c • vacuumSection E = s := by
  let h := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  have hlin (c : ℂ) : coefficient h (c • vacuumSection E) =
      c • entireTheta (stdSpace E Unit).vacElem := by
    funext z
    have hv : coefficient h (vacuumSection E) z = entireTheta (stdSpace E Unit).vacElem z :=
      vacuumSection_pullback E z (sheet_spec Λ z).1
    rw [Pi.smul_apply, ← hv]
    change (bundle h).coordChange _ z _ (c • (vacuumSection E _ : ℂ)) = c • _
    exact map_smul _ c _
  have hn : coefficient h s ≠ 0 := by
    intro he
    apply hs0
    apply coefficient_injective h
    refine he.trans ?_
    funext z
    exact (map_zero ((bundle h).coordChange _ z (QuotientAddGroup.mk z))).symm
  have hθ := (sectionsEquiv h ⟨s, hs⟩).prop
  obtain ⟨c, ⟨hc, he⟩, hu⟩ := existsUnique_vacuumScalar_of_isThetaFunction hn
    ((mem_thetaSpace_iff_isThetaFunction (cmActionFock_traceOneStarInt E Unit)).mp hθ)
  exact ⟨c, ⟨hc, coefficient_injective h ((hlin c).trans he)⟩,
    fun d hd ↦ hu d ⟨hd.1, (hlin d).symm.trans (congrArg (coefficient h) hd.2)⟩⟩

/-- The Poincaré line pulled back along (id, β) has the signed Weil factor for every
starting characteristic of the Fock polarization. -/
theorem traceOne_factor {χ : W → ℂ} (hχ : IsAppellHumbert (L := Λ) H χ)
    (γ : Unit → E) (hγ : γ ∈ idealLattice E Unit) (z : W) :
    let l := realImage γ
    factor H χ (l + β l) (z + β z) /
      (factor H χ l z * factor H χ (β l) (β z)) = ahMultiplier γ z := by
  let l := realImage γ
  have hl : l ∈ Λ := mem_realLattice.mpr ⟨γ, hγ, rfl⟩
  have A := isHermitianAction_realLattice E Unit
  have hβl := A.map_mem (traceOneStarInt E) l hl
  have cross (w : W) : H (β l) w + H l (β w) = H l w := by
    rw [A.adjoint, A.star_eq_one_sub, map_sub, map_one]
    simp
  have he : H (l + β l) (z + β z) + H (l + β l) (l + β l) / 2 =
      (H l z + H l l / 2) + (H (β l) (β z) + H (β l) (β l) / 2) + (H l z + H l l / 2) := by
    simp only [map_add, _root_.add_apply]
    linear_combination cross z + (cross l) / 2
  have hc : exp (Real.pi * I * (H).riemannForm (β l) l) =
      (stdLattice.semichar (finiteImage γ))⁻¹ :=
    canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit) γ
  change factor H χ (l + β l) (z + β z) / _ = _
  apply (div_eq_iff ?_).2
  swap
  · exact mul_ne_zero (mul_ne_zero (hχ.ne_zero hl) (exp_ne_zero _))
      (mul_ne_zero (hχ.ne_zero hβl) (exp_ne_zero _))
  simp only [factor, hχ.semicharacter l hl (β l) hβl, he, hc, exp_add, ahMultiplier]
  dsimp [l]
  ring

/-- A change of lift by a vector in the physical inverse half-ideal acts on the
coefficient of every section of the descended line by Team C's `ahMultiplier`. -/
theorem coefficient_add_halfIdeal {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (n : ℕ) (s : ∀ x, (signedLine (P.E n)).Fiber x) (γ : Unit → P.E n)
    (hγ : γ () ∈ ((P.halfIdealDenom n : FractionalIdeal (𝓞 (P.E n))⁰ (P.E n)))⁻¹)
    (z : InfinitePlace (P.E n) × Unit → ℂ) :
    let h := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E n) Unit)
    coefficient h s (z + realImage γ) = ahMultiplier γ z * coefficient h s z := by
  let h := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E n) Unit)
  have hl := (CubicalFibreModel.mem_idealLattice_unit_iff_mem_halfIdeal γ).2 hγ
  have he := coefficient_add h s z (mem_realLattice.mpr ⟨γ, hl, rfl⟩)
  simpa only [factor, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E n) Unit),
    ahMultiplier] using he

end Physical

end ERH.VacuumDescent.AppellHumbertLine
