import New.BrumerStark.EisensteinRowDecay

/-!
# Cusp limit of the high weight Hilbert Eisenstein lattice series

We compute the limit on the ray zτ = iy of (39) before the factor Cλ.
The summation is over all nonzero rows modulo the congruence units. The
horizontal summands are identified in that quotient and the other rows
vanish by the Gaussian majorant.
-/

noncomputable section
open NumberField FractionalIdeal Filter
open scoped NumberField nonZeroDivisors Classical Topology
open DedekindZetaZeroFree DedekindZetaZeroFree.Hecke.Theta
open DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.LargeSieve

namespace New.BrumerStark.EisensteinCusp

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "Cl" => ClassGroup (𝓞 F)

private def axisVector (I J : FIˣ) (v : Fˣ) (hv : (v : F) ∈ J.val) : PlaneRow I J :=
  ⟨(0, v), I.val.val.zero_mem, hv, fun he ↦ v.ne_zero (congrArg Prod.snd he)⟩

/-- The genuinely horizontal orbits are parametrized by v mod U with v ∈ J. -/
abbrev AxisCoordinate (U : Subgroup (𝓞 F)ˣ) (J : FIˣ) :=
  {q : RowCoset U // (rowPrincipal U q).val ≤ J.val}

private theorem axisRel_iff (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) (a b : Fˣ)
    (ha : (a : F) ∈ J.val) (hb : (b : F) ∈ J.val) :
    (rowRel U I J).r (axisVector I J a ha) (axisVector I J b hb) ↔
      (QuotientGroup.mk a : RowCoset U) = QuotientGroup.mk b := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨e, he, _, h₂⟩
    refine ⟨e, he, ?_⟩
    apply eq_inv_mul_iff_mul_eq.mpr
    apply Units.ext
    exact (mul_comm _ _).trans h₂.symm
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, by simp [axisVector], ?_⟩
    have heq := eq_inv_mul_iff_mul_eq.mp h
    exact (congrArg Units.val heq).symm.trans (mul_comm _ _)

private def axisOrbit (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) (q : AxisCoordinate U J) :
    Quotient (rowRel U I J) :=
  Quotient.mk _ (axisVector I J q.val.out (spanSingleton_le_iff_mem.mp (by
    change (rowPrincipal U (QuotientGroup.mk q.val.out)).val ≤ J.val
    simpa only [QuotientGroup.out_eq'] using q.property)))

private theorem axisOrbit_mk (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) (v : Fˣ) (hv : (v : F) ∈ J.val) :
    axisOrbit U I J ⟨QuotientGroup.mk v, spanSingleton_le_iff_mem.mpr hv⟩ =
      Quotient.mk _ (axisVector I J v hv) :=
  Quotient.sound ((axisRel_iff _ _ _ _ _ _ _).mpr (QuotientGroup.out_eq' _))

private theorem axisOrbit_inj (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) :
    Function.Injective (axisOrbit U I J) := by
  intro a b h
  apply Subtype.ext
  exact (QuotientGroup.out_eq' a.val).symm.trans
    (((axisRel_iff _ _ _ _ _ _ _).mp (Quotient.exact h)).trans (QuotientGroup.out_eq' b.val))

private theorem axisOrbit_zero (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) (a : AxisCoordinate U J) :
    (axisOrbit U I J a).out.val.1 = 0 := by
  obtain ⟨e, _, he, _⟩ := Quotient.exact (Quotient.out_eq (axisOrbit U I J a)).symm
  simpa [axisVector] using he

def axisEquiv (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) :
    AxisCoordinate U J ≃ {c : Quotient (rowRel U I J) // c.out.val.1 = 0} := by
  let f (a : AxisCoordinate U J) :
      {c : Quotient (rowRel U I J) // c.out.val.1 = 0} :=
    ⟨axisOrbit U I J a, axisOrbit_zero U I J a⟩
  apply Equiv.ofBijective f
  constructor
  · exact fun a b h ↦ axisOrbit_inj U I J (congrArg Subtype.val h)
  · rintro ⟨q, hq⟩
    have hv : q.out.val.2 ≠ 0 := fun he ↦ q.out.property.2.2 (Prod.ext hq he)
    let v := Units.mk0 q.out.val.2 hv
    have hvJ : (v : F) ∈ J.val := q.out.property.2.1
    refine ⟨⟨QuotientGroup.mk v, spanSingleton_le_iff_mem.mpr hvJ⟩, Subtype.ext ?_⟩
    change axisOrbit _ _ _ _ = q
    rw [axisOrbit_mk U I J v hvJ, ← Quotient.out_eq q]
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (Prod.ext hq.symm rfl)

/-- The norm of a congruence unit at odd weight is positive one. -/
theorem unit_norm_one {n : Ideal (𝓞 F)} {k : ℕ} (hk : Odd k) (e : (𝓞 F)ˣ)
    (he : e ∈ cuspUnits n k) : Algebra.norm ℚ ((e : 𝓞 F) : F) = 1 := by
  rw [← Algebra.coe_norm_int]
  have hn := (mem_cuspUnits n k e).mp he |>.2
  exact_mod_cast (hk.pow_inj.mp (hn.trans (one_pow k).symm))

/-- The convention (35) at a = 0 is dictated by the finite modulus. -/
def signedValue {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (r : FIˣ) (a : r.val) : ℂ :=
  if a.val = 0 then
    if h : n = 1 then by subst n; exact (ψ (unitLevelClass F r⁻¹) : ℂ)
    else 0
  else (normSign a.val : ℂ) * rayCharacterOfGroupCharacter F n hn ψ (integralElementIdeal r a)

/-- The extended signed character is bounded on the entire fractional ideal. -/
theorem signedValue_bound {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (r : FIˣ) (a : r.val) : ‖signedValue ψ r a‖ ≤ 1 := by
  unfold signedValue
  split_ifs with ha h
  · subst n
    let m := Nat.card (RayIdealClass F 1 hn)
    have he : (ψ (unitLevelClass F r⁻¹) : ℂ) ^ m = 1 := by
      exact congrArg Units.val (show ψ (unitLevelClass F r⁻¹) ^ m = 1 by
        rw [← map_pow, pow_card_eq_one', map_one])
    exact (Complex.norm_eq_one_of_pow_eq_one he Nat.card_pos.ne').le
  · simp
  · have haN : Algebra.norm ℚ a.val ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
    rw [norm_mul, normSign]
    simp only [Rat.cast_div, Rat.cast_abs, Complex.norm_div, Complex.norm_ratCast,
      Rat.cast_abs, abs_abs]
    simpa [haN] using RayOperations.norm_le_one (rayCharacterOfGroupCharacter F n hn ψ)
      (integralElementIdeal r a)

/-- The signed character is invariant under rescaling by a congruence unit. -/
theorem signedValue_of_unit {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) (r : FIˣ) {a b : r.val} (e : (𝓞 F)ˣ) (he : e ∈ cuspUnits n k)
    (hab : b.val = ((e : 𝓞 F) : F) * a.val) :
    signedValue ψ r a = signedValue ψ r b := by
  have e0 : ((e : 𝓞 F) : F) ≠ 0 := by exact_mod_cast e.ne_zero
  have hI : integralElementIdeal r a = integralElementIdeal r b := by
    apply coeIdeal_injective (K := F)
    dsimp only
    rw [integralElementIdeal_coe, integralElementIdeal_coe]
    congr 1
    exact spanSingleton_eq_spanSingleton.mpr ⟨e, hab.symm⟩
  have hS : normSign b.val = normSign a.val := by
    simp [normSign, hab, map_mul, unit_norm_one hk e he]
  have hz : b.val = 0 ↔ a.val = 0 := by simp [hab, e0]
  simp only [signedValue, hI, hS, hz]


/-- A determinant-one completion of the cusp column with the second column
in the fractional ideals prescribed by (37). -/
structure CuspFrame (F : Type) [Field F] [NumberField F] where
  D : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  α : F
  γ : F
  column_ne : α ≠ 0 ∨ γ ≠ 0
  β : F
  δ : F
  beta_mem : β ∈ (D / contentUnit D α γ column_ne).val
  delta_mem : δ ∈ ((contentUnit D α γ column_ne)⁻¹).val
  det_one : α * δ - β * γ = 1

def frameAt (D : FIˣ) (α γ : F) (h : α ≠ 0 ∨ γ ≠ 0) : CuspFrame F :=
  let hβ := (exists_completion D h).choose_spec
  ⟨D, α, γ, h, (exists_completion D h).choose, hβ.2.choose, hβ.1, hβ.2.choose_spec.1,
    hβ.2.choose_spec.2⟩

namespace CuspFrame

variable (M : CuspFrame F)
abbrev B : FIˣ := contentUnit M.D M.α M.γ M.column_ne
abbrev H : FIˣ := M.D / M.B

/-- The first old coordinate a = uδ − vγ on the transformed plane. -/
def first (r : FIˣ) (p : PlaneRow (r * M.B) (r * M.H)) : r.val :=
  ((rowEquiv M.D M.column_ne r M.beta_mem M.delta_mem M.det_one).symm
    (⟨p.val.1, p.property.1⟩, ⟨p.val.2, by
      change p.val.2 ∈ (r * M.D / M.B).val
      rw [div_eq_mul_inv, mul_assoc]
      exact p.property.2.1⟩)).1

theorem first_val (r : FIˣ) (p : PlaneRow (r * M.B) (r * M.H)) :
    (M.first r p).val = p.val.1 * M.δ - p.val.2 * M.γ := rfl

variable [IsTotallyReal F]

/-- The physical summand of (39) descends to row orbits; both the signed
ideal character and the parallel weight are evaluated before the quotient. -/
def summand {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) (r : FIˣ) (y : ℝ) :
    Quotient (rowRel (cuspUnits n k) (r * M.B) (r * M.H)) → ℂ :=
  Quotient.lift (fun p ↦ signedValue ψ r (M.first r p) * diagonalTerm k y p.val) (by
    rintro a b ⟨e, he, h₁, h₂⟩
    have hab : (M.first r b).val = ((e : 𝓞 F) : F) * (M.first r a).val := by
      rw [first_val, first_val, h₁, h₂]; ring
    rw [signedValue_of_unit ψ hk r e he hab]
    congr 1
    rw [show b.val = (((e : 𝓞 F) : F) * a.val.1, ((e : 𝓞 F) : F) * a.val.2) from Prod.ext h₁ h₂,
      diagonalTerm_unit _ _ a.val _ (unit_norm_one hk e he)])

private theorem summand_out {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) (r : FIˣ) (y : ℝ) (q : Quotient (rowRel (cuspUnits n k) (r*M.B) (r*M.H))) :
    M.summand ψ hk r y q = signedValue ψ r (M.first r q.out) * diagonalTerm k y q.out.val :=
  (congrArg (M.summand ψ hk r y) (Quotient.out_eq q)).symm

private def axisFirst (U : Subgroup (𝓞 F)ˣ) (r : FIˣ) (a : AxisCoordinate U (r*M.H)) : r.val :=
  M.first r (axisVector _ _ a.val.out (spanSingleton_le_iff_mem.mp (by
    change (rowPrincipal U (QuotientGroup.mk a.val.out)).val ≤ _
    simpa only [QuotientGroup.out_eq'] using a.property)))

/-- Evaluation on an actual cusp frame, along the diagonal vertical ray. -/
def diagonalSeries {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) (y : ℝ) : ℂ :=
  ∑ c : Cl, (FractionalIdeal.absNorm (wideRep F c).val : ℂ)^k *
    ∑' q, M.summand ψ hk (wideRep F c) y q

private def axisTerm {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (k : ℕ) (r : FIˣ) (a : AxisCoordinate (cuspUnits n k) (r*M.H)) : ℂ :=
  signedValue ψ r (M.axisFirst (cuspUnits n k) r a) *
    ((Algebra.norm ℚ (a.val.out : F) : ℚ) : ℂ)⁻¹ ^ k

private theorem tendsto_component {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) (hk' : 2 < k) (r : FIˣ) :
    Tendsto (fun y : ℝ ↦ ∑' q, M.summand ψ hk r y q) atTop (𝓝 (∑' a, M.axisTerm ψ k r a)) := by
  let U := cuspUnits n k
  let T := Quotient (rowRel U (r*M.B) (r*M.H))
  let s : Set T := {q | q.out.val.1 = 0}
  let w (q : T) := signedValue ψ r (M.first r q.out)
  have hw : ∀ q, ‖w q‖ ≤ 1 := fun _ ↦ signedValue_bound _ _ _
  have hlim := tendsto_nonhorizontal n hn hk' (r*M.B) (r*M.H) w hw
  have he (y : ℝ) (hy : 1 ≤ y) :
      ∑' q, M.summand ψ hk r y q = (∑' a, M.axisTerm ψ k r a) +
      ∑' q : {q : T // q.out.val.1 ≠ 0}, w q.val * diagonalTerm k y q.val.out.val := by
    have hS : Summable (M.summand ψ hk r y) :=
      (summable_diagonal n hn hk' (r*M.B) (r*M.H) w hw hy).of_norm.congr
        (fun q ↦ (M.summand_out ψ hk r y q).symm)
    rw [← hS.tsum_subtype_add_tsum_subtype_compl s]
    congr 1
    · refine ((axisEquiv U (r*M.B) (r*M.H)).tsum_eq (fun q : s ↦ M.summand ψ hk r y q.val)).symm.trans ?_
      apply tsum_congr
      intro a
      change signedValue ψ r (M.axisFirst U r a) * diagonalTerm k y (0,(a.val.out : F)) = _
      rw [diagonalTerm_horizontal]
      rfl
    · apply tsum_congr
      intro q
      exact M.summand_out ψ hk r y q.val
  apply Filter.Tendsto.congr' (f₁ := fun y : ℝ ↦ (∑' a, M.axisTerm ψ k r a) + _) ?_
  · simpa using tendsto_const_nhds.add hlim
  · exact (eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ (he y hy).symm


private def axisByClass (U : Subgroup (𝓞 F)ˣ) :
    (Σ c : Cl, AxisCoordinate U (wideRep F c * M.H)) ≃ HorizontalRow U M.H where
  toFun x := ⟨(x.1, x.2.val), x.2.property⟩
  invFun x := ⟨x.val.1, x.val.2, x.property⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

private def weightedAxis {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (k : ℕ) (p : HorizontalRow (cuspUnits n k) M.H) : ℂ :=
  (FractionalIdeal.absNorm (wideRep F p.val.1).val : ℂ)^k *
    M.axisTerm ψ k (wideRep F p.val.1) ⟨p.val.2, p.property⟩

omit [IsTotallyReal F] in
private theorem axisFirst_eq (U : Subgroup (𝓞 F)ˣ) (p : HorizontalRow U M.H) :
    M.axisFirst U (wideRep F p.val.1) ⟨p.val.2, p.property⟩ = originalFirst M.D M.column_ne p := by
  apply Subtype.ext
  change 0 * M.δ - (coordinate p : F) * M.γ = -((coordinate p : F) * M.γ)
  ring

private theorem tendsto_of_axis {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) (hk' : 2 < k) {L : ℂ} (h : HasSum (M.weightedAxis ψ k) L) :
    Tendsto (M.diagonalSeries ψ hk) atTop (𝓝 L) := by
  let U := cuspUnits n k
  have hSigma := ((M.axisByClass U).hasSum_iff).mpr h
  have hL := hSigma.tsum_eq
  rw [hSigma.summable.tsum_sigma, tsum_fintype] at hL
  change ∑ c : Cl, ∑' a, (FractionalIdeal.absNorm (wideRep F c).val : ℂ)^k *
    M.axisTerm ψ k (wideRep F c) a = L at hL
  simp only [tsum_mul_left] at hL
  rw [← hL]
  exact tendsto_finsetSum _ fun c _ ↦ (M.tendsto_component ψ hk hk' (wideRep F c)).const_mul _

/-- The raw cusp constant for the physical lattice series in (39) when γ ≠ 0.
The character value at the cusp ideal automatically removes the ramified cusps. -/
theorem tendsto_diagonalSeries {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (hγ : M.γ ≠ 0) {k : ℕ} (hk : Odd k) (hk' : 2 < k) :
    let η := rayCharacterOfGroupCharacter F n hn ψ
    Tendsto (M.diagonalSeries ψ hk) atTop (𝓝
      (((normSign (-M.γ) / (FractionalIdeal.absNorm M.H.val)^k : ℚ) : ℂ) *
        η (cuspIdeal M.D M.column_ne) *
        (idealCoefficientLSeries η k * ((cuspUnits n k).index : ℂ)))) := by
  intro η
  apply M.tendsto_of_axis ψ hk hk'
  apply (hasSum_horizontal_odd (α := M.α) M.D hγ hn η hk (by omega)).congr_fun
  intro p
  have ha : (originalFirst M.D M.column_ne p).val ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (coordinate p).ne_zero hγ)
  simp only [weightedAxis, axisTerm, axisFirst_eq, signedValue, ha, ite_false]
  push_cast
  unfold coordinate
  ring

/-- At γ = 0 and nontrivial finite modulus the exceptional value in (35) vanishes. -/
theorem tendsto_diagonalSeries_zero {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (hγ : M.γ = 0) (hn' : n ≠ 1) {k : ℕ} (hk : Odd k) (hk' : 2 < k) :
    Tendsto (M.diagonalSeries ψ hk) atTop (𝓝 0) := by
  apply M.tendsto_of_axis ψ hk hk'
  apply hasSum_zero.congr_fun
  intro p
  have ha : (M.axisFirst (cuspUnits n k) (wideRep F p.val.1) ⟨p.val.2, p.property⟩).val = 0 := by
    change 0 * M.δ - _ * M.γ = 0
    exact (congrArg (fun t : F ↦ 0 * M.δ - (coordinate p : F) * t) hγ).trans (by ring)
  simp only [weightedAxis, axisTerm, signedValue, ha, ite_true, hn', dite_false, zero_mul, mul_zero]

/-- At γ = 0 and finite modulus one, the exceptional character convention in
(35) gives ψ(H), with the sign of each field norm supplied by total oddness. -/
theorem tendsto_diagonalSeries_unitLevel (ψ : RayIdealClass F 1 one_ne_zero →* ℂˣ)
    (hodd : ∀ v : Fˣ, (ψ (unitLevelClass F (toPrincipalIdeal (𝓞 F) F v)) : ℂ) =
      (normSign (v : F) : ℂ))
    (hγ : M.γ = 0) {k : ℕ} (hk : Odd k) (hk' : 2 < k) :
    let η := rayCharacterOfGroupCharacter F 1 one_ne_zero ψ
    Tendsto (M.diagonalSeries ψ hk) atTop (𝓝
      (((ψ (unitLevelClass F M.H) : ℂ) / (FractionalIdeal.absNorm M.H.val : ℂ)^k) *
        (idealCoefficientLSeries η k * ((cuspUnits (1 : Ideal (𝓞 F)) k).index : ℂ)))) := by
  intro η
  apply M.tendsto_of_axis ψ hk hk'
  apply (hasSum_horizontal_unitLevel ψ hodd M.H hk (by omega)).congr_fun
  intro p
  have ha : (M.axisFirst (cuspUnits 1 k) (wideRep F p.val.1) ⟨p.val.2, p.property⟩).val = 0 := by
    change 0 * M.δ - _ * M.γ = 0
    exact (congrArg (fun t : F ↦ 0 * M.δ - (coordinate p : F) * t) hγ).trans (by ring)
  simp only [weightedAxis, axisTerm, signedValue, ha, ite_true, dite_true, coordinate]
  push_cast
  ring

end CuspFrame
end New.BrumerStark.EisensteinCusp
