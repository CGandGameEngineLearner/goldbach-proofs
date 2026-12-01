import New.BrumerStark.EisensteinLatticeSlash
import New.Congruences.FirstOrder.SmoothingRoots

/-!
# The fractional period lattices of the Hilbert Eisenstein sum

In the nonhorizontal part of (35) the first coordinate a is nonzero.
The ratio b/a is invariant under diagonal congruence units, and for
fixed a ranges over precisely rD/(a). This identifies the summand to
which to apply the Lipschitz Fourier formula, with its original sign.
-/

noncomputable section
open NumberField FractionalIdeal
open scoped NumberField nonZeroDivisors Classical
open DedekindZetaZeroFree.AbelianQuotient

namespace New.BrumerStark.EisensteinCusp

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "Emb" => F →+* ℝ

/-- A first coordinate modulo U, together with its invariant slope b/a. -/
def SlopeRow (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) :=
  {p : RowCoset U × F // (rowPrincipal U p.1).val ≤ I.val ∧ p.2 ∈ (J / rowPrincipal U p.1).val}

theorem mem_slope_iff (J : FIˣ) (a : Fˣ) (s : F) :
    s ∈ (J / toPrincipalIdeal (𝓞 F) F a).val ↔ s * a.val ∈ J.val := by
  rw [← spanSingleton_le_iff_mem, Units.val_div_eq_div_val, FractionalIdeal.le_div_iff_mul_le
    (toPrincipalIdeal (𝓞 F) F a).ne_zero, coe_toPrincipalIdeal, ← map_mul, spanSingleton_le_iff_mem]

private def slopeVector (I J : FIˣ) (a : Fˣ) (s : F) (ha : a.val ∈ I.val)
    (hs : s * a.val ∈ J.val) : PlaneRow I J :=
  ⟨(a.val, s * a.val), ha, hs, fun h ↦ a.ne_zero (congrArg Prod.fst h)⟩

private theorem slopeVector_rel (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) (a b : Fˣ) (s t : F)
    (ha : a.val ∈ I.val) (hb : b.val ∈ I.val) (hs : s * a.val ∈ J.val) (ht : t * b.val ∈ J.val) :
    (rowRel U I J).r (slopeVector I J a s ha hs) (slopeVector I J b t hb ht) ↔
      (QuotientGroup.mk a : RowCoset U) = QuotientGroup.mk b ∧ s = t := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨e,he,h₁,h₂⟩
    change b.val = ((e : 𝓞 F) : F) * a.val at h₁
    change t * b.val = ((e : 𝓞 F) : F) * (s * a.val) at h₂
    refine ⟨⟨e, he, eq_inv_mul_iff_mul_eq.mpr (Units.ext ((mul_comm _ _).trans h₁.symm))⟩, ?_⟩
    apply mul_right_cancel₀ b.ne_zero
    exact (show s * b.val = ((e : 𝓞 F) : F) * (s * a.val) by rw [h₁]; ring).trans h₂.symm
  · rintro ⟨⟨e,he,heq⟩, rfl⟩
    have h₁ : b.val = ((e : 𝓞 F) : F) * a.val :=
      (congrArg Units.val (eq_inv_mul_iff_mul_eq.mp heq)).symm.trans (mul_comm _ _)
    exact ⟨e, he, h₁, by change s * b.val = _ * (s * a.val); rw [h₁]; ring⟩

private theorem slope_out (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) (p : SlopeRow U I J) :
    p.val.1.out.val ∈ I.val ∧ p.val.2 * p.val.1.out.val ∈ J.val := by
  have h : toPrincipalIdeal (𝓞 F) F p.val.1.out = rowPrincipal U p.val.1 :=
    congrArg (rowPrincipal U) (QuotientGroup.out_eq' p.val.1)
  exact ⟨spanSingleton_le_iff_mem.mp (by rw [← coe_toPrincipalIdeal, h]; exact p.property.1),
    (mem_slope_iff _ _ _).mp (h.symm ▸ p.property.2)⟩

private def slopeOrbit (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) (p : SlopeRow U I J) :
    Quotient (rowRel U I J) := Quotient.mk _
      (slopeVector I J p.val.1.out p.val.2 (slope_out U I J p).1 (slope_out U I J p).2)

private theorem slopeOrbit_first_ne_zero (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) (p : SlopeRow U I J) :
    (slopeOrbit U I J p).out.val.1 ≠ 0 := by
  obtain ⟨e, _, h₁, _⟩ := Quotient.exact (Quotient.out_eq (slopeOrbit U I J p)).symm
  rw [h₁]
  exact mul_ne_zero (by exact_mod_cast e.ne_zero) p.val.1.out.ne_zero

/-- The pairs with nonzero first coordinate are exactly the period translates
for first-coordinate orbits. Every slope in the fractional period lattice
occurs once. -/
def slopeEquiv (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) :
    SlopeRow U I J ≃ {q : Quotient (rowRel U I J) // q.out.val.1 ≠ 0} := by
  let f (p : SlopeRow U I J) :
      {q : Quotient (rowRel U I J) // q.out.val.1 ≠ 0} := ⟨slopeOrbit U I J p, slopeOrbit_first_ne_zero U I J p⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have e := (slopeVector_rel U I J _ _ _ _ _ _ _ _).mp (Quotient.exact (congrArg Subtype.val h))
    exact Subtype.ext (Prod.ext ((QuotientGroup.out_eq' a.val.1).symm.trans
      (e.1.trans (QuotientGroup.out_eq' b.val.1))) e.2)
  · rintro ⟨q,hq⟩
    let a := Units.mk0 q.out.val.1 hq
    let s := q.out.val.2 / q.out.val.1
    have hs : s * a.val = q.out.val.2 := div_mul_cancel₀ _ hq
    have ha : a.val ∈ I.val := q.out.property.1
    have ht : s * a.val ∈ J.val := hs.symm ▸ q.out.property.2.1
    let p : SlopeRow U I J := ⟨(QuotientGroup.mk a, s), spanSingleton_le_iff_mem.mpr ha, (mem_slope_iff J a s).mpr ht⟩
    refine ⟨p, Subtype.ext ?_⟩
    change slopeOrbit U I J p = q
    calc
      _ = Quotient.mk _ (slopeVector I J a s ha ht) :=
        Quotient.sound ((slopeVector_rel U I J _ _ _ _ _ _ _ _).mpr ⟨QuotientGroup.out_eq' _, rfl⟩)
      _ = Quotient.mk _ q.out := congrArg _ (Subtype.ext (Prod.ext rfl hs))
      _ = q := Quotient.out_eq _

/-- Taking the actual second coordinate instead of the slope parametrizes
each nonhorizontal orbit exactly once after choosing the first coordinate. -/
def coordinatePairEquiv (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) :
    AxisCoordinate U I × J.val ≃ {q : Quotient (rowRel U I J) // q.out.val.1 ≠ 0} := by
  have mem (a : AxisCoordinate U I) (b : F) :
      b ∈ (J/rowPrincipal U a.val).val ↔ b*a.val.out.val ∈ J.val := by
    have he : toPrincipalIdeal (𝓞 F) F a.val.out = rowPrincipal U a.val :=
      congrArg (rowPrincipal U) (QuotientGroup.out_eq' a.val)
    rw [← he,mem_slope_iff]
  let e : AxisCoordinate U I × J.val ≃ SlopeRow U I J := {
    toFun q := ⟨(q.1.val,q.2.val/q.1.val.out.val),q.1.property,
      (mem q.1 _).mpr (by rw [div_mul_cancel₀ _ q.1.val.out.ne_zero]; exact q.2.property)⟩
    invFun q := (⟨q.val.1,q.property.1⟩,⟨q.val.2*q.val.1.out.val,(mem ⟨_,q.property.1⟩ _).mp q.property.2⟩)
    left_inv q := Prod.ext rfl (Subtype.ext (div_mul_cancel₀ _ q.1.val.out.ne_zero))
    right_inv q := Subtype.ext (Prod.ext rfl (mul_div_cancel_right₀ _ q.val.1.out.ne_zero)) }
  exact e.trans (slopeEquiv U I J)

theorem coordinatePairEquiv_mk (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ)
    (a : AxisCoordinate U I) (b : J.val) (ha : a.val.out.val ∈ I.val) :
    ((coordinatePairEquiv U I J) (a,b)).val =
      Quotient.mk (rowRel U I J) ⟨(a.val.out.val,b.val),ha,b.property,
        fun h ↦ a.val.out.ne_zero (congrArg Prod.fst h)⟩ := by
  apply congrArg (Quotient.mk (rowRel U I J))
  apply Subtype.ext
  exact Prod.ext rfl (div_mul_cancel₀ _ a.val.out.ne_zero)

/-- The factor depending on the first coordinate after setting s = b/a. -/
theorem latticeTerm_slope [IsTotallyReal F] (k : ℕ) (z : Emb → ℂ) (a s : F) :
    latticeTerm k z (a, s * a) = ((Algebra.norm ℚ a : ℂ)⁻¹)^k *
      latticeTerm k z (1, s) := by
  have he (τ : Emb) : (τ a : ℂ) * z τ + τ (s*a) = (τ a : ℂ) * (z τ + τ s) := by
    simp only [map_mul, Complex.ofReal_mul]
    ring
  simp only [latticeTerm, he, Finset.prod_mul_distrib, Gaussian.prod_emb, map_one, Complex.ofReal_one,
    one_mul, mul_inv_rev, mul_pow]
  rw [mul_comm]

private def firstPeriodEquiv (U : Subgroup (𝓞 F)ˣ) (r J : FIˣ) :
    (Σ a : AxisCoordinate U r, (J / rowPrincipal U a.val).val) ≃ SlopeRow U r J where
  toFun x := ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
  invFun x := ⟨⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

/-- The periodization of a single archimedean kernel over an additive fractional ideal. -/
def periodSeries (k : ℕ) (J : FIˣ) (z : Emb → ℂ) : ℂ := ∑' s : J.val, latticeTerm k z (1, s.val)

/-- Signed first-coordinate character and norm factor for the period series. -/
def firstWeight {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) (k : ℕ) (r : FIˣ) (a : AxisCoordinate (cuspUnits n k) r) : ℂ :=
  let x := a.val.out
  let hx : x.val ∈ r.val := spanSingleton_le_iff_mem.mp (by
    change (rowPrincipal (cuspUnits n k) (QuotientGroup.mk x)).val ≤ r.val
    simpa only [QuotientGroup.out_eq', x] using a.property)
  signedValue ψ r ⟨x.val, hx⟩ * ((Algebra.norm ℚ x.val : ℂ)⁻¹)^k

/-- The entire nonhorizontal part of (35) in one wide class. The quotient
by congruence units acts only on the first-coordinate index. -/
theorem hasSum_first_ne_zero [IsTotallyReal F] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (hk' : 2 < k) (r D : FIˣ) {z : Emb → ℂ}
    (hz : ∀ τ, 0 < (z τ).im) :
    HasSum (fun a : AxisCoordinate (cuspUnits n k) r ↦ firstWeight ψ k r a *
      periodSeries k (r*D / rowPrincipal (cuspUnits n k) a.val) z)
      (∑' q : {q : Quotient (rowRel (cuspUnits n k) r (r*D)) // q.out.val.1 ≠ 0}, latticeSummand ψ hk r D z q.val) := by
  let U := cuspUnits n k
  let Q := Quotient (rowRel U r (r*D))
  let e := (firstPeriodEquiv U r (r*D)).trans (slopeEquiv U r (r*D))
  let f (q : {q : Q // q.out.val.1 ≠ 0}) := latticeSummand ψ hk r D z q.val
  have hf := (summable_analyticAt_latticeSummand ψ hk hk' r D hz).1.of_norm.subtype
    (fun q : Q ↦ q.out.val.1 ≠ 0)
  have hs : Summable (fun x ↦ f (e x)) := e.summable_iff.mpr hf
  apply HasSum.sigma (e.hasSum_iff.mpr hf.hasSum)
  intro a
  apply (hs.sigma_factor a).hasSum_iff.mpr
  rw [periodSeries, ← tsum_mul_left]
  apply tsum_congr
  intro s
  change signedValue ψ r _ * latticeTerm k z (a.val.out.val, s.val * a.val.out.val) = _
  rw [latticeTerm_slope, ← mul_assoc]
  rfl

/-- For the original first coordinate the signed factor is independent of
the generator. After multiplying by N(r)^k it is ψ(m)/N(m)^k, where
m = (a)/r. -/
theorem firstWeight_ideal [IsTotallyReal F] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (p : HorizontalRow (cuspUnits n k) 1) :
    let r := wideRep F p.val.1
    let a : AxisCoordinate (cuspUnits n k) r := ⟨p.val.2, by simpa using p.property⟩
    (FractionalIdeal.absNorm r.val : ℂ)^k * firstWeight ψ k r a =
      rayCharacterOfGroupCharacter F n hn ψ (rowIdeal p).val / (Ideal.absNorm (rowIdeal p).val : ℂ)^k := by
  intro r a
  let x := coordinate p
  have hx : (x : F) ∈ r.val := by simpa [x, r] using coordinate_mem p
  have hspan : toPrincipalIdeal (𝓞 F) F x = FractionalIdeal.mk0 F (rowIdeal p) * r := by
    simpa [x,r] using (coordinate_span p).trans (rowIdeal_spec p).symm
  have hi : DedekindZetaZeroFree.Hecke.Theta.integralElementIdeal r ⟨x.val,hx⟩ = (rowIdeal p).val := by
    apply coeIdeal_injective (K := F)
    dsimp only
    rw [DedekindZetaZeroFree.Hecke.Theta.integralElementIdeal_coe, ← coe_toPrincipalIdeal, hspan,
      Units.val_mul, FractionalIdeal.coe_mk0, mul_inv_cancel_right₀ r.ne_zero]
  have hN : |Algebra.norm ℚ x.val| = Ideal.absNorm (rowIdeal p).val * FractionalIdeal.absNorm r.val := by
    simpa [x,r] using coordinate_norm p
  have hR := FractionalIdeal.absNorm_eq_zero_iff.not.mpr r.ne_zero
  have scalar : FractionalIdeal.absNorm r.val ^ k *
      (normSign x.val / Algebra.norm ℚ x.val ^ k) = 1 / (Ideal.absNorm (rowIdeal p).val : ℚ)^k := by
    rw [sign_div_norm_pow x hk, hN, mul_pow]
    field_simp
  change _ * (signedValue ψ r ⟨x.val,hx⟩ * _) = _
  rw [signedValue, ite_eq_right x.ne_zero, hi]
  have sc := congrArg ((↑) : ℚ → ℂ) scalar
  push_cast at sc
  change _ * ((_ * _) * (Algebra.norm ℚ x.val : ℂ)⁻¹^k) = _
  rw [inv_pow]
  linear_combination (rayCharacterOfGroupCharacter F n hn ψ (rowIdeal p).val) * sc

private def byFirstClass (U : Subgroup (𝓞 F)ˣ) :
    (Σ c : ClassGroup (𝓞 F), AxisCoordinate U (wideRep F c)) ≃ HorizontalRow U 1 where
  toFun x := ⟨(x.1, x.2.val), by simpa using x.2.property⟩
  invFun x := ⟨x.val.1, x.val.2, by simpa using x.property⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

private theorem hasSum_from_firstOrbits (U : Subgroup (𝓞 F)ˣ) [Finite ((𝓞 F)ˣ ⧸ U)]
    (g : (Ideal (𝓞 F))⁰ → ℂ) {b : ℂ}
    (h : HasSum (fun p : HorizontalRow U 1 ↦ g (rowIdeal p)) b) :
    HasSum (fun m ↦ (U.index : ℂ) * g m) b := by
  let e := horizontalEquiv U (1 : FIˣ)
  let G (x : (Ideal (𝓞 F))⁰ × ((𝓞 F)ˣ ⧸ U)) := g x.1
  have hp : HasSum G b := (e.hasSum_iff (f := G)).mp h
  let _ := Fintype.ofFinite ((𝓞 F)ˣ ⧸ U)
  have hcard : Fintype.card ((𝓞 F)ˣ ⧸ U) = U.index := Nat.card_eq_fintype_card.symm
  apply hp.prod_fiberwise
  intro m
  simpa only [G, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] using
    (hasSum_fintype (fun _ : (𝓞 F)ˣ ⧸ U ↦ g m))

theorem firstPeriodIdeal (U : Subgroup (𝓞 F)ˣ) (p : HorizontalRow U 1) (D : FIˣ) :
    (wideRep F p.val.1 * D) / rowPrincipal U p.val.2 =
      D / FractionalIdeal.mk0 F (rowIdeal p) := by
  rw [← rowIdeal_spec, mul_one, mul_comm (wideRep F p.val.1)]
  exact mul_div_mul_right_eq_div _ _ _

/-- Terms with nonzero first coordinate in the wide-class sum (34), now
indexed by integral ideals m. Their translation lattice is D/m. -/
theorem hasSum_idealPeriods [IsTotallyReal F] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (hk' : 2 < k) (D : FIˣ) {z : Emb → ℂ}
    (hz : ∀ τ, 0 < (z τ).im) :
    HasSum (fun m : (Ideal (𝓞 F))⁰ ↦ ((cuspUnits n k).index : ℂ) *
      (rayCharacterOfGroupCharacter F n hn ψ m.val / (Ideal.absNorm m.val : ℂ)^k *
        periodSeries k (D / FractionalIdeal.mk0 F m) z))
      (∑ c : ClassGroup (𝓞 F), (FractionalIdeal.absNorm (wideRep F c).val : ℂ)^k *
        ∑' q : {q : Quotient (rowRel (cuspUnits n k) (wideRep F c) (wideRep F c*D)) // q.out.val.1 ≠ 0},
          latticeSummand ψ hk (wideRep F c) D z q.val) := by
  let U := cuspUnits n k
  let e := byFirstClass (F := F) U
  let g (m : (Ideal (𝓞 F))⁰) := rayCharacterOfGroupCharacter F n hn ψ m.val /
    (Ideal.absNorm m.val : ℂ)^k * periodSeries k (D / FractionalIdeal.mk0 F m) z
  let f (p : HorizontalRow U 1) := g (rowIdeal p)
  have hcomp (c : ClassGroup (𝓞 F)) := (hasSum_first_ne_zero ψ hk hk' (wideRep F c) D hz).mul_left
    ((FractionalIdeal.absNorm (wideRep F c).val : ℂ)^k)
  have hσ := New.OddPart.Shintani.hasSum_sigma_of_fintype (f := fun x ↦ f (e x))
    (fun c ↦ (hcomp c).congr_fun (fun a ↦ by
      let p := e ⟨c,a⟩
      have h := firstWeight_ideal ψ hk p
      have hp := firstPeriodIdeal U p D
      symm
      change _ * (firstWeight ψ k (wideRep F c) a * periodSeries k _ z) = g (rowIdeal p)
      rw [← mul_assoc, show (FractionalIdeal.absNorm (wideRep F c).val : ℂ)^k *
        firstWeight ψ k (wideRep F c) a = _ from h]
      change _ * periodSeries k ((wideRep F p.val.1*D) / rowPrincipal U p.val.2) z = _
      rw [hp]))
  have hrow := (e.hasSum_iff (f := f)).mp hσ
  let _ := finite_cuspUnits_quotient n hn k
  exact hasSum_from_firstOrbits U g hrow

/-- The part with a = 0 is independent of the point of evaluation. -/
def zeroFirstSeries [IsTotallyReal F] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (D : FIˣ) : ℂ :=
  ∑ c : ClassGroup (𝓞 F), (FractionalIdeal.absNorm (wideRep F c).val : ℂ)^k *
    ∑' q : {q : Quotient (rowRel (cuspUnits n k) (wideRep F c) (wideRep F c*D)) // q.out.val.1 = 0},
      latticeSummand ψ hk (wideRep F c) D (fun _ ↦ Complex.I) q.val

/-- The unfolded original series as the zero-first-coordinate contribution
plus the periodized archimedean kernels over D/m with ideal-character weights. -/
theorem latticeSeries_eq_idealPeriods [IsTotallyReal F] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (hk' : 2 < k) (D : FIˣ) {z : Emb → ℂ}
    (hz : ∀ τ, 0 < (z τ).im) :
    latticeSeries ψ hk D z = zeroFirstSeries ψ hk D + ((cuspUnits n k).index : ℂ) *
      ∑' m : (Ideal (𝓞 F))⁰, rayCharacterOfGroupCharacter F n hn ψ m.val / (Ideal.absNorm m.val : ℂ)^k *
        periodSeries k (D / FractionalIdeal.mk0 F m) z := by
  rw [← tsum_mul_left, (hasSum_idealPeriods ψ hk hk' D hz).tsum_eq, zeroFirstSeries, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  let r := wideRep F c
  let Q := Quotient (rowRel (cuspUnits n k) r (r*D))
  let A : Set Q := {q | q.out.val.1 = 0}
  rw [← mul_add, ← (summable_analyticAt_latticeSummand ψ hk hk' r D hz).1.of_norm.tsum_subtype_add_tsum_subtype_compl A]
  congr 2
  apply tsum_congr
  intro q
  have hq := q.property
  change q.val.out.val.1 = 0 at hq
  have he (w : Emb → ℂ) : latticeSummand ψ hk r D w q.val =
      signedValue ψ r ⟨q.val.out.val.1, q.val.out.property.1⟩ * latticeTerm k w q.val.out.val :=
    congrArg (latticeSummand ψ hk r D w) (Quotient.out_eq q.val).symm
  change latticeSummand ψ hk r D z q.val = latticeSummand ψ hk r D (fun _ ↦ Complex.I) q.val
  simp only [he, latticeTerm, hq, map_zero, Complex.ofReal_zero, zero_mul, zero_add]

end New.BrumerStark.EisensteinCusp
