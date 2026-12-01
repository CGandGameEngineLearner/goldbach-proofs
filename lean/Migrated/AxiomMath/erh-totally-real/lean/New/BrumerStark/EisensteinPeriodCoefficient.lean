import New.BrumerStark.EisensteinRowPeriods
import New.BrumerStark.EisensteinFourierIntegral
import New.BrumerStark.HilbertFourierUniqueness
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Fourier coefficient of a fractional-ideal periodization

The lattice in the row decomposition of (35) is J = D/m. The fundamental
parallelotope below belongs to that actual ideal, and the frequency belongs
to its trace dual. Lebesgue volume is N(J) √|disc F|.
-/

noncomputable section

open NumberField FractionalIdeal Module MeasureTheory Set Complex Real
open scoped NumberField nonZeroDivisors Classical FourierTransform ENNReal
open DedekindZetaZeroFree.AbelianQuotient.Theta

namespace New.BrumerStark.EisensteinCusp

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "Emb" => F →+* ℝ

/-- Real places as the real ring embeddings used in (35). -/
def realPlaceEmbedding : V ≃ Emb where
  toFun v := InfinitePlace.embedding_of_isReal v.property
  invFun τ := ⟨InfinitePlace.mk (Complex.ofRealHom.comp τ), IsTotallyReal.isReal _⟩
  left_inv v := by
    apply Subtype.ext
    change InfinitePlace.mk _ = v.val
    rw [← InfinitePlace.mk_embedding v.val]
    congr 1
    ext a
    exact InfinitePlace.embedding_of_isReal_apply v.property a
  right_inv τ := by
    ext a
    apply Complex.ofReal_injective
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal
      (IsTotallyReal.complexEmbedding_isReal _)]
    rfl

/-- The real basis of J obtained from its integral basis in the Minkowski space. -/
def periodBasis (J : FIˣ) : Basis (Free.ChooseBasisIndex ℤ J) ℝ (V → ℝ) :=
  (Pi.basisFun ℝ _).map (idealPeriodCoordinates F J).toLinearEquiv

private theorem periodBasis_repr (J : FIˣ) (x : V → ℝ) (i : Free.ChooseBasisIndex ℤ J) :
    (periodBasis J).repr x i = (idealPeriodCoordinates F J).symm x i := by
  simp [periodBasis, Basis.map_repr]

private abbrev periods (J : FIˣ) := (Submodule.span ℤ (range (periodBasis J))).toAddSubgroup

private theorem mem_periods_iff (J : FIˣ) (x : V → ℝ) :
    x ∈ periods J ↔ ∃ m : Free.ChooseBasisIndex ℤ J → ℤ,
      idealPeriodCoordinates F J (fun i ↦ (m i : ℝ)) = x := by
  change x ∈ Submodule.span ℤ (range (periodBasis J)) ↔ _
  rw [Basis.mem_span_iff_repr_mem]
  simp only [periodBasis_repr, Set.mem_range]
  constructor
  · intro h
    choose m hm using h
    exact ⟨m, (idealPeriodCoordinates F J).eq_symm_apply.mp (funext hm)⟩
  · rintro ⟨m,rfl⟩
    exact fun i ↦ ⟨m i, by simp⟩

private def periodEquiv (J : FIˣ) : J.val ≃ periods J := by
  let f (s : J.val) : periods J := ⟨(mixedEmbedding F s.val).1,
    (mem_periods_iff J _).mpr (exists_integral_periodCoordinates F J s.property)⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    let v : V := ⟨Classical.arbitrary _, IsTotallyReal.isReal _⟩
    exact Subtype.ext ((InfinitePlace.embedding_of_isReal v.property).injective
      (congrFun (congrArg Subtype.val h) v))
  · intro l
    obtain ⟨m,hm⟩ := (mem_periods_iff J _).mp l.property
    obtain ⟨a,ha,he⟩ := idealPeriodCoordinates_integral F J m
    exact ⟨⟨a,ha⟩, Subtype.ext (he.symm.trans hm)⟩

/-- Inverse powers of sufficiently high degree are summable on the
embedded fractional Fourier lattice. -/
theorem exists_summable_frequency_power (J : FIˣ) :
    ∃ m : ℕ, Summable (fun ξ : J.val ↦ (‖(mixedEmbedding F ξ.val).1‖^m)⁻¹) := by
  let L := Submodule.span ℤ (range (periodBasis J))
  let m := Module.finrank ℤ L + 1
  let e : J.val ≃ L := periodEquiv J
  have hm : -(m : ℝ) < -(Module.finrank ℤ L : ℝ) := by simp [m]
  have hs := e.summable_iff.mpr (ZLattice.summable_norm_rpow L _ hm)
  refine ⟨m,hs.congr fun ξ ↦ ?_⟩
  change ‖(mixedEmbedding F ξ.val).1‖^(-(m:ℝ)) = _
  rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]

private theorem phase_dual (J : FIˣ) (ξ : (traceDualIdealUnit F J).val) (l : periods J) :
    periodPhase (mixedEmbedding F ξ.val).1 l.val = 1 := by
  obtain ⟨m, hm⟩ := (mem_periods_iff J _).mp l.property
  rw [periodPhase, ← hm, ← dot_traceFrequency]
  let t : ℤ := ∑ i, traceFrequency F J ξ i * m i
  have ht : ∑ i, (traceFrequency F J ξ i : ℝ) * (m i : ℝ) = (t : ℝ) := by simp [t]
  rw [ht, Real.fourierChar_apply]
  have h := Complex.exp_int_mul_two_pi_mul_I (-t)
  convert h using 2; push_cast; ring

/-- Unfold an actual fractional-ideal periodization against any element of
its trace dual. The integral uses Lebesgue measure on the lattice cell. -/
theorem integral_idealPeriod_prod (J : FIˣ) (K : V → ℝ → ℂ) (hK : ∀ v, Integrable (K v))
    (ξ : (traceDualIdealUnit F J).val) :
    ∫ x in ZSpan.fundamentalDomain (periodBasis J), periodPhase (mixedEmbedding F ξ.val).1 x *
      ∑' l : J.val, ∏ v, K v ((mixedEmbedding F l.val).1 v + x v) =
        ∏ v, 𝓕 (K v) ((mixedEmbedding F ξ.val).1 v) := by
  let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let : Countable (periods J) := (periodEquiv J).symm.injective.countable
  have e (x : V → ℝ) :
      (∑' l : J.val, ∏ v, K v ((mixedEmbedding F l.val).1 v + x v)) =
        ∑' l : periods J, ∏ v, K v (l.val v + x v) :=
    (periodEquiv J).tsum_eq (fun l ↦ ∏ v, K v (l.val v + x v))
  simp_rw [e]
  exact integral_periodized_prod _ (ZSpan.isAddFundamentalDomain' (periodBasis J) volume)
    K hK _ (phase_dual J ξ)

/-- The same period series as in the ideal decomposition of (34), on the
real-place chart used for Fourier coefficients. -/
def periodComponent (J : FIˣ) (k : ℕ) (z : V → ℂ) : ℂ :=
  periodSeries k J (fun τ ↦ z (realPlaceEmbedding.symm τ))

private theorem periodComponent_slice (J : FIˣ) (k : ℕ) (x y : V → ℝ) :
    periodComponent J k (horizontal x y) =
      ∑' l : periods J, ∏ i, cauchyKernel k (y i) (l.val i + x i) := by
  rw [periodComponent, periodSeries, ← (periodEquiv J).tsum_eq]
  apply tsum_congr
  intro s
  unfold latticeTerm
  rw [← realPlaceEmbedding.prod_comp]
  simp only [Equiv.symm_apply_apply, map_one, Complex.ofReal_one, one_mul, ← Finset.prod_inv_distrib,
    ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro v _
  change ((_ + _) + ((InfinitePlace.embedding_of_isReal v.property) s.val : ℂ))⁻¹^k =
    (((↑((mixedEmbedding F s.val).1 v + x v) : ℂ)) + (y v : ℂ)*I)⁻¹^k
  rw [mixedEmbedding.mixedEmbedding_apply_isReal, Complex.ofReal_add]
  congr 2
  ring

/-- The unnormalized Fourier integral of the actual J-period series at every
trace-dual frequency, including zero and frequencies of mixed signature. -/
theorem integral_periodComponent (J : FIˣ) {j : ℕ} (hj : 1 ≤ j) {y : V → ℝ} (hy : ∀ i, 0 < y i)
    (ξ : (traceDualIdealUnit F J).val) :
    ∫ x in ZSpan.fundamentalDomain (periodBasis J),
        periodPhase (mixedEmbedding F ξ.val).1 x * periodComponent J (j+1) (horizontal x y) =
      ∏ i, (-2 * (π : ℂ) * I)^(j+1) * ((((mixedEmbedding F ξ.val).1 i).toNNReal : ℂ)^j *
        cexp (-(2 * π * y i : ℝ) * ((mixedEmbedding F ξ.val).1 i : ℂ)) / j.factorial) := by
  let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let : Countable (periods J) := (periodEquiv J).symm.injective.countable
  simp_rw [periodComponent_slice]
  exact integral_periodized_cauchyKernel _ (ZSpan.isAddFundamentalDomain' (periodBasis J) volume)
    hj hy _ (phase_dual J ξ)

/-- The Lebesgue covolume of the fractional ideal in the Fourier chart. -/
theorem volume_periodDomain (J : FIˣ) :
    volume.real (ZSpan.fundamentalDomain (periodBasis J)) =
      (FractionalIdeal.absNorm J.val : ℝ) * √|(NumberField.discr F : ℝ)| := by
  let : IsEmpty {v : InfinitePlace F // v.IsComplex} :=
    ⟨fun v ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr v.property) (IsTotallyReal.isReal _)⟩
  let E : mixedEmbedding.mixedSpace F ≃ₗ[ℝ] (V → ℝ) := LinearEquiv.prodUnique
  let B := mixedEmbedding.fractionalIdealLatticeBasis F J
  have hb : periodBasis J = B.map E := by
    ext1 i
    change E (B.equivFun.symm (Pi.basisFun ℝ _ i)) = E (B i)
    congr 1
    apply B.equivFun.symm_apply_eq.mpr
    ext j
    simp [Pi.basisFun_apply, Basis.equivFun_self, Pi.single_apply, eq_comm]
  let : IsProbabilityMeasure (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ)) := by
    constructor
    change Measure.pi (fun _ ↦ volume) Set.univ = 1
    rw [show (Set.univ : Set ({w : InfinitePlace F // w.IsComplex} → ℂ)) =
      Set.univ.pi (fun _ ↦ Set.univ) by ext; simp, Measure.pi_pi]
    simp
  have hp : MeasurePreserving E volume volume := measurePreserving_fst
  have he : E ⁻¹' ZSpan.fundamentalDomain (periodBasis J) = ZSpan.fundamentalDomain B := by
    rw [hb, ← ZSpan.map_fundamentalDomain]
    exact E.injective.preimage_image _
  have hv := congrArg ENNReal.toReal (hp.measure_preimage
    (ZSpan.fundamentalDomain_measurableSet (periodBasis J)).nullMeasurableSet)
  rw [he] at hv
  rw [measureReal_def, ← hv]
  have hc : InfinitePlace.nrComplexPlaces F = 0 := Fintype.card_eq_zero
  simp only [B, ← measureReal_def, ← ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (mixedEmbedding.fundamentalDomain_idealLattice F J), mixedEmbedding.covolume_idealLattice,
    hc, pow_zero, mul_one]

theorem periodComponent_periodic (J : FIˣ) (k : ℕ) (y : V → ℝ)
    (x : Free.ChooseBasisIndex ℤ J → ℝ) (m : Free.ChooseBasisIndex ℤ J → ℤ) :
    let A := idealPeriodCoordinates F J
    periodComponent J k (horizontal (A (x + fun i ↦ (m i : ℝ))) y) =
      periodComponent J k (horizontal (A x) y) := by
  intro A
  let t : periods J := ⟨A (fun i ↦ (m i : ℝ)), (mem_periods_iff J _).mpr ⟨m,rfl⟩⟩
  rw [map_add, periodComponent_slice, periodComponent_slice]
  let h (l : periods J) := ∏ i, cauchyKernel k (y i) (l.val i + A x i)
  refine (tsum_congr (g := fun l ↦ h (l + t)) (fun l ↦ ?_)).trans ((Equiv.addRight t).tsum_eq h)
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  change l.val i + (A x i + t.val i) = (l.val i + t.val i) + A x i
  ring

/-- Probability-Haar coefficient of the periodization at an actual
trace-dual element, with its exact ideal and discriminant normalization. -/
theorem covolume_mul_periodCoefficient (J : FIˣ) {j : ℕ} (hj : 1 ≤ j) {y : V → ℝ}
    (hy : ∀ i, 0 < y i) (ξ : (traceDualIdealUnit F J).val) :
    ((FractionalIdeal.absNorm J.val : ℂ) * (√|(NumberField.discr F : ℝ)| : ℂ)) *
      hilbertSliceCoeff (idealPeriodCoordinates F J) y (periodComponent J (j+1)) (traceFrequency F J ξ) =
      ∏ i, (-2 * (π : ℂ) * I)^(j+1) * ((((mixedEmbedding F ξ.val).1 i).toNNReal : ℂ)^j *
        cexp (-(2 * π * y i : ℝ) * ((mixedEmbedding F ξ.val).1 i : ℂ)) / j.factorial) := by
  let A := idealPeriodCoordinates F J
  have h := volume_mul_hilbertSliceCoeff A y (periodComponent J (j+1)) (traceFrequency F J ξ)
    (periodComponent_periodic J (j+1) y)
  change (volume.real (ZSpan.fundamentalDomain (periodBasis J)) : ℂ) * _ = _ at h
  rw [volume_periodDomain, Complex.ofReal_mul, Complex.ofReal_ratCast] at h
  refine h.trans ((integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (integral_periodComponent J hj hy ξ))
  congr 1
  rw [← map_neg, mFourier_traceFrequency, A.apply_symm_apply, periodPhase, Real.fourierChar_apply]
  congr 1
  change _ * ((∑ i, (mixedEmbedding F (-(ξ.val))).1 i * x i : ℝ) : ℂ) = _
  simp only [map_neg, Prod.fst_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring


/-- Absolute periodization on the real slice. Its integral on a period cell
is independent of the fractional ideal, before Haar normalization. -/
def periodKernelMass (J : FIˣ) (k : ℕ) (y x : V → ℝ) : ℝ≥0∞ :=
  ∑' l : periods J, ‖∏ i, cauchyKernel k (y i) (l.val i + x i)‖ₑ

theorem periodComponent_eNorm_le (J : FIˣ) (k : ℕ) (y x : V → ℝ) :
    ‖periodComponent J k (horizontal x y)‖ₑ ≤ periodKernelMass J k y x := by
  rw [periodComponent_slice]
  exact eNorm_tsum_le_tsum_eNorm

theorem measurable_periodKernelMass (J : FIˣ) (k : ℕ) (y : V → ℝ) :
    Measurable (periodKernelMass J k y) := by
  let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let : Countable (periods J) := (periodEquiv J).symm.injective.countable
  unfold periodKernelMass
  apply Measurable.tsum
  intro l
  unfold cauchyKernel
  fun_prop

theorem periodKernelMass_translate (J : FIˣ) (k : ℕ) (y x : V → ℝ) (a : J.val) :
    periodKernelMass J k y (x + (mixedEmbedding F a.val).1) = periodKernelMass J k y x := by
  let t := periodEquiv J a
  let g (l : periods J) := ‖∏ i, cauchyKernel k (y i) (l.val i + x i)‖ₑ
  refine (tsum_congr (g := fun l ↦ g (l + t)) (fun l ↦ ?_)).trans ((Equiv.addRight t).tsum_eq g)
  unfold g
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  change l.val i + (x i + t.val i) = l.val i + t.val i + x i
  ring

theorem lintegral_periodKernelMass (J : FIˣ) (k : ℕ) (y : V → ℝ) :
    ∫⁻ x in ZSpan.fundamentalDomain (periodBasis J), periodKernelMass J k y x =
      ∫⁻ x : V → ℝ, ‖∏ i, cauchyKernel k (y i) (x i)‖ₑ := by
  let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let : Countable (periods J) := (periodEquiv J).symm.injective.countable
  unfold periodKernelMass
  rw [lintegral_tsum (fun l ↦ Measurable.aemeasurable (by unfold cauchyKernel; fun_prop))]
  exact ((ZSpan.isAddFundamentalDomain' (periodBasis J) volume).lintegral_eq_tsum''
    (fun x ↦ ‖∏ i, cauchyKernel k (y i) (x i)‖ₑ)).symm

end New.BrumerStark.EisensteinCusp
