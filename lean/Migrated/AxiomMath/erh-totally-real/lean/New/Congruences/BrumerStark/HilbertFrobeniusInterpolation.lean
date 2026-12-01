import New.Congruences.BrumerStark.HilbertWeightSpecialization
import Lib.General.LinearAlgebra.Eigenvalues

/-! # Interpolating the good Frobenius polynomials at a new Hilbert weight

Wiles, Lemma 2.2.3, starts with Galois representations at known weights and compatible
Hecke coefficients at good primes. Each weight can have its own auxiliary bad prime.
For finitely many weights Chebotarev avoids their union. Compactness of the integral
coefficient algebra then interpolates the Frobenius data over all weights at once.
-/

open New Matrix NumberField Polynomial

namespace ERH.DKRibet

/-- In a compact coefficient algebra, Frobenius values which agree at every finite set
of weights give a unique continuous interpolation. Each weight excludes its own finite
set of places. At a given place it suffices that the remaining weights separate points. -/
theorem exists_continuous_frobenius_interpolant {F R ι : Type} [Field F] [NumberField F]
    [Algebra F Ω] [CommRing R] [TopologicalSpace R] [CompactSpace R]
    {p : ℕ} [Fact p.Prime] (point : ι → R →+* PadicAlgCl p)
    (hpoint : ∀ i, Continuous (point i))
    (hsep : Function.Injective fun r : R ↦ fun i ↦ point i r)
    (f : ι → Gal(Ω/F) → PadicAlgCl p) (hf : ∀ i, Continuous (f i))
    (bad : ι → Finset (FinPlace F)) (a : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad i → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      ∀ g : Gal(Ω/F), IsFrob A v.q g → point i (a v) = f i g) :
    ∃ T : Gal(Ω/F) → R, Continuous T ∧ (∀ i g, point i (T g) = f i g) ∧
      ∀ v, (Function.Injective fun r : R ↦ fun i : {i // v ∉ bad i} ↦ point i.1 r) →
        ∀ A : ValuationSubring Ω, IsPlaceOver A v →
          ∀ g : Gal(Ω/F), IsFrob A v.q g → T g = a v := by
  classical
  have finiteFit (g : Gal(Ω/F)) (J : Finset ι) : ∃ t : R, ∀ i ∈ J, point i t = f i g := by
    let E (t : R) (i : J) := point i.1 t
    let value (x : Gal(Ω/F)) (i : J) := f i.1 x
    have hc : IsClosed (Set.range E) := (isCompact_range (continuous_pi fun i : J ↦ hpoint i.1)).isClosed
    have hv : value g ∈ Set.range E := by
      by_contra h
      have ho := hc.isOpen_compl.preimage (continuous_pi fun i : J ↦ hf i.1)
      obtain ⟨v, hv, _, A, hA, σ, hσ, hF, _⟩ :=
        New.chebotarev (W := value ⁻¹' (Set.range E)ᶜ) ho ⟨g, h⟩ (J.biUnion bad).finite_toSet
      exact hσ ⟨a v, funext fun i ↦ hgood i.1 v
        (fun hi ↦ hv (Finset.mem_biUnion.mpr ⟨i.1, i.2, hi⟩)) A hA σ hF⟩
    obtain ⟨t, ht⟩ := hv
    exact ⟨t, fun i hi ↦ congrFun ht ⟨i, hi⟩⟩
  have allFit (g : Gal(Ω/F)) : ∃ t : R, ∀ i, point i t = f i g := by
    let fiber (i : ι) := {t : R | point i t = f i g}
    have hclosed (i : ι) : IsClosed (fiber i) := isClosed_eq (hpoint i) continuous_const
    obtain ⟨t, _, ht⟩ := isCompact_univ.inter_iInter_nonempty fiber hclosed fun J ↦ by
      obtain ⟨t, ht⟩ := finiteFit g J
      exact ⟨t, Set.mem_univ _, Set.mem_iInter₂.mpr ht⟩
    exact ⟨t, Set.mem_iInter.mp ht⟩
  choose T hT using allFit
  refine ⟨T, ?_, fun i g ↦ hT g i, fun v hvs A hA g hg ↦ hvs ?_⟩
  · apply ((continuous_pi hpoint).isClosedEmbedding hsep).continuous_iff.mpr
    exact (continuous_pi hf : Continuous fun g ↦ fun i ↦ f i g).congr
      (fun g ↦ funext fun i ↦ (hT g i).symm)
  · exact funext fun i ↦ (hT g i).trans (hgood i.1 v i.2 A hA g hg).symm

private theorem twice_det (K : Type*) [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    2 * M.det = M.trace ^ 2 - (M * M).trace := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- An odd involution on a characteristic-zero plane admits Wiles's ordered basis. -/
theorem conjugate_odd_involution {K : Type*} [Field K] [CharZero K]
    (m : GL (Fin 2) K) (hs : m*m = 1) (hd : m.val.det = -1) :
    ∃ P : GL (Fin 2) K, (P⁻¹ * m * P).val = !![1, 0; 0, -1] := by
  have ht : m.val.trace = 0 := by
    have h := twice_det K m.val
    rw [← Units.val_mul, hs, hd] at h
    have ht2 : m.val.trace ^ 2 = 0 := by
      simp [Units.val_one, Matrix.trace_fin_two] at h
      rw [Matrix.trace_fin_two]
      linear_combination -h
    exact (sq_eq_zero_iff.mp ht2)
  let e : Fin 2 ↪ K := ⟨![1, -1], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *⟩
  have e0 : e 0 = 1 := rfl
  have e1 : e 1 = -1 := rfl
  obtain ⟨P, hP⟩ := New.isConj_diagonal_of_isRoot_charpoly (g := m.val) (x := e) fun i ↦ by
    fin_cases i <;> norm_num [Matrix.charpoly_fin_two, hd, ht, Polynomial.IsRoot.def, e0, e1]
  have hD : diagonal e = (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e0, e1]
  refine ⟨P, ?_⟩
  change P.val * diagonal e = m.val * P.val at hP
  rw [Units.val_mul, Units.val_mul, mul_assoc, ← hP, ← mul_assoc, ← Units.val_mul]
  simpa using hD

/-- A characteristic-zero weight point extends over two inverted, also when p = 2. -/
noncomputable def liftWeightPoint {R K : Type} [CommRing R] [Field K] [CharZero K] (f : R →+* K) :
    Localization.Away (2 : R) →+* K :=
  IsLocalization.Away.lift (2 : R) (g := f)
    (by rw [map_ofNat]; exact isUnit_iff_ne_zero.mpr (by norm_num))

@[simp] theorem liftWeightPoint_algebraMap {R K : Type} [CommRing R] [Field K] [CharZero K]
    (f : R →+* K) (x : R) : liftWeightPoint f (algebraMap R _ x) = f x :=
  IsLocalization.Away.lift_eq _ _ _

/-- The localization at two preserves joint detection by characteristic-zero points. -/
theorem lift_weight_points {R ι K : Type} [CommRing R] [Field K] [CharZero K]
    (point : ι → R →+* K) (hsep : Function.Injective fun r : R ↦ fun i ↦ point i r) :
    Function.Injective fun r : Localization.Away (2 : R) ↦ fun i ↦ liftWeightPoint (point i) r := by
  intro b d h
  let S := Localization.Away (2 : R)
  obtain ⟨n, a, hn⟩ := IsLocalization.Away.surj (2 : R) (b - d)
  have ha : a = 0 := by
    apply hsep
    funext i
    have hi := congrArg (liftWeightPoint (point i)) hn
    have he := congrFun h i
    simpa [map_sub, he] using hi.symm
  rw [ha, map_zero] at hn
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := S) (2 : R)).pow n
  exact sub_eq_zero.mp (hu.mul_left_inj.mp (hn.trans (zero_mul _).symm))

/-- At a good prime, agreement of the unramified coordinates only needs to
determine the target evaluation. This includes families where finitely many
exceptional weights can detect elements killed by the target. -/
theorem exists_rep_at_weight_of_target_frobenius
    {F R ι : Type} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    (point : ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (hsep : Function.Injective fun b : R ↦ fun i ↦ point i b)
    (r : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (c : Gal(Ω/F)) (hc : c*c = 1) (hodd : ∀ i, (r i c).val.det = -1)
    (bad : ι → Finset (FinPlace F)) (a b : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad i → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      (∀ h ∈ inertiaGroup Gal(Ω/F) A, r i h = 1) ∧
      ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (r i g).val.charpoly = X^2 - C (point i (a v)) * X + C (point i (b v)))
    (w : R →+* PadicAlgCl p) (hw : Continuous w) :
    ∃ ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p), Continuous ρ ∧
      (∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
        ∀ g i j, (ρ g).val i j ∈ E) ∧
      (∀ g t, (∀ i, point i t = (r i g).val.trace) → (ρ g).val.trace = w t) ∧
      ((∀ g, (ρ g).val 1 0 = 0) ∨
        HasWilesWeightChart (fun i ↦ liftWeightPoint (point i)) r (liftWeightPoint w) ρ) ∧
      ∀ v, (∀ x y : R, (∀ i, v ∉ bad i → point i x = point i y) → w x = w y) →
        ∀ A : ValuationSubring Ω, IsPlaceOver A v →
          (∀ h ∈ inertiaGroup Gal(Ω/F) A, ρ h = 1) ∧
          ∀ g : Gal(Ω/F), IsFrob A v.q g →
            (ρ g).val.charpoly = X^2 - C (w (a v)) * X + C (w (b v)) := by
  classical
  have trGood i v hv A hA g hg := (hgood i v hv A hA).2 g hg
  obtain ⟨T, hT_cont, hT, _⟩ := exists_continuous_frobenius_interpolant point hpoint hsep
    (fun i g ↦ (r i g).val.trace) (fun i ↦ (Units.continuous_val.comp (hr i)).matrix_trace)
    bad a fun i v hv A hA g hg ↦ by
      have e := congrArg (fun f : Polynomial (PadicAlgCl p) ↦ f.coeff 1) (trGood i v hv A hA g hg)
      simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using e.symm
  obtain ⟨D, _, hD, _⟩ := exists_continuous_frobenius_interpolant point hpoint hsep
    (fun i g ↦ (r i g).val.det) (fun i ↦ (Units.continuous_val.comp (hr i)).matrix_det)
    bad b fun i v hv A hA g hg ↦ by
      have e := congrArg (fun f : Polynomial (PadicAlgCl p) ↦ f.coeff 0) (trGood i v hv A hA g hg)
      simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using e.symm
  choose P hP using fun i ↦ conjugate_odd_involution (r i c)
    (by rw [← map_mul, hc, map_one]) (hodd i)
  let r' (i : ι) := (MulAut.conj (P i)⁻¹).toMonoidHom.comp (r i)
  have sign i : (r' i c).val = !![1, 0; 0, -1] := by simpa [r'] using hP i
  have tr' i g : (r' i g).val.trace = (r i g).val.trace := by
    change ((P i)⁻¹ * r i g * ((P i)⁻¹)⁻¹).val.trace = _
    simpa only [inv_inv, Units.val_mul, Matrix.coe_units_inv] using
      Matrix.trace_units_conj' (P i) (r i g).val
  let S := Localization.Away (2 : R)
  let half : S := IsLocalization.Away.invSelf (2 : R)
  have hhalf : half + half = 1 := by
    simpa only [← two_mul, half, map_ofNat] using IsLocalization.Away.mul_invSelf (S := S) (2 : R)
  obtain ⟨ρ, hρ, trace, ker, chart⟩ := exists_rep_at_weight_of_separating_traces half hhalf
    (fun i ↦ liftWeightPoint (point i)) (lift_weight_points point hsep) r' c sign
    (fun g ↦ algebraMap R S (T g)) (fun i g ↦ by simpa [S, tr'] using hT i g)
    (liftWeightPoint w) (by simp only [S, liftWeightPoint_algebraMap]; exact hw.comp hT_cont)
  have tr g : (ρ g).val.trace = w (T g) := by simpa [S] using trace g
  have det g : (ρ g).val.det = w (D g) := by
    have h : 2 * D g = T g ^ 2 - T (g*g) := by
      apply hsep
      funext i
      simpa [hT, hD, map_ofNat] using twice_det (PadicAlgCl p) (r i g).val
    have e := twice_det (PadicAlgCl p) (ρ g).val
    rw [← Units.val_mul, ← map_mul, tr, tr] at e
    have e' := congrArg w h
    simp only [map_mul, map_ofNat, map_sub, map_pow] at e'
    exact mul_left_cancel₀ (by norm_num : (2 : PadicAlgCl p) ≠ 0) (e.trans e'.symm)
  have readTrace g t (ht : ∀ i, point i t = (r i g).val.trace) : (ρ g).val.trace = w t := by
    rw [tr, hsep (show (fun i ↦ point i (T g)) = (fun i ↦ point i t) from
      funext fun i ↦ (hT i g).trans (ht i).symm)]
  have chart' : (∀ g, (ρ g).val 1 0 = 0) ∨ HasWilesWeightChart (fun i ↦ liftWeightPoint (point i)) r (liftWeightPoint w) ρ :=
    chart.imp id fun H ↦ H.conjugate_sources P (fun i g ↦ by simp [r'])
  refine ⟨ρ, hρ, exists_finite_coefficient_field hρ, readTrace, chart', fun v hs A hA ↦ ⟨fun h hh ↦ ?_,
    fun g hg ↦ ?_⟩⟩
  · rw [← ρ.map_one]
    apply ker
    intro s t
    have e : w (T (s*h*t)) = w (T (s*1*t)) :=
      hs _ _ fun i hi ↦ by simp [hT,(hgood i v hi A hA).1 h hh]
    simpa only [S,liftWeightPoint_algebraMap] using e
  · have traceAt : w (T g) = w (a v) := by
      apply hs
      intro i hi
      rw [hT]
      have eq := congrArg (fun f : Polynomial (PadicAlgCl p) ↦ f.coeff 1) (trGood i v hi A hA g hg)
      simpa [Matrix.charpoly_fin_two,Polynomial.coeff_sub,Polynomial.coeff_X_pow] using eq
    have detAt : w (D g) = w (b v) := by
      apply hs
      intro i hi
      rw [hD]
      have eq := congrArg (fun f : Polynomial (PadicAlgCl p) ↦ f.coeff 0) (trGood i v hi A hA g hg)
      simpa [Matrix.charpoly_fin_two,Polynomial.coeff_sub,Polynomial.coeff_X_pow] using eq
    rw [Matrix.charpoly_fin_two,tr,det,traceAt,detAt]

/-- Arithmetic specialization in Wiles's interpolation argument. From the odd
representations at the known weights, the good Frobenius polynomials and a separating
family of weight points, construct a continuous representation at a new weight. It
is unramified and has the specified polynomial wherever the unramified weights
separate points. No representation at the new weight is an input. -/
theorem exists_rep_at_weight_of_frobenius_polynomials
    {F R ι : Type} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    (point : ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (hsep : Function.Injective fun b : R ↦ fun i ↦ point i b)
    (r : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (c : Gal(Ω/F)) (hc : c*c = 1) (hodd : ∀ i, (r i c).val.det = -1)
    (bad : ι → Finset (FinPlace F)) (a b : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad i → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      (∀ h ∈ inertiaGroup Gal(Ω/F) A, r i h = 1) ∧
      ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (r i g).val.charpoly = X^2 - C (point i (a v)) * X + C (point i (b v)))
    (w : R →+* PadicAlgCl p) (hw : Continuous w) :
    ∃ ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p), Continuous ρ ∧
      (∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
        ∀ g i j, (ρ g).val i j ∈ E) ∧
      (∀ g t, (∀ i, point i t = (r i g).val.trace) → (ρ g).val.trace = w t) ∧
      ((∀ g, (ρ g).val 1 0 = 0) ∨
        HasWilesWeightChart (fun i ↦ liftWeightPoint (point i)) r (liftWeightPoint w) ρ) ∧
      ∀ v, (Function.Injective fun t : R ↦ fun i : {i // v ∉ bad i} ↦ point i.1 t) →
        ∀ A : ValuationSubring Ω, IsPlaceOver A v →
          (∀ h ∈ inertiaGroup Gal(Ω/F) A, ρ h = 1) ∧
          ∀ g : Gal(Ω/F), IsFrob A v.q g →
            (ρ g).val.charpoly = X^2 - C (w (a v)) * X + C (w (b v)) := by
  obtain ⟨ρ,cont,field,trace,chart,good⟩ := exists_rep_at_weight_of_target_frobenius
    point hpoint hsep r hr c hc hodd bad a b hgood w hw
  exact ⟨ρ,cont,field,trace,chart,fun v sep ↦ good v fun x y agree ↦
    congrArg w (sep (funext fun i ↦ agree i.val i.property))⟩

end ERH.DKRibet
