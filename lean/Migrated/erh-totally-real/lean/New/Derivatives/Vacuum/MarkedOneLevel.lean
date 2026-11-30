import New.Derivatives.Vacuum.MarkedSectionTaylor

/-! # One cleared theta presentation for all rational translates

Multiplication fixes the identity on every fibre. A formal point centered
therefore stays in its chart under every multiplication map. Pullback of one
cleared presentation supplies the integral section at every further level.
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries
open scoped MonoidalCategory

variable {O : Type} [CommRing O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]

/-- The closed point of an affine local test scheme maps into the image
of the identity section. The residue fields need not be equal. -/
def CenteredAtIdentity {R : Type} [CommRing R] [IsLocalRing R]
    (x : Spec (CommRingCat.of R) ⟶ A.left) : Prop :=
  x (IsLocalRing.closedPoint R) ∈ Set.range (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left

theorem CenteredAtIdentity.landsIn_endomorphism {R : Type} [CommRing R] [IsLocalRing R]
    {x : Spec (CommRingCat.of R) ⟶ A.left} (hx : CenteredAtIdentity x)
    {V : A.left.Opens} (hV : LandsIn x V) (u : A ⟶ A) [IsAdditive u] : LandsIn x (u.left ⁻¹ᵁ V) := by
  obtain ⟨y,hy⟩ := hx
  let e : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A := 0
  have he : e ≫ u = e := by simp [e]
  have hy' : u.left (x (IsLocalRing.closedPoint R)) = x (IsLocalRing.closedPoint R) := by
    rw [← hy]
    exact congrArg (fun g : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ↦ g.left y) he
  refine ((IsLocalRing.closedPoint_mem_iff (x ⁻¹ᵁ (u.left ⁻¹ᵁ V))).1 ?_).ge
  change u.left (x (IsLocalRing.closedPoint R)) ∈ V
  rw [hy']
  exact hV (show IsLocalRing.closedPoint R ∈ (⊤ : (Spec (CommRingCat.of R)).Opens) from trivial)

theorem CenteredAtIdentity.landsIn_multiple {R : Type} [CommRing R] [IsLocalRing R]
    {x : Spec (CommRingCat.of R) ⟶ A.left} (hx : CenteredAtIdentity x)
    {V : A.left.Opens} (hV : LandsIn x V) (m : ℕ) : LandsIn x ((m • 𝟙 A).left ⁻¹ᵁ V) := by
  let _ : IsAdditive (m • 𝟙 A) := isAdditive_of_universal (by simp [comp_nsmul, smul_add])
  exact hx.landsIn_endomorphism hV _

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {E n κ ι Y : Type} [Fintype Y]
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [ValuativeArc O]
    {W : Space E n 1} [W.IsStd] {φ : 𝒮 W} {U : Uniformisation A (InfinitePlace E × n → ℂ)}
    {L : LineBundle A.left κ} {q : ℕ} {t : InfinitePlace E → ℂ}
    {f : (MvPowerSeries (InfinitePlace E × n) ℂ_[p])ˣ}

open Variety in
omit [W.IsStd] in
private theorem ClearedThetaChart.coords_multiple (C : ClearedThetaChart W φ U L q t f ι Y) (m : ℕ) :
    HasThetaCoords U.lattice (atGeneric U.expMap) (C.line.pull (m • 𝟙 A).left)
      (pullForm ((m * q) • ContinuousLinearMap.id ℂ _) (fockForm _))
      (fun z ↦ C.char (m • z)) (fun z ↦ C.theta (m • z)) := by
  let D := m • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ)
  have hgen (z) : atGeneric U.expMap (D z) = atGeneric U.expMap z ≫ (m • 𝟙 A).left := by
    change atGeneric U.expMap (m • z) = _
    simp only [map_nsmul, atGeneric, ← Over.comp_left, comp_nsmul, Category.comp_id]
  have hlat (l) (hl : l ∈ U.lattice) : D l ∈ U.lattice := U.lattice.nsmul_mem hl m
  have hform : pullForm D (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm (InfinitePlace E × n))) =
      pullForm ((m * q) • ContinuousLinearMap.id ℂ _) (fockForm _) := by
    ext z w
    simp [D, RealComplexForm.pullForm_apply_apply, Nat.mul_comm]
  rw [← hform]
  exact C.coords.pull D hgen hlat

open Variety in
/-- Pulling a presentation at level q back along multiplication by m
constructs a representative for the actual signed translate at level mq. -/
theorem ClearedThetaChart.section_on_multiple (C : ClearedThetaChart W φ U L q t f ι Y)
    (hΛ : U.lattice = realLattice E n) (hpar : L.picClass.ParallelogramLaw)
    {m : ℕ} (hmq : m * q ≠ 0) (γ : n → E) (hγ : (m * q) • γ ∈ idealLattice E n) :
    ∃ s : (C.line.pull (m • 𝟙 A).left).H0 O, ∀ (i : ι) z, C.theta (m • z) i ≠ 0 →
      s.val i _ (atGeneric U.expMap z) =
        Space.entireTheta (W.finHeisenbergOp (finiteImage γ) φ) ((m * q) • z) / C.theta (m • z) i := by
  let D := m • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ)
  have hgen (z) : atGeneric U.expMap (D z) = atGeneric U.expMap z ≫ (m • 𝟙 A).left := by
    change atGeneric U.expMap (m • z) = _
    simp only [map_nsmul, atGeneric, ← Over.comp_left, comp_nsmul, Category.comp_id]
  let H := C.coords_multiple m
  have hclass : (C.line.pull (m • 𝟙 A).left).picClass = (L.pull ((m * q) • 𝟙 A).left).picClass := by
    rw [← Pic.pull_picClass, C.pulled, ← Pic.pull_picClass, ← Pic.pull_comp]
    rw [← Over.comp_left, comp_nsmul, Category.comp_id, ← mul_smul, Nat.mul_comm, Pic.pull_picClass]
  obtain ⟨s,hs⟩ := C.baseSection
  have hsq := (thetaEval_eq_iff C.coords s (fun z ↦ Space.entireTheta φ (q • z))).mp hs
  have hdq (z : InfinitePlace E × n → ℂ) : q • D z = (m * q) • z := by
    change q • m • z = _
    rw [← mul_smul, Nat.mul_comm]
  have hbase : (fun z ↦ Space.entireTheta φ ((m * q) • z)) ∈ LinearMap.range (thetaEval H) := by
    refine ⟨pullSections (f := (m • 𝟙 A).left) (RingHom.id O) (by simp) rfl s, ?_⟩
    apply (thetaEval_eq_iff H _ _).mpr
    intro i z hi
    change s.val i _ (atGeneric U.expMap z ≫ (m • 𝟙 A).left) =
      Space.entireTheta φ ((m * q) • z) / C.theta (D z) i
    rw [← hgen, ← hdq]
    exact hsq i (D z) hi
  exact exists_section_finHeisenbergOp_of_cleared_model W U hΛ _ hmq H hclass hpar
    (fun l hl ↦ C.periodChar _ (U.lattice.nsmul_mem hl m)) hbase γ hγ

/-- The pullback at every multiple uses the same pointed formal model. Only
the section coordinate and the integral change of frame vary. -/
theorem ClearedThetaChart.factor_multiple (C : ClearedThetaChart W φ U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hφ : φ ∈ W.finitePart) (hΛ : U.lattice = realLattice E n) (hpar : L.picClass.ParallelogramLaw)
    {m : ℕ} (hmq : m * q ≠ 0) (γ : n → E) (hγ : (m * q) • γ ∈ idealLattice E n) :
    ∃ H ∈ (SmoothChart.maximal p (InfinitePlace E × n)).ring,
      (W.jetSeriesPi (fun τ ↦ ((m * q : ℕ) : ℂ) * t τ)
        (W.finHeisenbergOp (finiteImage γ) φ)).map ιₚ =
          rescale (fun _ ↦ ((m * q : ℕ) : ℂ_[p])) (f : _) * H := by
  obtain ⟨s,hs⟩ := C.section_on_multiple hΛ hpar hmq γ hγ
  let X := InfinitePlace E × n
  let F := rescale (fun _ : X ↦ (m : ℂ)) C.series
  have hF (v : X → ℂ) : alongLine v F =
      taylorAtZero (fun c : ℂ ↦ C.theta (m • (c • ((fun z ↦ t z.1) * v))) C.index) := by
    let w (z : X) := (m : ℂ) * v z
    have heq : alongLine v F = alongLine w C.series := by
      simp [alongLine, F, rescale_rescale, w, Pi.mul_def]
    rw [heq, C.readsFrame]
    congr 1
    funext c
    apply congrArg (fun z : X → ℂ ↦ C.theta z C.index)
    funext z
    simp [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, w, nsmul_eq_mul, mul_assoc, mul_comm]
  have hco := hc.landsIn_multiple C.complexOpen m
  have hio := hi.landsIn_multiple C.integralOpen m
  have hj := jetSeriesPi_eq_frame_mul_section U W (W.finHeisenbergOp_mem_finitePart _ hφ)
    (m * q) t (C.coords_multiple m) s C.index (by simpa using C.nonzero)
    C.point.complexPoint hco C.point.reads F hF (hs C.index)
  let A := SmoothChart.ofGroupLaw C.point.param C.point.centered C.point.law C.point.addition C.point.tangent
  let a (_ : X) := (m : ℂ_[p])
  let u := coordinatePullback C.point.param C.point.centered C.frameUnit
  have hu : u ∈ A.ring := SmoothChart.ofGroupLaw_mem _ _ _ _ _ _
  have hm (_ : X) : ‖(m : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  have hus : rescale a u ∈ (SmoothChart.maximal p X).ring :=
    ⟨A.rescaled a hm, u, hu, rfl⟩
  have hss : (MvPowerSeries.map ιₚ) (s.val C.index _ C.point.complexPoint) ∈
      (SmoothChart.maximal p X).ring := ⟨A, C.point.regular_mem (s.prop.1.1 C.index) hco hio⟩
  refine ⟨_, (SmoothChart.maximal p X).ring.mul_mem hus hss, ?_⟩
  rw [hj, map_mul]
  dsimp only [F]
  rw [map_rescale, C.frame_eq, map_mul, rescale_rescale]
  simp only [a, u, Nat.cast_mul, Pi.mul_def, Function.comp_def, map_natCast, mul_assoc,
    mul_comm (q : ℂ_[p]) (m : ℂ_[p])]
  rfl

end New.MarkedFrame

namespace New.Parameters

open NumberField MarkedFrame MvPowerSeries CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] {n : Type} [Fintype n] [DecidableEq n]
    (W : Space (P.E s) n 1) [W.IsStd]
    {O κ ι Y : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (P.Φ s × n → ℂ)} {L : LineBundle A.left κ}
    {q : ℕ} {t : P.Φ s → ℂ} {f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ} [Fintype Y]

/-- A single presentation at a level prime to p supplies the signed section
factor at all positive rational integer levels, including multiples of p. -/
theorem hasSmoothMarkedTranslates_of_one_level
    (C : ClearedThetaChart W (intVacuum W) U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) n) (hpar : L.picClass.ParallelogramLaw)
    (hq : p.Coprime q) {N : ℕ} (hN : N ≠ 0) :
    HasSmoothMarkedTranslates W t (N : 𝓞 (P.E s)) f (SmoothChart.maximal p _) := by
  apply hasSmoothMarkedTranslates_of_rational
  intro γ m hm hγ
  have hqm : p.Coprime (m * q) := hm.mul_right hq
  have hqm0 : m * q ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hqm)
  have hγ' : (m * N) • γ ∈ idealLattice (P.E s) n := by
    apply mem_idealLattice.mpr
    intro i
    change finiteImage id (((m * N) • γ) i) ∈ Ô (P.E s)
    simpa [Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc] using hγ i
  have hmq : m * N * q = m * q * N := Nat.mul_right_comm _ _ _
  have hclear : (m * N * q) • γ ∈ idealLattice (P.E s) n := by
    rw [Nat.mul_comm (m * N) q, mul_smul]
    exact (idealLattice _ _).nsmul_mem hγ' q
  obtain ⟨H,hH,heq⟩ := C.factor_multiple hc hi (W.finitePart.smul_mem _ W.vacElem_mem_finitePart)
    hΛ hpar (hmq ▸ mul_ne_zero hqm0 hN) γ hclear
  rw [hmq] at heq
  let u (_ : P.Φ s × n) : ℂ_[p] := m * q
  apply SmoothChart.exists_factor_of_rescale (SmoothChart.maximal p _) u
    (fun _ ↦ by simpa [u] using hqm.norm_natCast_eq_one ℂ_[p]) hH
  have hs (τ) : ((m * q * N : ℕ) : ℂ) * t τ = ((m * q : ℕ) : ℂ) * ((N : ℂ) * t τ) := by
    simp [mul_assoc]
  simp_rw [hs] at heq
  rw [W.jetSeriesPi_mul_eq_rescale (fun _ ↦ ((m * q : ℕ) : ℂ)), map_rescale] at heq
  rw [rescale_rescale]
  simpa [intVacuum, u, Pi.mul_def, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using heq

end New.Parameters
