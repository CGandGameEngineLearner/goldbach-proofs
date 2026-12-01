import New.Derivatives.Vacuum.MarkedOneLevel
import New.Derivatives.Vacuum.IntegralVacuum

/-! # The signed section on the adjoint CM pullback -/

noncomputable section

namespace New.Variety

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries CartesianMonoidalCategory Over
open scoped MonoidalCategory

variable {O E n κ ι : Type} [CommRing O] [ValuativeArc O] [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {U : Uniformisation A (InfinitePlace E × n → ℂ)} {L : LineBundle A.left κ}

omit [DecidableEq n] in
/-- The displacement on the source of [a] lies in the polarization kernel
when the conjugate of a clears the rational displacement on the target.
The Rosati identity and equivariance concern the original line and CM action. -/
theorem pairing_pull_cm_eq_zero (a : 𝓞 E) (ha : a ≠ 0) (γ : n → E)
    (hΛ : U.lattice = realLattice E n) (hclear : ((star a : 𝓞 E) : E) • γ ∈ idealLattice E n)
    (he : ∀ (b : 𝓞 E) z, U.expMap (Space.cmActionFock E n b z) = b • U.expMap z)
    (hadj : ∀ x y : A ⟶ A, L.picClass.pairing x (a • y) = L.picClass.pairing (star a • x) y) :
    (L.pull (a • 𝟙 A).left).picClass.pairing
      (toUnit A ≫ U.expMap (realImage ((a : E)⁻¹ • (-γ)))) (𝟙 A) = 0 := by
  have ha' : (a : E) ≠ 0 := by exact_mod_cast ha
  have hQa : Space.cmActionFock E n a (realImage ((a : E)⁻¹ • (-γ))) = realImage (-γ) := by
    rw [Space.cmActionFock_realImage, smul_smul, mul_inv_cancel₀ ha', one_smul]
  have hkill : star a • a • U.expMap (realImage ((a : E)⁻¹ • (-γ))) = 0 := by
    rw [← he, hQa, ← he, Space.cmActionFock_realImage, ← U.eq_zero_iff, hΛ]
    exact mem_realLattice.mpr ⟨_, by simpa only [smul_neg] using neg_mem hclear, rfl⟩
  rw [← Pic.pull_picClass, pairing_comp]
  simp only [ModuleObj.comp_smul, Category.comp_id, Category.id_comp]
  rw [hadj, ← ModuleObj.comp_smul, ← ModuleObj.comp_smul, hkill]
  simp [Pic.pairing]

/-- A single integral representative of the unshifted section on a presentation
of [a]*L gives the literal signed translate there, at arbitrary CM level.
Only the product of the conjugate level and the displacement must be integral. -/
theorem exists_section_finHeisenbergOp_of_cm_model {ε : n → ℤˣ} (W : Space E n ε) [W.IsStd]
    (a : 𝓞 E) (ha : a ≠ 0) (hΛ : U.lattice = realLattice E n)
    (he : ∀ (b : 𝓞 E) z, U.expMap (Space.cmActionFock E n b z) = b • U.expMap z)
    (hadj : ∀ x y : A ⟶ A, L.picClass.pairing x (a • y) = L.picClass.pairing (star a • x) y)
    {La : LineBundle A.left ι} (hclass : La.picClass = (L.pull (a • 𝟙 A).left).picClass)
    {χ : (InfinitePlace E × n → ℂ) → ℂ} {θ : (InfinitePlace E × n → ℂ) → ι → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) La
      (pullForm (Space.cmActionFock E n a) (fockForm _)) χ θ)
    (hχ : ∀ l ∈ U.lattice, IsOfFinOrder (χ l)) {φ : 𝒮 W}
    (hbase : Space.entireTheta φ ∘ Space.cmActionFock E n a ∈ LinearMap.range (thetaEval H))
    (γ : n → E) (hclear : ((star a : 𝓞 E) : E) • γ ∈ idealLattice E n) :
    ∃ s : La.H0 O, ∀ (i : ι) z, θ z i ≠ 0 → s.val i _ (atGeneric U.expMap z) =
      Space.entireTheta (W.finHeisenbergOp (finiteImage γ) φ) (Space.cmActionFock E n a z) / θ z i := by
  let v := (a : E)⁻¹ • (-γ)
  have ha' : (a : E) ≠ 0 := by exact_mod_cast ha
  have hQa : Space.cmActionFock E n a (realImage v) = realImage (-γ) := by
    rw [Space.cmActionFock_realImage, show (a : E) • v = -γ by simp [v, smul_smul, ha']]
  obtain ⟨m,hm,hv⟩ := ERH.VacuumDescent.exists_nat_pos_smul_mem_idealLattice v
  have ht : m • realImage v ∈ U.lattice := by
    rw [hΛ]
    refine mem_realLattice.mpr ⟨(m : E) • v, hv, ?_⟩
    rw [Nat.cast_smul_eq_nsmul E]
    exact map_nsmul (realImageHom (E := E) (n := n)) _ _
  obtain ⟨s,hs⟩ := entireTheta_finHeisenbergOp_comp_mem_range W _ H γ _ hQa hm ht (hχ _ ht)
    (hclass ▸ pairing_pull_cm_eq_zero a ha γ hΛ hclear he hadj) hbase
  exact ⟨s,(thetaEval_eq_iff H s _).mp hs⟩

end New.Variety

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Variety Space
open scoped MonoidalCategory

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {E n O κ ι Y : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype Y] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {U : Uniformisation A (InfinitePlace E × n → ℂ)} {L : LineBundle A.left κ}
    {W : Space E n 1} [W.IsStd] {φ : 𝒮 W} {q : ℕ} {t : InfinitePlace E → ℂ}
    {f : (MvPowerSeries (InfinitePlace E × n) ℂ_[p])ˣ}

/-- The pullback of the pointed chart by an integral CM endomorphism
represents every signed section whose displacement its adjoint clears. -/
theorem ClearedThetaChart.factor_cm (C : ClearedThetaChart W φ U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hφ : φ ∈ W.finitePart) (hΛ : U.lattice = realLattice E n)
    (he : ∀ (v : 𝓞 E) z, U.expMap (cmActionFock E n v z) = v • U.expMap z)
    (b : 𝓞 E) (hbq : (q : 𝓞 E) * b ≠ 0)
    (hadj : ∀ x y : A ⟶ A, L.picClass.pairing x (((q : 𝓞 E) * b) • y) =
      L.picClass.pairing (star ((q : 𝓞 E) * b) • x) y)
    (γ : n → E) (hclear : ((star ((q : 𝓞 E) * b) : 𝓞 E) : E) • γ ∈ idealLattice E n) :
    let d (τ : InfinitePlace E) := (q : ℂ) * Φ τ (b : E)
    ∃ H ∈ (SmoothChart.maximal p (InfinitePlace E × n)).ring,
      (W.jetSeriesPi (fun τ ↦ d τ * t τ) (W.finHeisenbergOp (finiteImage γ) φ)).map ιₚ =
        rescale (fun x ↦ ιₚ (d x.1)) (f : _) * H := by
  let Q := cmActionFock E n b
  let u : A ⟶ A := b • 𝟙 A
  let d (τ : InfinitePlace E) := (q : ℂ) * Φ τ (b : E)
  let a : 𝓞 E := q * b
  have hQ (z) : atGeneric U.expMap (Q z) = atGeneric U.expMap z ≫ u.left := by
    simp [Q, u, atGeneric, he, ← Over.comp_left]
  have hlat (l) (hl : l ∈ U.lattice) : Q l ∈ U.lattice := by
    rw [hΛ] at hl ⊢
    exact (isHermitianAction_realLattice E n).map_mem b l hl
  have hform : pullForm Q (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm (InfinitePlace E × n))) =
      pullForm (cmActionFock E n a) (fockForm _) := by
    ext z w
    have hcomp (z) : q • Q z = cmActionFock E n a z := by
      ext x
      simp [Q, a, nsmul_eq_mul, Pi.smul_apply]
    change fockForm _ (q • Q z) (q • Q w) = _
    rw [hcomp, hcomp]
    rfl
  let K := C.coords.pull Q hQ hlat
  have H : HasThetaCoords U.lattice (atGeneric U.expMap) (C.line.pull u.left)
      (pullForm (cmActionFock E n a) (fockForm _)) (C.char ∘ Q) (C.theta ∘ Q) := hform ▸ K
  have hclass : (C.line.pull u.left).picClass = (L.pull (a • 𝟙 A).left).picClass := by
    rw [← Pic.pull_picClass, C.pulled, ← Pic.pull_picClass, ← Pic.pull_comp, ← Over.comp_left]
    simp [u, a, comp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul, Pic.pull_picClass]
  have hqa (z) : q • Q z = cmActionFock E n a z := by
    ext x
    simp [Q, a, nsmul_eq_mul, Pi.smul_apply]
  obtain ⟨s,hs⟩ := C.baseSection
  have hbase : Space.entireTheta φ ∘ cmActionFock E n a ∈ LinearMap.range (thetaEval H) := by
    refine ⟨pullSections (f := u.left) (RingHom.id O) (by simp) rfl s, (thetaEval_eq_iff H _ _).mpr ?_⟩
    intro i z h
    change s.val i _ (atGeneric U.expMap z ≫ u.left) = Space.entireTheta φ (cmActionFock E n a z) / _
    rw [← hQ, ← hqa]
    exact (thetaEval_eq_iff C.coords _ _).mp hs i (Q z) h
  obtain ⟨s',hs'⟩ := exists_section_finHeisenbergOp_of_cm_model W a hbq hΛ he hadj hclass H
    (fun l hl ↦ C.periodChar _ (hlat l hl)) hbase γ hclear
  let F := rescale (fun x : InfinitePlace E × n ↦ Φ x.1 (b : E)) C.series
  have hF (v) : alongLine v F = taylorAtZero
      (fun c : ℂ ↦ (C.theta ∘ Q) (c • ((fun x ↦ t x.1) * v)) C.index) := by
    let v' (x : InfinitePlace E × n) := Φ x.1 (b : E) * v x
    rw [show alongLine v F = alongLine v' C.series by simp [alongLine, F, v', rescale_rescale, Pi.mul_def],
      C.readsFrame]
    congr 1
    funext c
    apply congrArg (fun z ↦ C.theta z C.index)
    ext x
    simp [Q, v', Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_left_comm]
  have hco := hc.landsIn_endomorphism C.complexOpen u
  have hio := hi.landsIn_endomorphism C.integralOpen u
  have haxis (z) : cmActionFock E n a z = fun x ↦ d x.1 * z x := by
    ext x
    simp [a, d, mul_assoc]
  have hj := jetSeriesPi_eq_frame_mul_section_diagonal U W (W.finHeisenbergOp_mem_finitePart _ hφ)
    d t H s' C.index (by simpa using C.nonzero) C.point.complexPoint hco C.point.reads F hF
    (by intro z hz; rw [← haxis]; exact hs' C.index z hz)
  let D := SmoothChart.ofGroupLaw C.point.param C.point.centered C.point.law C.point.addition C.point.tangent
  let v (x : InfinitePlace E × n) := ιₚ (Φ x.1 (b : E))
  let g := coordinatePullback C.point.param C.point.centered C.frameUnit
  have hg : g ∈ D.ring := SmoothChart.ofGroupLaw_mem _ _ _ _ _ _
  have hv (x) : ‖v x‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp (Φ x.1)) b
  have hr : rescale v g ∈ (SmoothChart.maximal p _).ring := ⟨D.rescaled v hv, g, hg, rfl⟩
  have hss : (MvPowerSeries.map ιₚ) (s'.val C.index _ C.point.complexPoint) ∈
      (SmoothChart.maximal p _).ring := ⟨D, C.point.regular_mem (s'.prop.1.1 C.index) hco hio⟩
  refine ⟨_, (SmoothChart.maximal p _).ring.mul_mem hr hss, ?_⟩
  rw [hj, map_mul]
  dsimp only [F]
  rw [map_rescale, C.frame_eq, map_mul, rescale_rescale]
  simp [v, g, Pi.mul_def, Function.comp_def, mul_assoc]

end New.MarkedFrame

namespace New.Parameters

open CategoryTheory AlgebraicGeometry NumberField MarkedFrame MvPowerSeries Space Variety

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] {n : Type} [Fintype n] [DecidableEq n]
    (W : Space (P.E s) n 1) [W.IsStd]
    {O κ ι Y : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × n → ℂ)} {L : LineBundle A.left κ}
    {q : ℕ} {t : P.Φ s → ℂ} {f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ} [Fintype Y]

/-- One pointed integral presentation works at arbitrary nonzero algebraic
levels. Only Rosati adjointness for the given level is used, and both the
auxiliary integer and the presentation level are removed as local units. -/
theorem hasSmoothMarkedTranslates_of_cm_chart
    (C : ClearedThetaChart W (intVacuum W) U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) n) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) n b z) = b • U.expMap z)
    (hq : p.Coprime q) {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0)
    (hδadj : ∀ x y : A ⟶ A, L.picClass.pairing x (star δ • y) = L.picClass.pairing (δ • x) y) :
    HasSmoothMarkedTranslates W t δ f (SmoothChart.maximal p _) := by
  apply hasSmoothMarkedTranslates_of_rational
  intro γ m hm hγ
  have hqm := hq.mul_right hm
  let r := q * m
  have hr : r ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by change p.Coprime r at hqm; simpa [h] using hqm)
  let b : 𝓞 (P.E s) := m * star δ
  have ha : (q : 𝓞 (P.E s)) * b = (r : 𝓞 (P.E s)) * star δ := by simp [b, r, mul_assoc]
  have hstar : star ((q : 𝓞 (P.E s)) * b) = (r : 𝓞 (P.E s)) * δ := by simp [ha, mul_comm]
  have hγ' : (m : P.E s) • ((δ : P.E s) • γ) ∈ idealLattice (P.E s) n := by
    apply mem_idealLattice.mpr
    exact hγ
  have hl : ((star ((q : 𝓞 (P.E s)) * b) : 𝓞 (P.E s)) : P.E s) • γ ∈ idealLattice (P.E s) n := by
    rw [hstar]
    simpa [r, mul_smul, ← Nat.cast_smul_eq_nsmul (P.E s)] using (idealLattice _ _).nsmul_mem hγ' q
  have hadj (x y : A ⟶ A) : L.picClass.pairing x (((q : 𝓞 (P.E s)) * b) • y) =
      L.picClass.pairing (star ((q : 𝓞 (P.E s)) * b) • x) y := by
    rw [hstar, ha, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      pairing_comm x, hpar.pairing_nsmul_left, pairing_comm _ x, hδadj, hpar.pairing_nsmul_left]
  have hne : (q : 𝓞 (P.E s)) * b ≠ 0 := ha ▸ mul_ne_zero (Nat.cast_ne_zero.mpr hr) (by simpa using hδ)
  obtain ⟨H,hH,heq⟩ := C.factor_cm hc hi (W.finitePart.smul_mem _ W.vacElem_mem_finitePart)
    hΛ he b hne hadj γ hl
  let u (_ : P.Φ s × n) : ℂ_[p] := r
  apply SmoothChart.exists_factor_of_rescale (SmoothChart.maximal p _) u
    (fun _ ↦ hqm.norm_natCast_eq_one ℂ_[p]) hH
  have hs (τ : P.Φ s) : (q : ℂ) * Φ τ (b : P.E s) = (r : ℂ) * Φ τ (star (δ : P.E s)) := by
    simp [r, b, mul_assoc]
  simp_rw [hs, mul_assoc] at heq
  rw [W.jetSeriesPi_mul_eq_rescale (fun _ ↦ (r : ℂ)), map_rescale] at heq
  rw [rescale_rescale]
  simpa [u, intVacuum, Pi.mul_def, Function.comp_def, mul_comm] using heq

/-- The frame, translated regular section, gradient and cleared Hessians for
the actual finite datum at a nonzero CM level. The chosen translate is in
the standard module at this reading. -/
def integralFrameFactorization_of_cm_chart
    (C : ClearedThetaChart W (intVacuum W) U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) n) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) n b z) = b • U.expMap z)
    (hq : p.Coprime q) {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0)
    (hδadj : ∀ x y : A ⟶ A, L.picClass.pairing x (star δ • y) = L.picClass.pairing (δ • x) y)
    {χ : P.Φ s × n → P.E s →+* ℂ} (G : Comparisons P s p χ f)
    (x : n → 𝔸f (P.E s)) (hx : x ∈ integralAfter δ (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal)) :
    IntegralFrameFactorization ((W.jetSeriesPi (markedDerivativeScale t δ P.markedDiscrClearer)
      (W.finHeisenbergOp x (intVacuum W))).map ιₚ) :=
  Classical.choice (nonempty_integralFrameFactorization_of_comparisons W G _
    (hasSmoothMarkedTranslates_of_cm_chart W C hc hi hΛ hpar he hq hδ hδadj) x hx)

end New.Parameters
