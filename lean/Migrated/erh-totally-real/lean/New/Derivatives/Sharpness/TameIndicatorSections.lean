import New.Derivatives.Sharpness.IndicatorSectionTaylor

/-!
# Physical tame indicators and the translated primitive section

Away from the level, Fourier inversion of the original finite Weil data has
unit denominator. Thus the image of their marked jets is the image of the
actual Heisenberg translates of the vacuum. Only those translates need to
be compared with integral sections.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open NumberField Space Matrix stdLattice MvPowerSeries JetModuleCriterion
open scoped Classical

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s') (𝔪 : Modulus E)

/-- The finite adelic displacement associated to a residue character. -/
def tameVacuumShift {N : Type} (b : N → 𝔪.ResidueRing) : N → 𝔸f E :=
  star (idem 𝔪.places • 𝔪.generator⁻¹.val • fun i ↦
    ((𝔪.reduction_surjective (b i)).choose : 𝔸f E))

omit [WeilData E] in
private theorem tameVacuumShift_isotropic {N : Type} [Fintype N] (b : N → 𝔪.ResidueRing) :
    star (tameVacuumShift 𝔪 b) ⬝ᵥ tameVacuumShift 𝔪 b = 0 := by
  have hz (w : N → 𝔸f E) :
      star (star (idem 𝔪.places • w)) ⬝ᵥ star (idem 𝔪.places • w) = 0 := by
    rw [star_star, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      idem_mul_star 𝔪.isConjDisjoint_places, zero_smul]
  exact hz _

/-- Rational representatives with the same action on the vacuum as the
residue-character translations. -/
def tameRepresentative (b : n' × n → 𝔪.ResidueRing) : n' × n → E :=
  (exists_finiteImage_approx (V.hom V').vacElem_mem_finitePart (tameVacuumShift 𝔪 b)).choose

/-- On the half support the quadratic correction vanishes. The rational
Schrödinger reading therefore agrees with the signed adelic translation
on the vacuum with its original normalization. -/
theorem tameVacuumTranslate_eq_rho (b : n' × n → 𝔪.ResidueRing) :
    (V.hom V').finHeisenbergOp (tameVacuumShift 𝔪 b) (V.hom V').vacElem =
      (V.hom V').ϱ (finVec (finiteImage (tameRepresentative V V' 𝔪 b))) (V.hom V').vacElem := by
  rw [(V.hom V').finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero (tameVacuumShift_isotropic 𝔪 b)]
  exact (exists_finiteImage_approx (V.hom V').vacElem_mem_finitePart _).choose_spec.2.symm

/-- The signed Heisenberg translate has the finite Weil datum of the
corresponding additive character, with coefficient one. -/
theorem tameVacuumTranslate_eq_modDatum (b : n' × n → 𝔪.ResidueRing) :
    (V.hom V').finHeisenbergOp (tameVacuumShift 𝔪 b) (V.hom V').vacElem =
      modDatum V V' 𝔪 (fun y ↦ 𝔪.primAddChar (matrixToVec y ⬝ᵥ b)) Fock.vacVector := by
  let u (i : n' × n) := (𝔪.reduction_surjective (b i)).choose
  have hu : 𝔪.reduction ∘ u = b := funext fun i ↦ (𝔪.reduction_surjective (b i)).choose_spec
  rw [(V.hom V').finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero (tameVacuumShift_isotropic 𝔪 b),
    modDatum_vacVector]
  have eqn := 𝔪.schrodingerOp_char_eq_translate_projOn (V.hom V') (f := (V.hom V').vacElem) u
  rw [hu, projOn_vacElem] at eqn
  exact eqn.symm

open CategoryTheory AlgebraicGeometry New.Variety in
/-- On a pulled-back line, a single integral vacuum section and an integral
lift of the geometric translation give the required normalized weight
section. The scalar from the theta group is a unit of the model ring. -/
theorem tameWeight_eq_thetaEval_of_translation [(V.hom V').IsStd]
    {O I X : Type} [CommRing O] [ValuativeArc O] [FinComplexSpace X]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A] {L : LineBundle A.left I}
    (U : Uniformisation A X) (Q : X →L[ℂ] (InfinitePlace E × (n' × n) → ℂ))
    {χ : X → ℂ} {θ : X → I → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) L (pullForm Q (fockForm _)) χ θ)
    (s : L.H0 O) (c : ℂ)
    (base : thetaEval H s = Space.entireTheta (c • (V.hom V').vacElem) ∘ Q)
    (b : n' × n → 𝔪.ResidueRing) (a : X)
    (atShift : Q a = realImage (-(tameRepresentative V V' 𝔪 b)))
    {N : ℕ} (hN : N ≠ 0) (tors : N • a ∈ U.lattice) (period : IsOfFinOrder (χ (N • a)))
    {Φ : Module.End O (L.H0 O)} (lift : IsTranslationLift L (U.expMap a) Φ) :
    ∃ r : Oˣ, thetaEval H ((r : O) • Φ s) =
      Space.entireTheta (c • (V.hom V').finHeisenbergOp (tameVacuumShift 𝔪 b) (V.hom V').vacElem) ∘ Q := by
  obtain ⟨r,hr⟩ := exists_thetaEval_eq_unit_smul_thetaShift H a hN tors period lift
  refine ⟨r⁻¹, ?_⟩
  let ρ := (V.hom V').ϱ (finVec (finiteImage (tameRepresentative V V' 𝔪 b)))
  have shift : c • ρ (V.hom V').vacElem = ρ (c • (V.hom V').vacElem) := (map_smul ρ _ _).symm
  rw [map_smul, hr, base, tameVacuumTranslate_eq_rho, shift, Space.entireTheta_rho]
  funext z
  simp only [Pi.smul_apply, Algebra.smul_def (R := O), smul_eq_mul, ← mul_assoc,
    ← map_mul, Units.inv_mul, map_one, one_mul]
  simp [thetaShift_apply, ratShift, atShift]

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- After any semilinear reading, including the marked Taylor reading,
the original residue indicators and the vacuum translates generate the same
valuation-ring module when the residue order is prime to p. -/
theorem span_tameIndicator_eq_translates {Y : Type*} [AddCommGroup Y] [Module ℂ_[p] Y]
    (J : 𝒮 (V.hom V') →ₛₗ[ιₚ] Y) (hp : p.Coprime (Fintype.card 𝔪.ResidueRing)) :
    Submodule.span (valRingCp p) (Set.range fun y ↦
      J (modDatum V V' 𝔪 (Pi.single y 1) Fock.vacVector)) =
    Submodule.span (valRingCp p) (Set.range fun b ↦
      J ((V.hom V').finHeisenbergOp (tameVacuumShift 𝔪 b) (V.hom V').vacElem)) := by
  let N := n' × n → 𝔪.ResidueRing
  let u (b : N) (i : n' × n) := (𝔪.reduction_surjective (b i)).choose
  have hu (b : N) : 𝔪.reduction ∘ u b = b := funext fun i ↦ (𝔪.reduction_surjective (b i)).choose_spec
  have hcard : ‖(Fintype.card N : ℂ_[p])‖ = 1 := by
    rw [show Fintype.card N = Fintype.card 𝔪.ResidueRing ^ Fintype.card (n' × n) from Fintype.card_fun,
      Nat.cast_pow, norm_pow, hp.norm_natCast_eq_one ℂ_[p], one_pow]
  have unit (z : 𝔪.ResidueRing) : ‖(ιₚ (𝔪.primAddChar z) : ℂ_[p])‖ = 1 := by
    obtain ⟨u, rfl⟩ := 𝔪.reduction_surjective z
    rw [𝔪.primAddChar_reduction, selfDualAddChar_apply]
    exact ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
  have mul_mem (M : Submodule (valRingCp p) Y) {v : Y} (hv : v ∈ M)
      (r : ℂ_[p]) (hr : ‖r‖ = 1) : r • v ∈ M :=
    M.smul_mem (⟨r, hr.le⟩ : valRingCp p) hv
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨y, rfl⟩
    have hsing : (Pi.single y (1 : ℂ)) ∘ vecToMatrix = Pi.single (matrixToVec y) 1 := by
      ext x
      simp only [Function.comp_apply, Pi.single_apply]
      have e : vecToMatrix x = y ↔ x = matrixToVec y := by
        constructor
        · intro h; exact congrArg matrixToVec h
        · rintro rfl; rfl
      simp only [e]
    dsimp only
    rw [modDatum_vacVector, hsing, 𝔪.schrodingerOp_single_eq_mean_translate_projOn _ _ _ hu,
      projOn_vacElem, map_sum]
    apply Submodule.sum_mem
    intro b _
    rw [map_smulₛₗ, map_smulₛₗ, map_inv₀, map_natCast]
    apply mul_mem _ _ _ (by rw [norm_inv, hcard, inv_one])
    apply mul_mem _ _ _ (unit _)
    exact Submodule.subset_span ⟨b, rfl⟩
  · rintro _ ⟨b, rfl⟩
    dsimp only
    rw [tameVacuumTranslate_eq_modDatum, modDatum_eq_sum, map_sum]
    apply Submodule.sum_mem
    intro y _
    rw [map_smulₛₗ]
    apply mul_mem _ _ _ (unit _)
    exact Submodule.subset_span ⟨y, rfl⟩

section SectionMatrix

open AlgebraicGeometry CategoryTheory

variable {R σ Y : Type} [CommRing R] [IsLocalRing R] [Fintype σ] [DecidableEq σ] [Fintype Y]
    {m d : ℕ} [CharP (IsLocalRing.ResidueField R) p] [Algebra R ℂ_[p]]

omit [PadicPlace p] in
/-- In the tame chart the ordinary section basis itself gives the integral
matrix. Both character groups in the exact-image theorem are trivial. -/
theorem LevelSectionChart.span_of_tameWeights (G : LevelSectionChart R σ Unit Unit Y m d)
    (φ : R →+* valRingCp p) (hφ : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap R ℂ_[p] r)
    (degree : 3*d ≤ m) (f : MvPowerSeries σ ℂ_[p]) {T : σ → MvPowerSeries σ ℂ_[p]}
    (hT : ∀ i, constantCoeff (T i) = 0) :
    Submodule.span (valRingCp p) (Set.range fun y : Y ↦ jetFrameMap (R := R) d f hT
      (sectionExpansion G.L G.i G.tower (G.weight (((),()),y)))) =
      jetFrameLattice (R := valRingCp p) d f hT := by
  classical
  let χ : Unit → Unit →* Rˣ := fun _ ↦ 1
  obtain ⟨_, _, span⟩ := G.exactImage φ hφ degree (fun _ ↦ ⟨0, rfl⟩)
    (by simp [(Fact.out : p.Prime).ne_one]) 1 χ χ (by simp [χ]) f hT (1 : ℂ_[p])
  have col (v : (Unit × Unit) × Y) :
      clearedWeightSection G.L G.weight 1 χ χ v = G.weight (((),()),v.2) := by
    simp [clearedWeightSection, clearedIndicator, χ, Fintype.sum_prod_type]
  have ran : (Set.range fun v : (Unit × Unit) × Y ↦ jetFrameMap d f hT
        (sectionExpansion G.L G.i G.tower (G.weight (((),()),v.2)))) =
      Set.range fun y : Y ↦ jetFrameMap d f hT (sectionExpansion G.L G.i G.tower (G.weight (((),()),y))) := by
    ext w
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v.2, hv⟩, fun ⟨y, hy⟩ ↦ ⟨(((),()),y), hy⟩⟩
  have idMap : ((LinearMap.lsmul ℂ_[p] (JetSpace σ d ℂ_[p]) 1).restrictScalars (valRingCp p)) =
      LinearMap.id := by ext v; simp
  simpa only [LinearMap.comp_apply, col, one_smul, ran, idMap, Submodule.map_id] using span

end SectionMatrix

/-- The matrix uses integral generators, so each translated section can be
normalized by its own integral unit. -/
theorem span_tameIndicator_eq_frame {σ R : Type} [Fintype σ] [DecidableEq σ]
    [CommRing R] [IsLocalRing R] [CharP (IsLocalRing.ResidueField R) p] [Algebra R ℂ_[p]]
    {d m : ℕ} (G : LevelSectionChart R σ Unit Unit (n' × n → 𝔪.ResidueRing) m d)
    (φ : R →+* valRingCp p) (hφ : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap R ℂ_[p] r)
    (degree : 3*d ≤ m) (hp : p.Coprime (Fintype.card 𝔪.ResidueRing))
    (J : 𝒮 (V.hom V') →ₛₗ[ιₚ] JetSpace σ d ℂ_[p])
    (f : MvPowerSeries σ ℂ_[p]) {T : σ → MvPowerSeries σ ℂ_[p]} (hT : ∀ i, constantCoeff (T i) = 0)
    (reads : ∀ b, ∃ u : Rˣ, J ((V.hom V').finHeisenbergOp (tameVacuumShift 𝔪 b) (V.hom V').vacElem) =
      jetFrameMap d f hT (sectionExpansion G.L G.i G.tower ((u : R) • G.weight (((),()),b)))) :
    Submodule.span (valRingCp p) (Set.range fun y ↦ J (modDatum V V' 𝔪 (Pi.single y 1) Fock.vacVector)) =
      jetFrameLattice (R := valRingCp p) d f hT := by
  rw [span_tameIndicator_eq_translates V V' 𝔪 J hp, ← G.span_of_tameWeights φ hφ degree f hT]
  let w := fun b ↦ jetFrameMap d f hT (sectionExpansion G.L G.i G.tower (G.weight (((),()),b)))
  let v := fun b ↦ J ((V.hom V').finHeisenbergOp (tameVacuumShift 𝔪 b) (V.hom V').vacElem)
  have hu (b) : ∃ c : (valRingCp p)ˣ, v b = c • w b := by
    obtain ⟨u, h⟩ := reads b
    refine ⟨Units.map φ.toMonoidHom u, ?_⟩
    rw [map_smul, map_smul] at h
    change v b = (φ (u : R) : valRingCp p) • w b
    apply h.trans
    change (u : R) • w b = φ (u : R) • w b
    rw [← algebraMap_smul ℂ_[p] (u : R), ← algebraMap_smul ℂ_[p] (φ (u : R)), hφ]
  change Submodule.span (valRingCp p) (Set.range v) = Submodule.span (valRingCp p) (Set.range w)
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨b, rfl⟩
    obtain ⟨u, he⟩ := hu b
    rw [he]
    exact Submodule.smul_mem _ (u : valRingCp p) (Submodule.subset_span ⟨b, rfl⟩)
  · rintro _ ⟨b, rfl⟩
    obtain ⟨u, he⟩ := hu b
    rw [show w b = u⁻¹ • v b by simp [he]]
    exact Submodule.smul_mem _ ((u⁻¹ : (valRingCp p)ˣ) : valRingCp p) (Submodule.subset_span ⟨b, rfl⟩)

end New.LevelPrimeJetImage
