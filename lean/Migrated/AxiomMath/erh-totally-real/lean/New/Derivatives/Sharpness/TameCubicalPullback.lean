import New.Derivatives.Vacuum.CubicalSectionDegree
import New.Derivatives.Vacuum.RankOneMarkedTranslates
import New.Derivatives.Vacuum.MarkedCMSection
import New.Derivatives.Sharpness.TameIndicatorSections

/-! # The tame translates of the product of the signed principal sections -/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry Variety NumberField
open scoped Classical

variable {R I J : Type} [CommRing R] [Fintype J] {A : Over (Spec (CommRingCat.of R))}
    {S : Scheme} (L : LineBundle S I) (π : J → (A.left ⟶ S))

/-- Tensor the pullbacks of the same integral section along all the projections.
The coefficient is zero outside the intersection of their charts. -/
def productPullbackSection {K : Type} [CommRing K] {X : Over (Spec (CommRingCat.of K))}
    (N : LineBundle X.left I) (π : J → (A.left ⟶ X.left)) (v : N.H0 K) :
    (LineBundle.pi fun j ↦ N.pull (π j)).H0 R := by
  let u (i : J → I) : PointFn A.left := fun B t ↦ ∏ j, v.val (i j) B (t ≫ π j)
  refine ⟨u, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i B C φ t ht
    change (∏ j, v.val (i j) C ((Spec.map φ ≫ t) ≫ π j)) = φ (∏ j, v.val (i j) B (t ≫ π j))
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [Category.assoc]
      exact v.prop.1.1 (i j) φ (t ≫ π j) ((landsIn_iInf t).1 ht j)
  · intro i i' B t ht ht'
    simp only [u, LineBundle.pi_transition, LineBundle.pull_transition, Finset.prod_apply, PointFn.pull]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦
      v.prop.1.2 _ _ _ _ ((landsIn_iInf t).1 ht j) ((landsIn_iInf t).1 ht' j)
  · intro i B t ht
    obtain ⟨j,hj⟩ : ∃ j, ¬LandsIn (t ≫ π j) (N.opens (i j)) := by
      simpa [LineBundle.pi, landsIn_iInf, landsIn_preimage] using ht
    exact Finset.prod_eq_zero (Finset.mem_univ j) (v.prop.2 _ _ _ hj)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {T : ERH.ThetaModel P s}
    {H : ERH.VacuumDescent.SerreTensorHeight P.F}

open ERH.VacuumDescent.CubicalFibreModel

/-- A marked identification of a line with the product of CM pullbacks of
the particular signed principal line. The comparison concerns frames and
scheme maps, independently of which section of the principal line is used. -/
structure SignedProductFrame (D : ThetaModelSection P s T H)
    {O : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec (CommRingCat.of O))}
    [IsAbelianScheme A] {I : Type} (L : LineBundle A.left I)
    (U : Uniformisation A (P.Φ s × J → ℂ)) (Q : (P.Φ s × J → ℂ) → (P.Φ s × J → ℂ))
    (θ : (P.Φ s × J → ℂ) → I → ℂ) where
  projection : J → (A.left ⟶ D.model.X)
  generic : ∀ z j, atGeneric U.expMap z ≫ projection j =
    D.chart.point (fun x ↦ Q z (x.1,j))
  comparison : I × (J → D.model.chart) → PointFn A.left
  isFrame : (L.mul ((LineBundle.pi fun j ↦ D.model.line.pull (projection j)).pull (𝟙 A.left)).inv).IsFrame comparison
  reads : ∀ z i j, θ z i ≠ 0 →
    (∀ b, LandsIn (D.chart.point (fun x ↦ Q z (x.1,b))) (D.model.line.opens (j b))) →
    θ z i * comparison (i,j) _ (atGeneric U.expMap z) = ∏ b, D.chart.basis (fun x ↦ Q z (x.1,b)) (j b)

/-- The integral section is the product of the actual signed section on the
cubical endpoint. The complex equality holds with its original scalar. -/
theorem SignedProductFrame.exists_vacuum {O : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A] {I : Type} {L : LineBundle A.left I}
    {U : Uniformisation A (P.Φ s × J → ℂ)} {Q : (P.Φ s × J → ℂ) → (P.Φ s × J → ℂ)}
    {θ : (P.Φ s × J → ℂ) → I → ℂ} {D : ThetaModelSection P s T H}
    (F : SignedProductFrame D L U Q θ)
    {B : ThetaTori.LatticeForm U.lattice} {χ : (P.Φ s × J → ℂ) → ℂ}
    (C : HasThetaCoords U.lattice (atGeneric U.expMap) L B χ θ)
    [DecidableEq J] (W : Space (P.E s) J 1) [W.IsStd] :
    ∃ v : L.H0 O, thetaEval C v = Space.entireTheta (T.a ^ Fintype.card J • W.vacElem) ∘ Q := by
  let N := LineBundle.pi fun j ↦ D.model.line.pull (F.projection j)
  let v := productPullbackSection D.model.line F.projection (integralSection D.section_mem)
  obtain ⟨f, -, read⟩ := exists_isPullbackVia (L := N) (𝟙 A) F.comparison F.isFrame
  refine ⟨f v, (thetaEval_eq_iff C _ _).2 ?_⟩
  intro i z hi
  let t := atGeneric U.expMap z
  choose j hj using fun b : J ↦ D.model.line.exists_landsIn (D.chart.point (fun x ↦ Q z (x.1,b)))
  have openJ : LandsIn t (N.opens j) := (landsIn_iInf t).2 fun b ↦
    landsIn_preimage.mpr ((F.generic z b).symm ▸ hj b)
  have ev := read v i j (CommRingCat.of ℂ) t ((C.hasFieldCoords z).landsIn_iff_isUnit i |>.2 hi.isUnit)
    (by simpa using openJ)
  simp only [Over.id_left, Category.comp_id] at ev
  have prodVac : Space.entireTheta (T.a ^ Fintype.card J • W.vacElem) (Q z) =
      ∏ b : J, T.F_vac (fun x ↦ Q z (x.1,b)) := by
    have hz : (fun _ : Unit ↦ (0 : 𝔸f (P.E s))) = 0 := rfl
    simpa [ERH.ThetaModel.F_vac, ← Space.entireThetaHom_apply, hz] using
      entireTheta_rho_finVec_vacuum_prod W T.a 0 (Q z)
  apply (eq_div_iff hi).2
  rw [ev, mul_comm _ (θ z i), ← mul_assoc, F.reads z i j hi hj, Function.comp_apply, prodVac]
  change (∏ b, _) * (∏ b, (integralSection D.section_mem).val (j b) _ (t ≫ F.projection b)) = _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [F.generic z b, ← D.vacuum_eq, D.chart.sectionFunction_eq D.section_mem (hj b)]
  exact congrArg (_ * ·) (ite_eq_left (hj b))

end New.LevelPrimeJetImage

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry NumberField Variety Space stdLattice
open scoped Classical

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {ε : n → ℤˣ} {ε' : n' → ℤˣ} (V : Space E n ε) (V' : Space E n' ε')
  (𝔪 : Modulus E)

/-- The adjoint of the chosen generator clears the actual rational representative
used by the generic Weil translation. -/
theorem tameRepresentative_cleared (β : 𝓞 E) (h𝔪 : 𝔪.ideal = .span {β})
    (b : n' × n → 𝔪.ResidueRing) :
    (star β : E) • tameRepresentative V V' 𝔪 b ∈ idealLattice E (n' × n) := by
  let a := algebraMap E (𝔸f E) (β : E)
  have hβ : (⟨a, coe_mem_Ô β⟩ : Ô E) ∈ Ideal.map (algebraMap (𝓞 E) (Ô E)) 𝔪.ideal := by
    rw [h𝔪, Ideal.map_span, Set.image_singleton]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hquot := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp (𝔪.reduction_eq_zero_iff.mpr hβ)
  let w := tameVacuumShift 𝔪 b
  have hw : star a • w ∈ stdLattice E (n' × n) := by
    intro i
    let u := (𝔪.reduction_surjective (b i)).choose
    have hi := star_mem_Ô (mul_mem (mul_mem (idem_mem_Ô 𝔪.places) hquot) u.2)
    change star a * star (idem 𝔪.places * (𝔪.generator⁻¹.val * u.val)) ∈ Ô E
    convert hi using 1
    simp only [star_mul']
    ring
  have diff := (exists_finiteImage_approx (V.hom V').vacElem_mem_finitePart w).choose_spec.1
  change finiteImage (tameRepresentative V V' 𝔪 b) - w ∈ stdLattice E (n' × n) at diff
  have hsum := add_mem (smul_mem_stdLattice (star_mem_Ô (coe_mem_Ô β)) diff) hw
  rw [mem_idealLattice, map_smul, ← algebraMap_smul (𝔸f E), ← star_algebraMap_finAdele]
  simpa only [a, smul_sub, sub_add_cancel] using hsum

/-- Use the regular CM action and its Rosati adjoint to construct an integral
lift for each of the original residue labels. -/
theorem exists_tameCMLift {O I K : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (U : Uniformisation A (InfinitePlace E × (n' × n) → ℂ)) (L : LineBundle A.left I)
    (N : LineBundle A.left K) (β : 𝓞 E) (hne : β ≠ 0) (h𝔪 : 𝔪.ideal = .span {β})
    (hΛ : U.lattice = realLattice E (n' × n))
    (hpull : N.picClass = (L.pull (β • 𝟙 A).left).picClass)
    (equivariant : ∀ (v : 𝓞 E) z, U.expMap (cmActionFock E (n' × n) v z) = v • U.expMap z)
    (adjoint : ∀ x y : A ⟶ A, L.picClass.pairing x (β • y) = L.picClass.pairing (star β • x) y)
    (b : n' × n → 𝔪.ResidueRing) :
    ∃ ψ : Module.End O (N.H0 O), IsTranslationLift N
      (U.expMap (realImage ((β : E)⁻¹ • -(tameRepresentative V V' 𝔪 b)))) ψ := by
  apply exists_isTranslationLift_iff.mpr
  rw [hpull]
  exact pairing_pull_cm_eq_zero β hne _ hΛ (tameRepresentative_cleared V V' 𝔪 β h𝔪 b) equivariant adjoint

end New.LevelPrimeJetImage

namespace New.LevelPrimeJetImage

open NumberField Space stdLattice
open scoped Classical

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {ε : n → ℤˣ} {ε' : n' → ℤˣ} (V : Space E n ε) (V' : Space E n' ε')
  (𝔪 : Modulus E)

/-- The rational half-level representatives are distinct modulo the
period lattice. Reduction of the conjugate support idempotent recovers the label. -/
theorem tameRepresentative_eq_of_sub_mem {b c : n' × n → 𝔪.ResidueRing}
    (h : tameRepresentative V V' 𝔪 b - tameRepresentative V V' 𝔪 c ∈ idealLattice E (n' × n)) :
    b = c := by
  let γ := tameRepresentative V V' 𝔪
  let w := tameVacuumShift (N := n' × n) 𝔪
  have diff (a) : finiteImage (γ a) - w a ∈ stdLattice E (n' × n) :=
    (exists_finiteImage_approx (V.hom V').vacElem_mem_finitePart (w a)).choose_spec.1
  have hd : w b - w c ∈ stdLattice E (n' × n) := by
    have hz : finiteImage (γ b - γ c) - ((finiteImage (γ b) - w b) - (finiteImage (γ c) - w c)) =
        w b - w c := by rw [map_sub]; abel
    exact hz ▸ sub_mem (mem_idealLattice.mp h) (sub_mem (diff b) (diff c))
  funext i
  let u (a : n' × n → 𝔪.ResidueRing) := (𝔪.reduction_surjective (a i)).choose
  let e : Ô E := ⟨idem 𝔪.places, idem_mem_Ô _⟩
  have hi := star_mem_Ô (hd i)
  have hh : 𝔪.generator⁻¹.val * ((e * (u b - u c) : Ô E) : 𝔸f E) ∈ Ô E := by
    convert hi using 1
    change 𝔪.generator⁻¹.val * (idem 𝔪.places * ((u b : 𝔸f E) - u c)) =
      star (star (idem 𝔪.places * (𝔪.generator⁻¹.val * u b)) -
        star (idem 𝔪.places * (𝔪.generator⁻¹.val * u c)))
    rw [star_sub, star_star, star_star]
    ring
  have zero := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mpr hh
  rw [𝔪.reduction_idem_mul, map_sub, sub_eq_zero] at zero
  exact (𝔪.reduction_surjective (b i)).choose_spec.symm.trans
    (zero.trans (𝔪.reduction_surjective (c i)).choose_spec)

variable {O : Type} [CommRing O] [ValuativeArc O]

/-- Roots of unity in the complex fraction field give units in the valuation ring. -/
private theorem exists_lift_torsionUnit (z : ℂ) (hz : IsOfFinOrder z) :
    ∃ a : Oˣ, algebraMap O ℂ a = z := by
  obtain ⟨m,hm,h⟩ := hz.exists_pow_eq_one
  have hint : IsIntegral O z :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by simp [h]⟩
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hp : a ^ m = 1 := IsFractionRing.injective O ℂ (by rw [map_pow, ha, h, map_one])
  have hu : IsUnit a := (isUnit_pow_iff hm.ne').mp (hp ▸ isUnit_one)
  exact ⟨hu.unit, by simpa using ha⟩

/-- The commutator in the actual integral model ring. -/
def integralPhase {N : Type} [Fintype N] [DecidableEq N] (r γ : N → E) : Oˣ :=
  (exists_lift_torsionUnit (O := O) (ratPhase r γ) (by
    simpa only [ratPhase_eq, selfDualAddChar_apply] using isOfFinOrder_ψf _)).choose

theorem integralPhase_spec {N : Type} [Fintype N] [DecidableEq N] (r γ : N → E) :
    algebraMap O ℂ (integralPhase (O := O) r γ) = ratPhase r γ :=
  (exists_lift_torsionUnit (ratPhase r γ) (by
    simpa only [ratPhase_eq, selfDualAddChar_apply] using isOfFinOrder_ψf _)).choose_spec

private theorem phase_pow_right {N : Type} [Fintype N] [DecidableEq N] (r γ : N → E) (m : ℕ) :
    ratPhase r (m • γ) = ratPhase r γ ^ m := by
  induction m with
  | zero => simp [ratPhase_eq]
  | succ m ih => rw [succ_nsmul, ratPhase_add_right, ih, pow_succ]

/-- Distinct labels of the half-level line retain distinct period characters
in the residue field, including at primes dividing the discriminant. -/
theorem tameResiduePhase_injective {p M : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (β : 𝓞 E) (h𝔪 : 𝔪.ideal = .span {β}) (hM : β * star β = (M : 𝓞 E)) (hp : ¬ p ∣ M) :
    Function.Injective fun (b : n' × n → 𝔪.ResidueRing) (r : idealLattice E (n' × n)) ↦
      IsLocalRing.residue O (integralPhase (O := O) (r : n' × n → E) (-(tameRepresentative V V' 𝔪 b)) : O) := by
  intro b c he
  let γ := tameRepresentative V V' 𝔪
  let v := γ b - γ c
  have hmul (a) : M • γ a ∈ idealLattice E (n' × n) := by
    rw [← Nat.cast_smul_eq_nsmul E]
    have hh : (M : E) = (β : E) * star (β : E) := by exact_mod_cast hM.symm
    rw [hh, mul_smul]
    exact smul_mem_idealLattice (coe_mem_Ô β) (tameRepresentative_cleared V V' 𝔪 β h𝔪 a)
  have hv : M • v ∈ idealLattice E (n' × n) := by
    simpa only [v, smul_sub] using sub_mem (hmul b) (hmul c)
  apply tameRepresentative_eq_of_sub_mem V V' 𝔪
  apply mem_idealLattice_iff_ratPhase.mpr
  intro r hr
  let u (x) := integralPhase (O := O) (-r) (-(γ x))
  let a := u c / u b
  have hab : (a : O) * (u b : O) = (u c : O) := congrArg Units.val (div_mul_cancel (u c) (u b))
  have phase : algebraMap O ℂ (a : O) = ratPhase v r := by
    apply mul_right_cancel₀ (show algebraMap O ℂ (u b : O) ≠ 0 from ((u b).isUnit.map _).ne_zero)
    rw [← map_mul, hab, ratPhase_swap r]
    simp only [u, integralPhase_spec, ← ratPhase_add_right]
    congr 1
    dsimp [v]
    abel
  have hr1 : IsLocalRing.residue O (a : O) = 1 := by
    have h := congrFun he ⟨-r,neg_mem hr⟩
    change IsLocalRing.residue O (u b : O) = IsLocalRing.residue O (u c : O) at h
    apply mul_right_cancel₀ ((u b).isUnit.map (IsLocalRing.residue O)).ne_zero
    rw [← map_mul, hab, one_mul, h]
  have hz : ratPhase v r ^ M = 1 := by
    rw [ratPhase_swap r, ← phase_pow_right]
    exact (mem_idealLattice_iff_ratPhase.mp (neg_mem hr)) _ hv
  have hpow : (a : O) ^ M = 1 := IsFractionRing.injective O ℂ (by rw [map_pow, phase, hz, map_one])
  have hunit : IsUnit (M : O) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    rw [map_natCast]; exact fun h ↦ hp ((CharP.cast_eq_zero_iff _ p _).mp h))
  by_contra hc
  have ha : (a : O) ≠ 1 := fun h ↦ hc (by rw [← phase, h, map_one])
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _ |>.mpr
    (isUnit_of_dvd_unit (sub_one_dvd_natCast_of_pow_eq_one hpow ha) hunit))
    (by rw [map_sub, hr1, map_one, sub_self])
end New.LevelPrimeJetImage

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry NumberField Variety Space stdLattice Module
open scoped Classical

variable {E N O I J : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N]
    [CommRing O] [ValuativeArc O] {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    [ModuleObj (𝓞 E) A] (U : Uniformisation A (InfinitePlace E × N → ℂ))
    (L : LineBundle A.left J) (K : LineBundle A.left I) (β : 𝓞 E) (hne : β ≠ 0)
    (hΛ : U.lattice = realLattice E N) (hpull : K.picClass = (L.pull (β • 𝟙 A).left).picClass)
    (equivariant : ∀ (a : 𝓞 E) z, U.expMap (cmActionFock E N a z) = a • U.expMap z)
    (adjoint : ∀ x y : A ⟶ A, L.picClass.pairing x (β • y) = L.picClass.pairing (star β • x) y)
    {χ : (InfinitePlace E × N → ℂ) → ℂ} {θ : (InfinitePlace E × N → ℂ) → I → ℂ}
    (C : HasThetaCoords U.lattice (atGeneric U.expMap) K (pullForm (cmActionFock E N β) (fockForm _)) χ θ)
    (hχ : ∀ z ∈ U.lattice, IsOfFinOrder (χ z))

omit [DecidableEq N] in
include hne hΛ hpull equivariant adjoint hχ in
/-- An adjoint-cleared rational shift on the target of the CM pullback
acts on every integral section, up to one common unit for the lift. -/
theorem exists_pullback_shift (t : N → E) (ht : ((star β : 𝓞 E) : E) • t ∈ idealLattice E N) :
    ∃ (Ψ : End O (K.H0 O)) (u : Oˣ),
      IsTranslationLift K (U.expMap (realImage ((β : E)⁻¹ • t))) Ψ ∧
      ∀ (w : K.H0 O) (f : (InfinitePlace E × N → ℂ) → ℂ),
        thetaEval C w = f ∘ cmActionFock E N β →
        thetaEval C (Ψ w) = (algebraMap O ℂ u • ratShift t f) ∘ cmActionFock E N β := by
  let a := (β : E)⁻¹ • t
  have kernel := pairing_pull_cm_eq_zero (L := L) β hne (-t) hΛ
    (by simpa only [smul_neg, neg_mem_iff] using ht) equivariant adjoint
  rw [neg_neg, ← hpull] at kernel
  obtain ⟨Ψ,hΨ⟩ := exists_isTranslationLift_iff.mpr kernel
  obtain ⟨m,hm,ha⟩ := ERH.VacuumDescent.exists_nat_pos_smul_mem_idealLattice a
  have tors : m • realImage a ∈ U.lattice := by
    rw [hΛ]
    refine mem_realLattice.mpr ⟨m • a, ?_, realImageHom.map_nsmul m a⟩
    simpa only [Nat.cast_smul_eq_nsmul] using ha
  obtain ⟨u,hu⟩ := exists_thetaEval_eq_unit_smul_thetaShift C (realImage a) hm tors (hχ _ tors) hΨ
  have ha' : (β : E) ≠ 0 := by exact_mod_cast hne
  have Q : cmActionFock E N β (realImage a) = realImage t := by
    rw [cmActionFock_realImage, show (β : E) • a = t by simp [a, smul_smul, ha']]
  refine ⟨Ψ,u,hΨ,fun w f hw ↦ ?_⟩
  rw [hu, hw]
  funext z
  simp [thetaShift_apply, ratShift, Q, Algebra.smul_def]

omit [DecidableEq N] in
private theorem integral_semichar (r : N → E) :
    ∃ a : Oˣ, algebraMap O ℂ a = semichar (finiteImage r) :=
  exists_lift_torsionUnit _ (isOfFinOrder_semichar _)

/-- The commutator gives the eigenvalue on the unnormalized translate of
the scaled vacuum. The sign of the period contributes the same unit to
all eigenvalues. -/
theorem vacuumTranslate_eigen {ε : N → ℤˣ} (W : Space E N ε) [W.IsStd]
    (c : ℂ) (r : idealLattice E N) :
    ∃ a : Oˣ, ∀ t : N → E,
      ratShift (r : N → E) (ratShift t (entireTheta (c • W.vacElem))) =
        (algebraMap O ℂ a * ratPhase (r : N → E) t) • ratShift t (entireTheta (c • W.vacElem)) := by
  obtain ⟨a,ha⟩ := integral_semichar (O := O) (r : N → E)
  have h := W.isThetaFunction_vacElem.signedShift_eq r.val r.property
  rw [signedShift_apply, ← ha] at h
  have hx : algebraMap O ℂ (a⁻¹ : Oˣ) • (entireTheta W.vacElem) =
      ratShift r.val (entireTheta W.vacElem) := by
    conv_lhs => rw [← h, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]
  refine ⟨a⁻¹,fun t ↦ ?_⟩
  rw [ratShift_comm, ← entireThetaHom_apply, map_smul, map_smul, entireThetaHom_apply, ← hx]
  simp only [map_smul, smul_smul]
  congr 1
  ring

end New.LevelPrimeJetImage
