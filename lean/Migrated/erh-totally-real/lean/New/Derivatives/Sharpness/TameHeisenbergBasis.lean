import New.Derivatives.Sharpness.TameOrbitReduction
import New.Derivatives.Sharpness.TameVacuumChart

/-!
# Off-level Heisenberg weight basis on the special fibre

At every off-level prime `p ∤ D.M` (including `p = 2` and wild ramified primes), the reduced
tame translates `pullSections (residue R) cart.w rfl (Φ b vacuum)` form a `ResidueField R`-basis
of `(L.pull ι_fib).H0 (ResidueField R)` automatically from:

1. Primitivity of the single 1-copy vacuum section (`pullSections (residue R) cart.w rfl vacuum ≠ 0`),
2. The Riemann–Roch dimension upper bound `finrank ≤ |𝔪.ResidueRing|`, and
3. Constant global functions on the special fibre (`HasConstFunctions F_fib.hom`, already required
   by `LevelSectionChart`).

This composes `TameCubicalPullback.{exists_pullback_shift, vacuumTranslate_eigen,
tameResiduePhase_injective, SignedProductFrame.exists_vacuum}` and
`TameOrbitReduction.exists_reduced_operator` with simultaneous-eigenvector linear independence,
eliminating `h_red_basis` completely from `OneCopyTameVacuumChart.exists_ofCMModel` and connecting
`OneCopyTameVacuumChart` directly to `ThetaModelSection` / `SignedProductFrame`.
-/

noncomputable section

namespace ERH.GeometricSuppliers

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.stdLattice MvPowerSeries
  JetModuleCriterion New.LevelPrimeJetImage New.Variety New.MarkedFrame New.IntegralSectionJets
open IsLocalRing (ResidueField residue)
open scoped Classical MonoidalCategory

section LinearAlgebra

/-- Nonzero simultaneous eigenvectors of a family of linear endomorphisms with pairwise distinct
eigencharacters are linearly independent over any field `κ`. -/
theorem linearIndependent_of_simultaneous_eigenvectors {κ W A B : Type*} [Field κ]
    [AddCommGroup W] [Module κ W]
    (T : A → Module.End κ W) (v : B → W) (χ : B → A → κ)
    (hne : ∀ b, v b ≠ 0)
    (heig : ∀ b a, T a (v b) = χ b a • v b)
    (hinj : Function.Injective χ) :
    LinearIndependent κ v := by
  rw [linearIndependent_iff']
  have hstrong : ∀ n : ℕ, ∀ (s : Finset B), s.card = n →
      ∀ (g : B → κ), (∑ b ∈ s, g b • v b = 0) → ∀ b ∈ s, g b = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hs g hsum b hb
      by_contra hgb
      by_cases hex : ∃ b' ∈ s, b' ≠ b ∧ g b' ≠ 0
      · obtain ⟨b', hb', hne_b, hgb'⟩ := hex
        have hχ_ne : χ b' ≠ χ b := fun h ↦ hne_b (hinj h)
        obtain ⟨a, ha⟩ : ∃ a, χ b' a ≠ χ b a := by
          by_contra hall
          push Not at hall
          exact hχ_ne (funext hall)
        have hsum' : ∑ x ∈ s.erase b, (g x * (χ x a - χ b a)) • v x = 0 := by
          have h1 : T a (∑ x ∈ s, g x • v x) - χ b a • (∑ x ∈ s, g x • v x) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_self]
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
          have h2 : ∑ x ∈ s, (T a (g x • v x) - χ b a • (g x • v x)) =
              ∑ x ∈ s, (g x * (χ x a - χ b a)) • v x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [map_smul, heig x a, smul_smul, smul_smul, ← sub_smul]
            congr 1
            ring
          rw [h2] at h1
          have h3 := Finset.add_sum_erase s (fun x ↦ (g x * (χ x a - χ b a)) • v x) hb
          rw [sub_self, mul_zero, zero_smul, zero_add] at h3
          exact h3.trans h1
        have hcard : (s.erase b).card < n := by
          rw [← hs]
          exact Finset.card_erase_lt_of_mem hb
        have hzero := ih (s.erase b).card hcard (s.erase b) rfl
          (fun x ↦ g x * (χ x a - χ b a)) hsum' b' (Finset.mem_erase.2 ⟨hne_b, hb'⟩)
        exact mul_ne_zero hgb' (sub_ne_zero.2 ha) hzero
      · push Not at hex
        have hsingle : ∑ x ∈ s, g x • v x = g b • v b :=
          Finset.sum_eq_single b (fun x hx hxb ↦ by rw [hex x hx hxb, zero_smul])
            (fun h ↦ absurd hb h)
        rw [hsingle] at hsum
        exact hgb ((smul_eq_zero.1 hsum).resolve_right (hne b))
  intro s g hsum b hb
  exact hstrong s.card s rfl g hsum b hb

/-- Finite-dimensional upgrade: `|B|` nonzero simultaneous eigenvectors with distinct
eigencharacters in a space of dimension `≤ |B|` form a basis (linearly independent and spanning). -/
theorem basis_of_simultaneous_eigenvectors {κ W A B : Type*} [Field κ]
    [AddCommGroup W] [Module κ W] [Fintype B] [FiniteDimensional κ W]
    (T : A → Module.End κ W) (v : B → W) (χ : B → A → κ)
    (hne : ∀ b, v b ≠ 0)
    (heig : ∀ b a, T a (v b) = χ b a • v b)
    (hinj : Function.Injective χ)
    (hdim : Module.finrank κ W ≤ Fintype.card B) :
    LinearIndependent κ v ∧ Submodule.span κ (Set.range v) = ⊤ := by
  have hli : LinearIndependent κ v :=
    linearIndependent_of_simultaneous_eigenvectors T v χ hne heig hinj
  refine ⟨hli, Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)⟩
  rw [finrank_span_eq_card hli]
  exact hdim

end LinearAlgebra

section OffLevelHeisenbergBasis

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : New.Parameters k}
  {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {𝔪 : New.Modulus D.E}
  {p : ℕ} [Fact p.Prime] [New.PadicPlace p]

private lemma piM_mul_star_eq_M (D : New.Data P) : D.piM * star D.piM = (D.M : 𝓞 D.E) := by
  have h2 := congrArg (algebraMap (𝓞 P.F) (𝓞 D.E)) D.piMBar_mul_star
  simp only [map_mul, map_natCast] at h2
  have hstar_map : algebraMap (𝓞 P.F) (𝓞 D.E) (star D.piMBar) = D.piM := by
    apply Subtype.ext
    change algebraMap P.F D.E ((star D.piMBar : 𝓞 P.F) : P.F) =
      (star (algebraMap (𝓞 P.F) (𝓞 D.E) D.piMBar) : 𝓞 D.E).val
    rw [New.coe_star_ringOfIntegers, New.coe_star_ringOfIntegers, New.map_star_CM]
    rfl
  have hpiM_star : star D.piM = algebraMap (𝓞 P.F) (𝓞 D.E) D.piMBar := by
    change star (star (algebraMap (𝓞 P.F) (𝓞 D.E) D.piMBar)) = _
    exact star_star _
  rw [hpiM_star, ← hstar_map, mul_comm, h2, show D.M = D.levelPrime 0 * D.levelPrime 1 from rfl,
    Nat.cast_mul]

omit [New.PadicPlace p] in
/-- Core simultaneous-eigenvector data for reduced tame translates (ZERO `FiniteDimensional`
and ZERO `h_dim` hypotheses): produces the reduced Heisenberg operators `T_fib r` preserving the
liftable subspace `(pullSections (residue R) cart.w rfl).range`, with pairwise distinct
eigencharacters separating all `|𝔪.ResidueRing|` reduced translates `red (Φ b vacuum) ≠ 0`. -/
private theorem tameTranslates_eigen_data
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    {R I I₀ : Type} [CommRing R] [New.ValuativeArc R] [CharP (ResidueField R) p]
    {A : Over (Spec (CommRingCat.of R))} [New.IsAbelianScheme A] [ModuleObj (𝓞 D.E) A]
    {F_fib : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj F_fib]
    (ι_fib : F_fib.left ⟶ A.left)
    (cart : IsPullback ι_fib F_fib.hom A.hom (specMap (residue R)))
    (L₀ : LineBundle A.left I₀) (L : LineBundle A.left I)
    (hF_const : HasConstFunctions F_fib.hom)
    (hL_pull : L.picClass = (L₀.pull (D.piM • 𝟙 A).left).picClass)
    (unif : New.Uniformisation A ((D.Φ × (Unit × Unit)) → ℂ))
    (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ) (θ : ((D.Φ × (Unit × Unit)) → ℂ) → I → ℂ)
    (lattice : unif.lattice = realLattice D.E (Unit × Unit))
    (he : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v)
    (hadj : ∀ x y : A ⟶ A, L₀.picClass.pairing x (D.piM • y) = L₀.picClass.pairing (star D.piM • x) y)
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
    (finiteChar : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v))
    (vacuum : L.H0 R)
    (base : thetaEval theta vacuum =
      Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D)
    (h_vac_red : pullSections (residue R) cart.w rfl vacuum ≠ 0)
    (Φ : (Unit × Unit → 𝔪.ResidueRing) → Module.End R (L.H0 R))
    (hΦ : ∀ b, IsTranslationLift L (unif.expMap (realImage (tameOneCopyRationalShift 𝔪 b))) (Φ b)) :
    let κ := ResidueField R
    let red : L.H0 R →ₛₗ[residue R] (L.pull ι_fib).H0 κ := pullSections (residue R) cart.w rfl
    ∃ (Ψ : idealLattice D.E (Unit × Unit) → Module.End R (L.H0 R))
      (T_fib : idealLattice D.E (Unit × Unit) → Module.End κ ((L.pull ι_fib).H0 κ))
      (χ_fib : (Unit × Unit → 𝔪.ResidueRing) → idealLattice D.E (Unit × Unit) → κ),
      (∀ b, red (Φ b vacuum) ≠ 0) ∧
      (∀ r w, T_fib r (red w) = red (Ψ r w)) ∧
      (∀ b r, T_fib r (red (Φ b vacuum)) = χ_fib b r • red (Φ b vacuum)) ∧
      Function.Injective χ_fib := by
  let κ := ResidueField R
  let red : L.H0 R →ₛₗ[residue R] (L.pull ι_fib).H0 κ := pullSections (residue R) cart.w rfl
  let theta' : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
      (pullForm (Space.cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ :=
    tameOneCopyCMMap_eq_cmActionFock D ▸ theta
  have htheta'_eq : ∀ s : L.H0 R, thetaEval theta' s = thetaEval theta s := by
    intro s
    cases tameOneCopyCMMap_eq_cmActionFock D
    rfl
  -- Step 1: Each reduced translate `red (Φ b vacuum)` is nonzero by `TameOrbitReduction.exists_reduced_operator`.
  have h_red_ne (b : Unit × Unit → 𝔪.ResidueRing) : red (Φ b vacuum) ≠ 0 := by
    obtain ⟨T, hT_inj, hT_comm⟩ := exists_reduced_operator ι_fib (residue R) cart L
      (asIso (translation (unif.expMap (realImage (tameOneCopyRationalShift 𝔪 b)))))
      (hΦ b) hF_const h_vac_red
    rw [← hT_comm vacuum]
    exact fun h0 ↦ h_vac_red (hT_inj (h0.trans (map_zero T).symm))
  -- Step 2: Evaluate each `Φ b vacuum` as a unit multiple of `ratShift (-tameRepresentative 𝔪 b)` of vacuum.
  have h_eval_b (b : Unit × Unit → 𝔪.ResidueRing) :
      ∃ u_b : Rˣ, thetaEval theta' (Φ b vacuum) =
        (algebraMap R ℂ (u_b : R) •
          ratShift (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 b))
            (Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem))) ∘
          Space.cmActionFock D.E (Unit × Unit) D.piM := by
    let γ := tameOneCopyRationalShift 𝔪 b
    obtain ⟨N, hN, hγ⟩ := ERH.VacuumDescent.exists_nat_pos_smul_mem_idealLattice γ
    have tors : N • realImage γ ∈ unif.lattice := by
      rw [lattice]
      refine mem_realLattice.mpr ⟨N • γ, ?_, realImageHom.map_nsmul N γ⟩
      simpa only [Nat.cast_smul_eq_nsmul] using hγ
    obtain ⟨u_b, hu_b⟩ :=
      exists_thetaEval_eq_unit_smul_thetaShift theta' (realImage γ) hN tors (finiteChar _ tors) (hΦ b)
    refine ⟨u_b, ?_⟩
    rw [hu_b, htheta'_eq, base, tameOneCopyCMMap_eq_cmActionFock]
    have hQ : Space.cmActionFock D.E (Unit × Unit) D.piM (realImage γ) =
        realImage (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 b)) := by
      rw [← tameOneCopyCMMap_eq_cmActionFock]
      exact tameOneCopyCMMap_rationalShift 𝔪 b
    funext z
    simp [New.RealComplexForm.thetaShift_apply, ratShift, hQ, Algebra.smul_def]
  choose u_b hu_b using h_eval_b
  -- Step 3: For every `r : idealLattice D.E (Unit × Unit)`, construct the integral `ker([D.piM])`-lift
  -- `Ψ r` via `TameCubicalPullback.exists_pullback_shift` and its reduced operator `T_fib r` via
  -- `TameOrbitReduction.exists_reduced_operator`.
  have h_shift_r (r : idealLattice D.E (Unit × Unit)) :
      ∃ (Ψ : Module.End R (L.H0 R)) (u_r : Rˣ) (a_r : Rˣ)
        (T_fib : Module.End κ ((L.pull ι_fib).H0 κ)),
        (∀ w : L.H0 R, T_fib (red w) = red (Ψ w)) ∧
        ∀ b : Unit × Unit → 𝔪.ResidueRing,
          Ψ (Φ b vacuum) =
            ((u_r * a_r *
              integralPhase (O := R) (r : Unit × Unit → D.E)
                (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 b)) : Rˣ) : R) •
              Φ b vacuum := by
    have h_clear_r : ((star D.piM : 𝓞 D.E) : D.E) • (r : Unit × Unit → D.E) ∈
        idealLattice D.E (Unit × Unit) :=
      smul_mem_idealLattice (coe_mem_Ô (star D.piM)) r.prop
    obtain ⟨Ψ, u_r, hΨ_lift, hΨ_eval⟩ :=
      exists_pullback_shift unif L₀ L D.piM D.piM_ne_zero lattice hL_pull he hadj theta'
        finiteChar r.val h_clear_r
    obtain ⟨a_r, ha_r⟩ := vacuumTranslate_eigen (O := R) (tameOneCopyWeilSpace D) TM.a r
    obtain ⟨T_fib, -, hT_comm⟩ := exists_reduced_operator ι_fib (residue R) cart L
      (asIso (translation (unif.expMap (realImage (((D.piM : D.E)⁻¹) • r.val)))))
      hΨ_lift hF_const h_vac_red
    refine ⟨Ψ, u_r, a_r, T_fib, hT_comm, fun b ↦ ?_⟩
    apply thetaEval_injective unif theta'
    rw [hΨ_eval (Φ b vacuum) _ (hu_b b), (thetaEval theta').map_smul, hu_b b]
    have h_rs_smul : ratShift r.val
        (algebraMap R ℂ (u_b b : R) •
          ratShift (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 b))
            (Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem))) =
        algebraMap R ℂ (u_b b : R) •
          ratShift r.val
            (ratShift (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 b))
              (Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem))) :=
      map_smul (New.RealComplexForm.thetaShift (fockForm _) (realImage r.val)) _ _
    rw [h_rs_smul, ha_r, ← integralPhase_spec (O := R)]
    funext z
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Units.val_mul]
    rw [Algebra.smul_def, map_mul, map_mul]
    ring
  choose Ψ u_r a_r T_fib hT_comm hΨ_eig using h_shift_r
  -- Step 4: Separate all `|𝔪.ResidueRing|` reduced translates via `TameCubicalPullback.tameResiduePhase_injective`.
  let χ_fib : (Unit × Unit → 𝔪.ResidueRing) → idealLattice D.E (Unit × Unit) → κ :=
    fun b r ↦ residue R
      ((u_r r * a_r r *
        integralPhase (O := R) (r : Unit × Unit → D.E)
          (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 b)) : Rˣ) : R)
  have h_eig_fib (b : Unit × Unit → 𝔪.ResidueRing) (r : idealLattice D.E (Unit × Unit)) :
      T_fib r (red (Φ b vacuum)) = χ_fib b r • red (Φ b vacuum) := by
    rw [hT_comm r (Φ b vacuum), hΨ_eig r b, map_smulₛₗ]
  have h_χ_inj : Function.Injective χ_fib := by
    intro b₁ b₂ h_eq
    apply tameResiduePhase_injective (O := R) (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪
      D.piM h𝔪 (piM_mul_star_eq_M D) hp
    funext r
    have h1 := congrFun h_eq r
    simp only [χ_fib, Units.val_mul, map_mul] at h1
    have h_ua_ne : residue R (u_r r : R) * residue R (a_r r : R) ≠ 0 :=
      mul_ne_zero ((u_r r).isUnit.map (residue R)).ne_zero ((a_r r).isUnit.map (residue R)).ne_zero
    exact mul_left_cancel₀ h_ua_ne h1
  exact ⟨Ψ, T_fib, χ_fib, h_red_ne, hT_comm, h_eig_fib, h_χ_inj⟩

omit [New.PadicPlace p] in
/-- **Off-level Heisenberg Weight-Basis Theorem:**
At every off-level prime `p ∤ D.M` (including `p = 2` and wild ramified primes), if the single
1-copy vacuum section `vacuum : L.H0 R` reduces nonzero on `F_fib` (`HasConstFunctions F_fib.hom`)
and `dim_κ H⁰(F_fib, L_fib) ≤ |𝔪.ResidueRing|`, then EVERY family `Φ` of integral translation lifts
of `tameOneCopyRationalShift 𝔪 b` yields reduced translates
`pullSections (residue R) cart.w rfl (Φ b vacuum)` forming a `ResidueField R`-basis of
`(L.pull ι_fib).H0 (ResidueField R)`. -/
theorem tameTranslates_reduced_basis
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    {R I I₀ : Type} [CommRing R] [New.ValuativeArc R] [CharP (ResidueField R) p]
    {A : Over (Spec (CommRingCat.of R))} [New.IsAbelianScheme A] [ModuleObj (𝓞 D.E) A]
    {F_fib : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj F_fib]
    (ι_fib : F_fib.left ⟶ A.left)
    (cart : IsPullback ι_fib F_fib.hom A.hom (specMap (residue R)))
    (L₀ : LineBundle A.left I₀) (L : LineBundle A.left I)
    (hF_const : HasConstFunctions F_fib.hom)
    (hL_pull : L.picClass = (L₀.pull (D.piM • 𝟙 A).left).picClass)
    (unif : New.Uniformisation A ((D.Φ × (Unit × Unit)) → ℂ))
    (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ) (θ : ((D.Φ × (Unit × Unit)) → ℂ) → I → ℂ)
    (lattice : unif.lattice = realLattice D.E (Unit × Unit))
    (he : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v)
    (hadj : ∀ x y : A ⟶ A, L₀.picClass.pairing x (D.piM • y) = L₀.picClass.pairing (star D.piM • x) y)
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
    (finiteChar : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v))
    (vacuum : L.H0 R)
    (base : thetaEval theta vacuum =
      Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D)
    (h_vac_red : pullSections (residue R) cart.w rfl vacuum ≠ 0)
    [FiniteDimensional (ResidueField R) ((L.pull ι_fib).H0 (ResidueField R))]
    (h_dim : Module.finrank (ResidueField R) ((L.pull ι_fib).H0 (ResidueField R)) ≤
      Fintype.card 𝔪.ResidueRing)
    (Φ : (Unit × Unit → 𝔪.ResidueRing) → Module.End R (L.H0 R))
    (hΦ : ∀ b, IsTranslationLift L (unif.expMap (realImage (tameOneCopyRationalShift 𝔪 b))) (Φ b)) :
    LinearIndependent (ResidueField R)
      (fun b ↦ pullSections (residue R) cart.w rfl (Φ b vacuum)) ∧
    Submodule.span (ResidueField R)
      (Set.range fun b ↦ pullSections (residue R) cart.w rfl (Φ b vacuum)) = ⊤ := by
  obtain ⟨_, T_fib, χ_fib, h_red_ne, _, h_eig_fib, h_χ_inj⟩ :=
    tameTranslates_eigen_data h𝔪 hp ι_fib cart L₀ L hF_const hL_pull unif χ θ lattice he hadj
      theta finiteChar vacuum base h_vac_red Φ hΦ
  have hcard_eq : Fintype.card (Unit × Unit → 𝔪.ResidueRing) = Fintype.card 𝔪.ResidueRing := by
    simp
  exact basis_of_simultaneous_eigenvectors T_fib
    (fun b ↦ pullSections (residue R) cart.w rfl (Φ b vacuum)) χ_fib
    h_red_ne h_eig_fib h_χ_inj (hcard_eq ▸ h_dim)

omit [New.PadicPlace p] in
/-- **Liftable-Subspace Off-level Heisenberg Weight-Basis Theorem (ZERO special-fibre
Riemann–Roch / ZERO `Module.Finite ((L.pull ι_fib).H0 κ)` / ZERO Grauert base change!):**
restricts the reduced Heisenberg operators to the liftable subspace
`R_lift := LinearMap.range (pullSections (residue R) cart.w rfl)`. Whenever `R_lift` has
dimension `≤ |𝔪.ResidueRing|` (which holds UNCONDITIONALLY over `embValRing p` via
`PowerSectionRank.finrank_of_surjective_specialization` on `red.rangeRestrict`!), the reduced
tame translates `pullSections (residue R) cart.w rfl (Φ b vacuum)` span the ENTIRE liftable
subspace `R_lift`! -/
theorem tameTranslates_liftable_basis
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    {R I I₀ : Type} [CommRing R] [New.ValuativeArc R] [CharP (ResidueField R) p]
    {A : Over (Spec (CommRingCat.of R))} [New.IsAbelianScheme A] [ModuleObj (𝓞 D.E) A]
    {F_fib : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj F_fib]
    (ι_fib : F_fib.left ⟶ A.left)
    (cart : IsPullback ι_fib F_fib.hom A.hom (specMap (residue R)))
    (L₀ : LineBundle A.left I₀) (L : LineBundle A.left I)
    (hF_const : HasConstFunctions F_fib.hom)
    (hL_pull : L.picClass = (L₀.pull (D.piM • 𝟙 A).left).picClass)
    (unif : New.Uniformisation A ((D.Φ × (Unit × Unit)) → ℂ))
    (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ) (θ : ((D.Φ × (Unit × Unit)) → ℂ) → I → ℂ)
    (lattice : unif.lattice = realLattice D.E (Unit × Unit))
    (he : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v)
    (hadj : ∀ x y : A ⟶ A, L₀.picClass.pairing x (D.piM • y) = L₀.picClass.pairing (star D.piM • x) y)
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
    (finiteChar : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v))
    (vacuum : L.H0 R)
    (base : thetaEval theta vacuum =
      Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D)
    (h_vac_red : pullSections (residue R) cart.w rfl vacuum ≠ 0)
    [FiniteDimensional (ResidueField R)
      (LinearMap.range (pullSections (L := L) (M := L.pull ι_fib) (residue R) cart.w rfl))]
    (h_dim_lift : Module.finrank (ResidueField R)
      (LinearMap.range (pullSections (L := L) (M := L.pull ι_fib) (residue R) cart.w rfl)) ≤
      Fintype.card 𝔪.ResidueRing)
    (Φ : (Unit × Unit → 𝔪.ResidueRing) → Module.End R (L.H0 R))
    (hΦ : ∀ b, IsTranslationLift L (unif.expMap (realImage (tameOneCopyRationalShift 𝔪 b))) (Φ b)) :
    LinearIndependent (ResidueField R)
      (fun b ↦ pullSections (residue R) cart.w rfl (Φ b vacuum)) ∧
    ∀ s : L.H0 R, pullSections (residue R) cart.w rfl s ∈
      Submodule.span (ResidueField R)
        (Set.range fun b ↦ pullSections (residue R) cart.w rfl (Φ b vacuum)) := by
  let κ := ResidueField R
  let red : L.H0 R →ₛₗ[residue R] (L.pull ι_fib).H0 κ := pullSections (residue R) cart.w rfl
  let R_lift : Submodule κ ((L.pull ι_fib).H0 κ) := LinearMap.range red
  obtain ⟨Ψ, T_fib, χ_fib, h_red_ne, hT_comm, h_eig_fib, h_χ_inj⟩ :=
    tameTranslates_eigen_data h𝔪 hp ι_fib cart L₀ L hF_const hL_pull unif χ θ lattice he hadj
      theta finiteChar vacuum base h_vac_red Φ hΦ
  let T_lift (r : idealLattice D.E (Unit × Unit)) : Module.End κ R_lift :=
    (T_fib r).restrict fun x hx ↦ by
      obtain ⟨w, rfl⟩ := hx
      exact ⟨Ψ r w, (hT_comm r w).symm⟩
  let v_lift (b : Unit × Unit → 𝔪.ResidueRing) : R_lift := ⟨red (Φ b vacuum), ⟨Φ b vacuum, rfl⟩⟩
  have hv_ne (b : Unit × Unit → 𝔪.ResidueRing) : v_lift b ≠ 0 :=
    fun h ↦ h_red_ne b (congrArg Subtype.val h)
  have hv_eig (b : Unit × Unit → 𝔪.ResidueRing) (r : idealLattice D.E (Unit × Unit)) :
      T_lift r (v_lift b) = χ_fib b r • v_lift b :=
    Subtype.ext (h_eig_fib b r)
  have hcard_eq : Fintype.card (Unit × Unit → 𝔪.ResidueRing) = Fintype.card 𝔪.ResidueRing := by
    simp
  obtain ⟨h_li_lift, h_sp_lift⟩ :=
    basis_of_simultaneous_eigenvectors T_lift v_lift χ_fib hv_ne hv_eig h_χ_inj (hcard_eq ▸ h_dim_lift)
  refine ⟨?_, fun s ↦ ?_⟩
  · exact h_li_lift.map' R_lift.subtype (Submodule.ker_subtype R_lift)
  · have hmem : (⟨red s, ⟨s, rfl⟩⟩ : R_lift) ∈ Submodule.span κ (Set.range v_lift) := by
      rw [h_sp_lift]; trivial
    have hmap := Submodule.mem_map_of_mem (f := R_lift.subtype) hmem
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap

/-- **One-copy CM-model constructor for `OneCopyTameVacuumChart` with `h_red_basis` DISCHARGED:**
replaces the entire reduced-basis hypothesis `h_red_basis` of `OneCopyTameVacuumChart.exists_ofCMModel`
by primitivity of the single 1-copy vacuum section (`pullSections (residue R) cart.w rfl vacuum ≠ 0`)
and the special-fibre Riemann–Roch dimension bound `finrank ≤ |𝔪.ResidueRing|`. -/
theorem OneCopyTameVacuumChart.exists_ofCMModel_of_primVac
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    {R I J I₀ I₃ Iᵣ : Type} [CommRing R] [New.ValuativeArc R]
    [Algebra R ℂ_[p]] [CharP (ResidueField R) p]
    {A : Over (Spec (CommRingCat.of R))} [New.IsAbelianScheme A] [ModuleObj (𝓞 D.E) A]
    {F_fib : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj F_fib]
    (ι_fib : F_fib.left ⟶ A.left)
    (cart : IsPullback ι_fib F_fib.hom A.hom (specMap (residue R)))
    (L₀ : LineBundle A.left I₀) (L : LineBundle A.left I) (M : LineBundle F_fib.left J)
    (hF_const : HasConstFunctions F_fib.hom)
    (hL_pull : L.picClass = (L₀.pull (D.piM • 𝟙 A).left).picClass)
    (hpow : (L.pull ι_fib).picClass = (M.pow D.M).picClass)
    (i : I) (V : A.left.Opens) (z : D.Φ × (Unit × Unit) → Γ(A.left, V))
    (o : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A)
    (chart : IsEtaleChart A.hom V z) (atV : LandsIn o.left V) (atL : LandsIn o.left (L.opens i))
    (V₃ : LineBundle F_fib.left I₃) (Vᵣ : LineBundle F_fib.left Iᵣ)
    (h₃ : (M.pow 3).picClass = V₃.picClass) (e₃ : V₃.IsProjEmbedding F_fib.hom)
    (hᵣ : (M.pow (D.M - 3 * ∑ τ, l τ)).picClass = Vᵣ.picClass) (eᵣ : Vᵣ.IsLinearSystem)
    (φ : R →+* valRingCp p)
    (scalars : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap R ℂ_[p] r)
    (unif : New.Uniformisation A ((D.Φ × (Unit × Unit)) → ℂ))
    (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ) (θ : ((D.Φ × (Unit × Unit)) → ℂ) → I → ℂ)
    (lattice : unif.lattice = realLattice D.E (Unit × Unit))
    (he : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v)
    (hadj : ∀ x y : A ⟶ A, L₀.picClass.pairing x (D.piM • y) = L₀.picClass.pairing (star D.piM • x) y)
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
    (finiteChar : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v))
    (atZero : θ 0 i ≠ 0)
    (point : MarkedSectionPoints (New.atGeneric unif.expMap)
      (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p))
    (complexOpen : LandsIn point.complexPoint (L.opens i))
    (integralOpen : LandsIn point.integralPoint (L.opens i))
    (specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
      specMap (changeBase φ n) ≫
        ((IntegralSectionJets.exists_jetTower V (L.opens i) z o chart atV atL).choose n).left)
    (F_ser : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ)
    (readsFrame : ∀ w, alongLine w F_ser = New.taylorAtZero
      (fun c : ℂ ↦ θ (c • ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) i))
    (u : (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))ˣ)
    (frame : F_ser.map New.ιₚ =
      tameOneCopyFrame TM p *
        ((u : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)).map
          (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p))
    (vacuum : L.H0 R)
    (base : thetaEval theta vacuum =
      Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D)
    (h_vac_red : pullSections (residue R) cart.w rfl vacuum ≠ 0)
    [FiniteDimensional (ResidueField R) ((L.pull ι_fib).H0 (ResidueField R))]
    (h_dim : Module.finrank (ResidueField R) ((L.pull ι_fib).H0 (ResidueField R)) ≤
      Fintype.card 𝔪.ResidueRing) :
    Nonempty (OneCopyTameVacuumChart TM l 𝔪 p) :=
  OneCopyTameVacuumChart.exists_ofCMModel h𝔪 ι_fib cart L₀ L M hF_const hL_pull hpow i V z o
    chart atV atL V₃ Vᵣ h₃ e₃ hᵣ eᵣ φ scalars unif χ θ lattice he hadj theta finiteChar atZero
    point complexOpen integralOpen specialize F_ser readsFrame u frame vacuum base
    (fun Φ hΦ ↦ tameTranslates_reduced_basis h𝔪 hp ι_fib cart L₀ L hF_const hL_pull unif χ θ
      lattice he hadj theta finiteChar vacuum base h_vac_red h_dim Φ hΦ)

/-- **One-copy `ThetaModelSection` + `SignedProductFrame` constructor for `OneCopyTameVacuumChart`:**
eliminates `vacuum`, `base`, `h_red_basis`, `IsTranslationLift`, `LevelSectionChart`, AND the
12-copy product scheme simultaneously, constructing the vacuum section from
`SignedProductFrame.exists_vacuum` (`TameCubicalPullback.lean`) and proving its reduced tame
translates form a special-fibre basis via `tameTranslates_reduced_basis`. -/
theorem OneCopyTameVacuumChart.exists_ofSignedProductFrame
    {H_ht : ERH.VacuumDescent.SerreTensorHeight P.F}
    (D_sec : ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P D.towerExp TM H_ht)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    {R I J I₀ I₃ Iᵣ : Type} [CommRing R] [New.ValuativeArc R]
    [Algebra R ℂ_[p]] [CharP (ResidueField R) p]
    {A : Over (Spec (CommRingCat.of R))} [New.IsAbelianScheme A] [ModuleObj (𝓞 D.E) A]
    {F_fib : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj F_fib]
    (ι_fib : F_fib.left ⟶ A.left)
    (cart : IsPullback ι_fib F_fib.hom A.hom (specMap (residue R)))
    (L₀ : LineBundle A.left I₀) (L : LineBundle A.left I) (M : LineBundle F_fib.left J)
    (hF_const : HasConstFunctions F_fib.hom)
    (hL_pull : L.picClass = (L₀.pull (D.piM • 𝟙 A).left).picClass)
    (hpow : (L.pull ι_fib).picClass = (M.pow D.M).picClass)
    (i : I) (V : A.left.Opens) (z : D.Φ × (Unit × Unit) → Γ(A.left, V))
    (o : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A)
    (chart : IsEtaleChart A.hom V z) (atV : LandsIn o.left V) (atL : LandsIn o.left (L.opens i))
    (V₃ : LineBundle F_fib.left I₃) (Vᵣ : LineBundle F_fib.left Iᵣ)
    (h₃ : (M.pow 3).picClass = V₃.picClass) (e₃ : V₃.IsProjEmbedding F_fib.hom)
    (hᵣ : (M.pow (D.M - 3 * ∑ τ, l τ)).picClass = Vᵣ.picClass) (eᵣ : Vᵣ.IsLinearSystem)
    (φ : R →+* valRingCp p)
    (scalars : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap R ℂ_[p] r)
    (unif : New.Uniformisation A ((D.Φ × (Unit × Unit)) → ℂ))
    (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ) (θ : ((D.Φ × (Unit × Unit)) → ℂ) → I → ℂ)
    (lattice : unif.lattice = realLattice D.E (Unit × Unit))
    (he : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v)
    (hadj : ∀ x y : A ⟶ A, L₀.picClass.pairing x (D.piM • y) = L₀.picClass.pairing (star D.piM • x) y)
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
    (finiteChar : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v))
    (atZero : θ 0 i ≠ 0)
    (point : MarkedSectionPoints (New.atGeneric unif.expMap)
      (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p))
    (complexOpen : LandsIn point.complexPoint (L.opens i))
    (integralOpen : LandsIn point.integralPoint (L.opens i))
    (specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
      specMap (changeBase φ n) ≫
        ((IntegralSectionJets.exists_jetTower V (L.opens i) z o chart atV atL).choose n).left)
    (F_ser : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ)
    (readsFrame : ∀ w, alongLine w F_ser = New.taylorAtZero
      (fun c : ℂ ↦ θ (c • ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) i))
    (u : (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))ˣ)
    (frame : F_ser.map New.ιₚ =
      tameOneCopyFrame TM p *
        ((u : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)).map
          (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p))
    (F_prod : SignedProductFrame D_sec L unif (tameOneCopyCMMap D) θ)
    (h_vac_red : ∀ v : L.H0 R,
      thetaEval theta v =
        Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D →
      pullSections (residue R) cart.w rfl v ≠ 0)
    [FiniteDimensional (ResidueField R) ((L.pull ι_fib).H0 (ResidueField R))]
    (h_dim : Module.finrank (ResidueField R) ((L.pull ι_fib).H0 (ResidueField R)) ≤
      Fintype.card 𝔪.ResidueRing) :
    Nonempty (OneCopyTameVacuumChart TM l 𝔪 p) := by
  obtain ⟨vacuum, hvac⟩ := F_prod.exists_vacuum theta (New.stdSpace D.E (Unit × Unit))
  have hbase : thetaEval theta vacuum =
      Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D := by
    have hvac' : thetaEval theta vacuum =
        Space.entireTheta (TM.a • (New.stdSpace D.E (Unit × Unit)).vacElem) ∘ tameOneCopyCMMap D := by
      simpa [Fintype.card_prod, Fintype.card_unique] using hvac
    have h_et_eq : Space.entireTheta (TM.a • (New.stdSpace D.E (Unit × Unit)).vacElem) =
        Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) := by
      funext z
      have h1 := entireTheta_rho_finVec_vacuum_prod (New.stdSpace D.E (Unit × Unit)) TM.a 0 z
      have h2 := entireTheta_rho_finVec_vacuum_prod (tameOneCopyWeilSpace D) TM.a 0 z
      simpa [← Space.entireThetaHom_apply] using h1.trans h2.symm
    rw [hvac', h_et_eq]
  exact OneCopyTameVacuumChart.exists_ofCMModel_of_primVac h𝔪 hp ι_fib cart L₀ L M hF_const
    hL_pull hpow i V z o chart atV atL V₃ Vᵣ h₃ e₃ hᵣ eᵣ φ scalars unif χ θ lattice he hadj
    theta finiteChar atZero point complexOpen integralOpen specialize F_ser readsFrame u frame
    vacuum hbase (h_vac_red vacuum hbase) h_dim

end OffLevelHeisenbergBasis

end ERH.GeometricSuppliers
