import New.Derivatives.Vacuum.MarkedProjectiveReadings
import New.Derivatives.Vacuum.PhysicalCMVariety
import New.Derivatives.Vacuum.PhysicalThetaCube
import New.Derivatives.Vacuum.MarkedFibrePolarization
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The algebraic signed Weil section on the physical complex CM variety

For every stage, retain the Segre polarization of the projective half-ideal variety
and realize the exact Weil section with its specified characteristic on that variety.
The normalized section generates the algebraic section space, and its marked Riemann
form computes the fibre commutator of every positive tensor power.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Variety New.Space
open New.ThetaTori FourierTransform
open scoped MonoidalCategory
open ERH.VacuumDescent.AppellHumbertLine

namespace ERH.VacuumDescent.CubicalFibreModel

/-- Perfectness of the commutator pairing of the powered line on the full
geometric division group. Both arguments are points on the specified variety. -/
def HasPerfectDivisionPairing {A : Over (Spec (.of ℂ))} [IsAbelianScheme A]
    {I : Type} (L : LineBundle A.left I) (m : ℕ) : Prop :=
  let D := AddSubgroup.torsionBy (ComplexPoint A) (m : ℤ)
  ∃ e : D ≃+ AddChar D ℂ, ∀ x y : D, ∀ c : ℂ,
    HasFibreCommutator (L.pow m) x.val y.val c ↔ c = e x y

/-- A principal Riemann form identifies the entire division group of the
abelian variety with its complex character group. Each value is the
algebraic commutator on the fibres of the specified tensor power. -/
theorem divisionDuality_of_frame {V : Type} [FinComplexSpace V] {A : Over (Spec (.of ℂ))}
    [IsAbelianScheme A] {I : Type} (L : LineBundle A.left I) (u : Uniformisation A V)
    (par : L.picClass.ParallelogramLaw) {H : RealComplexForm V} [pos : IsPosRiemann H] {χ : V → ℂ}
    (F : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1)
    (data : IsAppellHumbert (L := u.lattice) H χ)
    (shift : ∀ l ∈ u.lattice, ∀ z i, LandsIn (u.expMap z).left (L.opens i) →
      F.value (z+l) i = χ l * Complex.exp (H l z + H l l / 2) * F.value z i)
    (principal : H.dualLattice (L := u.lattice) ≤ u.lattice) {m : ℕ} (hm : m ≠ 0) :
    HasPerfectDivisionPairing L m := by
  classical
  let D := AddSubgroup.torsionBy (ComplexPoint A) (m : ℤ)
  have killed (x : D) : m • x.val = 0 := AddSubgroup.torsionBy.nsmul_iff.mp x.property
  choose c comm using fun (x y : D) ↦ exists_fibreCommutator_of_torsion par (killed x) (killed y)
  have phase {x y : D} {a b : V} (ha : u.expMap a = x.val) (hb : u.expMap b = y.val)
      {v : ℂ} (hv : HasFibreCommutator (L.pow m) x.val y.val v) : v = (m • H).riemannPhase a b := by
    rw [← ha, ← hb] at hv
    exact power_riemannPhase_of_fibreCommutator u F data shift m hv
  have formula (x y : D) {a b : V} (ha : u.expMap a = x.val) (hb : u.expMap b = y.val) :=
    phase ha hb (comm x y)
  have lift (x : D) := u.surjective x.val
  let char (x : D) : AddChar D ℂ :=
    { toFun := c x
      map_zero_eq_one' := by
        obtain ⟨a, ha⟩ := lift x
        rw [formula x 0 ha (map_zero u.expMap)]
        simp [RealComplexForm.riemannPhase]
      map_add_eq_mul' := by
        intro y z
        obtain ⟨a, ha⟩ := lift x
        obtain ⟨b, hb⟩ := lift y
        obtain ⟨d, hd⟩ := lift z
        rw [formula x (y+z) (b := b + d) ha (by rw [map_add, hb, hd]; rfl), formula x y ha hb, formula x z ha hd]
        simp only [RealComplexForm.riemannPhase, map_add, AddChar.map_add_eq_mul, Circle.coe_mul] }
  let f : D →+ AddChar D ℂ := AddMonoidHom.mk' char (by
    intro x y
    ext1 z
    obtain ⟨a, ha⟩ := lift x
    obtain ⟨b, hb⟩ := lift y
    obtain ⟨d, hd⟩ := lift z
    change c (x+y) z = c x z * c y z
    rw [formula (x+y) z (a := a + b) (by rw [map_add, ha, hb]; rfl) hd, formula x z ha hd, formula y z hb hd]
    simp only [RealComplexForm.riemannPhase, map_add, LinearMap.add_apply, AddChar.map_add_eq_mul, Circle.coe_mul])
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).2
    intro x hx
    obtain ⟨a, ha⟩ := lift x
    apply Subtype.ext
    rw [← ha]
    apply (u.eq_zero_iff _).mp
    apply pos.isDualFamily.mem_of_forall_eq_one a
    intro l
    let b := (m : ℝ)⁻¹ • (l : V)
    have mb : m • b = (l : V) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm)]
    let y : D := ⟨u.expMap b, AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, mb]; exact (u.eq_zero_iff _).mp (principal l.property))⟩
    have h1 : c x y = 1 := congrArg (fun g : AddChar D ℂ ↦ g y) hx
    have val := formula x y ha (show u.expMap b = y.val from rfl)
    have scale : (m • H).riemannForm a b = H.riemannForm a l := by
      rw [← mb]
      simp [LinearMap.smul_apply]
    simpa only [RealComplexForm.riemannPhase, scale] using (val.symm.trans h1)
  let Torsion := {x : ComplexPoint A // m • x = 0}
  have : Finite Torsion := Nat.finite_of_card_ne_zero ((u.card_torsion hm).trans_ne (pow_ne_zero _ hm))
  let embed (x : D) : Torsion := ⟨x.val, killed x⟩
  have : Finite D := Finite.of_injective embed (fun x y h ↦ Subtype.ext (congrArg Subtype.val h))
  let _ := Fintype.ofFinite D
  let e := AddEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, AddChar.card_eq.symm⟩)
  refine ⟨e, fun x y v ↦ ⟨fun hv ↦ ?_, fun eq ↦ eq ▸ comm x y⟩⟩
  obtain ⟨a, ha⟩ := lift x
  obtain ⟨b, hb⟩ := lift y
  exact (phase ha hb hv).trans (formula x y ha hb).symm

/-- On a full lattice, two semicharacters of the same positive Riemann form
differ by the phase of a translation. Lift the character on an integral basis
and represent the lifted real functional by the nondegenerate form. -/
theorem exists_translate_of_semicharacters {V : Type} [FinComplexSpace V]
    {Λ : Submodule ℤ V} [IsFullRankLattice Λ] {H : RealComplexForm V} [pos : IsPosRiemann H]
    {χ ψ : V → ℂ} (hχ : IsAppellHumbert (L := Λ) H χ) (hψ : IsAppellHumbert (L := Λ) H ψ) :
    ∃ v : V, ∀ l ∈ Λ, χ l * H.riemannPhase l v = ψ l := by
  classical
  let r (l : Λ) : Circle := ⟨ψ l / χ l, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, hχ.norm_eq_one _ l.property, hψ.norm_eq_one _ l.property, div_one]⟩
  let q : Λ →+ Additive Circle := AddMonoidHom.mk' (fun l ↦ Additive.ofMul (r l)) (by
    intro x y
    apply Circle.ext
    change ψ (x.val + y.val) / χ (x.val + y.val) = (ψ x / χ x) * (ψ y / χ y)
    rw [hχ.semicharacter _ x.property _ y.property, hψ.semicharacter _ x.property _ y.property]
    field_simp [hχ.ne_zero x.property, hχ.ne_zero y.property, Complex.exp_ne_zero])
  let b := Module.finBasis ℤ Λ
  choose t ht using fun i ↦ Circle.exp_surjective (r (b i))
  let f := (b.ofZLatticeBasis ℝ Λ).constr ℝ (fun i ↦ t i / (2 * Real.pi))
  obtain ⟨v, hv⟩ := (LinearMap.BilinForm.toDual _ (pos.nondegenerate (L := Λ)).flip).surjective f
  have rep (x : V) : H.riemannForm x v = f x := LinearMap.congr_fun hv x
  let c := Real.fourierChar.toAddMonoidHom.comp (f.toAddMonoidHom.comp Λ.subtype.toAddMonoidHom)
  have eqn : c.toIntLinearMap = q.toIntLinearMap := by
    apply b.ext
    intro i
    change Real.fourierChar (f (b i)) = r (b i)
    rw [← b.ofZLatticeBasis_apply ℝ Λ, show f ((b.ofZLatticeBasis ℝ Λ) i) = _ from
      (b.ofZLatticeBasis ℝ Λ).constr_basis ℝ _ i, Real.fourierChar_apply']
    convert ht i using 2
    field_simp
  refine ⟨v, fun l hl ↦ ?_⟩
  have val := LinearMap.congr_fun eqn (⟨l, hl⟩ : Λ)
  change Real.fourierChar (f l) = r ⟨l, hl⟩ at val
  change χ l * (Real.fourierChar (H.riemannForm l v) : ℂ) = ψ l
  rw [rep, val]
  change χ l * (ψ l / χ l) = ψ l
  field_simp [hχ.ne_zero hl]

private theorem thetaCoords_of_eq_on_lattice {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V}
    {A : Scheme} {e : V → (Spec (CommRingCat.of ℂ) ⟶ A)} {I : Type} {L : LineBundle A I}
    {B : RealComplexForm V} {χ ψ : V → ℂ} {a : V → I → ℂ} (c : HasThetaCoords Λ e L B χ a)
    (target : IsAppellHumbert (L := Λ) B ψ) (same : ∀ l ∈ Λ, χ l = ψ l) :
    HasThetaCoords Λ e L B ψ a :=
  ⟨c.isLinearSystem, target, fun i ↦ ⟨(c.mem_thetaSpace i).1, fun l hl z ↦ by
    rw [← same l hl]
    exact (c.mem_thetaSpace i).2 l hl z⟩, c.hasFieldCoords⟩

section ThetaPowers

variable {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] {V : Type} [FinComplexSpace V]
  {I J K : Type} [Finite J] [Finite K] {L : LineBundle A.left I} {M : LineBundle A.left J}
  {N : LineBundle A.left K} {H : RealComplexForm V} {ψ : V → ℂ}

/-- Any finite theta system of the specified tensor degree has the corresponding
multiple of the primitive class. This also applies to incomplete systems. -/
theorem IsThetaQuotient.class_of_power (u : Uniformisation A V) (emb : N.IsProjEmbedding A.hom)
    (par : N.picClass.ParallelogramLaw) (q : IsThetaQuotient u L H ψ) (d : ℕ)
    {a : V → J → ℂ} (c : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) M (d • H) (ψ ^ d) a) :
    M.picClass = d • L.picClass := by
  obtain ⟨S, T, _, _, U, D, f, g, ⟨up⟩, ⟨lo⟩, cls⟩ := q
  have prod := c.mul (lo.pow d)
  have form : d • H + d • (2 • H) = d • (3 • H) := by
    rw [← smul_add]
    congr 1
    abel
  rw [form] at prod
  have eqn := picClass_eq_of_matching_factors u emb par prod (up.pow d) (fun l _ ↦ by
    change (ψ l ^ 3) ^ d = ψ l ^ d * (ψ l ^ 2) ^ d
    rw [← mul_pow]
    congr 1
    ring)
  rw [LineBundle.picClass_mul, LineBundle.picClass_pow, LineBundle.picClass_pow] at eqn
  rw [cls, smul_sub]
  exact eq_sub_of_add_eq eqn

omit [IsAbelianScheme A] [Finite J] [Finite K] in
/-- A finite linear system tensored with a projective embedding still separates
all points over every ring. On a common chart the second factor has diagonal
transition one. -/
private theorem embedding_mul_system (emb : N.IsProjEmbedding A.hom) (sys : M.IsLinearSystem) :
    (N.mul M).IsProjEmbedding A.hom := by
  refine ⟨emb.isLinearSystem.mul sys, emb.isProper, ?_⟩
  rintro ⟨i,j⟩ B x y hx hy coords base
  obtain ⟨hxN,hxM⟩ := landsIn_inf.mp hx
  obtain ⟨hyN,hyM⟩ := landsIn_inf.mp hy
  apply emb.eq_of_transition_eq hxN hyN _ base
  intro k
  simpa [LineBundle.transition_self, hxM, hyM] using coords (k,j)

/-- A positive theta quotient has a projectively embedding power on the given
variety. Subtract the embedding form from a large multiple of the target form
and use its basepoint-free square to retain the embedding in the tensor product. -/
theorem IsThetaQuotient.exists_projectivePower (u : Uniformisation A V) (emb : N.IsProjEmbedding A.hom)
    (par : N.picClass.ParallelogramLaw) (q : IsThetaQuotient u L H ψ)
    (t : IsAppellHumbert (L := u.lattice) H ψ) [IsPosRiemann H] :
    ∃ (d : ℕ) (_ : 0 < d) (S : Type) (_ : Finite S) (B : LineBundle A.left S),
      B.picClass = d • L.picClass ∧ B.IsProjEmbedding A.hom := by
  obtain ⟨C, χ, a, aux, pos⟩ := u.appell_humbert emb par
  have good : ∀ᶠ m : ℕ in Filter.atTop, IsPosRiemann (H + -((m : ℝ)⁻¹ • C)) :=
    tendsto_inv_atTop_nhds_zero_nat.zero_smul_const C (IsPosRiemann.eventually_add_neg (L := u.lattice) (B := H))
  obtain ⟨m, hm, hm0⟩ := (good.and (Filter.eventually_ne_atTop 0)).exists
  let F := m • H + -C
  let ξ := ψ ^ m * χ⁻¹
  have : IsPosRiemann F := by simpa [F, ← smul_assoc, hm0] using hm.nsmul hm0
  have hF : IsAppellHumbert (L := u.lattice) F ξ := (t.nsmul m).add aux.isAppellHumbert.neg
  obtain ⟨J, _, D, b, diff, _⟩ := exists_algebraic_theta_power u aux par hF 2 (by decide)
  let B := (N.pow 2).mul D
  have coords := (aux.pow 2).mul diff
  have form : 2 • C + 2 • F = (2 * m) • H := by
    rw [← smul_add, mul_smul]
    congr 1
    dsimp only [F]
    abel
  rw [form] at coords
  let c : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) B ((2*m) • H) (ψ ^ (2*m))
      (fun z i ↦ (∏ j : Fin 2, a z (i.1 j)) * b z i.2) :=
    { coords with
      isAppellHumbert := t.nsmul (2*m)
      mem_thetaSpace := fun i ↦ ⟨(coords.mem_thetaSpace i).1, fun l hl z ↦ by
        have eqn := (coords.mem_thetaSpace i).2 l hl z
        have mult : (χ ^ 2 * ξ ^ 2) l = (ψ ^ (2*m)) l := by
          change χ l ^ 2 * (ψ l ^ m * (χ l)⁻¹) ^ 2 = ψ l ^ (2*m)
          rw [Nat.mul_comm 2 m, pow_mul]
          field_simp [aux.isAppellHumbert.ne_zero hl]
        simpa only [← mult] using eqn⟩ }
  exact ⟨2*m, Nat.mul_pos (by decide) hm0.bot_lt, _, inferInstance, B,
    q.class_of_power u emb par _ c, embedding_mul_system (emb.pow (by decide : 2 ≠ 0)) diff.isLinearSystem⟩

/-- Every power of degree at least two of an effective parallelogram line has a finite
algebraic theta system with the corresponding multiplier on its marked cover. -/
theorem exists_powerSystem_of_frame (u : Uniformisation A V)
    (t : IsAppellHumbert (L := u.lattice) H ψ)
    (F : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1)
    (shift : ∀ l ∈ u.lattice, ∀ z j, LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens j) →
      F.value (z+l) j = ψ l * Complex.exp (H l z + H l l / 2) * F.value z j)
    (par : L.picClass.ParallelogramLaw) (s : L.H0 ℂ) (hs : s ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    ∃ (T : Type) (_ : Finite T) (D : LineBundle A.left T) (a : V → T → ℂ),
      D.picClass = (m + 1) • L.picClass ∧ Nonempty (HasThetaCoords u.lattice
        (atGeneric (O := ℂ) u.expMap) D ((m + 1) • H) (ψ ^ (m + 1)) a) := by
  obtain ⟨T, _, family, sections, gen⟩ := exists_generators_power_of_parallelogram L par s hs hm
  obtain ⟨f, rep, _⟩ := (L.pow (m + 1)).exists_picClass_eq_pull_hyperplane (𝟙 A.left) sections
    (fun j k _ x h ↦ gen j k x (by simpa using h))
  let D := (ProjSpace.hyperplaneBundle T).pull f
  have cls : D.picClass = (m + 1) • L.picClass := rep.symm.trans (LineBundle.picClass_pow ..)
  let e := atGeneric (O := ℂ) u.expMap
  have per {l} (hl : l ∈ u.lattice) (z) : e (z+l) = e z := by
    simp [e, atGeneric_eq, map_add, (u.eq_zero_iff _).mp hl]
  obtain ⟨B, w, _, hB⟩ := (F.pow (m + 1) (by simp)).exists_transport
    (show (m + 1) • L.picClass = 1 • D.picClass by simpa using cls.symm) u.holomorphicAt
  have multiplier (l) (hl : l ∈ u.lattice) (z j) (hj : LandsIn (e z) (D.opens j)) :
      B.value (z+l) j = (ψ ^ (m + 1)) l * Complex.exp (((m + 1) • H) l z + ((m + 1) • H) l l / 2) * B.value z j := by
    obtain ⟨k, hk⟩ := L.exists_landsIn (e z)
    have val (x) (hx : LandsIn (e x) (L.opens k)) (hy : LandsIn (e x) (D.opens j)) :
        B.value x j = F.value x k ^ (m + 1) * w (fun _ ↦ k, fun _ ↦ j) _ (e x) := hB x k j hx hy
    rw [val _ (per hl z ▸ hk) (per hl z ▸ hj), per hl z, shift l hl z k hk, val z hk hj]
    simp only [mul_pow, Pi.pow_apply, ← Complex.exp_nat_mul, _root_.smul_apply, nsmul_eq_mul]
    rw [show ((m + 1 : ℕ) : ℂ) * (H l z + H l l / 2) = ((m + 1 : ℕ) : ℂ) * H l z + ((m + 1 : ℕ) : ℂ) * H l l / 2 by ring]
    ring
  obtain ⟨a, coords⟩ := B.exists_thetaCoords u.holomorphicAt
    (ProjSpace.isLinearSystem_hyperplaneBundle.pull f) (fun _ hl ↦ per hl) (t.nsmul (m + 1)) multiplier
  exact ⟨T, inferInstance, D, a, cls, coords⟩

end ThetaPowers

section Normalization

variable {E : Type} [Field E] [CMType E] [WeilData E] {A : Over (Spec (CommRingCat.of ℂ))}
  [IsAbelianScheme A] {I : Type} {L : LineBundle A.left I}
local notation "V" => InfinitePlace E × Unit → ℂ

/-- The cover frame of a signed section has the Fock multiplier on the full
exponential lattice. This identification uses the marked real-image formula. -/
private theorem exists_fock_powerFrame (u : Uniformisation A V) (lat : u.lattice = realLattice E Unit)
    (F : CoverFrame (atGeneric (O := ℂ) u.expMap) L)
    (aut : ∀ a ∈ idealLattice E Unit, ∀ z i, F.value (z + realImage a) i = ahMultiplier a z * F.value z i) :
    let H := fockForm (InfinitePlace E × Unit)
    let χ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
    ∃ D : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1, ∀ l ∈ u.lattice, ∀ z i,
      LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens i) →
        D.value (z+l) i = χ l * Complex.exp (H l z + H l l / 2) * D.value z i := by
  let H := fockForm (InfinitePlace E × Unit)
  let χ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
  let D : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1 :=
    ⟨F.value, F.nonzero, F.analytic, by simpa only [pow_one] using F.transition⟩
  refine ⟨D, ?_⟩
  intro l hl z i _
  obtain ⟨c, hc, rfl⟩ := mem_realLattice.mp (lat ▸ hl)
  simpa only [D, χ, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit), H, ahMultiplier]
    using aut c hc z i

/-- The Riemann form of the marked algebraic line, evaluated on the actual fibres of
each tensor power, including division at two. -/
theorem fibreCommutator_of_fockFrame (u : Uniformisation A V)
    (lat : u.lattice = realLattice E Unit) (par : L.picClass.ParallelogramLaw)
    (D : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1)
    (shift : ∀ l ∈ u.lattice, ∀ z i, LandsIn (u.expMap z).left (L.opens i) →
      D.value (z+l) i = canonicalMultiplier (fockForm (InfinitePlace E × Unit)) (cmActionFock E Unit (traceOneStarInt E)) l *
        Complex.exp (fockForm (InfinitePlace E × Unit) l z + fockForm (InfinitePlace E × Unit) l l / 2) * D.value z i)
    {m : ℕ} (hm : 0 < m) {a b : Unit → E} (ha : a ∈ idealLattice E Unit) (hb : b ∈ idealLattice E Unit) :
    HasFibreCommutator (L.pow m) (u.expMap ((m : ℝ)⁻¹ • realImage a)) (u.expMap ((m : ℝ)⁻¹ • realImage b))
      (Real.fourierChar (ratRiemannForm a b / (m : ℝ)) : ℂ) := by
  let H := fockForm (InfinitePlace E × Unit)
  let χ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
  have data : IsAppellHumbert (L := u.lattice) H χ := lat ▸
    isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  have torsion (c) (hc : c ∈ idealLattice E Unit) : m • u.expMap ((m : ℝ)⁻¹ • realImage c) = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simpa [Nat.cast_ne_zero.mpr hm.ne'] using (u.eq_zero_iff (realImage c)).mp (lat ▸ mem_realLattice.mpr ⟨c,hc,rfl⟩)
  obtain ⟨c, comm⟩ := exists_fibreCommutator_of_torsion par (torsion a ha) (torsion b hb)
  have phase := power_riemannPhase_of_fibreCommutator u D data shift m comm
  have scale : (m • H).riemannForm ((m : ℝ)⁻¹ • realImage a) ((m : ℝ)⁻¹ • realImage b) = ratRiemannForm a b / m := by
    simp [H, ratRiemannForm, LinearMap.smul_apply, nsmul_eq_mul, field, Nat.cast_ne_zero.mpr hm.ne']
  rw [RealComplexForm.riemannPhase, scale] at phase
  exact phase ▸ comm

/-- The signed half-ideal frame gives the algebraic division pairing. -/
theorem fibreCommutator_of_signedFrame (u : Uniformisation A V)
    (lat : u.lattice = realLattice E Unit) (par : L.picClass.ParallelogramLaw)
    (F : CoverFrame (atGeneric (O := ℂ) u.expMap) L)
    (aut : ∀ a ∈ idealLattice E Unit, ∀ z i, F.value (z + realImage a) i = ahMultiplier a z * F.value z i)
    {m : ℕ} (hm : 0 < m) {a b : Unit → E} (ha : a ∈ idealLattice E Unit) (hb : b ∈ idealLattice E Unit) :
    HasFibreCommutator (L.pow m) (u.expMap ((m : ℝ)⁻¹ • realImage a)) (u.expMap ((m : ℝ)⁻¹ • realImage b))
      (Real.fourierChar (ratRiemannForm a b / (m : ℝ)) : ℂ) := by
  obtain ⟨D, shift⟩ := exists_fock_powerFrame u lat F aut
  exact fibreCommutator_of_fockFrame u lat par D shift hm ha hb

/-- Normalize along the algebraic zero section. The inverse change of scale on the
entire frame and the algebraic section preserves their product at every point. -/
theorem normalize_signedSection (u : Uniformisation A V)
    (F : CoverFrame (atGeneric (O := ℂ) u.expMap) L) (s : L.H0 ℂ) (hs : s ≠ 0)
    (aut : ∀ a ∈ idealLattice E Unit, ∀ z i, F.value (z + realImage a) i = ahMultiplier a z * F.value z i)
    (read : ∀ z i, LandsIn (u.expMap z).left (L.opens i) →
      F.value z i * s.val i (.of ℂ) (u.expMap z).left = entireTheta (stdSpace E Unit).vacElem z)
    (r : I → PointFn (Spec (CommRingCat.of ℂ))) (hr : (L.pull (0 : ComplexPoint A).left).IsFrame r) :
    ∃ (D : CoverFrame (atGeneric (O := ℂ) u.expMap) L) (v : L.H0 ℂ), v ≠ 0 ∧
      (∀ i, LandsIn (0 : ComplexPoint A).left (L.opens i) → D.value 0 i * r i (.of ℂ) (𝟙 _) = 1) ∧
      (∀ a ∈ idealLattice E Unit, ∀ z i, D.value (z + realImage a) i = ahMultiplier a z * D.value z i) ∧
      ∀ z i, LandsIn (u.expMap z).left (L.opens i) →
        D.value z i * v.val i (.of ℂ) (u.expMap z).left = entireTheta (stdSpace E Unit).vacElem z := by
  let O := (0 : ComplexPoint A).left
  obtain ⟨j, hj⟩ := L.exists_landsIn O
  have hp (i) (hi : LandsIn O (L.opens i)) : LandsIn (𝟙 _) ((L.pull O).opens i) :=
    landsIn_preimage.mpr (by simpa using hi)
  have h0 : atGeneric (O := ℂ) u.expMap 0 = O := by simp [atGeneric_eq, O]
  let c := F.value 0 j * r j (.of ℂ) (𝟙 _)
  have hc : c ≠ 0 := mul_ne_zero (F.nonzero _ _ (h0 ▸ hj)) (hr.2 _ _ _ (hp _ hj)).ne_zero
  let D : CoverFrame (atGeneric (O := ℂ) u.expMap) L :=
    ⟨fun z i ↦ F.value z i / c, fun z i hi ↦ div_ne_zero (F.nonzero z i hi) hc,
      fun z i hi ↦ (F.analytic z i hi).div_const, fun z i j hi hj ↦ by
        rw [div_mul_eq_mul_div, F.transition z i j hi hj]⟩
  have hv : c • s ≠ 0 := by
    intro he
    apply hs
    rw [← inv_smul_smul₀ hc s, he, smul_zero]
  refine ⟨D, c • s, hv, ?_, ?_, ?_⟩
  · intro i hi
    have hf := F.transition 0 j i (h0 ▸ hj) (h0 ▸ hi)
    rw [h0] at hf
    have he := hr.1.2 j i _ _ (hp _ hj) (hp _ hi)
    change r j (.of ℂ) (𝟙 _) = L.transition j i (.of ℂ) (𝟙 _ ≫ O) * r i (.of ℂ) (𝟙 _) at he
    rw [Category.id_comp] at he
    change F.value 0 i / c * r i (.of ℂ) (𝟙 _) = 1
    rw [div_mul_eq_mul_div, ← hf, mul_assoc, ← he]
    exact div_self hc
  · intro a ha z i
    change F.value (z + realImage a) i / c = _
    rw [aut a ha, mul_div_assoc]
  · intro z i hi
    change F.value z i / c * (c • s).val i (.of ℂ) (u.expMap z).left = _
    rw [H0_smul, Over.w, ← read z i hi]
    have scalar : (Spec.preimage (𝟙_ (Over (Spec (CommRingCat.of ℂ)))).hom).hom c = c := by simp
    rw [scalar]
    rw [← mul_assoc, div_mul_cancel₀ _ hc]

/-- The normalized Weil section is a basis of the complex algebraic section space.
Every algebraic section gives an entire theta function, and the marked lattice
is unimodular, so its space of such functions has dimension one. -/
theorem exists_basis_of_signedVacuum (u : Uniformisation A V) (lat : u.lattice = realLattice E Unit)
    (F : CoverFrame (atGeneric (O := ℂ) u.expMap) L) (s : L.H0 ℂ) (hs : s ≠ 0)
    (aut : ∀ a ∈ idealLattice E Unit, ∀ z i, F.value (z + realImage a) i = ahMultiplier a z * F.value z i)
    (read : ∀ z i, LandsIn (u.expMap z).left (L.opens i) →
      F.value z i * s.val i (.of ℂ) (u.expMap z).left = entireTheta (stdSpace E Unit).vacElem z) :
    ∃ b : Module.Basis Unit ℂ (L.H0 ℂ), b () = s := by
  let e := atGeneric (O := ℂ) u.expMap
  let mult : ℂ →ₗ[ℂ] L.H0 ℂ := LinearMap.id.smulRight s
  have inj : Function.Injective mult := by
    apply (injective_iff_map_eq_zero mult).mpr
    intro c hc
    by_contra h
    apply hs
    change c • s = 0 at hc
    rw [← inv_smul_smul₀ h s, hc, smul_zero]
  have surj : Function.Surjective mult := by
    intro t
    choose j hj using fun z ↦ L.exists_landsIn (e z)
    let f (z : V) := F.value z (j z) * t.val (j z) (.of ℂ) (e z)
    have eval (z i) (hi : LandsIn (e z) (L.opens i)) : f z = F.value z i * t.val i (.of ℂ) (e z) := by
      change F.value z (j z) * t.val (j z) (.of ℂ) (e z) = _
      rw [t.property.1.2 _ _ _ _ (hj z) hi, ← mul_assoc, F.transition _ _ _ (hj z) hi]
    have theta : IsThetaFunction (idealLattice E Unit) f := by
      apply isThetaFunction_iff_ahMultiplier.mpr
      constructor
      · intro z
        obtain ⟨near, an⟩ := u.holomorphicAt z (t.property.1.1 (j z)) (hj z)
        exact (((F.analytic z _ (hj z)).mul an).differentiableAt).congr_of_eventuallyEq
          (near.mono fun w hw ↦ eval w _ hw)
      · intro a ha z
        have zero := (u.eq_zero_iff (realImage a)).mp (lat ▸ mem_realLattice.mpr ⟨a, ha, rfl⟩)
        have period : e (z + realImage a) = e z := by simp [e, atGeneric_eq, map_add, zero]
        rw [eval _ (j z) (period ▸ hj z), eval z (j z) (hj z), period, aut a ha, mul_assoc]
    obtain ⟨c, hc⟩ := (stdSpace E Unit).isThetaFunction_iff.mp theta
    refine ⟨c, ?_⟩
    apply Variety.H0_ext
    intro i hr ht
    apply (isSeparatingFamily_atGeneric_of_surjective (O := ℂ) u.surjective).pointFn_ext hr ht
    intro z hz
    apply mul_left_cancel₀ (F.nonzero z i hz)
    change F.value z i * (c • s).val i (.of ℂ) (u.expMap z).left = _
    rw [H0_smul, Over.w]
    have scalar : (Spec.preimage (𝟙_ (Over (Spec (CommRingCat.of ℂ)))).hom).hom c = c := by simp
    rw [scalar, mul_left_comm, read z i hz]
    exact (congrFun hc z).trans (eval z i hz)
  let iso := LinearEquiv.ofBijective mult ⟨inj, surj⟩
  refine ⟨(Module.Basis.singleton Unit ℂ).map iso, ?_⟩
  simpa using (show iso 1 = s from one_smul ℂ s)

end Normalization

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (n : ℕ)

local notation "Eₙ" => P.E n
local notation "W" => P.Φ n × Unit → ℂ

section Named

local notation "Q" => P.cmVariety n
local notation "u" => P.cmVarietyUniformisation n

/-- The rigidified signed line on the fixed physical group. The chart cover,
origin frame and algebraic basis are shared by all consumers of the stage. -/
structure SignedCMLine where
  chart : Type
  [finiteChart : Fintype chart]
  line : LineBundle (P.cmVariety n).left chart
  rigidification : chart → PointFn (Spec (CommRingCat.of ℂ))
  rigidified : (line.pull (0 : ComplexPoint Q).left).IsFrame rigidification
  frame : CoverFrame (atGeneric (O := ℂ) (P.cmVarietyUniformisation n).expMap) line
  basis : Module.Basis Unit ℂ (line.H0 ℂ)
  cube : line.picClass.CubeLaw
  parallelogram : line.picClass.ParallelogramLaw
  power : HasPolarizedProjectivePower (E := Eₙ) line (atGeneric (O := ℂ) (P.cmVarietyUniformisation n).expMap) 2
  symmetric : (line.pull (-𝟙 Q).left).IsIsomorphic line
  stabilizer : ∀ p : ComplexPoint Q, (line.pull (translation p).left).picClass = line.picClass ↔ p = 0
  atOrigin : ∀ i, LandsIn (0 : ComplexPoint Q).left (line.opens i) →
    frame.value 0 i * rigidification i (.of ℂ) (𝟙 _) = 1
  automorphy : ∀ a ∈ idealLattice Eₙ Unit, ∀ z i, frame.value (z + realImage a) i = ahMultiplier a z * frame.value z i
  reading : ∀ z i, LandsIn ((P.cmVarietyUniformisation n).expMap z).left (line.opens i) →
    frame.value z i * (basis ()).val i (.of ℂ) ((P.cmVarietyUniformisation n).expMap z).left = entireTheta (stdSpace Eₙ Unit).vacElem z

attribute [instance] SignedCMLine.finiteChart

/-- Construct all the data of the signed line and its normalized basis directly on
`P.cmVariety n`, along the exponential `P.cmVarietyUniformisation n`. -/
def physicalSignedLine : SignedCMLine P n := Classical.choice (by
  obtain ⟨I, fi, L, F, s, cube, law, power, symm, stab, hs, aut, read⟩ :=
    exists_signedCubicalVacuum_on_projective_halfIdeal u (P.lattice_cmVarietyUniformisation n)
      (P.isProjEmbedding_cmVarietyBundle n) (P.parallelogramLaw_cmVarietyBundle n)
  obtain ⟨r, hr⟩ := (L.pull (0 : ComplexPoint Q).left).exists_isFrame_of_picClass_eq_zero
    (Pic.eq_zero_of_isLocalRing _)
  obtain ⟨D, v, hv, norm, shift, val⟩ := normalize_signedSection u F s hs aut read r hr
  obtain ⟨b, hb⟩ := exists_basis_of_signedVacuum u (P.lattice_cmVarietyUniformisation n) D v hv shift val
  exact ⟨{
    chart := I
    finiteChart := fi
    line := L
    rigidification := r
    rigidified := hr
    frame := D
    basis := b
    cube := cube
    parallelogram := law
    power := power
    symmetric := symm
    stabilizer := stab
    atOrigin := norm
    automorphy := shift
    reading := hb.symm ▸ val }⟩)

/-- T5's cubical model over the complex numbers with its physical group and signed line. -/
def physicalSignedModel : CubicalFibreModel (Spec (CommRingCat.of ℂ)) :=
  let D := physicalSignedLine P n
  ofParallelogram Q D.line D.rigidification D.rigidified D.parallelogram

/-- Perfect division duality together with the value on every pair of
marked half-ideal division points, for the specified tensor power. -/
def HasPhysicalDivisionPairing {J : Type} (N : LineBundle (P.cmVariety n).left J) (m : ℕ) : Prop :=
  HasPerfectDivisionPairing N m ∧ ∀ a ∈ idealLattice Eₙ Unit, ∀ b ∈ idealLattice Eₙ Unit,
    HasFibreCommutator (N.pow m)
      ((P.cmVarietyUniformisation n).expMap ((m : ℝ)⁻¹ • realImage a))
      ((P.cmVarietyUniformisation n).expMap ((m : ℝ)⁻¹ • realImage b))
      (Real.fourierChar (ratRiemannForm a b / (m : ℝ)) : ℂ)

/-- Every representative of the physical signed class has perfect algebraic
division pairing. The transport uses an algebraic line isomorphism, whose chart
coefficients have the same value before and after any lattice translation. -/
theorem physicalDivisionPairing_of_signedClass {J : Type} (N : LineBundle (P.cmVariety n).left J)
    (cls : N.picClass = (physicalSignedLine P n).line.picClass) {m : ℕ} (hm : m ≠ 0) :
    HasPhysicalDivisionPairing P n N m := by
  let v := P.cmVarietyUniformisation n
  let S := physicalSignedLine P n
  let e := atGeneric (O := ℂ) v.expMap
  let H := fockForm (InfinitePlace Eₙ × Unit)
  let χ := canonicalMultiplier H (cmActionFock Eₙ Unit (traceOneStarInt Eₙ))
  have lat := P.lattice_cmVarietyUniformisation n
  obtain ⟨F, shift⟩ := exists_fock_powerFrame v lat S.frame S.automorphy
  obtain ⟨D, w, _, read⟩ := F.exists_transport
    (show 1 • S.line.picClass = 1 • N.picClass by simpa only [one_nsmul] using cls.symm) v.holomorphicAt
  have aut (l) (hl : l ∈ v.lattice) (z j) (hj : LandsIn (e z) (N.opens j)) :
      D.value (z+l) j = χ l * Complex.exp (H l z + H l l / 2) * D.value z j := by
    have period : e (z+l) = e z := by simp [e, atGeneric_eq, map_add, (v.eq_zero_iff _).mp hl]
    obtain ⟨i, hi⟩ := S.line.exists_landsIn (e z)
    have val (y) (hy : LandsIn (e y) (S.line.opens i)) (hy' : LandsIn (e y) (N.opens j)) :
        D.value y j = F.value y i * w (fun _ ↦ i, fun _ ↦ j) _ (e y) := read y i j hy hy'
    rw [val _ (period ▸ hi) (period ▸ hj), period, shift l hl z i hi, val z hi hj]
    exact mul_assoc ..
  have par : N.picClass.ParallelogramLaw := cls.symm ▸ S.parallelogram
  let data := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt Eₙ Unit)
  let : IsPosRiemann H := isPosRiemann_fockForm
  refine ⟨divisionDuality_of_frame N v par D (lat ▸ data) aut (lat ▸ dualLattice_fockForm_le_realLattice data) hm, ?_⟩
  exact fun _ ha _ hb ↦ fibreCommutator_of_fockFrame v lat par D aut (Nat.pos_of_ne_zero hm) ha hb

/-- The signed line on the physical half-ideal variety induces perfect duality
on the entire geometric division group at every positive level. -/
theorem physicalSignedLine_perfectDivisionPairing {m : ℕ} (hm : m ≠ 0) :
    HasPerfectDivisionPairing (physicalSignedLine P n).line m :=
  (physicalDivisionPairing_of_signedClass P n _ rfl hm).1

/-- The marked algebraic fibre commutator required by T6, on the same chosen line.
The proof computes it at every positive division level. -/
theorem physicalSignedLine_hasMarkedFibrePairing :
    HasMarkedFibrePairing (E := Eₙ) u (physicalSignedLine P n).line := by
  let D := physicalSignedLine P n
  intro a ha b hb m
  exact ⟨m + 1, Nat.lt_succ_self m, fibreCommutator_of_signedFrame u (P.lattice_cmVarietyUniformisation n)
    D.parallelogram D.frame D.automorphy (Nat.succ_pos m) ha hb⟩

/-- The cubic and quadratic algebraic systems of the already chosen signed line
present its primitive class on the named variety. -/
theorem SignedCMLine.quotient {P : Parameters k} {n : ℕ} (S : SignedCMLine P n) :
    IsThetaQuotient (P.cmVarietyUniformisation n) S.line (fockForm (InfinitePlace (P.E n) × Unit))
      (canonicalMultiplier (fockForm (InfinitePlace (P.E n) × Unit))
        (cmActionFock (P.E n) Unit (traceOneStarInt (P.E n)))) := by
  classical
  let v := P.cmVarietyUniformisation n
  obtain ⟨F, shift⟩ := exists_fock_powerFrame v (P.lattice_cmVarietyUniformisation n) S.frame S.automorphy
  let H := fockForm (InfinitePlace (P.E n) × Unit)
  have data : IsAppellHumbert (L := v.lattice) H (canonicalMultiplier H
      (cmActionFock (P.E n) Unit (traceOneStarInt (P.E n)))) :=
    (P.lattice_cmVarietyUniformisation n) ▸ isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E n) Unit)
  obtain ⟨J, _, U, a, up, hc⟩ := exists_powerSystem_of_frame v data F shift S.parallelogram
    (S.basis ()) (S.basis.ne_zero ()) (m := 2) two_ne_zero
  obtain ⟨K, _, D, b, lo, hq⟩ := exists_powerSystem_of_frame v data F shift S.parallelogram
    (S.basis ()) (S.basis.ne_zero ()) (m := 1) one_ne_zero
  refine ⟨J, K, Fintype.ofFinite J, Fintype.ofFinite K, U, D, a, b, hc, hq, ?_⟩
  rw [up, lo]
  module

/-- An effective parallelogram line with the marked division pairing is a
translate of the actual physical signed line. The point is determined by the
two semicharacters. Comparing the cubic and quadratic powers recovers the
primitive algebraic Picard class. -/
theorem exists_translate_of_markedFibrePairing {J : Type} (R : LineBundle (P.cmVariety n).left J)
    (par : R.picClass.ParallelogramLaw) (mark : HasMarkedFibrePairing u R)
    (s : R.H0 ℂ) (hs : s ≠ 0) :
    ∃ x : ComplexPoint Q, (R.pull (translation x).left).picClass = (physicalSignedLine P n).line.picClass := by
  let v₀ := P.cmVarietyUniformisation n
  let H := fockForm (InfinitePlace Eₙ × Unit)
  let ψ := canonicalMultiplier H (cmActionFock Eₙ Unit (traceOneStarInt Eₙ))
  have pos : IsPosRiemann H := isPosRiemann_fockForm
  have target : IsAppellHumbert (L := v₀.lattice) H ψ := (P.lattice_cmVarietyUniformisation n) ▸
    isAppellHumbert_realLattice (cmActionFock_traceOneStarInt Eₙ Unit)
  obtain ⟨χ, F, data, shift⟩ := exists_referenceFrame_of_fibrePairing u (P.lattice_cmVarietyUniformisation n) par mark
  have source : IsAppellHumbert (L := v₀.lattice) H χ := (P.lattice_cmVarietyUniformisation n) ▸ data
  obtain ⟨v, hv⟩ := exists_translate_of_semicharacters source target
  let x := v₀.expMap v
  have powers (m : ℕ) (hm : m ≠ 0) :
      (m+1) • (R.pull (translation x).left).picClass = (m+1) • (physicalSignedLine P n).line.picClass := by
    obtain ⟨T, _, D, a, cls, ⟨coords⟩⟩ := exists_powerSystem_of_frame u source F
      (fun l hl ↦ shift l ((P.lattice_cmVarietyUniformisation n) ▸ hl)) par s hs hm
    have moved := coords.pull_translate (v₀.atGeneric_add v)
    have same (l : W) (hl : l ∈ v₀.lattice) :
        (χ ^ (m+1)) l * ((m+1) • H).riemannPhase l v = (ψ ^ (m+1)) l := by
      simp only [RealComplexForm.riemannPhase, map_nsmul, LinearMap.smul_apply, AddChar.map_nsmul_eq_pow, Circle.coe_pow, Pi.pow_apply]
      rw [← mul_pow, ← hv l hl]
    have signed := thetaCoords_of_eq_on_lattice moved (target.nsmul (m+1)) same
    have result := (physicalSignedLine P n).quotient.class_of_power u (P.isProjEmbedding_cmVarietyBundle n)
      (P.parallelogramLaw_cmVarietyBundle n) (m+1) signed
    rwa [← Pic.pull_picClass, cls, map_nsmul, Pic.pull_picClass] at result
  refine ⟨x, ?_⟩
  have two := powers 1 one_ne_zero
  have three := powers 2 two_ne_zero
  linear_combination (norm := module) three - two

/-- Translation to a fixed principal signed class determines the point. -/
theorem SignedCMLine.translate_unique {P : Parameters k} {n : ℕ} (D : SignedCMLine P n)
    {c : Pic (P.cmVariety n).left} {x y : ComplexPoint (P.cmVariety n)}
    (hx : c.atPoint (translation x) = D.line.picClass) (hy : c.atPoint (translation y) = D.line.picClass) :
    y = x := by
  apply sub_eq_zero.mp
  apply (D.stabilizer (y - x)).mp
  have comp : translation (y - x) ≫ translation x = translation y := by
    simp [comp_add, AddGrpObj.comp_neg, sub_eq_add_neg, add_assoc]
  rw [← Pic.pull_picClass, ← hx, Pic.atPoint, ← Pic.pull_comp, ← Over.comp_left, comp]
  exact hy.trans hx.symm

/-- The translating point of an effective marked parallelogram line is uniquely
determined and lies in the physical two-division group. -/
theorem existsUnique_halfTranslate_of_markedFibrePairing {J : Type} (R : LineBundle (P.cmVariety n).left J)
    (par : R.picClass.ParallelogramLaw) (mark : HasMarkedFibrePairing u R)
    (s : R.H0 ℂ) (hs : s ≠ 0) :
    ∃! x : ComplexPoint Q, (2 : ℕ) • x = 0 ∧
      (R.pull (translation x).left).picClass = (physicalSignedLine P n).line.picClass := by
  obtain ⟨x, hx⟩ := exists_translate_of_markedFibrePairing P n R par mark s hs
  let S := physicalSignedLine P n
  have h : R.picClass.atPoint (translation x) = S.line.picClass := hx
  have comp : -translation (-x) = (-𝟙 Q) ≫ translation x := by
    simp [comp_add, AddGrpObj.comp_neg, neg_add_rev, add_comm]
  have neg : R.picClass.atPoint (translation (-x)) = S.line.picClass := by
    rw [← par.isSymmetric (translation (-x)), comp, Pic.atPoint, Over.comp_left, Pic.pull_comp]
    change Pic.pull (-𝟙 Q).left (R.picClass.atPoint (translation x)) = S.line.picClass
    rw [h, Pic.pull_picClass]
    exact LineBundle.picClass_eq_iff.mpr S.symmetric
  have eqn := S.translate_unique h neg
  exact ⟨x, ⟨by rw [two_nsmul]; exact (congrArg (· + x) eqn.symm).trans (neg_add_cancel x), hx⟩,
    fun y hy ↦ S.translate_unique h hy.2⟩

/-- Division points on the named variety have labels in the denominator-m
half-ideal. The label is in the original CM field. -/
theorem exists_divisionLabel_of_nsmul_eq_zero {m : ℕ} (hm : m ≠ 0)
    (x : ComplexPoint Q) (hx : m • x = 0) :
    ∃ γ : Unit → P.E n, m • γ ∈ idealLattice (P.E n) Unit ∧
      (P.cmVarietyUniformisation n).expMap (realImage γ) = x := by
  let v := P.cmVarietyUniformisation n
  obtain ⟨z, rfl⟩ := v.surjective x
  have hper : m • z ∈ realLattice (P.E n) Unit := by
    rw [← P.lattice_cmVarietyUniformisation n, v.eq_zero_iff, map_nsmul]
    exact hx
  obtain ⟨l, hl, h⟩ := mem_realLattice.mp hper
  refine ⟨(m : P.E n)⁻¹ • l, ?_, congrArg v.expMap ?_⟩
  · rwa [← Nat.cast_smul_eq_nsmul (P.E n), smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm)]
  · ext i
    have val := congrFun h i
    simp [realImage_smul_apply, val, nsmul_eq_mul, Nat.cast_ne_zero.mpr hm]

/-- A positive tensor power of the named signed theta line embeds the physical CM
variety over the complex numbers. -/
theorem physicalSignedLine_projectivePower :
    ∃ (d : ℕ) (_ : 0 < d) (S : Type) (_ : Finite S) (B : LineBundle (P.cmVariety n).left S),
      B.picClass = d • (physicalSignedLine P n).line.picClass ∧ B.IsProjEmbedding (P.cmVariety n).hom := by
  have : IsPosRiemann (fockForm (InfinitePlace Eₙ × Unit)) := isPosRiemann_fockForm
  exact (physicalSignedLine P n).quotient.exists_projectivePower u (P.isProjEmbedding_cmVarietyBundle n)
    (P.parallelogramLaw_cmVarietyBundle n) ((P.lattice_cmVarietyUniformisation n) ▸
      isAppellHumbert_realLattice (cmActionFock_traceOneStarInt Eₙ Unit))

/-- Every sufficiently high tensor power of the physical signed class
is represented by a projective theta system on the same complex variety. -/
theorem physicalSignedLine_eventually_projectivePower :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ (I : Type) (_ : Finite I) (N : LineBundle (P.cmVariety n).left I),
      N.picClass = m • (physicalSignedLine P n).line.picClass ∧ N.IsProjEmbedding (P.cmVariety n).hom := by
  let S := physicalSignedLine P n
  let H := fockForm (InfinitePlace Eₙ × Unit)
  let χ := canonicalMultiplier H (cmActionFock Eₙ Unit (traceOneStarInt Eₙ))
  obtain ⟨F, shift⟩ := exists_fock_powerFrame u (P.lattice_cmVarietyUniformisation n) S.frame S.automorphy
  have ah : IsAppellHumbert (L := (P.cmVarietyUniformisation n).lattice) H χ := (P.lattice_cmVarietyUniformisation n) ▸
    isAppellHumbert_realLattice (cmActionFock_traceOneStarInt Eₙ Unit)
  obtain ⟨d, _, I, _, B, eqB, emb⟩ := physicalSignedLine_projectivePower P n
  apply Filter.eventually_atTop.2
  refine ⟨d + 2, fun m hm ↦ ?_⟩
  obtain ⟨J, _, N, a, eqN, ⟨coords⟩⟩ := exists_powerSystem_of_frame u ah F shift S.parallelogram
    (S.basis ()) (S.basis.ne_zero ()) (m := m - d - 1) (by omega)
  refine ⟨I × J, inferInstance, B.mul N, ?_, embedding_mul_system emb coords.isLinearSystem⟩
  rw [LineBundle.picClass_mul, eqB, eqN, ← add_nsmul, show d + (m - d - 1 + 1) = m by omega]

end Named

open New.Variety New.ThetaTori in
/-- The origin-normalized analytic readings of a specified multiplication system
on the marked physical torus, with its exact characteristic on ideal periods. -/
def HasNormalizedPhysicalThetaCoords (P : Parameters k) (s : ℕ) {Y : Scheme.{0}}
    (t : (P.cmVariety s).left ⟶ Y) {J : Type} (N : LineBundle Y J) (m : ℕ) : Prop :=
  let e := fun z ↦ ((P.cmVarietyUniformisation s).expMap z).left ≫ t
  ∀ i : J, LandsIn (e 0) (N.opens i) →
      ∃! θ : (P.Φ s × Unit → ℂ) → J → ℂ, θ 0 i = 1 ∧
        ∃ χ : (P.Φ s × Unit → ℂ) → ℂ,
          Nonempty (HasThetaCoords (realLattice (P.E s) Unit) e N
            (pullForm (m • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ) ∧
          ∀ γ ∈ idealLattice (P.E s) Unit, χ (realImage γ) = (stdLattice.semichar (finiteImage (m • γ)))⁻¹

open New.Variety New.ThetaTori in
/-- On a chosen chart through zero, the multiplication system of the signed
physical class has a unique normalized analytic reading. The characteristic
on an ideal period is the inverse finite Weil character at the same level. -/
theorem physicalThetaCoords_of_multiplicationClass (P : Parameters k) (s : ℕ) {Y : Scheme.{0}}
    (t : (P.cmVariety s).left ⟶ Y) {J : Type} (N : LineBundle Y J) (lin : N.IsLinearSystem)
    (m : ℕ) (cls : Pic.pull t N.picClass = m ^ 2 • (physicalSignedLine P s).line.picClass) :
    HasNormalizedPhysicalThetaCoords P s t N m := by
  unfold HasNormalizedPhysicalThetaCoords
  intro e i hit
  let u := P.cmVarietyUniformisation s
  let S := physicalSignedLine P s
  have lat := P.lattice_cmVarietyUniformisation s
  have power : (N.pull t).picClass = (S.line.pull (m • 𝟙 (P.cmVariety s)).left).picClass :=
    cls.trans (Variety.pull_nsmul_eq_sq_smul S.parallelogram m).symm
  obtain ⟨θ, χ, ⟨b⟩, char⟩ := S.frame.exists_markedThetaCoords u lat
    (fun γ hγ z j _ ↦ S.automorphy γ hγ z j) (lin.pull t) m power
  have b' : HasThetaCoords (realLattice (P.E s) Unit) e N
      (pullForm (m • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ :=
    ⟨lin, lat ▸ b.isAppellHumbert, fun j ↦ lat ▸ b.mem_thetaSpace j,
      fun z ↦ LineBundle.IsHomogeneousCoords.pull_iff.mp (b.hasFieldCoords z)⟩
  obtain ⟨η, ⟨normal⟩, atZero⟩ := b'.exists_normalizedAt hit
  refine ⟨η, ⟨atZero, χ, ⟨normal⟩, char⟩, ?_⟩
  rintro θ' ⟨one, χ', ⟨other⟩, _⟩
  apply other.eq_of_normalizedAt normal (fun z ↦ (u.holomorphicAt z).comp_hom t) _ one atZero
  intro l hl z
  exact congrArg (· ≫ t) (u.atGeneric_add_of_mem l (lat.symm ▸ hl) z)

/-- All sufficiently large multiplication levels on the named physical variety
have a projective embedding with its unique normalized readings on each origin
chart and the algebraic Riemann pairing at that very level. -/
theorem physicalSignedLine_eventually_markedMultiplication :
    ∀ᶠ m : ℕ in Filter.atTop, HasPhysicalDivisionPairing P n (physicalSignedLine P n).line m ∧
      ∃ (J : Type) (_ : Finite J) (N : LineBundle (P.cmVariety n).left J),
        N.IsProjEmbedding (P.cmVariety n).hom ∧
        N.picClass = ((physicalSignedLine P n).line.pull (m • 𝟙 (P.cmVariety n)).left).picClass ∧
        HasNormalizedPhysicalThetaCoords P n (𝟙 _) N m := by
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (physicalSignedLine_eventually_projectivePower P n)
  refine Filter.eventually_atTop.mpr ⟨d + 1, fun m hm ↦ ?_⟩
  have pos : 0 < m := by omega
  obtain ⟨J, _, N, cls, emb⟩ := hd (m ^ 2) (le_trans (by omega : d ≤ m) (by nlinarith))
  exact ⟨physicalDivisionPairing_of_signedClass P n _ rfl pos.ne', J, inferInstance, N, emb,
    cls.trans (pull_nsmul_eq_sq_smul (physicalSignedLine P n).parallelogram m).symm,
    physicalThetaCoords_of_multiplicationClass P n (𝟙 _) N emb.isLinearSystem m (by simpa using cls)⟩

/-- The physical complex variety, its signed algebraic line and nonzero Weil
section with literal chart readings. The quadratic system and its class are
returned on this same line. -/
theorem exists_physicalHalfIdeal_signedVacuum :
    ∃ (Q : Over (Spec (CommRingCat.of ℂ))) (_ : IsAbelianScheme Q) (_ : ModuleObj (𝓞 Eₙ) Q)
      (ι : Type) (_ : Finite ι) (M : LineBundle Q.left ι) (u : Uniformisation Q W),
      M.IsProjEmbedding Q.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (P.Φ n)) Q.hom ∧ u.lattice = realLattice Eₙ Unit ∧
      (∀ (a : 𝓞 Eₙ) z, u.expMap (cmActionFock Eₙ Unit a z) = a • u.expMap z) ∧
      ∃ (J : Type) (_ : Fintype J) (L : LineBundle Q.left J)
        (F : CoverFrame (atGeneric u.expMap) L) (s : L.H0 ℂ),
        HasPolarizedProjectivePower (E := Eₙ) L (atGeneric (O := ℂ) u.expMap) 2 ∧
        (L.pull (-𝟙 Q).left).IsIsomorphic L ∧
        (∀ p : ComplexPoint Q, (L.pull (translation p).left).picClass = L.picClass ↔ p = 0) ∧ s ≠ 0 ∧
        (∀ l ∈ idealLattice Eₙ Unit, ∀ z j, F.value (z + realImage l) j = ahMultiplier l z * F.value z j) ∧
        ∀ z j, LandsIn (u.expMap z).left (L.opens j) →
          F.value z j * s.val j (.of ℂ) (u.expMap z).left = entireTheta (stdSpace Eₙ Unit).vacElem z := by
  let D := physicalSignedLine P n
  exact ⟨P.cmVariety n, inferInstance, inferInstance, P.cmVarietyIndex n, inferInstance,
    P.cmVarietyBundle n, P.cmVarietyUniformisation n, P.isProjEmbedding_cmVarietyBundle n,
    P.parallelogramLaw_cmVarietyBundle n, P.smoothOfRelativeDimension_cmVariety n,
    P.lattice_cmVarietyUniformisation n, P.cmVarietyUniformisation_smul n, D.chart, inferInstance,
    D.line, D.frame, D.basis (), D.power, D.symmetric, D.stabilizer, D.basis.ne_zero (), D.automorphy, D.reading⟩

end ERH.VacuumDescent.CubicalFibreModel
