import New.Derivatives.Vacuum.MarkedKernelSpecialization
import Lib.GroupScheme.Tate.IntegralEvaluation
import Lib.GroupScheme.Tate.ExponentialLimit

/-! # Formal division of a specified integral section of a marked prime kernel -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Raynaud
open MonoidalCategory CartesianMonoidalCategory MvPowerSeries PointFn CartierTorsionTower

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L] (G : IntegralCMStage P s L)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]

local notation "𝒱" => embValRing (p := p)
local notation "𝒟" => valRingCp p

attribute [local instance] geometricChartAlgebra

/-- A division tower above each specified section of the prime kernel in the
same formal coordinates. Its level-one tuple is the centred reading of the
given section, including when the section is zero. -/
theorem IntegralCMStage.divisionTowerOfKernelSection (τ : InfinitePlace (P.E s)) :
    letI := G.action
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let inc := Algebra.ofId 𝒱 𝒟
    ∀ (x : specOver 𝒱 𝒱 ⟶ A), (∀ a ∈ w.asIdeal, a • x = 0) →
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left,U)), IsEtaleChart A.hom U z →
    ∀ (Y : specOver 𝒱 (MvPowerSeries ι 𝒱) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      let Sp := fun i ↦ ((formalOrderPullback hY 𝒟 (p : 𝓞 (P.E s))) (MvPowerSeries.X i)).map (valRingCp p).subtype
      ∃ (e : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) (v : ℕ → ι → ℂ_[p]),
        specOver.map ((e.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y = specOver.map inc ≫ x ∧
        v 1 = (fun i ↦ (e (MvPowerSeries.X i) : ℂ_[p])) ∧ (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧
        (∀ i, v 1 i = ((ofSection (z i) _ (specOver.map inc ≫ x).left -
          ofSection (z i) _ (0 : specOver 𝒱 𝒟 ⟶ A).left : 𝒟) : ℂ_[p])) ∧
        (∀ (a : 𝓞 (P.E s)) i, Tate.Evaluation.eval (v 1)
          (((formalOrderPullback hY 𝒟 a) (MvPowerSeries.X i)).map (valRingCp p).subtype) =
            ((ofSection (z i) _ (specOver.map inc ≫ (a • x)).left -
              ofSection (z i) _ (0 : specOver 𝒱 𝒟 ⟶ A).left : 𝒟) : ℂ_[p])) ∧
        ∀ m i, Tate.Evaluation.eval (v (m+1)) (Sp i) = v m i := by
  let := G.action
  intro A w inc x ann ι _ U z et Y hY Sp
  obtain ⟨B,j,grp,act,χ,T,t,f,ker,_,sq,prim,tower⟩ := G.divisionTowerAtMark p τ
  let := grp
  let := act
  have := ker.2.2.2.1
  obtain ⟨b,hb⟩ := (ker.2.2.2.2.1 x).mpr ((Submodule.mem_torsionBySet_iff _ _).mpr (fun ⟨a,ha⟩ ↦ ann a ha))
  obtain ⟨h,rfl⟩ := specOver.map_bijective.surjective b
  have nz : specOver.map f ≠ 0 := by
    intro eq
    apply prim.ne_one (Fact.out : p.Prime).one_lt
    have read := T.read 1 (f.comp t)
    rw [← specOver.map_comp,Category.assoc,sq,eq,AddMonObj.zero_comp,χ.map_zero_eq_one] at read
    exact read
  let dim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (.of_hasPullback G.principal.group.hom (integralBase L.val.toRingHom p)) G.relativeDimension
  have marked := (tower ι U z et Y hY).atReading ker nz (natCast_mem_placeOfEmb _) dim et ((Algebra.ofId 𝒱 ℂ).comp h)
  obtain ⟨g,e,v,read,point,small,zero,first,law⟩ := marked
  have hg : g = inc.comp h := by
    ext1 a
    exact Subtype.ext (read a)
  have cmp : specOver.map ((e.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y = specOver.map inc ≫ x := by
    rw [point,hg,← specOver.map_comp,Category.assoc,hb]
  let q := (e.restrictScalars 𝒱).comp (chartCoefficientMap (ι := ι))
  have land : LandsIn (0 : specOver 𝒱 𝒱 ⟶ A).left U := by rw [← hY.2.1]; exact hY.1.comp _
  have orig (i : ι) := isRegularOn_ofSection (z i) (CommRingCat.ofHom inc.toRingHom) (0 : specOver 𝒱 𝒱 ⟶ A).left land
  change ∀ i, ofSection (z i) _ (specOver.map inc ≫ (0 : specOver 𝒱 𝒱 ⟶ A)).left = _ at orig
  rw [comp_zero] at orig
  have scalar (a : 𝓞 (P.E s)) (i : ι) :
      e (formalOrderPullback hY 𝒟 a (MvPowerSeries.X i)) =
        ofSection (z i) _ (specOver.map inc ≫ (a • x)).left -
          ofSection (z i) _ (0 : specOver 𝒱 𝒟 ⟶ A).left := by
    rw [formalOrderPullback_X]
    have co := scalar_parameters_pull hY q a i
    rw [cmp,← ModuleObj.comp_smul] at co
    exact co.trans (congrArg (_ - ·) (orig i).symm)
  refine ⟨e,v,cmp,first,small,zero,fun i ↦ ?_,fun a i ↦ ?_,law⟩
  · have atOne := scalar (1 : 𝓞 (P.E s)) i
    rw [map_one,AlgHom.one_apply,one_smul] at atOne
    rw [first]
    exact congrArg (fun a : 𝒟 ↦ (a : ℂ_[p])) atOne
  · have eq := Tate.Evaluation.integralPolydiscEvaluation_eq e (small 1) (fun j ↦ by rw [first])
    exact (congrArg (fun f : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟 ↦
      (f (formalOrderPullback hY 𝒟 a (MvPowerSeries.X i)) : ℂ_[p])) eq).trans
      (congrArg (fun a : 𝒟 ↦ (a : ℂ_[p])) (scalar a i))

/-- Two fundamental coordinate systems for the same character generate the same
component at each index. Over a local base their generators differ by base units. -/
theorem IsFundamentalCoordinateSystem.exists_unit_smul_generators
    {F R : Type} [Field F] [Fintype F] [CommRing R] [IsLocalRing R]
    {B : CommAlgCat R} [AddObj (specOver R B)] [ModuleObj F (specOver R B)]
    {p : ℕ} {r : ℕ+} {χ : MulChar F R} {t t' : Fin r → B} {δ δ' : Fin r → R}
    (system : IsFundamentalCoordinateSystem p χ t δ)
    (other : IsFundamentalCoordinateSystem p χ t' δ') :
    ∃ u : Fin r → Rˣ, ∀ i, t' i = (u i : R) • t i := by
  classical
  suffices each : ∀ i, ∃ u : Rˣ, t' i = (u : R) • t i by
    choose u hu using each
    exact ⟨u, hu⟩
  intro i
  have same := (system.1 i).symm.trans (other.1 i)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (same ▸ Submodule.mem_span_singleton_self (t' i))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
    (same.symm ▸ Submodule.mem_span_singleton_self (t i))
  by_cases unit : IsUnit a
  · obtain ⟨u, rfl⟩ := unit
    exact ⟨u, ha.symm⟩
  · have invertible := (IsLocalRing.isUnit_or_isUnit_one_sub_self (b * a)).resolve_left
        (fun h ↦ unit (isUnit_of_mul_isUnit_right h))
    have ann : (1 - b * a) • t i = 0 := by rw [sub_smul, one_smul, mul_smul, ha, hb, sub_self]
    obtain ⟨v, hv⟩ := invertible
    have zero : t i = 0 := by
      rw [← hv] at ann
      simpa only [← mul_smul, Units.inv_mul, one_smul, smul_zero] using
        congrArg (fun y : B ↦ (↑(v⁻¹) : R) • y) ann
    exact ⟨1, by rw [← ha, zero, smul_zero, smul_zero]⟩

/-- The differential on the given column times its Lie scale, divided by the value of the
generator at the given point. -/
def generatorColumnReading {ι K : Type*} [Fintype ι] [NormedField K]
    (ξ col : ι → K) (scale : K) (f : MvPowerSeries ι K) : K :=
  (∑ i, coeff (Finsupp.single i 1) f * col i) * scale / Tate.Evaluation.eval ξ f

/-- Multiplying a generator by a nonzero constant scales the differential and section
value equally, including when the section value is zero. -/
theorem generatorColumnReading_C_mul {ι K : Type*} [Fintype ι] [NormedField K]
    (ξ col : ι → K) (scale : K) {c : K} (hc : c ≠ 0) (f : MvPowerSeries ι K) :
    generatorColumnReading ξ col scale (C c * f) = generatorColumnReading ξ col scale f := by
  have slope : (∑ i, coeff (Finsupp.single i 1) (C c * f) * col i) =
      c * ∑ i, coeff (Finsupp.single i 1) f * col i := by
    simp only [coeff_C_mul, Finset.mul_sum, mul_assoc]
  unfold generatorColumnReading
  rw [slope, Tate.Evaluation.eval_C_mul, mul_assoc, mul_div_mul_left _ _ hc]

section
open Matrix
variable {ι : Type} [Fintype ι] {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [AddObj A]
    [ModuleObj (𝓞 (P.E s)) A] {U : A.left.Opens} {z : ι → Γ(A.left, U)}
    {Y : specOver (embValRing (p := p)) (MvPowerSeries ι (embValRing (p := p))) ⟶ A}
    {hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y} {σ : P.E s →+* ℂ} {r : ℕ+}
local notation "𝔉" => (𝓞 (Parameters.E P s) ⧸
  IsDedekindDomain.HeightOneSpectrum.asIdeal (placeOfEmb (ιₚ.comp σ)))
local notation "ΠD" => MvPowerSeries ι 𝒟

/-- The equations of the order ideal on the chosen formal chart, truncated by
the same mixed jet ideal used to test the physical Raynaud lifts. -/
def orderKernelJetIdeal (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    (I : Ideal (𝓞 (P.E s))) (n : ℕ) : Ideal ΠD :=
  Ideal.span (Set.range fun a : I × ι ↦ formalOrderPullback hY 𝒟 a.1.val (MvPowerSeries.X a.2)) ⊔
    jetIdeal (Ideal.span {(p : 𝒟)}) n

/-- The universal mixed jet of the formal order-kernel factors through the
given finite algebra. Its one algebra map reads every compatible family of lifts. -/
theorem RepresentsIdealKernel.exists_orderKernelJetReading {B : CommAlgCat 𝒱}
    {j : specOver 𝒱 B ⟶ A} {I : Ideal (𝓞 (P.E s))} (rep : RepresentsIdealKernel I j)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (n : ℕ) :
    let J := orderKernelJetIdeal p hY I n
    let Q := ΠD ⧸ J
    let q := Ideal.Quotient.mkₐ 𝒟 J
    ∃ g : B →ₐ[𝒱] Q,
      specOver.map ((q.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y = specOver.map g ≫ j ∧
      ∀ {r : ℕ+} (t : Fin r → B) (H : Fin r → ΠD), ReadsTameKernelJets t j Y H →
        ∀ i, q (H i) = g (t i) := by
  let J := orderKernelJetIdeal p hY I n
  let Q := ΠD ⧸ J
  let q := Ideal.Quotient.mkₐ 𝒟 J
  let f := (q.restrictScalars 𝒱).comp (chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι))
  let y := specOver.map f ≫ Y
  have tors : y ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ I := by
    apply (Submodule.mem_torsionBySet_iff _ _).mpr
    intro a
    apply (scalar_chart_eq_zero_iff hY f a.val).mpr
    intro i
    change q ((parameterValue z (a.val • Y) i).map (algebraMap 𝒱 𝒟)) = 0
    rw [← formalOrderPullback_X hY]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.subset_span ⟨(a, i), rfl⟩))
  obtain ⟨b, hb⟩ := (rep y).mpr tors
  obtain ⟨g, rfl⟩ : ∃ g : B →ₐ[𝒱] Q, specOver.map g = b := specOver.map_bijective.surjective b
  refine ⟨g, hb.symm, ?_⟩
  intro r t H jets
  exact (jets Q q g ⟨n, fun F hF ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hF)⟩ hb.symm).1

/-- Independent lifts of a fixed finite-algebra generator have the same image
in every finite mixed jet modulo the equations of the whole order ideal. -/
theorem ReadsTameKernelJets.eq_mod_orderKernelJet {B : CommAlgCat 𝒱}
    {t : Fin r → B} {j : specOver 𝒱 B ⟶ A} {H K : Fin r → ΠD}
    (first : ReadsTameKernelJets t j Y H) (second : ReadsTameKernelJets t j Y K)
    {I : Ideal (𝓞 (P.E s))} (rep : RepresentsIdealKernel I j)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (n : ℕ) (k : Fin r) :
    let q := Ideal.Quotient.mk (orderKernelJetIdeal p hY I n)
    q (H k) = q (K k) := by
  obtain ⟨_, _, reads⟩ := RepresentsIdealKernel.exists_orderKernelJetReading p rep hY n
  exact (reads t H first k).trans (reads t K second k).symm

/-- Independently lifted generators agree on the tangent of their common finite kernel.
Both jets are evaluated on the same dual-number point of the given immersion. -/
theorem ReadsTameKernelJets.eq_gradient_on_prime_kernel {B : CommAlgCat 𝒱}
    {t : Fin r → B} {j : specOver 𝒱 B ⟶ A} {H K : Fin r → ΠD}
    (first : ReadsTameKernelJets t j Y H) (second : ReadsTameKernelJets t j Y K)
    (hH : ∀ i, constantCoeff (H i) = 0) (hK : ∀ i, constantCoeff (K i) = 0)
    {I : Ideal (𝓞 (P.E s))} (rep : RepresentsIdealKernel I j)
    {m : 𝓞 (P.E s) → Matrix ι ι 𝒱} (chart : IsLieChart A (𝟙 _) U z m)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {C' : Type} [CommRing C'] [Algebra 𝒱 C'] [Algebra 𝒟 C'] [IsScalarTower 𝒱 𝒟 C']
    (hp : (p : C') = 0) (v : ι → C') (ann : ∀ a ∈ I, (m a).map (algebraMap 𝒱 C') *ᵥ v = 0)
    (k : Fin r) :
    ∑ i, algebraMap 𝒟 C' (coeff (Finsupp.single i 1) (H k)) * v i =
      ∑ i, algebraMap 𝒟 C' (coeff (Finsupp.single i 1) (K k)) * v i := by
  obtain ⟨e, _, jet, linear⟩ := exists_firstOrderReading (R := 𝒟) p hp v
  have killed : orderKernelJetIdeal p hY I 2 ≤ RingHom.ker e.toRingHom := by
    apply sup_le _ jet
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨a,i⟩, rfl⟩
    change e (formalOrderPullback hY 𝒟 a.val (MvPowerSeries.X i)) = 0
    rw [linear _ (formalOrderPullback_center hY 𝒟 _ _)]
    simp only [formalOrderPullback_X, coeff_map, coeff_scalar_parameter chart hY,
      ← IsScalarTower.algebraMap_apply]
    exact congrArg TrivSqZeroExt.inr (congrFun (ann a.val a.property) i)
  have eq := ReadsTameKernelJets.eq_mod_orderKernelJet p first second rep hY 2 k
  have zero : e (H k - K k) = 0 := killed (Ideal.Quotient.eq.mp eq)
  have same := sub_eq_zero.mp ((map_sub e _ _).symm.trans zero)
  rw [linear _ (hH k), linear _ (hK k)] at same
  exact congrArg TrivSqZeroExt.snd same

/-- On an integral column whose reduction is tangent to the prime kernel,
independent lifts of the same generator have congruent directional derivatives. -/
private theorem ReadsTameKernelJets.norm_sub_gradient_lt_one {B : CommAlgCat 𝒱}
    {t : Fin r → B} {j : specOver 𝒱 B ⟶ A} {H K : Fin r → ΠD}
    (first : ReadsTameKernelJets t j Y H) (second : ReadsTameKernelJets t j Y K)
    (hH : ∀ i, constantCoeff (H i) = 0) (hK : ∀ i, constantCoeff (K i) = 0)
    {I : Ideal (𝓞 (P.E s))} (rep : RepresentsIdealKernel I j)
    {m : 𝓞 (P.E s) → Matrix ι ι 𝒱} (chart : IsLieChart A (𝟙 _) U z m)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (v : ι → 𝒟)
    (ann : ∀ a ∈ I, ∀ l, ‖((((m a).map (algebraMap 𝒱 𝒟) *ᵥ v) l : 𝒟) : ℂ_[p])‖ < 1)
    (k : Fin r) :
    let slope (F : ΠD) : 𝒟 := ∑ i, coeff (Finsupp.single i 1) F * v i
    ‖((slope (H k) - slope (K k) : 𝒟) : ℂ_[p])‖ < 1 := by
  intro slope
  let Q := IsLocalRing.ResidueField 𝒟
  let ρ := IsLocalRing.residue 𝒟
  let f := ρ.comp (algebraMap 𝒱 𝒟)
  let : Algebra 𝒱 Q := f.toAlgebra
  let : IsScalarTower 𝒱 𝒟 Q := .of_algebraMap_eq' rfl
  have charQ : (p : Q) = 0 := by
    rw [← map_natCast ρ]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr fun h ↦
      (New.norm_p_lt_one (p := p) (F := ℂ_[p])).ne (New.isUnit_integer_iff_norm_eq_one.mp h)
  have tangent (a : 𝓞 (P.E s)) (ha : a ∈ I) :
      (m a).map f *ᵥ (ρ ∘ v) = 0 := by
    change ((m a).map (algebraMap 𝒱 𝒟)).map ρ *ᵥ (ρ ∘ v) = 0
    funext i
    rw [← ρ.map_mulVec]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr fun h ↦
      (ann a ha i).ne (New.isUnit_integer_iff_norm_eq_one.mp h)
  have same := ReadsTameKernelJets.eq_gradient_on_prime_kernel p first second hH hK rep chart hY
    charQ (ρ ∘ v) tangent k
  have zero : ρ (slope (H k) - slope (K k)) = 0 := by
    rw [map_sub, sub_eq_zero]
    change (∑ i, ρ (coeff (Finsupp.single i 1) (H k)) * ρ (v i)) =
      (∑ i, ρ (coeff (Finsupp.single i 1) (K k)) * ρ (v i)) at same
    simpa only [slope, map_sum, map_mul] using same
  exact lt_of_le_of_ne (slope (H k) - slope (K k)).property fun eq ↦
    (IsLocalRing.residue_eq_zero_iff _).mp zero (New.isUnit_integer_iff_norm_eq_one.mpr eq)

open scoped Classical in
/-- On one finite-flat kernel and one tame chart, all changes of fundamental generators
have lifts related by the same units. The normalized differential is evaluated with
both presentations at the same point, on the same column and with the same scale. -/
def ReadsFundamentalGeneratorChanges {B : CommAlgCat 𝒱} [AddObj (specOver 𝒱 B)]
    [ModuleObj 𝔉 (specOver 𝒱 B)] (χ : MulChar 𝔉 𝒱) (t : Fin r → B) (j : specOver 𝒱 B ⟶ A)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (T : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD))
    (H : Fin r → ΠD) : Prop :=
  ∀ (t' : Fin r → B) (δ' : Fin r → 𝒱), IsFundamentalCoordinateSystem p χ t' δ' →
    ∃ u : Fin r → 𝒱ˣ, (∀ i, t' i = (u i : 𝒱) • t i) ∧
      let H' (i : Fin r) : ΠD := C (algebraMap 𝒱 𝒟 (u i : 𝒱)) * H i
      IsTameKernelLiftFamily σ χ t' j hY T H' ∧ ReadsTameKernelJets t' j Y H' ∧
      ∀ (ξ : ι → ℂ_[p]) (i : Fin r),
        let read (f : ΠD) := Tate.Evaluation.eval ξ (f.map (valRingCp p).subtype)
        read (H' i) = ((algebraMap 𝒱 𝒟 (u i : 𝒱) : 𝒟) : ℂ_[p]) * read (H i) ∧
        ‖read (H' i)‖ = ‖read (H i)‖ ∧ ∀ (col : ι → ℂ_[p]) (scale : ℂ_[p]),
          generatorColumnReading ξ col scale ((H' i).map (valRingCp p).subtype) =
            generatorColumnReading ξ col scale ((H i).map (valRingCp p).subtype)

theorem IsTameKernelLiftFamily.readsFundamentalGeneratorChanges {B : CommAlgCat 𝒱}
    [AddObj (specOver 𝒱 B)] [ModuleObj 𝔉 (specOver 𝒱 B)]
    {χ : MulChar 𝔉 𝒱} {t : Fin r → B} {δ : Fin r → 𝒱} {j : specOver 𝒱 B ⟶ A}
    {T : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)} {H : Fin r → ΠD}
    (family : IsTameKernelLiftFamily σ χ t j hY T H)
    (system : IsFundamentalCoordinateSystem p χ t δ) (jets : ReadsTameKernelJets t j Y H) :
    ReadsFundamentalGeneratorChanges (σ := σ) p χ t j hY T H := by
  classical
  intro t' δ' other
  obtain ⟨u, hu⟩ := system.exists_unit_smul_generators other
  let d (i : Fin r) : 𝒟 := algebraMap 𝒱 𝒟 (u i : 𝒱)
  let H' (i : Fin r) : ΠD := C (d i) * H i
  have commute {C' : Type} [CommRing C'] [Algebra 𝒱 C'] [Algebra 𝒟 C']
      [IsScalarTower 𝒱 𝒟 C'] (f : ΠD →ₐ[𝒟] C') (a : 𝒱) (v : ΠD) :
      f (C (algebraMap 𝒱 𝒟 a) * v) = algebraMap 𝒱 C' a * f v := by
    rw [map_mul]
    change f (algebraMap 𝒟 ΠD _) * _ = _
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have scaleValue {C' : Type} [CommRing C'] [Algebra 𝒱 C'] (g : B →ₐ[𝒱] C') (i : Fin r) :
      g (t' i) = algebraMap 𝒱 C' (u i : 𝒱) * g (t i) := by
    rw [hu, Algebra.smul_def, map_mul, AlgHom.commutes]
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · refine ⟨family.1, fun i ↦ ?_, ?_, ?_⟩
    · exact (map_mul constantCoeff _ _).trans (by rw [family.2.1 i, mul_zero])
    · intro i a
      have hc : T a (C (d i)) = C (d i) := (T a).commutes (d i)
      change T a (C (d i) * H i) = _ • (C (d i) * H i)
      rw [map_mul, hc, family.2.2.1 i a, smul_eq_C_mul, smul_eq_C_mul, mul_left_comm]
    · intro e g point
      obtain ⟨value, fixed, scalar⟩ := family.2.2.2 e g point
      refine ⟨fun i ↦ ?_, fixed, fun a i ↦ ?_⟩
      · rw [commute e (u i) (H i), scaleValue g i, value i]
      · change (e.comp (formalOrderPullback hY 𝒟 a)) (C (d i) * H i) = _
        rw [commute (e.comp (formalOrderPullback hY 𝒟 a)) (u i) (H i), AlgHom.comp_apply, scalar a i, scaleValue g i]
        ac_rfl
  · intro C' _ _ _ _ e g bounded point
    obtain ⟨value, detects⟩ := jets C' e g bounded point
    refine ⟨fun i ↦ ?_, fun zero ↦ detects fun i ↦ ?_⟩
    · rw [commute e (u i) (H i), scaleValue g i, value i]
    · have hi := zero i
      rw [commute e (u i) (H i)] at hi
      exact ((u i).isUnit.map (algebraMap 𝒱 C')).mul_right_eq_zero.mp hi
  · intro ξ i
    let c : ℂ_[p] := d i
    have unit : ‖c‖ = 1 := New.isUnit_integer_iff_norm_eq_one.mp ((u i).isUnit.map (algebraMap 𝒱 𝒟))
    have nz : c ≠ 0 := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
    have mapped : (H' i).map (valRingCp p).subtype =
        C c * (H i).map (valRingCp p).subtype := by
      rw [show H' i = C (d i) * H i from rfl, map_mul, map_C]
      rfl
    have value : Tate.Evaluation.eval ξ ((H' i).map (valRingCp p).subtype) =
        c * Tate.Evaluation.eval ξ ((H i).map (valRingCp p).subtype) := by
      rw [mapped, Tate.Evaluation.eval_C_mul]
    refine ⟨value, ?_, ?_⟩
    · change ‖Tate.Evaluation.eval ξ ((H' i).map _)‖ = _
      rw [value, norm_mul, unit, one_mul]
    intro col scale
    change generatorColumnReading ξ col scale ((H' i).map _) = _
    rw [mapped, generatorColumnReading_C_mul ξ col scale nz]

/-- The section value and the normalized first differential for independently supplied
tame lifts on the same finite-flat kernel, at the point of this division tower. -/
def ReadsIndependentKernelLiftsAtSection {B : CommAlgCat 𝒱} [AddObj (specOver 𝒱 B)]
    [ModuleObj 𝔉 (specOver 𝒱 B)] (χ : MulChar 𝔉 𝒱) (t : Fin r → B) (j : specOver 𝒱 B ⟶ A)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (H : Fin r → ΠD) (ξ : ι → ℂ_[p]) : Prop :=
  ∀ (t' : Fin r → B) (δ' : Fin r → 𝒱) (T' : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)) (K : Fin r → ΠD),
    IsFundamentalCoordinateSystem p χ t' δ' → IsTameKernelLiftFamily σ χ t' j hY T' K →
    ReadsTameKernelJets t' j Y K →
    ∃ u : Fin r → 𝒱ˣ, (∀ i, t' i = (u i : 𝒱) • t i) ∧ ∀ i,
      let read (f : ΠD) := Tate.Evaluation.eval ξ (f.map (valRingCp p).subtype)
      read (K i) = ((algebraMap 𝒱 𝒟 (u i : 𝒱) : 𝒟) : ℂ_[p]) * read (H i) ∧
      ∀ (m : 𝓞 (P.E s) → Matrix ι ι 𝒱), IsLieChart A (𝟙 _) U z m →
      ∀ (φ : P.E s →+* ℂ), placeOfEmb (ιₚ.comp φ) = placeOfEmb (ιₚ.comp σ) →
      ∀ (v : ι → 𝒟), (∀ a : 𝓞 (P.E s), (m a).map (algebraMap 𝒱 𝒟) *ᵥ v =
        algebraMap 𝒱 𝒟 (integralCMEmbedding p φ a) • v) →
      ∀ (scale : ℂ_[p]), ‖scale / read (H i)‖ ≤ 1 →
        let R (F : ΠD) := generatorColumnReading ξ (fun z ↦ (v z : ℂ_[p])) scale (F.map (valRingCp p).subtype)
        ∀ n : ℕ, ‖R (K i) ^ n - R (H i) ^ n‖ < 1

theorem ReadsFundamentalGeneratorChanges.independentLiftsAtSection {B : CommAlgCat 𝒱}
    [AddObj (specOver 𝒱 B)] [ModuleObj 𝔉 (specOver 𝒱 B)] {χ : MulChar 𝔉 𝒱} {t : Fin r → B}
    {j : specOver 𝒱 B ⟶ A} {T : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)} {H : Fin r → ΠD} {ξ : ι → ℂ_[p]}
    (changes : ReadsFundamentalGeneratorChanges (σ := σ) p χ t j hY T H)
    (rep : RepresentsIdealKernel (placeOfEmb (ιₚ.comp σ)).asIdeal j)
    (e : ΠD →ₐ[𝒟] 𝒟) (g : B →ₐ[𝒱] 𝒟)
    (point : specOver.map ((e.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y = specOver.map g ≫ j)
    (evaluation : ∀ F : ΠD, Tate.Evaluation.eval ξ (F.map (valRingCp p).subtype) = (e F : ℂ_[p])) :
    ReadsIndependentKernelLiftsAtSection (σ := σ) p χ t j hY H ξ := by
  classical
  intro t' δ' T' K system family jets
  obtain ⟨u, hu, transported, mixed, compare⟩ := changes t' δ' system
  refine ⟨u, hu, fun i ↦ ?_⟩
  let H' (i : Fin r) := C (algebraMap 𝒱 𝒟 (u i : 𝒱)) * H i
  let read (f : ΠD) := Tate.Evaluation.eval ξ (f.map (valRingCp p).subtype)
  have equalValue : e (K i) = e (H' i) :=
    ((family.2.2.2 e g point).1 i).trans ((transported.2.2.2 e g point).1 i).symm
  have equalRead : read (K i) = read (H' i) :=
    (evaluation _).trans ((congrArg (fun a : 𝒟 ↦ (a : ℂ_[p])) equalValue).trans (evaluation _).symm)
  have law := compare ξ i
  refine ⟨equalRead.trans law.1, ?_⟩
  intro m chart φ place v eig scale bounded
  have ann (a : 𝓞 (P.E s)) (ha : a ∈ (placeOfEmb (ιₚ.comp σ)).asIdeal) (l : ι) :
      ‖((((m a).map (algebraMap 𝒱 𝒟) *ᵥ v) l : 𝒟) : ℂ_[p])‖ < 1 := by
    rw [eig, Pi.smul_apply, smul_eq_mul, Subring.coe_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v l).property).trans_lt
      ((mem_placeOfEmb (ιₚ.comp φ) a).mp (place.symm ▸ ha))
  let slope (F : ΠD) : 𝒟 := ∑ l, coeff (Finsupp.single l 1) F * v l
  have small : ‖((slope (K i) - slope (H' i) : 𝒟) : ℂ_[p])‖ < 1 :=
    ReadsTameKernelJets.norm_sub_gradient_lt_one p jets mixed family.2.1 transported.2.1 rep chart hY v ann i
  have scaled : ‖scale / read (H' i)‖ ≤ 1 := by
    rw [norm_div, law.2.1, ← norm_div]
    exact bounded
  let R (F : ΠD) := generatorColumnReading ξ (fun z ↦ (v z : ℂ_[p])) scale (F.map (valRingCp p).subtype)
  have formula (F : ΠD) : R F = (slope F : ℂ_[p]) * scale / read F := by
    change _ = (valRingCp p).subtype (∑ l, coeff (Finsupp.single l 1) F * v l) * scale / _
    simp only [R, generatorColumnReading, read, coeff_map, map_sum, map_mul]
    rfl
  change ∀ n : ℕ, ‖R (K i) ^ n - R (H i) ^ n‖ < 1
  intro n
  have transport : R (H' i) = R (H i) := law.2.2 _ _
  rw [← transport]
  have diff : ‖R (K i) - R (H' i)‖ < 1 := by
    rw [formula, formula, equalRead, ← sub_div, ← sub_mul, mul_div_assoc, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) scaled).trans_lt small
  have bK : ‖R (K i)‖ ≤ 1 := by
    rw [formula, equalRead, mul_div_assoc, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) scaled).trans (slope (K i)).property
  have bH : ‖R (H' i)‖ ≤ 1 := by
    rw [formula, mul_div_assoc, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) scaled).trans (slope (H' i)).property
  exact (Tate.ExponentialLimit.norm_pow_sub_pow_le (norm_nonneg _) bK bH le_rfl n).trans_lt diff

end

open scoped Classical in
open Fin.NatCast in
/-- One finite-flat presentation and one tame chart at the specified reference embedding.
Every other fundamental system for this character has compatible lifts on that chart.
Their section values have the same norms and their normalized column readings agree. -/
theorem IntegralCMStage.kernelSectionReadingsAtReference (τ : InfinitePlace (P.E s))
    (σ : P.E s →+* ℂ) (atPrime : placeOfEmb (ιₚ.comp (Φ τ)) = placeOfEmb (ιₚ.comp σ)) :
    letI := G.action
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp σ)
    let inc := Algebra.ofId 𝒱 𝒟
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left,U)), IsEtaleChart A.hom U z →
    ∀ (Y : specOver 𝒱 (MvPowerSeries ι 𝒱) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      let S (a : 𝓞 (P.E s)) i := ((formalOrderPullback hY 𝒟 a) (MvPowerSeries.X i)).map (valRingCp p).subtype
      ∃ (B : CommAlgCat 𝒱) (j : specOver 𝒱 B ⟶ A) (_ : AddObj (specOver 𝒱 B))
        (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver 𝒱 B))
        (r : ℕ+) (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) 𝒱) (t : Fin r → B) (δ : Fin r → 𝒱)
        (T : (𝓞 (P.E s) ⧸ w.asIdeal) →ₙ* (MvPowerSeries ι 𝒟 →ₐ[𝒟] MvPowerSeries ι 𝒟))
        (H : Fin r → MvPowerSeries ι 𝒟),
        IsRaynaudPrimeKernel A w p (cmPrimeResidue p σ) B j ∧ IsFundamentalCoordinateSystem p χ t δ ∧
        IsTameKernelLiftFamily σ χ t j hY T H ∧ ReadsTameKernelJets t j Y H ∧
        ReadsFundamentalGeneratorChanges (σ := σ) p χ t j hY T H ∧
        Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧ (∀ a, IsLocalRing.residue 𝒱 (χ a) = cmPrimeResidue p σ a) ∧
        ∀ (x : specOver 𝒱 𝒱 ⟶ A), (∀ a ∈ w.asIdeal, a • x = 0) → x ≠ 0 →
        ∃ v : ℕ → ι → ℂ_[p], (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧
          (∀ i, v 1 i = ((ofSection (z i) _ (specOver.map inc ≫ x).left -
            ofSection (z i) _ (0 : specOver 𝒱 𝒟 ⟶ A).left : 𝒟) : ℂ_[p])) ∧
          (∀ m i, Tate.Evaluation.eval (v (m+1)) (S p i) = v m i) ∧
          (∀ (a : 𝓞 (P.E s)), a ∈ w.asIdeal → ∀ i, Tate.Evaluation.eval (v 1) (S a i) = 0) ∧
          (∀ i, Tate.Evaluation.eval (v 1) ((T 1 (MvPowerSeries.X i)).map (valRingCp p).subtype) = v 1 i) ∧
          ReadsIndependentKernelLiftsAtSection (σ := σ) p χ t j hY H (v 1) ∧
          ∀ i : Fin r, ‖Tate.Evaluation.eval (v 1) ((H i).map (valRingCp p).subtype)‖ =
            (p : ℝ) ^ (-(CarryWeight.radius p r (fun n ↦
              ((Finset.univ.filter fun l : P.Φ s ↦ ∀ a : 𝓞 (P.E s),
                reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p σ a ^ p ^ (n : Fin r).val).card : ℚ) /
                (w.asIdeal.ramificationIdx ℤ : ℚ)) i.val : ℝ)) := by
  classical
  let := G.action
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let : Algebra 𝒱 ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  intro A w inc ι _ U z et Y hY S
  obtain ⟨B,j,grp,act,ker,r,χ,t,δ,size,coords,liftχ,_,_,radii⟩ :=
    exists_markedPrimeKernel_torsion_radii (M := G.principal.model G.parallelogram)
      G.uniformisation G.expMap_rational_labels G.relativeDimension p σ
  let := grp
  let := act
  have := ker.2.2.2.1
  let dim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (.of_hasPullback G.principal.group.hom (integralBase L.val.toRingHom p)) G.relativeDimension
  obtain ⟨T,H,family,jets⟩ := ker.exists_tameKernelLiftFamily coords hY dim
  have changes := IsTameKernelLiftFamily.readsFundamentalGeneratorChanges p family coords jets
  refine ⟨B,j,grp,act,r,χ,t,δ,T,H,ker,coords,family,jets,changes,size,liftχ,fun x ann nz ↦ ?_⟩
  obtain ⟨e,v,point,first,small,zero,coord,scalar,law⟩ := G.divisionTowerOfKernelSection p τ x (atPrime.symm ▸ ann) ι U z et Y hY
  obtain ⟨b,hb⟩ := (ker.2.2.2.2.1 x).mpr ((Submodule.mem_torsionBySet_iff _ _).mpr (fun ⟨a,ha⟩ ↦ ann a ha))
  obtain ⟨g,rfl⟩ := specOver.map_bijective.surjective b
  let g' := inc.comp g
  have evaluated : specOver.map g' ≫ j = specOver.map inc ≫ x := by
    rw [← specOver.map_comp,Category.assoc,hb]
    rfl
  have values := family.2.2.2 e g' (point.trans evaluated.symm)
  let lift : 𝒟 →ₐ[𝒱] ℂ_[p] := ⟨(valRingCp p).subtype,fun _ ↦ rfl⟩
  have ne : lift.comp g' ≠ (Algebra.ofId 𝒱 ℂ_[p]).comp (affineCounit 𝒱 B) := by
    intro eq
    apply nz
    have ez : g = affineCounit 𝒱 B := AlgHom.ext
      (fun a ↦ Subtype.ext (ιₚ.injective (DFunLike.congr_fun eq a)))
    rw [← hb,ez,spec_affineCounit,AddMonObj.zero_comp]
    rfl
  have ev (F : MvPowerSeries ι 𝒟) : Tate.Evaluation.eval (v 1) (F.map (valRingCp p).subtype) = (e F : ℂ_[p]) :=
    congrArg (fun f : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟 ↦ (f F : ℂ_[p]))
      (Tate.Evaluation.integralPolydiscEvaluation_eq e (small 1) (fun i ↦ by rw [first]))
  refine ⟨v,small,zero,coord,law,fun a ha i ↦ ?_,fun i ↦ ?_,?_,fun i ↦ ?_⟩
  · rw [scalar,ann a ha,comp_zero,sub_self]
    rfl
  · rw [ev,values.2.1,first]
  · exact ReadsFundamentalGeneratorChanges.independentLiftsAtSection p changes ker.2.2.2.2.1
      e g' (point.trans evaluated.symm) ev
  · obtain ⟨nonzero,radius⟩ := radii (lift.comp g') ne i
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [ev,values.1,← radius,neg_neg,Real.rpow_logb (zero_lt_one.trans hp) hp.ne' (norm_pos_iff.mpr nonzero)]
    rfl

open scoped Classical in
open Fin.NatCast in
/-- Use the specified residue embedding to number the Raynaud coordinates. All
nonzero integral sections of the marked prime use the same lifts, including
when the row numbered zero is based at the conjugate embedding. -/
theorem IntegralCMStage.kernelSectionRadiiAtReference (τ : InfinitePlace (P.E s))
    (σ : P.E s →+* ℂ) (atPrime : placeOfEmb (ιₚ.comp (Φ τ)) = placeOfEmb (ιₚ.comp σ)) :
    letI := G.action
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp σ)
    let inc := Algebra.ofId 𝒱 𝒟
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left,U)), IsEtaleChart A.hom U z →
    ∀ (Y : specOver 𝒱 (MvPowerSeries ι 𝒱) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      let S (a : 𝓞 (P.E s)) i := ((formalOrderPullback hY 𝒟 a) (MvPowerSeries.X i)).map (valRingCp p).subtype
      ∃ (B : CommAlgCat 𝒱) (j : specOver 𝒱 B ⟶ A) (_ : AddObj (specOver 𝒱 B))
        (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver 𝒱 B))
        (r : ℕ+) (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) 𝒱) (t : Fin r → B) (δ : Fin r → 𝒱)
        (T : (𝓞 (P.E s) ⧸ w.asIdeal) →ₙ* (MvPowerSeries ι 𝒟 →ₐ[𝒟] MvPowerSeries ι 𝒟))
        (H : Fin r → MvPowerSeries ι 𝒟),
        IsRaynaudPrimeKernel A w p (cmPrimeResidue p σ) B j ∧ IsFundamentalCoordinateSystem p χ t δ ∧
        IsTameKernelLiftFamily σ χ t j hY T H ∧ ReadsTameKernelJets t j Y H ∧
        Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧ (∀ a, IsLocalRing.residue 𝒱 (χ a) = cmPrimeResidue p σ a) ∧
        ∀ (x : specOver 𝒱 𝒱 ⟶ A), (∀ a ∈ w.asIdeal, a • x = 0) → x ≠ 0 →
        ∃ v : ℕ → ι → ℂ_[p], (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧
          (∀ i, v 1 i = ((ofSection (z i) _ (specOver.map inc ≫ x).left -
            ofSection (z i) _ (0 : specOver 𝒱 𝒟 ⟶ A).left : 𝒟) : ℂ_[p])) ∧
          (∀ m i, Tate.Evaluation.eval (v (m+1)) (S p i) = v m i) ∧
          (∀ (a : 𝓞 (P.E s)), a ∈ w.asIdeal → ∀ i, Tate.Evaluation.eval (v 1) (S a i) = 0) ∧
          (∀ i, Tate.Evaluation.eval (v 1) ((T 1 (MvPowerSeries.X i)).map (valRingCp p).subtype) = v 1 i) ∧
          ∀ i : Fin r, ‖Tate.Evaluation.eval (v 1) ((H i).map (valRingCp p).subtype)‖ =
            (p : ℝ) ^ (-(CarryWeight.radius p r (fun n ↦
              ((Finset.univ.filter fun l : P.Φ s ↦ ∀ a : 𝓞 (P.E s),
                reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p σ a ^ p ^ (n : Fin r).val).card : ℚ) /
                (w.asIdeal.ramificationIdx ℤ : ℚ)) i.val : ℝ)) := by
  classical
  let := G.action
  intro A w inc ι _ U z et Y hY S
  obtain ⟨B, j, grp, act, r, χ, t, δ, T, H, ker, coords, family, jets, _, size, liftχ, sections⟩ :=
    G.kernelSectionReadingsAtReference p τ σ atPrime ι U z et Y hY
  refine ⟨B, j, grp, act, r, χ, t, δ, T, H, ker, coords, family, jets, size, liftχ, ?_⟩
  intro x ann nz
  obtain ⟨v, small, zero, coord, law, kill, fixed, _, radii⟩ := sections x ann nz
  exact ⟨v, small, zero, coord, law, kill, fixed, radii⟩

open scoped Classical in
open Fin.NatCast in
/-- In a prescribed formal chart, one family of tame lifts reads the CM row
radii on the first level of the division tower of every given nonzero section
of the occupied prime kernel. The same immersion and fundamental generators
support all these evaluations. -/
theorem IntegralCMStage.divisionRadiiAtKernelSections (τ : InfinitePlace (P.E s)) :
    letI := G.action
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let inc := Algebra.ofId 𝒱 𝒟
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left,U)), IsEtaleChart A.hom U z →
    ∀ (Y : specOver 𝒱 (MvPowerSeries ι 𝒱) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      let S (a : 𝓞 (P.E s)) i := ((formalOrderPullback hY 𝒟 a) (MvPowerSeries.X i)).map (valRingCp p).subtype
      ∃ (B : CommAlgCat 𝒱) (j : specOver 𝒱 B ⟶ A) (_ : AddObj (specOver 𝒱 B))
        (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver 𝒱 B))
        (r : ℕ+) (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) 𝒱) (t : Fin r → B) (δ : Fin r → 𝒱)
        (T : (𝓞 (P.E s) ⧸ w.asIdeal) →ₙ* (MvPowerSeries ι 𝒟 →ₐ[𝒟] MvPowerSeries ι 𝒟))
        (H : Fin r → MvPowerSeries ι 𝒟),
        IsRaynaudPrimeKernel A w p (cmPrimeResidue p (Φ τ)) B j ∧ IsFundamentalCoordinateSystem p χ t δ ∧
        IsTameKernelLiftFamily (Φ τ) χ t j hY T H ∧ ReadsTameKernelJets t j Y H ∧
        Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
        ∀ (x : specOver 𝒱 𝒱 ⟶ A), (∀ a ∈ w.asIdeal, a • x = 0) → x ≠ 0 →
        ∃ v : ℕ → ι → ℂ_[p], (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧
          (∀ i, v 1 i = ((ofSection (z i) _ (specOver.map inc ≫ x).left -
            ofSection (z i) _ (0 : specOver 𝒱 𝒟 ⟶ A).left : 𝒟) : ℂ_[p])) ∧
          (∀ m i, Tate.Evaluation.eval (v (m+1)) (S p i) = v m i) ∧
          (∀ (a : 𝓞 (P.E s)), a ∈ w.asIdeal → ∀ i, Tate.Evaluation.eval (v 1) (S a i) = 0) ∧
          ∀ i : Fin r, ‖Tate.Evaluation.eval (v 1) ((H i).map (valRingCp p).subtype)‖ =
            (p : ℝ) ^ (-(CarryWeight.radius p r (fun n ↦
              ((Finset.univ.filter fun l : P.Φ s ↦ ∀ a : 𝓞 (P.E s),
                reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ (n : Fin r).val).card : ℚ) /
                (w.asIdeal.ramificationIdx ℤ : ℚ)) i.val : ℝ)) := by
  let := G.action
  intro A w inc ι _ U z et Y hY S
  obtain ⟨B,j,grp,act,r,χ,t,δ,T,H,ker,coords,family,jets,size,_,allSections⟩ :=
    G.kernelSectionRadiiAtReference p τ (Φ τ) rfl ι U z et Y hY
  refine ⟨B,j,grp,act,r,χ,t,δ,T,H,ker,coords,family,jets,size,fun x ann nz ↦ ?_⟩
  obtain ⟨v,small,zero,coord,law,kill,_,radii⟩ := allSections x ann nz
  exact ⟨v,small,zero,coord,law,kill,radii⟩

end ERH.VacuumDescent.CubicalFibreModel
