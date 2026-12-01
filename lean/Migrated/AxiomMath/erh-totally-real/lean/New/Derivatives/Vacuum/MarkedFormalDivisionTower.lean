import Lib.GroupScheme.Raynaud.FiniteFlatPointLifting
import New.Derivatives.Vacuum.IntegralCMStageRaynaud
import Lib.GroupScheme.Tate.Evaluation

/-! # Compatible division of a specified point of the marked prime kernel -/

noncomputable section

set_option maxHeartbeats 520000

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.PointFn
open New.Raynaud New.Raynaud.CartierTorsionTower MvPowerSeries

namespace ERH.VacuumDescent.CubicalFibreModel

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

local notation "𝒱" => (embValRing (p := p))
local notation "𝒟" => valRingCp p

section Chart

open CartesianMonoidalCategory AddMonObj

variable {S ι : Type} [CommRing S] [Fintype ι]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A] [ModuleObj S A]
    {Ψ : AddChar (specOver (embValRing (p := p)) ℂ ⟶ A) ℂ} (T : CartierTorsionTower (S := S) (embValRing (p := p)) A p Ψ)
    {U : A.left.Opens} {z : ι → Γ(A.left,U)} {Y : specOver (embValRing (p := p)) (MvPowerSeries ι (embValRing (p := p))) ⟶ A}
    (hY : IsFormalScalarChart (O := S) z Y)

attribute [local instance] geometricChartAlgebra

omit [PadicPlace p] in
private theorem small_mem_radical (a : 𝒟) (small : ‖(a : ℂ_[p])‖ < 1) :
    a ∈ (Ideal.span {(p : 𝒟)}).radical := by
  have pn : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pn small
  exact ⟨n,Ideal.mem_span_singleton.mpr ((valRingCp.dvd_iff_norm_le _ _).mpr (by simpa using hn.le))⟩

private theorem zero_ideal_of_specialization (x : specOver 𝒱 𝒟 ⟶ A)
    (red : specOver.map (Ideal.Quotient.mkₐ 𝒱 (IsLocalRing.maximalIdeal 𝒟)) ≫ x = 0) :
    ∃ N : Ideal 𝒟, N.FG ∧ N ≤ (Ideal.span {(p : 𝒟)}).radical ∧
      specOver.map (Ideal.Quotient.mkₐ 𝒱 N) ≫ x = 0 := by
  obtain ⟨N,fg,cut⟩ := Variety.exists_ideal_le_ker_iff_factors ζ[A].left x.left
  have finite : N.FG := fg (Variety.locallyOfFinitePresentation_left
    (h := inferInstanceAs (LocallyOfFinitePresentation (𝟙 (Spec (CommRingCat.of 𝒱))))))
  have sub := (cut (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒟))).mpr
    (Variety.eq_zero_iff_factors_zero_section.mp red)
  rw [Ideal.mk_ker] at sub
  refine ⟨N,finite,?_,Variety.eq_zero_iff_factors_zero_section.mpr
    ((cut (Ideal.Quotient.mk N)).mp (le_of_eq (Ideal.mk_ker.symm)))⟩
  intro a ha
  have small : ‖(a : ℂ_[p])‖ < 1 := lt_of_le_of_ne a.property
    (fun eq ↦ (show ¬ IsUnit a from sub ha) (New.isUnit_integer_iff_norm_eq_one.mpr eq))
  exact small_mem_radical a small

omit [PadicPlace p] in
private theorem adicCompleteCp : IsAdicComplete (Ideal.span {(p : 𝒟)}) 𝒟 := by
  let : ThePrime p := ⟨⟩
  exact New.instIsAdicCompleteOCSpanSingletonSetCast

omit [PadicPlace p] in
private theorem span_prime_le_maximal : Ideal.span {(p : 𝒟)} ≤ IsLocalRing.maximalIdeal 𝒟 :=
  (Ideal.span_singleton_le_iff_mem _).mpr fun h ↦
    (New.norm_p_lt_one (F := ℂ_[p]) (p := p)).ne (New.isUnit_integer_iff_norm_eq_one.mp h)

include hY in
private theorem exists_evaluation_at_level {d n : ℕ} (dim : SmoothOfRelativeDimension d A.hom)
    (et : IsEtaleChart A.hom U z) (f : T.ring n →ₐ[𝒱] 𝒟)
    (red : specOver.map (Ideal.Quotient.mkₐ 𝒱 (IsLocalRing.maximalIdeal 𝒟)) ≫
      (specOver.map f ≫ T.inclusion n) = 0) :
    ∃ e : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟, specOver.map ((e.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y =
      specOver.map f ≫ T.inclusion n := by
  let := adicCompleteCp (p := p)
  let t := AlgHom.id 𝒱 (T.ring n)
  have ht : specOver.map t ≫ T.inclusion n = T.inclusion n := by rw [specOver.map_id,Category.id_comp]
  obtain ⟨F,⟨_,_,read⟩,_⟩ := T.hasKernelCharacterCharts (E := 𝒟) dim (represents_span _ (T.kernel n)) t ht
    ι U z et Y hY
  obtain ⟨N,fg,sub,rN⟩ := zero_ideal_of_specialization _ red
  have orig : LandsIn (0 : specOver 𝒱 𝒱 ⟶ A).left U := by rw [← hY.2.1]; exact hY.1.comp _
  have land := landsIn_of_quotient_zero _ (IsLocalRing.maximalIdeal 𝒟) le_rfl red orig
  obtain ⟨e,_,_,_,approx⟩ := ReadsKernelOnChart.adic T read f land orig N fg sub rN
  refine ⟨e,eq_of_adic_reductions _ (span_prime_le_maximal (p := p)) fun m ↦ ?_⟩
  simpa only [← Category.assoc,specOver.map_comp] using approx m

include T hY in
private theorem exists_torsion_evaluation {d n : ℕ} (dim : SmoothOfRelativeDimension d A.hom)
    (et : IsEtaleChart A.hom U z) (x : specOver 𝒱 𝒟 ⟶ A) (kill : p ^ n • x = 0)
    (red : specOver.map (Ideal.Quotient.mkₐ 𝒱 (IsLocalRing.maximalIdeal 𝒟)) ≫ x = 0) :
    ∃ e : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟,
      specOver.map ((e.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y = x := by
  obtain ⟨l,hl⟩ := (T.kernel n).exists_comp_eq x (by
    rw [ModuleObj.comp_smul,Category.comp_id,← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
    exact kill)
  obtain ⟨f,rfl⟩ := specOver.map_bijective.surjective l
  subst x
  exact exists_evaluation_at_level T hY dim et f red

omit [PadicPlace p] [Fintype ι] in
private theorem evaluation_small (e : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) (i : ι) :
    ‖(e (MvPowerSeries.X i) : ℂ_[p])‖ < 1 :=
  lt_of_le_of_ne (e (MvPowerSeries.X i)).property (fun h ↦
    not_isUnit_eval_X e i (New.isUnit_integer_iff_norm_eq_one.mpr h))

omit [PadicPlace p] in
private theorem cp_evaluation (e : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) (G : MvPowerSeries ι 𝒟) :
    Tate.Evaluation.eval (fun i ↦ (e (MvPowerSeries.X i) : ℂ_[p])) (G.map (valRingCp p).subtype) = (e G : ℂ_[p]) := by
  apply Tate.Evaluation.eval_eq_of_hasSum
  have sums := hasSum_of_integralEvaluation e.toRingHom (fun i ↦ small_mem_radical _ (evaluation_small e i)) G
  change HasSum (fun d ↦ coeff d (G.map (valRingCp p).subtype) *
    d.prod (fun i n ↦ (e (MvPowerSeries.X i) : ℂ_[p]) ^ n)) _
  simp only [coeff_map]
  exact sums.congr_fun fun d ↦ congrArg (fun v : 𝒟 ↦ (v : ℂ_[p]) * _) (e.commutes (coeff d G)).symm

include hY in
/-- An integral evaluation of a centred scalar chart lies over the identity of the special fibre. -/
theorem evaluation_specializes_to_zero (first : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) :
    specOver.map (Ideal.Quotient.mkₐ 𝒱 (IsLocalRing.maximalIdeal 𝒟)) ≫
      (specOver.map ((first.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y) = 0 := by
  let c := chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι)
  let q (e : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) := (e.restrictScalars 𝒱).comp c
  let a := Ideal.Quotient.mkₐ 𝒱 (IsLocalRing.maximalIdeal 𝒟)
  have redX (i : ι) : (a.comp (q first)) (MvPowerSeries.X i) = 0 := by
    change a (first ((MvPowerSeries.X i).map (algebraMap 𝒱 𝒟))) = 0
    rw [map_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (not_isUnit_eval_X first i)
  have fac : a.comp (q first) = (Algebra.ofId 𝒱 _).comp (seriesOrigin (R := 𝒱)) := by
    ext1 H
    exact (apply_eq_constant_of_variables_zero _ redX H).trans ((a.comp (q first)).commutes (constantCoeff H))
  change specOver.map a ≫ (specOver.map (q first) ≫ Y) = 0
  rw [← Category.assoc,specOver.map_comp,fac,← specOver.map_comp,Category.assoc,hY.2.1,comp_zero]

include T in
/-- Lift a specified evaluated formal p-torsion point in the same marked scalar
chart. The first tuple is exactly the given evaluation, and each successor
maps to its predecessor under the convergent geometric multiplication series. -/
theorem exists_formalDivisionTower {d : ℕ} (dim : SmoothOfRelativeDimension d A.hom)
    (et : IsEtaleChart A.hom U z) (first : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟)
    (torsion : p • (specOver.map ((first.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y) = 0) :
    let Sp := (fun i ↦ ((formalOrderPullback hY 𝒟 (p : S)) (MvPowerSeries.X i)).map (valRingCp p).subtype)
    ∃ v : ℕ → ι → ℂ_[p], (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧
      v 1 = (fun i ↦ (first (MvPowerSeries.X i) : ℂ_[p])) ∧
      ∀ m i, Tate.Evaluation.eval (v (m+1)) (Sp i) = v m i := by
  let c := chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι)
  let q (e : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) := (e.restrictScalars 𝒱).comp c
  let a : 𝒟 →ₐ[𝒱] IsLocalRing.ResidueField 𝒟 := Ideal.Quotient.mkₐ 𝒱 (IsLocalRing.maximalIdeal 𝒟)
  let x := specOver.map (q first) ≫ Y
  have special := evaluation_specializes_to_zero hY first
  obtain ⟨y,base,one,divides,red⟩ := exists_division_tower (K := ℂ_[p]) a A
    (Fact.out : p.Prime).ne_zero x torsion special
  have annihilated (m : ℕ) : p ^ m • y m = 0 := by
    induction m with
    | zero => simp [base]
    | succ m ih => rw [pow_succ,mul_smul,divides,ih]
  choose e point using fun m ↦ exists_torsion_evaluation T hY dim et (y m) (annihilated m) (red m)
  let v m i := ((e m (MvPowerSeries.X i) : 𝒟) : ℂ_[p])
  let val (u : specOver 𝒱 𝒟 ⟶ A) (i : ι) := ofSection (z i) _ u.left -
    algebraMap 𝒱 𝒟 (ofSection (z i) _ (0 : specOver 𝒱 𝒱 ⟶ A).left)
  have coords (b : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) (i : ι) :
      b (MvPowerSeries.X i) = val (specOver.map (q b) ≫ Y) i := by
    have h := scalar_parameters_pull hY (q b) (1 : S) i
    rw [one_smul,hY.2.2.1,one_smul] at h
    change b ((MvPowerSeries.X i).map (algebraMap 𝒱 𝒟)) = _ at h
    rwa [map_X] at h
  have coord (m : ℕ) (i : ι) : e m (MvPowerSeries.X i) = val (y m) i := (coords (e m) i).trans
    (congrArg (fun u ↦ val u i) (point m))
  have orig : LandsIn (0 : specOver 𝒱 𝒱 ⟶ A).left U := by rw [← hY.2.1]; exact hY.1.comp _
  refine ⟨v,fun m i ↦ evaluation_small (e m) i,?_,?_,?_⟩
  · funext i
    have h := isRegularOn_ofSection (z i) (ofHom (algebraMap 𝒱 𝒟)) (0 : specOver 𝒱 𝒱 ⟶ A).left orig
    change ofSection (z i) _ (specOver.map (Algebra.ofId 𝒱 𝒟) ≫ (0 : specOver 𝒱 𝒱 ⟶ A)).left = _ at h
    rw [comp_zero] at h
    have zero : e 0 (MvPowerSeries.X i) = 0 := by rw [coord,base]; exact sub_eq_zero.mpr h
    exact (congrArg (valRingCp p).subtype zero).trans (map_zero _)
  · funext i
    apply congrArg (valRingCp p).subtype
    rw [coord,one]
    exact (coords first i).symm
  · intro m i
    change Tate.Evaluation.eval (fun j ↦ (e (m+1) (MvPowerSeries.X j) : ℂ_[p]))
      (((formalOrderPullback hY 𝒟 (p : S)) (MvPowerSeries.X i)).map (valRingCp p).subtype) = _
    rw [cp_evaluation]
    have r := scalar_parameters_pull hY (q (e (m+1))) (p : S) i
    have mul : (p : S) • y (m+1) = y m := by rw [Nat.cast_smul_eq_nsmul,divides]
    rw [point (m+1),mul] at r
    apply congrArg (valRingCp p).subtype
    rw [formalOrderPullback_X,coord]
    exact r

end Chart

section Marked

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {Ψ : AddChar (specOver (embValRing (p := p)) ℂ ⟶ A) ℂ} {T : CartierTorsionTower (S := 𝓞 (P.E s)) (embValRing (p := p)) A p Ψ}
    {B : CommAlgCat (embValRing (p := p))} {j : specOver (embValRing (p := p)) B ⟶ A} {t : T.ring 1 →ₐ[(embValRing (p := p))] B}
    {I : Ideal (𝓞 (P.E s))} {f : B →ₐ[(embValRing (p := p))] ℂ} {r : ℕ+} {x : Fin r → B} {ι : Type} [Fintype ι]
    {U : A.left.Opens} {z : ι → Γ(A.left,U)} {Y : specOver (embValRing (p := p)) (MvPowerSeries ι (embValRing (p := p))) ⟶ A}

attribute [local instance] geometricChartAlgebra

/-- The Cartier value on level one and the entire convergent division tower
in a single chart, with the integral reading of every prime-kernel function. -/
def HasEvaluatedDivisionTower (T : CartierTorsionTower (S := 𝓞 (P.E s)) 𝒱 A p Ψ)
    (t : T.ring 1 →ₐ[𝒱] B) (j : specOver 𝒱 B ⟶ A) (f : B →ₐ[𝒱] ℂ)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) : Prop :=
  let c := chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι)
  let Sp := (fun i ↦ ((formalOrderPullback hY 𝒟 (p : 𝓞 (P.E s))) (MvPowerSeries.X i)).map (valRingCp p).subtype)
  ∃ (g : B →ₐ[𝒱] 𝒟) (first : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟)
    (F : MvPowerSeries ι 𝒟) (v : ℕ → ι → ℂ_[p]),
    (∀ a, (g a : ℂ_[p]) = ιₚ (f a)) ∧ specOver.map ((first.restrictScalars 𝒱).comp c) ≫ Y = specOver.map g ≫ j ∧
    T.RepresentsCharacterSeries (specOver.map c ≫ Y) F ∧ Tate.Evaluation.eval (v 1) (F.map (valRingCp p).subtype) = ιₚ (f (t (T.character 1))) ∧
    (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧ v 1 = (fun i ↦ (first (MvPowerSeries.X i) : ℂ_[p])) ∧
    ∀ m i, Tate.Evaluation.eval (v (m+1)) (Sp i) = v m i

/-- Lift the detecting point of the *given* evaluated kernel through the
p-division tower. The same Cartier series reads its specified first level. -/
theorem IsGeometricKernelEvaluation.divisionTower
    (read : IsGeometricKernelEvaluation T t j I f x Y z) {d : ℕ}
    (dim : SmoothOfRelativeDimension d A.hom) (et : IsEtaleChart A.hom U z)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (square : specOver.map t ≫ T.inclusion 1 = j) :
    HasEvaluatedDivisionTower T t j f hY := by
  obtain ⟨F,e,_,series,value,⟨g,hg,point⟩,_⟩ := read
  have killed : (p : ℕ) • T.inclusion 1 = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 (P.E s))]
    simpa using (T.kernel 1).comp_eq_zero
  have ann : p • (specOver.map ((e.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y) = 0 := by
    rw [point,← square,← Category.assoc,← comp_nsmul,killed,comp_zero]
  obtain ⟨v,small,zero,one,law⟩ := exists_formalDivisionTower T hY dim et e ann
  refine ⟨g,e,F,v,hg,point,series,?_,small,zero,one,law⟩
  rw [one,cp_evaluation,value]

end Marked

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L]

open scoped Classical in
/-- On the prime selected by a CM mark the first level is the detecting
Raynaud point. Every marked scalar chart of the same integral stage reads
a compatible division tower above that point. -/
def IntegralCMStage.HasDivisionTowerAtMark (G : IntegralCMStage P s L)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : InfinitePlace (P.E s)) : Prop :=
  letI := G.action
  let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
  let R := embValRing (p := p)
  let w := placeOfEmb (ιₚ.comp (Φ τ))
  ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
    (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B))
    (Ψ : AddChar (specOver R ℂ ⟶ A) ℂ) (T : CartierTorsionTower (S := 𝓞 (P.E s)) R A p Ψ)
    (t : T.ring 1 →ₐ[R] B) (f : B →ₐ[R] ℂ),
    IsRaynaudPrimeKernel A w p (cmPrimeResidue p (Φ τ)) B j ∧ HasMarkedPrimeKernelColumns w j ∧
    specOver.map t ≫ T.inclusion 1 = j ∧ IsPrimitiveRoot (f (t (T.character 1))) p ∧
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left,U)), IsEtaleChart A.hom U z →
      ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
        HasEvaluatedDivisionTower T t j f hY

/-- The prime kernel, quotient-dual columns and level-one Cartier root on
the shared model give the tower in any one chosen chart through the identity. -/
theorem IntegralCMStage.divisionTowerAtMark (G : IntegralCMStage P s L)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : InfinitePlace (P.E s)) :
    G.HasDivisionTowerAtMark p τ := by
  let := G.action
  obtain ⟨B,j,grp,act,kernel,columns,r,χ,x,δ,f,Ψ,T,t,_,_,_,_,_,square,root,_,_,occupied,_⟩ :=
    G.hasMarkedCartierTowerAt p (Φ τ)
  let := grp
  let := act
  have read := occupied ⟨0,τ,fun a ↦ by simp⟩
  have dim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (.of_hasPullback G.principal.group.hom (integralBase L.val.toRingHom p)) G.relativeDimension
  exact ⟨B,j,grp,act,Ψ,T,t,f,kernel,columns,square,root,fun ι _ U z et Y hY ↦
    (read ι U z et Y hY).divisionTower dim et hY square⟩

end ERH.VacuumDescent.CubicalFibreModel
