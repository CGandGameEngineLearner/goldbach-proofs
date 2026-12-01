import New.Derivatives.Vacuum.RosatiLineComparison
import New.Derivatives.Vacuum.FormalTorsionPairing

/-! # The Weil pairing as a value of the integral Rosati unit, from a single matched point

`SignedCharts.exists_rosati_torsion_value_of_markedPoints` reads the Rosati line of
multiplication by `m` on a matched *triple* formal point of the integral model. Here the triple
point is constructed from a *single* matched point: a complex Taylor point `q` of the chart
family and an integral formal point `t` which agree over `ℂ_p` after the chart logarithm `Z`.
The three blocks of variables give three copies of `t`, and their product is a matched triple
point. The construction of the triple point from a single point follows erh-6's
`SignedCartierPoint.lean` (`SignedCharts.hasIntegralCube_of_singlePoint`), with the common chart
of the Rosati line in place of the diagonal chart of the cube line.

The result, `SignedCharts.exists_rosati_torsion_value_of_singlePoint`, is an integral unit series
`G` in three blocks of variables whose image over `ℂ_p` is the Rosati quotient of the chart germ
and whose value at `(ξ₀, ξ₁, 0)` is `ιₚ (exp (B (m • w₀) w₁ - B (m • w₁) w₀))`, whenever `ξ₀`,
`ξ₁` are points of the open unit polydisc at which `t` takes the values of the complex points of
two lifts `w₀`, `w₁` of `m`-torsion points. -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry New New.Space New.Variety
  New.MarkedFrame NumberField
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.Over
open MvPowerSeries

namespace ERH.VacuumDescent.CubicalFibreModel

variable {X : Type} [Fintype X] {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The inclusion of one block of variables into three. -/
private abbrev inBlock (R X : Type) [CommRing R] [Fintype X] (j : Fin 3) :=
  (rename (R := R) (fun x : X ↦ (j,x))).toRingHom

/-- Complex-to-adic base change followed by the given marked logarithm. -/
private abbrev chartLog (Z : X → MvPowerSeries X ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0) :
    MvPowerSeries X ℂ →+* MvPowerSeries X ℂ_[p] :=
  (substAlgHom (hasSubst_of_constantCoeff_zero hZ)).toRingHom.comp (MvPowerSeries.map ιₚ)

private theorem cubeLog_block (Z : X → MvPowerSeries X ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (j : Fin 3) :
    (cubeLogPullback Z hZ).comp (inBlock ℂ X j) = (inBlock ℂ_[p] X j).comp (chartLog Z hZ) := by
  apply RingHom.ext
  intro S
  let T (k : Fin 3 × X) := rename (Prod.mk k.1) (Z k.2)
  have ht : HasSubst T := hasSubst_of_constantCoeff_zero fun k ↦
    (constantCoeff_rename ..).trans (hZ k.2)
  change (substAlgHom ht) (MvPowerSeries.map ιₚ (rename (Prod.mk j) S)) =
    rename (Prod.mk j) ((substAlgHom (hasSubst_of_constantCoeff_zero hZ)) (MvPowerSeries.map ιₚ S))
  rw [← rename_map, substAlgHom_apply, substAlgHom_apply, rename_eq_subst, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp _) ht,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ) (HasSubst.X_comp _)]
  congr 1
  funext i
  rw [Function.comp_apply, subst_X ht, ← rename_eq_subst]

omit [Fact p.Prime] [PadicPlace p] in
private theorem alongBlock (v : Fin 3 × X → ℂ) (j : Fin 3) (F : MvPowerSeries X ℂ) :
    alongLine v (inBlock ℂ X j F) = alongLine (fun x ↦ v (j,x)) F := by
  have hv : HasSubst (fun ij : Fin 3 × X ↦ linearSeries (fun _ : Unit ↦ v ij)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries]
  rw [alongLine_eq_subst, alongLine_eq_subst]
  change (rename (Prod.mk j) F).subst _ = _
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hv]
  congr 1
  funext x
  rw [Function.comp_apply, subst_X hv]

omit [Fact p.Prime] [PadicPlace p] in
private theorem taylor_block {S : Scheme.{0}} {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)}
    {q : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S} (hq : IsTaylorPoint e q) (j : Fin 3) :
    IsTaylorPoint (fun v : Fin 3 × X → ℂ ↦ e (fun i ↦ v (j,i))) (specMap (inBlock ℂ X j) ≫ q) := by
  intro U hu
  obtain ⟨land, read⟩ := hq hu
  refine ⟨land.comp _, fun g hg v ↦ ?_⟩
  rw [hg (CommRingCat.ofHom (inBlock ℂ X j)) q land]
  exact (alongBlock v j _).trans (read g hg _)

omit [Fintype X] [PadicPlace p] in
/-- Evaluation of an integral series at the origin is its constant term. -/
private theorem evalInt_of_zero {Y : Type} [Fintype Y] (ξ : Y → valRingCp p)
    (hξ : ∀ y, ‖(ξ y : ℂ_[p])‖ < 1) (h : ∀ y, ξ y = 0) (F : MvPowerSeries Y (valRingCp p)) :
    evalInt ξ hξ F = constantCoeff F := by
  have hm := evalInt_sub_constantCoeff_mem ξ hξ F 0 (fun y ↦ by rw [h]; exact zero_mem _)
  rw [Ideal.mem_span_singleton, zero_dvd_iff, sub_eq_zero] at hm
  exact hm

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} (C : SignedCharts σ M E)

local notation "T₃" => M.group ⊗ (M.group ⊗ M.group)
local notation "V₁" => InfinitePlace E × Unit → ℂ

private theorem triple_ext {S : Scheme.{0}} {u v : S ⟶ (T₃).left}
    (h : ∀ j, u ≫ (proj₃ M j).left = v ≫ (proj₃ M j).left) : u = v := by
  apply Limits.pullback.hom_ext (h 0)
  apply Limits.pullback.hom_ext
  · simpa [proj₃, Over.comp_left, Category.assoc] using h 1
  · simpa [proj₃, Over.comp_left, Category.assoc] using h 2

/-- The zero section over a base which factors through another base. -/
private theorem zero_left_base {S S' : Scheme.{0}} (b : S ⟶ Spec (CommRingCat.of (𝓞 K)))
    (f : S' ⟶ S) :
    (0 : Over.mk (f ≫ b) ⟶ M.group).left = f ≫ (0 : Over.mk b ⟶ M.group).left := by
  have h : (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ (0 : Over.mk b ⟶ M.group) = 0 :=
    AddMonObj.comp_zero _
  exact (congrArg Over.Hom.left h).symm

private theorem zero_left_congr {S : Scheme.{0}} {b b' : S ⟶ Spec (CommRingCat.of (𝓞 K))}
    (h : b = b') : (0 : Over.mk b ⟶ M.group).left = (0 : Over.mk b' ⟶ M.group).left := by
  subst h
  rfl

/-- The zero triple over any base lands in the common chart of the Rosati line. -/
private theorem lands_rosatiIndex_zero_over {S : Scheme.{0}} (m : ℕ)
    (β : S ⟶ Spec (CommRingCat.of (𝓞 K)))
    (i : M.chart) (hi : LandsIn (0 : Over.mk β ⟶ M.group).left (M.line.opens i)) :
    LandsIn (0 : Over.mk β ⟶ T₃).left ((rosatiTripleLine M m).opens (rosatiIndex i)) := by
  have proj (j : Fin 3) : (0 : Over.mk β ⟶ T₃) ≫ proj₃ M j = 0 := by
    fin_cases j <;> simp [proj₃, AddMonObj.zero_comp]
  change LandsIn _ ((((((M.line.pull (proj₃ M 0 + m • proj₃ M 1).left).mul
    (M.line.pull (m • proj₃ M 0).left)).mul (M.line.pull (proj₃ M 1).left)).mul
    (((M.line.pull (m • proj₃ M 0 + proj₃ M 1).left).mul (M.line.pull (proj₃ M 0).left)).mul
      (M.line.pull (m • proj₃ M 1).left)).inv)).opens (rosatiIndex i))
  simpa only [rosatiIndex, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
    New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, ← Over.comp_left, comp_add,
    comp_nsmul, proj, add_zero, smul_zero, and_self] using hi

/-- **The Weil pairing as a value of the integral Rosati unit, from a single matched point.**
Let `q` be the complex Taylor point of the chart family `w ↦ C.point (A w)` and `t` an integral
formal point of the model, over the base point `β` of the integers of `ℂ_p`, with the zero
section as constant term, which agree over `ℂ_p` after the chart logarithm `Z`. Then there is an
integral unit series `G` in three blocks of variables whose image over `ℂ_p` is the Rosati
quotient of the chart germ, and whose value at `(ξ₀, ξ₁, 0)` is the Weil pairing
`ιₚ (exp (B (m • w₀) w₁ - B (m • w₁) w₀))` whenever `w₀`, `w₁` are lifts of `m`-torsion points
whose complex points are the values of `t` at the points `ξ₀`, `ξ₁` of the open unit polydisc. -/
theorem SignedCharts.exists_rosati_torsion_value_of_singlePoint
    (hol : ∀ z : Fin 3 → V₁, HolomorphicAt (fun w ↦ (C.lift₃ w).left) z)
    (par : M.line.picClass.ParallelogramLaw) (m : ℕ)
    (Z : X → MvPowerSeries X ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i)) (A : (X → ℂ) →L[ℂ] V₁)
    (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ M.X)
    (hq : IsTaylorPoint (fun w ↦ C.point (A w)) q)
    (β : Spec (CommRingCat.of (valRingCp p)) ⟶ Spec (CommRingCat.of (𝓞 K)))
    (hβ : specMap (valRingCp p).subtype ≫ β = specMap ιₚ ≫ complexBase σ)
    (t : Over.mk (specMap (MvPowerSeries.C (σ := X)) ≫ β) ⟶ M.group)
    (hzero : specMap (constantCoeff (σ := X)) ≫ t.left = (0 : Over.mk β ⟶ M.group).left)
    (hopen : LandsIn (0 : Over.mk β ⟶ M.group).left (M.line.opens i))
    (hmatch : specMap ((substAlgHom (hasSubst_of_constantCoeff_zero hZ)).toRingHom.comp
      (MvPowerSeries.map ιₚ)) ≫ q = specMap seriesToCp ≫ t.left) :
    ∃ G : (MvPowerSeries (Fin 3 × X) (valRingCp p))ˣ,
      seriesToCp G.val =
        (rosatiBlock Z hZ m (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u)).val ∧
      ∀ (w₀ w₁ : V₁) (lu lv : Unit → E), lu ∈ idealLattice E Unit → lv ∈ idealLattice E Unit →
        m • w₀ = realImage lu → m • w₁ = realImage lv →
        ∀ (ξ₀ ξ₁ : X → valRingCp p)
          (hξ : ∀ k : Fin 3 × X, ‖((if k.1 = 0 then ξ₀ k.2 else if k.1 = 1 then ξ₁ k.2 else 0 :
            valRingCp p) : ℂ_[p])‖ < 1)
          (hξ₀ : ∀ x, ‖(ξ₀ x : ℂ_[p])‖ < 1) (hξ₁ : ∀ x, ‖(ξ₁ x : ℂ_[p])‖ < 1),
        specMap ιₚ ≫ C.point w₀ = specMap ((valRingCp p).subtype.comp (evalInt ξ₀ hξ₀)) ≫ t.left →
        specMap ιₚ ≫ C.point w₁ = specMap ((valRingCp p).subtype.comp (evalInt ξ₁ hξ₁)) ≫ t.left →
        ((evalInt (fun k : Fin 3 × X ↦ if k.1 = 0 then ξ₀ k.2 else if k.1 = 1 then ξ₁ k.2 else 0)
            hξ G.val : valRingCp p) : ℂ_[p]) =
          ιₚ (Complex.exp (fockForm (InfinitePlace E × Unit) (m • w₀) w₁ -
            fockForm (InfinitePlace E × Unit) (m • w₁) w₀)) := by
  let w (v : Fin 3 × X → ℂ) (j : Fin 3) := A (fun i ↦ v (j,i))
  have hw : AnalyticAt ℂ w 0 := AnalyticAt.pi fun j ↦ (A.analyticAt _).comp (AnalyticAt.pi fun i ↦
    (ContinuousLinearMap.proj (j,i) : (Fin 3 × X → ℂ) →L[ℂ] ℂ).analyticAt _)
  obtain ⟨Q, hQ⟩ := exists_isTaylorPoint (C.cubePoint A.toLinearMap)
    ((hol (w 0)).comp hw)
  have hQread : ReadsMarkedGerms (C.cubePoint A.toLinearMap) 1 Q :=
    IsTaylorPoint.readsMarkedGerms 1 (by simpa only [one_mul] using hQ)
  have h0 : C.cubePoint A.toLinearMap 0 = (C.lift₃ 0).left := by
    change (C.lift₃ (fun _ : Fin 3 ↦ A (0 : X → ℂ))).left = _
    rw [map_zero]
    rfl
  have hQopen := (hQ (U := (rosatiTripleLine M m).opens (rosatiIndex i))
    (h0 ▸ C.lands_rosatiIndex_zero m i hi)).1
  have component {B : Over (Spec (CommRingCat.of (𝓞 K)))} (v : Fin 3 → (B ⟶ M.group))
      (j : Fin 3) : lift (v 0) (lift (v 1) (v 2)) ≫ proj₃ M j = v j := by
    fin_cases j <;> simp [proj₃]
  have pro (v : Fin 3 × X → ℂ) (j : Fin 3) :
      C.cubePoint A.toLinearMap v ≫ (proj₃ M j).left = C.point (A (fun i ↦ v (j,i))) := by
    exact congrArg Over.Hom.left (component (fun k ↦ C.expMap (A (fun i ↦ v (k,i)))) j)
  have Qj (j : Fin 3) : Q ≫ (proj₃ M j).left = specMap (inBlock ℂ X j) ≫ q :=
    (taylor_block hq j).unique (by simpa only [pro] using hQ.comp_hom (proj₃ M j).left) |>.symm
  have sc {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
      specMap g ≫ specMap f = specMap (g.comp f) := (Spec.map_comp _ _).symm
  let base := specMap (MvPowerSeries.C (σ := Fin 3 × X)) ≫ β
  let emb (j : Fin 3) : Over.mk base ⟶ Over.mk (specMap (MvPowerSeries.C (σ := X)) ≫ β) :=
    Over.homMk (specMap (inBlock (valRingCp p) X j)) (by
      change specMap _ ≫ specMap _ ≫ β = specMap _ ≫ β
      rw [← Category.assoc, sc]
      exact congrArg (fun f ↦ specMap f ≫ β) (RingHom.ext fun a ↦ by simp [inBlock]))
  let T : Over.mk base ⟶ T₃ := lift (emb 0 ≫ t) (lift (emb 1 ≫ t) (emb 2 ≫ t))
  have Tj (j : Fin 3) :
      T.left ≫ (proj₃ M j).left = specMap (inBlock (valRingCp p) X j) ≫ t.left := by
    exact congrArg Over.Hom.left (component (fun k ↦ emb k ≫ t) j)
  have orig : specMap (constantCoeff (σ := Fin 3 × X)) ≫ T.left = (0 : Over.mk β ⟶ T₃).left := by
    apply triple_ext
    intro j
    have c : (constantCoeff (σ := Fin 3 × X)).comp (inBlock (valRingCp p) X j) = constantCoeff :=
      RingHom.ext fun a ↦ constantCoeff_rename _ _
    rw [Category.assoc, Tj, ← Category.assoc, sc, c, hzero, ← Over.comp_left]
    fin_cases j <;> simp [proj₃, AddMonObj.zero_comp]
  have hTopen : LandsIn T.left ((rosatiTripleLine M m).opens (rosatiIndex i)) :=
    landsIn_of_constantCoeff (orig ▸ lands_rosatiIndex_zero_over (M := M) m β i hopen)
  have hM : specMap (cubeLogPullback Z hZ) ≫ Q = specMap seriesToCp ≫ T.left := by
    apply triple_ext
    intro j
    have sr : (seriesToCp (p := p)).comp (inBlock (valRingCp p) X j) =
        (inBlock ℂ_[p] X j).comp seriesToCp :=
      RingHom.ext fun f ↦ (rename_map (Prod.mk j) (valRingCp p).subtype f).symm
    rw [Category.assoc, Category.assoc, Qj, Tj, ← Category.assoc, sc, cubeLog_block, ← sc,
      Category.assoc, hmatch, ← Category.assoc, sc, ← sr, ← sc, Category.assoc]
  obtain ⟨G, hG, hval⟩ := C.exists_rosati_torsion_value_of_markedPoints Z hZ hol par m i hi
    A.toLinearMap u hu Q hQread hQopen T.left hTopen hM
  refine ⟨G, hG, fun w₀ w₁ lu lv hlu hlv hu' hv' ξ₀ ξ₁ hξ hξ₀ hξ₁ h₀ h₁ ↦ ?_⟩
  let ξ₃ (k : Fin 3 × X) : valRingCp p :=
    if k.1 = 0 then ξ₀ k.2 else if k.1 = 1 then ξ₁ k.2 else 0
  let φ : MvPowerSeries (Fin 3 × X) (valRingCp p) →+* ℂ_[p] :=
    (valRingCp p).subtype.comp (evalInt ξ₃ hξ)
  have k0 : specMap ιₚ ≫ C.point w₀ =
      specMap (φ.comp (inBlock (valRingCp p) X 0)) ≫ t.left := by
    have e : φ.comp (inBlock (valRingCp p) X 0) = (valRingCp p).subtype.comp (evalInt ξ₀ hξ₀) :=
      RingHom.ext fun F ↦ congrArg (valRingCp p).subtype
        (evalInt_rename (Prod.mk 0) ξ₃ hξ ξ₀ hξ₀ (fun y ↦ by simp [ξ₃]) F)
    rw [e]
    exact h₀
  have k1 : specMap ιₚ ≫ C.point w₁ =
      specMap (φ.comp (inBlock (valRingCp p) X 1)) ≫ t.left := by
    have e : φ.comp (inBlock (valRingCp p) X 1) = (valRingCp p).subtype.comp (evalInt ξ₁ hξ₁) :=
      RingHom.ext fun F ↦ congrArg (valRingCp p).subtype
        (evalInt_rename (Prod.mk 1) ξ₃ hξ ξ₁ hξ₁ (fun y ↦ by simp [ξ₃]) F)
    rw [e]
    exact h₁
  have k2 : specMap ιₚ ≫ C.point (0 : V₁) =
      specMap (φ.comp (inBlock (valRingCp p) X 2)) ≫ t.left := by
    have e : φ.comp (inBlock (valRingCp p) X 2) =
        (valRingCp p).subtype.comp (constantCoeff (σ := X)) :=
      RingHom.ext fun F ↦ congrArg (valRingCp p).subtype
        ((evalInt_rename (Prod.mk 2) ξ₃ hξ (fun _ ↦ 0) (fun _ ↦ by simp) (fun y ↦ by simp [ξ₃])
          F).trans (evalInt_of_zero _ _ (fun _ ↦ rfl) F))
    rw [e, ← sc, Category.assoc, hzero]
    change specMap ιₚ ≫ (C.expMap 0).left = _
    rw [map_zero, ← zero_left_base, ← zero_left_base]
    exact zero_left_congr hβ.symm
  have key (j : Fin 3) : specMap ιₚ ≫ C.point (![w₀, w₁, 0] j) =
      specMap (φ.comp (inBlock (valRingCp p) X j)) ≫ t.left := by
    fin_cases j
    · exact k0
    · exact k1
    · exact k2
  have hl (j : Fin 3) :
      (C.lift₃ ![w₀, w₁, 0]).left ≫ (proj₃ M j).left = C.point (![w₀, w₁, 0] j) :=
    congrArg Over.Hom.left (component (fun k ↦ C.expMap (![w₀, w₁, 0] k)) j)
  have hfac : specMap ιₚ ≫ (C.lift₃ ![w₀, w₁, 0]).left = specMap φ ≫ T.left := by
    apply triple_ext
    intro j
    rw [Category.assoc, Category.assoc, Tj, hl j, key j, ← sc, Category.assoc]
  have hw3 : LandsIn (C.lift₃ ![w₀, w₁, 0]).left ((rosatiTripleLine M m).opens (rosatiIndex i)) :=
    landsIn_of_specMap_padicPlace (p := p) (hfac ▸ hTopen.comp _)
  exact hval w₀ w₁ lu lv φ hlu hlv hu' hv'
    (fun c ↦ congrArg Subtype.val (evalInt_C ξ₃ hξ c)) hw3 hfac

end ERH.VacuumDescent.CubicalFibreModel
