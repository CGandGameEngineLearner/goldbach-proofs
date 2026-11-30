import New.Derivatives.Vacuum.CubicalChartReading

/-! # The Rosati line of multiplication by a natural number on the integral model

For two points `x`, `y` of the integral model and a natural number `m`, the Rosati line
is the quotient of the two products of three pull-backs of the model line whose classes are
the two sides of `⟨m x, y⟩ = ⟨x, m y⟩`. The parallelogram law gives it a global frame
(`exists_rosatiFrame`). On the universal triple of points the normalized coefficient of any
global frame is the quotient of six values of the signed analytic basis on a common chart
(`SignedCharts.rosatiFrame_ratio`). On a matched integral formal point the frame is an
integral unit series whose image over `ℂ_p` is the Rosati quotient of the chart germ
(`rosatiBlock`), and its value at a complex point which factors through the integral formal
point is the image of the quotient of the six basis values
(`SignedCharts.exists_rosati_value_of_markedPoints`). At a pair of lifts of `m`-torsion
points the six values cancel and the value is the phase
`exp (B (m • w₀) w₁ - B (m • w₁) w₀)` (`SignedCharts.rosati_torsion_phase`,
`SignedCharts.exists_rosati_torsion_value_of_markedPoints`). -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry New New.Space New.Variety
  New.MarkedFrame NumberField
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.Over
open MvPowerSeries Filter Topology
open scoped BigOperators

namespace ERH.VacuumDescent.CubicalFibreModel

section Line

variable {B : Scheme.{0}} (M : CubicalFibreModel B) {T : Over B}

private def rosatiNumerator (m : ℕ) (x y : T ⟶ M.group) :=
  ((M.line.pull (m • x + y).left).mul (M.line.pull x.left)).mul (M.line.pull (m • y).left)

private def rosatiDenominator (m : ℕ) (x y : T ⟶ M.group) :=
  ((M.line.pull (x + m • y).left).mul (M.line.pull (m • x).left)).mul (M.line.pull y.left)

/-- The Rosati line of multiplication by `m` at two points `x`, `y` of the integral model:
the pull-backs of the model line along `x + m y`, `m x`, `y`, divided by the pull-backs along
`m x + y`, `x`, `m y`. -/
def rosatiLine (m : ℕ) (x y : T ⟶ M.group) :=
  (M.rosatiDenominator m x y).mul (M.rosatiNumerator m x y).inv

/-- The parallelogram law gives a global frame of the Rosati line: the pairing of the class of
the model line satisfies `⟨m x, y⟩ = m ⟨x, y⟩ = ⟨x, m y⟩`. -/
theorem exists_rosatiFrame (h : M.line.picClass.ParallelogramLaw) (m : ℕ) (x y : T ⟶ M.group) :
    ∃ f, (M.rosatiLine m x y).IsFrame f := by
  change (M.rosatiDenominator m x y).IsIsomorphic (M.rosatiNumerator m x y)
  apply New.LineBundle.picClass_eq_iff.mp
  have he : M.line.picClass.pairing (m • x) y = M.line.picClass.pairing x (m • y) := by
    rw [h.pairing_nsmul_left, New.Variety.pairing_comm (x := x) (y := m • y),
      h.pairing_nsmul_left, New.Variety.pairing_comm (x := y) (y := x)]
  simp only [rosatiNumerator, rosatiDenominator, New.LineBundle.picClass_mul, Pic.atPoint,
    Pic.pull_picClass, Pic.pairing] at he ⊢
  linear_combination (norm := module) -he

end Line

private structure AnalyticBasis' {X : Scheme.{0}} {I V : Type} [FinComplexSpace V]
    (L : New.LineBundle X I) (e : V → (Spec (CommRingCat.of ℂ) ⟶ X)) where
  basis : V → I → ℂ
  nonzero : ∀ z i, LandsIn (e z) (L.opens i) → basis z i ≠ 0
  analytic : ∀ z i, LandsIn (e z) (L.opens i) → AnalyticAt ℂ (basis · i) z
  transition : ∀ z i j, LandsIn (e z) (L.opens i) → LandsIn (e z) (L.opens j) →
    basis z i * L.transition i j _ (e z) = basis z j

namespace AnalyticBasis'

variable {X Y : Scheme.{0}} {I J V W : Type} [FinComplexSpace V] [FinComplexSpace W]
variable {L : New.LineBundle X I} {N : New.LineBundle X J} {e : V → (Spec (CommRingCat.of ℂ) ⟶ X)}

private def pull (b : AnalyticBasis' L e) (q : Y ⟶ X) (e' : W → (Spec (CommRingCat.of ℂ) ⟶ Y))
    (f : W → V) (hf : ∀ z, AnalyticAt ℂ f z) (he : ∀ z, e' z ≫ q = e (f z)) :
    AnalyticBasis' (L.pull q) e' where
  basis z i := b.basis (f z) i
  nonzero z i hi := b.nonzero _ _ (he z ▸ landsIn_preimage.mp hi)
  analytic z i hi := (b.analytic _ _ (he z ▸ landsIn_preimage.mp hi)).comp (hf z)
  transition z i j hi hj := by
    change _ * L.transition i j _ (e' z ≫ q) = _
    rw [he]
    exact b.transition _ _ _ (he z ▸ landsIn_preimage.mp hi) (he z ▸ landsIn_preimage.mp hj)

private def mul (b : AnalyticBasis' L e) (b' : AnalyticBasis' N e) : AnalyticBasis' (L.mul N) e where
  basis z ij := b.basis z ij.1 * b'.basis z ij.2
  nonzero z ij hi := mul_ne_zero (b.nonzero _ _ (landsIn_inf.mp hi).1) (b'.nonzero _ _ (landsIn_inf.mp hi).2)
  analytic z ij hi := (b.analytic _ _ (landsIn_inf.mp hi).1).mul (b'.analytic _ _ (landsIn_inf.mp hi).2)
  transition z ij kl hi hj := by
    obtain ⟨hi₁,hi₂⟩ := landsIn_inf.mp hi
    obtain ⟨hj₁,hj₂⟩ := landsIn_inf.mp hj
    simp only [New.LineBundle.mul_transition, Pi.mul_apply]
    rw [mul_mul_mul_comm (b.basis z ij.1) _ _ _, b.transition _ _ _ hi₁ hj₁, b'.transition _ _ _ hi₂ hj₂]

private def inv (b : AnalyticBasis' L e) : AnalyticBasis' L.inv e where
  basis z i := (b.basis z i)⁻¹
  nonzero z i h := inv_ne_zero (b.nonzero _ _ h)
  analytic z i h := (b.analytic _ _ h).inv (b.nonzero _ _ h)
  transition z i j hi hj := by
    change (b.basis z i)⁻¹ * L.transition j i _ (e z) = (b.basis z j)⁻¹
    have he := b.transition z j i hj hi
    field_simp [b.nonzero z i hi, b.nonzero z j hj]
    exact (mul_comm ..).trans he

private def value (b : AnalyticBasis' L e) (s : I → PointFn X) (z : V) :=
  let j := (L.exists_landsIn (e z)).choose
  b.basis z j * s j _ (e z)

private theorem value_eq (b : AnalyticBasis' L e) {s : I → PointFn X} (hs : L.IsSection s)
    (z : V) (i : I) (hi : LandsIn (e z) (L.opens i)) : b.value s z = b.basis z i * s i _ (e z) := by
  let j := (L.exists_landsIn (e z)).choose
  have hj := (L.exists_landsIn (e z)).choose_spec
  change b.basis z j * s j _ (e z) = _
  rw [hs.2 j i _ _ hj hi, ← mul_assoc, b.transition _ j i hj hi]

private theorem analytic_value (b : AnalyticBasis' L e) {s : I → PointFn X} (hs : L.IsSection s)
    (he : ∀ z, HolomorphicAt e z) (z : V) : AnalyticAt ℂ (b.value s) z := by
  obtain ⟨i, hi⟩ := L.exists_landsIn (e z)
  obtain ⟨hnear, ha⟩ := he z (hs.1 i) hi
  exact ((b.analytic z i hi).mul ha).congr (hnear.mono fun w hw ↦ (b.value_eq hs w i hw).symm)

end AnalyticBasis'

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
variable {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} (C : SignedCharts σ M E)

local notation "V₁" => InfinitePlace E × Unit → ℂ
local notation "T₃" => M.group ⊗ (M.group ⊗ M.group)

private theorem SignedCharts.lift₃_proj' (z : Fin 3 → V₁) (i : Fin 3) :
    C.lift₃ z ≫ proj₃ M i = C.expMap (z i) := by
  fin_cases i <;> simp [SignedCharts.lift₃, proj₃]

private def SignedCharts.lineBasis' : AnalyticBasis' M.line C.point :=
  ⟨C.basis, C.nonzero, C.analytic, C.transition⟩

/-- A natural combination of projections, together with the additive coordinate on the
covering vector space. -/
private structure Face' (C : SignedCharts σ M E) where
  mor : T₃ ⟶ M.group
  coord : (Fin 3 → V₁) → V₁
  analytic : ∀ z, AnalyticAt ℂ coord z
  reads : ∀ z, C.lift₃ z ≫ mor = C.expMap (coord z)

namespace Face'

private def single (i : Fin 3) : Face' C :=
  ⟨proj₃ M i, (· i), fun _ ↦ (ContinuousLinearMap.proj i : (Fin 3 → V₁) →L[ℂ] V₁).analyticAt _,
    fun z ↦ C.lift₃_proj' z i⟩

private def add (a b : Face' C) : Face' C :=
  ⟨a.mor + b.mor, fun z ↦ a.coord z + b.coord z, fun z ↦ (a.analytic z).add (b.analytic z), fun z ↦ by
    rw [comp_add, a.reads, b.reads, map_add]⟩

private def nsmul (n : ℕ) (a : Face' C) : Face' C :=
  ⟨n • a.mor, fun z ↦ n • a.coord z, fun z ↦ by
    have h := (analyticAt_const (𝕜 := ℂ) (v := (n : ℂ)) (x := z)).smul (a.analytic z)
    exact h.congr (Filter.Eventually.of_forall fun w ↦ Nat.cast_smul_eq_nsmul ℂ n (a.coord w)), fun z ↦ by
    rw [comp_nsmul, a.reads, map_nsmul]⟩

private def basis (a : Face' C) : AnalyticBasis' (M.line.pull a.mor.left) (fun w ↦ (C.lift₃ w).left) :=
  C.lineBasis'.pull a.mor.left _ a.coord a.analytic fun z ↦ congrArg Over.Hom.left (a.reads z)

end Face'

set_option backward.isDefEq.respectTransparency false in
private def SignedCharts.rosatiBasis (m : ℕ) :
    AnalyticBasis' (M.rosatiLine m (proj₃ M 0) (proj₃ M 1)) (fun w ↦ (C.lift₃ w).left) :=
  let x := Face'.single C 0
  let y := Face'.single C 1
  let num := ((((x.nsmul C m).add C y).basis C).mul (x.basis C)).mul ((y.nsmul C m).basis C)
  let den := (((x.add C (y.nsmul C m)).basis C).mul ((x.nsmul C m).basis C)).mul (y.basis C)
  den.mul num.inv

/-- The same chart is used at all representatives of a complex scheme point. -/
private def chartAt' (q : Spec (CommRingCat.of ℂ) ⟶ M.X) : M.chart := (M.line.exists_landsIn q).choose

private theorem lands_chartAt' (q : Spec (CommRingCat.of ℂ) ⟶ M.X) :
    LandsIn q (M.line.opens (chartAt' q)) := (M.line.exists_landsIn q).choose_spec

private def SignedCharts.β' (v : V₁) := C.basis v (chartAt' (C.point v))

private theorem SignedCharts.β'_period (l : Unit → E) (hl : l ∈ idealLattice E Unit) (v : V₁) :
    C.β' (v + realImage l) = ahMultiplier l v * C.β' v := by
  have he : C.point (v + realImage l) = C.point v := by simp [SignedCharts.point, C.period l hl]
  unfold SignedCharts.β'
  rw [he, C.automorphy l hl _ _ (lands_chartAt' _)]

private def rosIndex (m : ℕ) (q : Over.mk (complexBase σ) ⟶ T₃) :=
  let x := proj₃ M 0
  let y := proj₃ M 1
  let J (a : T₃ ⟶ M.group) := chartAt' (q ≫ a).left
  (((J (x + m • y), J (m • x)), J y), ((J (m • x + y), J x), J (m • y)))

private theorem lands_rosIndex (m : ℕ) (q : Over.mk (complexBase σ) ⟶ T₃) :
    LandsIn q.left ((M.rosatiLine m (proj₃ M 0) (proj₃ M 1)).opens (rosIndex m q)) := by
  simp only [rosatiLine, rosatiDenominator, rosatiNumerator, rosIndex, New.LineBundle.mul_opens,
    New.LineBundle.inv_opens, New.LineBundle.pull_opens,
    landsIn_inf, landsIn_preimage, ← Over.comp_left, lands_chartAt', and_self]

private def rosScalar {V : Type} [AddCommMonoid V] (m : ℕ) (b : V → ℂ) (x y : V) : ℂ :=
  (b (x + m • y) * b (m • x) * b y) / (b (m • x + y) * b x * b (m • y))

private theorem SignedCharts.basis_rosIndex (m : ℕ) (v : Fin 3 → V₁) :
    (C.rosatiBasis m).basis v (rosIndex m (C.lift₃ v)) = rosScalar m C.β' (v 0) (v 1) := by
  simp only [SignedCharts.rosatiBasis, Face'.basis, AnalyticBasis'.mul,
    AnalyticBasis'.inv, Face'.add, Face'.nsmul, Face'.single, AnalyticBasis'.pull,
    SignedCharts.lineBasis', rosScalar, SignedCharts.β', rosIndex, comp_add, comp_nsmul,
    C.lift₃_proj', ← map_nsmul, ← map_add, SignedCharts.point, div_eq_mul_inv]

private theorem realImage_nat_smul' (N : ℕ) (γ : Unit → E) :
    realImage ((N : E) • γ) = N • realImage γ := by
  rw [← cmDiag_realImage]
  ext x
  simp [nsmul_eq_mul]

omit [WeilData E] in
private theorem fock_nsmul_left (m : ℕ) (u z : V₁) :
    fockForm (InfinitePlace E × Unit) (m • u) z = m * fockForm (InfinitePlace E × Unit) u z := by
  rw [map_nsmul, _root_.smul_apply, nsmul_eq_mul]

omit [WeilData E] in
private theorem fock_nsmul_right (m : ℕ) (u z : V₁) :
    fockForm (InfinitePlace E × Unit) u (m • z) = m * fockForm (InfinitePlace E × Unit) u z := by
  rw [map_nsmul, nsmul_eq_mul]

private theorem ahMultiplier_ne (l : Unit → E) (z : V₁) : ahMultiplier l z ≠ 0 :=
  mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)

private theorem ahMultiplier_rosati (m : ℕ) (l : Unit → E) (x y : V₁) :
    ahMultiplier l (x + m • y) * ahMultiplier ((m : E) • l) (m • x) =
      ahMultiplier ((m : E) • l) (m • x + y) * ahMultiplier l x := by
  simp only [ahMultiplier, realImage_nat_smul', map_add, mul_mul_mul_comm (_⁻¹) _ (_⁻¹) _,
    ← Complex.exp_add, fock_nsmul_left, fock_nsmul_right]
  rw [mul_comm (_⁻¹ : ℂ) (_⁻¹ : ℂ)]
  congr 2
  ring

private theorem cancel_ros_multipliers (a b c d x y z u v w : ℂ)
    (h : a*b = c*d) (hc : c*d ≠ 0) :
    (a*x * (b*y) * z) / (c*u * (d*v) * w) = (x*y*z)/(u*v*w) := by
  rw [show a*x * (b*y) * z = (a*b) * (x*y*z) by ac_rfl,
    show c*u * (d*v) * w = (c*d) * (u*v*w) by ac_rfl, h, mul_div_mul_left _ _ hc]

private theorem rosScalar_shift {V : Type} [AddCommMonoid V] (m : ℕ) (b j j' : V → ℂ) (t x y : V)
    (hb : ∀ w, b (w + t) = j w * b w) (hb' : ∀ w, b (w + m • t) = j' w * b w)
    (hj : ∀ w, j w ≠ 0) (hj' : ∀ w, j' w ≠ 0)
    (h : j (x + m • y) * j' (m • x) = j' (m • x + y) * j x) :
    rosScalar m b (x + t) y = rosScalar m b x y := by
  unfold rosScalar
  rw [show x + t + m • y = x + m • y + t by ac_rfl,
    show m • (x + t) + y = m • x + y + m • t by rw [nsmul_add]; ac_rfl, nsmul_add,
    hb (x + m • y), hb' (m • x), hb' (m • x + y), hb x]
  exact cancel_ros_multipliers _ _ _ _ _ _ _ _ _ _ h (mul_ne_zero (hj' _) (hj _))

private theorem rosScalar_swap {V : Type} [AddCommMonoid V] (m : ℕ) (b : V → ℂ) (x y : V) :
    rosScalar m b x y = (rosScalar m b y x)⁻¹ := by
  rw [rosScalar, rosScalar, inv_div, add_comm y, add_comm (m • y)]
  ring

private theorem SignedCharts.rosScalar_period (m : ℕ) (l : Unit → E) (hl : l ∈ idealLattice E Unit)
    (x y : V₁) : rosScalar m C.β' (x + realImage l) y = rosScalar m C.β' x y := by
  have hl' : (m : E) • l ∈ idealLattice E Unit := by
    simpa only [Nat.cast_smul_eq_nsmul] using (idealLattice E Unit).nsmul_mem hl m
  refine rosScalar_shift m C.β' (ahMultiplier l) (ahMultiplier ((m : E) • l)) (realImage l) x y
    (C.β'_period l hl) (fun w ↦ ?_) (ahMultiplier_ne l) (ahMultiplier_ne _)
    (ahMultiplier_rosati m l x y)
  rw [← realImage_nat_smul']
  exact C.β'_period _ hl' w

private theorem SignedCharts.rosScalar_period₂ (m : ℕ) (l : Unit → E) (hl : l ∈ idealLattice E Unit)
    (x y : V₁) : rosScalar m C.β' x (y + realImage l) = rosScalar m C.β' x y := by
  rw [rosScalar_swap, C.rosScalar_period m l hl, ← rosScalar_swap]

private theorem constant_on_signed_cover' {g : V₁ → ℂ} (hd : Differentiable ℂ g)
    (hper : ∀ l ∈ idealLattice E Unit, ∀ v, g (v + realImage l) = g v) (v : V₁) : g v = g 0 := by
  have hmem : g ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
    refine ⟨hd, fun l hl z ↦ ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
    simpa using hper γ hγ z
  have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
  simpa using hdata.apply_smul_of_nonpos hmem v (by simp) 1

private theorem SignedCharts.rosatiValue_const
    (hol : ∀ z : Fin 3 → V₁, HolomorphicAt (fun w ↦ (C.lift₃ w).left) z) (m : ℕ)
    {s} (hs : (M.rosatiLine m (proj₃ M 0) (proj₃ M 1)).IsSection s) (v : Fin 3 → V₁) :
    (C.rosatiBasis m).value s v = (C.rosatiBasis m).value s 0 := by
  let G := (C.rosatiBasis m).value s
  have hG (w : Fin 3 → V₁) : G w = rosScalar m C.β' (w 0) (w 1) *
      s (rosIndex m (C.lift₃ w)) _ (C.lift₃ w).left := by
    rw [show G w = _ from (C.rosatiBasis m).value_eq hs w _ (lands_rosIndex m (C.lift₃ w)),
      C.basis_rosIndex]
  let q (x y z : V₁) := lift (C.expMap x) (lift (C.expMap y) (C.expMap z))
  have hG₃ (x y z : V₁) : G ![x,y,z] = rosScalar m C.β' x y * s (rosIndex m (q x y z)) _ (q x y z).left :=
    hG ![x,y,z]
  have slice (f : V₁ → Fin 3 → V₁) (hf : ∀ w, AnalyticAt ℂ f w)
      (hper : ∀ l ∈ idealLattice E Unit, ∀ w, G (f (w + realImage l)) = G (f w)) (w : V₁) :
      G (f w) = G (f 0) := constant_on_signed_cover'
        (g := fun w ↦ G (f w)) (fun w ↦ (((C.rosatiBasis m).analytic_value hs hol _).comp (hf w)).differentiableAt) hper w
  have hf {f : V₁ → Fin 3 → V₁} (w : V₁)
      (h : ∀ i, AnalyticAt ℂ (fun z ↦ f z i) w) : AnalyticAt ℂ f w := AnalyticAt.pi h
  let a := v 0
  let b := v 1
  let c := v 2
  have he : v = ![a,b,c] := by ext i; fin_cases i <;> rfl
  change G v = G 0
  rw [he]
  calc
    G ![a,b,c] = G ![0,b,c] := by
      apply slice (fun w ↦ ![w,b,c]) _ _ a
      · intro w; apply hf; intro i; fin_cases i <;> first | exact analyticAt_id | exact analyticAt_const
      · intro l hl w
        rw [hG₃, hG₃, C.rosScalar_period m l hl]
        simp only [q, map_add, C.period l hl, add_zero]
    _ = G ![0,0,c] := by
      apply slice (fun w ↦ ![0,w,c]) _ _ b
      · intro w; apply hf; intro i; fin_cases i <;> first | exact analyticAt_id | exact analyticAt_const
      · intro l hl w
        rw [hG₃, hG₃, C.rosScalar_period₂ m l hl]
        simp only [q, map_add, C.period l hl, add_zero]
    _ = G ![0,0,0] := by
      apply slice (fun w ↦ ![0,0,w]) _ _ c
      · intro w; apply hf; intro i; fin_cases i <;> first | exact analyticAt_id | exact analyticAt_const
      · intro l hl w
        rw [hG₃, hG₃]
        simp only [q, map_add, C.period l hl, add_zero]
    _ = G 0 := by congr 1; ext i; fin_cases i <;> rfl

/-- The common chart on all six faces of the Rosati line. -/
def rosatiIndex {I : Type} (i : I) : ((I × I) × I) × ((I × I) × I) := (((i,i),i), ((i,i),i))

private theorem SignedCharts.basis_rosatiIndex (m : ℕ) (w : Fin 3 → V₁) (i : M.chart) :
    (C.rosatiBasis m).basis w (rosatiIndex i) = rosScalar m (C.basis · i) (w 0) (w 1) := by
  simp only [SignedCharts.rosatiBasis, Face'.basis, AnalyticBasis'.mul,
    AnalyticBasis'.inv, Face'.add, Face'.nsmul, Face'.single, AnalyticBasis'.pull,
    SignedCharts.lineBasis', rosScalar, rosatiIndex, div_eq_mul_inv]

/-- The Rosati line of multiplication by `m` on the universal triple of points, at the first
two projections. -/
abbrev rosatiTripleLine (A : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (m : ℕ) :=
  A.rosatiLine m (proj₃ A 0) (proj₃ A 1)

/-- A complex triple lands in the common chart of the Rosati line exactly when its six faces
land in the chart of the model line. -/
theorem SignedCharts.lands_rosatiIndex_iff (m : ℕ) (i : M.chart) (w : Fin 3 → V₁) :
    LandsIn (C.lift₃ w).left ((rosatiTripleLine M m).opens (rosatiIndex i)) ↔
      ((LandsIn (C.point (w 0 + m • w 1)) (M.line.opens i) ∧
        LandsIn (C.point (m • w 0)) (M.line.opens i)) ∧ LandsIn (C.point (w 1)) (M.line.opens i)) ∧
      ((LandsIn (C.point (m • w 0 + w 1)) (M.line.opens i) ∧
        LandsIn (C.point (w 0)) (M.line.opens i)) ∧ LandsIn (C.point (m • w 1)) (M.line.opens i)) := by
  simp only [rosatiTripleLine, rosatiLine, rosatiDenominator, rosatiNumerator, rosatiIndex,
    New.LineBundle.mul_opens, New.LineBundle.inv_opens, New.LineBundle.pull_opens, landsIn_inf,
    landsIn_preimage, ← Over.comp_left, comp_add, comp_nsmul, C.lift₃_proj', ← map_nsmul, ← map_add,
    SignedCharts.point]

/-- The origin lands in the common chart of the Rosati line. -/
theorem SignedCharts.lands_rosatiIndex_zero (m : ℕ) (i : M.chart)
    (hi : LandsIn (C.point 0) (M.line.opens i)) :
    LandsIn (C.lift₃ 0).left ((rosatiTripleLine M m).opens (rosatiIndex i)) := by
  rw [C.lands_rosatiIndex_iff]
  simp only [Pi.zero_apply, smul_zero, add_zero]
  exact ⟨⟨⟨hi, hi⟩, hi⟩, ⟨hi, hi⟩, hi⟩

/-- The normalized coefficient of any global frame of the Rosati line is the Rosati quotient of
six values of the signed analytic basis on a common chart. -/
theorem SignedCharts.rosatiFrame_ratio
    (hol : ∀ z : Fin 3 → V₁, HolomorphicAt (fun w ↦ (C.lift₃ w).left) z) (m : ℕ)
    {f} (hf : (rosatiTripleLine M m).IsFrame f)
    (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i)) (w : Fin 3 → V₁)
    (hw : LandsIn (C.lift₃ w).left ((rosatiTripleLine M m).opens (rosatiIndex i))) :
    f (rosatiIndex i) _ (C.lift₃ w).left / f (rosatiIndex i) _ (C.lift₃ 0).left =
      (C.basis (m • w 0 + w 1) i * C.basis (w 0) i * C.basis (m • w 1) i) /
      (C.basis (w 0 + m • w 1) i * C.basis (m • w 0) i * C.basis (w 1) i) := by
  let j : ((M.chart × M.chart) × M.chart) × ((M.chart × M.chart) × M.chart) := rosatiIndex i
  have hz := C.lands_rosatiIndex_zero m i hi
  have h := C.rosatiValue_const hol m hf.1 w
  rw [(C.rosatiBasis m).value_eq hf.1 w j hw, (C.rosatiBasis m).value_eq hf.1 0 j hz,
    C.basis_rosatiIndex, C.basis_rosatiIndex] at h
  have hn := (C.rosatiBasis m).nonzero w j hw
  rw [C.basis_rosatiIndex] at hn
  have hb : rosScalar m (C.basis · i) 0 0 = 1 := by simp [rosScalar, C.nonzero 0 i hi]
  simp only [Pi.zero_apply, hb, one_mul] at h
  have hinv : (C.basis (m • w 0 + w 1) i * C.basis (w 0) i * C.basis (m • w 1) i) /
      (C.basis (w 0 + m • w 1) i * C.basis (m • w 0) i * C.basis (w 1) i) =
      (rosScalar m (C.basis · i) (w 0) (w 1))⁻¹ := (inv_div _ _).symm
  apply (div_eq_iff (hf.2 j _ _ hz).ne_zero).mpr
  rw [hinv, ← h]
  exact (inv_mul_cancel_left₀ hn _).symm

private theorem phase_cancel (c₁ c₂ e₁ e₂ f₁ f₂ b₀ bu bv : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₂ : e₂ ≠ 0) (hf₁ : f₁ ≠ 0) (hb₀ : b₀ ≠ 0) (hbu : bu ≠ 0) (hbv : bv ≠ 0) :
    (c₁⁻¹ * e₁ * bv * bu * (c₂⁻¹ * f₂ * b₀)) / (c₂⁻¹ * f₁ * bu * (c₁⁻¹ * e₂ * b₀) * bv) =
      (e₁ * f₂) / (f₁ * e₂) := by
  field_simp

/-- At a pair of lifts of `m`-torsion points the Rosati quotient of the six basis values is the
phase of the Weil pairing. -/
theorem SignedCharts.rosati_torsion_phase (m : ℕ) (i : M.chart) (w₀ w₁ : V₁)
    {lu lv : Unit → E} (hlu : lu ∈ idealLattice E Unit) (hlv : lv ∈ idealLattice E Unit)
    (hu : m • w₀ = realImage lu) (hv : m • w₁ = realImage lv)
    (h0 : LandsIn (C.point 0) (M.line.opens i)) (h₀ : LandsIn (C.point w₀) (M.line.opens i))
    (h₁ : LandsIn (C.point w₁) (M.line.opens i)) :
    (C.basis (m • w₀ + w₁) i * C.basis w₀ i * C.basis (m • w₁) i) /
      (C.basis (w₀ + m • w₁) i * C.basis (m • w₀) i * C.basis w₁ i) =
    Complex.exp (fockForm (InfinitePlace E × Unit) (m • w₀) w₁ -
      fockForm (InfinitePlace E × Unit) (m • w₁) w₀) := by
  rw [hu, hv]
  have k₁ : C.basis (realImage lu + w₁) i = ahMultiplier lu w₁ * C.basis w₁ i := by
    rw [add_comm]
    exact C.automorphy lu hlu w₁ i h₁
  have k₂ : C.basis (realImage lv) i = ahMultiplier lv 0 * C.basis 0 i := by
    simpa only [zero_add] using C.automorphy lv hlv 0 i h0
  have k₃ : C.basis (w₀ + realImage lv) i = ahMultiplier lv w₀ * C.basis w₀ i :=
    C.automorphy lv hlv w₀ i h₀
  have k₄ : C.basis (realImage lu) i = ahMultiplier lu 0 * C.basis 0 i := by
    simpa only [zero_add] using C.automorphy lu hlu 0 i h0
  rw [k₁, k₂, k₃, k₄]
  unfold ahMultiplier
  rw [phase_cancel _ _ _ _ _ _ _ _ _ (semichar_ne_zero _) (semichar_ne_zero _)
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (C.nonzero 0 i h0) (C.nonzero w₀ i h₀)
    (C.nonzero w₁ i h₁), ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  simp only [map_zero]
  ring

section Taylor

variable {X : Type} [Fintype X] {R : Type} [CommRing R]

private def coeffVars (c : Fin 3 → ℕ) (i : X) : MvPowerSeries (Fin 3 × X) R :=
  ∑ j, c j • MvPowerSeries.X (j,i)

private theorem coeffVars_subst (c : Fin 3 → ℕ) : HasSubst (coeffVars (R := R) (X := X) c) :=
  hasSubst_of_constantCoeff_zero (by simp [coeffVars])

private def coeffUnit (u : (MvPowerSeries X R)ˣ) (c : Fin 3 → ℕ) :=
  Units.map (substAlgHom (coeffVars_subst (X := X) (R := R) c)).toMonoidHom u

private theorem coeffUnit_val (u : (MvPowerSeries X R)ˣ) (c : Fin 3 → ℕ) :
    (coeffUnit u c).val = u.val.subst (coeffVars c) := substAlgHom_apply _ _

private def coeffSum (c : Fin 3 → ℕ) (v : Fin 3 × X → ℂ) : X → ℂ :=
  ∑ j, c j • fun i ↦ v (j,i)

private theorem alongLine_coeff (u : (MvPowerSeries X ℂ)ˣ) (c : Fin 3 → ℕ) (v : Fin 3 × X → ℂ) :
    alongLine v (coeffUnit u c).val = alongLine (coeffSum c v) u.val := by
  have hv : HasSubst (fun i : Fin 3 × X ↦ linearSeries fun _ : Unit ↦ v i) :=
    hasSubst_of_constantCoeff_zero (by simp [linearSeries])
  rw [alongLine_eq_subst, alongLine_eq_subst, coeffUnit_val]
  rw [subst_comp_subst_apply (coeffVars_subst c) hv]
  congr 1
  funext i
  simp only [coeffVars, ← coe_substAlgHom hv, map_sum, map_nsmul, substAlgHom_apply, subst_X hv]
  simp [linearSeries, coeffSum, Finset.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul, Nat.cast_smul_eq_nsmul ℂ, smul_comm, nsmul_eq_mul]

private def lieRosati (m : ℕ) (u : (MvPowerSeries X R)ˣ) : (MvPowerSeries (Fin 3 × X) R)ˣ :=
  (coeffUnit u ![m,1,0] * coeffUnit u ![1,0,0] * coeffUnit u ![0,m,0]) /
    (coeffUnit u ![1,m,0] * coeffUnit u ![m,0,0] * coeffUnit u ![0,1,0])

/-- Multiplicative Taylor readings for local analytic functions on one complex line. -/
private structure TaylorUnit' (F : (PowerSeries ℂ)ˣ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ g 0
  nonzero : g 0 ≠ 0
  reads : F.val = taylorAtZero g

namespace TaylorUnit'

private theorem mul {F G f g} (h : TaylorUnit' F f) (k : TaylorUnit' G g) :
    TaylorUnit' (F*G) (fun z ↦ f z * g z) :=
  ⟨h.analytic.mul k.analytic, mul_ne_zero h.nonzero k.nonzero,
    (congrArg₂ (· * ·) h.reads k.reads).trans (taylorAtZero_mul h.analytic k.analytic).symm⟩

private theorem div {F G f g} (h : TaylorUnit' F f) (k : TaylorUnit' G g) :
    TaylorUnit' (F/G) (fun z ↦ f z / g z) := by
  have ha : AnalyticAt ℂ (fun z ↦ f z / g z) 0 := h.analytic.div k.analytic k.nonzero
  refine ⟨ha, div_ne_zero h.nonzero k.nonzero, ?_⟩
  apply G.isUnit.mul_left_inj.mp
  calc
    (F / G).val * G.val = F.val := congrArg Units.val (div_mul_cancel F G)
    _ = taylorAtZero f := h.reads
    _ = taylorAtZero (fun z ↦ (f z / g z) * g z) :=
      taylorAtZero_eq_of_germ ((k.analytic.continuousAt.eventually_ne k.nonzero).mono fun _ hw ↦
        (div_mul_cancel₀ _ hw).symm)
    _ = taylorAtZero (fun z ↦ f z / g z) * G.val := by rw [taylorAtZero_mul ha k.analytic, k.reads]

end TaylorUnit'

private theorem SignedCharts.taylor_rosati_on_line (m : ℕ) (i : M.chart)
    (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] V₁) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (v : Fin 3 × X → ℂ) :
    let B (c : Fin 3 → ℕ) (z : ℂ) := C.basis (z • A (coeffSum c v)) i / C.basis 0 i
    TaylorUnit' (Units.map (alongLine v).toMonoidHom (lieRosati m u))
      (fun z ↦ (B ![m,1,0] z * B ![1,0,0] z * B ![0,m,0] z) /
        (B ![1,m,0] z * B ![m,0,0] z * B ![0,1,0] z)) := by
  let B (c : Fin 3 → ℕ) (z : ℂ) := C.basis (z • A (coeffSum c v)) i / C.basis 0 i
  let L := Units.map (alongLine v).toMonoidHom
  have hf (c : Fin 3 → ℕ) : TaylorUnit' (L (coeffUnit u c)) (B c) := by
    have hp : AnalyticAt ℂ (fun z : ℂ ↦ z • A (coeffSum c v)) 0 := analyticAt_id.smul analyticAt_const
    refine ⟨((C.analytic 0 i hi).comp_of_eq hp (by simp)).div_const, ?_, (alongLine_coeff u c v).trans (hu _)⟩
    simp [B, C.nonzero 0 i hi]
  change TaylorUnit' (L (lieRosati m u)) _
  simp only [lieRosati, map_div, map_mul]
  exact (((hf _).mul (hf _)).mul (hf _)).div (((hf _).mul (hf _)).mul (hf _))

private lemma normalized_rosati {a : ℂ} (ha : a ≠ 0) (b c d e g h : ℂ) :
    (b/a * (c/a) * (d/a)) / (e/a * (g/a) * (h/a)) = (b*c*d)/(e*g*h) := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

/-- Taylor comparison of a global frame of the Rosati line with the Rosati quotient of the
chart germ in Lie variables, before the change to algebraic formal parameters. -/
private theorem SignedCharts.rosatiFrame_taylor
    (hol : ∀ z : Fin 3 → V₁, HolomorphicAt (fun w ↦ (C.lift₃ w).left) z) (m : ℕ)
    {f} (hf : (rosatiTripleLine M m).IsFrame f) (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] V₁) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) ℂ)) ⟶ (T₃).left)
    (hq : ReadsMarkedGerms (C.cubePoint A) 1 q)
    (hqj : LandsIn q ((rosatiTripleLine M m).opens (rosatiIndex i))) :
    f (rosatiIndex i) _ q =
      MvPowerSeries.C (f (rosatiIndex i) _ (C.lift₃ 0).left) * (lieRosati m u).val := by
  let j : ((M.chart × M.chart) × M.chart) × ((M.chart × M.chart) × M.chart) := rosatiIndex i
  have hj := C.lands_rosatiIndex_zero m i hi
  have he : C.cubePoint A 0 = (C.lift₃ 0).left := by
    change (C.lift₃ (fun _ : Fin 3 ↦ A (0 : X → ℂ))).left = _
    rw [map_zero]
    rfl
  let d := f j _ (C.lift₃ 0).left
  have hd : d ≠ 0 := (hf.2 j _ _ hj).ne_zero
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change alongLine v (f j _ q) = alongLine v (MvPowerSeries.C d * _)
  rw [hq _ (hf.1.1 j) (he ▸ hj) hqj, map_mul]
  have hdc : alongLine v (MvPowerSeries.C d) = PowerSeries.C d := by
    simp [alongLine, rescale_eq_subst, subst_C]
    rfl
  have T := C.taylor_rosati_on_line m i hi A u hu v
  rw [hdc, ← taylorAtZero_const, show alongLine v (lieRosati m u).val = _ from T.reads,
    ← taylorAtZero_mul analyticAt_const T.analytic]
  let W (t : ℂ) (k : Fin 3) : V₁ := t • A (fun i ↦ v (k,i))
  have hW : AnalyticAt ℂ W 0 := AnalyticAt.pi fun _ ↦ analyticAt_id.smul analyticAt_const
  have hz : W 0 = 0 := funext fun _ ↦ zero_smul ℂ _
  have hpath (t : ℂ) : C.cubePoint A (t • (1 * v)) = (C.lift₃ (W t)).left := by
    rw [one_mul]
    unfold SignedCharts.cubePoint
    congr 2
    funext k
    exact map_smul A t (fun i ↦ v (k,i))
  have hjW : LandsIn (C.lift₃ (W 0)).left ((rosatiTripleLine M m).opens j) := by rw [hz]; exact hj
  have near := (((hol (W 0)).comp hW) (hf.1.1 j) hjW).1
  have hface (c : Fin 3 → ℕ) (t : ℂ) :
      t • A (coeffSum c v) = c 0 • W t 0 + c 1 • W t 1 + c 2 • W t 2 := by
    simp only [coeffSum, map_nsmul, map_add, Fin.sum_univ_three, smul_add, W]
    rw [smul_comm t (c 0), smul_comm t (c 1), smul_comm t (c 2)]
  apply taylorAtZero_eq_of_germ
  filter_upwards [near] with t ht
  rw [hpath]
  have h := C.rosatiFrame_ratio hol m hf i hi (W t) ht
  have h' := (div_eq_iff hd).mp h
  rw [h', mul_comm _ d]
  congr 1
  simp only [hface, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_smul, zero_smul, add_zero, zero_add]
  exact (normalized_rosati (C.nonzero 0 i hi) _ _ _ _ _ _).symm

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
variable (Z : X → MvPowerSeries X ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)

private def blockVars' (a : Fin 3 × X) : MvPowerSeries (Fin 3 × X) ℂ_[p] :=
  rename (Prod.mk a.1) (Z a.2)

include hZ in
omit [PadicPlace p] in
private theorem blockVars'_subst : HasSubst (blockVars' Z) :=
  hasSubst_of_constantCoeff_zero (by simp [blockVars', constantCoeff_rename, hZ])

private theorem cubeLogPullback_C' (a : ℂ) :
    cubeLogPullback Z hZ (MvPowerSeries.C a) = MvPowerSeries.C (ιₚ a) := by
  simp [cubeLogPullback, subst_C]

/-- The chart logarithm at the combination of the three blocks with natural coefficients `c`. -/
def rosatiLog (c : Fin 3 → ℕ) (i : X) : MvPowerSeries (Fin 3 × X) ℂ_[p] :=
  ∑ j, (c j : ℂ_[p]) • rename (Prod.mk j) (Z i)

include hZ in
omit [PadicPlace p] in
theorem rosatiLog_zero (c : Fin 3 → ℕ) (i : X) : constantCoeff (rosatiLog Z c i) = 0 := by
  simp [rosatiLog, constantCoeff_rename, hZ]

/-- Pull a unit series back to the combination of the three independent formal chart points
with natural coefficients `c`. -/
def rosatiFace (b : (MvPowerSeries X ℂ_[p])ˣ) (c : Fin 3 → ℕ) : (MvPowerSeries (Fin 3 × X) ℂ_[p])ˣ :=
  Units.map (substAlgHom (hasSubst_of_constantCoeff_zero (rosatiLog_zero Z hZ c))).toMonoidHom b

omit [PadicPlace p] in
theorem rosatiFace_val (b : (MvPowerSeries X ℂ_[p])ˣ) (c : Fin 3 → ℕ) :
    (rosatiFace Z hZ b c).val = b.val.subst (rosatiLog Z c) := substAlgHom_apply _ _

/-- The Rosati quotient of a unit series in the three blocks, after the chart logarithm `Z`:
`[b(mZ₀+Z₁) · b(Z₀) · b(mZ₁)] / [b(Z₀+mZ₁) · b(mZ₀) · b(Z₁)]`. -/
def rosatiBlock (Z : X → MvPowerSeries X ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0) (m : ℕ)
    (b : (MvPowerSeries X ℂ_[p])ˣ) : (MvPowerSeries (Fin 3 × X) ℂ_[p])ˣ :=
  (rosatiFace Z hZ b ![m,1,0] * rosatiFace Z hZ b ![1,0,0] * rosatiFace Z hZ b ![0,m,0]) /
    (rosatiFace Z hZ b ![1,m,0] * rosatiFace Z hZ b ![m,0,0] * rosatiFace Z hZ b ![0,1,0])

omit [PadicPlace p] in
/-- The cross-multiplied identity of the six substituted series defining `rosatiBlock`. -/
theorem rosatiBlock_val_mul (m : ℕ) (b : (MvPowerSeries X ℂ_[p])ˣ) :
    (rosatiBlock Z hZ m b).val *
        (b.val.subst (rosatiLog Z ![1,m,0]) * b.val.subst (rosatiLog Z ![m,0,0]) *
          b.val.subst (rosatiLog Z ![0,1,0])) =
      b.val.subst (rosatiLog Z ![m,1,0]) * b.val.subst (rosatiLog Z ![1,0,0]) *
        b.val.subst (rosatiLog Z ![0,m,0]) := by
  simp only [← rosatiFace_val Z hZ]
  exact congrArg Units.val (div_mul_cancel
    (rosatiFace Z hZ b ![m,1,0] * rosatiFace Z hZ b ![1,0,0] * rosatiFace Z hZ b ![0,m,0])
    (rosatiFace Z hZ b ![1,m,0] * rosatiFace Z hZ b ![m,0,0] * rosatiFace Z hZ b ![0,1,0]))

omit [PadicPlace p] in
/-- The Rosati quotient of a normalized unit series is normalized. -/
theorem rosatiBlock_origin (m : ℕ) (b : (MvPowerSeries X ℂ_[p])ˣ) (h : constantCoeff b.val = 1) :
    constantCoeff (rosatiBlock Z hZ m b).val = 1 := by
  have hb (c : Fin 3 → ℕ) : constantCoeff (rosatiFace Z hZ b c).val = 1 := by
    rw [rosatiFace_val]
    have hsub := hasSubst_of_constantCoeff_zero (rosatiLog_zero Z hZ c)
    have h0 := constantCoeff_subst_eq_zero hsub (rosatiLog_zero Z hZ c) (by
      rw [map_sub, h, map_one, sub_self] : constantCoeff (b.val - 1) = 0)
    rw [← coe_substAlgHom hsub, map_sub, map_one, coe_substAlgHom hsub, map_sub, map_one,
      sub_eq_zero] at h0
    exact h0
  change (Units.map constantCoeff.toMonoidHom (rosatiBlock Z hZ m b)).val = 1
  have hu (c : Fin 3 → ℕ) : Units.map constantCoeff.toMonoidHom (rosatiFace Z hZ b c) = 1 :=
    Units.ext (hb c)
  simp only [rosatiBlock, map_div, map_mul, hu, mul_one, div_one, Units.val_one]

private theorem cubeLogPullback_coeff (u : (MvPowerSeries X ℂ)ˣ) (c : Fin 3 → ℕ) :
    Units.map (cubeLogPullback Z hZ).toMonoidHom (coeffUnit u c) =
      rosatiFace Z hZ (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u) c := by
  apply Units.ext
  change substAlgHom (blockVars'_subst Z hZ) ((MvPowerSeries.map ιₚ) (coeffUnit u c).val) = _
  rw [substAlgHom_apply, coeffUnit_val, rosatiFace_val]
  change ((MvPowerSeries.map ιₚ) (u.val.subst (coeffVars c))).subst (blockVars' Z) =
    ((MvPowerSeries.map ιₚ) u.val).subst (rosatiLog Z c)
  rw [MvPowerSeries.map_subst (coeffVars_subst c)]
  have hf (i : X) : (MvPowerSeries.map ιₚ) (coeffVars (R := ℂ) c i) = coeffVars c i := by
    simp [coeffVars]
  simp_rw [hf]
  rw [subst_comp_subst_apply (coeffVars_subst c) (blockVars'_subst Z hZ)]
  congr 1
  funext i
  simp only [coeffVars, ← coe_substAlgHom (blockVars'_subst Z hZ), map_sum, map_nsmul,
    substAlgHom_apply, subst_X (blockVars'_subst Z hZ), blockVars', rosatiLog,
    Nat.cast_smul_eq_nsmul]

private theorem cubeLogPullback_lieRosati (m : ℕ) (u : (MvPowerSeries X ℂ)ˣ) :
    Units.map (cubeLogPullback Z hZ).toMonoidHom (lieRosati m u) =
      rosatiBlock Z hZ m (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u) := by
  simp only [lieRosati, rosatiBlock, map_div, map_mul, cubeLogPullback_coeff]

/-- Read the Rosati line on a matched integral formal point. The integral unit series `G` is
the frame of the Rosati line on the integral formal point, normalized at the origin; over `ℂ_p`
it is the Rosati quotient of the chart germ, and at every ring homomorphism `φ` through which a
complex triple `w` factors after base change its value is the image of the Rosati quotient of
the six values of the signed analytic basis at `w`. -/
theorem SignedCharts.exists_rosati_value_of_markedPoints
    (hol : ∀ z : Fin 3 → V₁, HolomorphicAt (fun w ↦ (C.lift₃ w).left) z)
    (par : M.line.picClass.ParallelogramLaw) (m : ℕ)
    (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] V₁) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) ℂ)) ⟶ (T₃).left)
    (hq : ReadsMarkedGerms (C.cubePoint A) 1 q)
    (hqj : LandsIn q ((rosatiTripleLine M m).opens (rosatiIndex i)))
    (t : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) (valRingCp p))) ⟶ (T₃).left)
    (ht : LandsIn t ((rosatiTripleLine M m).opens (rosatiIndex i)))
    (hmatch : specMap (cubeLogPullback Z hZ) ≫ q = specMap seriesToCp ≫ t) :
    ∃ G : (MvPowerSeries (Fin 3 × X) (valRingCp p))ˣ,
      seriesToCp G.val = (rosatiBlock Z hZ m (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u)).val ∧
      ∀ (w : Fin 3 → V₁) (φ : MvPowerSeries (Fin 3 × X) (valRingCp p) →+* ℂ_[p]),
        (∀ c : valRingCp p, φ (MvPowerSeries.C c) = (c : ℂ_[p])) →
        LandsIn (C.lift₃ w).left ((rosatiTripleLine M m).opens (rosatiIndex i)) →
        specMap ιₚ ≫ (C.lift₃ w).left = specMap φ ≫ t →
        φ G.val = ιₚ ((C.basis (m • w 0 + w 1) i * C.basis (w 0) i * C.basis (m • w 1) i) /
                      (C.basis (w 0 + m • w 1) i * C.basis (m • w 0) i * C.basis (w 1) i)) := by
  let j : ((M.chart × M.chart) × M.chart) × ((M.chart × M.chart) × M.chart) := rosatiIndex i
  let h := M.exists_rosatiFrame par m (proj₃ M 0) (proj₃ M 1)
  let g := h.choose j
  let d := g _ (C.lift₃ 0).left
  let b := Units.map (MvPowerSeries.map ιₚ).toMonoidHom u
  let F := rosatiBlock Z hZ m b
  have hz := C.lands_rosatiIndex_zero m i hi
  have hd : d ≠ 0 := (h.choose_spec.2 j _ _ hz).ne_zero
  have hc : constantCoeff u.val = 1 := by
    have he := congrArg PowerSeries.constantCoeff (hu 0)
    simp [alongLine, C.nonzero 0 i hi] at he
    exact (constantCoeff_C _).symm.trans he
  have h₀ : constantCoeff b.val = 1 := by
    change constantCoeff ((MvPowerSeries.map ιₚ) u.val) = 1
    rw [constantCoeff_map, hc, map_one]
  have htay := C.rosatiFrame_taylor hol m h.choose_spec i hi A u hu q hq hqj
  have hreg := h.choose_spec.1.1 j
  let W := (h.choose_spec.2 j _ t ht).unit
  have hW : seriesToCp W.val = MvPowerSeries.C (ιₚ d) * F.val := by
    calc
      seriesToCp W.val = g _ (specMap seriesToCp ≫ t) := (hreg (CommRingCat.ofHom seriesToCp) t ht).symm
      _ = g _ (specMap (cubeLogPullback Z hZ) ≫ q) := congrArg (g _) hmatch.symm
      _ = cubeLogPullback Z hZ (g _ q) := hreg (CommRingCat.ofHom _) q hqj
      _ = _ := by
        change cubeLogPullback Z hZ (h.choose j _ q) = _
        rw [htay, map_mul, cubeLogPullback_C']
        congr 1
        exact congrArg Units.val (cubeLogPullback_lieRosati Z hZ m u)
  let e := Units.map constantCoeff.toMonoidHom W
  let a := Units.map (valRingCp p).subtype.toMonoidHom e
  have ha : a.val = ιₚ d := by
    have hF : constantCoeff F.val = 1 := rosatiBlock_origin Z hZ m b h₀
    simpa [a, e, seriesToCp, constantCoeff_map, hF] using congrArg constantCoeff hW
  have hGW : (W / Units.map MvPowerSeries.C.toMonoidHom e).val * MvPowerSeries.C e.val = W.val :=
    congrArg Units.val (div_mul_cancel W (Units.map MvPowerSeries.C.toMonoidHom e))
  have had : (ιₚ d : ℂ_[p]) ≠ 0 := (map_ne_zero ιₚ).mpr hd
  refine ⟨W / Units.map MvPowerSeries.C.toMonoidHom e, ?_, ?_⟩
  · change seriesToCp (W.val * (Units.map MvPowerSeries.C.toMonoidHom e⁻¹).val) = F.val
    rw [map_mul, hW]
    change _ * (MvPowerSeries.map (valRingCp p).subtype) (MvPowerSeries.C (e⁻¹).val) = _
    rw [map_C, ← ha]
    change MvPowerSeries.C a.val * F.val * MvPowerSeries.C (a⁻¹).val = _
    rw [mul_right_comm, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  · intro w φ hφ hw hfac
    have hφW : φ W.val = ιₚ (g _ (C.lift₃ w).left) := by
      calc
        φ W.val = g _ (specMap φ ≫ t) := (hreg (CommRingCat.ofHom φ) t ht).symm
        _ = g _ (specMap ιₚ ≫ (C.lift₃ w).left) := congrArg (g _) hfac.symm
        _ = ιₚ (g _ (C.lift₃ w).left) := hreg (CommRingCat.ofHom ιₚ) _ hw
    have hmul := congrArg φ hGW
    rw [map_mul, hφ, hφW] at hmul
    change _ * a.val = _ at hmul
    rw [ha] at hmul
    rw [← C.rosatiFrame_ratio hol m h.choose_spec i hi w hw, map_div₀]
    exact (eq_div_iff had).mpr hmul

/-- The Weil pairing as a value of the integral Rosati unit: the integral unit series of
`SignedCharts.exists_rosati_value_of_markedPoints` takes, at a ring homomorphism `φ` through
which the complex point of a pair `(w₀, w₁)` of lifts of `m`-torsion points factors, the value
`ιₚ (exp (B (m • w₀) w₁ - B (m • w₁) w₀))`. -/
theorem SignedCharts.exists_rosati_torsion_value_of_markedPoints
    (hol : ∀ z : Fin 3 → V₁, HolomorphicAt (fun w ↦ (C.lift₃ w).left) z)
    (par : M.line.picClass.ParallelogramLaw) (m : ℕ)
    (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] V₁) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) ℂ)) ⟶ (T₃).left)
    (hq : ReadsMarkedGerms (C.cubePoint A) 1 q)
    (hqj : LandsIn q ((rosatiTripleLine M m).opens (rosatiIndex i)))
    (t : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) (valRingCp p))) ⟶ (T₃).left)
    (ht : LandsIn t ((rosatiTripleLine M m).opens (rosatiIndex i)))
    (hmatch : specMap (cubeLogPullback Z hZ) ≫ q = specMap seriesToCp ≫ t) :
    ∃ G : (MvPowerSeries (Fin 3 × X) (valRingCp p))ˣ,
      seriesToCp G.val = (rosatiBlock Z hZ m (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u)).val ∧
      ∀ (w₀ w₁ : V₁) (lu lv : Unit → E)
        (φ : MvPowerSeries (Fin 3 × X) (valRingCp p) →+* ℂ_[p]),
        lu ∈ idealLattice E Unit → lv ∈ idealLattice E Unit →
        m • w₀ = realImage lu → m • w₁ = realImage lv →
        (∀ c : valRingCp p, φ (MvPowerSeries.C c) = (c : ℂ_[p])) →
        LandsIn (C.lift₃ ![w₀, w₁, 0]).left ((rosatiTripleLine M m).opens (rosatiIndex i)) →
        specMap ιₚ ≫ (C.lift₃ ![w₀, w₁, 0]).left = specMap φ ≫ t →
        φ G.val = ιₚ (Complex.exp (fockForm (InfinitePlace E × Unit) (m • w₀) w₁ -
          fockForm (InfinitePlace E × Unit) (m • w₁) w₀)) := by
  obtain ⟨G, hG, hval⟩ := C.exists_rosati_value_of_markedPoints Z hZ hol par m i hi A u hu q hq hqj t ht hmatch
  refine ⟨G, hG, fun w₀ w₁ lu lv φ hlu hlv hu' hv' hφ hw hfac ↦ ?_⟩
  have hl := (C.lands_rosatiIndex_iff m i ![w₀, w₁, 0]).mp hw
  rw [hval ![w₀, w₁, 0] φ hφ hw hfac]
  exact congrArg ιₚ (C.rosati_torsion_phase m i w₀ w₁ hlu hlv hu' hv' hi hl.2.1.2 hl.1.2)

end Taylor

end ERH.VacuumDescent.CubicalFibreModel
