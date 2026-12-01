import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Lib.GroupScheme.Raynaud.CompletedOrderScalars
import Lib.GroupScheme.Raynaud.FormalKernelCoordinates
import Lib.GroupScheme.Raynaud.CartierCharacterSeries

/-! # Tame substitutions of the completed CM order on a marked formal chart -/

noncomputable section

namespace New.Raynaud

set_option maxHeartbeats 250000

open AlgebraicGeometry CategoryTheory CommRingCat PointFn MvPowerSeries New.Variety
open CartierTorsionTower NumberField
open scoped Classical Ring

section Jets

variable {ι D : Type} [Fintype ι] [CommRing D] (p : ℕ)
local notation "P" => MvPowerSeries ι D
local notation "J" => jetIdeal (ι := ι) (Ideal.span {(p : D)})

/-- A substitution fixing the origin preserves every mixed jet,
also over a ramified coefficient ring. -/
theorem preserves_mixedJet (f : P →ₐ[D] P) (center : ∀ i, constantCoeff (f (X i)) = 0)
    (n : ℕ) : J n ≤ (J n).comap f.toRingHom := by
  let H : Ideal P := Ideal.span {(p : P)} ⊔ Ideal.span (Set.range X)
  have inc : H ≤ (J 1).comap f.toRingHom := by
    apply sup_le
    · rw [Ideal.span_le,Set.singleton_subset_iff]
      change f (p : P) ∈ J 1
      rw [map_natCast]
      exact jetIdeal_one_mem _ (by rw [map_natCast]; exact Ideal.subset_span (Set.mem_singleton _))
    · apply Ideal.span_le.mpr (Set.range_subset_iff.mpr ?_)
      intro i
      change f (X i) ∈ J 1
      exact jetIdeal_one_mem _ ((center i).symm ▸ zero_mem _)
  refine (mixedJet_le_pow p n).trans ?_
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
  exact (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr inc) n).trans (jetIdeal_pow_le _ n)

omit [Fintype ι] in
private theorem jet_ext [IsAdicComplete (Ideal.span {(p : D)}) D] {F G : P}
    (h : ∀ n, Ideal.Quotient.mk (J n) F = Ideal.Quotient.mk (J n) G) : F = G := by
  let c (n : ℕ) := Ideal.Quotient.mk (J n) G
  exact (existsUnique_series_of_mixedJets _ c (fun {_ _} _ ↦ rfl)).unique h (fun _ ↦ rfl)

end Jets

/-- Representatives congruent modulo pᵏ have the same action on every
point killed by pᵏ, even when the point is over a nonreduced test ring. -/
theorem smul_eq_of_orderCongruence {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    {p k : ℕ} {a b : S} {x : M} (h : Ideal.Quotient.mk ((Ideal.span {(p : S)}) ^ k) a =
      Ideal.Quotient.mk ((Ideal.span {(p : S)}) ^ k) b) (hx : p ^ k • x = 0) : a • x = b • x := by
  have mem := Ideal.Quotient.eq.mp h
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at mem
  obtain ⟨t,ht⟩ := mem
  rw [← sub_eq_zero,← sub_smul,ht,mul_comm,mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,hx,smul_zero]

/-- In an algebra-valued reading of a power series over the same nonzero
ring, no variable can specialize to a unit. -/
theorem not_isUnit_eval_X {D ι : Type} [CommRing D] [Nontrivial D]
    (e : MvPowerSeries ι D →ₐ[D] D) (i : ι) : ¬ IsUnit (e (X i)) := by
  rintro ⟨u,hu⟩
  have h : IsUnit (1 - C (↑u⁻¹ : D) * X i : MvPowerSeries ι D) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have h' := h.map e
  rw [map_sub,map_one,map_mul,show e (C (↑u⁻¹ : D)) = _ from e.commutes _,← hu] at h'
  simp at h'

section Completion
variable {D ι S F : Type} [CommRing D] [Fintype ι] [CommRing S] [Monoid F] (p : ℕ)
local notation "P" => MvPowerSeries ι D
local notation "J" => jetIdeal (ι := ι) (Ideal.span {(p : D)})
local notation "I" => Ideal.span {(p : S)}

omit [Fintype ι] in
/-- Extend order substitutions to compatible scalar classes. The extension
acts on entire series, agrees with any sufficiently precise representative
on each jet, and commutes with all the original order substitutions. -/
private theorem complete_action [IsAdicComplete (Ideal.span {(p : D)}) D]
    (σ : S →* (P →ₐ[D] P)) (pres : ∀ b n, J n ≤ (J n).comap (σ b).toRingHom)
    (cut : ℕ → ℕ) (cont : ∀ n (a b : S), Ideal.Quotient.mk (I ^ cut n) a =
      Ideal.Quotient.mk (I ^ cut n) b → ∀ G : P, Ideal.Quotient.mk (J n) (σ a G) =
        Ideal.Quotient.mk (J n) (σ b G))
    (a : ℕ → F → S) (c : ∀ k : ℕ, F →ₙ* S ⧸ I ^ k)
    (red : ∀ k u, Ideal.Quotient.mk (I ^ k) (a k u) = c k u)
    (compat : ∀ {k l : ℕ} (h : k ≤ l) u, Ideal.Quotient.factorPow I h (c l u) = c k u) :
    ∃ L : F →ₙ* (P →ₐ[D] P),
      (∀ n u k, cut n ≤ k → ∀ G, Ideal.Quotient.mk (J n) (L u G) =
        Ideal.Quotient.mk (J n) (σ (a k u) G)) ∧
      ∀ u b, Commute (L u) (σ b) := by
  let π (n : ℕ) := Ideal.Quotient.mk (J n)
  have reduce {k l : ℕ} (h : k ≤ l) (u : F) : Ideal.Quotient.mk (I ^ k) (a l u) = c k u :=
    (congrArg (Ideal.Quotient.factorPow I h) (red l u)).trans (compat h u)
  have agree (n : ℕ) {k : ℕ} (h : cut n ≤ k) (u : F) (G : P) :
      π n (σ (a (cut n) u) G) = π n (σ (a k u) G) :=
    cont n _ _ ((red _ _).trans (reduce h u).symm) G
  have lim (u : F) (G : P) : ∃! H : P, ∀ n, π n H = π n (σ (a (cut n) u) G) := by
    apply existsUnique_series_of_mixedJets
    intro m n h
    let l := max (cut n) (cut m)
    calc
      _ = Ideal.Quotient.factor (jetIdeal_antitone _ h) (π n (σ (a l u) G)) :=
        congrArg _ (agree n (le_max_left ..) u G)
      _ = π m (σ (a l u) G) := rfl
      _ = _ := (agree m (le_max_right ..) u G).symm
  let L (u : F) (G : P) := (lim u G).choose
  have repr (u : F) (G : P) (n : ℕ) : π n (L u G) = π n (σ (a (cut n) u) G) :=
    (lim u G).choose_spec.1 n
  let act (u : F) : P →ₐ[D] P := {
    toFun := L u
    map_one' := jet_ext p fun n ↦ (repr u 1 n).trans (congrArg (π n) (map_one _))
    map_mul' := fun G H ↦ jet_ext p fun n ↦ by
      change π n (L u (G*H)) = π n (L u G * L u H)
      rw [repr,map_mul,map_mul,map_mul,repr,repr]
    map_zero' := jet_ext p fun n ↦ (repr u 0 n).trans (congrArg (π n) (map_zero _))
    map_add' := fun G H ↦ jet_ext p fun n ↦ by
      change π n (L u (G+H)) = π n (L u G + L u H)
      rw [repr,map_add,map_add,map_add,repr,repr]
    commutes' := fun d ↦ jet_ext p fun n ↦ (repr u _ n).trans (congrArg (π n) ((σ _).commutes d)) }
  have transport (b : S) (n : ℕ) {G H : P} (eq : π n G = π n H) :
      π n (σ b G) = π n (σ b H) := by
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact pres b n (Ideal.Quotient.eq.mp eq)
  have mul (u v : F) : act (u*v) = act u * act v := by
    ext1 G
    apply jet_ext p
    intro n
    change π n (L (u*v) G) = π n (L u (L v G))
    rw [repr,repr,transport _ _ (repr v G n)]
    rw [← AlgHom.mul_apply,← map_mul]
    apply cont
    rw [map_mul,red,red,red,map_mul]
  refine ⟨{toFun := act, map_mul' := mul},fun n u k h G ↦ (repr u G n).trans (agree n h u G),?_⟩
  intro u b
  change act u * σ b = σ b * act u
  ext1 G
  apply jet_ext p
  intro n
  change π n (L u (σ b G)) = π n (σ b (L u G))
  rw [repr,transport _ _ (repr u G n),← AlgHom.mul_apply,← AlgHom.mul_apply,← map_mul,← map_mul,mul_comm]

end Completion

section Chart
variable {R S ι : Type} [CommRing R] [IsLocalRing R] [CommRing S] [Fintype ι]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj S A]
    {U : A.left.Opens} {z : ι → Γ(A.left,U)} {Y : specOver R (MvPowerSeries ι R) ⟶ A}
    (hY : IsFormalScalarChart (O := S) z Y)
include hY

omit [Fintype ι] [IsLocalRing R] in
private theorem scalar_lands (a : S) : LandsIn (a • Y).left U := by
  obtain ⟨_,eq⟩ := hY.2.2.2 a
  rw [← eq]
  exact hY.1.comp _

omit [IsLocalRing R] [Fintype ι] in
theorem scalar_parameters_pull {C : Type} [CommRing C] [Algebra R C]
    (q : MvPowerSeries ι R →ₐ[R] C) (a : S) (i : ι) :
    q (parameterValue z (a • Y) i) =
      ofSection (z i) _ (a • (specOver.map q ≫ Y)).left -
        algebraMap R C (ofSection (z i) _ (0 : specOver R R ⟶ A).left) := by
  rw [parameterValue,map_sub,show q (MvPowerSeries.C _) = _ from q.commutes _,← ModuleObj.comp_smul]
  exact congrArg (· - _) (isRegularOn_ofSection (z i) (ofHom q.toRingHom) (a • Y).left
    (scalar_lands hY a)).symm

omit [IsLocalRing R] [Fintype ι] in
private theorem scalar_origin (a : S) (i : ι) :
    constantCoeff (parameterValue z (a • Y) i) = 0 := by
  have H := scalar_parameters_pull hY (seriesOrigin (R := R)) a i
  rw [hY.2.1,smul_zero] at H
  exact H.trans (sub_self _)

omit [IsLocalRing R] [Fintype ι] in
/-- The order multiplication law in the coordinates of the given chart. -/
theorem scalar_parameters_mul (a b : S) (i : ι) :
    (parameterValue z (a • Y) i).subst (parameterValue z (b • Y)) =
      parameterValue z ((a*b) • Y) i := by
  obtain ⟨s,eq⟩ := hY.2.2.2 b
  have H := scalar_parameters_pull hY (substAlgHom (R := R) s) a i
  rw [eq,← mul_smul] at H
  rwa [substAlgHom_apply,← c_eq_algebraMap] at H

variable (D : Type) [CommRing D] [Algebra R D]

/-- Pullback by a global order element on the marked chart, with
coefficients extended to the chosen valuation ring. -/
def formalOrderPullback : S →* (MvPowerSeries ι D →ₐ[D] MvPowerSeries ι D) where
  toFun a := substAlgHom (((hY.2.2.2 a).choose).map (algebraMap R D))
  map_one' := by
    ext1 G
    rw [substAlgHom_apply]
    simp only [one_smul,hY.2.2.1,map_X,subst_self,id_eq,AlgHom.one_apply]
  map_mul' a b := by
    ext1 G
    simp only [AlgHom.mul_apply,substAlgHom_apply]
    rw [subst_comp_subst_apply ((hY.2.2.2 b).choose.map (algebraMap R D))
      ((hY.2.2.2 a).choose.map (algebraMap R D))]
    apply congrArg (fun t ↦ G.subst t)
    funext i
    rw [← map_subst (hY.2.2.2 a).choose,scalar_parameters_mul hY,mul_comm]

omit [IsLocalRing R] [Fintype ι] in
theorem formalOrderPullback_X (a : S) (i : ι) :
    formalOrderPullback hY D a (X i) = (parameterValue z (a • Y) i).map (algebraMap R D) :=
  substAlgHom_X ((hY.2.2.2 a).choose.map (algebraMap R D)) i

omit [IsLocalRing R] [Fintype ι] in
theorem formalOrderPullback_center (a : S) (i : ι) :
    constantCoeff (formalOrderPullback hY D a (X i)) = 0 := by
  rw [formalOrderPullback_X,constantCoeff_map,scalar_origin hY,map_zero]

omit [IsLocalRing R] [Fintype ι] in
/-- Scalar substitution on an extended series commutes with the map
extending its coefficients from the original marked chart. -/
theorem formalOrderPullback_map (b : S) (G : MvPowerSeries ι R) :
    formalOrderPullback hY D b (chartCoefficientMap G) =
      chartCoefficientMap ((substAlgHom (R := R) (hY.2.2.2 b).choose) G) := by
  change substAlgHom ((hY.2.2.2 b).choose.map (algebraMap R D)) _ = _
  simpa only [chartCoefficientMap,AlgHom.coe_mk,RingHom.coe_coe,substAlgHom_apply] using
    (map_subst (h := algebraMap R D) (hY.2.2.2 b).choose G).symm

omit [IsLocalRing R] in
/-- A scalar kills a point of the chosen formal chart exactly when all the
pulled-back parameters vanish at its reading. -/
theorem scalar_chart_eq_zero_iff {C : Type} [CommRing C] [Algebra R C]
    (q : MvPowerSeries ι R →ₐ[R] C) (a : S) :
    a • (specOver.map q ≫ Y) = 0 ↔ ∀ i, q (parameterValue z (a • Y) i) = 0 := by
  constructor
  · intro kill i
    rw [scalar_parameters_pull hY,kill]
    let o : specOver R R ⟶ A := 0
    have lo : LandsIn o.left U := by
      rw [show o = _ from hY.2.1.symm]
      exact hY.1.comp _
    have base : specOver.map (Algebra.ofId R C) ≫ o = 0 := comp_zero _
    rw [← base,sub_eq_zero]
    exact isRegularOn_ofSection (z i) (ofHom (algebraMap R C)) o.left lo
  · intro zero
    let σ := substAlgHom (R := R) (hY.2.2.2 a).choose
    have hx (i : ι) : (q.comp σ) (X i) = 0 := by
      change q (substAlgHom ((hY.2.2.2 a).choose) (X i)) = 0
      rw [substAlgHom_X]
      exact zero i
    have fac : q.comp σ = (Algebra.ofId R C).comp (seriesOrigin (R := R)) :=
      AlgHom.ext fun G ↦ (apply_eq_constant_of_variables_zero (q.comp σ).toRingHom hx G).trans
        ((q.comp σ).commutes _)
    rw [← ModuleObj.comp_smul,← (hY.2.2.2 a).choose_spec,← Category.assoc,specOver.map_comp,
      fac,← specOver.map_comp,Category.assoc,hY.2.1,comp_zero]

end Chart


section Tangent
open TrivSqZeroExt

variable {R ι : Type} [CommRing R]

/-- The first-order arc through the origin along variable j. Its nilpotent
coordinate is exactly the coefficient of the corresponding linear monomial. -/
private def firstArc (j : ι) : MvPowerSeries ι R →ₐ[R] TrivSqZeroExt R R where
  toFun G := ⟨constantCoeff G,constantCoeff (pderiv j G)⟩
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_add' G H := TrivSqZeroExt.ext (map_add _ _ _) (by change constantCoeff _ = _ + _; simp)
  map_mul' G H := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change constantCoeff _ = constantCoeff G * constantCoeff (pderiv j H) +
      constantCoeff (pderiv j G) * constantCoeff H
    simp [Derivation.leibniz,smul_eq_mul,mul_comm])
  commutes' r := TrivSqZeroExt.ext (constantCoeff_C r) (by change constantCoeff (pderiv j (C r)) = 0; simp)

private theorem firstArc_snd (j : ι) (G : MvPowerSeries ι R) :
    (firstArc j G).snd = coeff (Finsupp.single j 1) G := by
  change constantCoeff (pderiv j G) = _
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv]
  simp

/-- Chain rule for an arbitrary algebra endomorphism preserving the origin.
Testing its composite on dual numbers also works for completed order actions. -/
theorem coeff_linear_pullback [Fintype ι] (f : MvPowerSeries ι R →ₐ[R] MvPowerSeries ι R)
    (center : ∀ i, constantCoeff (f (X i)) = 0) (G : MvPowerSeries ι R) (j : ι) :
    coeff (Finsupp.single j 1) (f G) =
      ∑ i, coeff (Finsupp.single i 1) G * coeff (Finsupp.single j 1) (f (X i)) := by
  let q := (firstArc j).comp f
  have jet := kills_second_jet 0 q.toRingHom (kerIdeal R R) (kerIdeal_sq R R) (by simp)
    (fun i ↦ show constantCoeff (f (X i)) = 0 from center i)
  have eq := congrArg TrivSqZeroExt.snd (apply_eq_first_order _ q jet G)
  rw [← firstArc_snd j (f G)]
  simpa [q,firstArc_snd,algebraMap_eq_inl,snd_sum,smul_eq_mul] using eq


variable {S : Type} [CommRing S] [Fintype ι] {A : Over (Spec (CommRingCat.of R))}
    [AddObj A] [ModuleObj S A] {U : A.left.Opens} {z : ι → Γ(A.left,U)}
    {Y : specOver R (MvPowerSeries ι R) ⟶ A} {m : S → Matrix ι ι R}

/-- The linear coefficient of a global scalar on the actual universal
chart equals the corresponding entry of its marked Lie matrix. -/
theorem coeff_scalar_parameter (chart : IsLieChart A (𝟙 _) U z m)
    (hY : IsFormalScalarChart (O := S) z Y) (a : S) (i j : ι) :
    coeff (Finsupp.single j 1) (parameterValue z (a • Y) i) = m a i j := by
  classical
  let Q := TrivSqZeroExt R R
  let q : MvPowerSeries ι R →ₐ[R] Q := firstArc j
  let ψ := ofHom (fstHom R R R).toRingHom
  let φ := ofHom (algebraMap R Q)
  let y := specOver.map q ≫ Y
  have inf : IsInfinitesimal ψ y := by
    have red : specOver.map (fstHom R R R) ≫ y = 0 := by
      change specOver.map (fstHom R R R) ≫ (specOver.map q ≫ Y) = 0
      rw [← Category.assoc,specOver.map_comp]
      exact hY.2.1
    obtain ⟨l,hl⟩ := (eq_zero_iff_factors_zero_section (f := specOver.map (fstHom R R R) ≫ y)).mp red
    exact eq_zero_iff_factors_zero_section.mpr ⟨l,hl⟩
  let o := (0 : specOver R R ⟶ A)
  have lo : LandsIn o.left U := by
    rw [show o = specOver.map (seriesOrigin (R := R)) ≫ Y from hY.2.1.symm]
    exact hY.1.comp _
  have zero (l : ι) : ofSection (z l) _ (0 : specOver R Q ⟶ A).left =
      algebraMap R Q (ofSection (z l) _ o.left) := by
    have eq : specOver.map (Algebra.ofId R Q) ≫ o = 0 := comp_zero _
    rw [← eq]
    exact isRegularOn_ofSection (z l) φ o.left lo
  have readings (b : S) (l : ι) : q (parameterValue z (b • Y) l) = tangentCoords z (b • y) l := by
    rw [tangentCoords,zero]
    exact scalar_parameters_pull hY q b l
  have dy (l : ι) : (tangentCoords z y l).snd = Pi.single (M := fun _ ↦ R) j 1 l := by
    have eq := readings (1 : S) l
    rw [one_smul,one_smul,hY.2.2.1] at eq
    rw [← eq]
    change constantCoeff (pderiv j (X l : MvPowerSeries ι R)) = _
    by_cases h : l = j
    · subst l; simp
    · simp [pderiv_X_of_ne h,Pi.single_eq_of_ne h]
  have action := congrArg TrivSqZeroExt.snd
    (congrFun (chart.tangentCoords_smul (φ := φ) (by simp [φ]) inf a) i)
  rw [← readings,firstArc_snd] at action
  change coeff (Finsupp.single j 1) _ = (∑ l, TrivSqZeroExt.inl (m a i l) * tangentCoords z y l).snd at action
  have entry (l : ι) : (TrivSqZeroExt.inl (m a i l) * tangentCoords z y l : TrivSqZeroExt R R).snd =
      m a i l * Pi.single (M := fun _ ↦ R) j 1 l := by
    change m a i l * (tangentCoords z y l).snd + 0 * (tangentCoords z y l).fst = _
    rw [zero_mul,add_zero,dy]
  rw [snd_sum] at action
  simpa [entry,Pi.single_apply] using action

/-- The Jacobian of multiplication by a natural number on the chosen
centred chart is that scalar matrix. -/
theorem scalar_nat_jacobian [DecidableEq ι] (chart : IsLieChart A (𝟙 _) U z m)
    (hY : IsFormalScalarChart (O := S) z Y) (D : Type) [CommRing D] [Algebra R D]
    (n : ℕ) : (fun i j ↦ coeff (Finsupp.single j 1) (formalOrderPullback hY D (n : S) (X i)) :
      Matrix ι ι D) = (n : Matrix ι ι D) := by
  classical
  let ρ : S →+* Matrix ι ι R := LinearMap.toMatrixAlgEquiv'.toRingHom.comp chart.tangentAction
  have hm : m (n : S) = (n : Matrix ι ι R) := (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _).symm.trans (map_natCast ρ n)
  ext i j
  simp only [formalOrderPullback_X,coeff_map,coeff_scalar_parameter chart hY,hm,Matrix.natCast_apply]
  split <;> simp

end Tangent

section Geometric
variable {K D ι S : Type} [Field K] {R : ValuationSubring K} [CommRing D] [Algebra R D]
    [Fintype ι] [CommRing S] {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj S A]
    {U : A.left.Opens} {z : ι → Γ(A.left,U)} {Y : specOver R (MvPowerSeries ι R) ⟶ A}
    (hY : IsFormalScalarChart (O := S) z Y) (p : ℕ)
local notation "P" => MvPowerSeries ι D
local notation "J" => jetIdeal (ι := ι) (Ideal.span {(p : D)})
local notation "I" => Ideal.span {(p : S)}

private theorem formalOrderPullback_continuous {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    (n : ℕ) : ∃ k : ℕ, ∀ a b : S, Ideal.Quotient.mk (I ^ k) a = Ideal.Quotient.mk (I ^ k) b →
    ∀ G : P, Ideal.Quotient.mk (J n) (formalOrderPullback hY D a G) =
      Ideal.Quotient.mk (J n) (formalOrderPullback hY D b G) := by
  let Y' := specOver.map (chartCoefficientMap (D := D)) ≫ Y
  have orig : specOver.map (chartOrigin (O := R) (D := D)) ≫ Y' = 0 := by
    have eq : (chartOrigin (O := R) (ι := ι) (D := D)).comp chartCoefficientMap =
        (Algebra.ofId R D).comp (seriesOrigin (R := R)) := by
      ext1 G
      exact constantCoeff_map _ _
    rw [← Category.assoc,specOver.map_comp,eq,← specOver.map_comp,Category.assoc,hY.2.1,comp_zero]
  let Q := P ⧸ J n
  let π : P →ₐ[D] Q := Ideal.Quotient.mkₐ D _
  let q := (Ideal.Quotient.mkₐ R (J n)).comp (chartCoefficientMap (D := D))
  obtain ⟨k,hk⟩ := torsion_on_mixedJet (p := p) dim Y' orig n
  have killed : p^k • (specOver.map q ≫ Y) = 0 := by
    rwa [← Category.assoc,specOver.map_comp] at hk
  refine ⟨k,fun a b hab ↦ ?_⟩
  have points := smul_eq_of_orderCongruence hab killed
  let σ := formalOrderPullback hY D
  have eqX (i : ι) : π (σ a (X i)) = π (σ b (X i)) := by
    simp only [σ,formalOrderPullback_X]
    change q (parameterValue z (a • Y) i) = q (parameterValue z (b • Y) i)
    rw [scalar_parameters_pull hY,scalar_parameters_pull hY,points]
  let N : Ideal Q := (J 1).map π.toRingHom
  have nil : IsNilpotent N := by
    refine ⟨n,?_⟩
    change ((J 1).map (Ideal.Quotient.mk (J n))) ^ n = ⊥
    rw [← Ideal.map_pow,← le_bot_iff,← Ideal.map_quotient_self (J n)]
    exact Ideal.map_mono (jetIdeal_pow_le _ n)
  have eq := algHom_ext_of_nilpotent_variables (π.comp (σ a)) (π.comp (σ b)) N nil
    (fun i ↦ by
      apply Ideal.mem_map_of_mem π.toRingHom
      exact jetIdeal_one_mem _ ((formalOrderPullback_center hY D a i).symm ▸ zero_mem _)) eqX
  exact fun G ↦ DFunLike.congr_fun eq G


/-- Multiplication by a positive rational integer carries the represented
formal character to its corresponding power, on the very same chart. -/
theorem character_formalOrderPullback_nat {Ψ : AddChar (specOver R K ⟶ A) K}
    (T : CartierTorsionTower (S := S) R A p Ψ)
    [IsAdicComplete (Ideal.span {(p : D)}) D] {G : P}
    (hG : T.RepresentsCharacterSeries (specOver.map (chartCoefficientMap (D := D)) ≫ Y) G)
    (n : ℕ) (hn : 0 < n) : formalOrderPullback hY D (n : S) G = G ^ n := by
  let c := chartCoefficientMap (O := R) (D := D) (ι := ι)
  let Z := specOver.map c ≫ Y
  have powers (l : ℕ) : T.RepresentsCharacterSeries ((l+1) • Z) (G ^ (l+1)) := by
    induction l with
    | zero => simpa using hG
    | succ l ih => simpa only [pow_succ G (l+1),succ_nsmul] using ih.add T hG
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let b := ((l+1 : ℕ) : S)
  let s := formalOrderPullback hY D b
  let ρ := substAlgHom (R := R) (hY.2.2.2 b).choose
  have base : (s.restrictScalars R).comp c = c.comp ρ := by
    ext1 F
    exact formalOrderPullback_map hY D b F
  have point : specOver.map (s.restrictScalars R) ≫ Z = (l+1) • Z := by
    change specOver.map _ ≫ (specOver.map c ≫ Y) = _
    rw [← Category.assoc,specOver.map_comp,base,← specOver.map_comp,Category.assoc,
      (hY.2.2.2 b).choose_spec,ModuleObj.comp_smul]
    exact Nat.cast_smul_eq_nsmul S (l+1) Z
  apply jet_ext p
  intro k
  let π := Ideal.Quotient.mkₐ R (J k)
  let q := π.comp (s.restrictScalars R)
  obtain ⟨h,eq⟩ := hG _ q ⟨k,fun H hH ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
    (preserves_mixedJet p s (formalOrderPullback_center hY D b) k hH)⟩
  obtain ⟨h',eq'⟩ := powers l _ π ⟨k,fun _ hH ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hH⟩
  have pts : specOver.map q ≫ Z = specOver.map π ≫ ((l+1) • Z) := by
    rw [show specOver.map q = _ from (specOver.map_comp _ _).symm,Category.assoc,point]
  change q G = π (G ^ (l+1))
  rw [eq,eq']
  exact (show ∀ (x y : specOver R _ ⟶ A) (hx hy), x = y → T.value x hx = T.value y hy by
    intro x y hx hy e; subst y; rfl) _ _ _ _ pts

end Geometric


theorem pow_apply_of_pos {F B : Type*} [Monoid F] [Monoid B] (L : F →ₙ* B)
  (a : F) (n : ℕ) (hn : 0 < n) : L a ^ n = L (a ^ n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ _ (m+1),pow_succ a (m+1),map_mul,ih]

private theorem map_mem_cast_pow {T V : Type*} {p n : ℕ} [CommRing T] [CommRing V] (f : T →+* V) {b : T}
    (h : b ∈ (Ideal.span {(p : T)}) ^ n) : f b ∈ (Ideal.span {(p : V)}) ^ n := by
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h ⊢
  simpa only [map_pow,map_natCast] using map_dvd f h

section Tame
open Matrix

variable {K E D ι : Type} [Field K] {R : ValuationSubring K} [Field E] [NumberField E]
    [CommRing D] [Algebra R D] [Fintype ι] {A : Over (Spec (CommRingCat.of R))} [AddObj A]
    [ModuleObj (𝓞 E) A] {U : A.left.Opens} {z : ι → Γ(A.left,U)}
    {Y : specOver R (MvPowerSeries ι R) ⟶ A} (hY : IsFormalScalarChart (O := 𝓞 E) z Y)
    (p : ℕ) [Fact p.Prime] (w : FinPlace E)
local notation "P" => MvPowerSeries ι D
local notation "F" => (𝓞 E ⧸ w.asIdeal)

/-- The completed tame action is the limit of the global scalar actions,
with prescribed reduction at each prime dividing p. In particular it can
be specialized at a p-adically small point of the prime kernel. -/
def IsTameChartAction (L : F →ₙ* (P →ₐ[D] P)) : Prop :=
  (∀ u b, Commute (L u) (formalOrderPullback hY D b)) ∧
  ∀ n : ℕ, ∀ u : F, ∃ t : 𝓞 E, Ideal.Quotient.mk w.asIdeal t = u ∧
    (∀ v : FinPlace E, v ≠ w → (p : 𝓞 E) ∈ v.asIdeal → Ideal.Quotient.mk v.asIdeal t = 0) ∧
    t ^ Nat.card F - t ∈ (Ideal.span {(p : 𝓞 E)}) ^ n ∧
    ∀ G : P, Ideal.Quotient.mk (jetIdeal (Ideal.span {(p : D)}) n) (L u G) =
      Ideal.Quotient.mk (jetIdeal (Ideal.span {(p : D)}) n) (formalOrderPullback hY D t G)

/-- The formal completion of the given smooth group carries exact
residue-scalar pullbacks. No unramified hypothesis on the order is needed. -/
theorem exists_tameChartAction [IsAdicComplete (Ideal.span {(p : D)}) D]
    {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    ∃ L : F →ₙ* (P →ₐ[D] P), IsTameChartAction hY p w L := by
  let : Field F := Ideal.Quotient.field _
  have : Finite F := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let := Fintype.ofFinite F
  choose cut cont using formalOrderPullback_continuous (D := D) hY p dim
  obtain ⟨a,c,red,compat,res,away⟩ := exists_supported_residueScalars p w hw
  obtain ⟨L,approx,comm⟩ := complete_action p (formalOrderPullback hY D)
    (fun b ↦ preserves_mixedJet p _ (formalOrderPullback_center hY D b)) cut cont a c red compat
  refine ⟨L,comm,fun n u ↦ ?_⟩
  let k := max (cut n) n
  refine ⟨a k u,res _ _,fun v ne h ↦ away v ne h _ _,?_,approx n u k (le_max_left _ _)⟩
  apply Ideal.pow_le_pow_right (le_max_right (cut n) n)
  apply Ideal.Quotient.eq.mp
  rw [Nat.card_eq_fintype_card,map_pow,red,pow_apply_of_pos (c k) _ _ Fintype.card_pos,FiniteField.pow_card]

/-- Powers of one supported global lift converge on every mixed jet to the
completed residue action. The exponent is the residue field cardinality. -/
theorem IsTameChartAction.supported_powers_on_jet
    {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L)
    {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    {h : ℕ} (hh : 0 < h) (card : Nat.card F = p ^ h) (a : 𝓞 E)
    (away : ∀ v : FinPlace E, v ≠ w → (p : 𝓞 E) ∈ v.asIdeal → a ∈ v.asIdeal)
    (m : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ G : P,
      Ideal.Quotient.mk (jetIdeal (Ideal.span {(p : D)}) m) (L (Ideal.Quotient.mk w.asIdeal a) G) =
        Ideal.Quotient.mk (jetIdeal (Ideal.span {(p : D)}) m)
          (formalOrderPullback hY D (a ^ (p ^ h) ^ n) G) := by
  let I : Ideal (𝓞 E) := Ideal.span {(p : 𝓞 E)}
  let J := I.radical
  obtain ⟨e,he⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (show J ≤ I.radical from le_rfl)
    (IsNoetherian.noetherian J)
  obtain ⟨k,cont⟩ := formalOrderPullback_continuous (D := D) hY p dim m
  obtain ⟨t,red,other,root,jet⟩ := hL.2 (max k m) (Ideal.Quotient.mk w.asIdeal a)
  have agree : t ≡ a [SMOD J] := by
    apply Ideal.Quotient.eq.mpr
    rw [show J = I.radical from rfl, Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro Q ⟨sub,prime⟩
    have mem : (p : 𝓞 E) ∈ Q := sub (Ideal.subset_span (Set.mem_singleton _))
    have ne : Q ≠ ⊥ := fun eq ↦
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞 E) ≠ 0) (by simpa [eq] using mem)
    let v : FinPlace E := ⟨Q,prime,ne⟩
    change t - a ∈ v.asIdeal
    by_cases same : v = w
    · rw [same]
      exact Ideal.Quotient.eq.mp red
    · exact v.asIdeal.sub_mem (Ideal.Quotient.eq_zero_iff_mem.mp (other v same mem)) (away v same mem)
  have hpJ : (p : 𝓞 E) ∈ J := Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
  let ρ := Ideal.Quotient.mk (I ^ k)
  have fixed : ρ t ^ (p ^ h) = ρ t := by
    rw [← map_pow]
    apply Ideal.Quotient.eq.mpr
    rw [← card]
    exact Ideal.pow_le_pow_right (le_max_left k m) root
  have iterate (n : ℕ) : ρ (t ^ (p ^ h) ^ n) = ρ t := by
    rw [map_pow]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ (p ^ h) n, pow_mul, ih, fixed]
  refine ⟨e*k, fun n hn G ↦ ?_⟩
  have exp : e*k ≤ h*n+1 := by
    have le := Nat.mul_le_mul_right n (show 1 ≤ h from hh)
    simp only [Nat.one_mul] at le
    omega
  have down : J ^ (h*n+1) ≤ I ^ k := (Ideal.pow_le_pow_right exp).trans
    ((pow_mul J e k).symm ▸ Ideal.pow_right_mono he k)
  have cong := ((agree.pow_pow_add_one hpJ (h*n)).mono down)
  rw [pow_mul p h n] at cong
  have scalars : ρ t = ρ (a ^ (p ^ h) ^ n) := (iterate n).symm.trans cong
  have app := Ideal.Quotient.eq.mpr
    (jetIdeal_antitone (Ideal.span {(p : D)}) (le_max_right k m) (Ideal.Quotient.eq.mp (jet G)))
  exact app.trans (cont t _ scalars G)

omit [NumberField E] [Fact p.Prime] [Fintype ι] in
/-- Congruence at a single finite jet suffices on a nonreduced test algebra. -/
theorem IsTameChartAction.evaluate_jet {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L)
    {B : Type} [CommRing B] (q : P →+* B) {n : ℕ}
    (jet : ∀ H ∈ jetIdeal (Ideal.span {(p : D)}) n, q H = 0) (u : F) (G : P) (v : B)
    (read : ∀ t : 𝓞 E, Ideal.Quotient.mk w.asIdeal t = u → q (formalOrderPullback hY D t G) = v) :
    q (L u G) = v := by
  obtain ⟨t,ht,_,_,eq⟩ := hL.2 n u
  rw [← read t ht,← sub_eq_zero,← map_sub]
  exact jet _ (Ideal.Quotient.eq.mp (eq G))

omit [NumberField E] [Fact p.Prime] in
/-- A continuous evaluation at which all integral representatives give the
same value also reads that value on the completed action. -/
theorem IsTameChartAction.evaluate {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L)
    {B : Type} [CommRing B] [IsHausdorff (Ideal.span {(p : B)}) B] (q : P →+* B)
    (small : ∀ i, q (X i) ∈ (Ideal.span {(p : B)}).radical) (u : F) (G : P) (v : B)
    (read : ∀ t : 𝓞 E, Ideal.Quotient.mk w.asIdeal t = u → q (formalOrderPullback hY D t G) = v) :
    q (L u G) = v := by
  let I := Ideal.span {(p : B)}
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
  obtain ⟨m,hm⟩ := mixedJet_continuous p q small n
  obtain ⟨t,ht,_,_,eq⟩ := hL.2 m u
  rw [← read t ht,← map_sub]
  exact hm (Ideal.Quotient.eq.mp (eq G))

omit [NumberField E] [Fact p.Prime] in
/-- The whole Jacobian after specialization to characteristic p is one
global Lie matrix. The representative has the required residues at every
prime above p, and is common to all entries. -/
theorem IsTameChartAction.exists_jacobian_representative
    {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L)
    {m : 𝓞 E → Matrix ι ι R} (chart : IsLieChart A (𝟙 _) U z m)
    {C : Type} [CommRing C] (φ : D →+* C) (hp : (p : C) = 0) (u : F) :
    ∃ t : 𝓞 E, Ideal.Quotient.mk w.asIdeal t = u ∧
      (∀ v : FinPlace E, v ≠ w → (p : 𝓞 E) ∈ v.asIdeal → Ideal.Quotient.mk v.asIdeal t = 0) ∧
      (fun i j ↦ φ (coeff (Finsupp.single j 1) (L u (X i)))) = (m t).map (φ.comp (algebraMap R D)) := by
  obtain ⟨t,ht,away,_,eq⟩ := hL.2 2 u
  have jac : (fun i j ↦ φ (coeff (Finsupp.single j 1) (L u (X i)))) = (m t).map (φ.comp (algebraMap R D)) := by
    ext i j
    have h := Ideal.Quotient.eq.mp (eq (X i)) (Finsupp.single j 1)
    rw [map_sub,formalOrderPullback_X,coeff_map,coeff_scalar_parameter chart hY] at h
    have diff : coeff (Finsupp.single j 1) (L u (X i)) - algebraMap R D (m t i j) ∈
        Ideal.span {(p : D)} := by simpa [Finsupp.degree_single] using h
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp diff
    apply sub_eq_zero.mp
    change φ _ - φ _ = 0
    rw [← map_sub,hb,map_mul,map_natCast,hp,zero_mul]
  exact ⟨t,ht,away,jac⟩

/-- In characteristic p the Lie matrix of every element of the selected
prime acts nilpotently on the supported tangent summand. The exponent is
obtained from the radical of (p), so ramification is allowed. -/
theorem IsTameChartAction.nilpotent_supported_jacobian [DecidableEq ι]
    {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L)
    {m : 𝓞 E → Matrix ι ι R} (chart : IsLieChart A (𝟙 _) U z m)
    {C : Type} [CommRing C] (φ : D →+* C) (hp : (p : C) = 0)
    {π : 𝓞 E} (hw : π ∈ w.asIdeal) (u : F) :
    let M := (m π).map (φ.comp (algebraMap R D))
    let J : Matrix ι ι C := fun i j ↦ φ (coeff (Finsupp.single j 1) (L u (X i)))
    Commute M J ∧ IsNilpotent (M * J) := by
  let f := φ.comp (algebraMap R D)
  let ρ : 𝓞 E →+* Matrix ι ι C := (f.mapMatrix (m := ι)).comp
    (LinearMap.toMatrixAlgEquiv'.toRingHom.comp chart.tangentAction)
  have mat (b : 𝓞 E) : ρ b = (m b).map f :=
    congrArg (fun M : Matrix ι ι R ↦ M.map f) (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' (m b))
  obtain ⟨t,_,away,rep⟩ := hL.exists_jacobian_representative (hY := hY) (p := p) (w := w) chart φ hp u
  have jac := rep.trans (mat t).symm
  have rad : π*t ∈ (Ideal.span {(p : 𝓞 E)}).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro Q ⟨sub,prime⟩
    have mem : (p : 𝓞 E) ∈ Q := sub (Ideal.subset_span (Set.mem_singleton _))
    have ne : Q ≠ ⊥ := fun eq ↦ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞 E) ≠ 0)
      (by simpa [eq] using mem)
    let v : FinPlace E := ⟨Q,prime,ne⟩
    by_cases vw : v = w
    · exact Q.mul_mem_right t (show π ∈ v.asIdeal from vw ▸ hw)
    · exact Q.mul_mem_left π (Ideal.Quotient.eq_zero_iff_mem.mp (away v vw mem))
  obtain ⟨n,hn⟩ := rad
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hn
  dsimp only
  rw [← mat,jac]
  refine ⟨(Commute.all π t).map ρ, n,?_⟩
  rw [← map_mul,← map_pow,hb,map_mul,map_natCast]
  have zero : (p : Matrix ι ι C) = 0 := by ext; simp [Matrix.natCast_apply,hp]
  rw [zero,zero_mul]

omit [NumberField E] [Fact p.Prime] in
/-- On a marked eigenline the linear part of the completed action is the
unique tame lift of its residue scalar. The representative is tested at
the selected place and at every other place above p. -/
theorem IsTameChartAction.mulVec_of_residue [IsHausdorff (Ideal.span {(p : D)}) D]
    {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L)
    {m : 𝓞 E → Matrix ι ι R} (chart : IsLieChart A (𝟙 _) U z m)
    (θ : 𝓞 E →+* R) (v : ι → R) (eig : ∀ t, m t *ᵥ v = θ t • v)
    (u : F) (scalarLift : R) (root : scalarLift ^ Nat.card F = scalarLift)
    (char : (Nat.card F : IsLocalRing.ResidueField R) = 0)
    (res : ∀ t : 𝓞 E, Ideal.Quotient.mk w.asIdeal t = u →
      (∀ v' : FinPlace E, v' ≠ w → (p : 𝓞 E) ∈ v'.asIdeal → Ideal.Quotient.mk v'.asIdeal t = 0) →
      IsLocalRing.residue R (θ t) = IsLocalRing.residue R scalarLift) :
    (fun i j ↦ coeff (Finsupp.single j 1) (L u (X i)) : Matrix ι ι D) *ᵥ ((algebraMap R D) ∘ v) =
      algebraMap R D scalarLift • ((algebraMap R D) ∘ v) := by
  let I := Ideal.span {(p : D)}
  funext i
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
  let π := Ideal.Quotient.mk (I ^ n)
  let φ := π.comp (algebraMap R D)
  obtain ⟨t,ht,away,fix,rep⟩ := hL.2 (n+1) u
  have entry (j : ι) : π (coeff (Finsupp.single j 1) (L u (X i))) = φ (m t i j) := by
    have eq := Ideal.Quotient.eq.mp (rep (X i))
    have h := eq (Finsupp.single j 1)
    rw [map_sub,formalOrderPullback_X,coeff_map,coeff_scalar_parameter chart hY] at h
    exact Ideal.Quotient.eq.mpr (by simpa [I,Finsupp.degree_single] using h)
  have ht' := map_mem_cast_pow θ (Ideal.pow_le_pow_right (Nat.le_succ n) fix)
  rw [map_sub,map_pow] at ht'
  have scalar : φ (θ t) = φ scalarLift := Ideal.Quotient.eq.mpr (by
    rw [← map_sub]
    exact map_mem_cast_pow (algebraMap R D) (sub_mem_of_tame_root _ char (res t ht away) ht' root))
  have eq := congrArg φ (congrFun (eig t) i)
  change π (∑ j, _ * algebraMap R D (v j)) = π (algebraMap R D scalarLift * algebraMap R D (v i))
  simp only [map_sum,map_mul,entry]
  simp only [Matrix.mulVec, dotProduct,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,scalar] at eq
  simpa only [φ,RingHom.comp_apply] using eq

omit [NumberField E] [Fact p.Prime] in
/-- The completed action fixes the origin exactly. -/
theorem IsTameChartAction.center [IsAdicComplete (Ideal.span {(p : D)}) D]
    {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L) (u : F) (i : ι) :
    constantCoeff (L u (X i)) = 0 := by
  apply hL.evaluate (hY := hY) (p := p) (w := w) constantCoeff (fun j ↦ by simp) u
  exact fun b _ ↦ formalOrderPullback_center hY D b i

omit [NumberField E] [Fact p.Prime] in
/-- The Jacobians of the supported substitutions form the same
multiplicative residue action on the tangent module over every coefficient
ring. Its identity is the Jacobian of the supported projector. -/
def IsTameChartAction.jacobianAction [IsAdicComplete (Ideal.span {(p : D)}) D]
    {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L)
    {C : Type} [CommRing C] (φ : D →+* C) : F →ₙ* Matrix ι ι C where
  toFun u i j := φ (coeff (Finsupp.single j 1) (L u (X i)))
  map_mul' u v := by
    ext i j
    change φ (coeff (Finsupp.single j 1) (L (u*v) (X i))) =
      ∑ k, φ (coeff (Finsupp.single k 1) (L u (X i))) * φ (coeff (Finsupp.single j 1) (L v (X k)))
    rw [mul_comm u v,map_mul,AlgHom.mul_apply,coeff_linear_pullback _ (hL.center (hY := hY) (p := p) (w := w) v)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ map_mul φ _ _

omit [NumberField E] [Fact p.Prime] in
/-- The completed tangent action commutes integrally with every global Lie
matrix, before specialization or choice of eigenbasis. -/
theorem IsTameChartAction.commute_global_jacobian [IsAdicComplete (Ideal.span {(p : D)}) D]
    {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L)
    {m : 𝓞 E → Matrix ι ι R} (chart : IsLieChart A (𝟙 _) U z m) (a : 𝓞 E) (u : F) :
    Commute ((m a).map (algebraMap R D)) (hL.jacobianAction (hY := hY) (p := p) (w := w) (RingHom.id D) u) := by
  ext i j
  have eq := congrArg (fun t : P →ₐ[D] P ↦ t (X i)) (hL.1 u a).eq
  change L u (formalOrderPullback hY D a (X i)) = formalOrderPullback hY D a (L u (X i)) at eq
  have out := congrArg (coeff (Finsupp.single j 1)) eq
  rw [coeff_linear_pullback _ (hL.center (hY := hY) (p := p) (w := w) u),
    coeff_linear_pullback _ (formalOrderPullback_center hY D a)] at out
  change (∑ l, algebraMap R D (m a i l) * coeff (Finsupp.single j 1) (L u (X l))) =
    ∑ l, coeff (Finsupp.single l 1) (L u (X i)) * algebraMap R D (m a l j)
  simpa only [formalOrderPullback_X,coeff_map,coeff_scalar_parameter chart hY] using out

omit [NumberField E] [Fact p.Prime] in
/-- On all series the completed action is substitution by its coordinate
series, so its monoid and commutation laws hold as substitution identities. -/
theorem IsTameChartAction.substitution [IsAdicComplete (Ideal.span {(p : D)}) D]
    {L : F →ₙ* (P →ₐ[D] P)} (hL : IsTameChartAction hY p w L) (u : F) (G : P) :
    L u G = G.subst (fun i ↦ L u (X i)) := by
  let I : Ideal D := Ideal.span {(p : D)}
  let J := jetIdeal (ι := ι) I
  let s := hasSubst_of_constantCoeff_zero (hL.center (hY := hY) (p := p) (w := w) u)
  apply jet_ext p
  intro n
  let π := Ideal.Quotient.mkₐ D (J n)
  let N := (J 1).map π.toRingHom
  have nil : IsNilpotent N := by
    refine ⟨n,?_⟩
    change ((J 1).map (Ideal.Quotient.mk (J n))) ^ n = ⊥
    rw [← Ideal.map_pow,← le_bot_iff,← Ideal.map_quotient_self (J n)]
    exact Ideal.map_mono (jetIdeal_pow_le _ n)
  have eq := algHom_ext_of_nilpotent_variables (π.comp (L u)) (π.comp (substAlgHom (R := D) s)) N nil
    (fun i ↦ Ideal.mem_map_of_mem π.toRingHom (jetIdeal_one_mem _ ((hL.center (hY := hY) (p := p) (w := w) u i).symm ▸ zero_mem _)))
    (fun i ↦ congrArg π (substAlgHom_X s i).symm)
  exact (DFunLike.congr_fun eq G).trans (congrArg π (substAlgHom_apply s G))

end Tame
/-- A unit gives a finite-order action on its prime factor. Its power
q−1 is the local projector and the q-th iterate is the original map. -/
theorem tame_action_powers {F B : Type} [Field F] [Fintype F] [Monoid B]
    (L : F →ₙ* B) (u : Fˣ) :
    L (u : F) ^ (Fintype.card F - 1) = L 1 ∧ L (u : F) ^ Fintype.card F = L u := by
  have positive : 0 < Fintype.card F - 1 := Fintype.card_units (α := F) ▸ Fintype.card_pos
  exact ⟨(pow_apply_of_pos L _ _ positive).trans (congrArg L (FiniteField.pow_card_sub_one_eq_one _ u.ne_zero)),
    (pow_apply_of_pos L _ _ Fintype.card_pos).trans (congrArg L (FiniteField.pow_card _))⟩

section Projection

variable {D P F : Type} [CommRing D] [CommRing P] [Algebra D P] [Field F] [Fintype F]
    (L : F →ₙ* (P →ₐ[D] P)) (χ : MulChar F D)

/-- The integral tame character projector, with the complementary prime
factor removed before averaging. The subtraction applies also to the
trivial character when the residue field has two elements. -/
def tameProjection (G : P) : P :=
  (Fintype.card Fˣ : D)⁻¹ʳ • ∑ u : Fˣ, χ⁻¹ u • L u (G - L 0 G)

theorem tameProjection_eigen (G : P) (v : Fˣ) :
    L v (tameProjection L χ G) = χ v • tameProjection L χ G := by
  rw [tameProjection,map_smul,map_sum,smul_comm (χ v)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ ?_
  rw [Equiv.coe_mulLeft,Units.val_mul,map_mul L,AlgHom.mul_apply,map_smul,smul_smul,
    map_mul χ⁻¹,← mul_assoc,mul_comm (χ v),_root_.Raynaud.inv_mul_apply,one_mul]

theorem tameProjection_complement (G : P) : L 0 (tameProjection L χ G) = 0 := by
  have h (u : F) : L 0 (L u (G - L 0 G)) = 0 := by
    rw [← AlgHom.mul_apply,← map_mul,zero_mul,map_sub,← AlgHom.mul_apply,← map_mul,zero_mul,sub_self]
  simp only [tameProjection,map_smul,map_sum,h,smul_zero,Finset.sum_const_zero]

/-- At a kernel reading the projector preserves the specified fundamental
coordinate, including its scale. -/
theorem evaluate_tameProjection_smul {C : Type} [CommRing C] [Algebra D C]
    (unit : IsUnit (Fintype.card Fˣ : D)) (G : P)
    (e : P →ₐ[D] C) (x : C) (zero : e (L 0 G) = 0)
    (read : ∀ u : Fˣ, e (L u G) = χ u • x) : e (tameProjection L χ G) = x := by
  have term (u : Fˣ) : e (χ⁻¹ u • L u (G - L 0 G)) = x := by
    rw [map_smul,map_sub,map_sub,← AlgHom.mul_apply,← map_mul,mul_zero,zero,sub_zero,
      read,smul_smul,_root_.Raynaud.inv_mul_apply,one_smul]
  rw [tameProjection,map_smul,map_sum,Finset.sum_congr rfl (fun u _ ↦ term u),
    Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul D,smul_smul,
    Ring.inverse_mul_cancel _ unit,one_smul]

theorem evaluate_tameProjection (unit : IsUnit (Fintype.card Fˣ : D)) (G : P)
    (e : P →ₐ[D] D) (x : D) (zero : e (L 0 G) = 0)
    (read : ∀ u : Fˣ, e (L u G) = χ u * x) : e (tameProjection L χ G) = x :=
  evaluate_tameProjection_smul L χ unit G e x zero read

end Projection

end New.Raynaud
