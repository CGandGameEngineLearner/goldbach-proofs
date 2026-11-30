import New.Derivatives.Vacuum.MarkedDivisionTaylorArc
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! # An additive formal ray is determined by its tangent in characteristic zero

On the kernel of the degree-`n` truncation the parameter substitution `X ↦ 2X`
acts by `2 ^ n`. Group doubling acts by two on the same square-zero tangent
space. Their equality therefore detects every degree other than the first.
-/

noncomputable section
open New NumberField CategoryTheory AlgebraicGeometry CommRingCat PowerSeries
open scoped Classical

namespace ERH.VacuumDescent.FormalRay

private abbrev R := PowerSeries ℂ
private abbrev I : Ideal R := Ideal.span {PowerSeries.X}
/-- The parameter ring modulo the first omitted power of the variable. -/
abbrev Trunc (n : ℕ) := PowerSeries ℂ ⧸ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries ℂ)) ^ n
/-- Restriction to the infinitesimal neighbourhood of order less than `n`. -/
abbrev trunc (n : ℕ) : PowerSeries ℂ →+* Trunc n := Ideal.Quotient.mk _
private abbrev step (n : ℕ) : Trunc (n+1) →+* Trunc n := Ideal.Quotient.factorPowSucc I n

/-- A truncated parameter series vanishes exactly when its retained coefficients vanish. -/
theorem mk_zero {n : ℕ} {a : R} : trunc n a = 0 ↔ ∀ j < n, coeff j a = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]

private theorem squareZero (n : ℕ) (hn : 1 ≤ n) : IsSqZeroExt (ofHom (step n)) where
  coe_surjective := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ n))
  mul_eq_zero := by
    intro a b ha hb
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha' : a ∈ I ^ n := Ideal.Quotient.eq_zero_iff_mem.mp ha
    have hb' : b ∈ I ^ n := Ideal.Quotient.eq_zero_iff_mem.mp hb
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (show n + 1 ≤ n + n by omega)
      (by rw [pow_add]; exact Ideal.mul_mem_mul ha' hb')

private def scale (n : ℕ) : Trunc n →+* Trunc n :=
  Ideal.Quotient.lift _ ((trunc n).comp (PowerSeries.rescale 2)) fun a ha ↦ by
    apply mk_zero.mpr
    intro j hj
    rw [PowerSeries.coeff_rescale, (mk_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr ha)) j hj, mul_zero]

private theorem scale_top {n : ℕ} {x : Trunc (n+1)} (hx : step n x = 0) :
    scale (n+1) x = (2 : Trunc (n+1)) ^ n * x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have low := mk_zero.mp (show trunc n a = 0 from hx)
  change trunc (n+1) (PowerSeries.rescale 2 a) = _ * trunc (n+1) a
  have c : (2 : Trunc (n+1)) ^ n = trunc (n+1) (C ((2 : ℂ) ^ n)) := by simp [map_ofNat]
  rw [c, ← map_mul, ← sub_eq_zero, ← map_sub, mk_zero]
  intro j hj
  rw [map_sub, coeff_rescale, coeff_C_mul]
  rcases lt_or_eq_of_le (show j ≤ n by omega) with h | rfl
  · rw [low j h]; ring
  · ring

private theorem scale_fixed {n : ℕ} (hn : 2 ≤ n) {x : Trunc (n+1)} (hx : step n x = 0)
    (hd : scale (n+1) x = x + x) : x = 0 := by
  have eqn : ((2 : Trunc (n+1)) ^ n - 2) * x = 0 := by
    rw [sub_mul, ← scale_top hx, hd, two_mul, sub_self]
  have ne : (2 : ℂ) ^ n - 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    simpa only [pow_one] using (show (2 : ℂ) ^ n ≠ 2 ^ 1 by
      exact_mod_cast (Nat.pow_right_injective (by decide : 1 < 2)).ne (show n ≠ 1 by omega))
  have unit := ne.isUnit.map ((trunc (n+1)).comp (PowerSeries.C (R := ℂ)))
  apply unit.mul_right_eq_zero.mp
  simpa only [RingHom.comp_apply, map_sub, map_pow, map_ofNat] using eqn


variable {S : Scheme.{0}} (s : Spec (of ℂ) ⟶ S)

private abbrev rayBase := specMap (PowerSeries.C (R := ℂ)) ≫ s
private abbrev finiteBase (n : ℕ) := specMap (trunc n) ≫ rayBase s
private abbrev restrictPoint (n : ℕ) : Over.mk (finiteBase s n) ⟶ Over.mk (rayBase s) :=
  Over.homMk (specMap (trunc n)) rfl

private theorem rescale_const (x : ℂ) : PowerSeries.rescale 2 (C x) = C x := by
  ext n
  cases n <;> simp [PowerSeries.coeff_rescale]

private theorem scale_base (n : ℕ) :
    specMap (scale n) ≫ finiteBase s n = finiteBase s n := by
  unfold finiteBase rayBase
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  change trunc n (PowerSeries.rescale 2 (C x)) = trunc n (C x)
  rw [rescale_const]

private theorem rescale_base : specMap (PowerSeries.rescale (2 : ℂ)) ≫ rayBase s = rayBase s := by
  unfold rayBase
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x n
  exact congrArg (coeff n) (rescale_const x)

/-- For a smooth commutative group over a complex base point, doubling determines
all finite restrictions of a formal ray with trivial tangent. -/
private theorem restrict_eq_zero {G : Over S} [New.IsAbelianScheme G] {g : ℕ}
    (hd : SmoothOfRelativeDimension g G.hom) (y : Over.mk (rayBase s) ⟶ G)
    (ht : restrictPoint s 2 ≫ y = 0)
    (hD : (Over.homMk (specMap (PowerSeries.rescale (2 : ℂ))) (rescale_base s) :
      Over.mk (rayBase s) ⟶ Over.mk (rayBase s)) ≫ y = y + y) :
    ∀ n, restrictPoint s (n+2) ≫ y = 0 := by
  obtain ⟨U,z,m,chart⟩ := exists_isLieChart (O := ℤ) hd s
  intro n
  induction n with
  | zero => exact ht
  | succ n ih =>
    let N := n + 2
    let base := finiteBase s (N+1)
    let v : Over.mk base ⟶ G := restrictPoint s (N+1) ≫ y
    let ψ := ofHom (step N)
    let ρ := ofHom (scale (N+1))
    let : IsSqZeroExt ψ := squareZero N (by dsimp [N]; omega)
    have hv : IsInfinitesimal ψ v := by
      apply Over.OverMorphism.ext
      have hred := congrArg CommaMorphism.left ih
      change specMap (step N) ≫ specMap (trunc (N+1)) ≫ y.left = _
      have e : specMap (step N) ≫ specMap (trunc (N+1)) = specMap (trunc N) := by
        rw [← Spec.map_comp]
        rfl
      rw [← Category.assoc, e]
      change specMap (trunc N) ≫ y.left = (specMap (step N) ≫ base) ≫ _
      change specMap (trunc N) ≫ y.left = finiteBase s N ≫ _ at hred
      simpa only [base, finiteBase, ← Category.assoc, e] using hred
    have maps : Spec.map (ofHom ((trunc (N+1)).comp C)) ≫ s = base := by
      simp [base, finiteBase, rayBase, specMap]
    have hlie := chart maps
    have hid : Spec.map (𝟙 (of (Trunc (N+1)))) ≫ base = base := by simp
    have h0 := hlie.zero_landsIn hid
    let D : Over.mk base ⟶ Over.mk base := Over.homMk (Spec.map ρ) (scale_base s (N+1))
    have hcomp : D ≫ v = v + v := by
      rw [show v + v = restrictPoint s (N+1) ≫ (y + y) from (AddMonObj.comp_add ..).symm, ← hD]
      apply Over.OverMorphism.ext
      change specMap (scale (N+1)) ≫ specMap (trunc (N+1)) ≫ y.left =
        specMap (trunc (N+1)) ≫ specMap (PowerSeries.rescale (2 : ℂ)) ≫ y.left
      rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
      rfl
    have hα := IsEtaleChart.tangentCoords_comp (z := z) h0 hv D rfl
    rw [hcomp, hlie.tangentCoords_add hid hv hv] at hα
    exact hlie.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h0 hv (funext fun i ↦
      scale_fixed (n := N) (by dsimp [N]; omega) (IsEtaleChart.map_tangentCoords_eq_zero h0 hv i)
        (congrFun hα.symm i))

/-- Formal scheme points in a common affine chart are determined by their
restrictions to the truncated parameter rings of arbitrarily large order. -/
private theorem eq_of_trunc {Y : Scheme.{0}} {a b : Spec (of R) ⟶ Y}
    {U : Y.Opens} (hU : IsAffineOpen U) (ha : LandsIn a U) (hb : LandsIn b U)
    (h : ∀ n, specMap (trunc (n+2)) ≫ a = specMap (trunc (n+2)) ≫ b) : a = b := by
  apply PointFn.point_eq_of_ofSection_eq hU ha hb
  intro f
  ext n
  have hn := congrArg (PointFn.ofSection f _) (h n)
  rw [PointFn.isRegularOn_ofSection f (ofHom (trunc (n+2))) a ha,
    PointFn.isRegularOn_ofSection f (ofHom (trunc (n+2))) b hb] at hn
  change trunc (n+2) (PointFn.ofSection f _ a) = trunc (n+2) (PointFn.ofSection f _ b) at hn
  have hz := mk_zero.mp ((map_sub (trunc (n+2)) _ _).trans (sub_eq_zero.mpr hn)) n (by omega)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

/-- Equality on the tangent neighbourhood suffices for two formal one-parameter
subgroups through the origin. It suffices that they intertwine doubling. -/
theorem eq_of_tangent {G : Over S} [New.IsAbelianScheme G] {g : ℕ}
    (hd : SmoothOfRelativeDimension g G.hom) (a b : Over.mk (rayBase s) ⟶ G)
    (ha : specMap (PowerSeries.rescale (2 : ℂ)) ≫ a.left = (a + a).left)
    (hb : specMap (PowerSeries.rescale (2 : ℂ)) ≫ b.left = (b + b).left)
    {U : G.left.Opens} (hU : IsAffineOpen U) (haU : LandsIn a.left U) (hbU : LandsIn b.left U)
    (ht : specMap (trunc 2) ≫ a.left = specMap (trunc 2) ≫ b.left) : a = b := by
  let D : Over.mk (rayBase s) ⟶ Over.mk (rayBase s) :=
    Over.homMk (specMap (PowerSeries.rescale (2 : ℂ))) (rescale_base s)
  have h₁ : D ≫ a = a + a := Over.OverMorphism.ext ha
  have h₂ : D ≫ b = b + b := Over.OverMorphism.ext hb
  have h₀ : restrictPoint s 2 ≫ a = restrictPoint s 2 ≫ b := Over.OverMorphism.ext ht
  have h := restrict_eq_zero s hd (a-b) (by rw [AddGrpObj.comp_sub, h₀, sub_self]) (by
    change D ≫ (a-b) = _
    rw [AddGrpObj.comp_sub, h₁, h₂]; abel)
  apply Over.OverMorphism.ext
  apply eq_of_trunc hU haU hbU
  intro n
  have hh := h n
  rw [AddGrpObj.comp_sub, sub_eq_zero] at hh
  exact congrArg CommaMorphism.left hh

end ERH.VacuumDescent.FormalRay

namespace ERH.VacuumDescent

/-- Substitution of a scalar multiple of the parameter on the analytic germ
corresponds to the power series rescaling on the formal point. -/
theorem IsTaylorArc.rescale {Y : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)} {t}
    (ht : IsTaylorArc γ t) (a : ℂ) :
    IsTaylorArc (fun z ↦ γ (a * z)) (specMap (PowerSeries.rescale a) ≫ t) := by
  intro U f hf hU
  obtain ⟨h,he⟩ := ht U f hf (by simpa using hU)
  refine ⟨h.comp _, ?_⟩
  have nat := hf (ofHom (PowerSeries.rescale a)) t h
  change f _ (specMap (PowerSeries.rescale a) ≫ t) = PowerSeries.rescale a (f _ t) at nat
  rw [nat, he]
  exact (taylorAtZero_comp_mul a (fun z ↦ f _ (γ z))).symm

private theorem constant_taylorArc {Y : Scheme.{0}} (p : Spec (of ℂ) ⟶ Y) :
    IsTaylorArc (fun _ ↦ p) (specMap (PowerSeries.C (R := ℂ)) ≫ p) := by
  intro U f hf hp
  refine ⟨hp.comp _, ?_⟩
  have nat := hf (ofHom (PowerSeries.C (R := ℂ))) p hp
  change f _ (specMap PowerSeries.C ≫ p) = PowerSeries.C (f _ p) at nat
  rw [nat, taylorAtZero_const]

namespace CubicalFibreModel

variable {K E : Type} [Field K] [NumberField K] [Field E] [CMType E] [WeilData E]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
local notation "V" => InfinitePlace E × Unit → ℂ

omit [NumberField K] in
/-- An analytic ray of the signed chart lies over the constant base ray. -/
theorem SignedCharts.ray_base (C : SignedCharts ι M E)
    {w : ℂ → V} {t} (ht : IsTaylorArc (fun z ↦ C.point (w z)) t) :
    t ≫ M.group.hom = specMap PowerSeries.C ≫ complexBase ι := by
  have h := ht.comp M.group.hom
  have he : (fun z ↦ C.point (w z) ≫ M.group.hom) = fun _ ↦ complexBase ι :=
    funext fun z ↦ (C.expMap (w z)).w
  exact (he ▸ h).unique (constant_taylorArc _)

omit [NumberField K] in
private theorem SignedCharts.ray_double (C : SignedCharts ι M E)
    {w : ℂ → V} (h₂ : ∀ z, w (2*z) = 2 • w z) {t}
    (ht : IsTaylorArc (fun z ↦ C.point (w z)) t) :
    specMap (PowerSeries.rescale (2 : ℂ)) ≫ t = t ≫ M.multiple 2 := by
  have h := ht.rescale 2
  have he : (fun z ↦ C.point (w (2*z))) = fun z ↦ C.point (w z) ≫ M.multiple 2 := by
    funext z
    rw [C.point_multiple, h₂]
  exact (he ▸ h).unique (ht.comp _)

/-- After a complex embedding, equality of the origin rays on the dual numbers
determines their equality in every order. Both rays come from the actual
additive uniformizations. -/
theorem SignedCharts.map_originTaylorArc_of_tangent
    {E' : Type} [Field E'] [CMType E'] [WeilData E']
    (C : SignedCharts ι M E) (τ : ℂ →+* ℂ) (D : SignedCharts (τ.comp ι) M E')
    {w : ℂ → V} {v : ℂ → (InfinitePlace E' × Unit → ℂ)}
    (hw : ∀ z, w (2*z) = 2 • w z) (hv : ∀ z, v (2*z) = 2 • v z)
    (hw0 : w 0 = 0) (hv0 : v 0 = 0)
    {t u} (ht : IsTaylorArc (fun z ↦ C.point (w z)) t)
    (hu : IsTaylorArc (fun z ↦ D.point (v z)) u)
    (tangent : specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map τ) ≫ t =
      specMap (FormalRay.trunc 2) ≫ u) :
    specMap (PowerSeries.map τ) ≫ t = u := by
  let F := specMap (PowerSeries.map τ)
  let s := complexBase (τ.comp ι)
  let s₀ := complexBase ι
  let π := specMap (PowerSeries.C (R := ℂ))
  let scale := specMap (PowerSeries.rescale (2 : ℂ))
  have hbase : specMap τ ≫ s₀ = s := (Spec.map_comp _ _).symm
  have hc : F ≫ π = π ≫ specMap τ := by
    rw [show F ≫ π = _ from (Spec.map_comp _ _).symm, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x n
    exact congrArg (coeff n) (PowerSeries.map_C τ x)
  have hd : scale ≫ F = F ≫ scale := by
    rw [show scale ≫ F = _ from (Spec.map_comp _ _).symm, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext q n
    simp only [CommRingCat.hom_comp, hom_ofHom, RingHom.comp_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, map_mul, map_pow, map_ofNat]
  have ha : (F ≫ t) ≫ M.group.hom = π ≫ s := by
    rw [Category.assoc, C.ray_base ht]
    change F ≫ π ≫ s₀ = _
    rw [← Category.assoc, hc, Category.assoc, hbase]
  let a : Over.mk (π ≫ s) ⟶ M.group := Over.homMk (F ≫ t) ha
  let b : Over.mk (π ≫ s) ⟶ M.group := Over.homMk u (D.ray_base hu)
  have double (p : Over.mk (π ≫ s) ⟶ M.group) : p.left ≫ M.multiple 2 = (p+p).left := by
    change (p ≫ (2 • 𝟙 M.group)).left = _
    rw [AddMonObj.comp_nsmul, Category.comp_id, two_nsmul]
  have hda : scale ≫ a.left = (a+a).left := by
    change scale ≫ F ≫ t = _
    rw [← Category.assoc, hd, Category.assoc, C.ray_double hw ht, ← Category.assoc]
    exact double a
  have hdb : scale ≫ b.left = (b+b).left := (D.ray_double hv hu).trans (double b)
  obtain ⟨U,hU,hc₀⟩ := exists_isAffineOpen_landsIn (C.point 0)
  have hsrc : LandsIn (C.point (w 0)) U := by simpa only [hw0] using hc₀
  have haU := (ht U _ (PointFn.isRegularOn_ofSection 0) hsrc).1.comp F
  have centre : specMap τ ≫ C.point 0 = D.point 0 := by
    have hpz {F : Type} [Field F] [CMType F] [WeilData F] {η : K →+* ℂ}
        (X : SignedCharts η M F) : X.point 0 = complexBase η ≫ M.origin := by
      let q : Over.mk (complexBase η) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase η)
      have h : q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := by simp
      change (X.expMap 0).left = (q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [hpz C, hpz D, ← Category.assoc, hbase]
  have hdst : LandsIn (D.point (v 0)) U := by rw [hv0, ← centre]; exact hc₀.comp _
  have hbU := (hu U _ (PointFn.isRegularOn_ofSection 0) hdst).1
  obtain ⟨g,hg⟩ := IsAbelianScheme.exists_relativeDimension_numberRing M.group
  exact congrArg CommaMorphism.left (FormalRay.eq_of_tangent s hg a b hda hdb hU haU hbU tangent)

end CubicalFibreModel
end ERH.VacuumDescent
