import New.Derivatives.Divisibility.IntegralMarkedDisk

/-! # Translated multiples of one integral marked disk -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E X : Type} [Field K] [Field E] [CMType E] [WeilData E] [Fintype X]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M E) {p : ℕ} [Fact p.Prime] [PadicPlace p]

local notation "V₁" => InfinitePlace E × Unit → ℂ

/-- The integral base change, regarded over the original coefficient ring. -/
abbrev integralChartSpace (σ : K →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] : Over (Spec (CommRingCat.of (𝓞 K))) :=
  Over.mk (pullback.snd M.group.hom (integralBase σ p) ≫ integralBase σ p)

/-- The tautological point of the integral base change. -/
def chartProjection : integralChartSpace σ M p ⟶ M.group :=
  Over.homMk (pullback.fst _ _) pullback.condition

/-- Uniformisation into the integral base change, along the given complex embedding. -/
def SignedCharts.integralChartPoint (z : V₁) : Over.mk (complexBase σ) ⟶ integralChartSpace σ M p := by
  have hb : specMap embValRing.subtype ≫ integralBase σ p = complexBase σ := (Spec.map_comp _ _).symm
  exact Over.homMk (pullback.lift (C.point z) (specMap embValRing.subtype)
    (by rw [(C.expMap z).w]; exact hb.symm)) (by
      change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ integralBase σ p = complexBase σ
      rw [pullback.lift_snd_assoc]
      exact hb)

/-- Functoriality along a morphism with a named analytic reading. -/
def IntegralMarkedDisk.mapOfEq {Y Z : Scheme.{0}} {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)}
    (D : IntegralMarkedDisk p e) (g : Y ⟶ Z) {f : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Z)}
    (h : ∀ z, e z ≫ g = f z) : IntegralMarkedDisk p f where
  point := D.point ≫ g
  center := (D.map g).center.trans (h 0)
  reads t ht hV := by
    rw [← funext h]
    exact (D.map g).reads t ht hV

/-- The origin disk projected to the integral abelian scheme. -/
def SignedCharts.originDisk (x : (X → ℂ) → V₁)
    (D : IntegralMarkedDisk p (fun z ↦ (C.integralChartPoint (p := p) (x z)).left)) :
    IntegralMarkedDisk p (fun z ↦ C.point (x z)) :=
  D.mapOfEq (chartProjection (σ := σ) (M := M) (p := p)).left
    (fun _ ↦ pullback.lift_fst _ _ _)

/-- Every torsion-translated multiple comes from the origin disk. Translation by the
integral division point is defined on the whole integral base change. Multiplying
again kills that point, giving the same integral disk as multiplication by the square. -/
theorem SignedCharts.translated_disk {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (x : (X → ℂ) → V₁)
    (D : IntegralMarkedDisk p (fun z ↦ (C.integralChartPoint (p := p) (x z)).left))
    (m : ℕ) (γ : Unit → E) (hl : (m : E) • γ ∈ idealLattice E Unit) :
    ∃ T : IntegralMarkedDisk p (fun z ↦ C.point (m • x z + realImage γ)),
      T.point ≫ M.multiple m = (D.point ≫ (chartProjection (σ := σ) (M := M) (p := p)).left) ≫ M.multiple (m ^ 2) := by
  obtain ⟨t, ht, hm⟩ := (C.torsionCharts hS).exists_integral_point hl p
  have hbase : t ≫ M.group.hom = integralBase σ p := by
    calc
      _ = t ≫ M.multiple m ≫ M.group.hom := by rw [(m • 𝟙 M.group).w]
      _ = _ := by
        rw [← Category.assoc, hm, Category.assoc, (0 : Over.mk (𝟙 _) ⟶ M.group).w]
        exact Category.comp_id _
  let Q : Over.mk (integralBase σ p) ⟶ M.group := Over.homMk t hbase
  let π : integralChartSpace σ M p ⟶ Over.mk (integralBase σ p) := Over.homMk (pullback.snd _ _) rfl
  let u : integralChartSpace σ M p ⟶ M.group := chartProjection
  let g := m • u + π ≫ Q
  let j : Over.mk (complexBase σ) ⟶ Over.mk (integralBase σ p) :=
    Over.homMk (specMap embValRing.subtype) (Spec.map_comp _ _).symm
  have he (v : V₁) : C.integralChartPoint (p := p) v ≫ u = C.expMap v :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hj (v : V₁) : C.integralChartPoint (p := p) v ≫ π = j :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have ht' : j ≫ Q = C.expMap (realImage γ) := Over.OverMorphism.ext ht
  have hg (z : X → ℂ) : (C.integralChartPoint (p := p) (x z)).left ≫ g.left =
      C.point (m • x z + realImage γ) := by
    change (C.integralChartPoint (p := p) (x z) ≫ g).left = _
    simp only [g, comp_add, comp_nsmul, ← Category.assoc, he, hj, ht', SignedCharts.point, map_add, map_nsmul]
  refine ⟨D.mapOfEq g.left hg, ?_⟩
  have hq : m • Q = 0 := by
    have H : Q ≫ (m • 𝟙 M.group) = 0 := Over.OverMorphism.ext hm
    simpa only [comp_nsmul, Category.comp_id] using H
  have hmap : g ≫ (m • 𝟙 M.group) = u ≫ (m ^ 2 • 𝟙 M.group) := by
    have ht0 : m • (π ≫ Q) = 0 := by rw [← comp_nsmul, hq, AddMonObj.comp_zero]
    simp only [comp_nsmul, Category.comp_id, g, nsmul_add, ht0, add_zero, sq, mul_smul]
  change (D.point ≫ g.left) ≫ (m • 𝟙 M.group).left = (D.point ≫ u.left) ≫ (m ^ 2 • 𝟙 M.group).left
  rw [Category.assoc, Category.assoc, ← Over.comp_left, hmap]
  rfl

end ERH.VacuumDescent.CubicalFibreModel
