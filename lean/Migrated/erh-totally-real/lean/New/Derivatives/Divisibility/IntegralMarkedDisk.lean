import New.Derivatives.Divisibility.AuxPrimeCubicalPowers

/-! # Integral formal disks and cubical factors of the physical section -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.stdLattice

namespace ERH.VacuumDescent.CubicalFibreModel

open Filter Topology MvPowerSeries

variable {X : Type} [Fintype X]

/-- All one-variable Taylor restrictions of a multivariate germ. -/
def ReadsTaylor (B : MvPowerSeries X ℂ) (f : (X → ℂ) → ℂ) : Prop :=
  ∀ v : X → ℂ, AnalyticAt ℂ (fun z : ℂ ↦ f (z • v)) 0 ∧
    rename (fun _ : X ↦ ()) (rescale v B) = taylorAtZero (fun z : ℂ ↦ f (z • v))

theorem ReadsTaylor.mul {B D : MvPowerSeries X ℂ} {f g : (X → ℂ) → ℂ}
    (hf : ReadsTaylor B f) (hg : ReadsTaylor D g) : ReadsTaylor (B * D) (f * g) := by
  intro v
  exact ⟨(hf v).1.mul (hg v).1, by simp only [map_mul, (hf v).2, (hg v).2, Pi.mul_apply,
    taylorAtZero_mul (hf v).1 (hg v).1]⟩

theorem ReadsTaylor.pow {B : MvPowerSeries X ℂ} {f : (X → ℂ) → ℂ}
    (hf : ReadsTaylor B f) (m : ℕ) : ReadsTaylor (B ^ m) (f ^ m) := by
  intro v
  exact ⟨(hf v).1.pow m, by simp only [map_pow, (hf v).2, Pi.pow_apply, taylorAtZero_pow (hf v).1]⟩

theorem readsTaylor_C (c : ℂ) : ReadsTaylor (C c : MvPowerSeries X ℂ) (fun _ ↦ c) := by
  intro v
  exact ⟨analyticAt_const, by rw [rescale_eq_subst, subst_C c, rename_C, taylorAtZero_const]; rfl⟩

theorem ReadsTaylor.eq_of_germ {B D : MvPowerSeries X ℂ} {f g : (X → ℂ) → ℂ}
    (hf : ReadsTaylor B f) (hg : ReadsTaylor D g) (h : f =ᶠ[𝓝 0] g) : B = D := by
  refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
  rw [(hf v).2, (hg v).2]
  have H : (fun z : ℂ ↦ f (z • v)) =ᶠ[𝓝 0] (fun z : ℂ ↦ g (z • v)) :=
    h.comp_tendsto (tendsto_id.zero_smul_const v)
  ext j
  rw [coeff_taylorAtZero, coeff_taylorAtZero, H.iteratedDeriv_eq]

/-- A formal point over the valuation ring whose regular functions have the
specified Taylor readings. Its definition does not refer to a theta section or frame. -/
structure IntegralMarkedDisk {Y : Scheme.{0}} (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)) where
  point : Spec (CommRingCat.of (MvPowerSeries X (embValRing (p := p)))) ⟶ Y
  center : specMap (embValRing.subtype.comp (constantCoeff (σ := X))) ≫ point = e 0
  reads : ∀ {V : Y.Opens} (f : PointFn Y), f.IsRegularOn V → LandsIn point V →
    ReadsTaylor ((f _ point).map embValRing.subtype) (fun z ↦ f _ (e z))

variable {Y Z : Scheme.{0}} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)}

def IntegralMarkedDisk.map (D : IntegralMarkedDisk p e) (g : Y ⟶ Z) :
    IntegralMarkedDisk p (fun z ↦ e z ≫ g) where
  point := D.point ≫ g
  center := by rw [← Category.assoc, D.center]
  reads f hf hV := D.reads (f.pull g) (hf.pull g) (landsIn_preimage.mpr hV)

theorem IntegralMarkedDisk.lands_center (D : IntegralMarkedDisk p e) {V : Y.Opens}
    (h : LandsIn D.point V) : LandsIn (e 0) V := D.center ▸ h.comp _


/-- A cubical frame reads as a unit on a disk landing in its source and target charts. -/
theorem IntegralMarkedDisk.frame {B : Scheme.{0}} {M : CubicalFibreModel B}
    {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ M.X)}
    (D : IntegralMarkedDisk p e) (m : ℕ) (i k : M.chart)
    (hi : LandsIn D.point (M.line.opens i)) (hk : LandsIn (D.point ≫ M.multiple m) (M.line.opens k)) :
    ∃ U : (MvPowerSeries X (embValRing (p := p)))ˣ, ReadsTaylor ((U : MvPowerSeries X _).map embValRing.subtype)
      (fun z ↦ M.frame m (fun _ ↦ i, k) _ (e z)) := by
  let ik : (Fin (m ^ 2) → M.chart) × M.chart := (fun _ ↦ i, k)
  have h : LandsIn D.point (((M.line.pow (m ^ 2)).mul (M.line.pull (M.multiple m)).inv).opens ik) := by
    change LandsIn D.point ((⨅ _ : Fin (m ^ 2), M.line.opens i) ⊓ (M.multiple m) ⁻¹ᵁ M.line.opens k)
    exact landsIn_inf.mpr ⟨(landsIn_iInf D.point).2 fun _ ↦ hi, landsIn_preimage.mpr hk⟩
  refine ⟨((M.cubical m).2 ik _ D.point h).unit, ?_⟩
  exact D.reads (M.frame m ik) ((M.cubical m).1.1 ik) h

end ERH.VacuumDescent.CubicalFibreModel
