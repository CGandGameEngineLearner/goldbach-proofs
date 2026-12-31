
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.QuotientIntegration
import Mathlib.Tactic.Ring

/-! Rankin–Selberg at a fixed spectral parameter in the domain of absolute convergence.
X, B, Y and Z are measured fundamental domains modulo the adelic center and respectively
Γ, B(F), N(F), N(A). Torus coordinates allow rational unipotent and central changes of representative.
C indexes B(F) ∖ Γ. Only changes of variables, never integrals of forms, enter the atlas. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open MeasureTheory

variable {F Q G : Type*} [Field F] [AddCommGroup Q] [TopologicalSpace Q]
  [MeasurableSpace Q] [Group G] {μ : Measure Q} {A : Frame F Q G μ}
  {X B Y Z C : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace C] [MeasurableSpace Fˣ]
  {dx : Measure X} {db : Measure B} {dy : Measure Y} {dz : Measure Z}

structure Atlas (A : Frame F Q G μ) (C : Type*) [MeasurableSpace C]
    (dx : Measure X) (db : Measure B) (dy : Measure Y) (dz : Measure Z) where
  base : X → G
  borel : B → G
  mirabolic : Y → G
  finalRep : Z → G
  upperRat : Subgroup G
  rational : upperRat ≤ A.rat
  diag : ∀ a, A.t a ∈ upperRat
  gamma : C → G
  mem : ∀ c, gamma c ∈ A.rat
  distinct : ∀ c d, gamma c * (gamma d)⁻¹ ∈ upperRat → c = d
  cover : ∀ γ ∈ A.rat, ∃ c, γ * (gamma c)⁻¹ ∈ upperRat
  cosets : Chart dx (Measure.count : Measure C) db
  torus : Chart db (Measure.count : Measure Fˣ) dy
  fiber : Chart dz μ dy
  coset_rep : ∀ x c, ∃ z : Subgroup.center G, ∃ b ∈ upperRat,
    borel (cosets.coords (x, c)) = z.val * (b * (gamma c * base x))
  torus_rep : ∀ b a, ∃ z : Subgroup.center G, ∃ u ∈ upperRat, (∀ x, A.n x * u = u * A.n x) ∧
    mirabolic (torus.coords (b, a)) = z.val * (u * (A.t a * borel b))
  fiber_rep : ∀ r x, mirabolic (fiber.coords (r, x)) = A.n x * finalRep r

variable (D : Atlas A C dx db dy dz) (φ₁ φ₂ f : G → ℂ)

structure SectionData : Prop where
  upper_inv : ∀ b ∈ D.upperRat, ∀ g, f (b * g) = f g
  unip_inv : ∀ x g, f (A.n x * g) = f g
  central : ∃ ω₁ ω₂ : Subgroup.center G →* ℂˣ, ∀ (z : Subgroup.center G) (g : G),
    φ₁ (z.val * g) = (ω₁ z).val * φ₁ g ∧ φ₂ (z.val * g) = (ω₂ z).val * φ₂ g ∧
    f (z.val * g) = ((ω₁ z * ω₂ z)⁻¹).val * f g

def eisenstein (g : G) : ℂ := ∑' c, f (D.gamma c * g)

def paired (g : G) : ℂ := φ₁ g * φ₂ g * f g

def projected (A : Frame F Q G μ) (g : G) : ℂ := whittaker A φ₁ g * φ₂ g * f g

variable {φ₁ φ₂ f D}

theorem SectionData.balance (h : SectionData D φ₁ φ₂ f) (z : Subgroup.center G) (g : G) :
    paired φ₁ φ₂ f (z.val * g) = paired φ₁ φ₂ f g := by
  obtain ⟨ω₁, ω₂, e⟩ := h.central
  obtain ⟨h₁, h₂, h₃⟩ := e z g
  unfold paired
  rw [h₁, h₂, h₃]
  calc
    _ = ((ω₁ z * ω₂ z).val * ((ω₁ z * ω₂ z)⁻¹).val) * (φ₁ g * φ₂ g * f g) := by
      rw [Units.val_mul]; ring
    _ = _ := by rw [Units.mul_inv, one_mul]

theorem coset_change (p : Cusp A φ₁) (q : Cusp A φ₂) (h : SectionData D φ₁ φ₂ f)
    (x : X) (c : C) :
    paired φ₁ φ₂ f (D.borel (D.cosets.coords (x, c))) =
      φ₁ (D.base x) * φ₂ (D.base x) * f (D.gamma c * D.base x) := by
  obtain ⟨z, b, hb, he⟩ := D.coset_rep x c
  rw [he, h.balance]
  unfold paired
  rw [p.left b (D.rational hb), q.left b (D.rational hb), h.upper_inv b hb,
    p.left _ (D.mem c), q.left _ (D.mem c)]

theorem projected_balance (p : Cusp A φ₁) (q : Cusp A φ₂) (h : SectionData D φ₁ φ₂ f)
    (z : Subgroup.center G) {u : G} (hu : u ∈ D.upperRat)
    (hc : ∀ x, A.n x * u = u * A.n x) (g : G) :
    projected φ₁ φ₂ f A (z.val * (u * g)) = projected φ₁ φ₂ f A g := by
  obtain ⟨ω₁, ω₂, e⟩ := h.central
  have hw : whittaker A φ₁ (z.val * (u * g)) = (ω₁ z).val * whittaker A φ₁ g := by
    unfold whittaker
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold profile
    rw [← mul_assoc, Subgroup.mem_center_iff.mp z.property, mul_assoc, (e z _).1,
      ← mul_assoc (A.n x), hc, mul_assoc u, p.left u (D.rational hu), mul_assoc]
  unfold projected
  rw [hw, (e z _).2.1, (e z _).2.2, q.left u (D.rational hu), h.upper_inv u hu]
  calc
    _ = ((ω₁ z * ω₂ z).val * ((ω₁ z * ω₂ z)⁻¹).val) *
        (whittaker A φ₁ g * φ₂ g * f g) := by rw [Units.val_mul]; ring
    _ = _ := by rw [Units.mul_inv, one_mul]

theorem torus_change (p : Cusp A φ₁) (q : Cusp A φ₂) (h : SectionData D φ₁ φ₂ f)
    (b : B) (a : Fˣ) :
    projected φ₁ φ₂ f A (D.mirabolic (D.torus.coords (b, a))) =
    whittaker A φ₁ (A.t a * D.borel b) * φ₂ (D.borel b) * f (D.borel b) := by
  obtain ⟨z, u, hu, hc, e⟩ := D.torus_rep b a
  rw [e, projected_balance p q h z hu hc]
  unfold projected
  rw [q.left _ (A.t_rat a), h.upper_inv _ (D.diag a)]

variable [MeasurableAdd Q] [μ.IsAddLeftInvariant]

theorem fiber_integral (p : Cusp A φ₁) (h : SectionData D φ₁ φ₂ f) (g : G) :
    (∫ x, projected φ₁ φ₂ f A (A.n x * g) ∂μ) =
      whittaker A φ₁ g * opposite A φ₂ g * f g := by
  unfold projected opposite
  simp_rw [p.equivariant, h.unip_inv]
  rw [← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  unfold profile
  ring

variable [IsTopologicalAddGroup Q] [CompactSpace Q] [BorelSpace Q]
  [IsProbabilityMeasure μ] [Countable C] [MeasurableSingletonClass C]
  [Countable Fˣ] [MeasurableSingletonClass Fˣ] [SFinite dx] [SFinite db] [SFinite dz]

/-- Absolute convergence of the two intermediate integrals is explicit.
Fubini on the two discrete fibers and the compact unipotent fiber gives the identity. -/
theorem rankin_selberg_unfolding (p : Cusp A φ₁) (q : Cusp A φ₂)
    (h : SectionData D φ₁ φ₂ f)
    (hb : Integrable (fun b => paired φ₁ φ₂ f (D.borel b)) db)
    (hy : Integrable (fun y => projected φ₁ φ₂ f A (D.mirabolic y)) dy) :
    (∫ x, φ₁ (D.base x) * φ₂ (D.base x) * eisenstein D f (D.base x) ∂dx) =
    ∫ r, whittaker A φ₁ (D.finalRep r) * opposite A φ₂ (D.finalRep r) *
      f (D.finalRep r) ∂dz := by
  calc
    _ = ∫ b, paired φ₁ φ₂ f (D.borel b) ∂db := by
      rw [D.cosets.sum _ hb _ (coset_change p q h)]
      simp only [eisenstein, tsum_mul_left]
    _ = ∫ y, projected φ₁ φ₂ f A (D.mirabolic y) ∂dy := by
      rw [D.torus.sum _ hy _ (torus_change p q h)]
      apply integral_congr_ae
      filter_upwards with b
      exact (((p.expansion (D.borel b)).2.mul_right (φ₂ (D.borel b))).mul_right
        (f (D.borel b))).tsum_eq.symm
    _ = _ := by
      rw [D.fiber.integrate _ hy (fun r x => projected φ₁ φ₂ f A (A.n x * D.finalRep r))
        (fun r x => by rw [D.fiber_rep])]
      simp only [fiber_integral p h]

end LanglandsAutomorphic.GL2Global
