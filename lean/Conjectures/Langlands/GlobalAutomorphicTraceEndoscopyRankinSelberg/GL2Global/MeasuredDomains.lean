
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.RankinSelbergUnfolding
import Mathlib.Tactic.Group

/-! Fundamental-domain interpretation and integrability of both outer integrals.
No global interchange of an unbounded sum with a Bochner integral is implicit. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open MeasureTheory

variable {X Y B Z C : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSpace B] [MeasurableSpace Z]

theorem Chart.integrable {dx : Measure X} {ξ : Measure C} {dy : Measure Y}
    [SFinite dx] [SFinite ξ] (D : Chart dx ξ dy) (H : Y → ℂ) (h : Integrable H dy)
    (k : X → C → ℂ) (e : ∀ x c, H (D.coords (x, c)) = k x c) :
    Integrable (fun x => ∫ c, k x c ∂ξ) dx := by
  simpa only [Function.comp_apply, e] using
    (D.change.integrable_comp_of_integrable h).integral_prod_left

theorem Chart.integrable_sum {dx : Measure X} {dy : Measure Y} [SFinite dx]
    [Countable C] [MeasurableSingletonClass C] (D : Chart dx (Measure.count : Measure C) dy)
    (H : Y → ℂ) (h : Integrable H dy) (k : X → C → ℂ)
    (e : ∀ x c, H (D.coords (x, c)) = k x c) :
    Integrable (fun x => ∑' c, k x c) dx := by
  apply (D.integrable H h k e).congr
  filter_upwards [(D.change.integrable_comp_of_integrable h).prod_right_ae] with x hx
  have hi : Integrable (k x) Measure.count := by simpa only [Function.comp_apply, e] using hx
  rw [integral_countable hi]
  simp [Measure.real_def]

variable {G F Q : Type*} [Group G] [Field F] [AddCommGroup Q] [TopologicalSpace Q]
  [MeasurableSpace Q] [MeasurableSpace Fˣ] {μ : Measure Q} {A : Frame F Q G μ}
  {dx : Measure X} {db : Measure B} {dy : Measure Y} {dz : Measure Z}

/-- A section for Z(A)H ∖ G, expressed without any quotient coercions. -/
structure Domain (H : Subgroup G) (r : X → G) : Prop where
  cover : ∀ g, ∃ x, ∃ z : Subgroup.center G, ∃ h ∈ H, g = z.val * (h * r x)
  disjoint : ∀ x y, ∀ z : Subgroup.center G, ∀ h ∈ H, r x = z.val * (h * r y) → x = y

structure Fundamental (D : Atlas A C dx db dy dz) (NF NA : Subgroup G) : Prop where
  group : Domain A.rat D.base
  borel : Domain D.upperRat D.borel
  rationalN : Domain NF D.mirabolic
  adelicN : Domain NA D.finalRep
  ratN : NF ≤ A.rat
  inc : NF ≤ NA
  n : ∀ x, A.n x ∈ NA
  additive : ∀ g ∈ NA, ∃ x, ∃ u ∈ NF, g = u * A.n x
  diagonal : ∀ b ∈ D.upperRat, ∃ a : Fˣ, ∃ z : Subgroup.center G, ∃ u ∈ NF,
    b = z.val * (u * A.t a)

variable [MeasurableAdd Q] [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
  [Countable C] [MeasurableSingletonClass C] [SFinite dx] [SFinite dz]
  {D : Atlas A C dx db dy dz} {φ₁ φ₂ f : G → ℂ}

theorem absolute_integrals (p : Cusp A φ₁) (q : Cusp A φ₂)
    (h : SectionData D φ₁ φ₂ f)
    (hb : Integrable (fun b => paired φ₁ φ₂ f (D.borel b)) db)
    (hy : Integrable (fun y => projected φ₁ φ₂ f A (D.mirabolic y)) dy) :
    Integrable (fun x => φ₁ (D.base x) * φ₂ (D.base x) * eisenstein D f (D.base x)) dx ∧
    Integrable (fun r => whittaker A φ₁ (D.finalRep r) * opposite A φ₂ (D.finalRep r) *
      f (D.finalRep r)) dz := by
  constructor
  · simpa only [eisenstein, tsum_mul_left] using
      D.cosets.integrable_sum _ hb _ (coset_change p q h)
  · simpa only [fiber_integral p h] using
      D.fiber.integrable _ hy (fun r x => projected φ₁ φ₂ f A (A.n x * D.finalRep r))
        (fun r x => by rw [D.fiber_rep])

/- Descent to an independently chosen representative in Z(A)Γ ∖ G is valid
whenever the Eisenstein series is reindexed by the induced permutation. -/
omit [MeasurableAdd Q] [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] [Countable C]
    [MeasurableSingletonClass C] [SFinite dx] [SFinite dz] in
theorem change_base {NF NA : Subgroup G} (H : Fundamental D NF NA)
    (p : Cusp A φ₁) (q : Cusp A φ₂) (h : SectionData D φ₁ φ₂ f) (g : G) :
    ∃ x, φ₁ g * φ₂ g * eisenstein D f g =
      φ₁ (D.base x) * φ₂ (D.base x) * eisenstein D f (D.base x) := by
  classical
  obtain ⟨x, z, γ, hγ, rfl⟩ := H.group.cover g
  have he (c : C) := D.cover _ (A.rat.mul_mem (D.mem c) hγ)
  choose k hk using he
  have hinj : Function.Injective k := by
    intro i j hij
    apply D.distinct
    have hi := hk i
    rw [hij] at hi
    have hu := D.upperRat.mul_mem hi (D.upperRat.inv_mem (hk j))
    group at hu
    simpa using hu
  have hsurj : Function.Surjective k := by
    intro c
    obtain ⟨i, hi⟩ := D.cover _ (A.rat.mul_mem (D.mem c) (A.rat.inv_mem hγ))
    refine ⟨i, D.distinct _ _ ?_⟩
    have hu := D.upperRat.mul_mem (D.upperRat.inv_mem (hk i)) (D.upperRat.inv_mem hi)
    group at hu
    simpa using hu
  let e := Equiv.ofBijective k ⟨hinj, hsurj⟩
  refine ⟨x, ?_⟩
  unfold eisenstein
  rw [← tsum_mul_left, ← tsum_mul_left, ← e.tsum_eq
    (fun c => φ₁ (D.base x) * φ₂ (D.base x) * f (D.gamma c * D.base x))]
  apply tsum_congr
  intro c
  let b := D.gamma c * γ * (D.gamma (k c))⁻¹
  have heq : D.gamma c * (z.val * (γ * D.base x)) =
      z.val * (b * (D.gamma (k c) * D.base x)) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp z.property]
    unfold b
    group
  rw [← p.left _ (D.mem c), ← q.left _ (D.mem c)]
  change paired φ₁ φ₂ f _ = _
  rw [heq, h.balance]
  unfold paired
  rw [p.left _ (D.rational (hk c)), q.left _ (D.rational (hk c)),
    h.upper_inv _ (hk c), p.left _ (D.mem _), q.left _ (D.mem _)]
  rfl

end LanglandsAutomorphic.GL2Global
