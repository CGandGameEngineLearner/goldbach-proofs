import Conjectures.Liuxiv.UnipotentPeriodAverage
import Conjectures.Liuxiv.SimultaneousWhittakerLevel

/-!
# Periods, local Whittaker functionals and restriction

Liu, 2612.0205v1, pp. 62–63 (proof of Theorem 4.11).
For a smooth right action use a linear evaluation at the identity. Translate
a nonzero coefficient to the prescribed point. A nonzero period on a subgroup
detects a nonzero restriction. The rational points need not be normal.
-/

noncomputable section
namespace Liuxiv.WhittakerPeriodRestriction
open MeasureTheory RestrictedProduct RestrictedProductFixedVectors
open UnipotentPeriodAverage LocalFactorExtraction WhittakerSphericalTransfer
open SimultaneousWhittakerLevel
open scoped RestrictedProduct

section Functional
variable {V A G : Type*} [AddCommGroup V] [Module ℂ V] [Group A] [Group G]
  (π : Representation ℂ A V) (e : V →ₗ[ℂ] ℂ)

def form : V →ₗ[ℂ] (A → ℂ) where
  toFun x g := e (π g x)
  map_add' x y := by ext g; simp
  map_smul' c x := by ext g; simp

theorem form_apply (x : V) (g : A) :
    form π e x g = e (π g x) := rfl

theorem right (a : A) (x : V) (g : A) :
    form π e (π a x) g = form π e x (g * a) := by
  change e (π g (π a x)) = e (π (g * a) x)
  rw [map_mul, mul_apply_eq_comp]

theorem evaluate (x : V) : form π e x 1 = e x := by
  change e (π 1 x) = _
  rw [map_one]
  rfl

theorem locally [TopologicalSpace A] (hπ : smooth π) (x : V) :
    IsLocallyConstant (form π e x) := (hπ x).comp e

variable [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ : Subgroup G) (u : G →* A) (χ : G →* ℂ)

structure Data : Prop where
  action : smooth π
  continuous : Continuous u
  character : IsLocallyConstant χ
  trivial : ∀ γ ∈ Γ, χ γ = 1
  rational : ∀ γ ∈ Γ, ∀ x, e (π (u γ) x) = e x

variable (h : Data π e Γ u χ)

omit [IsTopologicalGroup A] [IsTopologicalGroup G] in
include h in
theorem automorphic (x : V) (γ : G) (hγ : γ ∈ Γ) (a : A) :
    form π e x (u γ * a) = form π e x a := by
  rw [← right]
  exact h.rational γ hγ _

omit [IsTopologicalGroup G] in
include h in
theorem smooth_integrand (x : V) (z : A) :
    Smooth Γ (integrand u χ (form π e x) z) :=
  integrand_smooth Γ u χ _ h.continuous h.character (locally π e h.action x)
    h.trivial (automorphic π e Γ u χ h x) z

variable [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]

include h in
theorem period_add (z : A) (x y : V) :
    period Γ u χ (form π e (x+y)) μ z =
      period Γ u χ (form π e x) μ z + period Γ u χ (form π e y) μ z := by
  have H := (average_normalized Γ μ).add _ _ (smooth_integrand π e Γ u χ h x z)
    (smooth_integrand π e Γ u χ h y z)
  unfold period
  rw [← H]
  congr 1
  funext b
  simp [integrand, mul_add]

omit [IsTopologicalGroup A] [IsTopologicalGroup G] [TopologicalSpace A] [TopologicalSpace G]
    [CompactSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ] in
theorem period_scale (z : A) (c : ℂ) (x : V) :
    period Γ u χ (form π e (c • x)) μ z = c • period Γ u χ (form π e x) μ z := by
  unfold period UnipotentPeriodAverage.average
  rw [smul_eq_mul, ← integral_const_mul]
  congr 1
  funext q
  simp [quotientFunction, integrand, mul_left_comm]

/-- Integration at a specified point defines a linear functional. -/
def line (z : A) : V →ₗ[ℂ] ℂ where
  toFun x := period Γ u χ (form π e x) μ z
  map_add' := period_add π e Γ u χ h μ z
  map_smul' c x := period_scale π e Γ u χ μ z c x

theorem line_apply (z : A) (x : V) :
    line π e Γ u χ h μ z x = period Γ u χ (form π e x) μ z := rfl

theorem translate_line (z a : A) (x : V) :
    line π e Γ u χ h μ z (π a x) = line π e Γ u χ h μ (z * a) x := by
  rw [line_apply, line_apply]
  unfold period
  congr 1
  funext b
  simp only [integrand, right, mul_assoc]

theorem equivariant (z : A) (a : G) (x : V) :
    line π e Γ u χ h μ (u a * z) x = χ a * line π e Γ u χ h μ z x :=
  period_equivariant Γ u χ (form π e x) μ h.continuous h.character (locally π e h.action x)
    h.trivial (automorphic π e Γ u χ h x) a z

theorem conjugated_action (d : A) (a : G) (x : V) :
    line π e Γ u χ h μ d⁻¹ (π (d * u a * d⁻¹) x) =
      χ a * line π e Γ u χ h μ d⁻¹ x := by
  rw [translate_line, ← mul_assoc, inv_mul_cancel_left, equivariant]

theorem nonzero_at (z t : A) (x : V)
    (hx : period Γ u χ (form π e x) μ t ≠ 0) :
    line π e Γ u χ h μ z (π (z⁻¹ * t) x) ≠ 0 := by
  rw [translate_line, mul_inv_cancel_left, line_apply]
  exact hx

theorem nonzero_iff (z : A) :
    line π e Γ u χ h μ z ≠ 0 ↔
      ∃ (x : V) (t : A), period Γ u χ (form π e x) μ t ≠ 0 := by
  constructor
  · intro hn
    by_contra! he
    exact hn (LinearMap.ext fun x => he x z)
  · rintro ⟨x,t,hx⟩ he
    exact nonzero_at π e Γ u χ h μ z t x hx (LinearMap.congr_fun he _)

theorem local_law {B : Type*} [Group B] (j : B →* A) (U : Subgroup B) (d : A)
    (w : U →* ℂˣ) (hl : ∀ a : U, ∃ b : G,
      d⁻¹ * j a.val * d = u b ∧ χ b = (w a : ℂ)) :
    functional (π.comp j) U w (line π e Γ u χ h μ d⁻¹) := by
  intro a x
  obtain ⟨b, hb, hw⟩ := hl a
  have he : j a.val = d * u b * d⁻¹ := by rw [← hb]; group
  change line π e Γ u χ h μ d⁻¹ (π (j a.val) x) = _
  rw [he, conjugated_action, hw]

theorem witness (z : A) (x : V) (hx : line π e Γ u χ h μ z x ≠ 0) :
    ∃ b : G, form π e x (u b * z) ≠ 0 := by
  by_contra! he
  apply hx
  rw [line_apply]
  have hz : integrand u χ (form π e x) z = fun _ => 0 := by
    funext b
    rw [integrand, he, mul_zero]
  unfold period
  rw [hz]
  exact (average_normalized Γ μ).const 0

theorem equal_on_support (z : A) (x y : V)
    (he : ∀ b : G, form π e x (u b * z) = form π e y (u b * z)) :
    line π e Γ u χ h μ z x = line π e Γ u χ h μ z y := by
  rw [line_apply, line_apply]
  unfold period
  congr 1
  funext b
  rw [integrand, integrand, he]

theorem restrict_period (B : Subgroup A) (hb : ∀ b : G, u b ∈ B) (z : B) (x : V) :
    line π e Γ u χ h μ z.val x =
      period Γ (u.codRestrict B hb) χ (form (π.comp B.subtype) e x) μ z := rfl

theorem restrict_nonzero (B : Subgroup A) (hb : ∀ b : G, u b ∈ B) (z : A) (hz : z ∈ B)
    (x : V) (hx : line π e Γ u χ h μ z x ≠ 0) :
    form (π.comp B.subtype) e x ≠ 0 := by
  obtain ⟨b, hn⟩ := witness π e Γ u χ h μ z x hx
  intro he
  exact hn (congrFun he ⟨u b * z, B.mul_mem (hb b) hz⟩)

include h in
/-- A nonzero coefficient at any point can be translated into the subgroup. -/
theorem translated_restriction (B : Subgroup A) (hb : ∀ b : G, u b ∈ B)
    (d : A) (hd : d ∈ B) (t : A) (x : V) (hx : period Γ u χ (form π e x) μ t ≠ 0) :
    form (π.comp B.subtype) e (π (d * t) x) ≠ 0 := by
  apply restrict_nonzero π e Γ u χ h μ B hb d⁻¹ (B.inv_mem hd)
  rw [translate_line, inv_mul_cancel_left, line_apply]
  exact hx

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem restrict_fixed (B L : Subgroup A) (x : V) (hx : x ∈ invariants π L)
    (g k : B) (hk : k.val ∈ L) :
    form (π.comp B.subtype) e x (g * k) = form (π.comp B.subtype) e x g := by
  change form π e x (g.val * k.val) = form π e x g.val
  rw [← right, show π k.val x = x from hx ⟨k.val,hk⟩]

end Functional

section Product

variable {V G ι : Type*} [AddCommGroup V] [Module ℂ V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G)
  [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
  [DecidableEq ι] {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] (K J : ∀ i, Subgroup (H i))
  [Fact (∀ i, IsOpen (K i : Set (H i)))]
  (π : Representation ℂ (Πʳ i, [H i, K i]) V) (e : V →ₗ[ℂ] ℂ)
  (u : G →* Πʳ i, [H i, K i]) (χ : G →* ℂ) (h : Data π e Γ u χ)
  (d : Πʳ i, [H i, K i]) (D : Set ι) (η : ∀ i, H i →* ℂˣ)
  (S : Finset ι) (hS : outside K J η D S)
  (B : Subgroup (Πʳ i, [H i, K i])) (hb : ∀ b, u b ∈ B) (hd : d ∈ B)

include hS hb hd in
theorem descend (hop : ∀ i ∈ D, localStep K J π η (line π e Γ u χ h μ d⁻¹) i)
    (t : Πʳ i, [H i, K i]) (x : V) (hx : period Γ u χ (form π e x) μ t ≠ 0) :
    ∃ y, line π e Γ u χ h μ d⁻¹ y = period Γ u χ (form π e x) μ t ∧
      form (π.comp B.subtype) e y ≠ 0 ∧ ∀ g k : B,
        k.val ∈ level K (supported J D) ∅ →
        (∏ i ∈ S, η i (k.val i)) = 1 →
        form (π.comp B.subtype) e y (g * k) = form (π.comp B.subtype) e y g := by
  have hv : line π e Γ u χ h μ d⁻¹ (π (d * t) x) = period Γ u χ (form π e x) μ t := by
    rw [translate_line, inv_mul_cancel_left, line_apply]
  obtain ⟨y,hy,hy',_⟩ := kernel_fixed K J π η D _ hop h.action S hS
    (π (d*t) x) (hv.symm ▸ hx)
  have he := hy'.trans hv
  refine ⟨y,he,restrict_nonzero π e Γ u χ h μ B hb d⁻¹ (B.inv_mem hd) y
    (he.symm ▸ hx), fun g k hk ht => ?_⟩
  exact restrict_fixed π e B _ y hy g k ⟨hk,ht⟩

variable (U : ∀ i, Subgroup (H i)) (ψ : ∀ i, U i →* ℂˣ)

def matchesAt (i : ι) : Prop :=
  ∀ a : U i, ∃ b, d⁻¹ * mulSingleMonoidHom K i a.val * d = u b ∧ χ b = (ψ i a : ℂ)

include h in
theorem local_character (i : ι) (hi : matchesAt K u χ d U ψ i) :
    functional (π.comp (mulSingleMonoidHom K i)) (U i) (ψ i) (line π e Γ u χ h μ d⁻¹) :=
  local_law π e Γ u χ h μ (mulSingleMonoidHom K i) (U i) d (ψ i) hi

def onCyclic (i : ι) : Prop :=
  ∀ x, line π e Γ u χ h μ d⁻¹ x ≠ 0 →
    WhittakerSphericalTransfer.detects (LocalFactorIsotypy.characterTwist
      (subrep (π.comp (mulSingleMonoidHom K i))
        (Submodule.span ℂ (Set.range fun g => π (mulSingleMonoidHom K i g) x))
        (span_stable _ x)).toRepresentation (η i)) (U i) (J i) (ψ i)

include hS hb hd in
theorem period_and_level
    (hm : ∀ i ∈ D, matchesAt K u χ d U ψ i)
    (ht : ∀ i ∈ D, ∀ a : U i, η i a.val = 1)
    (hc : ∀ i ∈ D, onCyclic Γ μ K J π e u χ h d η U ψ i)
    (t : Πʳ i, [H i, K i]) (x : V) (hx : period Γ u χ (form π e x) μ t ≠ 0) :
    ∃ y, period Γ (u.codRestrict B hb) χ (form (π.comp B.subtype) e y) μ (⟨d,hd⟩ : B)⁻¹ =
      period Γ u χ (form π e x) μ t ∧ form (π.comp B.subtype) e y ≠ 0 ∧
      ∀ g k : B, (∀ i ∈ D, k.val i ∈ J i ∧ η i (k.val i) = 1) →
        (∀ i ∉ D, k.val i = 1) →
        form (π.comp B.subtype) e y (g * k) = form (π.comp B.subtype) e y g := by
  have hop (i) (hi : i ∈ D) : localStep K J π η (line π e Γ u χ h μ d⁻¹) i :=
    from_cyclic K J π η _ i (U i) (ψ i) (ht i hi)
      (local_character Γ μ K π e u χ h d U ψ i (hm i hi)) (hc i hi)
  obtain ⟨y, hv, hn, hy⟩ := descend Γ μ K J π e u χ h d D η S hS B hb hd hop t x hx
  refine ⟨y, hv, hn, fun g k hk hk' => hy g k ?_ ?_⟩
  · exact (mem_supported K J D k.val).mpr ⟨fun i hi => (hk i hi).1, hk'⟩
  · apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ D
    · exact (hk i hi).2
    rw [hk' i hi, map_one]

end Product
end Liuxiv.WhittakerPeriodRestriction
end
