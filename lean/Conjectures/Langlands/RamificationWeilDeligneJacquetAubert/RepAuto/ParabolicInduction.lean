import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.Smooth
import Mathlib.RepresentationTheory.Coinduced

/-!
# Smooth induction by right translation

Take the smooth part of Mathlib's coinduced functions. The inducing
representation may already incorporate a modulus twist. There is no support
condition and the stabilizing compact open subgroup may depend on the section.
-/

noncomputable section

namespace LFInfra.RepAuto

open Representation

variable {G R V W W' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W']

variable (P : Subgroup G) (τ : Representation R P W) (hk : HasCompactOpen G)

/-- The smooth vectors in coinduction along the inclusion of a subgroup. -/
def indSpace : Submodule R (G → W) :=
  Submodule.mk
    { carrier := {f | f ∈ coindV P.subtype τ ∧
        ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧
          ∀ k ∈ K, ∀ g, f (g * k) = f g},
      zero_mem' := (by obtain ⟨K, hc, ho⟩ := hk; exact ⟨Submodule.zero_mem _, K, hc, ho, fun _ _ _ => rfl⟩), add_mem' := by
        rintro f f' ⟨hf, K, hc, ho, hfix⟩ ⟨hf', L, hc', ho', hfix'⟩
        refine ⟨Submodule.add_mem _ hf hf', K ⊓ L,
          hc.inter_right (L.isClosed_of_isOpen ho'), ho.inter ho', ?_⟩
        intro k h g
        exact congrArg₂ (· + ·) (hfix k h.1 g) (hfix' k h.2 g) }
    (by
      rintro r f ⟨hf, K, hc, ho, hfix⟩
      exact ⟨Submodule.smul_mem _ r hf, K, hc, ho, fun k h g => congrArg (r • ·) (hfix k h g)⟩)

theorem mem_indSpace (f : G → W) :
    f ∈ indSpace P τ hk ↔
      (∀ (p : P) (g : G), f (↑p * g) = τ p (f g)) ∧
      ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧
        ∀ k ∈ K, ∀ g, f (g * k) = f g := Iff.rfl

theorem rightTranslate_mem (a : G) (f : G → W) (hf : f ∈ indSpace P τ hk) :
    (fun g => f (g * a)) ∈ indSpace P τ hk := by
  obtain ⟨he, K, hc, ho, hfix⟩ := (mem_indSpace P τ hk f).mp hf
  obtain ⟨hc', ho'⟩ := conjugate_level K hc ho a
  refine ⟨fun p g => ?_, _, hc', ho', ?_⟩
  · exact (congrArg f (mul_assoc (p : G) g a)).trans (he p (g * a))
  · intro k h g
    change a⁻¹ * k * (a⁻¹)⁻¹ ∈ K at h
    simpa [mul_assoc] using hfix _ h (g * a)

/-- The smooth induced representation, with action by right translation. -/
def induced : Representation R G (indSpace P τ hk) where
  toFun a := (LinearMap.funLeft R W (· * a)).restrict (rightTranslate_mem P τ hk a)
  map_one' := LinearMap.ext fun f => Subtype.ext <| funext fun g =>
    congrArg f.val (mul_one g)
  map_mul' a b := LinearMap.ext fun f => Subtype.ext <| funext fun g =>
    congrArg f.val (mul_assoc g a b).symm

@[simp]
theorem induced_apply (a : G) (f : indSpace P τ hk) (g : G) :
    (induced P τ hk a f).val g = f.val (g * a) := rfl

theorem smooth_induced : Smooth (induced P τ hk) := by
  intro f
  obtain ⟨K, hc, ho, hfix⟩ := f.property.2
  exact ⟨K, hc, ho, fun k h => Subtype.ext <| funext (hfix k h)⟩

variable {τ} {τ' : Representation R P W'}

/-- A map on inducing modules acts pointwise on sections. -/
def indMap (l : IntertwiningMap τ τ') :
    IntertwiningMap (induced P τ hk) (induced P τ' hk) where
  toLinearMap := (l.toLinearMap.compLeft G).restrict <| by
    intro f hf
    obtain ⟨he, K, hc, ho, hfix⟩ := (mem_indSpace P τ hk f).mp hf
    exact ⟨fun p g => (congrArg l (he p g)).trans (l.isIntertwining _ _ p _),
      K, hc, ho, fun k h g => congrArg l (hfix k h g)⟩
  isIntertwining' _ := rfl

@[simp]
theorem indMap_apply (l : IntertwiningMap τ τ') (f : indSpace P τ hk) (g : G) :
    (indMap P hk l f).val g = l (f.val g) := rfl

variable (τ) (ρ : Representation R G V)

/-- Evaluation at the identity intertwines restriction with the inducing action. -/
def evOne (l : IntertwiningMap ρ (induced P τ hk)) :
    IntertwiningMap (ρ.comp P.subtype) τ where
  toLinearMap := (LinearMap.proj 1).comp ((indSpace P τ hk).subtype.comp l.toLinearMap)
  isIntertwining' p := by
    apply LinearMap.ext
    intro v
    change (l (ρ (p : G) v)).val 1 = τ p ((l v).val 1)
    rw [l.isIntertwining, induced_apply, one_mul]
    simpa only [mul_one] using ((mem_indSpace P τ hk _).mp (l v).property).1 p 1

/-- Reconstruct a section from the orbit of a vector. Its level comes from
the vector in the source representation. -/
def orbitSection (hρ : Smooth ρ) (l : IntertwiningMap (ρ.comp P.subtype) τ) :
    IntertwiningMap ρ (induced P τ hk) where
  toLinearMap :=
    { toFun := fun v => ⟨fun g => l (ρ g v), by
        obtain ⟨K, hc, ho, hfix⟩ := hρ v
        refine ⟨fun p g => ?_, K, hc, ho, fun k h g => ?_⟩
        · change l (ρ ((p : G) * g) v) = τ p (l (ρ g v))
          rw [map_mul, mul_apply_eq_comp]
          exact l.isIntertwining _ _ p _
        · change l (ρ (g * k) v) = l (ρ g v)
          rw [map_mul, mul_apply_eq_comp, hfix k h]⟩
      map_add' := fun u v => Subtype.ext <| funext fun g => by
        change l (ρ g (u + v)) = l (ρ g u) + l (ρ g v)
        rw [map_add, map_add]
      map_smul' := fun r v => Subtype.ext <| funext fun g => by
        change l (ρ g (r • v)) = r • l (ρ g v)
        rw [map_smul, map_smul] }
  isIntertwining' a := LinearMap.ext fun v => Subtype.ext <| funext fun g => by
    change l (ρ g (ρ a v)) = l (ρ (g * a) v)
    rw [map_mul, mul_apply_eq_comp]

/-- Smooth Frobenius reciprocity for a subgroup. -/
def frobenius (hρ : Smooth ρ) : IntertwiningMap ρ (induced P τ hk) ≃ₗ[R]
    IntertwiningMap (ρ.comp P.subtype) τ where
  toFun := evOne P τ hk ρ
  invFun := orbitSection P τ hk ρ hρ
  left_inv l := IntertwiningMap.ext <| LinearMap.ext fun v => Subtype.ext <| funext fun g => by
    change (l (ρ g v)).val 1 = (l v).val g
    rw [l.isIntertwining, induced_apply, one_mul]
  right_inv l := IntertwiningMap.ext <| LinearMap.ext fun v => by
    change l (ρ 1 v) = l v
    rw [map_one]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end LFInfra.RepAuto
