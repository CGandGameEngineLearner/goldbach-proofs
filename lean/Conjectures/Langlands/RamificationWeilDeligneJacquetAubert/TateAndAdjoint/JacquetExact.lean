
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetAverage

/-! # The Jacquet kernel and exact normalized restriction

A finite sum of differences dies at every sufficiently large stage. The
converse follows by applying the quotient map to the average. This allows
a kernel representative in a short exact sequence to be corrected at a
single compact open subgroup, without imposing admissibility.
-/

noncomputable section
open Representation
namespace LanglandsAutomorphic.TateAndAdjoint.Jacquet

variable {N V W X ι : Type*} [Group N]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ N V} {τ : Representation ℂ N W} {σ : Representation ℂ N X}

section Directed
variable [TopologicalSpace N]

/-- Directed exhaustion of the unipotent radical by compact open subgroups. -/
structure Exhaustion (N ι : Type*) [Group N] [TopologicalSpace N] where
  K : ι → OpenSubgroup N
  compact : ∀ i, IsCompact (K i : Set N)
  directed : Directed (· ≤ ·) K
  cover : ∀ x : N, ∃ i, x ∈ K i

variable [IsTopologicalGroup N] (E : Exhaustion N ι)

/-- The normalized compact-open integral at stage i. -/
def mean (h : Smooth ρ) (i : ι) : Module.End ℂ V :=
  project h (E.K i).toSubgroup (E.compact i)

theorem quotient_mean (h : Smooth ρ) (v : V) (i : ι) :
    Coinvariants.mk ρ (mean E h i v) = Coinvariants.mk ρ v :=
  project_const h (K := (E.K i).toSubgroup) (E.compact i) _ v _
    (fun g _ => Coinvariants.mk_self_apply ρ g v)

theorem mean_eventually_zero (h : Smooth ρ) {v : V} (hv : v ∈ Coinvariants.ker ρ) :
    ∃ i, ∀ j, E.K i ≤ E.K j → mean E h j v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨g,w⟩, rfl⟩ := hx
    obtain ⟨i, hi⟩ := E.cover g
    refine ⟨i, fun j hj => ?_⟩
    rw [map_sub, sub_eq_zero]
    exact project_translate h (K := (E.K j).toSubgroup) (E.compact j) w g (hj hi)
  | zero =>
    obtain ⟨i, _⟩ := E.cover 1
    exact ⟨i, fun j _ => map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    obtain ⟨k, hk, hk'⟩ := E.directed i j
    exact ⟨k, fun l hl => by rw [map_add, hi l (hk.trans hl), hj l (hk'.trans hl), add_zero]⟩
  | smul c x _ hx =>
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, fun j hj => by rw [map_smul, hi j hj, smul_zero]⟩

/-- Jacquet's criterion, with the span and quotient of Mathlib. -/
theorem mem_ker_iff (h : Smooth ρ) (v : V) :
    v ∈ Coinvariants.ker ρ ↔ ∃ i, mean E h i v = 0 := by
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := mean_eventually_zero E h hv
    exact ⟨i, hi i le_rfl⟩
  · rintro ⟨i, hi⟩
    rw [← Coinvariants.mk_eq_zero, ← quotient_mean E h v i, hi, map_zero]

theorem mean_natural (h : Smooth ρ) (k : Smooth τ) (f : ρ.IntertwiningMap τ) (i : ι) (v : V) :
    f (mean E h i v) = mean E k i (f v) :=
  map_project h k f (K := (E.K i).toSubgroup) (E.compact i) v

include E in
theorem coinvariants_injective (h : Smooth ρ) (k : Smooth τ) (f : ρ.IntertwiningMap τ)
    (hf : Function.Injective f) : Function.Injective (Coinvariants.map ρ τ f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ z
  rw [Coinvariants.map_mk, Coinvariants.mk_eq_zero, mem_ker_iff E k,
    Coinvariants.mk_eq_zero, mem_ker_iff E h]
  rintro ⟨i, hi⟩
  exact ⟨i, hf (by rw [mean_natural E h k, hi, map_zero])⟩

include E in
theorem coinvariants_exact (k : Smooth τ) (l : Smooth σ)
    (f : ρ.IntertwiningMap τ) (g : τ.IntertwiningMap σ) (he : Function.Exact f g) :
    Function.Exact (Coinvariants.map ρ τ f) (Coinvariants.map τ σ g) := by
  intro z
  constructor
  · obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective τ z
    rw [Coinvariants.map_mk, Coinvariants.mk_eq_zero, mem_ker_iff E l]
    rintro ⟨i, hi⟩
    rw [← mean_natural E k l g] at hi
    obtain ⟨v, hv⟩ := (he _).mp hi
    exact ⟨Coinvariants.mk ρ v, by rw [Coinvariants.map_mk, hv, quotient_mean E k]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ x
    rw [Coinvariants.map_mk, Coinvariants.map_mk, he.apply_apply_eq_zero, map_zero]

end Directed

theorem coinvariants_surjective (f : ρ.IntertwiningMap τ) (hf : Function.Surjective f) :
    Function.Surjective (Coinvariants.map ρ τ f) := by
  intro z
  obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective τ z
  obtain ⟨v, rfl⟩ := hf w
  exact ⟨Coinvariants.mk ρ v, rfl⟩

section Parabolic

variable {P M : Type*} [Group P] [Group M] (U : Subgroup P) [U.Normal]
    (levi : M →* P) (d : M →* ℂˣ)
    {π : Representation ℂ P V} {ω : Representation ℂ P W} {η : Representation ℂ P X}

/-- Normalized Jacquet module of a representation restricted to the parabolic P.
Take d to be the inverse square root of the modular character on M. -/
def normalized (π : Representation ℂ P V) :
    Representation ℂ M (Coinvariants (π.comp U.subtype)) where
  toFun m := (d m : ℂ) • π.toCoinvariants U (levi m)
  map_one' := by simp
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, mul_apply_eq_comp,
      map_smul, smul_smul]
    rw [mul_comm]

theorem normalized_mk (m : M) (v : V) :
    normalized U levi d π m (Coinvariants.mk _ v) =
    (d m : ℂ) • Coinvariants.mk (π.comp U.subtype) (π (levi m) v) := rfl

/-- Restriction of an intertwiner to the radical. -/
def onRadical (f : π.IntertwiningMap ω) :
    IntertwiningMap (π.comp U.subtype) (ω.comp U.subtype) where
  __ := f.toLinearMap
  isIntertwining' u := f.isIntertwining' u

/-- Action of normalized restriction on morphisms, with Levi equivariance. -/
def normalizedMap (f : π.IntertwiningMap ω) :
    IntertwiningMap (normalized U levi d π) (normalized U levi d ω) where
  __ := Coinvariants.map _ _ (onRadical U f)
  isIntertwining' m := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ z
    simp only [LinearMap.comp_apply, normalized_mk, Coinvariants.map_mk, map_smul]
    change (d m : ℂ) • Coinvariants.mk (ω.comp U.subtype) (f (π (levi m) v)) =
      (d m : ℂ) • Coinvariants.mk (ω.comp U.subtype) (ω (levi m) (f v))
    rw [IntertwiningMap.isIntertwining]

theorem normalizedMap_id :
    normalizedMap U levi d (IntertwiningMap.id π) = IntertwiningMap.id _ := by
  apply IntertwiningMap.ext
  apply Coinvariants.hom_ext
  rfl

theorem normalizedMap_comp (f : π.IntertwiningMap ω) (g : ω.IntertwiningMap η) :
    normalizedMap U levi d (g.comp f) =
      (normalizedMap U levi d g).comp (normalizedMap U levi d f) := by
  apply IntertwiningMap.ext
  apply Coinvariants.hom_ext
  rfl

variable [TopologicalSpace P] [IsTopologicalGroup P]

omit [IsTopologicalGroup P] in
theorem normalized_smooth [TopologicalSpace M] [IsTopologicalGroup M] (h : Smooth π)
    (hl : Continuous levi) (hd : ∃ D : OpenSubgroup M, ∀ m ∈ D, d m = 1) :
    Smooth (normalized U levi d π) := by
  intro z
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ z
  obtain ⟨D, hD⟩ := hd
  obtain ⟨K, hK⟩ := h v
  refine ⟨D ⊓ OpenSubgroup.comap levi hl K, fun m hm => ?_⟩
  rw [normalized_mk, hD m hm.1, hK (levi m) hm.2, Units.val_one, one_smul]

/-- Exactness of normalized Jacquet restriction on smooth short exact sequences. -/
theorem normalized_exact (E : Exhaustion U ι)
    (h : Smooth π) (k : Smooth ω) (l : Smooth η)
    (f : π.IntertwiningMap ω) (g : ω.IntertwiningMap η)
    (hf : Function.Injective f) (he : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (normalizedMap U levi d f) ∧
    Function.Exact (normalizedMap U levi d f) (normalizedMap U levi d g) ∧
    Function.Surjective (normalizedMap U levi d g) :=
  ⟨coinvariants_injective E (h.restrict U) (k.restrict U) (onRadical U f) hf,
    coinvariants_exact E (k.restrict U) (l.restrict U) (onRadical U f) (onRadical U g) he,
    coinvariants_surjective (onRadical U g) hg⟩

end Parabolic
end LanglandsAutomorphic.TateAndAdjoint.Jacquet
