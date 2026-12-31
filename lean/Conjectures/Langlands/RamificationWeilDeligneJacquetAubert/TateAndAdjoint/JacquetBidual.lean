
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetDual

/-! # Fixed spaces and admissible reflexivity

Restriction identifies the K-fixed part of the smooth dual with the entire
dual of the K-fixed part of V. Applying this twice reduces reflexivity to
ordinary finite-dimensional linear algebra at one compact open subgroup.
-/

noncomputable section
open Representation
namespace LanglandsAutomorphic.TateAndAdjoint.Jacquet

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- K-fixed space. -/
abbrev fixed (π : Representation ℂ G V) (K : OpenSubgroup G) : Submodule ℂ V :=
  Representation.invariants (π.comp K.toSubgroup.subtype)

def Admissible (π : Representation ℂ G V) : Prop :=
  ∀ K : OpenSubgroup G, IsCompact (K : Set G) → FiniteDimensional ℂ (fixed π K)

omit [IsTopologicalGroup G] in
theorem mem_fixed (K : OpenSubgroup G) (v : V) :
    v ∈ fixed ρ K ↔ ∀ g ∈ K, ρ g v = v :=
  ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.property⟩

theorem mem_fixed_contra (K : OpenSubgroup G) (φ : smoothPart ρ.dual) :
    φ ∈ fixed (contra ρ) K ↔ ∀ g ∈ K, ∀ v, φ.val (ρ g v) = φ.val v := by
  rw [mem_fixed, ← dual_fixed_iff]
  exact ⟨fun h g hg => congrArg Subtype.val (h g hg), fun h g hg => Subtype.ext (h g hg)⟩

variable (K : OpenSubgroup G) (hc : IsCompact (K : Set G))

/-- Lift the compact-open average to the space of invariant vectors. -/
def toFixed (h : Smooth ρ) : V →ₗ[ℂ] fixed ρ K :=
  (project h K.toSubgroup hc).codRestrict _ fun v =>
    (mem_fixed K _).mpr (project_fixed h (K := K.toSubgroup) hc v)

theorem toFixed_id (h : Smooth ρ) (v : V) (hv : v ∈ fixed ρ K) :
    (toFixed K hc h v).val = v :=
  project_const h (K := K.toSubgroup) hc LinearMap.id v v ((mem_fixed K v).mp hv)

theorem fixed_eval_average (h : Smooth ρ) (φ : smoothPart ρ.dual)
    (hφ : φ ∈ fixed (contra ρ) K) (v : V) :
    φ.val (toFixed K hc h v).val = φ.val v :=
  project_const h (K := K.toSubgroup) hc φ.val v (φ.val v)
    (fun g hg => (mem_fixed_contra K φ).mp hφ g hg v)

/-- Restriction of invariant forms to the invariant subspace. -/
def restriction (π : Representation ℂ G V) :
    fixed (contra π) K →ₗ[ℂ] Module.Dual ℂ (fixed π K) :=
  (fixed π K).subtype.dualMap ∘ₗ (smoothPart π.dual).subtype ∘ₗ (fixed (contra π) K).subtype

include hc in
theorem restriction_injective (h : Smooth ρ) : Function.Injective (restriction K ρ) := by
  intro φ ψ he
  refine Subtype.ext (Subtype.ext (LinearMap.ext fun v => ?_))
  change φ.val.val v = ψ.val.val v
  rw [← fixed_eval_average K hc h φ.val φ.property v, ← fixed_eval_average K hc h ψ.val ψ.property v]
  exact DFunLike.congr_fun he (toFixed K hc h v)

include hc in
theorem restriction_surjective (h : Smooth ρ) : Function.Surjective (restriction K ρ) := by
  intro ψ
  let φ := ψ ∘ₗ toFixed K hc h
  have he (g : G) (hg : g ∈ K) (v : V) : φ (ρ g v) = φ v := by
    exact congrArg ψ (Subtype.ext (project_translate h (K := K.toSubgroup) hc v g hg))
  let χ : smoothPart ρ.dual := ⟨φ, smooth_of_fixed K he⟩
  refine ⟨⟨χ, (mem_fixed_contra K χ).mpr he⟩, LinearMap.ext fun v => ?_⟩
  exact congrArg ψ (Subtype.ext (toFixed_id K hc h v.val v.property))

/-- Perfect pairing at every compact open level, with no admissibility requirement. -/
def fixedDual (h : Smooth ρ) :
    fixed (contra ρ) K ≃ₗ[ℂ] Module.Dual ℂ (fixed ρ K) :=
  LinearEquiv.ofBijective (restriction K ρ)
    ⟨restriction_injective K hc h, restriction_surjective K hc h⟩

theorem fixedDual_apply (h : Smooth ρ) (φ : fixed (contra ρ) K) (x : fixed ρ K) :
    fixedDual K hc h φ x = φ.val.val x.val := rfl

theorem admissible_contra (h : Smooth ρ) (a : Admissible ρ) : Admissible (contra ρ) := by
  intro L hL
  have := a L hL
  exact Module.Finite.of_surjective (fixedDual L hL h).symm.toLinearMap
    (fixedDual L hL h).symm.surjective

/-- The evaluation pairing with the smooth dual. -/
def pairing (π : Representation ℂ G V) : V →ₗ[ℂ] Module.Dual ℂ (smoothPart π.dual) :=
  (smoothPart π.dual).subtype.dualMap ∘ₗ Module.Dual.eval ℂ V

omit [IsTopologicalGroup G] in
theorem pairing_apply (v : V) (φ : smoothPart ρ.dual) : pairing ρ v φ = φ.val v := rfl

include hc in
theorem fixed_sep_left (h : Smooth ρ) (x : V) (hx : x ∈ fixed ρ K)
    (he : ∀ φ ∈ fixed (contra ρ) K, pairing ρ x φ = 0) : x = 0 := by
  let v : fixed ρ K := ⟨x, hx⟩
  have hv : v = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff ℂ v).mp
    intro ψ
    obtain ⟨φ, rfl⟩ := (fixedDual K hc h).surjective ψ
    exact he φ.val φ.property
  exact congrArg Subtype.val hv

include hc in
theorem fixed_sep_right (h : Smooth ρ) (φ : smoothPart ρ.dual) (hφ : φ ∈ fixed (contra ρ) K)
    (he : ∀ x ∈ fixed ρ K, pairing ρ x φ = 0) : φ = 0 := by
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  change φ.val x = 0
  rw [← fixed_eval_average K hc h φ hφ x]
  exact he _ (toFixed K hc h x).property

theorem smooth_pairing (h : Smooth ρ) (v : V) : pairing ρ v ∈ smoothPart (contra ρ).dual := by
  obtain ⟨L, hl⟩ := h v
  refine smooth_of_fixed L fun g hg φ => ?_
  rw [pairing_apply, pairing_apply, contra_apply, hl _ (L.inv_mem hg)]

/-- The canonical map to the smooth bidual, equivariant by construction. -/
def evaluation (h : Smooth ρ) : IntertwiningMap ρ (contra (contra ρ)) where
  toLinearMap := (pairing ρ).codRestrict _ (smooth_pairing h)
  isIntertwining' g := by
    refine LinearMap.ext fun x => Subtype.ext (LinearMap.ext fun φ => ?_)
    change φ.val (ρ g x) = φ.val (ρ (g⁻¹)⁻¹ x)
    rw [inv_inv]

theorem evaluation_apply (h : Smooth ρ) (v : V) (φ : smoothPart ρ.dual) :
    (evaluation h v).val φ = φ.val v := rfl

theorem evaluation_injective (hG : HasCompactOpen G) (h : Smooth ρ) :
    Function.Injective (evaluation h) := by
  change Function.Injective (evaluation h).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨L, hl, he⟩ := compact_fix (ρ := ρ) (v := x) hG (h x)
  refine fixed_sep_left L hl h x ((mem_fixed L x).mpr he) (fun φ _ => ?_)
  exact congrArg (fun y : smoothPart (contra ρ).dual => y.val φ) hx

theorem evaluation_surjective (hG : HasCompactOpen G) (h : Smooth ρ) (a : Admissible ρ) :
    Function.Surjective (evaluation h) := by
  intro b
  obtain ⟨L, hl, he⟩ := compact_fix hG b.property
  have hb : b ∈ fixed (contra (contra ρ)) L :=
    (mem_fixed _ _).mpr fun g hg => Subtype.ext (he g hg)
  have := a L hl
  let e := fixedDual L hl h
  let y : fixed (contra (contra ρ)) L := ⟨b, hb⟩
  let B := restriction L (contra ρ) y ∘ₗ e.symm.toLinearMap
  obtain ⟨x, hx⟩ := (Module.evalEquiv ℂ (fixed ρ L)).surjective B
  have hX : evaluation h x.val ∈ fixed (contra (contra ρ)) L := by
    refine (mem_fixed _ _).mpr fun g hg => ?_
    rw [← IntertwiningMap.isIntertwining, (mem_fixed L _).mp x.property g hg]
  have hy : (⟨evaluation h x.val, hX⟩ : fixed (contra (contra ρ)) L) = y := by
    apply restriction_injective L hl (contra_smooth ρ)
    refine LinearMap.ext fun φ => ?_
    have hφ := DFunLike.congr_fun hx (e φ)
    change e φ x = restriction L (contra ρ) y (e.symm (e φ)) at hφ
    rw [e.symm_apply_apply] at hφ
    exact hφ
  exact ⟨x.val, congrArg Subtype.val hy⟩

/-- Smooth reflexivity as an isomorphism of representations. -/
def bidual (hG : HasCompactOpen G) (h : Smooth ρ) (a : Admissible ρ) :
    Representation.Equiv ρ (contra (contra ρ)) :=
  Representation.Equiv.mk (LinearEquiv.ofBijective (evaluation h).toLinearMap
    ⟨evaluation_injective hG h, evaluation_surjective hG h a⟩) (evaluation h).isIntertwining'

end LanglandsAutomorphic.TateAndAdjoint.Jacquet
