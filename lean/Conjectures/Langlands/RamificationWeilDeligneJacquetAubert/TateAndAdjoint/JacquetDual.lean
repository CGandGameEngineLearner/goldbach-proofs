
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetAverage
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The smooth contragredient

The standing local hypothesis is the existence of one compact open subgroup.
Averaging an algebraic extension makes it smooth while preserving its restriction.
This proves exactness without any finite-dimensionality hypothesis.
-/

noncomputable section
open Representation
namespace LanglandsAutomorphic.TateAndAdjoint.Jacquet

variable {G V W X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G W} {σ : Representation ℂ G X}

def HasCompactOpen (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ K : OpenSubgroup G, IsCompact (K : Set G)

/-- The subspace of smooth vectors of a possibly nonsmooth representation. -/
def smoothPart (π : Representation ℂ G V) : Submodule ℂ V :=
  { carrier := {v | ∃ K : OpenSubgroup G, ∀ g ∈ K, π g v = v},
    zero_mem' := ⟨⊤, fun _ _ => map_zero _⟩, add_mem' := by
      rintro v w ⟨K, hv⟩ ⟨J, hw⟩
      exact ⟨K ⊓ J, fun g hg => by rw [map_add, hv g hg.1, hw g hg.2]⟩,
    smul_mem' := by
      rintro c v ⟨K, hv⟩
      exact ⟨K, fun g hg => by rw [map_smul, hv g hg]⟩ }

theorem compact_fix (hG : HasCompactOpen G) {v : V} (hv : v ∈ smoothPart ρ) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ g ∈ K, ρ g v = v := by
  obtain ⟨U, hu⟩ := hv
  obtain ⟨K, hk⟩ := hG
  exact ⟨K ⊓ U, hk.inter_right U.isClosed, fun g hg => hu g hg.2⟩

theorem smoothPart_stable (π : Representation ℂ G V) (a : G) :
    smoothPart π ≤ (smoothPart π).comap (π a) := by
  rintro v ⟨K, hv⟩
  let f : G →* G := (MulAut.conj a⁻¹).toMonoidHom
  have hf : Continuous f :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨OpenSubgroup.comap f hf K, fun g hg => ?_⟩
  have he : a * f g = g * a := by
    change a * (a⁻¹ * g * (a⁻¹)⁻¹) = _
    rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]
  rw [← mul_apply_eq_comp, ← map_mul, ← he, map_mul, mul_apply_eq_comp, hv (f g) hg]

/-- Action of G on the smooth part of the algebraic dual. -/
def contra (π : Representation ℂ G V) : Representation ℂ G (smoothPart π.dual) :=
  π.dual.subrepresentation _ (smoothPart_stable π.dual)

theorem contra_smooth (π : Representation ℂ G V) : Smooth (contra π) := by
  rintro ⟨φ, K, hK⟩
  exact ⟨K, fun g hg => Subtype.ext (hK g hg)⟩

theorem contra_apply (g : G) (φ : smoothPart ρ.dual) (v : V) :
    (contra ρ g φ).val v = φ.val (ρ g⁻¹ v) := rfl

omit [IsTopologicalGroup G] in
theorem dual_fixed_iff (K : OpenSubgroup G) (φ : Module.Dual ℂ V) :
    (∀ g ∈ K, ρ.dual g φ = φ) ↔ ∀ g ∈ K, ∀ v, φ (ρ g v) = φ v := by
  constructor
  · intro h g hg v
    have he := DFunLike.congr_fun (h _ (K.inv_mem hg)) v
    change φ (ρ (g⁻¹)⁻¹ v) = φ v at he
    rwa [inv_inv] at he
  · intro h g hg
    exact LinearMap.ext (h _ (K.inv_mem hg))

theorem dual_fixed (hG : HasCompactOpen G) (φ : smoothPart ρ.dual) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ g ∈ K, ∀ v, φ.val (ρ g v) = φ.val v := by
  obtain ⟨K, hc, hk⟩ := compact_fix hG φ.property
  exact ⟨K, hc, (dual_fixed_iff K _).mp hk⟩

omit [IsTopologicalGroup G] in
theorem smooth_of_fixed {φ : Module.Dual ℂ V} (K : OpenSubgroup G)
    (h : ∀ g ∈ K, ∀ v, φ (ρ g v) = φ v) : φ ∈ smoothPart ρ.dual :=
  ⟨K, (dual_fixed_iff K φ).mpr h⟩

omit [IsTopologicalGroup G] in
theorem transpose_smooth (f : ρ.IntertwiningMap τ) (φ : smoothPart τ.dual) :
    f.toLinearMap.dualMap φ.val ∈ smoothPart ρ.dual := by
  obtain ⟨K, hk⟩ := φ.property
  refine smooth_of_fixed K fun g hg v => ?_
  change φ.val (f (ρ g v)) = φ.val (f v)
  rw [IntertwiningMap.isIntertwining]
  exact (dual_fixed_iff K _).mp hk g hg (f v)

/-- Pullback of smooth forms, as an intertwiner. -/
def pull (f : ρ.IntertwiningMap τ) : IntertwiningMap (contra τ) (contra ρ) where
  toLinearMap := LinearMap.codRestrict _
    (f.toLinearMap.dualMap ∘ₗ (smoothPart τ.dual).subtype) (transpose_smooth f)
  isIntertwining' g := by
    refine LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun v => ?_)
    change φ.val (τ g⁻¹ (f v)) = φ.val (f (ρ g⁻¹ v))
    rw [IntertwiningMap.isIntertwining]

theorem pull_apply (f : ρ.IntertwiningMap τ) (φ : smoothPart τ.dual) (v : V) :
    (pull f φ).val v = φ.val (f v) := rfl

theorem pull_injective (f : ρ.IntertwiningMap τ) (hf : Function.Surjective f) :
    Function.Injective (pull f) := by
  intro φ ψ e
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨v, rfl⟩ := hf w
  exact congrArg (fun y : smoothPart ρ.dual => y.val v) e

/-- A functional obtained by projecting the input to K-fixed vectors is smooth. -/
def averagedForm (h : Smooth ρ) (K : OpenSubgroup G) (hc : IsCompact (K : Set G))
    (ψ : Module.Dual ℂ V) : smoothPart ρ.dual :=
  ⟨ψ ∘ₗ project h K.toSubgroup hc, smooth_of_fixed K fun g hg v => by
    simp only [LinearMap.comp_apply, project_translate h (K := K.toSubgroup) hc v g hg]⟩

theorem pull_surjective (hG : HasCompactOpen G) (h : Smooth ρ) (k : Smooth τ)
    (f : ρ.IntertwiningMap τ) (hf : Function.Injective f) :
    Function.Surjective (pull f) := by
  intro φ
  obtain ⟨K, hc, hk⟩ := dual_fixed hG φ
  obtain ⟨r, hr⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have e (v : V) : r (f v) = v := DFunLike.congr_fun hr v
  refine ⟨averagedForm k K hc (φ.val ∘ₗ r), Subtype.ext (LinearMap.ext fun v => ?_)⟩
  change φ.val (r (project k K.toSubgroup hc (f v))) = φ.val v
  rw [← map_project h k f, e]
  exact project_const h (K := K.toSubgroup) hc _ _ _ (fun g hg => hk g hg v)

omit [IsTopologicalGroup G] in
/-- Descent along a quotient intertwiner. If the pullback is smooth, so is the form. -/
theorem descend_smooth (g : τ.IntertwiningMap σ) (hg : Function.Surjective g)
    (φ : smoothPart τ.dual) (ψ : Module.Dual ℂ X) (e : ∀ w, ψ (g w) = φ.val w) :
    ψ ∈ smoothPart σ.dual := by
  obtain ⟨K, hk⟩ := φ.property
  refine smooth_of_fixed K fun x hx z => ?_
  obtain ⟨w, rfl⟩ := hg z
  rw [← IntertwiningMap.isIntertwining, e, e]
  exact (dual_fixed_iff K _).mp hk x hx w

theorem pull_exact (f : ρ.IntertwiningMap τ) (g : τ.IntertwiningMap σ)
    (he : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (pull g) (pull f) := by
  intro φ
  constructor
  · intro h
    obtain ⟨r, hr⟩ := g.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
    have e (x : X) : g (r x) = x := DFunLike.congr_fun hr x
    have hψ (w : W) : (φ.val ∘ₗ r) (g w) = φ.val w := by
      obtain ⟨v, hv⟩ := (he (r (g w) - w)).mp (by rw [map_sub, e, sub_self])
      have h0 : φ.val (f v) = 0 := congrArg (fun y : smoothPart ρ.dual => y.val v) h
      rwa [hv, map_sub, sub_eq_zero] at h0
    exact ⟨⟨_, descend_smooth g hg φ _ hψ⟩, Subtype.ext (LinearMap.ext hψ)⟩
  · rintro ⟨ψ, rfl⟩
    refine Subtype.ext (LinearMap.ext fun v => ?_)
    rw [pull_apply, pull_apply, he.apply_apply_eq_zero, map_zero]
    rfl

/-- Exactness of the smooth contragredient for all smooth representations. -/
theorem contra_exact (hG : HasCompactOpen G) (h : Smooth ρ) (k : Smooth τ)
    (f : ρ.IntertwiningMap τ) (g : τ.IntertwiningMap σ)
    (hf : Function.Injective f) (he : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (pull g) ∧ Function.Exact (pull g) (pull f) ∧
      Function.Surjective (pull f) :=
  ⟨pull_injective g hg, pull_exact f g he hg, pull_surjective hG h k f hf⟩

end LanglandsAutomorphic.TateAndAdjoint.Jacquet
