
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.FourierWhittaker
import Mathlib.RepresentationTheory.Basic

/-! Genericity and uniqueness up to scalar. Restricted pure tensors have
finite differences, even when the set of places is infinite. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open MeasureTheory Function

variable {F Q G U : Type*} [Field F] [AddCommGroup Q] [TopologicalSpace Q]
  [MeasurableSpace Q] [Group G] {μ : Measure Q} {A : Frame F Q G μ}
  [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G U}

structure Realization (A : Frame F Q G μ) (ρ : Representation ℂ G U) where
  form : U →ₗ[ℂ] (G → ℂ)
  faithful : Injective form
  cusp : ∀ u, Cusp A (form u)
  right : ∀ g u x, form (ρ g u) x = form u (x * g)

def Covariant (A : Frame F Q G μ) (ρ : Representation ℂ G U) (ℓ : U →ₗ[ℂ] ℂ) : Prop :=
  ∀ (x : Q) (γ : G), γ ∈ A.rat → (∀ y, A.n y * γ = γ * A.n y) →
    ∀ u, ℓ (ρ (γ * A.n x) u) = A.psi x * ℓ u

namespace Realization
variable [IsTopologicalAddGroup Q] [CompactSpace Q] [BorelSpace Q]
  [IsProbabilityMeasure μ] (R : Realization A ρ)

theorem integrable (u : U) :
    Integrable (fun x => profile A (R.form u) 1 x * A.psi (-x)) μ :=
  (((R.cusp u).smooth 1).continuous.mul
    ((A.dual.lc 1).continuous.comp continuous_neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def functional : U →ₗ[ℂ] ℂ where
  toFun u := whittaker A (R.form u) 1
  map_add' u v := by
    simp only [whittaker, profile, map_add, Pi.add_apply, add_mul]
    exact integral_add (R.integrable u) (R.integrable v)
  map_smul' c u := by
    simp only [whittaker, profile, map_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc, integral_const_mul, RingHom.id_apply]

theorem translate (u : U) (g : G) :
    R.functional (ρ g u) = whittaker A (R.form u) g := by
  simp only [functional, LinearMap.coe_mk, AddHom.coe_mk, whittaker, profile, R.right, mul_one]

variable [MeasurableAdd Q] [μ.IsAddLeftInvariant]

theorem covariant : Covariant A ρ R.functional := by
  intro x γ hγ hc u
  rw [R.translate]
  change _ = A.psi x * whittaker A (R.form u) 1
  rw [← (R.cusp u).equivariant, mul_one]
  apply integral_congr_ae
  filter_upwards with y
  unfold profile
  rw [← mul_assoc, hc, mul_assoc, (R.cusp u).left γ hγ]

theorem generic [Nontrivial U] : R.functional ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  obtain ⟨g, hg⟩ := (R.cusp u).generic ((map_ne_zero_iff R.form R.faithful).mpr hu)
  intro h
  apply hg
  rw [← R.translate, h]
  rfl

end Realization

variable {V : Type*} [DecidableEq V] {P : V → Type*}
  [∀ v, AddCommGroup (P v)] [∀ v, Module ℂ (P v)]

/-- Local Whittaker spaces are submodules of local linear duals.
The slice condition expresses the compatibility of local unipotent actions
with the global action on a pure tensor. -/
structure TensorData (A : Frame F Q G μ) (ρ : Representation ℂ G U)
    (P : V → Type*) [∀ v, AddCommGroup (P v)] [∀ v, Module ℂ (P v)] where
  pure : (∀ v, P v) → U
  admissible : Set (∀ v, P v)
  span : Submodule.span ℂ (pure '' admissible) = ⊤
  finite : ∀ r ∈ admissible, ∀ s ∈ admissible, ∃ S : Finset V, ∀ v ∉ S, r v = s v
  stable : ∀ r ∈ admissible, ∀ v x, update r v x ∈ admissible
  slice : ∀ (_ : ∀ v, P v) (v : V), P v →ₗ[ℂ] U
  evaluate : ∀ r ∈ admissible, ∀ v x, slice r v x = pure (update r v x)
  model : ∀ v, Submodule ℂ (P v →ₗ[ℂ] ℂ)
  restrict : ∀ ℓ, Covariant A ρ ℓ → ∀ r ∈ admissible, ∀ v, ℓ.comp (slice r v) ∈ model v

def LocalUnique (T : TensorData A ρ P) : Prop :=
  ∀ v, ∀ m ∈ T.model v, m ≠ 0 → ∀ l ∈ T.model v, ∃ c : ℂ, l = c • m

namespace TensorData
variable (T : TensorData A ρ P) (one : LocalUnique T)
  {m l : U →ₗ[ℂ] ℂ} (hm : Covariant A ρ m) (hl : Covariant A ρ l)
include one hm hl

theorem propagate {r : ∀ v, P v} (hr : r ∈ T.admissible) (hn : m (T.pure r) ≠ 0)
    (hz : l (T.pure r) = 0) (S : Finset V) :
    ∀ s ∈ T.admissible, (∀ v ∉ S, r v = s v) → l (T.pure s) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro s _ he
    rw [← show r = s from funext fun v => he v (by simp), hz]
  | @insert v S hv ih =>
    intro s hs e
    let u := update s v (r v)
    have hu := T.stable s hs v (r v)
    have hu0 : l (T.pure u) = 0 := by
      apply ih u hu
      intro w hw
      by_cases h : w = v
      · subst w; simp [u]
      · rw [show u w = s w from update_of_ne h _ _]
        exact e w (by simp [h, hw])
    have hn' : m.comp (T.slice r v) ≠ 0 := by
      intro he
      apply hn
      have eq := LinearMap.congr_fun he (r v)
      simpa [T.evaluate r hr] using eq
    obtain ⟨c, hc⟩ := one v _ (T.restrict m hm r hr v) hn' _ (T.restrict l hl s hs v)
    have eq := LinearMap.congr_fun hc (r v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, T.evaluate s hs,
      T.evaluate r hr, update_eq_self] at eq
    have hc0 := (mul_eq_zero.mp (eq.symm.trans hu0)).resolve_right hn
    simpa [T.evaluate s hs, hc0] using LinearMap.congr_fun hc (s v)

theorem proportional (hn : m ≠ 0) : ∃ c : ℂ, l = c • m := by
  have hex : ∃ r ∈ T.admissible, m (T.pure r) ≠ 0 := by
    by_contra! he
    apply hn
    apply LinearMap.ext_on T.span
    rintro _ ⟨r, hr, rfl⟩
    exact he r hr
  obtain ⟨r, hr, hmr⟩ := hex
  let c := l (T.pure r) / m (T.pure r)
  let d := l - c • m
  have hd : Covariant A ρ d := by
    intro x γ hγ hc u
    simp only [d, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hl x γ hγ hc,
      hm x γ hγ hc, mul_sub]
    rw [mul_left_comm c]
  have h0 : d (T.pure r) = 0 := by
    simp [d, c, div_mul_cancel₀ _ hmr]
  refine ⟨c, sub_eq_zero.mp ?_⟩
  apply LinearMap.ext_on T.span
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨S, hS⟩ := T.finite r hr s hs
  exact T.propagate one hm hd hr hmr h0 S s hs hS

end TensorData

theorem whittaker_model_unique [IsTopologicalAddGroup Q] [CompactSpace Q] [BorelSpace Q]
    [IsProbabilityMeasure μ] [MeasurableAdd Q] [μ.IsAddLeftInvariant] [Nontrivial U]
    (R : Realization A ρ) (T : TensorData A ρ P) (h : LocalUnique T) :
    R.functional ≠ 0 ∧ Covariant A ρ R.functional ∧
    ∀ l, Covariant A ρ l → ∃ c : ℂ, l = c • R.functional :=
  ⟨R.generic, R.covariant, fun _ hl => T.proportional h R.covariant hl R.generic⟩

end LanglandsAutomorphic.GL2Global
