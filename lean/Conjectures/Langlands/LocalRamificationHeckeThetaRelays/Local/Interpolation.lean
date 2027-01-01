import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Bernstein

namespace LanglandsBCKit.LocalInterfaces

/-! Extend a family of prescriptions on smooth generators. A single
linear interpolant on all the fixed inputs at each compact open level
implies that every linear relation is respected. No dimensions enter. -/

noncomputable section
namespace LanglandsBCLocal.Coset

open Representation
variable {G V Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

def Stable (t : Level G → V →ₗ[ℂ] Y) (v : V) (y : Y) : Prop :=
  ∃ J : Level G, ∀ K : Level G, K.val ≤ J.val → t K v = y

namespace Stable

variable {t : Level G → V →ₗ[ℂ] Y} {v w : V} {y z : Y}

theorem unique (h : Stable t v y) (k : Stable t v z) : y = z := by
  obtain ⟨J,hJ⟩ := h
  obtain ⟨K,hK⟩ := k
  exact (hJ (commonLevel J K) inf_le_left).symm.trans (hK _ inf_le_right)

theorem add (h : Stable t v y) (k : Stable t w z) : Stable t (v+w) (y+z) := by
  obtain ⟨J,hJ⟩ := h
  obtain ⟨K,hK⟩ := k
  refine ⟨commonLevel J K,fun L hl => ?_⟩
  rw [map_add, hJ L (le_trans hl inf_le_left), hK L (le_trans hl inf_le_right)]

omit [IsTopologicalGroup G] in
theorem smul (h : Stable t v y) (a : ℂ) : Stable t (a • v) (a • y) := by
  obtain ⟨J,hJ⟩ := h
  exact ⟨J,fun K hk => by rw [map_smul, hJ K hk]⟩

theorem glue (all : ∀ v, ∃ y, Stable t v y) :
    ∃ f : V →ₗ[ℂ] Y, ∀ v y, Stable t v y → f v = y := by
  choose f hf using all
  exact ⟨{ toFun := f
           map_add' := fun v w => (hf _).unique ((hf v).add (hf w))
           map_smul' := fun a v => (hf _).unique ((hf v).smul a) },
    fun v _ h => (hf v).unique h⟩

end Stable

variable {I : Type*} {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {σ : ∀ i, Representation ℂ G (W i)} {ρ : Representation ℂ G V} {τ : Representation ℂ G Y}
  (a : ∀ i, (σ i).IntertwiningMap ρ) (b : ∀ i, (σ i).IntertwiningMap τ)
  (generate : ∀ v : V, v ∈ Submodule.span ℂ {w | ∃ i x, a i x = w})

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include generate in
theorem detectLinear {f g : V →ₗ[ℂ] Y} (h : ∀ i x, f (a i x) = g (a i x)) : f = g := by
  apply LinearMap.ext
  intro v
  induction generate v using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,x,rfl⟩ := hw
    exact h i x
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

include generate in
theorem interpolate (c : Nonempty (Level G)) (smooth : ∀ i, Smooth (σ i))
    (stage : ∀ K : Level G, ∃ t : V →ₗ[ℂ] Y, ∀ i x, (∀ g ∈ K.val, σ i g x = x) →
      t (a i x) = b i x) :
    ∃! f : ρ.IntertwiningMap τ, ∀ i, f.comp (a i) = b i := by
  choose t ht using stage
  obtain ⟨U⟩ := c
  have gen (i : I) (x : W i) : Stable t (a i x) (b i x) := by
    obtain ⟨K,hk,hx⟩ := (smooth i).compactOpen ⟨_,U.property⟩ x
    exact ⟨⟨K,hk⟩,fun L hl => ht _ i x (fun g hg => hx g (hl hg))⟩
  have all (v : V) : ∃ y, Stable t v y := by
    induction generate v using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,x,rfl⟩ := hw
      exact ⟨_,gen i x⟩
    | zero => exact ⟨0,U,fun K _ => map_zero _⟩
    | add v w _ _ hv hw =>
      obtain ⟨_,h⟩ := hv
      obtain ⟨_,k⟩ := hw
      exact ⟨_,h.add k⟩
    | smul c x _ hx =>
      obtain ⟨_,h⟩ := hx
      exact ⟨_,h.smul c⟩
  obtain ⟨f,hf⟩ := Stable.glue all
  have e (i : I) (x : W i) : f (a i x) = b i x := hf _ _ (gen i x)
  have comm (g : G) : f.comp (ρ g) = (τ g).comp f := by
    apply detectLinear a generate
    intro i x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (a i).isIntertwining, e, e,
      (b i).isIntertwining]
  refine ⟨⟨f,comm⟩,fun i => IntertwiningMap.ext (LinearMap.ext (e i)),?_⟩
  intro g hg
  apply IntertwiningMap.ext
  apply detectLinear a generate
  intro i x
  exact (congrArg (fun z => z x) (hg i)).trans (e i x).symm

end LanglandsBCLocal.Coset
end

end LanglandsBCKit.LocalInterfaces
