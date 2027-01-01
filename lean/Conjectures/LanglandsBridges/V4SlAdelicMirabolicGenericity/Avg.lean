import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Base

open Matrix
namespace MG
variable {A : Type} [CommRing A] {n : ℕ}

def plus {X : Type} [Add X] (ν : (X → ℂ) →ₗ[ℂ] ℂ) :=
  ν (fun _ => 1) = 1 ∧ ∀ a f, ν (fun x => f (x+a)) = ν f

def shift {X Y : Type} (μ : (X → ℂ) →ₗ[ℂ] ℂ) (u : X → Y) : (Y → ℂ) →ₗ[ℂ] ℂ :=
  { toFun := fun f => μ (fun x => f (u x))
    map_add' := fun f g => map_add μ (f ∘ u) (g ∘ u)
    map_smul' := fun c f => map_smul μ c (f ∘ u) }

def pair {X Y Z : Type} (ν : (Y → ℂ) →ₗ[ℂ] ℂ) (μ : (X → ℂ) →ₗ[ℂ] ℂ)
    (u : X → Y → Z) : (Z → ℂ) →ₗ[ℂ] ℂ :=
  { toFun := fun f => ν (fun y => μ (fun x => f (u x y)))
    map_add' := by
      intro f g
      change ν _ = ν _ + ν _
      rw [← map_add]; congr 1; funext y
      exact map_add μ (fun x => f (u x y)) (fun x => g (u x y))
    map_smul' := by
      intro c f
      change ν _ = c • ν _
      rw [← map_smul]; congr 1; funext y
      exact map_smul μ c (fun x => f (u x y)) }

theorem constM {X : Type} {μ : (X → ℂ) →ₗ[ℂ] ℂ} (h : μ (fun _ => 1) = 1) (c : ℂ) :
    μ (fun _ => c) = c := by
  simpa [h,Pi.smul_def] using map_smul μ c (fun _ => (1 : ℂ))

theorem smulM {X : Type} (μ : (X → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) (f : X → ℂ) :
    μ (fun x => c * f x) = c * μ f := map_smul μ c f

theorem agree {H : Type} [Group H] {S : H → Prop} {μ : (H → ℂ) →ₗ[ℂ] ℂ}
    (h : avg S μ) {f g : H → ℂ} (he : ∀ x, S x → f x = g x) : μ f = μ g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h.2.1 _ (fun x hx => sub_eq_zero.mpr (he x hx))

theorem exch {X Y : Type} (μ : (X → ℂ) →ₗ[ℂ] ℂ) (ν : (Y → ℂ) →ₗ[ℂ] ℂ)
    (H : Y → X → ℂ) (hh : (Set.range H).Finite) :
    μ (fun x => ν (fun y => H y x)) = ν (fun y => μ (H y)) := by
  classical
  let S := hh.toFinset
  let W := fun t y => if H y = t then (1 : ℂ) else 0
  have rep' (x : X) : (fun y => H y x) = ∑ t ∈ S, t x • W t := by
    funext y
    simp [Finset.sum_apply,W,S]
  have rep'' : (fun y => μ (H y)) = ∑ t ∈ S, μ t • W t := by
    funext y
    simp [Finset.sum_apply,W,S]
  rw [rep'',map_sum]
  have ee : (fun x => ν (fun y => H y x)) = ∑ t ∈ S, ν (W t) • t := by
    funext x
    rw [rep',map_sum,Finset.sum_apply]
    simp [mul_comm]
  rw [ee,map_sum]
  simp [mul_comm]

theorem finRan {F : Type} [Field F] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]
    {Y : Type} (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (H : A → Y) (hr : ∀ x a, H (x+algebraMap F A a) = H x)
    (hs : ∃ B : Set A, IsOpen B ∧ 0 ∈ B ∧ ∀ x, ∀ a ∈ B, H (x+a) = H x) :
    (Set.range H).Finite := by
  obtain ⟨B,hB,h0,h⟩ := hs
  obtain ⟨C,hC,hr'⟩ := hc
  haveI := isCompact_iff_compactSpace.mp hC
  have hl : IsLocallyConstant H := by
    intro S
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨(fun y => y-x) ⁻¹' B, fun y hy => ?_, hB.preimage (by fun_prop), by simpa⟩
    have he := h x (y-x) hy
    rw [add_sub_cancel] at he
    exact (show H y ∈ S by rw [he]; exact hx)
  refine (show  IsLocallyConstant (fun c : C => H c.val) from fun S => (hl S).preimage continuous_subtype_val).range_finite.subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := hr' x
  exact ⟨⟨_,ha⟩, by simpa using (hr (x-algebraMap F A a) a).symm⟩
end MG