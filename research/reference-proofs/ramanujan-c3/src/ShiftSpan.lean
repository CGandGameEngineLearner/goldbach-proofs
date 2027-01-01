import LevelCompatibility
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
noncomputable section
variable {A I : Type} [Group A]

def rightMove : A →* End ℂ (I → A → ℂ) where
  toFun a := { toFun := fun f i g => f i (g*a)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => funext fun i => funext fun g => by
    change f i (g*1) = f i g
    rw [mul_one]
  map_mul' a b := LinearMap.ext fun f => funext fun i => funext fun g => by
    change f i (g*(a*b)) = f i (g*a*b)
    rw [mul_assoc]

variable [TopologicalSpace A] [IsTopologicalGroup A]

def shiftSpan (S : Set (I → A → ℂ)) : Submodule ℂ (I → A → ℂ) :=
  Submodule.span ℂ {f | ∃ a, ∃ x ∈ S, rightMove a x = f}

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem shift_stable (S : Set (I → A → ℂ)) (a : A) (x : I → A → ℂ)
    (hx : x ∈ shiftSpan S) : rightMove a x ∈ shiftSpan S := by
  induction hx using Submodule.span_induction with
  | mem f h =>
    obtain ⟨b,y,hy,rfl⟩ := h
    exact Submodule.subset_span ⟨a*b,y,hy,by rw [map_mul,mul_apply_eq_comp]⟩
  | zero => simp
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [map_smul];exact Submodule.smul_mem _ c h

def LocallyFixed (f : I → A → ℂ) : Prop :=
  ∃ U : Set A, IsOpen U ∧ 1 ∈ U ∧ ∀ a ∈ U, rightMove a f = f

theorem shift_fixed (S : Set (I → A → ℂ)) (h : ∀ f ∈ S, LocallyFixed f)
    (x : I → A → ℂ) (hx : x ∈ shiftSpan S) : LocallyFixed x := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,by simp⟩
  | smul c x _ ih =>
    obtain ⟨u,hu,e,f⟩ := ih
    exact ⟨u,hu,e,fun a ha => by rw [map_smul,f a ha]⟩
  | add x y _ _ ix iy =>
    obtain ⟨u,hu,e,f⟩ := ix
    obtain ⟨v,hv,d,g⟩ := iy
    exact ⟨u ∩ v,hu.inter hv,⟨e,d⟩,fun a ha => by rw [map_add,f a ha.1,g a ha.2]⟩
  | mem f hf =>
    obtain ⟨b,y,hy,rfl⟩ := hf
    obtain ⟨u,hu,e,g⟩ := h y hy
    refine ⟨(fun a => b⁻¹*a*b) ⁻¹' u,hu.preimage (by fun_prop),by simpa using e,?_⟩
    intro a ha
    have he := congrArg (rightMove b) (g (b⁻¹*a*b) ha)
    rw [← mul_apply_eq_comp,← map_mul,← mul_assoc,mul_inv_cancel_left] at he
    rwa [map_mul,mul_apply_eq_comp] at he

theorem fixed_open (x : I → A → ℂ) (h : LocallyFixed x) :
    IsOpen {a : A | rightMove a x = x} := by
  obtain ⟨U,hu,he,hf⟩ := h
  apply isOpen_iff_forall_mem_open.mpr
  intro a ha
  refine ⟨(fun b => a⁻¹*b) ⁻¹' U,?_,hu.preimage (by fun_prop),by simpa using he⟩
  intro b hb
  have e := congrArg (rightMove a) (hf (a⁻¹*b) hb)
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left,show rightMove a x = x from ha] at e
  exact e

def shiftModule (S : Set (I → A → ℂ)) (h : ∀ f ∈ S, LocallyFixed f) : SmoothModule A where
  V := shiftSpan S
  π := blockAction (ρ := rightMove) (L := shiftSpan S) (shift_stable S)
  smooth x := by
    have e : {a : A | blockAction (ρ := rightMove) (L := shiftSpan S) (shift_stable S) a x = x} =
        {a : A | rightMove a x.val = x.val} := by
      ext a
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [e]
    exact fixed_open _ (shift_fixed S h _ x.property)
