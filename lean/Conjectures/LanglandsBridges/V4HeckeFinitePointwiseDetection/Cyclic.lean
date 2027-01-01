import Mathlib
namespace HFD.Cyclic
variable {A : Type} [Group A]

def T (a : A) (f : A → ℂ) (x : A) := f (x*a)
def Z (f : A → ℂ) := Submodule.span ℂ (Set.range (fun a => T a f))

theorem Tmul (a b : A) (f : A → ℂ) : T (a*b) f = T a (T b f) := by
  funext x
  simp [T,mul_assoc]

theorem Tone (f : A → ℂ) : T 1 f = f := by funext x; simp [T]

theorem stable (f : A → ℂ) (h : A → ℂ) (hh : h ∈ Z f) (a : A) : T a h ∈ Z f := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,rfl⟩ := hx
    exact Submodule.subset_span ⟨a*b,Tmul _ _ _⟩
  | zero => exact (Z f).zero_mem
  | add x y _ _ hx hy => exact (Z f).add_mem hx hy
  | smul c x _ hx => exact (Z f).smul_mem c hx

theorem memZ (f : A → ℂ) : f ∈ Z f :=
  Submodule.subset_span ⟨1,Tone _⟩

theorem Zle {f h : A → ℂ} (hh : h∈Z f) : Z h ≤ Z f := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  exact stable f h hh a

theorem rational (rat : A → Prop) (f : A → ℂ)
    (hr : ∀ a, rat a → ∀ x, f (a*x) = f x)
    (h) (hh : h ∈ Z f) : ∀ a, rat a → ∀ x, h (a*x) = h x := by
  intro a ha x
  induction hh using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,rfl⟩ := hy
    change f (a*x*b) = f (x*b)
    rw [mul_assoc,hr a ha]
  | zero => rfl
  | add x y _ _ hx hy => exact congrArg₂ (· + ·) hx hy
  | smul c x _ hx => exact congrArg (c • ·) hx

theorem smooth [TopologicalSpace A] [IsTopologicalGroup A] (D : Subgroup A) (ho : IsOpen (D : Set A))
    (f : A → ℂ) (hf : ∀ a∈D, T a f=f) (h) (hh : h∈Z f) :
    IsLocallyConstant (fun a => T a h) := by
  have hs : IsLocallyConstant (fun a => T a f) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    have hp := ho.preimage (continuous_const.mul continuous_id : Continuous (fun b : A => a⁻¹ * b))
    filter_upwards [hp.mem_nhds (show a ∈ (fun b : A => a⁻¹ * b) ⁻¹' (D : Set A) by simp)] with b hb
    calc
      T b f = T (a * (a⁻¹ * b)) f := by rw [mul_inv_cancel_left]
      _ = T a f := by rw [Tmul,hf (a⁻¹ * b) hb]
  induction hh using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,rfl⟩ := hy
    simpa only [Function.comp_def,Tmul] using
      hs.comp_continuous (f := fun a : A => a * b) (continuous_id.mul continuous_const)
  | zero => exact IsLocallyConstant.const (0 : A → ℂ)
  | add x y _ _ hx hy => exact hx.comp₂ hy (· + ·)
  | smul c x _ hx => exact hx.comp (c • ·)

theorem level [TopologicalSpace A] (h : A → ℂ)
    (hs : IsLocallyConstant (fun a => T a h)) (J : ℕ → Subgroup A)
    (hJ : ∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) :
    ∃ t, ∀ a∈J t, T a h=h := by
  let L : Subgroup A :=
    { carrier := {a | T a h=h}
      one_mem' := Tone h
      mul_mem' := by
        intro a b ha hb
        change T a h=h at ha
        change T b h=h at hb
        change T (a*b) h=h
        rw [Tmul,hb,ha]
      inv_mem' := by
        intro a ha
        change T a h=h at ha
        change T a⁻¹ h=h
        exact (congrArg (T a⁻¹) ha).symm.trans (by rw [← Tmul,inv_mul_cancel,Tone]) }
  obtain ⟨t,ht⟩ := hJ L (hs.isOpen_fiber h)
  exact ⟨t,fun a ha => ht ha⟩

end HFD.Cyclic