import Mathlib
namespace HSS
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

def F (D : Subgroup A) : Submodule ℂ (A → ℂ) :=
  Submodule.ofLinearComb {f | ∀ a∈D, T a f = f} ⟨0,fun _ _ => rfl⟩ (by
    intro x hx y hy a b k hk
    change a • T k x + b • T k y = _
    rw [hx k hk, hy k hk])

def fixed (D : Subgroup A) (f : A → ℂ) := Z f ⊓ F D

def av (r : A → Finset A) (f : A → ℂ) (g x : A) := ∑ a ∈ r g, f (x*a*g)
def col (r : A → Finset A) (f : A → ℂ) := Submodule.span ℂ (Set.range (av r f))

theorem col_le (r : A → Finset A) (f : A → ℂ) : col r f ≤ Z f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have h : av r f g = ∑ a ∈ r g, T (a*g) f := by
    funext x
    simp only [av,Finset.sum_apply,T,mul_assoc]
  rw [h]
  exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨a*g,rfl⟩

theorem col_fin (d : ℕ) (v : A → A → ℂ) (p : A → Fin d → ℂ) (u : Fin d → A → ℂ)
    (h : ∀ x g, v g x = ∑ j, p x j * u j g) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) ∧
    ∀ x g : Fin (d+1) → A, (Matrix.of fun i j => v (g j) (x i)).det = 0 := by
  classical
  constructor
  · let b := fun j : Fin d => fun x : A => p x j
    haveI := Module.Finite.span_of_finite ℂ (Set.finite_range b)
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range b))
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have e : v g = ∑ j, u j g • b j := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b,h,mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · intro x g
    let P := Matrix.of fun i j => p (x i) j
    let U := Matrix.of fun i j => u i (g j)
    have he : (Matrix.of fun i j => v (g j) (x i)) = P * U := by
      ext i j
      exact h (x i) (g j)
    rw [he]
    by_contra hn
    have hle := (Matrix.rank_mul_le_left P U).trans P.rank_le_card_width
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)),
      Fintype.card_fin, Fintype.card_fin] at hle
    omega
end HSS