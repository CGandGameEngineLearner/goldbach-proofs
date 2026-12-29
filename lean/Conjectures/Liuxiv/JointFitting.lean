import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Joint Fitting decomposition for a prescribed system of eigenvalues

The linear step on p. 6, §2 of Jihao Liu, liuxiv:2612.0205v1. The operator
family need not be finite and its characteristic polynomials need not split.
-/

namespace Liuxiv.JointFitting

open Module LinearMap

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]

private theorem commute_projection {A B : Module.End k V}
    (h : IsCompl (ker A) (range A)) (hab : Commute A B) :
    Commute ((ker A).projection (range A) h) B := by
  rw [(Submodule.isIdempotentElem_projection h).commute_iff,
    Submodule.range_projection, Submodule.ker_projection,
    Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule]
  have e (x) : A (B x) = B (A x) := DFunLike.congr_fun hab.eq x
  constructor
  · intro x hx
    change A (B x) = 0
    rw [e, mem_ker.mp hx, map_zero]
  · rintro _ ⟨x, rfl⟩
    exact ⟨B x, e x⟩

variable [FiniteDimensional k V]

/-- Commuting endomorphisms with complementary kernel and range have a simultaneous
splitting. Minimize the rank of a map that fixes the joint kernel modulo the sum of
the ranges. Postcomposing with any one canonical projection cannot lower that rank. -/
theorem isCompl_joint_kernel (A : I → Module.End k V)
    (hc : ∀ i j, Commute (A i) (A j)) (hd : ∀ i, IsCompl (ker (A i)) (range (A i))) :
    IsCompl (⨅ i, ker (A i)) (⨆ i, range (A i)) := by
  classical
  let M := ⨅ i, ker (A i)
  let N := ⨆ i, range (A i)
  let good (f : Module.End k V) := (∀ i, Commute (A i) f) ∧
    (∀ x ∈ M, f x = x) ∧ ∀ x, x - f x ∈ N
  have h : ∃ n : ℕ, ∃ f, good f ∧ finrank k (range f) = n :=
    ⟨_, 1, ⟨fun _ => Commute.one_right _, fun _ _ => rfl, fun x => by simp⟩, rfl⟩
  obtain ⟨f, ⟨cf, fix, rem⟩, hf⟩ := Nat.find_spec h
  have img : range f ≤ M := by
    apply le_iInf
    intro i
    let p := (ker (A i)).projection (range (A i)) (hd i)
    have pg : good (p * f) := by
      refine ⟨fun j => ((commute_projection (hd i) (hc i j)).symm).mul_right (cf j), ?_, ?_⟩
      · intro x hx
        change p (f x) = x
        rw [fix x hx]
        exact Submodule.projection_apply_of_mem_left (hd i) ((Submodule.mem_iInf _).mp hx i)
      · intro x
        have hm : f x - p (f x) ∈ N :=
          (le_iSup (fun j => range (A j)) i) (Submodule.sub_projection_mem (hd i) (f x))
        exact (sub_add_sub_cancel x (f x) (p (f x))) ▸ N.add_mem (rem x) hm
    have less : range (p * f) ≤ range f := by
      rw [(commute_projection (hd i) (cf i)).eq]
      exact LinearMap.range_comp_le_range p f
    have eq := Submodule.eq_of_le_of_finrank_le less
      (hf.trans_le (Nat.find_min' h ⟨p * f, pg, rfl⟩))
    rw [← eq]
    rintro _ ⟨x, rfl⟩
    exact Submodule.projection_apply_mem (hd i) (f x)
  have annih : N ≤ ker f := by
    apply iSup_le
    intro i
    rintro _ ⟨x, rfl⟩
    have eq : f (A i x) = A i (f x) := DFunLike.congr_fun (cf i).eq.symm x
    exact eq.trans (mem_ker.mp ((Submodule.mem_iInf _).mp (img ⟨x, rfl⟩) i))
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact (fix x hx).symm.trans (mem_ker.mp (annih hy))
  · rw [codisjoint_iff_le_sup]
    intro x _
    exact Submodule.mem_sup.mpr ⟨f x, img ⟨x, rfl⟩, x - f x, rem x, add_sub_cancel _ _⟩

/-- Joint primary component and complementary sum for a single, specified label. -/
theorem isCompl_shift_pow (T : I → Module.End k V)
    (hc : ∀ i j, Commute (T i) (T j)) (μ : I → k) :
    IsCompl (⨅ i, ker ((T i - μ i • 1) ^ finrank k V))
      (⨆ i, range ((T i - μ i • 1) ^ finrank k V)) := by
  apply isCompl_joint_kernel
  · intro i j
    apply Commute.pow_pow
    exact ((hc i j).sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  · intro i
    apply IsCompl.symm
    apply (Submodule.isCompl_iff_disjoint _ _ (finrank_range_add_finrank_ker _).ge).mpr
    simpa only [Module.End.genEigenrange_nat, Module.End.genEigenspace_nat] using
      (T i).generalized_eigenvec_disjoint_range_ker (μ i)

/-- The canonical projector onto the joint primary component. -/
noncomputable def projector (T : I → Module.End k V)
    (hc : ∀ i j, Commute (T i) (T j)) (μ : I → k) : Module.End k V :=
  Submodule.projection _ _ (isCompl_shift_pow T hc μ)

variable (T : I → Module.End k V) (hc : ∀ i j, Commute (T i) (T j)) (μ : I → k)

theorem shift_pow_projector (i : I) (x : V) :
    ((T i - μ i • 1) ^ finrank k V) (projector T hc μ x) = 0 :=
  mem_ker.mp ((Submodule.mem_iInf _).mp
    (Submodule.projection_apply_mem (isCompl_shift_pow T hc μ) x) i)

theorem projector_eq_self {x : V} (hx : ∀ i, ∃ n : ℕ, ((T i - μ i • 1) ^ n) x = 0) :
    projector T hc μ x = x := by
  apply Submodule.projection_apply_of_mem_left (isCompl_shift_pow T hc μ)
  rw [Submodule.mem_iInf]
  intro i
  obtain ⟨n, hn⟩ := hx i
  exact Module.End.ker_pow_le_ker_pow_finrank _ n (mem_ker.mpr hn)

private theorem stable_range (f : Module.End k V) (m : ℕ) :
    range (f ^ finrank k V) ≤ range (f ^ m) := by
  have e := f.ker_pow_eq_ker_pow_finrank_of_le (show finrank k V ≤ finrank k V + m by omega)
  have h := finrank_range_add_finrank_ker (f ^ (finrank k V + m))
  rw [e] at h
  have r : range (f ^ (finrank k V + m)) = range (f ^ finrank k V) := by
    apply Submodule.eq_of_le_of_finrank_eq _ (Nat.add_right_cancel
      (h.trans (finrank_range_add_finrank_ker (f ^ finrank k V)).symm))
    rw [pow_add]
    exact range_comp_le_range _ _
  rw [← r, Nat.add_comm, pow_add]
  exact range_comp_le_range _ _

variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- The two spaces need not have the same dimension. The map need not be invertible. -/
theorem projector_natural (S : I → Module.End k W)
    (hs : ∀ i j, Commute (S i) (S j)) (L : V →ₗ[k] W)
    (hL : ∀ i x, L (T i x) = S i (L x)) (x : V) :
    L (projector T hc μ x) = projector S hs μ (L x) := by
  have hpow (i : I) (m : ℕ) (y : V) :
      L (((T i - μ i • 1) ^ m) y) = ((S i - μ i • 1) ^ m) (L y) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ' (S i - _), mul_apply_eq_comp, mul_apply_eq_comp,
        LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        one_apply_eq_self, one_apply_eq_self, map_sub, map_smul, hL, ih]
  have left : projector S hs μ (L (projector T hc μ x)) = L (projector T hc μ x) := by
    apply projector_eq_self
    exact fun i => ⟨finrank k V, by rw [← hpow, shift_pow_projector, map_zero]⟩
  have right : (⨆ i, range ((T i - μ i • 1) ^ finrank k V)) ≤
      ker ((projector S hs μ).comp L) := by
    apply iSup_le
    intro i y hy
    obtain ⟨z, rfl⟩ := stable_range (T i - μ i • 1) (finrank k W) hy
    rw [mem_ker, LinearMap.comp_apply, hpow]
    exact Submodule.projection_apply_of_mem_right (isCompl_shift_pow S hs μ)
      ((le_iSup (fun j => range ((S j - μ j • 1) ^ finrank k W)) i) ⟨L z, rfl⟩)
  have hx : x - projector T hc μ x ∈ ker ((projector S hs μ).comp L) :=
    right (Submodule.sub_projection_mem (isCompl_shift_pow T hc μ) x)
  rw [mem_ker, LinearMap.comp_apply, map_sub, map_sub, left, sub_eq_zero] at hx
  exact hx.symm

/-- Every left eigenfunctional with the chosen label sees exactly the original value. -/
theorem pair_projector (ℓ : V →ₗ[k] k) (hℓ : ∀ i x, ℓ (T i x) = μ i * ℓ x) (x : V) :
    ℓ (projector T hc μ x) = ℓ x := by
  let S : I → Module.End k k := fun i => μ i • 1
  have hs (i j) : Commute (S i) (S j) :=
    ((Commute.one_left (1 : Module.End k k)).smul_left (μ i)).smul_right (μ j)
  rw [projector_natural T hc μ S hs ℓ hℓ]
  exact projector_eq_self S hs μ (fun _ => ⟨1, by simp [S]⟩)

end Liuxiv.JointFitting
