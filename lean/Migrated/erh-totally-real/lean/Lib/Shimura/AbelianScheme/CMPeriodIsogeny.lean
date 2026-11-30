import Lib.Shimura.AbelianScheme.CMPeriodIdeals
import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-! # Maps between complex point groups induced by commensurable CM periods -/

noncomputable section
namespace ERH.CMReduction

open NumberField Module New
variable {E J : Type} [Field E] [NumberField E] [Fintype J]
    (φ : J → E →+* ℂ) (dim : finrank ℚ E = 2 * Fintype.card J)

private theorem rankLattice (L : Submodule ℤ (J → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    finrank ℤ L = 2 * Fintype.card J := by
  rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card]

include dim in
/-- Two such lattices admit a diagonal isogeny in each direction. The
composites are the same positive integer multiplication and all coordinates
are taken in the original CM type. -/
theorem exists_period_isogeny (L₁ L₂ : Submodule ℤ (J → ℂ)) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (stable₁ : ∀ (a : 𝓞 E) (z : L₁), (fun i ↦ φ i (a : E) * z.val i) ∈ L₁)
    (stable₂ : ∀ (a : 𝓞 E) (z : L₂), (fun i ↦ φ i (a : E) * z.val i) ∈ L₂) :
    ∃ (c d : J → ℂ) (m : ℕ), 0 < m ∧ (∀ i, c i * d i = m) ∧
      (∀ x : L₁, (fun i ↦ c i * x.val i) ∈ L₂) ∧
      ∀ y : L₂, (fun i ↦ d i * y.val i) ∈ L₁ := by
  have pick (L : Submodule ℤ (J → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L] : ∃ x : L, x ≠ 0 := by
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ℤ)
      ((rankLattice L).trans dim.symm ▸ Module.finrank_pos (R := ℚ) (M := E))
    exact exists_ne 0
  obtain ⟨x,hx⟩ := pick L₁
  obtain ⟨y,hy⟩ := pick L₂
  obtain ⟨ux,n,hn,h₁⟩ := Periods.finiteIndex_period φ dim L₁ stable₁ x hx
  obtain ⟨uy,k,hk,h₂⟩ := Periods.finiteIndex_period φ dim L₂ stable₂ y hy
  refine ⟨fun i ↦ n * y.val i / x.val i, fun i ↦ k * x.val i / y.val i, n * k,
    Nat.mul_pos hn hk, fun i ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · push_cast
    field_simp [ux i, uy i]
  · obtain ⟨a,ha⟩ := h₁ z
    convert stable₂ a y using 1
    funext i
    field_simp [ux i]
    linear_combination y.val i * ha i
  · obtain ⟨a,ha⟩ := h₂ z
    convert stable₁ a x using 1
    funext i
    field_simp [uy i]
    linear_combination x.val i * ha i



open AlgebraicGeometry CategoryTheory MonoidalCategory

variable {A B : Over (Spec (.of ℂ))} [AddObj A] [AddObj B]

private theorem lift_diagonal (u : Uniformisation A (J → ℂ)) (v : Uniformisation B (J → ℂ))
    (c : J → ℂ) (lat : ∀ x : u.lattice, (fun i ↦ c i * x.val i) ∈ v.lattice) :
    ∃ f : ComplexPoint A →+ ComplexPoint B,
      ∀ z, f (u.expMap z) = v.expMap (fun i ↦ c i * z i) := by
  let diag : (J → ℂ) →+ (J → ℂ) := AddMonoidHom.mk' (fun z i ↦ c i * z i)
    (fun x y ↦ funext fun i ↦ mul_add _ _ _)
  let g := v.expMap.comp diag
  have kill : u.expMap.ker ≤ g.ker := fun z hz ↦ (v.eq_zero_iff _).mp (lat ⟨z,(u.eq_zero_iff _).mpr hz⟩)
  exact ⟨u.expMap.liftOfSurjective u.surjective ⟨g,kill⟩,
    fun z ↦ u.expMap.liftOfRightInverse_comp_apply _ _ _ z⟩

include dim in
/-- The ordered action on the two exponentials gives surjective order-linear maps
of complex points. Their diagonal lifts are holomorphic and both composites are
the same positive multiplication, so each kernel lies in finite division points. -/
theorem exists_complexPoint_isogenies [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (u : Uniformisation A (J → ℂ)) (v : Uniformisation B (J → ℂ))
    (du : ∀ (a : 𝓞 E) z, u.expMap (fun i ↦ φ i (a : E) * z i) = a • u.expMap z)
    (dv : ∀ (a : 𝓞 E) z, v.expMap (fun i ↦ φ i (a : E) * z i) = a • v.expMap z) :
    ∃ (f : ComplexPoint A →ₗ[𝓞 E] ComplexPoint B) (g : ComplexPoint B →ₗ[𝓞 E] ComplexPoint A)
      (c d : J → ℂ) (m : ℕ), 0 < m ∧ (∀ i, c i * d i = m) ∧
      (∀ z, f (u.expMap z) = v.expMap (fun i ↦ c i * z i)) ∧
      (∀ z, g (v.expMap z) = u.expMap (fun i ↦ d i * z i)) ∧
      (∀ x, g (f x) = m • x) ∧ (∀ y, f (g y) = m • y) ∧
      Function.Surjective f ∧ Function.Surjective g := by
  have stable {C : Over (Spec (.of ℂ))} [AddObj C] [ModuleObj (𝓞 E) C]
      (w : Uniformisation C (J → ℂ))
      (hw : ∀ (a : 𝓞 E) z, w.expMap (fun i ↦ φ i (a : E) * z i) = a • w.expMap z)
      (a : 𝓞 E) (z : w.lattice) : (fun i ↦ φ i (a : E) * z.val i) ∈ w.lattice := by
    rw [w.eq_zero_iff, hw, (w.eq_zero_iff _).mp z.property, smul_zero]
  obtain ⟨c,d,m,hm,hcd,hc,hd⟩ := exists_period_isogeny φ dim u.lattice v.lattice (stable u du) (stable v dv)
  obtain ⟨f,hf⟩ := lift_diagonal u v c hc
  obtain ⟨g,hg⟩ := lift_diagonal v u d hd
  have scalar {X Y : Over (Spec (.of ℂ))} [AddObj X] [AddObj Y] [ModuleObj (𝓞 E) X] [ModuleObj (𝓞 E) Y]
      (s : Uniformisation X (J → ℂ)) (t : Uniformisation Y (J → ℂ))
      (hs : ∀ (a : 𝓞 E) z, s.expMap (fun i ↦ φ i (a : E) * z i) = a • s.expMap z)
      (ht : ∀ (a : 𝓞 E) z, t.expMap (fun i ↦ φ i (a : E) * z i) = a • t.expMap z)
      (l : ComplexPoint X →+ ComplexPoint Y) (b : J → ℂ)
      (hl : ∀ z, l (s.expMap z) = t.expMap (fun i ↦ b i * z i)) :
      ∀ (a : 𝓞 E) x, l (a • x) = a • l x := by
    intro a x
    obtain ⟨z,rfl⟩ := s.surjective x
    rw [← hs, hl, hl, ← ht]
    exact congrArg t.expMap (funext fun i ↦ mul_left_comm ..)
  let F : ComplexPoint A →ₗ[𝓞 E] ComplexPoint B := { f with map_smul' := scalar u v du dv f c hf }
  let G : ComplexPoint B →ₗ[𝓞 E] ComplexPoint A := { g with map_smul' := scalar v u dv du g d hg }
  refine ⟨F,G,c,d,m,hm,hcd,hf,hg,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := u.surjective x
    change g (f _) = _
    rw [hf,hg,← map_nsmul]
    exact congrArg u.expMap (funext fun i ↦ by simp [← mul_assoc, mul_comm (d i) (c i), hcd, nsmul_eq_mul])
  · intro y
    obtain ⟨z,rfl⟩ := v.surjective y
    change f (g _) = _
    rw [hg,hf,← map_nsmul]
    exact congrArg v.expMap (funext fun i ↦ by simp [← mul_assoc, hcd, nsmul_eq_mul])
  · intro y
    obtain ⟨z,rfl⟩ := v.surjective y
    refine ⟨u.expMap (fun i ↦ z i / c i), (hf _).trans (congrArg v.expMap (funext fun i ↦ ?_))⟩
    have h := left_ne_zero_of_mul ((hcd i).trans_ne (Nat.cast_ne_zero.mpr hm.ne'))
    field_simp
  · intro x
    obtain ⟨z,rfl⟩ := u.surjective x
    refine ⟨v.expMap (fun i ↦ z i / d i), (hg _).trans (congrArg u.expMap (funext fun i ↦ ?_))⟩
    have h := right_ne_zero_of_mul ((hcd i).trans_ne (Nat.cast_ne_zero.mpr hm.ne'))
    field_simp

end ERH.CMReduction
