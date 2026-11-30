import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Character lines of the split generic Raynaud kernel

Raynaud, *Schémas en groupes de type (p,…,p)*, Proposition 1.2.2, at a
valuation ring over which the generic fibre splits. Evaluation identifies the
generic coordinate algebra of a rank-one finite-field module with functions
on the residue field. We intersect its augmented character line with the
integral lattice, retaining a retraction defined on the whole lattice.
-/

noncomputable section

namespace New.Raynaud

open Module

variable {K : Type*} [Field K] (O : ValuationSubring K)
  {A : Type*} [AddCommGroup A] [Module O A]
  {V : Type*} [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- A line in the generic fibre of a finite free valuation-ring module meets
the integral module in a rank-one summand. The retraction is a coordinate of
the original basis, including when the valuation is nondiscrete. -/
theorem exists_primitive_genericLine {ι : Type*} [Fintype ι]
    (b : Basis ι O A) (j : A →ₗ[O] V) (h : IsBaseChange K j) {w : V} (hw : w ≠ 0) :
    ∃ (v : A) (m : ι), b.coord m v = 1 ∧
      ∀ y : A, j y ∈ Submodule.span K {w} ↔ y = (b.coord m y) • v := by
  classical
  let B := h.basis b
  let c : ι → K := B.equivFun w
  have hn : c ≠ 0 := fun eq ↦ hw (B.equivFun.map_eq_zero_iff.mp eq)
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hc
    exact hn (funext hc)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i ↦ O.valuation (c i))
    ⟨i, Finset.mem_univ _⟩
  have hne : c m ≠ 0 := fun hz ↦ hi (by simpa [hz] using hm i (Finset.mem_univ _))
  choose d hd using fun t ↦ (O.valuation_le_iff (c t) (c m)).mp (hm t (Finset.mem_univ _))
  have hm1 : d m = 1 := Subtype.ext (mul_right_cancel₀ hne (by simpa using hd m))
  let v := b.equivFun.symm d
  have hv t : b.coord t v = d t := congrFun (b.equivFun.apply_symm_apply d) t
  have generic_coord (y : A) (t : ι) : B.equivFun (j y) t = (b.coord t y : K) :=
    h.basis_repr_comp_apply b y t
  have hwv : c m • j v = w := by
    apply B.equivFun.injective
    ext t
    change B.equivFun (c m • j v) t = c t
    rw [map_smul, Pi.smul_apply, generic_coord, hv, smul_eq_mul, mul_comm]
    exact hd t
  refine ⟨v, m, (hv m).trans hm1, fun y ↦ ⟨?_, ?_⟩⟩
  · rintro hy
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
    have coord_eq t : r * c t = (b.coord t y : K) := by
      simpa only [map_smul, Pi.smul_apply, smul_eq_mul, generic_coord] using
        congrArg (fun z ↦ B.equivFun z t) hr
    apply b.equivFun.injective
    funext t
    apply Subtype.ext
    change (b.coord t y : K) = ((b.coord t (b.coord m y • v) : O) : K)
    rw [map_smul, smul_eq_mul, hv]
    change _ = (b.coord m y : K) * (d t : K)
    rw [← coord_eq m, ← coord_eq t,
      mul_assoc, mul_comm (c m), hd]
  · intro hy
    rw [hy, map_smul, ← IsScalarTower.algebraMap_smul K]
    apply Submodule.smul_mem
    exact (Submodule.mem_span_singleton.mpr ⟨(c m)⁻¹, by rw [← hwv, inv_smul_smul₀ hne]⟩)

/-- The augmented character submodule in the integral coordinate algebra,
read on the geometric generic fibre identified with the rank-one F-space F. -/
def augmentationCharacter {F : Type*} [Field F] (j : A →ₗ[O] (F → K)) (χ : MulChar F K) :
    Submodule O A where
  carrier := {y | j y 0 = 0 ∧ ∀ (u : Fˣ) x, j y (u * x) = χ u * j y x}
  zero_mem' := by simp
  add_mem' := by rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩; simp [ha, hb, ea, eb, mul_add]
  smul_mem' := by
    rintro r y ⟨hy, ey⟩
    simp [hy, ey, Algebra.smul_def, mul_left_comm]

theorem mem_augmentationCharacter_iff {F : Type*} [Field F] (j : A →ₗ[O] (F → K))
    (χ : MulChar F K) (y : A) :
    y ∈ augmentationCharacter O j χ ↔ j y ∈ Submodule.span K {(χ : F → K)} := by
  change (j y 0 = 0 ∧ _) ↔ _
  constructor
  · rintro ⟨hz, he⟩
    refine Submodule.mem_span_singleton.mpr ⟨j y 1, funext fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, χ.map_zero, hz]
    · simpa [mul_comm] using (he (Units.mk0 x hx) 1).symm
  · intro hy
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
    rw [← hr]
    simp [χ.map_zero, map_mul, mul_left_comm]

/-- Proposition 1.2.2 on the split generic fibre. Each character in the
augmentation algebra, including the trivial one on the nonzero points,
has a primitive integral generator and a retraction on the whole algebra. -/
theorem exists_augmentationCharacter_generator {F : Type*} [Field F]
    [Module.Free O A] [Module.Finite O A] (j : A →ₗ[O] (F → K))
    (h : IsBaseChange K j) (χ : MulChar F K) :
    ∃ (v : A) (l : A →ₗ[O] O), l v = 1 ∧
      ∀ y, y ∈ augmentationCharacter O j χ ↔ y = l y • v := by
  have hn : (χ : F → K) ≠ 0 := fun eq ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun eq 1)
  obtain ⟨v, i, hi, hv⟩ := exists_primitive_genericLine O (Module.Free.chooseBasis O A) j h hn
  exact ⟨v, _, hi, fun y ↦ (mem_augmentationCharacter_iff O j χ y).trans (hv y)⟩

section Kernel

open TensorProduct

variable {F : Type*} [Field F] [Fintype F] {C : Type*} [CommRing C]
  [Algebra O C] [Module.Flat O C] [Module.Finite O C]

/-- For a finite flat algebra of rank q, evaluation at q distinct geometric
points splits the generic fibre. Distinct algebra homomorphisms are linearly
independent, and their number is the full dimension of the dual. -/
theorem isBaseChange_eval_points (O : Type*) [CommRing O] [IsLocalRing O]
    {K C : Type*} [Field K] [CommRing C] [Algebra O K] [Algebra O C] [Module.Flat O C]
    [Module.Finite O C] {I : Type*} [Fintype I] [Nonempty I] (pt : I ↪ (C →ₐ[O] K))
    (rank : finrank O C = Fintype.card I) :
    IsBaseChange K (LinearMap.pi fun x ↦ (pt x).toLinearMap) := by
  let := Module.free_of_flat_of_isLocalRing (R := O) (P := C)
  let B := K ⊗[O] C
  have : Module.Finite K B := inferInstanceAs (Module.Finite K (K ⊗[O] C))
  let pts (x : I) : B →ₐ[K] K := AlgHom.liftEquiv O K C K (pt x)
  have hi : Function.Injective pts := (AlgHom.liftEquiv O K C K).injective.comp pt.injective
  have lin := (linearIndependent_algHom_toLinearMap K B K).comp pts hi
  have dim : Fintype.card I = finrank K (Dual K B) := by
    rw [Subspace.dual_finrank_eq, ← rank, Module.finrank_baseChange]
  let b := basisOfLinearIndependentOfCardEqFinrank lin dim
  let e : B ≃ₗ[K] (I → K) := (Module.evalEquiv K B).trans (b.constr K).symm
  apply IsBaseChange.of_equiv e
  intro y
  funext x
  change ((b.constr K).symm (Module.evalEquiv K B (1 ⊗ₜ[O] y))) x = pt x y
  change (b x) (1 ⊗ₜ[O] y) = _
  simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, Function.comp_apply]
  change (1 : K) • pt x y = pt x y
  exact one_smul _ _

/-- The character generator on the coordinate ring of a split rank-q kernel,
using just the q distinct points. No choice of eigenbasis, Fourier projector
or presentation of the algebra is required. -/
theorem exists_kernelCharacter_generator (pt : F ↪ (C →ₐ[O] K))
    (rank : finrank O C = Fintype.card F) (χ : MulChar F K) :
    ∃ (v : C) (l : C →ₗ[O] O), l v = 1 ∧ ∀ y,
      (pt 0 y = 0 ∧ ∀ (u : Fˣ) x, pt (u * x) y = χ u * pt x y) ↔ y = l y • v := by
  let := Module.free_of_flat_of_isLocalRing (R := O) (P := C)
  exact exists_augmentationCharacter_generator O _ (isBaseChange_eval_points O pt rank) χ

omit [Field F] in
/-- A dense family of all q distinct geometric points determines the integral
rank. Cartier density supplies the separation assumption for a finite flat
kernel in characteristic zero. -/
theorem finrank_eq_card_of_separates (pt : F ↪ (C →ₐ[O] K))
    (separates : ∀ c : C, c ≠ 0 → ∃ x, pt x c ≠ 0) :
    finrank O C = Fintype.card F := by
  classical
  let := Module.free_of_flat_of_isLocalRing (R := O) (P := C)
  let b := Module.Free.chooseBasis O C
  let j := LinearMap.pi fun x ↦ (pt x).toLinearMap
  have inj : Function.Injective j := LinearMap.ker_eq_bot.mp <|
    LinearMap.ker_eq_bot'.mpr fun c hc ↦ by
      by_contra hn
      obtain ⟨x, hx⟩ := separates c hn
      exact hx (congrFun hc x)
  have lin := (b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr inj)).localization K
    (nonZeroDivisors O)
  have hl := lin.fintype_card_le_finrank
  rw [← finrank_eq_card_basis b, finrank_fintype_fun_eq_card] at hl
  let B := K ⊗[O] C
  let pts (x : F) := AlgHom.liftEquiv O K C K (pt x)
  have hli := (linearIndependent_algHom_toLinearMap K B K).comp pts
    ((AlgHom.liftEquiv O K C K).injective.comp pt.injective)
  exact hl.antisymm (by simpa only [Subspace.dual_finrank_eq, B, finrank_baseChange] using
    hli.fintype_card_le_finrank)

/-- On the physical kernel algebra, a scalar endomorphism has the expected
integral eigenspace if it multiplies the generic point labels. The origin
reading is the augmentation, so the unit character gives the augmentation
line as well. -/
theorem exists_integral_eigen_generator (pt : F ↪ (C →ₐ[O] K))
    (separates : ∀ c : C, c ≠ 0 → ∃ x, pt x c ≠ 0)
    (ε : C →ₐ[O] O) (origin : ∀ y, pt 0 y = (ε y : K))
    (act : Fˣ → C →ₐ[O] C) (action : ∀ u x y, pt x (act u y) = pt (u * x) y)
    (χ : MulChar F O) :
    ∃ (v : C) (l : C →ₗ[O] O), l v = 1 ∧ ∀ y,
      (ε y = 0 ∧ ∀ u : Fˣ, act u y = χ u • y) ↔ y = l y • v := by
  obtain ⟨v, l, hv, he⟩ := exists_kernelCharacter_generator O pt
    (finrank_eq_card_of_separates O pt separates) (χ.ringHomComp (algebraMap O K))
  have detect {a b : C} (h : ∀ x, pt x a = pt x b) : a = b := by
    by_contra ne
    obtain ⟨x, hx⟩ := separates _ (sub_ne_zero.mpr ne)
    exact hx (by simp [h x])
  refine ⟨v, l, hv, fun y ↦ ?_⟩
  rw [← he]
  constructor
  · rintro ⟨hz, hy⟩
    refine ⟨by simp [origin, hz], fun u x ↦ ?_⟩
    rw [← action, hy, map_smul]
    rfl
  · rintro ⟨hz, hy⟩
    refine ⟨Subtype.ext (by simpa [origin] using hz), fun u ↦ detect fun x ↦ ?_⟩
    rw [action, hy, map_smul]
    rfl

/-- A split generator with its membership criterion gives a basis in the
submodule type already used by a caller. -/
theorem basis_of_split_generator {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (W : Submodule R M) (v : M) (l : M →ₗ[R] R) (hv : l v = 1)
    (hmem : ∀ y, y ∈ W ↔ y = l y • v) : Nonempty (Basis Unit R W) := by
  let e : W ≃ₗ[R] R :=
    { (l.comp W.subtype) with
      invFun r := ⟨r • v, W.smul_mem r ((hmem v).mpr (by rw [hv, one_smul]))⟩
      left_inv y := Subtype.ext ((hmem y.val).mp y.property).symm
      right_inv r := by simp [hv] }
  exact ⟨(Basis.singleton Unit R).map e.symm⟩

/-- Rank-one basis in the receiving character-component type. The membership
criterion lets a caller use its own definition of the augmented eigenspace. -/
theorem exists_integral_eigen_basis (pt : F ↪ (C →ₐ[O] K))
    (separates : ∀ c : C, c ≠ 0 → ∃ x, pt x c ≠ 0)
    (ε : C →ₐ[O] O) (origin : ∀ y, pt 0 y = (ε y : K))
    (act : Fˣ → C →ₐ[O] C) (action : ∀ u x y, pt x (act u y) = pt (u * x) y)
    (χ : MulChar F O) (W : Submodule O C)
    (mem : ∀ y, y ∈ W ↔ ε y = 0 ∧ ∀ u : Fˣ, act u y = χ u • y) :
    Nonempty (Basis Unit O W) := by
  obtain ⟨v, l, hv, he⟩ := exists_integral_eigen_generator O pt separates ε origin act action χ
  have hmem (y : C) : y ∈ W ↔ y = l y • v := (mem y).trans (he y)
  exact basis_of_split_generator W v l hv hmem

end Kernel

end New.Raynaud
