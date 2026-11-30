import Lib.CM.Integrality.RaynaudCharacterDescent
import Lib.Shimura.CongruenceRelation.KernelReduction

/-! # Augmentation characters of a finite flat isogeny kernel

The rank-one generic torsion labels are points of the given kernel.
Cartier density makes their readings separate the integral coordinate ring.
An ambient endomorphism preserving the kernel acts on that very ring.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry New.Variety New specOver CategoryTheory.Over

namespace New.Raynaud

variable (O : Type) [CommRing O] [IsDomain O] [ValuationRing O]
  {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra O K] [FaithfulSMul O K]
  {A : Over (Spec (CommRingCat.of O))} [AddObj A]
  {φ : A ⟶ A} [IsAdditive φ] [Flat φ.left]
  {S : CommAlgCat O} {ι : specOver O S ⟶ A}

/-- Evaluation of an algebra homomorphism is precisely a generic point of the
kernel; the inverse factors that point through the kernel's closed immersion. -/
def kernelPointEquiv (ker : IsFiniteKernelRing φ S ι) :
    (S →ₐ[O] K) ≃ {x : specOver O K ⟶ A // x ≫ φ = 0} := by
  have := ker.isClosedImmersion
  have := mono_of_mono_left ι
  refine Equiv.ofBijective (fun t ↦ ⟨specOver.map t ≫ ι, by simp [ker.comp_eq_zero]⟩) ⟨?_, ?_⟩
  · intro a b h
    apply map_bijective.injective
    exact (cancel_mono ι).1 (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := ker.exists_comp_eq x hx
    obtain ⟨o, rfl⟩ := map_bijective.surjective z
    exact ⟨o, Subtype.ext hz⟩

open TensorProduct

omit [FaithfulSMul O K] in
/-- The degree of a finite flat coset equals its number of geometric points.
One uses Cartier density on the base-changed algebra, since an integral point
reading can be injective even when there are too few readings. -/
theorem finrank_eq_card_geometric_points {C : CommAlgCat O} [Module.Finite O C] [Module.Flat O C]
    {j : specOver O C ⟶ A} (hj : Mono j)
    (coset : ∀ {T : Over (Spec (CommRingCat.of O))} (x y z : T ⟶ specOver O C),
      ∃ w : T ⟶ specOver O C, w ≫ j = x ≫ j - y ≫ j + z ≫ j) :
    Module.finrank O C = Nat.card (C →ₐ[O] K) := by
  classical
  let := ValuationRing.isLocalRing O
  let := Module.free_of_flat_of_isLocalRing (R := O) (P := C)
  let B := K ⊗[O] C
  have : Module.Finite K B := inferInstanceAs (Module.Finite K (K ⊗[O] C))
  let := Fintype.ofFinite (B →ₐ[K] K)
  let ev := LinearMap.pi fun f : B →ₐ[K] K ↦ f.toLinearMap
  have inj : Function.Injective ev := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun t ht ↦ by
    by_contra hn
    obtain ⟨f, hf⟩ := New.Variety.cartier_geometric_fibre K hj coset hn
    exact hf (congrFun ht f))
  rw [Nat.card_congr (AlgHom.liftEquiv O K C K), Nat.card_eq_fintype_card,
    ← Module.finrank_baseChange (R := K)]
  change Module.finrank K B = Fintype.card (B →ₐ[K] K)
  apply le_antisymm
  · simpa using LinearMap.finrank_le_finrank_of_injective inj
  · simpa using (linearIndependent_algHom_toLinearMap K B K).fintype_card_le_finrank

/-- Raynaud's hypothesis (**) for this kernel algebra. The augmentation and
all scalar pullbacks are constructed on the integral ring. Each primitive
generator has a retraction on the full ring. -/
theorem exists_kernel_augmentation_generators {F : Type} [Field F] [Fintype F]
    (ker : IsFiniteKernelRing φ S ι)
    (label : F ≃ {x : specOver O K ⟶ A // x ≫ φ = 0}) (h0 : (label 0).val = 0)
    (μ : Fˣ → (A ⟶ A)) (comm : ∀ u, μ u ≫ φ = φ ≫ μ u) [∀ u, IsAdditive (μ u)]
    (label_mul : ∀ u x, (label x).val ≫ μ u = (label (u * x)).val) :
    ∃ (ε : S →ₐ[O] O) (act : Fˣ → S →ₐ[O] S),
      specOver.map ε ≫ ι = 0 ∧ (∀ u, specOver.map (act u) ≫ ι = ι ≫ μ u) ∧
      ∀ χ : MulChar F O, ∃ (v : S) (l : S →ₗ[O] O), l v = 1 ∧ ∀ y,
        (ε y = 0 ∧ ∀ u : Fˣ, act u y = χ u • y) ↔ y = l y • v := by
  have := ker.finite
  have := ker.flat
  have := ker.isClosedImmersion
  have hmono := mono_of_mono_left ι
  let pt := label.trans (kernelPointEquiv O ker).symm
  have hpt (x : F) : specOver.map (pt x) ≫ ι = (label x).val :=
    congrArg Subtype.val ((kernelPointEquiv O ker).apply_symm_apply (label x))
  have rank := finrank_eq_card_geometric_points (K := K) O hmono
    (fun a b d ↦ ker.exists_comp_eq _ (by simp [ker.comp_eq_zero, add_comp, AddGrpObj.sub_comp]))
  rw [← Nat.card_congr pt, Nat.card_eq_fintype_card] at rank
  obtain ⟨z, hz⟩ := ker.exists_comp_eq (0 : specOver O O ⟶ A) (by simp)
  obtain ⟨ε, rfl⟩ := map_bijective.surjective z
  have horiz (u : Fˣ) : (ι ≫ μ u) ≫ φ = 0 := by
    rw [Category.assoc, comm, ← Category.assoc, ker.comp_eq_zero]
    simp
  choose t ht using fun u ↦ ker.exists_comp_eq _ (horiz u)
  choose act ha using fun u ↦ map_bijective.surjective (t u)
  have hact u : specOver.map (act u) ≫ ι = ι ≫ μ u := (ha u) ▸ ht u
  refine ⟨ε, act, hz, hact, fun χ ↦ exists_descended_character_generator pt.toEmbedding rank ε ?_ act ?_ χ⟩
  · have e : pt 0 = (Algebra.ofId O K).comp ε := by
      apply map_bijective.injective
      apply (cancel_mono ι).mp
      rw [hpt, h0, ← specOver.map_comp, Category.assoc, hz]
      simp
    intro y
    exact AlgHom.congr_fun e y
  · intro u x y
    have e : (pt x).comp (act u) = pt (u * x) := by
      apply map_bijective.injective
      apply (cancel_mono ι).mp
      rw [← specOver.map_comp, Category.assoc, hact, ← Category.assoc, hpt, label_mul, hpt]
    exact AlgHom.congr_fun e y

section VectorScheme

open Module

variable {C : CommAlgCat O} [Module.Finite O C] [Module.Flat O C] [AddObj (specOver O C)]

/-- The characteristic-zero case of Raynaud, Proposition 1.2.2 over a valuation
ring. An F-vector group scheme of rank #F has a rank-one geometric F-space of
points; the primitive generator is constructed over the original valuation ring. -/
theorem exists_vectorScheme_character_generator (F : Type) [Field F] [Fintype F]
    [Module F (specOver O K ⟶ specOver O C)] (rank : finrank O C = Fintype.card F)
    (act : Fˣ → C →ₐ[O] C)
    (natural : ∀ u (t : specOver O K ⟶ specOver O C), t ≫ specOver.map (act u) = (u : F) • t) :
    ∃ ε : C →ₐ[O] O, specOver.map ε = 0 ∧ ∀ χ : MulChar F O,
      ∃ (v : C) (l : C →ₗ[O] O), l v = 1 ∧ ∀ y,
        (ε y = 0 ∧ ∀ u : Fˣ, act u y = χ u • y) ↔ y = l y • v := by
  classical
  let T := specOver O K ⟶ specOver O C
  let points : (C →ₐ[O] K) ≃ T := Equiv.ofBijective _ map_bijective
  let := Fintype.ofFinite (C →ₐ[O] K)
  let : Fintype T := Fintype.ofEquiv _ points
  have card := finrank_eq_card_geometric_points (K := K) O (inferInstance : Mono (𝟙 (specOver O C)))
    (fun a b d ↦ ⟨a - b + d, by simp⟩)
  have ht : Fintype.card T = Fintype.card F := by
    rw [← Fintype.card_congr points, ← Nat.card_eq_fintype_card, ← card, rank]
  have dim : finrank F T = 1 := by
    apply Nat.pow_right_injective (Fintype.one_lt_card (α := F))
    change Fintype.card F ^ finrank F T = Fintype.card F ^ 1
    rw [pow_one, ← Module.card_eq_pow_finrank, ht]
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one dim
  let pt := e.toEquiv.trans points.symm
  have hpt x : specOver.map (pt x) = e x := points.apply_symm_apply (e x)
  obtain ⟨ε, hε⟩ := map_bijective.surjective (0 : specOver O O ⟶ specOver O C)
  refine ⟨ε, hε, fun χ ↦ exists_descended_character_generator pt.toEmbedding rank ε ?_ act ?_ χ⟩
  · have eq : pt 0 = (Algebra.ofId O K).comp ε := by
      apply map_bijective.injective
      rw [hpt, map_zero, ← specOver.map_comp, hε]
      simp
    exact AlgHom.congr_fun eq
  · intro u x y
    have eq : (pt x).comp (act u) = pt (u * x) := by
      apply map_bijective.injective
      rw [← specOver.map_comp, natural, hpt, hpt]
      exact (e.map_smul (u : F) x).symm
    exact AlgHom.congr_fun eq y

/-- Intrinsic form of Raynaud 1.2.2. The functorial F-module structure on the
finite flat group scheme supplies each integral scalar endomorphism. -/
theorem exists_vectorScheme_augmentation_lines [CharZero O] (F : Type) [Field F] [Fintype F]
    [ModuleObj F (specOver O C)] (rank : finrank O C = Fintype.card F) :
    ∃ (ε : C →ₐ[O] O) (act : Fˣ → C →ₐ[O] C), specOver.map ε = 0 ∧
      (∀ u : Fˣ, specOver.map (act u) = (u : F) • 𝟙 (specOver O C)) ∧
      ∀ χ : MulChar F O, ∃ (v : C) (l : C →ₗ[O] O), l v = 1 ∧ ∀ y,
        (ε y = 0 ∧ ∀ u : Fˣ, act u y = χ u • y) ↔ y = l y • v := by
  choose act ha using fun u : Fˣ ↦ specOver.map_bijective.surjective ((u : F) • 𝟙 (specOver O C))
  let L := AlgebraicClosure (FractionRing O)
  have : FaithfulSMul O L := (faithfulSMul_iff_algebraMap_injective O L).mpr
    ((algebraMap (FractionRing O) L).injective.comp (IsFractionRing.injective O (FractionRing O)))
  obtain ⟨ε, he, lines⟩ := exists_vectorScheme_character_generator (K := L) O F rank act fun u t ↦ by
    rw [ha, ModuleObj.comp_smul, Category.comp_id]
  exact ⟨ε, act, he, ha, lines⟩

/-- Raynaud 1974, Proposition 1.2.2, for a rank-q finite flat vector scheme
over a characteristic-zero valuation domain. For each integral character,
return the basis on the caller's augmented character submodule. -/
theorem exists_vectorScheme_character_bases [CharZero O] (F : Type) [Field F] [Fintype F]
    [ModuleObj F (specOver O C)] (rank : finrank O C = Fintype.card F) :
    ∃ (ε : C →ₐ[O] O) (act : Fˣ → C →ₐ[O] C), specOver.map ε = 0 ∧
      (∀ u : Fˣ, specOver.map (act u) = (u : F) • 𝟙 (specOver O C)) ∧
      ∀ (χ : MulChar F O) (W : Submodule O C),
        (∀ y, y ∈ W ↔ ε y = 0 ∧ ∀ u : Fˣ, act u y = χ u • y) → Nonempty (Basis Unit O W) := by
  obtain ⟨ε, act, he, ha, lines⟩ := exists_vectorScheme_augmentation_lines O F rank
  refine ⟨ε, act, he, ha, fun χ W mem ↦ ?_⟩
  obtain ⟨v, l, hv, hy⟩ := lines χ
  exact basis_of_split_generator W v l hv fun y ↦ (mem y).trans (hy y)

end VectorScheme

end New.Raynaud
