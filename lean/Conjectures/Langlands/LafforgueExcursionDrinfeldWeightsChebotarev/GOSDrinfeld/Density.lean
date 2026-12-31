
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Absolute irreducibility of external products

No order or finiteness assumption on the groups. Schur's lemma makes every
linear operator commute with the commutant. Jacobson density then gives the
full endomorphism algebra and this property survives external products.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation Module TensorProduct
open scoped MonoidAlgebra
variable {k G H U V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

def box (ρ : Representation k G U) (σ : Representation k H V) :
    Representation k (G × H) (U ⊗[k] V) :=
  tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))

@[simp] theorem box_apply (ρ : Representation k G U) (σ : Representation k H V)
    (g : G × H) (u : U) (v : V) :
    box ρ σ g (u ⊗ₜ[k] v) = ρ g.1 u ⊗ₜ[k] σ g.2 v := rfl

theorem diagonal (ρ : Representation k G U) (σ : Representation k G V) :
    (box ρ σ).comp ((MonoidHom.id G).prod (MonoidHom.id G)) = tprod ρ σ := rfl

theorem box_swap (ρ : Representation k G U) (σ : Representation k H V)
    (g : G × H) (t : U ⊗[k] V) :
    TensorProduct.comm k U V (box ρ σ g t) =
      box σ ρ g.swap (TensorProduct.comm k U V t) := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h l => simp only [map_add, h, l]

theorem irred_nontrivial (ρ : Representation k G U) [IsIrreducible ρ] : Nontrivial U :=
  IsSimpleModule.nontrivial k[G] ρ.asModule

theorem full_irred (ρ : Representation k G U) [Nontrivial U]
    (full : Function.Surjective ρ.asAlgebraHom) : IsIrreducible ρ := by
  rw [irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨show Nontrivial U from inferInstance, ?_⟩
  intro x hx y
  obtain ⟨d, hd⟩ := Projective.exists_dual_eq_one k (show (x : U) ≠ 0 from hx)
  obtain ⟨a, ha⟩ := full (d.smulRight (y : U))
  refine ⟨a, ?_⟩
  change ρ.asAlgebraHom a x = (y : U)
  rw [ha]
  change d x • y = y
  rw [hd, one_smul]

variable [FiniteDimensional k U] [FiniteDimensional k V] [IsAlgClosed k]

theorem density (ρ : Representation k G U) [IsIrreducible ρ] :
    Function.Surjective ρ.asAlgebraHom := by
  intro f
  let F : End (End k[G] ρ.asModule) ρ.asModule :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro a x
        obtain ⟨c, rfl⟩ :=
          (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective a
        exact f.map_smul c x }
  let b := finBasis k U
  obtain ⟨r, hr⟩ := jacobson_density (R := k[G]) F (Finset.univ.image b)
  refine ⟨r, b.ext fun i => ?_⟩
  exact (hr (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))).symm

omit [FiniteDimensional k U] [FiniteDimensional k V] [IsAlgClosed k] in
theorem tensor_in_image (ρ : Representation k G U) (σ : Representation k H V)
    (a : k[G]) (b : k[H]) :
    ∃ c, (box ρ σ).asAlgebraHom c = TensorProduct.map (ρ.asAlgebraHom a) (σ.asAlgebraHom b) := by
  induction a using MonoidAlgebra.induction_on with
  | add a a' ha ha' =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := ha'
    refine ⟨x + y, ?_⟩
    rw [map_add, hx, hy, map_add]
    ext; simp [add_tmul]
  | smul r a ha =>
    obtain ⟨x, hx⟩ := ha
    refine ⟨r • x, ?_⟩
    rw [map_smul, hx, map_smul]
    ext; simp [TensorProduct.smul_tmul']
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      refine ⟨MonoidAlgebra.of k _ (g, h), ?_⟩
      rw [asAlgebraHom_of, asAlgebraHom_of, asAlgebraHom_of]
      rfl
    | add b b' hb hb' =>
      obtain ⟨x, hx⟩ := hb
      obtain ⟨y, hy⟩ := hb'
      refine ⟨x + y, ?_⟩
      rw [map_add, hx, hy, map_add]
      ext; simp [tmul_add]
    | smul r b hb =>
      obtain ⟨x, hx⟩ := hb
      refine ⟨r • x, ?_⟩
      rw [map_smul, hx, map_smul]
      ext; simp

theorem box_irreducible (ρ : Representation k G U) (σ : Representation k H V)
    [IsIrreducible ρ] [IsIrreducible σ] : IsIrreducible (box ρ σ) := by
  have := irred_nontrivial ρ
  have := irred_nontrivial σ
  have : Nontrivial (U ⊗[k] V) := (finrank_pos_iff (R := k)).mp (by
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos finrank_pos finrank_pos)
  apply full_irred
  intro f
  obtain ⟨t, rfl⟩ := (homTensorHomEquiv k U V U V).surjective f
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
  | tmul f g =>
    obtain ⟨a, rfl⟩ := density ρ f
    obtain ⟨b, rfl⟩ := density σ g
    exact tensor_in_image ρ σ a b

end LanglandsGaloisGeo.GOSDrinfeld
