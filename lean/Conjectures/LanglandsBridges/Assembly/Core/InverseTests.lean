import Conjectures.LanglandsBridges.Assembly.Core.FromPair
import Conjectures.LanglandsBridges.Assembly.LocalComm

open LiuSynthesis
namespace LiuAssembly

lemma finiteKernel {T V : Type} [AddCommGroup V] [Module ℂ V]
    (E : Submodule ℂ V) [FiniteDimensional ℂ E] (H : T → Module.End ℂ V)
    (h : ∀ F : Finset T, ∃ x ∈ E, x ≠ 0 ∧ ∀ j ∈ F, H j x = 0) :
    ∃ x ∈ E, x ≠ 0 ∧ ∀ j, H j x = 0 := by
  classical
  let D (F : Finset T) := E ⊓ ⨅ j ∈ F, LinearMap.ker (H j)
  have mem (F) (x : V) : x ∈ D F ↔ x ∈ E ∧ ∀ j ∈ F, H j x = 0 := by
    simp [D,Submodule.mem_iInf]
  have fin (F) : FiniteDimensional ℂ (D F) :=
    Submodule.finiteDimensional_of_le (show D F ≤ E from inf_le_left)
  obtain ⟨_,hm,hmn⟩ := wellFounded_lt.has_min (Set.range fun F => Module.finrank ℂ (D F))
    (Set.range_nonempty _)
  obtain ⟨F,rfl⟩ := hm
  obtain ⟨x,hx,hne,hj⟩ := h F
  refine ⟨x,hx,hne,fun j => ?_⟩
  have le : D (insert j F) ≤ D F := by
    intro y hy
    rw [mem] at hy ⊢
    exact ⟨hy.1,fun k hk => hy.2 _ (Finset.mem_insert_of_mem hk)⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (le_of_not_gt (hmn _ ⟨insert j F,rfl⟩))
  have hx' : x ∈ D (insert j F) := by rw [eq]; exact (mem _ _).mpr ⟨hx,hj⟩
  exact ((mem _ _).mp hx').2 j (by simp)

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq I] (L : ∀ i, Subgroup (G i))

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, T2Space (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))]
  (U : Set I) (Γ : Subgroup (Adeles G K)) [DiscreteTopology Γ]
  (A : Submodule ℂ (Adeles G K → ℂ))
  (J X : U → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v.val)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (t : ∀ v, X v →* ℂˣ)
  (n m : ∀ v, J v → ℕ)
  (b : ∀ v j, Fin (n v j) → G v.val) (q : ∀ v j, Fin (m v j) → G v.val)


set_option maxHeartbeats 2000000 in
/-- Finite sets of inverse-coset tests may use different nonzero functions.
The ambient space and the level remain fixed. No admissibility, Hecke
commutation, eigenfunctional, or irreducible quotient is assumed. -/
theorem inverseTests
    (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (hleft : ∀ f ∈ A, ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (hright : ∀ f ∈ A, ∀ z, (fun g => f (g * z)) ∈ A)
    (hstar : ∀ f ∈ A, (fun g => star (f g)) ∈ A)
    (hloc : ∀ f ∈ A, IsLocallyConstant f)
    (hmod : ∀ f ∈ A, ∃ C : Set (Adeles G K), IsCompact C ∧
        ∀ g, f g ≠ 0 → ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c)
    (hfinite : ∀ M : Subgroup (Adeles G K), IsOpen (M : Set (Adeles G K)) →
      IsCompact (M : Set (Adeles G K)) →
      ∃ S : Finset (Adeles G K), ∀ f ∈ A, (∀ l ∈ M, ∀ g, f (g * l) = f g) →
        ∀ g, f g ≠ 0 → ∃ s ∈ S, g ∈ DoubleCoset.doubleCoset s Γ M)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (hq : ∀ v j, Reps (K v.val) (a v j)⁻¹ (m v j) (q v j))
    (σ : ∀ v : U, G v.val → G v.val) (hi : ∀ v, Function.Involutive (σ v))
    (hm : ∀ v g h, σ v (g * h) = σ v h * σ v g)
    (hc : ∀ v g, σ v g ∈ DoubleCoset.doubleCoset g (K v.val) (K v.val))
    (htest : ∀ F : Finset (Σ v : U, J v), ∃ f ∈ A, f ≠ 0 ∧
      (∀ i, ∀ k ∈ L i, ∀ g, f (g * RestrictedProduct.mulSingle K i k) = f g) ∧
      ∀ z ∈ F, ∀ g, ∑ i, f (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)) =
        ev z.1 z.2 (t z.1) * f g) :
    ∃ ρ : Representation ℂ (Adeles G K) A, (∀ a f g, (ρ a f).val g = f.val (g * a)) ∧
      Realizes G K U ρ J X a ev t := by
  obtain ⟨ρ,ha,hρ⟩ := occursOfDoubleCosets Γ A hleft hright hloc hmod hfinite
  obtain ⟨E,hE,mem,_⟩ := existsFixedSpace G K U ρ ρ hρ hK hU L hgood hbad
  let H (z : Σ v : U, J v) : Module.End ℂ A :=
    heckeSum G K ρ z.1.val (q z.1 z.2) - ev z.1 z.2 (t z.1) • LinearMap.id
  have HE (z : Σ v : U, J v) (x : A) : H z x = 0 ↔
      ∀ g, ∑ i, x.val (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)) =
        ev z.1 z.2 (t z.1) * x.val g := by
    simp only [H,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      sub_eq_zero, heckeSum_apply, Subtype.ext_iff, funext_iff, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, Pi.smul_apply, Finset.sum_apply,ha,smul_eq_mul]
  have tests (F : Finset (Σ v : U, J v)) : ∃ x ∈ E, x ≠ 0 ∧ ∀ j ∈ F, H j x = 0 := by
    obtain ⟨f,hf,hne,hfix,ht⟩ := htest F
    refine ⟨⟨f,hf⟩,(mem _).mpr ?_,fun h => hne (congrArg Subtype.val h),
      fun j hj => (HE _ _).mpr (ht j hj)⟩
    intro i k hk
    apply Subtype.ext
    funext g
    exact (ha _ _ g).trans (hfix i k hk g)
  obtain ⟨x,hx,hne,he⟩ := finiteKernel E H tests
  obtain ⟨C,hC,hco⟩ := hmod x.val x.property
  refine ⟨ρ,ha,realizeFromPair G K L U Γ A ρ J X a ev t n m b q hK hU hgood hbad
    hleft hstar ha hρ cover hb hq (samePlaceComm G K U ρ J a n b hb σ hi hm hc L hgood)
    x hne ((mem x).mp hx) ⟨C,hC,?_⟩ (fun v j => (HE ⟨v,j⟩ x).mp (he ⟨v,j⟩))⟩
  intro g hg
  obtain ⟨γ,hγ,c,hc',hg'⟩ := hco g hg
  exact ⟨⟨γ,hγ⟩,c,hc',hg'⟩
end LiuAssembly
#print axioms LiuAssembly.inverseTests
