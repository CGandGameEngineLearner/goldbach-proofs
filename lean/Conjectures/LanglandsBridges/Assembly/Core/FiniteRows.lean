import Conjectures.LanglandsBridges.Assembly.Core.ChartChecks
open LiuPairCount LiuMass LiuTrace
open scoped Classical
noncomputable section
namespace LiuAssembly

theorem combineFinite {I J : Type} {Y : Type*} (B : J → Y → Prop) (A : I → Y → Prop)
    (localProof : ∀ i, ∃ T : Finset J, ∀ y, (∀ j ∈ T, B j y) → A i y) (S : Finset I) :
    ∃ T : Finset J, ∀ y, (∀ j ∈ T, B j y) → ∀ i ∈ S, A i y := by
  choose t ht using localProof
  exact ⟨S.biUnion t,fun y hy i hi => ht i y fun j hj =>
    hy j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)⟩

variable {G I P : Type} [Group G] (Γ M : Subgroup G) [TopologicalSpace G] [IsTopologicalGroup G]
  (D : P → RadicalData Γ) (ho : IsOpen (M : Set G))
  (c : I → ℂ) (n : I → ℕ) (b : ∀ i, Fin (n i) → G)

theorem finiteRow (z : (P ⊕ I) × G) :
    ∃ W : Finset G, ∀ f h : Q Γ M → ℂ, (∀ x ∈ W, f (cls Γ M x) = h (cls Γ M x)) →
      scalarCheck Γ M D ho c n b f z → scalarCheck Γ M D ho c n b h z := by
  rcases z with ⟨p|i,g⟩
  · let d := D p
    let := d.indexType M g ho
    refine ⟨Finset.univ.image (fun x : d.cover ⧸ d.atLevel M g => x.out.val.val * g),?_⟩
    intro f h he hf
    simp only [scalarCheck,RadicalData.average] at hf ⊢
    refine Eq.trans ?_ hf
    congr 1
    exact Finset.sum_congr rfl fun x hx => (he _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)).symm
  · refine ⟨insert g (Finset.univ.image (fun j => g * b i j)),?_⟩
    intro f h he hf
    simp only [scalarCheck] at hf ⊢
    rw [← he g (Finset.mem_insert_self _ _),← hf]
    exact Finset.sum_congr rfl fun j hj =>
      (he _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,hj,rfl⟩))).symm

theorem collapsedAverage (p : P) (g : G)
    (orb : ∀ u : (D p).period.N, u.val * g ∈ DoubleCoset.doubleCoset g Γ M)
    (f : Q Γ M → ℂ) :
    (D p).average M ho (fun x => f (cls Γ M x)) g = f (cls Γ M g) := by
  rw [(D p).average_eq M ho (fun x => f (cls Γ M x)) (liftLevel Γ M ho f).property
    (fun k hk x => congrArg f (cr Γ M k hk x))]
  have he : (D p).period.integrand (fun x => f (cls Γ M x)) g =
      (D p).period.integrand (fun _ => f (cls Γ M g)) g := by
    funext x
    obtain ⟨γ,hγ,k,hk,hx⟩ := DoubleCoset.mem_doubleCoset.mp (orb x.out⁻¹)
    change x.out.val⁻¹ * g = γ * g * k at hx
    change f (cls Γ M (x.out.val⁻¹ * g)) = f (cls Γ M g)
    rw [hx,cr Γ M k hk,cl Γ M γ hγ]
  unfold Period.term
  rw [he]
  exact (D p).period.term_constant _ _
end LiuAssembly
#print axioms LiuAssembly.finiteRow
#print axioms LiuAssembly.collapsedAverage
