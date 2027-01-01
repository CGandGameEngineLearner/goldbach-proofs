import Mathlib
import Conjectures.LanglandsBridges.DanusSmoothCompactAverage
open scoped InnerProductSpace
namespace US

theorem average {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) (hc : IsCompact (K : Set G))
    (hl : ∀ x : V, IsLocallyConstant (fun g => ρ g x))
    (hn : ∀ g : G, ∀ x : V, ‖ρ g x‖ = ‖x‖) :
    ∃ A : Module.End ℂ V, (∀ x : V, ∃ F : Finset V,
        (F : Set V) = Set.range (fun k : K => ρ k.val x) ∧
        A x = (F.card : ℂ)⁻¹ • ∑ y ∈ F, y) ∧
      (∀ x g, g ∈ K → ρ g (A x) = A x) ∧
      (∀ x, (∀ g ∈ K, ρ g x = x) → A x = x) ∧
      (∀ x y, (∀ g ∈ K, ρ g y = y) → inner ℂ (A x) y = inner ℂ x y) ∧
      (∀ T : Module.End ℂ V, (∀ h, Commute T (ρ h)) → ∀ x, T (A x) = A (T x)) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let π : Representation ℂ K V := ρ.comp K.subtype
  have hl' (v : V) : IsLocallyConstant (fun g : K => π g v) :=
    (hl v).comp_continuous continuous_subtype_val
  obtain ⟨hf,A,_,havg,hleft,hfix,_,hcom⟩ :=
    Conjectures.LanglandsBridges.DanusSmoothCompactAverage K V π hl'
  refine ⟨A,?_,?_,?_,?_,?_⟩
  · exact fun x => ⟨(hf x).toFinset,(hf x).coe_toFinset,havg x (hf x)⟩
  · intro x a ha
    exact DFunLike.congr_fun (hleft ⟨a,ha⟩).2 x
  · intro x hx
    exact (hfix x).mpr (fun a => hx a.val a.property)
  · intro x y hy
    let F := (hf x).toFinset
    have hp : F.Nonempty := ⟨π 1 x,(hf x).mem_toFinset.mpr ⟨1,rfl⟩⟩
    have hnz : (F.card : ℂ) ≠ 0 := by exact_mod_cast hp.card_pos.ne'
    have hsum : (∑ z ∈ F, inner ℂ z y) = ∑ _z ∈ F, inner ℂ x y := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨g,rfl⟩ := (hf x).mem_toFinset.mp hz
      let L : V →ₗᵢ[ℂ] V := ⟨ρ g.val, hn g.val⟩
      have h : inner ℂ (ρ g.val x) (ρ g.val y) = inner ℂ x y := L.inner_map_map x y
      rw [hy _ g.property] at h
      exact h
    rw [havg x (hf x), inner_smul_left, sum_inner, hsum, Finset.sum_const, nsmul_eq_mul,
      map_inv₀, map_natCast, inv_mul_cancel_left₀ hnz]
  · intro T hT x
    exact DFunLike.congr_fun (hcom T (fun g => hT g.val)).eq x

end US
