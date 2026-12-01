import Lib.General.Geometry.LineBundleExtension
import Lib.Shimura.AbelianScheme.CubePerfAndSeesaw

/-! # Realizing rational sections of a line bundle on an integral scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace New.WeakNeron.TorsionPolarization
open RationalUnits CubePerf

variable {X : Scheme.{0}} [IsIntegral X] {ι : Type}

/-- Rational coefficients in the local rings, satisfying the transition identities at the
generic point, give a global section with those exact coefficients. -/
theorem exists_sec_of_rational_coefficients (L : LineBundle X ι) (r : ι → X.functionField)
    (hr : ∀ i, ∀ x ∈ L.opens i, r i ∈ localSubring x)
    (hc : ∀ i j (h : genericPoint X ∈ L.opens i ⊓ L.opens j),
      r i = X.presheaf.germ _ _ h (transUnit L i j).val * r j) :
    ∃ s : Sec L, ∀ i (hi : genericPoint X ∈ L.opens i),
      X.presheaf.germ _ _ hi (s.f i) = r i := by
  classical
  have h (i : ι) : ∃ z : Γ(X, L.opens i), ∀ hi : genericPoint X ∈ L.opens i,
      X.presheaf.germ _ _ hi z = r i := by
    by_cases h : genericPoint X ∈ L.opens i
    · obtain ⟨s,hs⟩ := exists_section h (hr i)
      exact ⟨s,fun _ ↦ hs⟩
    · exact ⟨0,fun he ↦ (h he).elim⟩
  choose z hz using h
  refine ⟨⟨z,fun i j ↦ ?_⟩,hz⟩
  by_cases he : genericPoint X ∈ L.opens i ⊓ L.opens j
  · apply germ_injective_of_isIntegral X _ he
    rw [map_mul]
    change X.presheaf.germ _ _ he (X.presheaf.map (homOfLE inf_le_left).op (z i)) =
      _ * X.presheaf.germ _ _ he (X.presheaf.map (homOfLE inf_le_right).op (z j))
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, hz, hz, hc i j he]
  · have hb : L.opens i ⊓ L.opens j = ⊥ := by
      ext x
      exact ⟨fun hx ↦ (he (genericPoint_mem hx)).elim,False.elim⟩
    have : Subsingleton Γ(X,L.opens i ⊓ L.opens j) := by rw [hb]; infer_instance
    exact Subsingleton.elim _ _

/-- A section whose generic value is invertible in the local ring is nonvanishing at the point. -/
theorem mem_basicOpen_of_inverse_regular {U : X.Opens} {x : X} (hx : x ∈ U) (z : Γ(X,U))
    (h₀ : X.presheaf.germ U _ (genericPoint_mem hx) z ≠ 0)
    (hi : (X.presheaf.germ U _ (genericPoint_mem hx) z)⁻¹ ∈ localSubring x) : x ∈ X.basicOpen z := by
  rw [X.mem_basicOpen z x hx]
  obtain ⟨b,hb⟩ := hi
  apply IsUnit.of_mul_eq_one _ (b := b)
  apply (FaithfulSMul.algebraMap_injective (X.presheaf.stalk x) X.functionField)
  rw [map_mul, algebraMap_germ hx (genericPoint_mem hx), hb, mul_inv_cancel₀ h₀, map_one]

omit [IsIntegral X] in
/-- A pointwise bound valid on a neighborhood and monotone in its integer parameter can be
made uniform on a quasi-compact set. -/
theorem eventually_forall_of_compact {S : Set X} (hS : IsCompact S) (P : X → ℕ → Prop)
    (h : ∀ x ∈ S, ∃ (W : X.Opens) (_ : x ∈ W) (N : ℕ),
      ∀ y ∈ W, ∀ n ≥ N, P y n) :
    ∃ N : ℕ, ∀ y ∈ S, ∀ n ≥ N, P y n := by
  classical
  choose W hxW N valid using fun x : S ↦ h x x.2
  obtain ⟨F,hF⟩ := hS.elim_finite_subcover (fun x : S ↦ (W x : Set X))
    (fun x ↦ (W x).isOpen) (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x,hx⟩,hxW _⟩)
  refine ⟨F.sup N,fun y hy n hn ↦ ?_⟩
  obtain ⟨x,hx,hyx⟩ := Set.mem_iUnion₂.1 (hF hy)
  exact valid x y hyx n ((Finset.le_sup hx).trans hn)

end New.WeakNeron.TorsionPolarization
