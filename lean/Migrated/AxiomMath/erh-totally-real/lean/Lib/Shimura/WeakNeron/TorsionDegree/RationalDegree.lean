import Lib.Shimura.WeakNeron.TorsionDegree.CoordinatePullback

/-! # Bounding the generic degree by the degrees of rational coordinates -/

noncomputable section

open MvPolynomial

namespace New.WeakNeron.TorsionDegree

variable {k L : Type} [Field k] [Field L] [Algebra k L] {m : ℕ}

/-- The growth estimate on a coordinate algebra, viewed inside its ambient function field. -/
theorem coordinate_growth (r : Fin m → L) {g : ℕ}
    (hg : Algebra.trdeg k (aeval r : MvPolynomial (Fin m) k →ₐ[k] L).range = g) :
    ∃ C : ℕ, ∀ t : ℕ, 1 ≤ t → Module.finrank k (coordinateSpace k r t) ≤ C*t^g := by
  let φ := (aeval r : MvPolynomial (Fin m) k →ₐ[k] L)
  let A := φ.range
  let u (i : Fin m) : A := φ.rangeRestrict (X i)
  have e : aeval u = φ.rangeRestrict := (aeval_unique φ.rangeRestrict).symm
  have hφ : Function.Surjective (aeval u : MvPolynomial (Fin m) k →ₐ[k] A) := by
    rw [e]; exact φ.rangeRestrict_surjective
  obtain ⟨C,hC⟩ := polynomial_growth_upper k A m g u hφ hg
  refine ⟨C,fun t ht ↦ ?_⟩
  have hm : (coordinateSpace k u t).map A.val.toLinearMap = coordinateSpace k r t := by
    rw [coordinateSpace, ← Submodule.map_comp,e]
    rfl
  rw [← hm, ← (Submodule.equivMapOfInjective A.val.toLinearMap Subtype.val_injective _).finrank_eq]
  exact hC t ht

/-- A dominant rational map with numerators and common denominator of degree at most `q`
on an affine chart of transcendence degree `g` has at most `q^g` independent functions
over its image. The functions are taken in the chart algebra. -/
theorem card_independent_le_of_coordinate_degrees (r : Fin m → L) {a d g q : ℕ}
    (hg : Algebra.trdeg k (aeval r : MvPolynomial (Fin m) k →ₐ[k] L).range = g)
    (hq : 1 ≤ q) (e : L →ₐ[k] L) {H : L} (hH₀ : H ≠ 0)
    (hH : H ∈ coordinateSpace k r q) (hr : ∀ i, H * e (r i) ∈ coordinateSpace k r q)
    (b : Fin d → L) (hb : ∀ i, b i ∈ coordinateSpace k r a)
    (hind : ∀ c : Fin d → L, ∑ i, b i * e (c i) = 0 → ∀ i, c i = 0) :
    d ≤ q ^ g := by
  classical
  let V (t : ℕ) := coordinateSpace k r t
  have fin (t : ℕ) : Module.Finite k (V t) := Module.Finite.map _ _
  obtain ⟨C,hC⟩ := coordinate_growth r hg
  have nontriv : Nontrivial (V 1) := ⟨⟨0,⟨1,one_mem_coordinateSpace r 1⟩,fun eq ↦
    zero_ne_one (congrArg Subtype.val eq)⟩⟩
  refine degree_le_of_growth (a := a) (h := fun t ↦ Module.finrank k (V t)) hq Module.finrank_pos hC ?_
  intro t
  let F : (Fin d → V t) →ₗ[k] L := ∑ i, (LinearMap.mulLeft k (b i * H^t)).comp
    (e.toLinearMap.comp ((V t).subtype.comp (LinearMap.proj i)))
  have hF (x : Fin d → V t) : F x = ∑ i, b i * (H^t * e (x i)) := by
    simp [F]
  have rangeF (x : Fin d → V t) : F x ∈ V (q*t+a) := by
    rw [hF]
    apply Submodule.sum_mem
    intro i _
    rw [Nat.add_comm]
    exact mul_mem_coordinateSpace (hb i) (cleared_pullback_mem e hH hr (x i).2)
  have inj : Function.Injective (F.codRestrict _ rangeF) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have zero : F x = 0 := congrArg Subtype.val hx
    have shrink : H ^ t * (∑ i, b i * e (x i)) = 0 := by
      rw [Finset.mul_sum,← zero,hF]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have all := hind (fun i ↦ (x i : L)) ((mul_eq_zero.mp shrink).resolve_left (pow_ne_zero _ hH₀))
    exact funext fun i ↦ Subtype.ext (all i)
  simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective inj

end New.WeakNeron.TorsionDegree
