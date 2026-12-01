import Lib.CM.Colmez.EigenChart
import New.Derivatives.Vacuum.YuanZhangMarkedBridge

/-!
# The eigen-chart of a CM model and its diagonal period datum

Let `A` be a commutative group scheme over `Spec 𝓞 K` with an action of a ring `O`, `z` any
chart at the origin of its generic fibre indexed by `InfinitePlace E × Unit`, and let the complex
fibre of `A` at an embedding `σ` have a uniformisation `u` by `ℂ^(Φ × Unit)` with the period
lattice of the Weil dictionary, on which `a ∈ O` acts through the diagonal matrix
`diag (σ (χ a i))`, with pairwise distinct characters `χ` with values in `K`. Then
(`New.Arakelov.exists_eigenChart_isPeriodDatum`) there are a chart `z'` (a linear transform of
`z` on a smaller open) and non-zero scales `t` such that

* `z'` is a chart at the origin in which `a` acts by `diag (χ a)`;
* `(diag t, 1)` is a period datum of `(A, z')` at `σ`;
* the derivative of `z'_i` along the uniformisation in the direction `e_s` is `(t s)⁻¹` for
  `i = s` and `0` otherwise.

So the table of scales of the determinant identity (`New.Arakelov.isPeriodDatum_diagonal_one_of_realLattice`,
whose hypothesis is an eigen-chart) exists on every such model, and it is the table of the
inverse derivatives of one explicit chart.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField

/-- **The eigen-chart and its diagonal period datum.** -/
theorem exists_eigenChart_isPeriodDatum
    {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A] {σ : K →+* ℂ}
    {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj O A']
    {p : (Over.map (complexBase σ)).obj A' ⟶ A}
    {E : Type} [Field E] [CMType E] [WeilData E]
    {V : A.left.Opens} {z : InfinitePlace E × Unit → Γ(A.left, V)}
    {m : O → Matrix (InfinitePlace E × Unit) (InfinitePlace E × Unit) (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) (R := O) p)
    (u : Uniformisation A' (InfinitePlace E × Unit → ℂ))
    (hlat : u.lattice = realLattice E Unit)
    (χ : O → InfinitePlace E × Unit → K)
    (hR : ∀ a v, u.expMap ((Matrix.diagonal fun i ↦ σ (χ a i)).mulVec v) = a • u.expMap v)
    (hχ : ∀ i j : InfinitePlace E × Unit, i ≠ j → ∃ a : O, χ a i ≠ χ a j) :
    ∃ (V' : A.left.Opens) (hV : V' ≤ V)
      (w : InfinitePlace E × Unit → InfinitePlace E × Unit → Γ(A.left, V'))
      (t : InfinitePlace E × Unit → ℂ),
      (∀ i, t i ≠ 0) ∧
      IsLieChart A (genericBase K) V' (linearChart hV w z) (fun a ↦ Matrix.diagonal (χ a)) ∧
      IsPeriodDatum A (linearChart hV w z) σ (Matrix.diagonal t) 1 ∧
      ∀ i s, fderiv ℂ (fun v ↦ PointFn.ofSection (linearChart hV w z i) (of ℂ)
          (fibrePointEquiv hp (u.expMap v)).left) 0 (Pi.single s 1) =
        if i = s then (t s)⁻¹ else 0 := by
  let e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ A) :=
    (fibrePointEquiv hp).toAddMonoidHom.comp u.expMap
  have h_left (v : InfinitePlace E × Unit → ℂ) :
      (e v).left = atGeneric u.expMap v ≫ p.left := by
    change (fibrePointEquiv hp (u.expMap v)).left = _
    rw [fibrePointEquiv_left]
    rfl
  have h_fun : (fun v ↦ (e v).left) = fun v ↦ atGeneric u.expMap v ≫ p.left := funext h_left
  have h_imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0 := by
    rw [h_fun]
    exact u.isHolomorphicImmersionAt_of_isPullback hp.isPullback 0
  have hRe (a : O) (v : InfinitePlace E × Unit → ℂ) :
      e ((Matrix.diagonal fun i ↦ σ (χ a i)).mulVec v) = a • e v := by
    change fibrePointEquiv hp (u.expMap ((Matrix.diagonal fun i ↦ σ (χ a i)).mulVec v)) =
      a • fibrePointEquiv hp (u.expMap v)
    rw [hR a v, fibrePointEquiv_smul hp]
  obtain ⟨V', hV, w, t, ht, hz', hder⟩ := exists_eigenChart hz σ e h_imm χ hRe hχ
  have key := isPeriodDatum_diagonal_one_of_realLattice hz' hp u hlat (fun a i ↦ σ (χ a i))
    (fun a ↦ by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij])
    hR (fun i j hij ↦ by
      obtain ⟨a, ha⟩ := hχ i j hij
      exact ⟨a, fun h ↦ ha (σ.injective h)⟩)
  have ht' : (fun i ↦ (fderiv ℂ (fun v ↦ PointFn.ofSection (linearChart hV w z i) (of ℂ)
      (e v).left) 0 (Pi.single i 1))⁻¹) = t := by
    funext i
    rw [hder i i]
    simp
  refine ⟨V', hV, w, t, ht, hz', ?_, hder⟩
  have h2 := key.2
  change IsPeriodDatum A (linearChart hV w z) σ (Matrix.diagonal fun i ↦
    (fderiv ℂ (fun v ↦ PointFn.ofSection (linearChart hV w z i) (of ℂ) (e v).left) 0
      (Pi.single i 1))⁻¹) 1 at h2
  rw [ht'] at h2
  exact h2

end New.Arakelov
