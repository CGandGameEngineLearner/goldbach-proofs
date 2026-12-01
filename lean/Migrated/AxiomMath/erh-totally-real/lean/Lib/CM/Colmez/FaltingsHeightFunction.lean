import Lib.CM.Colmez.LieLatticeSmooth
import Lib.CM.Colmez.FaltingsHeightChart
import Lib.CM.Colmez.FaltingsHeightUnique

/-!
# The Faltings height of a smooth commutative group scheme over `Spec 𝓞 K` is well defined

Let `A` be a commutative group scheme over `Spec 𝓞 K`, smooth of some relative dimension. Its
Lie lattice in any chart at the origin of the generic fibre is a full lattice
(`lieLattice_fg`, `card_eq_of_isFrame_lieLattice_of_smooth`). Hence:

* `IsFaltingsHeight.unique_of_smooth`: two Faltings heights of `A` computed in one chart are
  equal;
* `IsFaltingsHeight.of_chart_of_smooth`: a Faltings height computed in one chart is a Faltings
  height computed in any other chart with the same index set;
* `IsFaltingsHeight.eq_of_smooth`: two Faltings heights of `A`, computed in two charts indexed
  by `Fin n` and `Fin n'`, are equal (and `n = n'`).

`faltingsHeight A` is the real number that is the Faltings height of `A` in some chart indexed
by some `Fin n` if there is one (and `0` otherwise); by the above it is the Faltings height of
`A` computed in every such chart and with every system of period data
(`faltingsHeight_eq`): **the height is a function of `A`**, with no choice left in it.
Existence (that `A` has a Faltings height) is the existence of uniformising families of the
complex fibres (`exists_isFaltingsHeight`, erh-15, `PeriodDatumExists.lean`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]

section Action

variable {O : Type} [Ring O] [ModuleObj O A]

section OneIndex

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V V' : A.left.Opens} {z : ι → Γ(A.left, V)}
  {z' : ι → Γ(A.left, V')} {m m' : O → Matrix ι ι (of K)}

/-- **Two Faltings heights of a smooth commutative group scheme computed in one chart are
equal.** -/
theorem IsFaltingsHeight.unique_of_smooth {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (hz : IsLieChart A (genericBase K) V z m) {x x' : ℝ} (h : IsFaltingsHeight A z x)
    (h' : IsFaltingsHeight A z x') : x = x' :=
  IsFaltingsHeight.unique A z
    (fun v hv ↦ card_eq_of_isFrame_lieLattice_of_smooth hsm hz v hv) h h'

/-- **The Faltings height of a smooth commutative group scheme does not depend on the
chart.** -/
theorem IsFaltingsHeight.of_chart_of_smooth {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart A (genericBase K) V' z' m')
    {x : ℝ} (h : IsFaltingsHeight A z x) : IsFaltingsHeight A z' x :=
  IsFaltingsHeight.of_chart hz hz' (lieLattice_fg hsm hz) h

end OneIndex

/-- Two charts at the origin of the generic fibre indexed by `Fin n` and `Fin n'` have
`n = n'`. -/
lemma eq_of_isLieChart {n n' : ℕ} {V V' : A.left.Opens} {z : Fin n → Γ(A.left, V)}
    {z' : Fin n' → Γ(A.left, V')} {m : O → Matrix (Fin n) (Fin n) (of K)}
    {m' : O → Matrix (Fin n') (Fin n') (of K)} (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart A (genericBase K) V' z' m') : n = n' := by
  have h := (chartChangeEquiv z' hz hz' (genDualBase_eq K)).finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h

/-- **The Faltings height of a smooth commutative group scheme is unique**: two Faltings
heights computed in two charts, with two systems of period data, are equal. -/
theorem IsFaltingsHeight.eq_of_smooth {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {n n' : ℕ} {V V' : A.left.Opens} {z : Fin n → Γ(A.left, V)} {z' : Fin n' → Γ(A.left, V')}
    {m : O → Matrix (Fin n) (Fin n) (of K)} {m' : O → Matrix (Fin n') (Fin n') (of K)}
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart A (genericBase K) V' z' m')
    {x x' : ℝ} (h : IsFaltingsHeight A z x) (h' : IsFaltingsHeight A z' x') : x = x' := by
  obtain rfl := eq_of_isLieChart hz hz'
  exact IsFaltingsHeight.unique_of_smooth hsm hz' (h.of_chart_of_smooth hsm hz hz') h'

end Action

variable (A) in
/-- **The Faltings height of `A`**: the real number that is the Faltings height of `A` computed
in some chart at the origin of the generic fibre (indexed by some `Fin n`), if there is one;
`0` otherwise. For `A` smooth it is the Faltings height computed in every chart
(`faltingsHeight_eq`). -/
def faltingsHeight : ℝ :=
  open Classical in
  if h : ∃ x : ℝ, ∃ (n : ℕ) (V : A.left.Opens) (z : Fin n → Γ(A.left, V))
      (m : ℤ → Matrix (Fin n) (Fin n) (of K)),
      IsLieChart A (genericBase K) V z m ∧ IsFaltingsHeight A z x then h.choose else 0

/-- **The Faltings height is a function of `A`.** For `A` smooth of some relative dimension,
every Faltings height of `A` computed in a chart at the origin of the generic fibre, with any
system of period data, is `faltingsHeight A`. -/
theorem faltingsHeight_eq {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom) {n : ℕ}
    {V : A.left.Opens} {z : Fin n → Γ(A.left, V)} {m : ℤ → Matrix (Fin n) (Fin n) (of K)}
    (hz : IsLieChart A (genericBase K) V z m) {x : ℝ} (hx : IsFaltingsHeight A z x) :
    faltingsHeight A = x := by
  have h : ∃ x : ℝ, ∃ (n : ℕ) (V : A.left.Opens) (z : Fin n → Γ(A.left, V))
      (m : ℤ → Matrix (Fin n) (Fin n) (of K)),
      IsLieChart A (genericBase K) V z m ∧ IsFaltingsHeight A z x := ⟨x, n, V, z, m, hz, hx⟩
  unfold faltingsHeight
  split_ifs
  obtain ⟨n₁, V₁, z₁, m₁, hz₁, hx₁⟩ := h.choose_spec
  exact IsFaltingsHeight.eq_of_smooth hsm hz₁ hz hx₁ hx

/-- If `A`, smooth of some relative dimension, has a Faltings height in a chart, then
`faltingsHeight A` is its Faltings height in that chart. -/
theorem isFaltingsHeight_faltingsHeight {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {n : ℕ} {V : A.left.Opens} {z : Fin n → Γ(A.left, V)}
    {m : ℤ → Matrix (Fin n) (Fin n) (of K)} (hz : IsLieChart A (genericBase K) V z m) {x : ℝ}
    (hx : IsFaltingsHeight A z x) : IsFaltingsHeight A z (faltingsHeight A) := by
  rw [faltingsHeight_eq hsm hz hx]
  exact hx

end New.Arakelov
