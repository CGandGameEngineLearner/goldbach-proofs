import Lib.Shimura.WeakNeron.ProperTorsion.CocharacterCriterion
import Lib.Shimura.WeakNeron.TorsionDegree.Multiplicative

/-! # Torsion growth for a surjective power map -/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion.GenericDegree

/-- Over each point killed by `n`, its `m`-th roots form a coset of the
`m`-torsion subgroup. -/
def torsionMulEquiv {A : Type*} [CommGroup A] (m n : ℕ)
    (surj : Function.Surjective fun x : A => x ^ m) :
    {x : A // x ^ (m * n) = 1} ≃ {x : A // x ^ m = 1} × {y : A // y ^ n = 1} := by
  choose r hr using surj
  change ∀ b, r b ^ m = b at hr
  refine
    { toFun := fun x => (⟨x.1 / r (x.1 ^ m), by simp [div_pow, hr]⟩,
          ⟨x.1 ^ m, by rw [← pow_mul]; exact x.2⟩)
      invFun := fun z => ⟨z.1.1 * r z.2.1, by rw [pow_mul, mul_pow, z.1.2, hr, _root_.one_mul, z.2.2]⟩
      left_inv := fun x => Subtype.ext (div_mul_cancel _ _)
      right_inv := fun z => ?_ }
  apply Prod.ext
  · apply Subtype.ext
    change _ * _ / r ((z.1.1 * r z.2.1)^m) = _
    rw [mul_pow, z.1.2, hr, _root_.one_mul, mul_div_cancel_right]
  · apply Subtype.ext
    change (z.1.1 * r z.2.1)^m = z.2.1
    rw [mul_pow, z.1.2, hr, _root_.one_mul]

theorem card_pow_torsion {A : Type*} [CommGroup A] (m j : ℕ)
    (surj : Function.Surjective fun x : A => x ^ m) :
    Nat.card {x : A // x ^ (m ^ j) = 1} = Nat.card {x : A // x ^ m = 1} ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' m, Nat.card_congr (torsionMulEquiv m (m ^ j) surj), Nat.card_prod, ih, pow_succ']

/-- Each finite set of `m`-torsion points gives an exponential lower bound
for the kernel of the iterated multiplication map. -/
theorem card_pow_le_torsion {k : Type} [Field k] [IsAlgClosed k] {B : Over (Spec (.of k))} [GrpObj B]
    [IsCommMonObj B] [IsProper B.hom] [GeometricallyConnected B.hom]
    {m g : ℕ} (hg : SmoothOfRelativeDimension g B.hom) (hm : (m : k) ≠ 0)
    (s : Finset (𝟙_ _ ⟶ B)) (hs : ∀ x ∈ s, x ^ m = 1) (j : ℕ) :
    s.card ^ j ≤ Nat.card {x : 𝟙_ _ ⟶ B // x ^ (m ^ j) = 1} := by
  let f := 𝟙 B ^ m
  obtain ⟨_,_,h⟩ := TorsionDegree.finite_etale_surjective_pow hg hm
  have surj : Function.Surjective fun x : 𝟙_ _ ⟶ B => x ^ m := fun y => by
    obtain ⟨x,hx⟩ := exists_lift_point f y
    exact ⟨x, by simpa only [f, MonObj.comp_pow, Category.comp_id] using hx⟩
  have := TorsionDegree.finite_pow_torsion hg hm
  rw [card_pow_torsion m j surj]
  apply Nat.pow_le_pow_left
  calc
    s.card = Nat.card s := (Nat.card_eq_finsetCard s).symm
    _ ≤ _ := Nat.card_le_card_of_injective (fun x : s => (⟨x.1, hs x.1 x.2⟩ : {a : 𝟙_ _ ⟶ B // a^m = 1}))
      (fun _ _ e => Subtype.ext (congrArg (fun t : {a : 𝟙_ _ ⟶ B // a^m = 1} => t.1) e))

end New.WeakNeron.ProperTorsion.GenericDegree
