import AssembleOrbits
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

def diagonalVector (v : Ramanujan.Place F) (x : Fin d → F) : Fin d → LocalField v :=
  fun i => embedLocal v (x i)

theorem dense_vector (v : Ramanujan.Place F) : DenseRange (diagonalVector (d := d) v) :=
  DenseRange.piMap (X := fun _ : Fin d => F) (Y := fun _ => LocalField v)
    (f := fun _ => ⇑(embedLocal v)) (fun _ => embed_dense v)

theorem continuous_value (v : Ramanujan.Place F) (p : MvPolynomial (Fin d) F) :
    Continuous (fun x => eval₂ (embedLocal v) x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval₂_mul,eval₂_X]; exact hp.mul (continuous_apply i)

include k in
theorem integral_value (p : MvPolynomial (Fin d) F) :
    ∀ᶠ v : Ramanujan.Place F in cofinite, ∀ x : Fin d → LocalField v,
      (∀ i, x i ∈ LocalIntegers v) → eval₂ (embedLocal v) x p ∈ LocalIntegers v := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    filter_upwards [integralAlmostEverywhere k c] with v hv x _
    rwa [eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp,hq] with v hv hu x hx
    rw [eval₂_add]
    exact add_mem (hv x hx) (hu x hx)
  | mul_X p i hp =>
    filter_upwards [hp] with v hv x hx
    rw [eval₂_mul,eval₂_X]
    exact mul_mem (hv x hx) (hx i)

structure PolySection (U : GroupModel F n) (d : ℕ) where
  point : (Fin d → F) → U.points F
  poly : MatrixSlot n → MvPolynomial (Fin d) F
  spec : ∀ x i, entriesInv (point x).val i = eval x (poly i)
