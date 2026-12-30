import OrbitMatrices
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

namespace PolySection
variable (s : PolySection U d) (v : Ramanujan.Place F)

def groupValue (x : Fin d → LocalField v) : MatGroup n (LocalField v) :=
  ⟨s.mat v true x,s.mat v false x,(s.both v x).1,(s.both v x).2⟩

theorem groupValue_continuous : Continuous (s.groupValue v) :=
  Units.continuous_iff.mpr ⟨s.continuous_mat v true,s.continuous_mat v false⟩

theorem groupValue_diagonal (x : Fin d → F) :
    s.groupValue v (diagonalVector v x) = (U.atLocal v (s.point x)).val :=
  Units.ext (s.mat_true v x)

theorem member (x : Fin d → LocalField v) : s.groupValue v x ∈ U.localPoints v := by
  refine (dense_vector v).induction_on (p := fun y => s.groupValue v y ∈ U.localPoints v)
    x ((closed_localPoints U v).preimage (s.groupValue_continuous v)) ?_
  intro y
  rw [s.groupValue_diagonal]
  exact Subtype.property _

def realize (x : Fin d → LocalField v) : U.localPoints v :=
  ⟨s.groupValue v x,s.member v x⟩

theorem realize_continuous : Continuous (s.realize v) :=
  (s.groupValue_continuous v).subtype_mk _

theorem realize_diagonal (x : Fin d → F) :
    s.realize v (diagonalVector v x) = U.atLocal v (s.point x) :=
  Subtype.ext (s.groupValue_diagonal v x)

include k in
theorem realize_integral :
    ∀ᶠ i : Ramanujan.Place F in cofinite, ∀ x : Fin d → LocalField i,
      (∀ j, x j ∈ LocalIntegers i) → s.realize i x ∈ U.level i := by
  have h : ∀ᶠ i : Ramanujan.Place F in cofinite, ∀ j : MatrixSlot n, ∀ x : Fin d → LocalField i,
      (∀ l, x l ∈ LocalIntegers i) → eval₂ (embedLocal i) x (s.poly j) ∈ LocalIntegers i :=
    Filter.eventually_all.mpr (fun j => integral_value (k := k) (s.poly j))
  filter_upwards [h] with i hi x hx
  exact ⟨fun l m => hi (true,l,m) x hx,fun l m => hi (false,l,m) x hx⟩
end PolySection
