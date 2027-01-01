import Character164
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


variable {m : ℕ}
def axis164 (i : Fin r) : Lattice r := Pi.basisFun ℤ (Fin r) i

def slice164 (t : Fin r → Circle) (D : Lattice r →ₗ[ℤ] Lattice m) (u : Fin m → Circle) :=
  unitPoint (fun i => t i * ∏ j, u j ^ D (axis164 i) j)

variable (t : Fin r → Circle) (D : Lattice r →ₗ[ℤ] Lattice m)

theorem slice_cont : Continuous (slice164 t D) := by
  apply unitPoint_cont.comp (f := fun u : Fin m → Circle => fun i => t i * ∏ j, u j ^ D (axis164 i) j)
  fun_prop

theorem slice_coord (i : Fin r) (u : Fin m → Circle) :
    coords (slice164 t D u) i = (t i : ℂ) * frequency (D (axis164 i)) u := by
  change (↑(Circle.toUnits (t i * ∏ j, u j ^ D (axis164 i) j)) : ℂ) =
    _ * ∏ j, (↑(Circle.toUnits (u j)) : ℂ) ^ D (axis164 i) j
  rw [map_mul,Units.val_mul,map_prod,Units.coe_prod]
  simp only [map_zpow,Units.val_zpow_eq_zpow_val]
  rfl

theorem slice_freq (a : Lattice r) (u : Fin m → Circle) :
    powerFn a (slice164 t D u) = frequency a t * frequency (D a) u := by
  have he : D a = ∑ i, a i • D (axis164 i) := by
    simpa only [map_sum,map_smul,axis164,Pi.basisFun_repr] using
      (congrArg D ((Pi.basisFun ℤ (Fin r)).sum_repr a)).symm
  change (∏ i, coords (slice164 t D u) i ^ a i) = _
  simp only [slice_coord,mul_zpow,Finset.prod_mul_distrib]
  refine congrArg (fun z => frequency a t * z) ?_
  rw [he]
  change (∏ i, (∏ j, (u j : ℂ) ^ D (axis164 i) j) ^ a i) =
    ∏ j, (u j : ℂ) ^ (∑ i, a i • D (axis164 i)) j
  simp only [← Finset.prod_zpow,← zpow_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  generalize (Finset.univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ (show (u j : ℂ) ≠ 0 from (Circle.toUnits (u j)).ne_zero),ih,mul_comm (a i)]
#print axioms slice_freq
