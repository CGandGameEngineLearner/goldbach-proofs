import ExtendCoefficient
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


open Reynolds
variable {v : Ramanujan.Place F} (p : PlaceLift v) (n : ℕ)

def localSlots : Subgroup (Fin n → B.G) where
  carrier := {x | ∀ i, B.proj (x i) ∈ (localDual B p).action.range}
  one_mem' := fun _ => by rw [Pi.one_apply,map_one];exact Subgroup.one_mem _
  mul_mem' := by
    intro x y hx hy i
    rw [Pi.mul_apply,map_mul]
    exact Subgroup.mul_mem _ (hx i) (hy i)
  inv_mem' := by
    intro x hx i
    rw [Pi.inv_apply,map_inv]
    exact Subgroup.inv_mem _ (hx i)

theorem localSlots_finite : Finite ((Fin n → B.G) ⧸ localSlots B p n) := by
  let φ : (Fin n → B.G) →* (Fin n → B.Delta) :=
    { toFun := fun g => B.proj ∘ g
      map_one' := funext fun _ => map_one B.proj
      map_mul' := fun g h => funext fun i => map_mul B.proj (g i) (h i) }
  let := Subgroup.finiteIndex_ker φ
  have h : φ.ker ≤ localSlots B p n := by
    intro x hx i
    rw [show B.proj (x i) = 1 from congrFun (show φ x = 1 from hx) i]
    exact Subgroup.one_mem _
  let := Subgroup.finiteIndex_of_le h
  infer_instance

theorem localSlots_diag (a : B.G) (ha : a.val ∈ B.J) :
    (fun _ : Fin n => a) ∈ localSlots B p n := by
  intro i
  rw [(B.kernel a).mpr ha]
  exact Subgroup.one_mem _

theorem localSlots_regular (hc : ZClosed (neutral B)) :
    (fun g => if g ∈ localSlots B p n then (1 : ℂ) else 0) ∈ regularTuples B.G n := by
  let f : B.Delta → ℂ := fun a => if a ∈ (localDual B p).action.range then 1 else 0
  have e : (fun g => if g ∈ localSlots B p n then (1 : ℂ) else 0) =
      ∏ j, fun g : Fin n → B.G => f (B.proj (g j)) := by
    funext g
    rw [Finset.prod_apply]
    split
    · rename_i h
      exact (Finset.prod_eq_one fun i _ => show f (B.proj (g i)) = 1 from ite_eq_left (h i)).symm
    · rename_i h
      obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, B.proj (g i) ∈ (localDual B p).action.range from h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (show f (B.proj (g i)) = 0 from ite_eq_right hi)).symm
  rw [e]
  exact (regularTuples B.G n).prod_mem fun j _ => regular_outer_fun B hc j f
