
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.FiniteRootDatum
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.IntegralRoots
import Mathlib.LinearAlgebra.Matrix.Dual


/-! # The integral C₂ and B₂ data for Sp₄ and SO₅

The signs and labels are shared with the integral symplectic matrices.
We verify both reflection actions on the eight roots over ℤ. In the
dual datum the two axial roots are primitive and their coroots are doubled.
-/

noncomputable section
namespace LFInfra.RootTits

namespace C2

/-- A finite enumeration local to the two root data. -/
abbrev finiteIndex : Fintype C2 := by
  classical
  exact Fintype.ofList
    [.sub, .negSub, .add, .negAdd, .longOne, .negLongOne, .longTwo, .negLongTwo]
    (by intro p; cases p <;> simp)

/-- The C₂ roots in the character group of diag(a,b,a⁻¹,b⁻¹). -/
def χ : C2 → Fin 2 → ℤ
  | .sub => ![1, -1]
  | .negSub => ![-1, 1]
  | .add => ![1, 1]
  | .negAdd => ![-1, -1]
  | .longOne => ![2, 0]
  | .negLongOne => ![-2, 0]
  | .longTwo => ![0, 2]
  | .negLongTwo => ![0, -2]

/-- The coroots of C₂, equivalently the roots of B₂. -/
def χDual : C2 → Fin 2 → ℤ
  | .longOne => ![1, 0]
  | .negLongOne => ![-1, 0]
  | .longTwo => ![0, 1]
  | .negLongTwo => ![0, -1]
  | p => χ p

theorem χ_injective : Function.Injective χ := by
  intro p q h
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem χDual_injective : Function.Injective χDual := by
  intro p q h
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem χ_opp (p : C2) : χ p.opp = -χ p := by cases p <;> decide

theorem χDual_opp (p : C2) : χDual p.opp = -χDual p := by cases p <;> decide

theorem paired (p : C2) : χ p ⬝ᵥ χDual p = 2 := by cases p <;> decide

/-- Swap the coordinates, swap and negate both, negate the first, or
negate the second, according to the axis of reflection. -/
def reflect (p q : C2) : C2 :=
  match p with
  | .sub | .negSub =>
    match q with
    | .sub => .negSub
    | .negSub => .sub
    | .longOne => .longTwo
    | .negLongOne => .negLongTwo
    | .longTwo => .longOne
    | .negLongTwo => .negLongOne
    | t => t
  | .add | .negAdd =>
    match q with
    | .add => .negAdd
    | .negAdd => .add
    | .longOne => .negLongTwo
    | .negLongOne => .longTwo
    | .longTwo => .negLongOne
    | .negLongTwo => .longOne
    | t => t
  | .longOne | .negLongOne =>
    match q with
    | .sub => .negAdd
    | .negSub => .add
    | .add => .negSub
    | .negAdd => .sub
    | .longOne => .negLongOne
    | .negLongOne => .longOne
    | t => t
  | .longTwo | .negLongTwo =>
    match q with
    | .sub => .add
    | .negSub => .negAdd
    | .add => .sub
    | .negAdd => .negSub
    | .longTwo => .negLongTwo
    | .negLongTwo => .longTwo
    | t => t

theorem reflect_involutive (p : C2) : Function.Involutive (reflect p) := by
  intro q
  cases p <;> cases q <;> rfl

def reflectPerm (p : C2) : Equiv.Perm C2 :=
  (reflect_involutive p).toPerm _

theorem reflect_root (p q : C2) :
    χ q - (χ q ⬝ᵥ χDual p) • χ p = χ (reflect p q) := by
  cases p <;> cases q <;> decide

theorem reflect_coroot (p q : C2) :
    χDual q - (χ p ⬝ᵥ χDual q) • χDual p = χDual (reflect p q) := by
  cases p <;> cases q <;> decide

end C2

/-- Symplectic datum. Long roots have primitive axial coroots. -/
def sp4 : FiniteRootDatum C2 (Fin 2 → ℤ) (Fin 2 → ℤ) where
  datum := {
    toLinearMap := (dotProductEquiv ℤ (Fin 2)).toLinearMap
    root := ⟨C2.χ, C2.χ_injective⟩
    coroot := ⟨C2.χDual, C2.χDual_injective⟩
    root_coroot_two := C2.paired
    reflectionPerm := C2.reflectPerm
    reflectionPerm_root := C2.reflect_root
    reflectionPerm_coroot := C2.reflect_coroot }
  indices := C2.finiteIndex
  characters := inferInstance
  cocharacters := inferInstance

/-- Odd special orthogonal datum. Short roots have doubled axial coroots. -/
def so5 : FiniteRootDatum C2 (Fin 2 → ℤ) (Fin 2 → ℤ) where
  datum := {
    toLinearMap := (dotProductEquiv ℤ (Fin 2)).toLinearMap
    root := ⟨C2.χDual, C2.χDual_injective⟩
    coroot := ⟨C2.χ, C2.χ_injective⟩
    root_coroot_two := fun p ↦ (dotProduct_comm _ _).trans (C2.paired p)
    reflectionPerm := C2.reflectPerm
    reflectionPerm_root := fun p q ↦ by
      change C2.χDual q - (C2.χDual q ⬝ᵥ C2.χ p) • C2.χDual p = C2.χDual (C2.reflect p q)
      rw [dotProduct_comm]
      exact C2.reflect_coroot p q
    reflectionPerm_coroot := fun p q ↦ by
      change C2.χ q - (C2.χDual p ⬝ᵥ C2.χ q) • C2.χ p = C2.χ (C2.reflect p q)
      rw [dotProduct_comm]
      exact C2.reflect_root p q }
  indices := C2.finiteIndex
  characters := inferInstance
  cocharacters := inferInstance

theorem sp4_dual : sp4.dual.datum = so5.datum := by
  let := C2.finiteIndex
  refine RootPairing.ext ?_ rfl rfl
  exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ dotProduct_comm y x

def sp4DualEquiv : RootPairing.Equiv sp4.dual.datum so5.datum where
  weightMap := LinearMap.id
  coweightMap := LinearMap.id
  indexEquiv := Equiv.refl _
  weight_coweight_transpose := LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ dotProduct_comm x y
  root_weightMap := rfl
  coroot_coweightMap := rfl
  bijective_weightMap := Function.bijective_id
  bijective_coweightMap := Function.bijective_id

/-- The simple pairings distinguish C₂ from its transpose. -/
theorem sp4_simple_pairings :
    sp4.datum.pairing .sub .longTwo = -1 ∧ sp4.datum.pairing .longTwo .sub = -2 := by
  decide

theorem so5_simple_pairings :
    so5.datum.pairing .sub .longTwo = -2 ∧ so5.datum.pairing .longTwo .sub = -1 := by
  decide

/-- The C₂ root lattice is the even-sum sublattice. -/
theorem sp4_root_span_iff (x : Fin 2 → ℤ) :
    x ∈ Submodule.span ℤ (Set.range sp4.datum.root) ↔ Even (x 0 + x 1) := by
  change x ∈ Submodule.span ℤ (Set.range C2.χ) ↔ _
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      rw [Int.even_iff]
      cases p <;> decide
    | zero => exact ⟨0, rfl⟩
    | add y z _ _ hy hz =>
      rw [Pi.add_apply, Pi.add_apply, add_add_add_comm]
      exact hy.add hz
    | smul a y _ hy =>
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add]
      exact hy.mul_left a
  intro hx
  obtain ⟨b, hb⟩ := even_iff_exists_two_mul.mp hx
  have hrepr : x = x 0 • C2.χ .sub + b • C2.χ .longTwo := by
    apply funext
    rw [Fin.forall_fin_two]
    constructor
    · change x 0 = x 0 * 1 + b * 0
      simp
    · change x 1 = x 0 * (-1) + b * 2
      rw [mul_neg_one, mul_comm b, ← hb, neg_add_cancel_left]
  rw [hrepr]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.sub, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.longTwo, rfl⟩))

/-- The primitive axial coroots of Sp₄ already generate the cocharacter lattice. -/
theorem sp4_coroot_span :
    Submodule.span ℤ (Set.range sp4.datum.coroot) = ⊤ := by
  change Submodule.span ℤ (Set.range C2.χDual) = ⊤
  apply top_unique
  intro x _
  have hrepr : x = x 0 • C2.χDual .longOne + x 1 • C2.χDual .longTwo := by
    apply funext
    rw [Fin.forall_fin_two]
    constructor
    · change x 0 = x 0 * 1 + x 1 * 0
      simp
    · change x 1 = x 0 * 0 + x 1 * 1
      simp
  rw [hrepr]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.longOne, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.longTwo, rfl⟩))

theorem so5_root_span :
    Submodule.span ℤ (Set.range so5.datum.root) = ⊤ :=
  sp4_coroot_span

theorem so5_coroot_span_iff (x : Fin 2 → ℤ) :
    x ∈ Submodule.span ℤ (Set.range so5.datum.coroot) ↔ Even (x 0 + x 1) :=
  sp4_root_span_iff x

end LFInfra.RootTits
