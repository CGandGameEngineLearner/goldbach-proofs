
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.FiniteRootDatum
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.TypeALattice


/-! # GLₙ, SLₙ and PGLₙ and their integral duality

The GLₙ datum retains the central direction. For SLₙ and PGLₙ we use the
lattice of integral vectors of sum zero and its integral dual. The latter
is identified with the quotient by the diagonal by `TypeA.quotientEquiv`.
-/

noncomputable section
namespace LFInfra.RootTits

namespace TypeA
variable {n : ℕ}

def ambientRoot (n : ℕ) : Index n ↪ Ambient n :=
  ⟨diff, diff_injective⟩

def rootLatticeEmbedding (n : ℕ) : Index n ↪ ZeroSum n :=
  ⟨zeroSumRoot, fun _ _ h ↦ diff_injective (congrArg Subtype.val h)⟩

def weightLatticeEmbedding (n : ℕ) : Index n ↪ Module.Dual ℤ (ZeroSum n) :=
  ⟨fun p ↦ restrict n (diff p), weightRoot_injective⟩

theorem reflect_transpose (p q : Index n) :
    diff q - (diff p ⬝ᵥ diff q) • diff p = diff (reflect p q) := by
  rw [dotProduct_comm]
  exact reflect_diff p q

theorem reflect_rootLattice (p q : Index n) :
    zeroSumRoot q - (diff p ⬝ᵥ diff q) • zeroSumRoot p = zeroSumRoot (reflect p q) :=
  Subtype.ext (reflect_transpose p q)

theorem reflect_weightLattice (p q : Index n) :
    restrict n (diff q) - (diff q ⬝ᵥ diff p) • restrict n (diff p) =
      restrict n (diff (reflect p q)) := by
  rw [← map_smul, ← map_sub, reflect_diff]

end TypeA

open TypeA

/-- GLₙ on the full character and cocharacter lattices of its diagonal torus. -/
def gl (n : ℕ) : FiniteRootDatum (Index n) (Ambient n) (Ambient n) where
  datum := {
    toLinearMap := (dotProductEquiv ℤ (Fin n)).toLinearMap
    root := ambientRoot n
    coroot := ambientRoot n
    root_coroot_two := dot_self
    reflectionPerm := reflect
    reflectionPerm_root := reflect_diff
    reflectionPerm_coroot := reflect_transpose }
  indices := inferInstance
  characters := inferInstance
  cocharacters := inferInstance

theorem gl_reflection (n : ℕ) (p : Index n) (x : Ambient n) :
    (gl n).datum.reflection p x = x ∘ swap p :=
  reflection_eq_swap p x

theorem gl_span (n : ℕ) :
    Submodule.span ℤ (Set.range (gl n).datum.root) = ZeroSum n :=
  span_diff n

/-- Central cocharacters are exactly the scalar cocharacters. -/
theorem gl_central_iff (n : ℕ) (y : Ambient n) :
    (∀ p, (gl n).datum.root' p y = 0) ↔ y ∈ Diagonal n := by
  rw [mem_diagonal_iff]
  have h (p : Index n) : (gl n).datum.root' p y = y p.val.1 - y p.val.2 :=
    (dotProduct_comm (diff p) y).trans (dot_diff y p)
  constructor
  · intro hz i j
    by_cases hij : i = j
    · exact congrArg y hij
    exact sub_eq_zero.mp ((h ⟨(i, j), hij⟩).symm.trans (hz _))
  intro hc p
  rw [h, hc p.val.1 p.val.2, sub_self]

/-- In positive matrix size the determinant direction prevents full spanning. -/
theorem gl_not_isRootSystem (n : ℕ) (hn : 0 < n) : ¬ (gl n).datum.IsRootSystem := by
  intro h
  have htop : ZeroSum n = ⊤ :=
    (gl_span n).symm.trans h.span_root_eq_top
  have hz := LinearMap.ker_eq_top.mp htop
  have h1 := total_single (⟨0, hn⟩ : Fin n)
  rw [hz] at h1
  exact zero_ne_one h1

theorem gl_dual (n : ℕ) : (gl n).dual.datum = (gl n).datum := by
  refine RootPairing.ext ?_ rfl rfl
  exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ dotProduct_comm y x

/-- The self-duality acts by the identity on the coordinates and root indices. -/
def glDualEquiv (n : ℕ) : RootPairing.Equiv (gl n).dual.datum (gl n).datum where
  weightMap := LinearMap.id
  coweightMap := LinearMap.id
  indexEquiv := Equiv.refl _
  weight_coweight_transpose := LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ dotProduct_comm x y
  root_weightMap := rfl
  coroot_coweightMap := rfl
  bijective_weightMap := Function.bijective_id
  bijective_coweightMap := Function.bijective_id

/-- SLₙ. The roots are restrictions of the GLₙ characters to the
determinant-one torus. The coroots are the coordinate differences. -/
def sl (n : ℕ) : FiniteRootDatum (Index n) (Module.Dual ℤ (ZeroSum n)) (ZeroSum n) where
  datum := {
    toLinearMap := LinearMap.id
    root := weightLatticeEmbedding n
    coroot := rootLatticeEmbedding n
    root_coroot_two := dot_self
    reflectionPerm := reflect
    reflectionPerm_root := reflect_weightLattice
    reflectionPerm_coroot := reflect_rootLattice }
  indices := inferInstance
  characters := inferInstance
  cocharacters := inferInstance

/-- PGLₙ. The characters annihilate scalar matrices and the cocharacters
are taken modulo scalar cocharacters. -/
def pgl (n : ℕ) : FiniteRootDatum (Index n) (ZeroSum n) (Module.Dual ℤ (ZeroSum n)) where
  datum := {
    toLinearMap := Module.Dual.eval ℤ (ZeroSum n)
    root := rootLatticeEmbedding n
    coroot := weightLatticeEmbedding n
    root_coroot_two := dot_self
    reflectionPerm := reflect
    reflectionPerm_root := reflect_rootLattice
    reflectionPerm_coroot := reflect_weightLattice }
  indices := inferInstance
  characters := inferInstance
  cocharacters := inferInstance

theorem sl_root (n : ℕ) (p : Index n) :
    (sl n).datum.root p = quotientEquiv n (Submodule.Quotient.mk (diff p)) :=
  (quotientEquiv_mk _).symm

theorem pgl_coroot (n : ℕ) (p : Index n) :
    (pgl n).datum.coroot p = quotientEquiv n (Submodule.Quotient.mk (diff p)) :=
  (quotientEquiv_mk _).symm

theorem sl_dual (n : ℕ) : (sl n).dual = pgl n := rfl

def slDualEquiv (n : ℕ) : RootPairing.Equiv (sl n).dual.datum (pgl n).datum :=
  RootPairing.Equiv.id _

/-- Pullback along SLₙ → GLₙ, with the natural inclusion on cocharacters. -/
def glToSL (n : ℕ) : RootPairing.Hom (gl n).datum (sl n).datum where
  weightMap := restrict n
  coweightMap := (ZeroSum n).subtype
  indexEquiv := Equiv.refl _
  weight_coweight_transpose := rfl
  root_weightMap := rfl
  coroot_coweightMap := rfl

/-- Pullback along GLₙ → PGLₙ, with restriction on cocharacters. -/
def pglToGL (n : ℕ) : RootPairing.Hom (pgl n).datum (gl n).datum where
  weightMap := (ZeroSum n).subtype
  coweightMap := restrict n
  indexEquiv := Equiv.refl _
  weight_coweight_transpose :=
    LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ dotProduct_comm x.val y
  root_weightMap := rfl
  coroot_coweightMap := rfl

/-- The coroots generate the full cocharacter lattice integrally. -/
theorem sl_coroot_span (n : ℕ) :
    Submodule.span ℤ (Set.range (sl n).datum.coroot) = ⊤ := by
  apply Submodule.map_injective_of_injective (ZeroSum n).subtype_injective
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
  exact span_diff n

theorem pgl_root_span (n : ℕ) :
    Submodule.span ℤ (Set.range (pgl n).datum.root) = ⊤ :=
  sl_coroot_span n

end LFInfra.RootTits
