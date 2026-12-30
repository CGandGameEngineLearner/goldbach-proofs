import Extract149
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

theorem perpendicular (s : Finset (Weight r)) (w : Weight r) (hw : w ∉ s) {X Y}
    (hx : X ∈ component C w) (hy : Y ∈ part C s) :
    (X.1 * Y.2ᴴ).trace = 0 ∧ (Y.1 * X.2ᴴ).trace = 0 := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    simp [part] at hy
    simp [hy]
  | @insert a s ha ih =>
    rw [part,Finset.iSup_insert] at hy
    obtain ⟨Z,hz,T,ht,rfl⟩ := Submodule.mem_sup.mp hy
    rw [Finset.mem_insert,not_or] at hw
    obtain ⟨l,k⟩ := ih hw.2 ht
    have f := comp_grade C hx
    have g := comp_grade C hz
    simp [Matrix.add_mul,Matrix.mul_add,l,k,orthogonal f g hw.1,orthogonal g f (Ne.symm hw.1)]

theorem value_add (s : Finset (Weight r)) (w : Weight r) (hw : w ∉ s) {X Y}
    (hx : X ∈ component C w) (hy : Y ∈ part C s) :
    value (X+Y) = value X + value Y := by
  obtain ⟨l,k⟩ := perpendicular C s w hw hx hy
  simp [value,Matrix.add_mul,Matrix.mul_add,l,k]

def AllPositive := ∀ w (X : DoubleMat m), X ∈ component C w → X ≠ 0 → 0 < value X

theorem tri_positive (h : AllPositive C) {X} (hx : X ∈ tri C) (hn : X ≠ 0) :
    0 < value X := by
  classical
  rw [tri_eq,Submodule.mem_iSup_iff_exists_finset] at hx
  obtain ⟨s,hs⟩ := hx
  induction s using Finset.induction_on generalizing X with
  | empty => simp at hs;exact (hn hs).elim
  | @insert a s ha ih =>
    rw [Finset.iSup_insert] at hs
    obtain ⟨Y,hy,Z,hz,rfl⟩ := Submodule.mem_sup.mp hs
    by_cases e : Y = 0
    · rw [e,zero_add] at hn ⊢
      exact ih hn hz
    by_cases f : Z = 0
    · rw [f,add_zero]
      exact h _ _ hy e
    rw [value_add C s a ha hy hz]
    exact add_pos (h _ _ hy e) (ih f hz)

#print axioms tri_positive
#print axioms value_add
