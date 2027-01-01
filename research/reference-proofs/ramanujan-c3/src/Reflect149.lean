import RankMove149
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

theorem act_product (g h : GLPoints m ℂ) (X : Square m) :
    actMatrix (g*h) X = actMatrix g (actMatrix h X) := by
  simp [actMatrix,Matrix.mul_assoc]

theorem reflect_grade {g : GLPoints m ℂ} (hg : g ∈ neutral B) {w y : Weight r}
    (k : ∀ t, ∃ s, g * D.target.t t * g⁻¹ = D.target.t s ∧ wtEval w s = wtEval y t)
    {X} (hx : graded D w X) : graded D y (actMatrix g⁻¹ X) := by
  refine ⟨stable _ ((neutral B).inv_mem hg) X hx.1,fun t => ?_⟩
  obtain ⟨s,h,e⟩ := k t
  rw [← act_product,show D.target.t t * g⁻¹ = g⁻¹ * D.target.t s by
    rw [← h,← mul_assoc,inv_mul_cancel_left],act_product,hx.2,e]
  simp [actMatrix]

theorem reflect_both {g : GLPoints m ℂ} (hg : g ∈ neutral B) {w y : Weight r}
    (k : ∀ t, ∃ s, g * D.target.t t * g⁻¹ = D.target.t s ∧ wtEval w s = wtEval y t)
    {X} (hx : homogeneous D w X) : homogeneous D y (both g⁻¹ X) := by
  refine ⟨reflect_grade hg k hx.1,?_⟩
  change graded D (-y) (actMatrix g⁻¹ X.2ᴴ)ᴴᴴ
  rw [Matrix.conjTranspose_conjTranspose]
  refine reflect_grade hg ?_ hx.2
  intro t
  obtain ⟨s,h,e⟩ := k t
  have a (b : Weight r) (x : SplitPoints r ℂ) : wtEval (-b) x = (wtEval b x)⁻¹ := by
    simp [wtEval,Finset.prod_inv_distrib]
  exact ⟨s,h,by rw [a,a,e]⟩

theorem reflection_unit : (reflection⁻¹).val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h : reflection.val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Reynolds.reflection,Matrix.mul_apply,Fin.sum_univ_two]
  rw [← dagger_inv _ h]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change star (star (Reynolds.reflection.val)) * star (Reynolds.reflection.val) = 1
  rw [star_star]
  exact Matrix.mem_unitaryGroup_iff.mp h

#print axioms reflect_both
#print axioms reflection_unit
