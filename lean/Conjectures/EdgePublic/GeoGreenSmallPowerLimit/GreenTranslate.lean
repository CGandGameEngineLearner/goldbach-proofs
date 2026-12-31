import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Lattice

noncomputable section
namespace GLim.Tri
open Topology
open scoped Real

def d := Real.sqrt (π/b)
def τ : ℂ := 1/2+Complex.I*b

lemma bPositive : 0 < b := by unfold b; positivity
lemma d_pos : 0 < d := by have := bPositive; unfold d; positivity
lemma d_sq : d^2 = π/b := by have := bPositive; exact Real.sq_sqrt (by positivity)
lemma τ_im : τ.im = b := by simp [τ]
lemma τ_im_pos : 0 < τ.im := τ_im.symm ▸ bPositive

def translate (z : ℂ) : UnitAddTorus (Fin 2) :=
  ![(((z.re-z.im/(2*b))/d : ℝ) : UnitAddCircle), ((z.im/(b*d) : ℝ) : UnitAddCircle)]

lemma continuous_translate : Continuous translate := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (AddCircle.continuous_mk' (1:ℝ)).comp
      (show Continuous (fun z : ℂ => (z.re-z.im/(2*b))/d) by fun_prop)
  · exact (AddCircle.continuous_mk' (1:ℝ)).comp
      (show Continuous (fun z : ℂ => z.im/(b*d)) by fun_prop)

lemma translate_add (z w : ℂ) : translate (z+w) = translate z + translate w := by
  funext i
  fin_cases i
  · change (((((z+w).re-(z+w).im/(2*b))/d : ℝ) : UnitAddCircle)) =
      (((z.re-z.im/(2*b))/d : ℝ) : UnitAddCircle) + (((w.re-w.im/(2*b))/d : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_add,Complex.add_re,Complex.add_im]
    congr 1
    ring
  · change (((z+w).im/(b*d) : ℝ) : UnitAddCircle) =
      ((z.im/(b*d) : ℝ) : UnitAddCircle) + ((w.im/(b*d) : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_add,Complex.add_im, add_div]

lemma translate_zero : translate 0 = 0 := by
  simpa only [zero_add,add_eq_left] using (translate_add 0 0).symm

lemma translate_surjective : Function.Surjective translate := by
  intro x
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (x 1)
  let z : ℂ := ⟨d*(u+v/2),b*d*v⟩
  have hb := bPositive
  have hd := d_pos
  have h₁ : (z.re-z.im/(2*b))/d = u := by
    dsimp only [z]
    field_simp
    ring
  have h₂ : z.im/(b*d) = v := by
    dsimp only [z]
    field_simp
  refine ⟨z,?_⟩
  funext i
  fin_cases i
  · change (((z.re-z.im/(2*b))/d : ℝ) : UnitAddCircle) = x 0
    rw [h₁]
    exact hu
  · change ((z.im/(b*d) : ℝ) : UnitAddCircle) = x 1
    rw [h₂]
    exact hv

end GLim.Tri
end
