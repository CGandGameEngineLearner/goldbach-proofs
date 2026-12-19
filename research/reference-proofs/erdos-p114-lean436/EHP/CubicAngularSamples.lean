module

public import EHP.TrigonometricSignMesh
public import EHP.CubicSampledHeight

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- At fixed height the cubic slice test in degree n = k+3 has
trigonometric degree at most 4n-6 in the source direction. -/
theorem cubicPhaseTest_trigDegree (k : ℕ) (α β f g h : ℝ) :
    TrigDegreeLE (4*k+6) (fun θ => cubicPhaseTest ((k:ℝ)+3) α β f g θ h) := by
  let y := fun θ : ℝ => Real.sin (((k:ℝ)+3)*θ+α)
  let x := fun θ : ℝ => Real.cos (((k:ℝ)+3)*θ+α)
  let j := fun θ : ℝ => Real.sin (((k:ℝ)+1)*θ+α)
  let r := fun θ : ℝ => Real.sin ((k:ℝ)*θ+(α+β))
  let s := fun θ : ℝ => Real.sin (2*θ)
  let c := fun θ : ℝ => Real.cos (2*θ)
  have hy : TrigDegreeLE (k+3) y := by simpa [y] using TrigDegreeLE.sin (k+3) α
  have hx : TrigDegreeLE (k+3) x := by simpa [x] using TrigDegreeLE.cos (k+3) α
  have hj : TrigDegreeLE (k+1) j := by simpa [j] using TrigDegreeLE.sin (k+1) α
  have hr : TrigDegreeLE k r := TrigDegreeLE.sin k (α+β)
  have hs : TrigDegreeLE 2 s := by simpa [s] using TrigDegreeLE.sin 2 0
  have hc : TrigDegreeLE 2 c := by simpa [c] using TrigDegreeLE.cos 2 0
  have A := ((hy.pow 2).mul (hr.pow 2)).const_mul (g^2)
  have B := (hy.mul (hj.pow 3)).const_mul (4/27*f^3)
  have C := ((hs.mul hy).mul hr).const_mul (2*h*f*g)
  have H := ((hs.pow 2).mono (show 2*2 ≤ 4*k+6 by omega)).sub
    (((hj.pow 2).const_mul (4/3)).mono (show (k+1)*2 ≤ 4*k+6 by omega))
  have D := H.const_mul (h^2*f^2)
  have E := (hx.mul hr).const_mul (4*h^3*g)
  have G := hc.const_mul (4*h^4*f)
  have total := ((((((A.mono (show (k+3)*2+k*2 ≤ 4*k+6 by omega)).add (B.mono (by omega))).add
    (C.mono (by omega))).add D).add (E.mono (by omega))).add (G.mono (by omega))).sub
    ((TrigDegreeLE.const (4*h^6)).mono (Nat.zero_le _))
  simpa only [cubicPhaseTest,y,x,j,r,s,c,show (k:ℝ)+3-2=(k:ℝ)+1 by ring,
    add_sub_cancel_right,add_assoc,mul_assoc] using total

/-- Positive samples on a uniform angular grid give a lower bound on the
positive angular measure. All phases, magnitudes and heights are allowed. -/
theorem cubic_sampled_angle_lower (k : ℕ) (α β f g h a w : ℝ) (hw : 0<w)
    (m : ℕ) (ha : -Real.pi ≤ a) (hb : a+(m:ℝ)*w ≤ Real.pi)
    (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ i∈s, 0<cubicPhaseTest ((k:ℝ)+3) α β f g (a+(i:ℝ)*w) h) :
    ENNReal.ofReal (((s.card-2*(4*k+6):ℕ):ℝ)*w) ≤
      volume ({θ : ℝ | 0<cubicPhaseTest ((k:ℝ)+3) α β f g θ h} ∩ Ioc a (a+(m:ℝ)*w)) :=
  (cubicPhaseTest_trigDegree k α β f g h).sampled_positive_measure
    (by unfold cubicPhaseTest; fun_prop) a w hw m ha hb s hs hp

end EHP
