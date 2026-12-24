import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_BSD_RADCOM_ST_QScalar

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/QuaternionMk.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.QuaternionMk -/
 public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

def qmk (a b c d : ℝ) : ℍ := ⟨a,b,c,d⟩

@[simp] theorem qmk_re (a b c d : ℝ) : (qmk a b c d).re = a := rfl
@[simp] theorem qmk_imI (a b c d : ℝ) : (qmk a b c d).imI = b := rfl
@[simp] theorem qmk_imJ (a b c d : ℝ) : (qmk a b c d).imJ = c := rfl
@[simp] theorem qmk_imK (a b c d : ℝ) : (qmk a b c d).imK = d := rfl

theorem qmk_eta (x : ℍ) : qmk x.re x.imI x.imJ x.imK = x := rfl

theorem qmk_eq (a b c d : ℝ) :
    qmk a b c d = a • (1:ℍ) + b • qi + c • qj + d • qk := by ext <;> simp

theorem qmk_zero : qmk 0 0 0 0 = 0 := rfl
theorem qmk_one : qmk 1 0 0 0 = 1 := rfl
theorem qmk_i : qmk 0 1 0 0 = qi := rfl
theorem qmk_j : qmk 0 0 1 0 = qj := rfl
theorem qmk_k : qmk 0 0 0 1 = qk := rfl

theorem continuous_qmk {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => qmk (a x) (b x) (c x) (d x) := by
  simp only [qmk_eq]
  fun_prop

theorem continuousAt_qmk {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ} {x : X}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hc : ContinuousAt c x)
    (hd : ContinuousAt d x) :
    ContinuousAt (fun y => qmk (a y) (b y) (c y) (d y)) x := by
  simp only [qmk_eq]
  fun_prop

end OAI.NumberTheory.BSD.RADCOM
