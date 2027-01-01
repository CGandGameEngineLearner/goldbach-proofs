
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.KLSRecursion


/-! Recovery of the local kernel and symmetry of the Z-function. -/
noncomputable section
namespace LFInfra.SatakeIC

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
  {w : Grading P} {k f g : Table P}

def Z (k f g : Table P) : Table P := g * k * f

theorem Z_forms (hr : bar w f = k * f) (hl : bar w g = g * k) :
    Z k f g = bar w g * f ∧ Z k f g = g * bar w f := by
  simp only [Z, hl, hr, mul_assoc, and_self]

theorem Z_symmetric (hf : Half w f) (hg : Half w g)
    (hr : bar w f = k * f) (hl : bar w g = g * k) : bar w (Z k f g) = Z k f g := by
  obtain ⟨l,r⟩ := Z_forms hr hl
  calc
    _ = bar w (bar w g * f) := congrArg _ l
    _ = g * bar w f := by rw [bar_mul hg.bounded.bar hf.bounded, bar_bar]
    _ = _ := r.symm

omit [DecidableEq P] in
theorem Unitriangular.mul (hf : Unitriangular f) (hg : Unitriangular g) :
    Unitriangular (f * g) := by
  intro x
  simp [hf x, hg x]

variable [Fintype P]

theorem kls_Z_symmetric (hk : Kernel w k) :
    let z := Z k (kls w .right k) (kls w .left k)
    bar w z = z := by
  have f := kls_spec .right hk
  have g := kls_spec .left hk
  exact Z_symmetric f.1 g.1 f.2 g.2

def rightKernel (w : Grading P) (f : Table P) := bar w f * unitInv w f
def leftKernel (w : Grading P) (g : Table P) := unitInv w g * bar w g

theorem Half.inverse_bar_mul (hf : Half w f) :
    bar w (unitInv w f) * bar w f = 1 := by
  rw [← bar_mul hf.bounded.unitInv hf.bounded, unitInv_mul w hf.diag, bar_one]

theorem Half.bar_mul_inverse (hf : Half w f) :
    bar w f * bar w (unitInv w f) = 1 := by
  rw [← bar_mul hf.bounded hf.bounded.unitInv, mul_unitInv w hf.diag, bar_one]

theorem rightKernel_spec (hf : Half w f) :
    Kernel w (rightKernel w f) ∧ bar w f = rightKernel w f * f := by
  unfold rightKernel
  refine ⟨⟨(hf.diag.bar w).mul (hf.diag.unitInv w), hf.bounded.bar.mul hf.bounded.unitInv,
    ?_⟩, ?_⟩
  · rw [bar_mul hf.bounded.bar hf.bounded.unitInv, bar_bar, ← mul_assoc, mul_assoc f,
      hf.inverse_bar_mul, mul_one, mul_unitInv w hf.diag]
  · rw [mul_assoc, unitInv_mul w hf.diag, mul_one]

theorem leftKernel_spec (hg : Half w g) :
    Kernel w (leftKernel w g) ∧ bar w g = g * leftKernel w g := by
  unfold leftKernel
  refine ⟨⟨(hg.diag.unitInv w).mul (hg.diag.bar w), hg.bounded.unitInv.mul hg.bounded.bar,
    ?_⟩, ?_⟩
  · rw [bar_mul hg.bounded.unitInv hg.bounded.bar, bar_bar, ← mul_assoc,
      mul_assoc _ g, mul_unitInv w hg.diag, mul_one, hg.inverse_bar_mul]
  · rw [← mul_assoc, mul_unitInv w hg.diag, one_mul]

theorem recover_right (hf : Half w f) (h : bar w f = k * f) : k = rightKernel w f := by
  rw [rightKernel, h, mul_assoc, mul_unitInv w hf.diag, mul_one]

theorem recover_left (hg : Half w g) (h : bar w g = g * k) : k = leftKernel w g := by
  rw [leftKernel, h, ← mul_assoc, unitInv_mul w hg.diag, one_mul]

theorem kernels_eq_iff (hf : Half w f) (hg : Half w g) :
    rightKernel w f = leftKernel w g ↔ bar w (bar w g * f) = bar w g * f := by
  rw [bar_mul hg.bounded.bar hf.bounded, bar_bar]
  constructor
  · intro h
    calc
      g * bar w f = g * (rightKernel w f * f) := congrArg (g * ·) (rightKernel_spec hf).2
      _ = bar w g * f := by rw [h, ← mul_assoc, ← (leftKernel_spec hg).2]
  · intro h
    have e := congrArg (fun a => unitInv w g * a * unitInv w f) h
    rw [← mul_assoc, unitInv_mul w hg.diag, one_mul, mul_assoc _ _ (unitInv w f),
      mul_assoc _ f, mul_unitInv w hf.diag, mul_one] at e
    exact e

theorem localICConsistency (hf : Half w f) (hg : Half w g) :
    (∃ k, Kernel w k ∧ bar w f = k * f ∧ bar w g = g * k) ↔
      bar w (bar w g * f) = bar w g * f := by
  rw [← kernels_eq_iff hf hg]
  constructor
  · rintro ⟨k, _, hr, hl⟩
    exact (recover_right hf hr).symm.trans (recover_left hg hl)
  · intro h
    obtain ⟨hk, hr⟩ := rightKernel_spec hf
    exact ⟨_, hk, hr, h.symm ▸ (leftKernel_spec hg).2⟩

theorem commonKernel (hf : Half w f) (hg : Half w g)
    (h : bar w (bar w g * f) = bar w g * f) :
    ∃! k, Kernel w k ∧ bar w f = k * f ∧ bar w g = g * k ∧
      k = bar w f * unitInv w f ∧ k = unitInv w g * bar w g ∧
      bar w (Z k f g) = Z k f g := by
  obtain ⟨k,hk,hr,hl⟩ := (localICConsistency hf hg).mpr h
  exact ⟨k, ⟨hk, hr, hl, recover_right hf hr, recover_left hg hl, Z_symmetric hf hg hr hl⟩,
    fun _ hx => (recover_right hf hx.2.1).trans (recover_right hf hr).symm⟩

end LFInfra.SatakeIC
