import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Close
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxShear

namespace SFD.Tilt
noncomputable section
open Filter SFP SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
variable (R : Tilt)

def GMove : Prop :=
  ∀ (A : Frame) (t z : A.I → ℤ) (e m : A.I → ℕ), (∀ i, 0 < m i) →
    A.B (A.z fun i => (m i:ℤ)) → A.B (A.z fun i => (e i:ℤ)) →
    ¬ A.B (A.z t) → A.Close (A.zz t) (A.zz z) → A.zz t ≠ A.zz z →
    ∀ (w : A.I → Word) (p : A.I → Pt), (∀ i, R.raw (t i) (e i) (w i) (p i)) →
    ∀ᶠ i in A.U.toFilter, ∃ v q, R.raw (z i) (e i) v q ∧
      ∀ j, p i j ≡ q j [ZMOD m i]

def AMove : Prop :=
  ∀ (A : Frame) (t z : A.I → ℤ) (e m : A.I → ℕ), (∀ i, 0 < m i) →
    A.B (A.z fun i => (m i:ℤ)) → A.B (A.z fun i => (e i:ℤ)) →
    ¬ A.B (A.z t) → A.Close (A.zz t) (A.zz z) → A.zz t ≠ A.zz z →
    ∀ (a u : A.I → Word) (r s : Fin 3) (n : A.I → ℕ) (p : A.I → Pt),
    r ≠ s → A.boundedWord a → A.boundedWord u →
    (∀ i, R.raw (t i) (e i) (tailWord (a i) r s (2*n i) (u i)) (p i)) →
    ∀ᶠ i in A.U.toFilter, ∃ N q, R.raw (z i) (e i) (tailWord (a i) r s (2*N) (u i)) q ∧
      ∀ j, p i j ≡ q j [ZMOD m i]

end
end SFD.Tilt
