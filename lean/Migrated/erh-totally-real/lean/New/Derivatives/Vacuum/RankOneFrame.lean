import Lib.Shimura.Uniformisation.AdelicFrames

/-!
# The standard frame in rank one

In the vocabulary of adelic frames (`Lib/Shimura/Uniformisation/AdelicFrames.lean`), a complex point
at infinite level is a frame `x`, a reflection `J` and marked points. In rank one the only
reflection is `1`, and the standard frame `x = 1`, whose lattice is `𝓞 E`, is a signed frame for
the form `1`. This is the moduli point of the complex torus `ℂ^Φ / Φ(𝓞 E)` of a CM field `E` with
its CM type `Φ`, for every CM type: no condition on the type enters.

## Main statements

* `New.Variety.isReflection_one`: the matrix `1` of size one is a reflection.
* `New.Variety.isSignedFrame_one`: the frame `1` with the reflection `1` is a signed frame.
* `New.Variety.rankOneModuliPoint`: the corresponding moduli point, with no marked point.
-/

noncomputable section

open NumberField Matrix ComplexOrder

namespace New.Variety

variable {E : Type} [Field E] [CMBase E]

/-- In rank one the identity matrix is a reflection: it is `1` on the whole line. -/
lemma isReflection_one : IsReflection (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨fun _ ↦ 2, fun _ ↦ 1, by simp [dotProduct], ?_⟩
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [vecMulVec_apply]
  norm_num

/-- The standard frame `1` is a frame for the form `1`. -/
lemma isFrameFor_one_one {n : Type} [Fintype n] [DecidableEq n] :
    IsFrameFor (1 : Matrix n n E) (1 : GL n (𝔸f E)) :=
  ⟨1, by simp⟩

/-- In rank one, the standard frame `1` with the reflection `1` is a signed frame, for the form
`1`: the form is positive definite at every infinite place. -/
lemma isSignedFrame_one :
    IsSignedFrame (E := E) (1 : GL (Fin 1) (𝔸f E)) (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨1, isFrameFor_one_one, fun w ↦ ?_⟩
  have h : ((1 : Matrix (Fin 1) (Fin 1) E).map (Φ w) *
      if w = v₀ then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 1) = 1 := by
    simp
  rw [h]
  exact Matrix.PosDef.one

variable (E) in
/-- The moduli point of rank one of the standard frame: the lattice `𝓞 E`, the reflection `1`,
no marked point. Its torus is `ℂ^Φ / Φ(𝓞 E)`. -/
def rankOneModuliPoint : ModuliPoint E (Fin 1) 0 where
  frame := 1
  reflection := 1
  markedPoint := Fin.elim0
  isSignedFrame := isSignedFrame_one
  isReflection := isReflection_one

end New.Variety
