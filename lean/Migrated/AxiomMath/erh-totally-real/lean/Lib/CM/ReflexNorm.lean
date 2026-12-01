import Lib.General.NumberTheory.TotallyRealBase
import Lib.Adelic.Adeles.IdeleModulus
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! # The type norm from a splitting field of the marked CM type

Milne, *Complex Multiplication*, Proposition 1.26. For a field containing
the conjugates of the CM field, take the relative norm along each marked
embedding and then multiply in the original CM field. -/

noncomputable section

namespace New.CMType

open NumberField IsDedekindDomain
open scoped Classical

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

/-- Relative norm for the copy of the CM field specified by the embedding. -/
def fieldNormAlong (f : E →+* K) : K →* E :=
  letI := f.toAlgebra
  Algebra.norm E

/-- Relative norm on finite adeles for the same embedding. -/
def finiteNormAlong (f : E →+* K) : 𝔸f K →* 𝔸f E :=
  letI := f.toAlgebra
  adeleNorm E K

/-- Relative norm on the integer rings for the same embedding. -/
def intNormAlong (f : E →+* K) : 𝓞 K →* 𝓞 E :=
  letI := f.toAlgebra
  Algebra.intNorm (𝓞 E) (𝓞 K)

/-- Relative norm on integral ideals for the same embedding. -/
def idealNormAlong (f : E →+* K) : Ideal (𝓞 K) →* Ideal (𝓞 E) :=
  letI := f.toAlgebra
  (Ideal.relNorm (𝓞 E)).toMonoidHom

theorem finiteNormAlong_diagonal (f : E →+* K) (x : K) :
    finiteNormAlong f (algebraMap K (𝔸f K) x) = algebraMap E (𝔸f E) (fieldNormAlong f x) := by
  let _ := f.toAlgebra
  exact adeleNorm_algebraMap E K x

theorem idealNormAlong_principal (f : E →+* K) (x : 𝓞 K) :
    idealNormAlong f (Ideal.span {x}) = Ideal.span {intNormAlong f x} := by
  let _ := f.toAlgebra
  exact Ideal.relNorm_singleton (𝓞 E) x

theorem intNormAlong_coe (f : E →+* K) (x : 𝓞 K) :
    (intNormAlong f x : E) = fieldNormAlong f (x : K) := by
  let _ := f.toAlgebra
  exact Algebra.algebraMap_intNorm (A := 𝓞 E) (B := 𝓞 K) (K := E) (L := K) x

theorem finiteNormAlong_integral (f : E →+* K) {x : 𝔸f K} (hx : x ∈ Ô K) :
    finiteNormAlong f x ∈ Ô E := by
  let _ := f.toAlgebra
  exact adeleNorm_mem_Ô hx

section Marked

variable (E : Type) [Field E] [CMType E]

/-- The lift of a physical CM embedding to the Galois closure. -/
abbrev normalMark (v : InfinitePlace E) := (toGaloisClosureC E (Φ v)).toRingHom

/-- The reflex norm after composing with the norm from the Galois closure
to the reflex field. This formula also applies to imprimitive CM types. -/
def splittingNorm : galoisClosureC E →* E := ∏ v : InfinitePlace E, fieldNormAlong (normalMark E v)

/-- The corresponding multiplicative map on finite adeles. -/
def splittingFiniteNorm : 𝔸f (galoisClosureC E) →* 𝔸f E := ∏ v : InfinitePlace E, finiteNormAlong (normalMark E v)

/-- The corresponding multiplicative map on integral ideals. -/
def splittingIdealNorm : Ideal (𝓞 (galoisClosureC E)) →* Ideal (𝓞 E) := ∏ v : InfinitePlace E, idealNormAlong (normalMark E v)

def splittingIntNorm : 𝓞 (galoisClosureC E) →* 𝓞 E := ∏ v : InfinitePlace E, intNormAlong (normalMark E v)

theorem splittingFiniteNorm_diagonal (x : galoisClosureC E) :
    splittingFiniteNorm E (algebraMap _ (𝔸f _) x) = algebraMap _ (𝔸f E) (splittingNorm E x) := by
  simp [splittingFiniteNorm, splittingNorm, MonoidHom.finsetProd_apply, finiteNormAlong_diagonal, map_prod]

theorem splittingFiniteNorm_principalIdele (x : (galoisClosureC E)ˣ) :
    (principalIdele x).map (splittingFiniteNorm E) = principalIdele (x.map (splittingNorm E)) :=
  Units.ext (splittingFiniteNorm_diagonal E _)

theorem splittingIdealNorm_principal (x : 𝓞 (galoisClosureC E)) :
    splittingIdealNorm E (Ideal.span {x}) = Ideal.span {splittingIntNorm E x} := by
  simp [splittingIdealNorm, splittingIntNorm, MonoidHom.finsetProd_apply, idealNormAlong_principal, Ideal.prod_span_singleton]

theorem splittingIntNorm_coe (x : 𝓞 (galoisClosureC E)) :
    (splittingIntNorm E x : E) = splittingNorm E (x : galoisClosureC E) := by
  simp [splittingNorm, splittingIntNorm, MonoidHom.finsetProd_apply, intNormAlong_coe]

theorem splittingFiniteNorm_integral {x : 𝔸f (galoisClosureC E)} (hx : x ∈ Ô (galoisClosureC E)) :
    splittingFiniteNorm E x ∈ Ô E := by
  simp only [splittingFiniteNorm, MonoidHom.finsetProd_apply]
  exact Subring.prod_mem _ fun _ _ ↦ finiteNormAlong_integral _ hx

end Marked

end New.CMType
