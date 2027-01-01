import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Col
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Conj

namespace MG

variable {A : Type} [CommRing A] {n : ℕ} [TopologicalSpace A] [IsTopologicalRing A]

def Good (F : Type) [Field F] [Algebra F A] (f : G A n → ℂ) :=
  (∀ (j : Fin n) (i : Fin j.val) (a : F) (x : G A n), N x →
    f (root j i (algebraMap F A a) * x) = f x) ∧
  (∀ (j : Fin n) (i : Fin j.val), ∃ B : Set A, IsOpen B ∧ 0 ∈ B ∧
    ∀ x : G A n, N x → ∀ a ∈ B, f (x * root j i a) = f x)

end MG
