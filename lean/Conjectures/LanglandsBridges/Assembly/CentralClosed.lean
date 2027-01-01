import Conjectures.LanglandsBridges.Assembly.Core.Jordan

namespace V1Assembly
open LiuJordan

theorem centralClosed {B : Type} [Group B] (Y : Realization B) (S : Set B) :
    Closed ((Subgroup.centralizer S).map Y.ι) := by
  classical
  intro g hg
  have hm : g ∈ Y.ι.range := by
    apply Y.closed
    intro P hP
    apply hg P
    rintro _ ⟨b, _, rfl⟩
    exact hP _ ⟨b, rfl⟩
  obtain ⟨b, rfl⟩ := hm
  refine ⟨b, Subgroup.mem_centralizer_iff.mpr ?_, rfl⟩
  intro s hs
  apply Y.faithful
  rw [map_mul, map_mul]
  apply Units.ext
  ext i j
  let A := (Y.ι s).val
  let P : Poly Y.n :=
    (∑ k, MvPolynomial.C (A i k) * MvPolynomial.X (true,k,j)) -
    (∑ k, MvPolynomial.X (true,i,k) * MvPolynomial.C (A k j))
  have he (x : B) : eval (Y.ι x) P =
      (Y.ι s * Y.ι x).val i j - (Y.ι x * Y.ι s).val i j := by
    simp [P, LiuJordan.eval, Matrix.mul_apply, A]
  apply sub_eq_zero.mp
  rw [← he]
  apply hg P
  rintro _ ⟨x, hx, rfl⟩
  rw [he, ← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hx s hs, sub_self]

#print axioms centralClosed

end V1Assembly
