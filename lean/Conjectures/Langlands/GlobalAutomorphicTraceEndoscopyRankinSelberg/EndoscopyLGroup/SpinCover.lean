
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.ClassicalGroups
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace Spin
open Matrix ClassicalGroups
open scoped Kronecker

abbrev S := SpecialLinearGroup (Fin 2) ℂ
abbrev M := Matrix (Fin 4) (Fin 4) ℂ
def order : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

def prod : S × S →* GLc (Fin 4) :=
  MonoidHom.toHomUnits
    { toFun := fun g => reindexAlgEquiv ℂ ℂ order (g.1.val ⊗ₖ g.2.val)
      map_one' := by rw [show (1 : S × S).1.val = 1 by rfl, show (1 : S × S).2.val = 1 by rfl,
                          one_kronecker_one, map_one]
      map_mul' := by
        intro g h
        change reindexAlgEquiv ℂ ℂ order
          ((g.1.val*h.1.val) ⊗ₖ (g.2.val*h.2.val)) = _
        rw [mul_kronecker_mul, map_mul] }

theorem oriented (g : S × S) : (prod g).val.det = 1 := by
  change (reindex order order (g.1.val ⊗ₖ g.2.val)).det = _
  rw [det_reindex_self,det_kronecker,g.1.property,g.2.property,one_pow,one_mul]

def row : Fin 4 → Fin 2 := ![0,0,1,1]
def col : Fin 4 → Fin 2 := ![0,1,0,1]

theorem entry (g : S × S) (i j : Fin 4) :
    (prod g).val i j = g.1.val (row i) (row j) * g.2.val (col i) (col j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem pairing (A : M) (i j : Fin 4) :
    (Aᵀ * orth * A) i j = A 0 i * A 3 j - A 1 i * A 2 j -
      A 2 i * A 1 j + A 3 i * A 0 j := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,orth]
  ring

set_option maxHeartbeats 1000000 in
theorem orthogonal (g : S × S) : (prod g).valᵀ * orth * (prod g).val = orth := by
  ext i j
  rw [pairing]
  have e : orth i j = g.1.val.det * g.2.val.det * orth i j := by
    rw [g.1.property,g.2.property,one_mul,one_mul]
  conv_rhs => rw [e]
  simp only [entry,det_fin_two]
  fin_cases i <;> fin_cases j <;> simp [orth,row,col] <;> ring

def cover : S × S →* SO₄ :=
  prod.codRestrict SO₄ (fun g => ⟨orthogonal g, Units.ext (oriented g)⟩)

def minus : S := ⟨-1,by simp [det_fin_two]⟩

theorem cover_ker (g : S × S) :
    g ∈ cover.ker ↔ (g = 1 ∨ g = (minus,minus)) := by
  change (⟨prod g,_⟩ : SO₄) = 1 ↔ _
  constructor
  · intro h
    have H : (prod g).val = 1 := congrArg (fun x : SO₄ => x.val.val) h
    have p (i j : Fin 4) := (entry g i j).symm.trans (congrFun (congrFun H i) j)
    have a := p 0 0
    have b := p 0 1
    have c := p 1 0
    have d := p 1 1
    have e := p 0 2
    have f := p 2 0
    have t := p 2 2
    simp [row,col] at a b c d e f t
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (show g.1.val 0 0 * g.2.val 0 0 ≠ 0 by rw [a]; exact one_ne_zero)
    have b0 := b.resolve_left hx
    have c0 := c.resolve_left hx
    have e0 := e.resolve_right hy
    have f0 := f.resolve_right hy
    have d0 := mul_left_cancel₀ hx (a.trans d.symm)
    have t0 := mul_right_cancel₀ hy (a.trans t.symm)
    have sqr := g.1.property
    rw [det_fin_two, e0, zero_mul,sub_zero, ← t0, ← sq] at sqr
    rcases sq_eq_one_iff.mp sqr with h1|h1
    · left
      rw [h1,one_mul] at a
      apply Prod.ext <;> apply SpecialLinearGroup.ext <;> intro i j <;>
        fin_cases i <;> fin_cases j <;> simp [← t0,← d0,h1,a,b0,c0,e0,f0]
    · right
      rw [h1,neg_one_mul,neg_eq_iff_eq_neg] at a
      apply Prod.ext <;> apply SpecialLinearGroup.ext <;> intro i j <;>
        fin_cases i <;> fin_cases j <;> simp [minus,← t0,← d0,h1,a,b0,c0,e0,f0]
  · rintro (rfl|rfl)
    · exact map_one cover
    · apply Subtype.ext
      apply GeneralLinearGroup.ext
      intro i j
      change (prod (minus,minus)).val i j = (1 : M) i j
      rw [entry]
      fin_cases i <;> fin_cases j <;> simp [row,col,minus]

end Spin

end LanglandsGroups.EndoscopyLGroup
