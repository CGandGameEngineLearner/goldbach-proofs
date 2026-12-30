import ScaleRegular
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

namespace Pair
variable (p : Pair T a)

open MvPolynomial

theorem eval_mem (q : Reg n K) :
    (fun t : Line K => eval (entriesInv (T.t (p.diagonal (t 0)))) q) ∈ weightSpan K 1 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact const_mem _
  | add q s h k => simp only [map_add]; exact Submodule.add_mem _ h k
  | mul_X q i h => simp only [map_mul,eval_X]; exact weightSpan.mul h (p.scale_entries i)

def coord (i : Fin r) : Line K →* K where
  toFun t := (p.diagonal (t 0) i : K)
  map_one' := by simp [p.diagonal_one]
  map_mul' := by intro x y; simp only [Pi.mul_apply,p.diagonal_mul,Units.val_mul]

theorem coord_power (i : Fin r) : ∃ d : ℤ, ∀ z : Kˣ, p.diagonal z i = z ^ d := by
  obtain ⟨q,hq⟩ := T.inverse i
  have h : ⇑(p.coord i) ∈ weightSpan K 1 := by
    have eq : ⇑(p.coord i) =
        (fun t : Line K => eval (entriesInv (T.t (p.diagonal (t 0)))) q) :=
      funext fun t => (hq _).symm
    rw [eq]
    exact p.eval_mem q
  obtain ⟨b,hb⟩ := weightSpan.character _ h
  refine ⟨b 0,fun z => Units.ext ?_⟩
  have e := DFunLike.congr_fun hb (fun _ => z)
  simpa [weightCharacter,wtEval,coord] using e.symm

theorem cocharacter : ∃ b : Weight r, ∀ z : Kˣ, p.diagonal z = coEval b z := by
  choose b hb using p.coord_power
  exact ⟨b,fun z => funext fun i => hb i z⟩
end Pair
