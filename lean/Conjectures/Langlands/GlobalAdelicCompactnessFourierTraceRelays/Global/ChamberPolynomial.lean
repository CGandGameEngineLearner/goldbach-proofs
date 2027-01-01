import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.TranslatedRays
import Mathlib.Algebra.MvPolynomial.Funext

namespace LanglandsBCKit.GlobalInterfaces

/-! Recover the multivariable polynomial from translated rays in
the nonnegative lattice. There is no requirement that an individual
mode be visible on the particular ray used in the limit. -/

noncomputable section
namespace LanglandsBCGlobal.Arthur.Chamber

open Filter Topology
variable {ι : Type*}

def value (p : MvPolynomial ι ℂ) (x : ι → ℕ) :=
  MvPolynomial.eval (fun i => (x i : ℂ)) p

theorem along (p : MvPolynomial ι ℂ) : Along (value p) := by
  intro x v
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,by simp [value]⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,fun n => by rw [Polynomial.eval_add,hP,hQ]; simp [value]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    refine ⟨P * (Polynomial.C (x i : ℂ) + Polynomial.X * Polynomial.C (v i : ℂ)),?_⟩
    intro n
    rw [Polynomial.eval_mul,hP]
    simp [value,nsmul_eq_mul]

theorem weighted {a : (ι → ℕ) → ℂ} (ha : Oscillatory a) (p : MvPolynomial ι ℂ) :
    Oscillatory (fun x => value p x * a x) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [value] using ha.scale c
  | add p q hp hq => simpa [value,add_mul,Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    convert hp.coordinate (fun x => (x i : ℂ)) (by simp) using 1
    funext x
    simp only [value,map_mul,MvPolynomial.eval_X]
    ring

theorem faithful : Function.Injective (value (ι := ι)) := by
  intro p q he
  apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => (n : ℂ)))
    (fun _ => Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
  intro x hx
  choose y hy using fun i => hx i (Set.mem_univ i)
  exact (congrArg (fun z => MvPolynomial.eval z p) (funext hy)).symm.trans
    ((congrFun he y).trans (congrArg (fun z => MvPolynomial.eval z q) (funext hy)))

theorem matching {F G : (ι → ℕ) → ℂ} {p q : MvPolynomial ι ℂ} {w : ι → ℕ}
    (hg : Expansion w F (value p)) (hs : Expansion w G (value q))
    (h : ∀ x, Tendsto (fun n : ℕ => F (x+n • w) - G (x+n • w)) atTop (𝓝 0)) :
    p = q := faithful (compare (along p) (along q) hg hs h)

end LanglandsBCGlobal.Arthur.Chamber
end

end LanglandsBCKit.GlobalInterfaces
