import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldPrimaryRank.Form
import Conjectures.CenterManuscripts.FieldPrimaryRank.Projector

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Geo

open Adic
abbrev Idx := Fin 3
abbrev Addr := (Fin 5) ⊕ (Idx × Idx)
abbrev Poly := Form Addr
abbrev Pred (F : Type) := Poly → (Addr → F) → Prop
variable {F : Type} [Field F]
def exactP : Pred F := fun P x => run x P = 0
def probe (r : ℕ) : Pred F := fun P x => ∀ d : ℕ, d ≤ r →
    (∀ i, IsIntegral ℤ ((d:F)*x i)) → Test P d r x

def coeff (W : Projective F) : Fin 5 → F := ![W.a₁,W.a₂,W.a₃,W.a₄,W.a₆]
def bundle (W : Projective F) (v w z : Vec F) : Addr → F :=
  Sum.elim (coeff W) (fun x => ![v,w,z] x.1 x.2)
def symb (i : Fin 5) : Poly := MvPolynomial.X (.inl i)
def base : Projective Poly := ⟨symb 0,symb 1,symb 2,symb 3,symb 4⟩
def vec (i : Idx) : Vec Poly := fun j => MvPolynomial.X (.inr (i,j))
def traceP : Poly := vec 0 0 + vec 0 1 + vec 0 2 - 1
def curveP : Poly :=
  let v := vec 0
  v 1 ^ 2 * v 2 + base.a₁ * v 0 * v 1 * v 2 + base.a₃ * v 1 * v 2 ^ 2 -
    (v 0 ^ 3 + base.a₂ * v 0 ^ 2 * v 2 + base.a₄ * v 0 * v 2 ^ 2 + base.a₆ * v 2 ^ 3)
def minor (i j : Idx) : Poly :=
  let a := base.addXYZ (vec 0) (vec 1)
  a i * vec 2 j - a j * vec 2 i

def Frame (R : Pred F) (W : Projective F) (A : Rows F) :=
  R traceP (bundle W (fun i => A i i) 0 0) ∧ ∀ i, R curveP (bundle W (A i) 0 0)
def Bridge (R : Pred F) (W : Projective F) (A : Rows F) (w : Vec F) (B : Rows F) :=
  ∀ i j k l, R (minor k l) (bundle W (A i) w (B j))

variable (W : Projective F) (v w z : Vec F)

lemma run_base : base.map (run (bundle W v w z)) = W := by
  ext <;> simp only [map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,base,symb,run_X] <;> rfl

lemma run_vec (i : Idx) :
    (run (bundle W v w z)) ∘ vec i = ![v,w,z] i := by
  funext j;exact run_X _ _

lemma run_add (i : Idx) : run (bundle W v w z) (base.addXYZ (vec 0) (vec 1) i) =
    W.addXYZ v w i := by
  have h := map_addXYZ (W':=base) (run (bundle W v w z)) (vec 0) (vec 1)
  rw [run_base,run_vec,run_vec] at h
  exact congrFun h.symm i

lemma bridge_iff (A B : Rows F) : Bridge exactP W A w B ↔
    ∀ i j, Cross (W.addXYZ (A i) w) (B j) := by
  simp only [Bridge,exactP,minor,map_sub,map_mul,run_add,sub_eq_zero,Cross]
  simp only [vec,run_X];rfl

lemma frame_iff (A : Rows F) : Frame exactP W A ↔
    (∑ i, A i i) = 1 ∧ ∀ i, W.Equation (A i) := by
  simp only [Frame,exactP,traceP,curveP,map_sub,map_add,map_mul,map_pow,map_one,
    Fin.sum_univ_three,sub_eq_zero (b:=(1:F)),equation_iff]
  simp only [base,symb,vec,run_X];rfl

lemma frame_of_system {P : W.toAffine.Point} {A : Rows F} [NumberField F]
    (h : system W P A) : Frame exactP W A := by
  refine (frame_iff W A).mpr ⟨h.2.1,fun i => ?_⟩
  obtain ⟨c,hc⟩ := h.2.2 i
  rw [hc]
  by_cases hu : c = 0
  · simp [hu,equation_iff]
  exact (equation_smul _ (isUnit_iff_ne_zero.mpr hu)).mpr (ns P).1

lemma bridge_of_sum [DecidableEq F] {P Q T : W.toAffine.Point} {A B : Rows F}
    (ha : ∀ i, ∃ c : F, A i = c • row P) (hb : ∀ i, ∃ c : F, B i = c • row Q)
    (he : Q=P+T) : Bridge exactP W A (row T) B := by
  apply (bridge_iff W _ _ _).mpr
  intro i j
  obtain ⟨c,hc⟩ := ha i
  obtain ⟨d,hd⟩ := hb j
  rw [hc,hd,show W.addXYZ (c • row P) (row T) = (c*1)^2 • W.addXYZ (row P) (row T)
    by simpa using W.addXYZ_smul (row P) (row T) c 1]
  have h := cross_of_sum (ns P) (ns T) (ns Q) (by rw [rep,rep,rep,he])
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination ((c * 1)^2*d) * h i j

lemma select_row [W.IsElliptic] {A : Rows F} (h : Frame exactP W A) :
    ∃ i, W.Nonsingular (A i) := by
  obtain ⟨ht,he⟩ := (frame_iff W A).mp h
  by_contra! hn
  have hz (i) : A i = 0 := by
    by_contra hc;exact hn i (regular hc (he i))
  simp [hz] at ht
end Geo

end
end PRank
