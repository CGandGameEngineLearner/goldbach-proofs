
import Mathlib.Tactic.LinearCombination
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.Functoriality
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Ring.Int.Units

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace EllipticTorus
open Matrix ProjGenLinGroup

abbrev PGL₂ := ProjGenLinGroup (Fin 2) ℂ
abbrev GL₂ := GLc (Fin 2)

def d : ℂˣ →* GL₂ where
  toFun z := diag ![z,1]
  map_one' := by
    have h : (![1,1] : Tor (Fin 2)) = 1 := by funext i; fin_cases i <;> rfl
    rw [h, map_one]
  map_mul' z t := by
    rw [← map_mul]
    congr 1
    funext i
    fin_cases i <;> simp

def embed : ℂˣ →* PGL₂ := mk.comp d
def s := embed (-1)
def flip : GL₂ := GeneralLinearGroup.mkOfDetNeZero !![0,1;1,0] (by simp [det_fin_two])
def w := mk flip

theorem val_d (z : ℂˣ) : (d z).val = diagonal ![(z : ℂ),1] := by
  rw [show d z = diag ![z,1] from rfl, diag_val]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem val_flip : flip.val = !![0,1;1,0] := rfl

theorem faithful : Function.Injective embed := by
  intro x y h
  obtain ⟨u,e⟩ := mk_eq_mk_iff.mp (show mk (d x) = mk (d y) from h)
  have E : (d x).val * diagonal (fun _ => (u : ℂ)) = (d y).val := congrArg Units.val e
  have a := congrFun (congrFun E 1) 1
  have b := congrFun (congrFun E 0) 0
  simp [val_d,mul_diagonal] at a b
  exact Units.ext (by simpa [a] using b)

theorem flip_sq : flip * flip = 1 := by
  apply Units.ext
  rw [Units.val_mul,val_flip]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem w_sq : w * w = 1 := by rw [w, ← map_mul, flip_sq, map_one]

theorem inversion (z : ℂˣ) : w * embed z = embed z⁻¹ * w := by
  change mk flip * mk (d z) = mk (d z⁻¹) * mk flip
  rw [← map_mul, ← map_mul, mk_eq_mk_iff]
  refine ⟨z⁻¹,Units.ext ?_⟩
  change (flip.val * (d z).val) * diagonal (fun _ => (↑(z⁻¹) : ℂ)) =
    (d z⁻¹).val * flip.val
  rw [val_d, val_d, val_flip]
  ext i j
  rw [mul_diagonal, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp

theorem w_commutes : Commute w s := by
  unfold s
  rw [Commute, SemiconjBy, inversion]
  simp

theorem w_outside : w ∉ embed.range := by
  rintro ⟨z,h⟩
  obtain ⟨u,e⟩ := mk_eq_mk_iff.mp (show mk (d z) = mk flip from h)
  have E : (d z).val * diagonal (fun _ => (u : ℂ)) = flip.val := congrArg Units.val e
  have := congrFun (congrFun E 0) 1
  simp [val_d, val_flip, mul_diagonal] at this

theorem diagonal_class (g : GL₂) (b : g.val 0 1 = 0) (c : g.val 1 0 = 0) :
    mk g ∈ embed.range := by
  have h := GeneralLinearGroup.det_ne_zero g
  rw [det_fin_two, b, zero_mul, sub_zero] at h
  obtain ⟨ha,hd⟩ := mul_ne_zero_iff.mp h
  let a := Units.mk0 _ ha
  let t := Units.mk0 _ hd
  refine ⟨a/t, mk_eq_mk_iff.mpr ⟨t,Units.ext ?_⟩⟩
  change (d (a/t)).val * diagonal (fun _ => (t : ℂ)) = g.val
  rw [val_d]
  ext i j
  rw [mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [a,t,b,c,hd]

theorem dichotomy (g : GL₂) (h : Commute (mk g) s) :
    mk g ∈ embed.range ∨ mk g * w ∈ embed.range := by
  have H : mk (g * d (-1)) = mk (d (-1) * g) := by rw [map_mul,map_mul]; exact h.eq
  obtain ⟨u,e⟩ := mk_eq_mk_iff.mp H
  have E : (g.val * (d (-1)).val) * diagonal (fun _ => (u : ℂ)) =
      (d (-1)).val * g.val := congrArg Units.val e
  have a := congrFun (congrFun E 0) 0
  have b := congrFun (congrFun E 0) 1
  have c := congrFun (congrFun E 1) 0
  have f := congrFun (congrFun E 1) 1
  simp [val_d,mul_diagonal,diagonal_mul] at a b c f
  by_cases hu : (u : ℂ) = 1
  · left
    apply diagonal_class
    · rw [hu, mul_one] at b
      linear_combination b / 2
    · rw [hu, mul_one] at c
      linear_combination -c / 2
  · right
    rw [w, ← map_mul]
    have ha : g.val 0 0 = 0 := by
      by_contra hn
      exact hu (mul_left_cancel₀ hn (by simpa using a))
    have hf : g.val 1 1 = 0 := by
      by_contra hn
      exact hu (mul_left_cancel₀ hn (by simpa using f))
    apply diagonal_class <;> simp [val_flip, Matrix.mul_apply, ha, hf]

theorem centralizer (x : PGL₂) :
    Commute x s ↔ x ∈ embed.range ∨ x * w ∈ embed.range := by
  constructor
  · obtain ⟨g,rfl⟩ := mk_surjective x
    exact dichotomy g
  · rintro (⟨z,rfl⟩ | ⟨z,h⟩)
    · exact (Commute.all z (-1)).map embed
    · have e : x = embed z * w := by rw [h, mul_assoc,w_sq,mul_one]
      rw [e]
      exact ((Commute.all z (-1)).map embed).mul_left w_commutes

theorem component_by_squares (x : PGL₂) :
    x ∈ embed.range ↔ ∃ y, Commute y s ∧ y*y = x := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (show 0 < 2 by decide)
    have hn : a ≠ 0 := fun h => z.ne_zero (by rw [← ha,h]; norm_num)
    let t := Units.mk0 a hn
    refine ⟨embed t, (Commute.all t (-1)).map embed, ?_⟩
    rw [← map_mul]
    exact congrArg embed (Units.ext (by simpa [t,pow_two] using ha))
  · rintro ⟨y,h,rfl⟩
    rcases (centralizer y).mp h with e | ⟨z,e⟩
    · exact embed.range.mul_mem e e
    · have E : y = embed z * w := by rw [e, mul_assoc,w_sq,mul_one]
      rw [E, mul_assoc, ← mul_assoc w, inversion, mul_assoc _ w, w_sq, mul_one,
        ← map_mul, mul_inv_cancel, map_one]
      exact embed.range.one_mem

end EllipticTorus

end LanglandsGroups.EndoscopyLGroup
