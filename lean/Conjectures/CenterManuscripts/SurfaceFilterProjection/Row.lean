import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Quad

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)

def fac (i : Fin S.G.n) : ℚ :=
  (rad S.G i + S.η ^ 2 * ratB S.G i ^ 2) * (scale S.G S.G.k)^2
lemma scale_ne (j : ℕ) : scale S.G j ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast S.ok.Dc_pos.ne')
lemma fac_ne (i : Fin S.G.n) : S.fac i ≠ 0 :=
  mul_ne_zero (S.δ i) (pow_ne_zero _ (S.scale_ne _))

def loc (i : Fin S.G.n) : Fin 4 → ℚ[X] :=
  let t := adj S.η (S.τ i)
  ![C t.c0, C t.c1, C (t.α / (rad S.G i * scale S.G S.G.k)) * S.G.ρ i,
    C (t.β / scale S.G (S.G.k+1)) * S.G.ρ i]

def flag (i : Fin S.G.n) : ℕ := if (S.τ i).sq then 1 else 0
lemma bx_eq (i : Fin S.G.n) : S.G.bx i = 2*S.G.k-1+(S.flag i+1) := by
  have := k_ge S.G
  unfold bx flag
  rw [S.pt]
  cases h : (S.τ i).sq <;> simp [eraseTest,h] <;> omega

structure Rows where
  E : ℕ
  ep : 0 < E
  A : Fin 4 → ℤ[X]
  atLoc : ∀ i j, S.G.fQ i ^ 2 ∣ toQ (A j) - toQ S.G.F ^ S.flag i *
      (C ((E:ℚ)*S.fac i) * S.loc i j)

lemma rows : Nonempty S.Rows := by
  have hp : ∀ j, ∃ p : ℚ[X], ∀ i, S.G.fQ i^2 ∣ p - toQ S.G.F ^ S.flag i *
      (C (S.fac i) * S.loc i j) := fun j =>
    SubstEx.crt_fin _ _ (fun i i' h => (S.ok.cop i i' h).pow)
  choose p hp using hp
  obtain ⟨e,A,he,hA⟩ := SubstEx.clear_fam p
  refine ⟨⟨e,he,A,fun i j => ?_⟩⟩
  rw [show toQ (A j) = _ from hA j,map_mul]
  convert dvd_mul_of_dvd_right (hp j i) (C (e:ℚ)) using 1;ring

variable (P : S.Rows)

def sumRow {R : Type*} [CommRing R] (A : Fin 4 → R) (e x y : R) :=
  A 0 + A 1*e + A 2*x + A 3*y

lemma splitRow (i : Fin S.G.n) (e x y : ℚ[X]) :
    S.G.fQ i ^ 2 ∣ sumRow (fun j => toQ (P.A j)) e x y -
      toQ S.G.F ^ S.flag i * (C ((P.E:ℚ)*S.fac i) * sumRow (S.loc i) e x y) := by
  convert dvd_add (dvd_add (dvd_add (P.atLoc i 0) (dvd_mul_of_dvd_left (P.atLoc i 1) e))
    (dvd_mul_of_dvd_left (P.atLoc i 2) x)) (dvd_mul_of_dvd_left (P.atLoc i 3) y) using 1
  unfold sumRow; ring

def row (e : ℕ) (x y : ℤ[X]) : ℤ[X] :=
  sumRow P.A (C (e:ℤ)) x y + S.G.F * (C (P.E:ℤ) * (1 + S.L^2) * x^2)

def lhs (i : Fin S.G.n) (e : ℕ) (x y : ℚ[X]) : ℚ[X] :=
  C ((P.E:ℚ)*S.fac i) * sumRow (S.loc i) (C (e:ℚ)) x y +
  (if (S.τ i).sq then C (P.E:ℚ) * (1+toQ S.L^2)*x^2 else 0)

lemma row_iff (i : Fin S.G.n) (e : ℕ) (x y : ℤ[X]) :
    S.G.fQ i ^ (S.flag i+1) ∣ toQ (S.row P e x y) ↔
    S.G.fQ i ∣ S.lhs P i e (toQ x) (toQ y) := by
  have heq : toQ (S.row P e x y) = sumRow (fun j => toQ (P.A j)) (C (e:ℚ)) (toQ x) (toQ y) +
      toQ S.G.F * (C (P.E:ℚ)*(1+toQ S.L^2)*toQ x^2) := by
    simp [row,sumRow,toQ]
  rw [heq]
  have hd := S.splitRow P i (C (e:ℚ)) (toQ x) (toQ y)
  by_cases h : (S.τ i).sq = true
  · rw [← S.cancelF1 i]
    simp only [flag,h,if_true,pow_one,lhs,mul_add] at hd ⊢
    apply dvd_iff_of_dvd_sub
    convert hd using 1; ring
  · simp only [flag,h,Bool.false_eq_true,ite_false,zero_add,pow_zero,pow_one,one_mul,lhs,add_zero] at hd ⊢
    apply dvd_iff_of_dvd_sub
    convert dvd_add ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
      (dvd_mul_of_dvd_left (S.fF i) (C (P.E:ℚ)*(1+toQ S.L^2)*toQ x^2)) using 1;ring

end Chart

end
end SFP
