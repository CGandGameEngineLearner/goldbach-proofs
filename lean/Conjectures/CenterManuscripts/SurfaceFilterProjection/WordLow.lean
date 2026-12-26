import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.WordPoly

namespace SFP
noncomputable section
open Filter Topology Finset Polynomial SurfaceCore SurfaceCore.Cfg Chart
namespace Frame
variable (A : Frame)

open Matrix
def wordMat (G : Cfg) (w : List (Fin 3)) :=
  (evABC G.α G.β G.γ).mapMatrix (wmat w)

variable (G : Cfg) (h : G.Ok (fun _ => True))
include h in
lemma word_rep (r s : Fin 3) : ∃ (D : ℕ) (c : ℤ) (p : List (Fin 3) → ℤ[X]),
    ∀ w, Bnd D (c*(1+(w.length:ℤ))^G.m) (p w) ∧
      G.F^G.m ∣ wordMat G w r s - p w := by
  let L := liftHyp h
  obtain ⟨D,c,_,hp⟩ := lact_bnd L.F sS (nS L.y) (Pi.single s 1) sS_abs L.m
  choose p hp using hp
  refine ⟨D,c,fun w => p w r,fun w => ⟨(hp w r).1,?_⟩⟩
  have hh := wmat_lact L.F L.φ L.y L.φX w (Pi.single s 1)
  rw [Matrix.mulVec_single_one] at hh
  have hh' : wordMat G w r s = lact L.F sS (nS L.y) w (Pi.single s 1) r := congrFun hh r
  rw [hh'];exact (hp w r).2

def signs (w : List (Fin 3)) (r : Fin 3) : ℤ := (w.map (fun i => sS i r)).prod

lemma sign_choice (w : List (Fin 3)) (r : Fin 3) : signs w r = 1 ∨ signs w r = -1 := by
  induction w with
  | nil => exact Or.inl rfl
  | cons i w ih =>
    change sS i r * signs w r = 1 ∨ sS i r * signs w r = -1
    unfold sS;split_ifs <;> simp [ih];omega

include h in
lemma word_diag (w : List (Fin 3)) (r s : Fin 3) :
    G.F ∣ wordMat G w r s - C (if s=r then signs w r else 0) := by
  let L := liftHyp h
  have hh := wmat_lact L.F L.φ L.y L.φX w (Pi.single s 1)
  rw [Matrix.mulVec_single_one] at hh
  have hh' : wordMat G w r s = lact L.F sS (nS L.y) w (Pi.single s 1) r := congrFun hh r
  rw [hh']
  clear hh hh'
  induction w with
  | nil => simp [signs,Pi.single_apply,eq_comm]
  | cons i w ih =>
    change G.F ∣ C (sS i r) * _ + G.F * _ - C (if s=r then sS i r * signs w r else 0)
    rw [add_sub_right_comm]
    apply dvd_add _ (dvd_mul_right _ _)
    have he : (if s=r then sS i r * signs w r else 0) = sS i r * (if s=r then signs w r else 0) := by
      split_ifs <;> simp
    rw [he,map_mul,← mul_sub];exact ih.mul_left _

lemma word_cons (i : Fin 3) (w : List (Fin 3)) :
    wordMat G (i::w) = SFD.Alt.refl G.α G.β G.γ i * wordMat G w := by
  rw [wordMat,wmat_cons,map_mul]
  congr 1
  ext p q
  fin_cases i <;> fin_cases p <;> fin_cases q <;>
    simp [SFD.Alt.refl,evABC,RingHom.mapMatrix_apply,Smat]

lemma bump_col {F X Y Z a c : ℤ[X]} {j δ : ℤ}
    (hc : F ∣ c) (hx : F^2 ∣ X - C j*a) (hy : F ∣ Y) (hz : F^2 ∣ Z - C δ) :
    F^2 ∣ -X + c*Y + a*Z - C (δ-j)*a := by
  have h := mul_dvd_mul hc hy;rw [← pow_two] at h
  rw [map_sub]
  convert dvd_sub (dvd_add h (hz.mul_left a)) hx using 1;ring

structure LowColumn (w : List (Fin 3)) (j l δ : ℤ) : Prop where
  hj : |j| ≤ (w.length:ℤ)
  hl : |l| ≤ (w.length:ℤ)
  hd : δ = 1 ∨ δ = -1
  first : G.F^2 ∣ wordMat G w 0 2 - C j*G.β
  second : G.F^2 ∣ wordMat G w 1 2 - C l*G.α
  third : G.F^2 ∣ wordMat G w 2 2 - C δ

include h in
lemma word_col (w : List (Fin 3)) : ∃ j l δ, LowColumn G w j l δ := by
  induction w with
  | nil =>
    refine ⟨0,0,1,?_⟩
    constructor <;> simp [wordMat]
  | cons i w ih =>
    obtain ⟨j,l,d,hj,hl,hd,hx,hy,hz⟩ := ih
    have h0 : G.F ∣ wordMat G w 0 2 := by simpa using word_diag G h w 0 2
    have h1 : G.F ∣ wordMat G w 1 2 := by simpa using word_diag G h w 1 2
    have bump {a : ℤ} (ha : |a| ≤ (w.length:ℤ)) : |d-a| ≤ ((i::w).length:ℤ) := by
      have := abs_le.mp ha;rw [abs_le,List.length_cons];push_cast;omega
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · refine ⟨d-j,l,d,bump hj,by simp;omega,hd,?_,?_,?_⟩
      · simpa [word_cons,SFD.Alt.refl,Matrix.mul_apply,Fin.sum_univ_three] using bump_col h.Fγ hx h1 hz
      · simpa [word_cons,SFD.Alt.refl,Matrix.mul_apply,Fin.sum_univ_three] using hy
      simpa [word_cons,SFD.Alt.refl,Matrix.mul_apply,Fin.sum_univ_three] using hz
    · refine ⟨j,d-l,d,by simp;omega,bump hl,hd,?_,?_,?_⟩
      · simpa [word_cons,SFD.Alt.refl,Matrix.mul_apply,Fin.sum_univ_three] using hx
      · simpa [word_cons,SFD.Alt.refl,Matrix.mul_apply,Fin.sum_univ_three, add_comm,add_left_comm,add_assoc] using bump_col h.Fγ hy h0 hz
      simpa [word_cons,SFD.Alt.refl,Matrix.mul_apply,Fin.sum_univ_three] using hz
    refine ⟨j,l,-d,by simp;omega,by simp;omega,by omega,?_,?_,?_⟩
    · simpa [word_cons,SFD.Alt.refl,Matrix.mul_apply,Fin.sum_univ_three] using hx
    · simpa [word_cons,SFD.Alt.refl,Matrix.mul_apply,Fin.sum_univ_three] using hy
    have hb := mul_dvd_mul h.Fβ h0;have ha := mul_dvd_mul h.Fα h1
    rw [← pow_two] at hb ha
    simp only [word_cons,SFD.Alt.refl,Matrix.mul_apply,Fin.sum_univ_three]
    simp
    simp at hz
    convert dvd_sub (dvd_add hb ha) hz using 1;ring

end Frame

end
end SFP
