import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.WordLow

namespace SFP
noncomputable section
open Polynomial hiding map_dvd
open Filter Topology Finset SurfaceCore SurfaceCore.Cfg Chart
namespace Frame
variable (A : Frame)

abbrev WMat (D : Type) [CommRing D] := SFD.Alt.Mat D[X]

def Tracks (G : Cfg) (w : A.I → List (Fin 3)) (B : WMat A.R) :=
  ∀ (t : A.I → ℤ) (r s : Fin 3), atP (A.zz t) G.F ^ G.m ∣
    (B r s).eval (A.zz t) - A.zz (fun i => (wordMat G (w i) r s).eval (t i))

def Diag {D : Type} [CommRing D] (G : Cfg) (B : WMat D) :=
  ∀ i, ∃ s : D, (s=1 ∨ s= -1) ∧ ∀ r, baseP D G.F ∣ B i r - if r=i then C s else 0

structure Column {D : Type} [CommRing D] (G : Cfg) (B : WMat D) (j l d : D) : Prop where
  hd : d=1 ∨ d= -1
  first : baseP D G.F^2 ∣ B 0 2 - C j * baseP D G.β
  second : baseP D G.F^2 ∣ B 1 2 - C l * baseP D G.α
  third : baseP D G.F^2 ∣ B 2 2 - C d

def Fits (G : Cfg) (w : A.I → List (Fin 3)) (B : WMat A.R) :=
  ∀ r s, ∃ (D : ℕ) (p : A.I → ℤ[X]), A.Along p (B r s) ∧
    (∀ i, (p i).natDegree ≤ D) ∧ ∀ i, G.F^G.m ∣ wordMat G (w i) r s - p i

variable {A} {G : Cfg} {w : A.I → List (Fin 3)} {B : WMat A.R}

lemma Fits.tracks (h : A.Fits G w B) : A.Tracks G w B := by
  intro t r s
  obtain ⟨_,p,hp,_,he⟩ := h r s
  have hd : A.z (fun i => G.F.eval (t i)^G.m) ∣
      A.z (fun i => (p i).eval (t i)-(wordMat G (w i) r s).eval (t i)) := by
    apply A.zdvd.mpr
    apply Eventually.of_forall
    intro i
    have hv := Polynomial.eval_dvd (x:=t i) (he i)
    rw [eval_pow,eval_sub] at hv
    exact dvd_sub_comm.mp hv
  have ht' : atP (A.zz t) G.F = A.iZ (A.z (fun i => G.F.eval (t i))) := A.base_along G.F t
  rw [hp,ht']
  change A.iZ _ ^ G.m ∣ A.iZ (A.z _) - A.iZ (A.z _)
  rw [← map_pow,← map_sub]
  exact map_dvd A.iZ hd

lemma Fits.low (h : A.Fits G w B) (hg : G.Ok (fun _ => True)) (r s : Fin 3)
    {m : ℕ} (hm : m ≤ G.m) {D : ℕ} {q : A.I → ℤ[X]} {Q : A.R[X]}
    (hq : A.Along q Q) (hd : ∀ i, (q i).natDegree ≤ D)
    (he : ∀ i, G.F^m ∣ wordMat G (w i) r s - q i) :
    baseP A.R G.F^m ∣ B r s-Q := by
  obtain ⟨n,p,hp,hp',he'⟩ := h r s
  rw [← map_pow]
  refine A.along_dvd hp hq (D:=n+D) (fun i => (hp' i).trans (by omega)) (fun i =>
    (hd i).trans (by omega)) _ (pow_ne_zero _ hg.F_monic.ne_zero) ?_
  intro i
  simpa using dvd_sub (he i) ((pow_dvd_pow G.F hm).trans (he' i))

lemma Fsign {d : A.I → ℤ} (hd : ∀ i, d i=1 ∨ d i= -1) :
    A.familyZ d = 1 ∨ A.familyZ d = -1 := by
  by_cases h : ∀ᶠ i in A.U.toFilter, d i = 1
  · left;change A.iZ (A.z d) = 1
    rw [show A.z d = 1 from A.zeq.mpr h,map_one]
  right
  have h' : ∀ᶠ i in A.U.toFilter, d i = -1 :=
    (Ultrafilter.eventually_not.mpr h).mono fun i he => (hd i).resolve_left he
  change A.iZ (A.z d) = -1
  have he : A.z d = -1 := A.zeq.mpr h'
  rw [he,map_neg,map_one]

lemma along_const (d : A.I → ℤ) :
    A.Along (fun i => C (d i)) (C (A.familyZ d)) := by
  intro t; simp

lemma Fits.diag (h : A.Fits G w B) (hg : G.Ok (fun _ => True)) : Diag G B := by
  intro r
  refine ⟨A.familyZ (fun i => signs (w i) r),Fsign (fun i => sign_choice (w i) r),?_⟩
  intro s
  have ha : A.Along (fun i => C (if s=r then signs (w i) r else 0))
      (if s=r then C (A.familyZ (fun i => signs (w i) r)) else 0) := by
    split_ifs
    · exact along_const _
    simpa only [A.family_const,Int.cast_zero,map_zero] using (along_const (A:=A) (fun _ => 0))
  simpa only [pow_one] using h.low hg r s (m:=1) (by unfold m;omega) ha
    (D:=0) (fun i => (natDegree_C _).le) (fun i => by rw [pow_one];exact word_diag G hg (w i) r s)

lemma along_left (d : A.I → ℤ) (P : ℤ[X]) :
    A.Along (fun i => C (d i) * P) (C (A.familyZ d) * baseP A.R P) := by
  intro t
  rw [eval_mul,eval_C,A.base_along,← map_mul]
  congr 1;funext i;rw [Pi.mul_apply,eval_mul,eval_C]

lemma Fits.column (h : A.Fits G w B) (hg : G.Ok (fun _ => True)) :
    ∃ j l d : A.I → ℤ, Column G B (A.familyZ j) (A.familyZ l) (A.familyZ d) ∧
      (∀ i, |j i| ≤ ((w i).length:ℤ)) ∧ (∀ i, |l i| ≤ ((w i).length:ℤ)) := by
  choose j l d hd using fun i => word_col G hg (w i)
  refine ⟨j,l,d,⟨Fsign (fun i => (hd i).hd),?_,?_,?_⟩,fun i => (hd i).hj,fun i => (hd i).hl⟩
  · exact h.low hg 0 2 (by unfold m;omega) (along_left j G.β) (D:=G.β.natDegree)
      (fun i => natDegree_C_mul_le _ _) (fun i => (hd i).first)
  · exact h.low hg 1 2 (by unfold m;omega) (along_left l G.α) (D:=G.α.natDegree)
      (fun i => natDegree_C_mul_le _ _) (fun i => (hd i).second)
  exact h.low hg 2 2 (by unfold m;omega) (along_const d) (D:=0)
    (fun i => (natDegree_C _).le) (fun i => (hd i).third)

variable (A) (G) (hg : G.Ok (fun _ => True)) (w)

include hg in
lemma path : ∃ B : WMat A.R, A.Tracks G w B ∧ Diag G B ∧ ∃ j l d, Column G B j l d := by
  have h (r s : Fin 3) : ∃ Q : A.R[X], ∃ (D : ℕ) (p : A.I → ℤ[X]), A.Along p Q ∧
      (∀ i, (p i).natDegree ≤ D) ∧ ∀ i, G.F^G.m ∣ wordMat G (w i) r s - p i := by
    obtain ⟨D,_,p,hp⟩ := word_rep G hg r s
    have hd : ∀ i, (p (w i)).natDegree ≤ D := fun i => (hp _).1.1
    exact ⟨_,D,_,A.along_poly hd,hd,fun i => (hp _).2⟩
  choose q hq using h
  have ht : A.Fits G w (Matrix.of q) := hq
  obtain ⟨j,l,d,hd,_,_⟩ := ht.column hg
  exact ⟨_,ht.tracks,ht.diag hg,_,_,_,hd⟩

end Frame

end
end SFP
