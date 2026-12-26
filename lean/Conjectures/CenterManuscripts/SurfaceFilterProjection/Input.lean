import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Close

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial hiding map_dvd
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

def pt (p : A.I → SFB.Pt) (j : Fin 3) := A.familyZ (fun i => p i j)

lemma family_eq (x y : A.I → ℤ) : A.familyZ x = A.familyZ y ↔
    ∀ᶠ i in A.U.toFilter, x i = y i := A.iZ_inj.eq_iff.trans A.zeq

lemma link_iff (t : A.I → ℤ) (e : A.I → ℕ) (w : A.I → Word) (p : A.I → SFB.Pt) :
    S.link P (atP (A.zz t)) (A.natZ e) (A.nu S.G t w) (A.pt p) ↔
      ∀ᶠ i in A.U.toFilter, (S.R P).raw (t i) (e i) (w i) (p i) := by
  simp only [S.raw_iff,Chart.V,Chart.Q,eval_sub,eval_mul,eval_C,eventually_and,
    link,out,natZ,nu,pt,A.at_family]
  rw [← A.nat_const (S.R P).M]
  simp only [← map_pow,← map_mul,← map_sub,A.family_eq,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]

lemma nz (t : A.I → ℤ) : atP (A.zz t) S.G.F ≠ 0 := by
  rw [ne_eq,A.at_family,← A.familyZ.map_zero,A.family_eq]
  exact fun h => h.exists.elim (fun i hi => S.ok.F_root (t i) hi)

lemma nonunitF {t : A.I → ℤ} (ht : ¬ A.B (A.z t)) : ¬ IsUnit (atP (A.zz t) S.G.F) := by
  let i : Fin S.G.n := ⟨0,S.ok.n_pos⟩
  have hd : S.G.fZ i ∣ S.G.F := by rw [S.ok.F_eq];exact Finset.dvd_prod_of_mem _ (mem_univ i)
  intro hu
  have hh := isUnit_of_dvd_unit (map_dvd (atP (A.zz t)) hd) hu
  apply A.nonunit ht (S.G.τ i).r (S.G.cs i)
  apply A.bofUnit
  simpa [fZ,atP,baseP,zz] using hh

lemma state_of (t : A.I → ℤ) (w : A.I → Word)
    (hs : atP (A.zz t) S.G.F ∣ A.nu S.G t w 2 - 1) :
    S.state (atP (A.zz t)) (A.nu S.G t w) := by
  refine ⟨?_,hs⟩
  rw [← map_pow]
  simp only [quadN,A.at_family,nu]
  rw [← A.familyZ.map_one]
  simp only [← map_pow,← map_mul,← map_sub,← map_add]
  rw [← A.at_family]
  apply A.fam_dvd
  intro i
  have h := Polynomial.eval_dvd (x:=t i) (S.norm (w i))
  simp only [quadN,eval_sub,eval_mul,eval_add,eval_pow,eval_one] at h
  exact h


lemma pos_sign {t : A.I → ℤ} (ht : ¬ A.B (A.z t)) {x s : A.R}
    (h : atP (A.zz t) S.G.F ∣ x-1) (hd : atP (A.zz t) S.G.F ∣ x-s)
    (hs : s=1 ∨ s= -1) : s=1 := by
  rcases hs with hs|rfl
  · exact hs
  exfalso
  apply A.nonunitF S ht
  apply isUnit_of_dvd_unit _ A.u2
  convert dvd_sub hd h using 1;ring

lemma nu_sign (t : A.I → ℤ) (w : A.I → Word) :
    atP (A.zz t) S.G.F ∣ A.nu S.G t w 2 - A.familyZ (fun i => signs (w i) 2) := by
  rw [nu,← map_sub]
  apply A.fam_dvd
  intro i
  have h := (pow_dvd_pow S.G.F (by have := m_ge S.G;omega : 1 ≤ S.G.m)).trans
    ((fib_nu S.ok (w i)).2 2)
  rw [pow_one] at h
  change S.G.F ∣ S.G.nu (w i) 2 - wordMat S.G (w i) 2 2 at h
  have hh := dvd_add h (word_diag S.G S.ok (w i) 2 2)
  have hv := Polynomial.eval_dvd (x:=t i) hh
  simp only [ite_true,sub_add_sub_cancel,eval_sub,eval_C] at hv
  exact hv

lemma states {t : A.I → ℤ} (ht : ¬A.B (A.z t)) (w : A.I → Word)
    (hs : atP (A.zz t) S.G.F ∣ A.nu S.G t w 2 - 1)
    (z : A.I → ℤ) (v : A.I → Word) (hv : ∀ i, signs (v i) 2 = signs (w i) 2) :
    S.state (atP (A.zz z)) (A.nu S.G z v) := by
  have hd : A.familyZ (fun i => signs (w i) 2) = 1 := by
    apply A.pos_sign S ht hs (A.nu_sign S t w)
    have hh := (show ∀ᶠ i in A.U.toFilter, signs (w i) 2 = 1 ∨ signs (w i) 2 = -1 from
      Eventually.of_forall fun i => sign_choice _ _)
    rcases Ultrafilter.eventually_or.mp hh with h|h
    · exact Or.inl ((A.family_eq _ (fun _ => 1)).mpr h |>.trans A.familyZ.map_one)
    · right; rw [(A.family_eq _ (fun _ => -1)).mpr h,A.family_const];norm_num
  apply A.state_of
  simpa only [hv,hd] using A.nu_sign S z v

lemma signs_add (w v : Word) (k : Fin 3) : signs (w++v) k = signs w k * signs v k := by
  simp [signs,List.prod_append]

lemma signs_alt (i j : Fin 3) (n : ℕ) (k : Fin 3) : signs (alt i j (2*n)) k = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,alt,alt]
    change sS i k * (sS j k * (sS i k * (sS j k * signs (alt i j (2*n)) k))) = 1
    rw [ih];unfold sS;split_ifs <;>norm_num


end Frame

end
end SFP
