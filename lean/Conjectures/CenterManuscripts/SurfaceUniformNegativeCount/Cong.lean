import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Route
namespace Twig
noncomputable section

open SurfaceCore Polynomial SIO SGrid Matrix

variable {G : Cfg} {W : ℕ → Prop}

def vector (G : Cfg) (w : Word) :=
  (wmat w).map (evABC G.α G.β G.γ) *ᵥ ![0,0,1]

lemma vecstep (G : Cfg) (i : Fin 3) (w : Word) :
    vector G (i::w) = lin G.α G.β G.γ i (vector G w) := by
  unfold vector
  rw [wmat_cons, Matrix.map_mul, ← Matrix.mulVec_mulVec]
  generalize (wmat w).map (evABC G.α G.β G.γ) *ᵥ ![0,0,1] = v
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [lin, Smat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,evABC] <;> ring

lemma factor (h : G.Ok W) (w : Word) :
    ∃ ε : ℤ, ε*ε=1 ∧ G.F ∣ vector G w 0 ∧ G.F ∣ vector G w 2 - C ε ∧
      G.F^2 ∣ vector G w 1 - C ε * C (code w) * G.α := by
  induction w with
  | nil => exact ⟨1,by norm_num,by simp [vector],by simp [vector],by simp [vector,code]⟩
  | cons i w ih =>
    obtain ⟨e,he,h0,h2,h1⟩ := ih
    rw [vecstep]
    have hm := mul_dvd_mul h.Fγ h0
    have hn := mul_dvd_mul h.Fα h2
    rw [← pow_two] at hm hn
    fin_cases i
    · refine ⟨e, he, ?_, h2, h1⟩
      change G.F ∣ -vector G w 0 + G.γ * vector G w 1 + G.β * vector G w 2
      exact dvd_add (dvd_add (dvd_neg.mpr h0) (dvd_mul_of_dvd_left h.Fγ _)) (dvd_mul_of_dvd_left h.Fβ _)
    · refine ⟨e,he,h0,h2,?_⟩
      simp only [lin,code,step,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons]
      convert dvd_add (dvd_sub hm h1) hn using 1
      norm_num
      ring
    · refine ⟨-e,by simpa using he,h0,?_,?_⟩
      · change G.F ∣ (G.β * vector G w 0 + G.α * vector G w 1 - vector G w 2) - C (-e)
        rw [map_neg, sub_sub, ← sub_eq_add_neg]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_left h.Fβ _) (dvd_mul_of_dvd_left h.Fα _)) h2
      · simpa [lin,code,step] using h1

def residue (G : Cfg) (T : ℂ) (a : ℤ) : Prop :=
  ∃ q, ODvd q (ev (G.F^2) T) (ev (C a * G.α) T)

lemma congruence (h : G.Ok W) {Y : SurfaceDigitLength.Aux G.data} {q : Qd} {T : ℂ}
    (ht : IsO q T) {u : ℕ} (B : BigC G.data Y u T) {e : ℕ} {w : Word} {x y z : ℂ}
    (hw : Tag Y T e w x y z) (hy : IsO q y) : residue G T (code w) := by
  have hs : ev G.S T ≠ 0 := by
    intro he
    have hh := B.lt0
    change ‖_‖ < ‖ev G.S T‖ at hh
    rw [he,norm_zero] at hh
    exact (norm_nonneg _).not_gt hh
  have eq := hw.2.1
  rw [Cfg.lift_orb h] at eq
  change ev G.β T + ev (G.S * G.F^(G.k+1)) T * y = ev (G.β + G.S * G.nu w 1) T at eq
  rw [ev_add,ev_mul,ev_mul, mul_assoc] at eq
  have hm : ODvd q (ev (G.F^(G.k+1)) T) (ev (G.nu w 1) T) :=
    ⟨y,hy,(mul_left_cancel₀ hs (add_left_cancel eq)).symm⟩
  have hk := Cfg.k_ge G
  have hm' := (odvd_of_dvd ht (pow_dvd_pow G.F (show 2 ≤ G.k+1 by omega))).trans hm
  have hd : G.F^2 ∣ G.S := pow_dvd_pow _ (by unfold Cfg.m; omega)
  have hv := odvd_sub_of ht hm' (hd.trans (Cfg.nu_loc h w 1))
  obtain ⟨a,ha,-,-,hv'⟩ := factor h w
  have hc := (odvd_sub_of ht hv hv').mul_left (ht.eval_ev (C a))
  rw [← ev_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ha, map_one,one_mul] at hc
  exact ⟨q,hc⟩

end
end Twig
