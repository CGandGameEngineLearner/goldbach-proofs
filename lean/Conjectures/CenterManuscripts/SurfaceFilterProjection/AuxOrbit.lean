import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCosted

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Sys
variable (S : Sys)

variable {b e n : ℕ} {r y T : Z} {d : Args} {i j k : I} {u v : Word}
lemma orbit_cost (hC : S.Costed b e r y n) (d : Args) (hd : d.t = y) (w : Word) (i : I) :
    Cost d (n + 5*w.length) (duo S.D (S.times b e r) w w i) := by
  have h := hC.coeff d hd
  induction w generalizing i with
  | nil => simp only [List.length_nil, mul_zero,add_zero]; exact h _ (by fin_cases i <;> simp [polys])
  | cons j w ih =>
    by_cases he : i = j
    · subst j
      rw [pair_turn]
      have h1 := ((h S.D.K (by simp [polys])).mono (by omega)).mul ((ih (i+1)).mul (ih (i+2)))
      have h2 := h1.add ((h (linP S.D i) (by fin_cases i <;> simp [linP,polys])).mono (by omega))
      exact (h2.sub ((ih i).mono (by omega))).mono (by rw [List.length_cons];omega)
    rw [pair_same he]
    exact (ih i).mono (by rw [List.length_cons];omega)

lemma orbit_rep {N : ℕ} (Q : Quad N)
    (h : ∀ P ∈ S.polys, Cost Q.toArgs n (pe T P)) (hn : N ≤ n) (a u v : Word)
    (hv : ∀ i, Rep Q n (duo S.D T u v i)) (i : I) :
    Rep Q (n + 13*a.length) (duo S.D T (a ++ u) (a ++ v) i) := by
  induction a generalizing i with
  | nil => simpa using hv i
  | cons j w ih =>
    simp only [List.cons_append]
    by_cases he : i = j
    · subst j
      rw [pair_turn]
      have h1 := ((Rep.base (Q:=Q) hn (h S.D.K (by simp [polys]))).mono (by omega)).mul
        ((ih (i+1)).mul (ih (i+2)))
      have h2 := h1.add ((Rep.base (Q:=Q) hn (h (linP S.D i)
        (by fin_cases i <;> simp [linP,polys]))).mono (by omega))
      exact (h2.sub ((ih i).mono (by omega))).mono (by rw [List.length_cons];omega)
    rw [pair_same he]
    exact (ih i).mono (by rw [List.length_cons];omega)

lemma corner (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hc : ∀ p ∈ S.polys, Cost d n (pe T p))
    (hx : Cost d n (duo S.D T u v j)) (hy : Cost d n (duo S.D T u v k))
    (hf : (env S.D T.1).Good) (hg : (env S.D T.2).Good)
    (hr : Reduced (i::u)) (hr' : Reduced (i::v)) :
    ∃ Q : Quad (n+6), Q.toArgs = d ∧ ∀ r, Rep Q (n+6) (duo S.D T (i::u) (i::v) r) := by
  let P := duo S.D T u v
  let R := duo S.D T (i::u) (i::v)
  have linC (r : I) : Cost d n (pe T (linP S.D r)) := hc _ (by fin_cases r <;> simp [linP,polys])
  have hS : Cost d (n+6) (R i + P i) := by
    have hh := (((hc S.D.K (by simp [polys])).mono (by omega)).mul (hx.mul hy)).add
      ((linC i).mono (by omega))
    rw [show R i + P i = pe T S.D.K * (P j * P k) + pe T (linP S.D i) from Prod.ext
      (roots hij hik hjk S.D T.1 u).1 (roots hij hik hjk S.D T.2 v).1]
    exact hh.mono (by omega)
  have hP : Cost d (n+6) (R i * P i) := by
    rw [show R i * P i = P j*P j+P k*P k - (pe T (linP S.D j)*P j + pe T (linP S.D k)*P k) - pe T S.D.κ
      from Prod.ext (roots hij hik hjk S.D T.1 u).2 (roots hij hik hjk S.D T.2 v).2]
    exact (((hx.mul hx).add (hy.mul hy)).sub (((linC j).mul hx).add ((linC k).mul hy))).sub
      ((hc S.D.κ (by simp [polys])).mono (by omega))
  let Q : Quad (n+6) := ⟨d,R i,P i,hf.advance hr,hg.advance hr',hS,hP⟩
  refine ⟨Q,rfl,?_⟩
  intro r
  rcases (by decide : ∀ i j k r : I, i ≠ j → i ≠ k → j ≠ k → r=i ∨ r=j ∨ r=k)
    i j k r hij hik hjk with rfl|rfl|rfl
  · exact Rep.root Q
  · rw [pair_same hij.symm]
    exact Rep.base le_rfl (hx.mono (by omega))
  rw [pair_same hik.symm]
  exact Rep.base le_rfl (hy.mono (by omega))

end Sys

end
end SFD
