import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Block

namespace SFB
noncomputable section

open SurfaceCore Matrix Polynomial
variable {H u v : ℤ[X]} {m n : ℕ}
def Near (H : ℤ[X]) (m n : ℕ) (u : ℤ[X]) := ∃ z : ℤ[X], H ∣ m • u - n • z
lemma Near.trans (h : Near H m n u) (hd : H ∣ v-u) : Near H m n v := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  have he := dvd_add (dvd_mul_of_dvd_right hd (m:ℤ[X])) hz
  simp only [nsmul_eq_mul] at he ⊢
  convert he using 1;ring

lemma Near.finish (h : Near H m n (u-v)) (hd : H ∣ u) : Near H m n v := by
  obtain ⟨z,hz⟩ := h
  refine ⟨-z,?_⟩
  have he := dvd_sub (dvd_mul_of_dvd_right hd (m:ℤ[X])) hz
  simp only [nsmul_eq_mul] at he ⊢
  convert he using 1;ring

lemma Near.sub (h : Near H m n u) (h' : Near H m n v) : Near H m n (u-v) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨t,ht⟩ := h'
  exact ⟨z-t,by rw [smul_sub,smul_sub,sub_sub_sub_comm]; exact dvd_sub hz ht⟩
lemma Near.mul (h : Near H m n u) (p : ℤ[X]) : Near H m n (p*u) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨p*z,by rw [← mul_smul_comm,← mul_smul_comm,← mul_sub];exact dvd_mul_of_dvd_right hz _⟩
lemma Near.down (h : Near H m n u) {J : ℤ[X]} (hd : J ∣ H) : Near J m n u := by
  obtain ⟨z,hz⟩ := h;exact ⟨z,hd.trans hz⟩

variable {D : Data} {L : LiftHyp D} {w r : Word} {e : ℕ}
lemma local_near (L : LiftHyp D) (h : DivLow L.m n (L.m.factorial • (wmat w-wmat r))) (i : I) :
    Near (L.F^L.m) L.m.factorial n (L.ν w i - L.ν r i) := by
  obtain ⟨V,hV⟩ := h
  let f (A : M3) := (L.φ.mapMatrix A *ᵥ L.v0) i
  have aux {A : M3} (hA : mlow L.m A) : L.F^L.m ∣ f A := by
    simp only [f,Matrix.mulVec,dotProduct]
    apply Finset.dvd_sum
    intro k _
    rw [RingHom.mapMatrix_apply,Matrix.map_apply]
    exact dvd_mul_of_dvd_left (phi_low L.F L.φ L.y L.φX (hA i k)) _
  have hh := aux hV
  simp only [f,map_sub,map_nsmul,Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply] at hh
  refine Near.trans (u:=f (wmat w)-f (wmat r)) ⟨f V,hh⟩ ?_
  rw [sub_sub_sub_comm]
  exact dvd_sub (L.loc w i) (L.loc r i)

lemma shrink_near (L : LiftHyp D) (h : DivLow L.m n (L.m.factorial • (wmat w-wmat r)))
    (he : D.Exact e w) :
    Near L.FX L.m.factorial n (L.ν r 0) ∧ Near L.FY L.m.factorial n (L.ν r 1) ∧
    Near L.H L.m.factorial n (L.Q e r) := by
  obtain ⟨hx,hy,hq⟩ := (L.exact_iff e w).mp he
  have hh := local_near L h
  refine ⟨((hh 0).down L.FX_dvd).finish hx,((hh 1).down L.FY_dvd).finish hy,Near.finish ?_ hq⟩
  rw [show L.Q e w - L.Q e r = C (L.M:ℤ)*(L.ν w 2-L.ν r 2) - L.gx*(L.ν w 0-L.ν r 0) -
    L.gy*(L.ν w 1-L.ν r 1) by unfold LiftHyp.Q;ring]
  exact ((((hh 2).mul _).sub ((hh 0).mul _)).sub ((hh 1).mul _)).down L.H_dvd

end
end SFB

