import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Carry

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

set_option maxHeartbeats 800000 in
lemma compareQ (e : ℕ) (w : Word) (x y : ℤ[X]) (h : S.XY w x y)
    (hw : S.G.F ∣ S.G.nu w 2 - 1)
    (p p' q q' : P3) (he : Entries S.G.d w p p' q q') :
    S.G.H ∣ S.Q P e w ↔ ∀ i, (adj S.η (S.τ i)).val p (sharp S.η q q') e = 0 := by
  rw [S.carry_iff P e w x y h hw,
    ← Polynomial.map_dvd_map (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int (lift_H_monic S.ok)]
  change toQ S.G.H ∣ toQ _ ↔ _
  rw [fwd_toQ_H S.ok,toQ_mul,toQ_pow]
  have hi (i : Fin S.G.n) :
      S.G.fQ i ^ S.G.bx i ∣ toQ S.G.F ^ (2*S.G.k-1) * toQ (S.row P e x y) ↔
      (adj S.η (S.τ i)).val p (sharp S.η q q') e = 0 := by
    obtain ⟨hx,hy⟩ := S.xy_values w p p' q q' he x y h i
    rw [S.bx_eq,S.cancelF,S.row_iff,S.test_iff P i e p (sharp S.η q q') _ _ hx hy]
  constructor
  · exact fun h i => (hi i).mp (dvd_trans (Finset.dvd_prod_of_mem (fun j => S.G.fQ j ^ S.G.bx j) (Finset.mem_univ i)) h)
  · exact fun h => Finset.prod_dvd_of_coprime (fun i _ j _ hij => (S.ok.cop i j hij).pow)
      (fun i _ => (hi i).mpr (h i))

def V (w : Word) := S.G.nu w 1 - S.L * S.G.nu w 0
def Exact (e : ℕ) (w : Word) :=
  S.G.F^S.G.k ∣ S.G.nu w 0 ∧ S.G.F^(S.G.k+1) ∣ S.V w ∧ S.G.H ∣ S.Q P e w

theorem iff_exact (e : ℕ) : W e ↔ ∀ n, ∃ w, Reduced w ∧ n ≤ w.length ∧ S.Exact P e w := by
  constructor
  · intro h n
    obtain ⟨w,p,q,q',hr,hn,hm,he,ht⟩ := S.write e h n
    obtain ⟨x,y,hxy,hw⟩ := S.buildXY w p q q' hm he
    exact ⟨w,hr,hn,⟨x,hxy.1⟩,⟨y,by rw [V,hxy.2,add_sub_cancel_left]⟩,
      (S.compareQ P e w x y hxy hw _ _ _ _ he).mpr ht⟩
  · intro h
    obtain ⟨w,_,_,⟨x,hx⟩,⟨y,hy⟩,hq⟩ := h 0
    have hxy : S.XY w x y := ⟨hx,by unfold V at hy;linear_combination hy⟩
    obtain ⟨p,q,hp,hq1,e1,e2⟩ := refl_forward S.G.d w
    obtain ⟨p',q',_,hq2,e3,e4⟩ := other_forward S.G.d w
    have hw := S.sign_of_carry P e w x y hxy hq
    have hh : (sharp S.η q q').IsHomogeneous (S.G.d+2) := by
      rw [show S.G.d+2=1+(S.G.d+1) by omega,homog_mem]
      refine Submodule.sub_mem _ (homog_mem.mp ((MvPolynomial.isHomogeneous_X _ _).mul hq1)) ?_
      rw [← mul_assoc]
      exact homog_mem.mp ((MvPolynomial.isHomogeneous_C_mul_X _ _).mul hq2)
    exact S.read e p (sharp S.η q q') hp hh
      ((S.compareQ P e w x y hxy hw p p' q q' ⟨e1,e3,e2,e4⟩).mp hq)

lemma orb (w : Word) (T : ℤ) (i : Fin 3) :
    SurfaceDigitLength.orbAt (S.R P).D w T i =
      (![S.G.α,S.G.β,S.G.γ] i).eval T + S.G.S.eval T * (S.G.nu w i).eval T := by
  have h := congrArg (Polynomial.eval T) (congrFun (orb_eq S.ok w) i)
  rw [SurfaceDigitLength.orb_eval,eval_add,eval_mul] at h
  exact h

lemma raw_iff (T : ℤ) (e : ℕ) (w : Word) (p : SFB.Pt) :
    (S.R P).raw T e w p ↔
    (S.G.nu w 0).eval T = S.G.F.eval T ^ S.G.k * p 0 ∧
    (S.V w).eval T = S.G.F.eval T ^ (S.G.k+1) * p 1 ∧
    (S.Q P e w).eval T = S.G.H.eval T * p 2 := by
  have hs := S.G.spS_eval S.ok T
  unfold SFD.Tilt.raw
  rw [S.orb,S.orb,S.orb]
  simp only [SFD.Tilt.B1,SFD.Tilt.W0,SFD.Tilt.We,SFD.Tilt.Wx,SFD.Tilt.Wy,SFD.Tilt.Wz,
    Q,V,show (S.R P).D = S.G.data from rfl,show (S.R P).L = S.L from rfl,
    show (S.R P).H = S.G.H from rfl,data,Cfg.cX,Cfg.cY,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    eval_sub,eval_mul,eval_add,eval_pow,eval_natCast,eval_C]
  constructor
  · rintro ⟨h0,h1,h2⟩
    rw [mul_assoc] at h0
    have hu := (mul_left_cancel₀ hs (add_left_cancel h0)).symm
    rw [add_assoc] at h1
    have hv := add_left_cancel h1
    refine ⟨hu,mul_left_cancel₀ hs ?_,mul_left_cancel₀ hs ?_⟩
    · rw [hu];linear_combination -hv
    · rw [hu]
      linear_combination -h2 + (S.R P).gy.eval T * hv
  · rintro ⟨h0,h1,h2⟩
    rw [h0] at h1
    rw [h0,sub_eq_iff_eq_add.mp h1] at h2
    rw [h0,sub_eq_iff_eq_add.mp h1]
    refine ⟨by ring,by ring,?_⟩
    linear_combination -S.G.S.eval T * h2

end Chart

end
end SFP
