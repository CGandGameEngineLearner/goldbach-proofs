import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Compare

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

def R : SFD.Tilt where
  D := S.G.data
  good := Cfg.good S.ok
  L := S.L
  g0 := C ((2*P.E:ℕ):ℤ) + S.G.F^(2*S.G.k-1)*P.A 0
  ge := S.G.F^(2*S.G.k-1)*P.A 1
  gx := C (P.E:ℤ)*S.G.β + S.G.F^(S.G.k-1)*P.A 2 - S.L*S.G.F^(S.G.k-2)*P.A 3
  gy := C (P.E:ℤ)*S.G.α + S.G.F^(S.G.k-2)*P.A 3
  H := S.G.H
  M := 2*P.E
  Mpos := Nat.mul_pos (by decide) P.ep
  H_monic := lift_H_monic S.ok
  H_ne := fun t => by
    have := S.G.spSH_eval S.ok t
    rw [eval_mul] at this
    exact right_ne_zero_of_mul this
  H_lt := by
    have h := S.G.spK_gt S.ok
    have hh : S.G.H.natDegree ≤ S.G.S.natDegree :=
      natDegree_le_of_dvd (lift_H_dvd S.ok) (S_monic' S.ok).ne_zero
    change (S.G.S*S.G.H).natDegree < S.G.K.natDegree
    exact natDegree_mul_le.trans_lt (by omega)

def Q (e : ℕ) (w : Word) :=
  C ((S.R P).M:ℤ)*S.G.nu w 2 - (S.R P).g0 - C (e:ℤ)*(S.R P).ge -
  (S.R P).gx*S.G.nu w 0 - (S.R P).gy*S.G.nu w 1

lemma expandQ (e : ℕ) (w : Word) (x y : ℤ[X]) (h : S.XY w x y) :
    S.Q P e w = C (P.E:ℤ) * S.z0 w - S.G.F ^ (2*S.G.k-1) * sumRow P.A (C (e:ℤ)) x y := by
  have hk := k_ge S.G
  obtain ⟨n,hn⟩ : ∃ n, S.G.k = n+2 := ⟨S.G.k-2,by omega⟩
  unfold Q z0 sumRow
  rw [h.2,h.1]
  simp only [R,Nat.cast_mul,Nat.cast_ofNat,map_mul,map_ofNat,hn,
    show 2*(n+2)-1 = 2*n+3 by omega,show n+2-1=n+1 by omega, Nat.add_sub_cancel]
  ring

lemma carry_iff (e : ℕ) (w : Word) (x y : ℤ[X]) (h : S.XY w x y)
    (hw : S.G.F ∣ S.G.nu w 2 - 1) :
    S.G.H ∣ S.Q P e w ↔ S.G.H ∣ S.G.F ^ (2*S.G.k-1) * S.row P e x y := by
  have hH : S.G.H ∣ S.G.F ^ (2*S.G.k+1) := by
    rw [pow_succ]
    exact mul_dvd_mul_left _ (S.G.spF2_dvd S.ok)
  have ha := dvd_mul_of_dvd_right (hH.trans (S.expand w x y h hw)) (C (P.E:ℤ))
  have he : S.G.H ∣ S.Q P e w + S.G.F ^ (2*S.G.k-1) * S.row P e x y := by
    rw [S.expandQ P e w x y h,row,mul_add,← mul_assoc (_ ^ _) S.G.F,← pow_succ,
      Nat.sub_add_cancel (by have := k_ge S.G;omega)]
    convert ha using 1;ring
  exact ⟨fun h => (dvd_add_right h).mp he,fun h => (dvd_add_left h).mp he⟩

lemma sign_of_carry (e : ℕ) (w : Word) (x y : ℤ[X]) (h : S.XY w x y)
    (hd : S.G.H ∣ S.Q P e w) : S.G.F ∣ S.G.nu w 2 - 1 := by
  have hk := k_ge S.G
  have hf : S.G.F ∣ S.G.H :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have ha := hf.trans hd
  rw [S.expandQ P e w x y h] at ha
  have hb := (dvd_sub_left (dvd_mul_of_dvd_left (dvd_pow_self S.G.F (by omega : 2*S.G.k-1 ≠ 0)) _)).mp ha
  have hz := dvd_add hb (dvd_mul_of_dvd_right
    (dvd_add (dvd_mul_of_dvd_left S.ok.Fα (S.G.nu w 1)) (dvd_mul_of_dvd_left S.ok.Fβ (S.G.nu w 0))) (C (P.E:ℤ)))
  have h2 : S.G.F ∣ C ((2*P.E:ℕ):ℤ) * (S.G.nu w 2 - 1) := by
    convert hz using 1; simp [z0]; ring
  have hm : (2*P.E:ℕ) ≠ 0 := by have := P.ep;omega
  apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int S.ok.F_monic).mp
  have h3 := Polynomial.map_dvd (Int.castRingHom ℚ) h2
  rw [Polynomial.map_mul,map_C] at h3
  exact (dvd_C_mul_iff (by simp [hm,P.ep.ne'])).mp h3

end Chart

end
end SFP
