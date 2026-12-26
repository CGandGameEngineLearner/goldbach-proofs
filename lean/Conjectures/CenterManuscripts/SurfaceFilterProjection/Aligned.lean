import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Split

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)

abbrev Word := List (Fin 3)

def XY (w : Word) (x y : ℤ[X]) :=
  S.G.nu w 0 = S.G.F ^ S.G.k * x ∧
  S.G.nu w 1 = S.L * S.G.nu w 0 + S.G.F ^ (S.G.k+1) * y

lemma xy_values (w : Word) (p p' q q' : P3)
    (h : Entries S.G.d w p p' q q') (x y : ℤ[X]) (hxy : S.XY w x y) (i : Fin S.G.n) :
    S.G.fQ i ∣ toQ x - S.cX i p ∧ S.G.fQ i ∣ toQ y - S.cY i (sharp S.η q q') := by
  have h1 : toQ (S.G.nu w 0) = toQ S.G.F ^ S.G.k * toQ x := by rw [hxy.1,toQ_mul,toQ_pow]
  have h2 : toQ (S.G.nu w 1) = toQ S.G.F ^ S.G.k * (toQ S.L * toQ x + toQ S.G.F * toQ y) := by
    rw [hxy.2,toQ_add,toQ_mul,toQ_mul,toQ_pow,h1]; ring
  obtain ⟨hx,hv⟩ := S.readShear w i p p' q q' h _ _ h1 h2
  refine ⟨hx,?_⟩
  rw [add_sub_cancel_left] at hv
  have hd := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hv
  have hf := S.fF i
  have hc := (dvd_sub_right (dvd_mul_of_dvd_left hf _)).mp hd
  have he := fQ_C i _ ((dvd_add_left (dvd_mul_of_dvd_left hf _)).mp hc)
  rw [he,map_zero,zero_add,← mul_sub] at hv
  exact (S.cancelF1 i _).mp hv

open Matrix in
lemma initial (w : Word) (hm : mlow S.G.k (wmat w - 1)) (a : Fin 3) :
    S.G.F ^ S.G.k ∣ S.G.nu w a - (if a = 2 then 1 else 0) := by
  have hloc := nu_loc S.ok w a
  have he : ((wmat w).map (evABC S.G.α S.G.β S.G.γ) *ᵥ ![0,0,1]) a =
      evABC S.G.α S.G.β S.G.γ (wmat w a 2) := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  rw [he] at hloc
  have h1 := fwd_evABC_dvd (hm a 2) _ _ _ _ S.ok.Fα S.ok.Fβ S.ok.Fγ
  rw [Matrix.sub_apply,Matrix.one_apply,map_sub,apply_ite (evABC S.G.α S.G.β S.G.γ),map_one,map_zero] at h1
  have h2 : S.G.F^S.G.k ∣ S.G.S := pow_dvd_pow _ (by have := m_ge S.G; omega)
  simpa using dvd_add (dvd_trans h2 hloc) h1

lemma buildXY (w : Word) (p q q' : P3) (hm : mlow S.G.k (wmat w - 1))
    (h : Entries S.G.d w p (MvPolynomial.C S.η * p) q q') :
    ∃ x y, S.XY w x y ∧ S.G.F ∣ S.G.nu w 2 - 1 := by
  obtain ⟨x,hx⟩ : S.G.F^S.G.k ∣ S.G.nu w 0 := by simpa using S.initial w hm 0
  obtain ⟨v,hv⟩ : S.G.F^S.G.k ∣ S.G.nu w 1 := by simpa using S.initial w hm 1
  have ht : ∀ i, S.G.fQ i ∣ toQ (v - S.L * x) := by
    intro i
    have hd := (S.readShear w i p _ q q' h (toQ x) (toQ v)
      (by rw [hx,toQ_mul,toQ_pow]) (by rw [hv,toQ_mul,toQ_pow])).2
    have he : S.diff i p (MvPolynomial.C S.η * p) = 0 := by simp [diff,value]
    rw [he,map_zero,zero_add] at hd
    rw [toQ_sub,toQ_mul]
    exact (dvd_sub_left (dvd_mul_of_dvd_left (S.fF i) _)).mp
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  have hf : toQ S.G.F ∣ toQ (v - S.L * x) := by
    rw [S.ok.F_eq,toQ,Polynomial.map_prod]
    exact Finset.prod_dvd_of_coprime (fun i _ j _ hij => S.ok.cop i j hij) (fun i _ => ht i)
  obtain ⟨y,hy⟩ := (Polynomial.map_dvd_map (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    S.ok.F_monic).mp hf
  refine ⟨x,y,⟨hx,?_⟩,?_⟩
  · rw [hv,hx];linear_combination S.G.F^S.G.k * hy
  · have hF : S.G.F ∣ S.G.F^S.G.k := dvd_pow_self _ (by have := k_ge S.G;omega)
    simpa using hF.trans (S.initial w hm 2)

end Chart

end
end SFP
