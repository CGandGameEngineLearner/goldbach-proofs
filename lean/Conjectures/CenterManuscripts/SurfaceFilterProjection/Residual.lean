import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Digits
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Large

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

variable {D : Type*} [CommRing D]
def probe (σ : ℤ[X] →+* D) (e x y : D) :=
  sumRow (fun j => σ (P.A j)) e x y + σ S.G.F * (P.E:D) *
    (x^2 + (σ S.L*x + σ S.G.F*y)^2 - σ S.G.γ*x*(σ S.L*x + σ S.G.F*y))
def remQ (σ : ℤ[X] →+* D) (e x y : D) := σ S.G.F^(2*S.G.k-1) * S.probe P σ e x y
def out (σ : ℤ[X] →+* D) (e : D) (n : Fin 3 → D) :=
  ((S.R P).M:D)*n 2 - σ (S.R P).g0 - e * σ (S.R P).ge - σ (S.R P).gx * n 0 - σ (S.R P).gy * n 1

lemma remQ_eq (σ : ℤ[X] →+* D) (e x y : D) (n : Fin 3 → D)
    (hu : n 0 = σ S.G.F ^ S.G.k*x)
    (hv : n 1 = σ S.L*n 0 + σ S.G.F ^ (S.G.k+1)*y) :
    S.out P σ e n + S.remQ P σ e x y = (P.E:D) *
      (2*n 2 - 2 - σ S.G.α*n 1 - σ S.G.β*n 0 + (n 0)^2 + (n 1)^2 - σ S.G.γ*n 0*n 1) := by
  obtain ⟨a,ha⟩ : ∃ a, S.G.k = a+2 := ⟨S.G.k-2,by have := k_ge S.G;omega⟩
  unfold out remQ probe sumRow
  rw [hv,hu]
  simp only [R,map_add,map_sub,map_mul,map_pow,Nat.cast_mul,Nat.cast_ofNat,ha,
    show 2*(a+2)-1 = 2*a+3 by omega,show a+2-1=a+1 by omega,Nat.add_sub_cancel]
  have hE (j : ℕ) : σ (C (j:ℤ)) = j := by simp
  simp only [hE,map_ofNat, show σ (C (2:ℤ)) = 2 by simp [map_ofNat]]
  ring

lemma normHigh (F a b c u v w : D) (k : ℕ) (hk : 2 ≤ k) (ht : IsUnit (2:D))
    (ha : F ∣ a) (hb : F ∣ b) (hc : F ∣ c) (hu : F^k ∣ u) (hv : F^k ∣ v) (hw : F ∣ w-1)
    (hn : F^(2*k+2) ∣ u^2+v^2+w^2-a*v*w-b*u*w-c*u*v-1) :
    F^(2*k+2) ∣ 2*w - 2 - a*v - b*u + u^2 + v^2 - c*u*v := by
  have h1 := mul_dvd_mul ha hv
  have h2 := mul_dvd_mul hb hu
  rw [← pow_succ'] at h1 h2
  have h3 : F^(k+1) ∣ (w+1)*(w-1) := by
    have hd : F^(k+1) ∣ (F^k)^2 := by rw [← pow_mul];exact pow_dvd_pow _ (by omega)
    have h4 : F^(k+1) ∣ c*u*v := by rw [mul_assoc];exact dvd_mul_of_dvd_right ((show F^(k+1) ∣ F^k*F^k by rw [← pow_two];exact hd).trans (mul_dvd_mul hu hv)) _
    have h := (pow_dvd_pow F (by omega : k+1 ≤ 2*k+2)).trans hn
    convert dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub h (hd.trans (pow_dvd_pow_of_dvd hu 2)))
      (hd.trans (pow_dvd_pow_of_dvd hv 2))) (dvd_mul_of_dvd_left h1 w)) (dvd_mul_of_dvd_left h2 w)) h4 using 1;ring
  have hcop : IsCoprime F (w+1) := by
    obtain ⟨t,ht'⟩ := hw
    obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp ht
    exact ⟨-t*d,d,by linear_combination d*ht' + hd⟩
  have hh := hcop.pow_left.dvd_of_dvd_mul_left h3
  have hx := mul_dvd_mul (dvd_sub (dvd_add h1 h2) hh) hh
  rw [← pow_add, show k+1+(k+1)=2*k+2 by omega] at hx
  convert dvd_add hn hx using 1;ring

end Chart

end
end SFP
