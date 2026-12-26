import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.High

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

variable {D : Type*} [CommRing D]
def link (σ : ℤ[X] →+* D) (e : D) (n p : Fin 3 → D) :=
  n 0 = σ S.G.F ^ S.G.k * p 0 ∧
  n 1 - σ S.L*n 0 = σ S.G.F ^ (S.G.k+1)*p 1 ∧
  S.out P σ e n = σ S.G.H * p 2

lemma sign [Algebra ℚ D] (σ : ℤ[X] →+* D) (e : D) (n p : Fin 3 → D)
    (h : S.link P σ e n p) : σ S.G.F ∣ n 2 - 1 := by
  have hk := k_ge S.G
  have hu : σ S.G.F ∣ n 0 := h.1 ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hv : σ S.G.F ∣ n 1 := by
    rw [sub_eq_iff_eq_add.mp h.2.1]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) (dvd_mul_of_dvd_right hu _)
  have hh : σ S.G.F ∣ σ S.G.H :=
    map_dvd σ (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : 2*S.G.k ≠ 0)) S.G.F2)
  have he := dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left hh (p 2))
    (dvd_mul_of_dvd_right hv (σ (S.R P).gy))) (dvd_mul_of_dvd_right hu (σ (S.R P).gx)))
    (dvd_mul_of_dvd_right (map_dvd σ
      (dvd_mul_of_dvd_left (dvd_pow_self S.G.F (by omega : 2*S.G.k-1 ≠ 0)) (P.A 1))) e)
  have hs : σ S.G.F ∣ ((2*P.E:ℕ):D)*(n 2-1) := by
    have h0 : (S.R P).g0 = C ((2*P.E:ℕ):ℤ)+S.G.F^(2*S.G.k-1)*P.A 0 := rfl
    have h1 : (S.R P).ge = S.G.F^(2*S.G.k-1)*P.A 1 := rfl
    rw [← h.2.2,out,h0,h1, map_add, show σ (C ((2*P.E:ℕ):ℤ)) = ((2*P.E:ℕ):D) by simp [map_ofNat],
      show (S.R P).M = 2*P.E from rfl] at he
    convert dvd_add he (map_dvd σ
      (dvd_mul_of_dvd_left (dvd_pow_self S.G.F (by omega : 2*S.G.k-1 ≠ 0)) (P.A 0))) using 1;ring
  have hm : IsUnit ((2*P.E:ℕ):D) := by
    have hq := isUnit_iff_ne_zero.mpr (by have := P.ep; positivity : ((2*P.E:ℕ):ℚ) ≠ 0)
    simpa only [map_natCast] using hq.map (algebraMap ℚ D)
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hm
  have hhi := dvd_mul_of_dvd_left hs d
  rwa [mul_right_comm,hd,one_mul] at hhi

lemma get_link [Algebra ℚ D] (σ : ℤ[X] →+* D) (e : D) (n : Fin 3 → D) (x y : D)
    (hs : S.state σ n) (ha : S.app σ n x y) (hc : σ S.G.H ∣ S.remQ P σ e x y) :
    ∃ p, S.link P σ e n p := by
  have ht : IsUnit (2:D) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map (algebraMap ℚ D)
  have hm := m_ge S.G
  obtain ⟨a,ha'⟩ := (dvd_sub_left (dvd_mul_right _ x)).mp
    ((pow_dvd_pow _ (by omega : S.G.k ≤ S.G.m)).trans ha.1)
  obtain ⟨b,hb'⟩ := (dvd_sub_left (dvd_mul_right _ y)).mp
    ((pow_dvd_pow _ (by omega : S.G.k+1 ≤ S.G.m)).trans ha.2)
  obtain ⟨c,hc'⟩ := (S.hcarry P σ e n x y ht hs ha).mpr hc
  exact ⟨![a,b,c],ha',hb',hc'⟩

end Chart

namespace Frame
variable (A : Frame)

lemma highQuot {a b h k x y : A.R} {m : ℕ} (ha : A.res a = A.res b)
    (hh : A.res h = A.res k) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hdl : h ∣ a^m) (hdr : k ∣ b^m)
    (hx : a^(m+1) ∣ h*x) (hy : b^(m+1) ∣ k*y) (he : A.res (h*x) = A.res (k*y)) :
    A.res x = A.res y := by
  have aux (a h x : A.R) (hn : a ≠ 0) (hd : h ∣ a^m) (hx : a^(m+1) ∣ h*x) : a ∣ x := by
    apply (mul_dvd_mul_iff_left (left_ne_zero_of_mul (show h * (Classical.choose hd) ≠ 0 from
      by rw [← Classical.choose_spec hd];exact pow_ne_zero _ hn))).mp
    rw [pow_succ] at hx
    exact (mul_dvd_mul_right hd a).trans hx
  obtain ⟨u,hu⟩ := aux a h x ha0 hdl hx
  obtain ⟨v,hv⟩ := aux b k y hb0 hdr hy
  have h : h*(x-y) ∈ A.J := by
    rw [mul_sub,← A.eqJ]; simpa only [map_mul,← hh] using he
  obtain ⟨d,hd⟩ := hdl
  have hm : a^m*(x-y) ∈ A.J := by
    rw [hd,mul_right_comm]
    exact Ideal.mul_mem_right _ _ h
  have hg : A.res (x-y) = A.res (a*(u-v)) := by simp only [hu,hv,map_sub,map_mul,ha]; ring
  rw [← sub_eq_zero,← map_sub,hg,Ideal.Quotient.eq_zero_iff_mem]
  apply A.radJ (Nat.succ_ne_zero m)
  have hh' : a^m*(a*(u-v)) ∈ A.J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,show Ideal.Quotient.mk A.J = A.res from rfl,map_mul,← hg,
      ← map_mul,Ideal.Quotient.eq_zero_iff_mem]
    exact hm
  rw [pow_succ,mul_pow]
  convert Ideal.mul_mem_right ((u-v)^m) A.J hh' using 1; ring

end Frame

end
end SFP
