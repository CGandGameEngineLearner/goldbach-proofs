import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Aligned

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg

section
variable {R : Type*} [CommRing R]

theorem split_norm (α β γ u v w F L x y : R) (k : ℕ) (hk : 2 ≤ k)
    (h2 : IsUnit (2:R)) (ha : F ∣ α) (hb : F ∣ β) (hc : F ∣ γ)
    (hu : u = F^k*x) (hv : v = L*u + F^(k+1)*y) (hw : F ∣ w-1)
    (hq : F^(2*k+1) ∣ u^2 + v^2 + w^2 - α*v*w - β*u*w - γ*u*v - 1) :
    F^(2*k+1) ∣ 2*w - 2 - α*v - β*u + F^(2*k)*(1+L^2)*x^2 := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  subst v u
  have hw2 : F^(k+1) ∣ (w+1)*(w-1) := by
    obtain ⟨z,hz⟩ := (pow_dvd_pow F (by omega : k+1 ≤ 2*k+1)).trans hq
    obtain ⟨n,hn⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    rw [hn] at hz ⊢
    refine ⟨z-F^n*(x^2+(L*x+F*y)^2)+a*(L*x+F*y)*w+b*x*w+
      F^(n+1)*c*x*(L*x+F*y),?_⟩
    linear_combination hz
  have hcop : IsCoprime F (w+1) := by
    obtain ⟨t,ht⟩ := hw
    obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp h2
    exact ⟨-t*d,d,by linear_combination d*ht + hd⟩
  obtain ⟨z,hz⟩ := hcop.pow_left.dvd_of_dvd_mul_left hw2
  obtain ⟨j,hj⟩ := hq
  refine ⟨j - (2*L*x*y + F*y^2 + F*z^2 - F*a*(L*x+F*y)*z - F*b*x*z - c*x*(L*x+F*y)),?_⟩
  linear_combination hj - (w-1+F^(k+1)*z-F*a*(L*(F^k*x)+F^(k+1)*y)-F*b*(F^k*x))*hz

end

namespace Chart
variable {W : ℕ → Prop} (S : Chart W)

lemma norm (w : Word) : S.G.S ∣ quadN S.G.α S.G.β S.G.γ (S.G.nu w) - 1 :=
  quad_local _ _ _ _ _ _ _ _ S.ok.cong_K S.ok.cong_a S.ok.cong_b S.ok.cong_c w _
    (orb_eq S.ok w) (S_monic' S.ok).ne_zero

def z0 (w : Word) := 2*S.G.nu w 2 - 2 - S.G.α*S.G.nu w 1 - S.G.β*S.G.nu w 0

lemma expand (w : Word) (x y : ℤ[X]) (h : S.XY w x y) (hw : S.G.F ∣ S.G.nu w 2 - 1) :
    S.G.F^(2*S.G.k+1) ∣ S.z0 w + S.G.F^(2*S.G.k)*(1+S.L^2)*x^2 := by
  have hQ : S.G.F^(2*S.G.k+1) ∣ quadN S.G.α S.G.β S.G.γ (S.G.nu w) - 1 :=
    (pow_dvd_pow _ (by have := m_ge S.G; omega : 2*S.G.k+1 ≤ S.G.m)).trans (S.norm w)
  let φ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have h2 : IsUnit (2:ℚ[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map (C : ℚ →+* ℚ[X])
  have h1 := map_dvd φ hQ
  have h3 := map_dvd φ hw
  have hu := congrArg φ h.1
  have hv := congrArg φ h.2
  simp only [quadN,map_sub,map_mul,map_pow,map_add,map_one] at h1 h3 hu hv
  have ha := split_norm _ _ _ _ _ _ _ (φ S.L) (φ x) (φ y) _ (k_ge S.G) h2
    (map_dvd φ S.ok.Fα) (map_dvd φ S.ok.Fβ) (map_dvd φ S.ok.Fγ) hu hv h3 h1
  apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    (S.ok.F_monic.pow _)).mp
  change φ _ ∣ φ _
  simpa only [z0,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using ha

end Chart

end
end SFP
