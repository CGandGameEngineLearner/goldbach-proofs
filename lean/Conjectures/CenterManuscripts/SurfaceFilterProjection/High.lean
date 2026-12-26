import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Residual

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

variable {D : Type*} [CommRing D]

def app (σ : ℤ[X] →+* D) (n : Fin 3 → D) (x y : D) : Prop :=
  σ S.G.F^S.G.m ∣ n 0 - σ S.G.F^S.G.k*x ∧
  σ S.G.F^S.G.m ∣ (n 1 - σ S.L*n 0) - σ S.G.F^(S.G.k+1)*y

def state (σ : ℤ[X] →+* D) (n : Fin 3 → D) :=
  σ S.G.F^S.G.m ∣ quadN (σ S.G.α) (σ S.G.β) (σ S.G.γ) n - 1 ∧ σ S.G.F ∣ n 2 - 1

lemma high (σ : ℤ[X] →+* D) (e : D) (n : Fin 3 → D) (x y : D) (ht : IsUnit (2:D))
    (hs : S.state σ n) (ha : S.app σ n x y) :
    σ S.G.F^(2*S.G.k+2) ∣ S.out P σ e n + S.remQ P σ e x y := by
  let F := σ S.G.F
  let j := 2*S.G.k+2
  have hm := m_ge S.G
  have h1 : F^j ∣ F^S.G.m := pow_dvd_pow _ (by unfold j; omega)
  have hx : F^S.G.k ∣ n 0 :=
    (dvd_sub_left (dvd_mul_right _ x)).mp ((pow_dvd_pow _ (by omega)).trans ha.1)
  have hy : F^S.G.k ∣ n 1 :=
    (dvd_sub_left (dvd_mul_of_dvd_right hx (σ S.L))).mp
      ((dvd_sub_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) y)).mp
        ((pow_dvd_pow _ (by omega)).trans ha.2))
  have hh := normHigh F _ _ _ _ _ _ _ (k_ge S.G) ht (map_dvd σ S.ok.Fα)
    (map_dvd σ S.ok.Fβ) (map_dvd σ S.ok.Fγ) hx hy hs.2 (h1.trans hs.1)
  let I := Ideal.span ({F^j} : Set D)
  let π := Ideal.Quotient.mk I
  have he (a b : D) : π a = π b ↔ F^j ∣ a-b := by
    rw [Ideal.Quotient.eq];exact Ideal.mem_span_singleton
  have hz (a : D) : π a = 0 ↔ F^j ∣ a := by
    rw [Ideal.Quotient.eq_zero_iff_mem];exact Ideal.mem_span_singleton
  have hu := (he _ _).mpr (h1.trans ha.1)
  have hv := (he _ _).mpr (h1.trans ha.2)
  rw [map_mul,map_pow] at hu
  rw [map_sub,map_mul,map_mul,map_pow,sub_eq_iff_eq_add,add_comm] at hv
  have hh' := (hz _).mpr (dvd_mul_of_dvd_right hh (P.E:D))
  apply (hz _).mp
  have h := S.remQ_eq P (π.comp σ) (π e) (π x) (π y) (fun i => π (n i)) hu hv
  have he' : π (S.out P σ e n + S.remQ P σ e x y) =
      S.out P (π.comp σ) (π e) (fun i => π (n i)) + S.remQ P (π.comp σ) (π e) (π x) (π y) := by
    simp only [out,remQ,probe,sumRow,map_mul,map_sub,map_natCast,map_pow,map_add,RingHom.comp_apply]
  rw [he',h]
  simpa only [map_mul,map_sub,map_natCast,map_pow,map_add,RingHom.comp_apply,map_ofNat] using hh'

lemma dividesH : S.G.H ∣ S.G.F ^ (2*S.G.k+1) := by
  rw [pow_succ];exact mul_dvd_mul_left _ (S.G.spF2_dvd S.ok)
lemma denH (σ : ℤ[X] →+* D) : σ S.G.H ∣ σ S.G.F^(2*S.G.k+1) :=
  by rw [← map_pow];exact map_dvd σ S.dividesH
lemma hcarry (σ : ℤ[X] →+* D) (e : D) (n : Fin 3 → D) (x y : D) (ht : IsUnit (2:D))
    (hs : S.state σ n) (ha : S.app σ n x y) :
    σ S.G.H ∣ S.out P σ e n ↔ σ S.G.H ∣ S.remQ P σ e x y := by
  have h := (S.denH σ).trans ((pow_dvd_pow _ (Nat.le_succ _)).trans (S.high P σ e n x y ht hs ha))
  exact ⟨fun a => (dvd_add_right a).mp h,fun a => (dvd_add_left a).mp h⟩

end Chart

end
end SFP
