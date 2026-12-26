import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Units
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCorrection

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

open Matrix SFD.Alt
variable {D : Type*} [CommRing D] [Algebra ℚ D]
def cyc (D : Type*) [CommRing D] (i j : I) :=
  cycle (baseP D S.G.α) (baseP D S.G.β) (baseP D S.G.γ) i j

lemma nzF {t : D} (h : atP t S.G.F ≠ 0) : baseP D S.G.F ≠ 0 :=
  fun he => h (by change (baseP D S.G.F).eval t = 0; rw [he,eval_zero])

lemma diagonal (b : I → D[X]) (h0 : baseP D S.G.F ∣ b 0) (h1 : baseP D S.G.F ∣ b 1)
    (h2 : baseP D S.G.F ∣ b 2 - 1) :
    ∃ d e, Diagonal (baseP D S.G.F) (S.cyc D 0 2) (S.cyc D 1 2) b d e := by
  obtain ⟨α,β,γ,ha,hb,hc,ha',hb',_⟩ := S.centers D
  let F := baseP D S.G.F
  have ht : IsUnit (2:D[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map (algebraMap ℚ D[X])
  have hd := fun i j => cycle_div (map_dvd (baseP D) S.ok.Fα) (map_dvd (baseP D) S.ok.Fβ)
    (map_dvd (baseP D) S.ok.Fγ) i j
  have hcol (i : I) (hi : i ≠ 2) (p : I) :
      F^2 ∣ (S.cyc D i 2 *ᵥ b) p - F * leading α β γ 0 0 1 i 2 p := by
    have hl := lead_entry (B:=1) (f:=F) (a:=α) (b:=β) (c:=γ) (J:=0) (L:=0) (d:=1)
      i 2 hi (by simp) (by simp) (by simp) p
    rw [show level i 2 = 1 by simp [level],pow_one,mul_one] at hl
    have hh : F^2 ∣ S.cyc D i 2 p 2 - F * leading α β γ 0 0 1 i 2 p := by
      rw [cyc,ha,hb,hc];exact hl
    have hsum : F^2 ∣ (S.cyc D i 2 *ᵥ b) p - S.cyc D i 2 p 2 := by
      rw [pow_two]
      convert dvd_add (dvd_add (mul_dvd_mul (hd i 2 p 0) h0) (mul_dvd_mul (hd i 2 p 1) h1))
        (mul_dvd_mul (hd i 2 p 2) h2) using 1
      simp [mulVec,dotProduct,Fin.sum_univ_three,cyc];ring
    simpa only [sub_add_sub_cancel] using dvd_add hsum hh
  refine ⟨2*β,2*α,hd 0 2,hd 1 2,(isCoprime_mul_unit_left_left ht _ _).mpr hb'.symm,
    (isCoprime_mul_unit_left_left ht _ _).mpr ha'.symm,?_,?_,?_,?_⟩
  · simpa [leading,F] using hcol 0 (by decide) 0
  · simpa [leading,F] using hcol 0 (by decide) 1
  · simpa [leading,F] using hcol 1 (by decide) 0
  · simpa [leading,F] using hcol 1 (by decide) 1

def approxPoly (b : I → D[X]) (x y : D[X]) :=
  S.app (baseP D) b x y

lemma app_eval {b : I → D[X]} {x y : D[X]} (h : S.approxPoly b x y) (t : D) :
    S.app (atP t) (fun i => (b i).eval t) (x.eval t) (y.eval t) := by
  have hx := Polynomial.eval_dvd (x:=t) h.1
  have hy := Polynomial.eval_dvd (x:=t) h.2
  simp only [eval_pow,eval_sub,eval_mul] at hx hy
  exact ⟨hx,hy⟩

lemma app_trans {σ : ℤ[X] →+* D} {b : I → D} {x y : D}
    (h : S.app σ b x y) (n : I → D) (hd : ∀ i, σ S.G.F^S.G.m ∣ b i - n i) :
    S.app σ n x y := by
  constructor
  · convert dvd_sub h.1 (hd 0) using 1; ring
  · convert dvd_add (dvd_sub h.2 (hd 1)) (dvd_mul_of_dvd_right (hd 0) (σ S.L)) using 1;ring

end Chart

end
end SFP
