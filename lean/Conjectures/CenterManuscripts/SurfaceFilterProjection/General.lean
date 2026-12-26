import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Adjust

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

open SFD.Alt
variable {D : Type*} [CommRing D] [Algebra ℚ D] [IsDomain D]

lemma pre (t e : D) (n p b : I → D)
    (hs : S.state (atP t) n) (h : S.link P (atP t) e n p)
    (hb : ∀ i, atP t S.G.F^S.G.m ∣ b i - n i) :
    ∃ x y : D, b 0 = atP t S.G.F^S.G.k*x ∧
      b 1 - atP t S.L * b 0 = atP t S.G.F^(S.G.k+1)*y ∧
      S.app (atP t) n x y ∧ atP t S.G.H ∣ S.remQ P (atP t) e x y := by
  have hm := m_ge S.G
  have hx : atP t S.G.F^S.G.k ∣ b 0 :=
    (dvd_sub_left (show atP t S.G.F^S.G.k ∣ n 0 from ⟨_,h.1⟩)).mp
    ((pow_dvd_pow _ (by omega)).trans (hb 0))
  have hy : atP t S.G.F^(S.G.k+1) ∣ b 1 - atP t S.L*b 0 := by
    apply (dvd_sub_left (show atP t S.G.F^(S.G.k+1) ∣ n 1 - atP t S.L*n 0 from ⟨_,h.2.1⟩)).mp
    apply (pow_dvd_pow _ (by omega : S.G.k+1 ≤ S.G.m)).trans
    convert dvd_sub (hb 1) (dvd_mul_of_dvd_right (hb 0) (atP t S.L)) using 1;ring
  obtain ⟨x,hx⟩ := hx;obtain ⟨y,hy⟩ := hy
  have ha : S.app (atP t) b x y := by
    unfold app;rw [hy,hx,sub_self,sub_self];simp
  have ht : IsUnit (2:D) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map (algebraMap ℚ D)
  have ha' := S.app_trans ha n hb
  exact ⟨x,y,hx,hy,ha',(S.hcarry P _ e n x y ht hs ha').mp ⟨_,h.2.2⟩⟩

lemma adjust (t e : D) (n p : I → D) (b : I → D[X])
    (hn : atP t S.G.F ≠ 0) (hs : S.state (atP t) n) (h : S.link P (atP t) e n p)
    (hb : ∀ i, atP t S.G.F^S.G.m ∣ (b i).eval t - n i)
    (h0 : baseP D S.G.F ∣ b 0) (h1 : baseP D S.G.F ∣ b 1) (h2 : baseP D S.G.F ∣ b 2 - 1) :
    ∃ a c x y : D[X], a.eval t = 0 ∧ c.eval t = 0 ∧ S.app (atP t) n (x.eval t) (y.eval t) ∧
    S.approxPoly (action S.G.m (S.cyc D 0 2) (S.cyc D 1 2) a c b) x y ∧
    baseP D S.G.H ∣ S.remQ P (baseP D) (C e) x y := by
  obtain ⟨u,v,hu,hv,hh,hq⟩ := S.pre P t e n p (fun i => (b i).eval t) hs h hb
  obtain ⟨x,y,hx,hy,ht⟩ := S.extRem P t e u v hn hq
  obtain ⟨d₁,d₂,hd⟩ := S.diagonal b h0 h1 h2
  let F := baseP D S.G.F
  let L := baseP D S.L
  let U := F ^ S.G.k * x
  let V := L*U + F^(S.G.k+1)*y
  have hk := k_ge S.G
  have hU : F ∣ U := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hV : F ∣ V := dvd_add (dvd_mul_of_dvd_right hU _)
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have hUt : U.eval t = (b 0).eval t := by
    rw [hu];unfold U;rw [eval_mul,eval_pow,hx];rfl
  have hVt : V.eval t = (b 1).eval t := by
    unfold V; rw [eval_add,eval_mul,hUt,eval_mul,eval_pow,hy]
    exact (sub_eq_iff_eq_add'.mp hv).symm
  obtain ⟨a,c,ha,hc,hd1,hd2⟩ := correct_at hd t hn (dvd_sub hU h0) (dvd_sub hV h1) hUt hVt S.G.m
  refine ⟨a,c,x,y,ha,hc,by rwa [hx,hy],⟨(dvd_sub_comm.mp hd1),?_⟩,ht⟩
  convert dvd_sub (dvd_mul_of_dvd_right hd1 L) hd2 using 1
  unfold V U F L; ring

end Chart

end
end SFP
