import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AltPatch
import Conjectures.CenterManuscripts.SurfaceFilterProjection.WordK

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial hiding map_dvd
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)

open SFD.Alt

lemma irr (i : Fin S.G.n) : Irreducible (baseP A.K (S.G.fZ i)) := by
  simpa [baseP,Frame.quad,fZ] using A.irred _ (S.G.cs i) (S.ok.nonsq i)
lemma hugeReflect {t : A.Z} (ht : ¬ A.B t) (i : Fin S.G.n) :
    Reflects (C (A.iZ t)) (baseP A.K (S.G.fZ i)) := by
  simpa [baseP,Frame.quad,fZ] using A.reflects ht _ (S.G.cs i) (S.ok.nonsq i)
lemma nzConst {D : Type*} [Field D] {p : D[X]} (h : Irreducible p) {a : D} (ha : a ≠ 0) :
    ¬p ∣ C a := fun hd => h.not_dvd_one (hd.trans (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)).dvd)
lemma signed_ne {D : Type*} [Field D] {s : D} (hs : s = 1 ∨ s = -1) : s ≠ 0 := by
  rcases hs with rfl|rfl <;> simp

lemma localParams (i : Fin S.G.n) (U V : WMat A.K) (j l d s t : A.K)
    (h0 : ∀ r, baseP A.K S.G.F ∣ U 0 r - if r=0 then C s else 0)
    (h1 : ∀ r, baseP A.K S.G.F ∣ U 1 r - if r=1 then C t else 0)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hv : Column S.G V j l d)
    (ho : t*(d-2*j)-s*S.η*(2*l-d) ≠ 0) :
    Local (baseP A.K (S.G.fZ i)) (baseP A.K S.G.α) (baseP A.K S.G.β)
      (baseP A.K S.G.γ) (baseP A.K S.L) (C s) (C t) (C j) (C l) (C d) (C (S.η:A.K)) U V := by
  have hi := A.irr S i
  let f := baseP A.K (S.G.fZ i)
  let F := baseP A.K S.G.F
  let g := ∏ r ∈ Finset.univ.erase i, baseP A.K (S.G.fZ r)
  have hF : F = f*g := by
    unfold F;rw [S.Fprod];exact (Finset.mul_prod_erase _ _ (mem_univ i)).symm
  have hfg : f ∣ F := hF.symm ▸ dvd_mul_right _ _
  have hcop : IsCoprime f g := IsCoprime.prod_right (fun j hj =>
    S.cop _ _ _ (Finset.ne_of_mem_erase hj).symm)
  have h2 := pow_dvd_pow_of_dvd hfg 2
  obtain ⟨a,b,c,ha,hb,hc,ea,eb,ec,eL,hL⟩ := S.centers A.K
  have hn (a : A.K[X]) (h : IsCoprime F a) : ¬ f^2 ∣ F*a := by
    intro hd
    rw [pow_two,hF,mul_assoc] at hd
    exact hi.not_dvd_one ((hcop.mul_right (h.of_isCoprime_of_dvd_left hfg)).isUnit_of_dvd
      ((mul_dvd_mul_iff_left hi.ne_zero).mp hd)).dvd
  refine ⟨hi,hfg.trans (map_dvd (baseP A.K) S.ok.Fα),hfg.trans (map_dvd (baseP A.K) S.ok.Fβ),
    hfg.trans (map_dvd (baseP A.K) S.ok.Fγ),by rw [ha];exact hn a ea,by rw [hb];exact hn b eb,
    by rw [hc];exact hn c ec,hi.coprime_iff_not_dvd.mp (eL.of_isCoprime_of_dvd_left hfg),
    ?_,nzConst hi (signed_ne hs),nzConst hi (signed_ne ht),nzConst hi (signed_ne hv.hd),?_,
    fun r => hfg.trans (h0 r),fun r => hfg.trans (h1 r),h2.trans hv.first,h2.trans hv.second,
    h2.trans hv.third⟩
  · rw [ha,hb];apply h2.trans
    rw [pow_two]
    convert mul_dvd_mul (dvd_refl F) hL using 1;unfold F;ring
  · simpa only [map_mul,map_sub,map_ofNat] using nzConst hi ho

end Frame

end
end SFP
