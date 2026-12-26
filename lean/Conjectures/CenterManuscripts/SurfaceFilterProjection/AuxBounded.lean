import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxResize

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Sys
variable (S : Sys)

def bound (n J M : ℕ) (L : Tests) :=
  let h := 2*depth n L+1
  let B := width J (depth n L)
  let k := altMin n L h (B+1)
  h + span B M + 2*(k+M^3) + (B+1)

def limit (b e : ℕ) (t : ℤ) (L : Tests) :=
  bound (S.fixedCost b e t) (S.fixedJ b e t) (S.group b e t L) L

def pass (b e : ℕ) (t : ℤ) (L : Tests) (w : Word) :=
  let p := S.point (S.T b e t) e w
  Reduced w ∧ S.link (S.T b e t) e w p ∧ test L (extend t p)

def check (b e : ℕ) (t : ℤ) (L : Tests) :=
  ∃ w : Word, w.length ≤ S.limit b e t L ∧ S.pass b e t L w

variable {b e : ℕ} {t : ℤ} {w : Word} {p : Pt} {L : Tests}
lemma pass_of_link (hr : Reduced w) (hp : S.link (S.T b e t) e w p)
    (ht : test L (extend t p)) : S.pass b e t L w := by
  unfold pass;rw [S.point_eq hp]
  exact ⟨hr,hp,ht⟩

set_option maxHeartbeats 1000000 in
lemma check_iff : S.check b e t L ↔ ∃ p, S.ok b e L t p := by
  constructor
  · rintro ⟨w,_,hr,hl,ht⟩
    exact ⟨_,⟨w,hr,hl⟩,ht⟩
  rintro ⟨p,⟨w,hr,hl⟩,ht⟩
  let n := S.fixedCost b e t
  let J := S.fixedJ b e t
  let M := S.group b e t L
  let h := 2*depth n L+1
  let B := width J (depth n L)
  let k := altMin n L h (B+1)
  change ∃ v : Word, v.length ≤ h + span B M + 2*(k+M^3) + (B+1) ∧ S.pass b e t L v
  by_cases hh : Tall B (w.drop h)
  · obtain ⟨i,a,u,rfl,ha,hu⟩ := tall_cut hh
    have hr0 : Reduced (i::a) := (reduced_iff_chain _).mpr
      ((reduced_iff_chain ((i::a)++u)).mp hr).left_of_append
    obtain ⟨v,q,hr',hv,hlen,hq,hc⟩ := S.restore L B hr0 hl
    refine ⟨(i::a)++v,?_,S.pass_of_link hr' hq ?_⟩
    · change v.length ≤ span B M at hlen
      simp only [List.length_append,List.length_cons,h];omega
    exact (S.tall_compare (L:=L) (S.fixedScale b e t _) ha hu hv hr hr' hl hq
      (congr_extend (Int.ModEq.refl t) hc)).mp ht
  obtain ⟨a,i,j,r,u,ha,hij,hu,rfl⟩ := not_tall_decomp hr hh
  by_cases hk : k ≤ r
  · obtain ⟨s,q,hs,hs',hq,hc⟩ := S.resize L k (a:=a) (i:=i) (j:=j) (u:=u) (n:=r) hl
    have hk0 : 0 < k := by unfold k altMin;omega
    have hr' := (reduced_tailWord_iff (a:=a) (b:=u) hij (hk0.trans_le hk) (hk0.trans_le hs)).mp hr
    refine ⟨_,?_,S.pass_of_link hr' hq ?_⟩
    · change s ≤ k+M^3 at hs'
      simp only [List.length_append,alt_length];omega
    exact (S.alt_compare (L:=L) (S.fixedScale b e t _) ha hu hij hk hs hr hr' hl hq
      (congr_extend (Int.ModEq.refl t) hc)).mp ht
  refine ⟨_,?_,S.pass_of_link hr hl ht⟩
  simp only [List.length_append,alt_length];omega

end Sys

end
end SFD
