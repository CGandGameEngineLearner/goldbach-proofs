import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Together

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)

lemma match_out {t z : A.R} (ht : A.res t = A.res z) (n m : Fin 3 → A.R)
    (he : ∀ i, A.res (n i) = A.res (m i)) (e : A.R) :
    A.res (S.out P (atP t) e n) = A.res (S.out P (atP z) e m) := by
  have h (p : ℤ[X]) : A.res (atP t p) = A.res (atP z p) := A.eval_res ht (baseP A.R p)
  simp only [out,map_sub,map_mul,h,he]

lemma matched {t z : A.R} (ht : A.res t = A.res z) (e : A.R)
    (n m p : Fin 3 → A.R) (he : ∀ i, A.res (n i) = A.res (m i))
    (x y : A.R[X]) (hn : A.Ready S t n x y) (hm : A.Ready S z m x y)
    (h : S.link P (atP t) e n p)
    (hc : baseP A.R S.G.H ∣ S.remQ P (baseP A.R) (C e) x y) :
    ∃ q, S.link P (atP z) e m q ∧ ∀ i, A.res (p i) = A.res (q i) := by
  obtain ⟨d,hd⟩ := hc
  have hq (u : A.R) : S.remQ P (atP u) e (x.eval u) (y.eval u) = atP u S.G.H * d.eval u := by
    rw [← S.rem_eval,hd,eval_mul];rfl
  obtain ⟨q,hq'⟩ := S.get_link P _ e _ _ _ hm.st hm.approx ⟨_,hq z⟩
  refine ⟨q,hq',fun i => ?_⟩
  have hF (p : ℤ[X]) : A.res (atP t p) = A.res (atP z p) := A.eval_res ht (baseP A.R p)
  have hg := m_ge S.G
  fin_cases i
  · refine A.high_xy S t z ht hn.nz hm.nz S.G.k (by omega) x (p 0) (q 0) ?_ ?_ ?_
    · rw [← h.1,← hq'.1]; exact he _
    · rw [← h.1]; exact hn.approx.1
    · rw [← hq'.1]; exact hm.approx.1
  · refine A.high_xy S t z ht hn.nz hm.nz (S.G.k+1) (by omega) y (p 1) (q 1) ?_ ?_ ?_
    · rw [← h.2.1,← hq'.2.1]; simp only [map_sub,map_mul,he,hF]
    · rw [← h.2.1]; exact hn.approx.2
    · rw [← hq'.2.1]; exact hm.approx.2
  · have hs := S.high P _ e _ _ _ A.u2 hn.st hn.approx
    have hs' := S.high P _ e _ _ _ A.u2 hm.st hm.approx
    rw [h.2.2,hq,← mul_add] at hs
    rw [hq'.2.2,hq,← mul_add] at hs'
    have hd' := A.highQuot (hF S.G.F) (hF S.G.H) hn.nz hm.nz (S.denH _) (S.denH _)
      hs hs' (by
        rw [mul_add,mul_add,← h.2.2,← hq'.2.2,map_add,map_add,A.match_out S P ht n m he e]
        simp only [map_mul,hF,A.eval_res ht d])
    rw [map_add,map_add,A.eval_res ht d,add_left_inj] at hd'
    exact hd'

end Frame

end
end SFP
