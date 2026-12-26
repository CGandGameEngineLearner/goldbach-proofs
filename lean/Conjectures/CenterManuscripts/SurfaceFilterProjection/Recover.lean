import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Preserve
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Transfer

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

lemma recover (z : A.I → ℤ) (e m : A.I → ℕ) (p : A.I → SFB.Pt) (v : A.I → Word)
    (hm : ∀ i, 0 < m i) (hb : A.B (A.z fun i => (m i:ℤ))) (q : Fin 3 → A.R)
    (hq : S.link P (atP (A.zz z)) (A.natZ e) (A.nu S.G z v) q)
    (he : ∀ i, A.res (A.pt p i) = A.res (q i)) :
    ∀ᶠ i in A.U.toFilter, ∃ r, (S.R P).raw (z i) (e i) (v i) r ∧ ∀ j, p i j ≡ r j [ZMOD m i] := by
  have hi (j : Fin 3) : ∃ a : A.I → ℤ, A.familyZ a = q j := by
    obtain ⟨x,hx⟩ := A.pick (y:=A.z fun i => p i j) (he j).symm
    induction x using Germ.inductionOn with | _ x => exact ⟨x,hx⟩
  choose r hr using hi
  let b : A.I → SFB.Pt := fun i j => r j i
  have hq' : A.pt b = q := funext hr
  rw [← hq'] at hq
  have hs : A.z (fun i => (m i:ℤ)) ≠ 0 := by
    intro hh
    obtain ⟨i,hi⟩ := (A.zeq (y:=fun _ => 0) |>.mp hh).exists
    have := hm i;omega
  have hg (j : Fin 3) : ∀ᶠ i in A.U.toFilter, p i j ≡ b i j [ZMOD m i] :=
    (A.family_res (fun i => p i j) (r j)).mp ((he j).trans (congrArg A.res (hr j)).symm) _ hb hs
  filter_upwards [(A.link_iff S P z e v b).mp hq,eventually_all.mpr hg] with i h1 h2
  exact ⟨b i,h1,h2⟩

lemma finish {t z : A.I → ℤ} {e m : A.I → ℕ} {w : A.I → Word} {p : A.I → SFB.Pt}
    (ht : ¬A.B (A.z t)) (htz : A.Close (A.zz t) (A.zz z))
    (hm : ∀ i, 0 < m i) (hb : A.B (A.z fun i => (m i:ℤ)))
    (h : S.link P (atP (A.zz t)) (A.natZ e) (A.nu S.G t w) (A.pt p))
    (v : A.I → Word) (hv : ∀ i, signs (v i) 2 = signs (w i) 2)
    (he : ∀ k, A.res (A.nu S.G z w k) = A.res (A.nu S.G z v k))
    (x y : A.R[X]) (b : Fin 3 → A.R[X])
    (hx : S.app (atP (A.zz t)) (A.nu S.G t w) (x.eval (A.zz t)) (y.eval (A.zz t)))
    (hy : S.approxPoly b x y)
    (hc : baseP A.R S.G.H ∣ S.remQ P (baseP A.R) (C (A.natZ e)) x y)
    (hn : ∀ k, A.π S.G z ((b k).eval (A.zz z)) = A.π S.G z (A.nu S.G z v k)) :
    ∀ᶠ i in A.U.toFilter, ∃ r, (S.R P).raw (z i) (e i) (v i) r ∧ ∀ j, p i j ≡ r j [ZMOD m i] := by
  have hs := S.sign P _ _ _ _ h
  have hv' := A.states S ht w hs z v hv
  obtain ⟨q,hq,heq⟩ := A.matched S P (A.close_res htz) _ _ _ _
    (fun k => (A.change_t S htz w k).trans (he k)) x y
    ⟨A.state_of S _ _ hs,A.nz S _,hx⟩
    ⟨hv',A.nz S _,S.app_trans (S.app_eval hy _) _ (fun k => (A.πeq _ _ _ _).mp (hn k))⟩ h hc
  exact A.recover S P z e m p v hm hb q hq heq


end Frame

end
end SFP
