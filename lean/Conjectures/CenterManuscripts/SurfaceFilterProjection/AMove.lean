import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.RepeatActual
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCycleOrder

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

open SurfaceFilterTrichotomy

theorem alternating_move : (S.R P).AMove := by
  intro A t z e m hm hb he ht hz hne a u i j n p hij ha hu hh
  let w := fun l => tailWord (a l) i j (2*n l) (u l)
  have h := (A.link_iff S P t e w p).mpr (Eventually.of_forall hh)
  have hs := S.sign P _ _ _ _ h
  obtain ⟨U,hU,hd,_⟩ := A.pathK S.G S.ok a ha
  obtain ⟨V,hV,_,J,L,d,hcol,hJ,hL⟩ := A.pathK S.G S.ok u hu
  obtain ⟨s,hs',h0⟩ := hd 0
  obtain ⟨s',ht',h1⟩ := hd 1
  have ho := hJ.odd hL hs' ht' hcol.hd S.ev
  let b : Fin 3 → A.K[X][X] := fun k => window S.G.m U (S.cyc A.K i j) V k 2
  have hg (k : Fin 3) : atP (A.zz t) S.G.F^S.G.m ∣
      SFD.Alt.val (A.zz t) (A.natZ n) (b k) - A.nu S.G t w k :=
    (A.πeq _ _ _ _).mp (A.repeat_actual S t a u i j n _ rfl U V hU hV k)
  have hj : level i j ≤ S.G.k := by have := k_ge S.G;unfold level;split <;> omega
  let E := A.smallInt (fun l => (e l:ℤ)) he
  have hc (l : Fin S.G.n) := (A.localParams S l U V J L d s s' h0 h1 hs' ht' hcol ho).shapes
    i j hij (by have := m_ge S.G;omega : 2 ≤ S.G.m)
  obtain ⟨f,x,y,hf,hx,hy,hq⟩ := S.alternate P (A.zz t) (A.natZ n) E _ _
    (A.nz S t) (A.state_of S t w hs) h b _ hj hg
    (fun l => ⟨A.irr S l,A.hugeReflect S ht l,(hc l).1 0,(hc l).2.1 1,(hc l).2.2⟩)
  obtain ⟨r,hr,hf'⟩ := A.realize S hz hne hf
  let v := fun l => tailWord (a l) i j (2*r l) (u l)
  have hv (l : A.I) : signs (v l) 2 = signs (w l) 2 := by
    simp only [v,w,tailWord,signs_add,signs_alt]
  have hν (k : Fin 3) : A.res (A.nu S.G z w k) = A.res (A.nu S.G z v k) :=
    A.change_n S z a u i j hr k
  have h' := A.finish S P ht hz hm hb h v hv hν x y _ hx hy hq (fun k => by
    rw [evalVal]
    exact A.repeat_actual S z a u i j r _ hf' U V hU hV k)
  exact h'.mono (fun l hl => ⟨r l,hl⟩)


end Frame

end
end SFP
