import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

open Conjectures.Bsd.RcBalletMega.SharpProtocols

theorem Conjectures.Bsd.RcBalletMegaSharpKiteSink : (
Conjectures.Bsd.RcBalletMega.Targets.SharpProtocolsKiteSink
) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m L b hb hm hL lo hi
    have hp : 0 < (L : ℝ) := by exact_mod_cast hm.trans_le lo
    let c : Band := ⟨b.a / L,b.b / L,div_pos b.pos hp,
      div_le_div_of_nonneg_right b.le hp.le⟩
    let w : Wing := ⟨c,m,L,hm,hL,lo,hi⟩
    refine ⟨w,⟨?_⟩,rfl,rfl,?_⟩
    · change b.b / L ≤ 3/2 * (b.a / L)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hb hp.le
    · have a : (L:ℝ) * (b.a / L) = b.a := by field_simp
      have e : (L:ℝ) * (b.b / L) = b.b := by field_simp
      simp only [w,Wing.high,c,Band.scale,a,e]
  · intro t D u w d x hD hd
    have hL : (0:ℝ) < t.L := by exact_mod_cast t.m_pos.trans_le t.lo
    have he := (div_le_iff₀ (mul_pos hD hL)).mp hd
    linarith only [he]
  · intro k C d ε h he _
    obtain ⟨u,x,hu,hx,hy⟩ := h ε he
    exact ⟨u,hu,x,hx,hy.trans (by linarith)⟩

