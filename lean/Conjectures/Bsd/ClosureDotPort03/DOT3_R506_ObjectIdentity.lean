import Conjectures.Bsd.ClosureDotPort03.DOT3_R505_FaithfulLift
import Conjectures.Bsd.ClosureDotPort03.DOT3_R501_DegreePressureIso
/-! Private actual generic iso with directed degree gives true iso; Strict.compare object equality.
Accepted C03V2 actual Tor/tor_pos/d and Strict.compare. Actual Integral identity lift remains premise. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem iso_of_generic_deg_R506 {W : Coh} {A B : W.C.Ob} (f : W.C.Arr)
    (hf : Sheet.Arr.On f A B) (ha : W.Bundle A) (gi : (W.η.arr f).Iso)
    (dc : W.d B ≤ W.d A) : f.Iso := by
  have m : f.Mono := by
    change f.ker = ⊥
    apply (W.bundle_iff A).mp ha
    · rw [← hf.src]; exact f.ker_le_full
    · rw [eta_ker_R500 W f, show (W.η.arr f).ker = ⊥ from gi.1]
  let U := f.im
  have u : U ≤ B.full := by rw [← hf.tgt]; exact f.im_le_full
  let q := B.proj U
  have qs : q.src = B := proj_src_R500 B U
  have qk : q.ker = U := proj_ker_R500 B U u
  have qe : q.Epi := by
    change (B.proj U).Epi
    unfold Sheet.Ob.proj
    exact Sheet.Coker.proj_epi ..
  have hηU : W.η.cut U = (W.η.ob B).full := by
    change W.η.cut f.im = _
    rw [eta_cut_im_R505 W f, show (W.η.arr f).im = (W.η.arr f).tgt.full from gi.2,
      W.η.tgt_arr, hf.tgt]
  have hηker : (W.η.arr q).ker = (W.η.arr q).src.full := by
    rw [← eta_ker_R500 W q,qk,hηU,W.η.src_arr,qs]
  have hηim : (W.η.arr q).im = ⊥ := by
    change (W.η.arr q).map (W.η.arr q).src.full = ⊥
    exact (Sheet.Arr.map_eq_bot_iff (f:=W.η.arr q) le_rfl).mpr hηker.ge
  have hqe : (W.η.arr q).im = (W.η.arr q).tgt.full := eta_epi_R501 W q qe
  have hQfull : (W.η.ob (B.quot U)).full = ⊥ := by
    change (W.η.ob q.tgt).full = ⊥
    rw [← W.η.tgt_arr q]
    exact hqe.symm.trans hηim
  have tor : W.Tor (B.quot U) := by
    change (W.η.ob (B.quot U)).rk = 0
    unfold Sheet.Ob.rk
    rw [hQfull,Sheet.Cut.len_bot]
  have hc : W.charge q.im + W.charge (q.src.full ⊓ q.ker) = W.charge q.src.full :=
    W.charge.map q le_rfl
  rw [show q.im = q.tgt.full from qe,qs,qk,inf_eq_right.mpr u] at hc
  change W.d (B.quot U) + W.charge U = W.d B at hc
  have hA : W.charge U = W.d A := by
    have z := mono_charge_map_R498 W.charge f m (U:=f.src.full) le_rfl
    change W.charge U = W.charge f.src.full at z
    rw [hf.src] at z
    exact z
  have dQ : W.d (B.quot U) ≤ 0 := by linarith
  have Qzero : (B.quot U).full = ⊥ := by
    by_contra hn
    exact (not_lt_of_ge dQ) (W.tor_pos tor hn)
  have qim : q.im = ⊥ := (show q.im = q.tgt.full from qe).trans Qzero
  have full_le : q.src.full ≤ q.ker := (Sheet.Arr.map_eq_bot_iff (f:=q) le_rfl).mp qim
  rw [qs,qk] at full_le
  refine ⟨m,?_⟩
  change U = f.tgt.full
  rw [hf.tgt]
  exact le_antisymm u full_le

theorem strict_object_eq_of_identity_iso_R506 {W : Coh} [W.Strict] {A B : W.C.Ob}
    (f : W.C.Arr) (hf : Sheet.Arr.On f A B) (i : f.Iso) (ha : W.Bundle A)
    (e : W.η.arr f = (W.η.ob A).id) : A = B := by
  have e' : W.η.arr f = (W.η.ob f.src).id := by rw [hf.src]; exact e
  have eq := Coh.Strict.compare (W:=W) i e' (fun n => (n (by rw [hf.src]; exact ha)).elim)
  have st : f.tgt = f.src := congrArg (fun a : W.C.Arr => a.tgt) eq
  exact hf.src.symm.trans (st.symm.trans hf.tgt)

theorem object_eq_of_integral_identity_R506 {W : Coh} [W.Strict] {A B : W.C.Ob}
    (h : W.Integral A B (W.η.ob A).id) (dc : W.d B ≤ W.d A) : A = B := by
  obtain ⟨f,hf,e⟩ := h.lift
  have gi : (W.η.arr f).Iso := by rw [e]; exact Sheet.Ob.iso_id _
  exact strict_object_eq_of_identity_iso_R506 f hf (iso_of_generic_deg_R506 f hf h.left gi dc) h.left e
end Dot3Private
