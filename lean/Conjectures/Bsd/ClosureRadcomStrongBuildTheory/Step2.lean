import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step1

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- C03.Coh.Basic
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

@[simp] theorem rk_eta (A) : (W.η.ob A).rk = W.r A := rfl

theorem r_nonneg (A) : 0 ≤ W.r A := (W.η.ob A).rk_nonneg

theorem tor_iff : W.Tor A ↔ (W.η.ob A).full = ⊥ := Ob.rk_eq_zero

theorem tor_iff_zero : W.Tor A ↔ W.η.ob A = 0 :=
  (W.tor_iff).trans ⟨StrictZero.eq_zero _, fun h => by simp [h]⟩

@[simp] theorem tor_zero : W.Tor 0 := W.tor_iff.mpr W.η.full_ob_zero

@[simp] theorem r_zero : W.r 0 = 0 := W.tor_zero

theorem r_mono (hf : (Arr.On (f)  (A)  (B))) (m : f.Mono) : W.r A ≤ W.r B := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta] using (W.η.mono_arrT m).rk_le

theorem r_epi (hf : (Arr.On (f)  (A)  (B))) (m : f.Epi) : W.r B ≤ W.r A := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta] using (W.η.epi_arrT m).rk_le

theorem r_iso (hf : (Arr.On (f)  (A)  (B))) (m : f.Iso) : W.r A = W.r B :=
  (W.r_mono hf m.mono).antisymm (W.r_epi hf m.epi)

theorem r_shortExact (h : ShortExact f g) : W.r f.tgt = W.r f.src + W.r g.tgt := by
  simpa only [W.η.src_arr, W.η.tgt_arr, rk_eta] using (W.η.shortExact_arrT h).rk_eq

@[simp] theorem r_plus (A B) : W.r ((HasPlus.plus (A)  (B))) = W.r A + W.r B :=
  W.r_shortExact (A.shortExact_inl_snd B)

theorem r_sub (h : U ≤ A.full) : W.r (A.sub U) = len (W.η.cut U) := by
  have m := W.η.mono_arrT (A.mono_incl U)
  rw [← Ob.im_incl h, W.η.cut_imT, Arr.len_im, m.len_eq, W.η.src_arr, Ob.src_incl,
    W.rk_eta, Ob.im_incl h]

theorem r_quot (h : U ≤ A.full) :
    W.r (A.quot U) = W.r A - len (W.η.cut U) := by
  rw [eq_sub_iff_add_eq, add_comm, ← W.r_sub h]
  simpa only [Ob.src_incl, Ob.tgt_incl, Ob.tgt_proj] using (W.r_shortExact (A.shortExact U)).symm

@[simp] theorem tor_plus : W.Tor ((HasPlus.plus (A)  (B))) ↔ W.Tor A ∧ W.Tor B := by
  unfold Tor
  rw [r_plus, add_eq_zero_iff_of_nonneg (W.r_nonneg A) (W.r_nonneg B)]

theorem tor_shortExact (h : ShortExact f g) :
    W.Tor f.tgt ↔ W.Tor f.src ∧ W.Tor g.tgt := by
  unfold Tor
  rw [W.r_shortExact h, add_eq_zero_iff_of_nonneg (W.r_nonneg _) (W.r_nonneg _)]

theorem tor_sub (h : U ≤ A.full) : W.Tor (A.sub U) ↔ W.η.cut U = ⊥ := by
  rw [Tor, W.r_sub h, Cut.len_eq_zero]

namespace Tor
variable {W}

theorem r_eq (h : W.Tor A) : W.r A = 0 := h

theorem eta (h : W.Tor A) : W.η.ob A = 0 := W.tor_iff_zero.mp h

theorem of_mono (h : W.Tor B) (hf : (Arr.On (f)  (A)  (B))) (m : f.Mono) : W.Tor A :=
  le_antisymm ((W.r_mono hf m).trans_eq h.r_eq) (W.r_nonneg _)

theorem of_epi (h : W.Tor A) (hf : (Arr.On (f)  (A)  (B))) (e : f.Epi) : W.Tor B :=
  le_antisymm ((W.r_epi hf e).trans_eq h.r_eq) (W.r_nonneg _)

theorem sub (h : W.Tor A) (U) : W.Tor (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

theorem quot (h : W.Tor A) (U) : W.Tor (A.quot U) :=
  h.of_epi (A.proj_on U) (A.epi_proj U)

theorem plus (h : W.Tor A) (k : W.Tor B) : W.Tor ((HasPlus.plus (A)  (B))) :=
  W.tor_plus.mpr ⟨h,k⟩

theorem cut (h : W.Tor A) (hu : U ≤ A.full) : W.η.cut U = ⊥ :=
  (W.tor_sub hu).mp (h.sub U)

end Tor

@[simp] theorem charge_full (A) : W.charge A.full = W.d A := rfl

@[simp] theorem charge_obj (A) : W.charge.obj A = W.d A := rfl

@[simp] theorem d_zero : W.d 0 = 0 := W.charge.obj_zero

@[simp] theorem d_plus (A B) : W.d ((HasPlus.plus (A)  (B))) = W.d A + W.d B := W.charge.obj_plus ..

theorem d_iso (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso) : W.d A = W.d B := by
  rw [← hf.src, ← hf.tgt]
  exact W.charge.obj_iso i

theorem d_im (hf : f.src = A) (m : f.Mono) : W.charge f.im = W.d A := by
  rw [← hf]; exact W.charge.arr_mono m

theorem d_shortExact (h : ShortExact f g) : W.d f.tgt = W.d f.src + W.d g.tgt :=
  W.charge.shortExact h

theorem d_sub (h : U ≤ A.full) : W.d (A.sub U) = W.charge U := W.charge.obj_sub h

theorem d_quot (h : U ≤ A.full) : W.d (A.quot U) = W.d A - W.charge U := W.charge.obj_quot h

namespace Tor
variable {W}

theorem d_nonneg (h : W.Tor A) : 0 ≤ W.d A := by
  by_cases e : A.full = ⊥
  · rw [d,e,W.charge.zero]
  · exact (W.tor_pos h e).le

theorem full_eq_bot (h : W.Tor A) (k : W.d A ≤ 0) : A.full = ⊥ :=
  by_contra fun h' => (W.tor_pos h h').not_ge k

theorem eq_zero [W.Strict] (h : W.Tor A) (k : W.d A ≤ 0) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot k)

end Tor

theorem charge_pos (h : U ≤ A.full) (e : W.η.cut U = ⊥) (hU : U ≠ ⊥) : 0 < W.charge U := by
  rw [← W.d_sub h]
  apply W.tor_pos ((W.tor_sub h).mpr e)
  intro E
  apply hU
  have := Arr.map_full (A.src_incl U)
  rw [E, Arr.map_bot, Ob.im_incl h] at this
  exact this.symm

theorem charge_lt (l : U < V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U < W.charge V := by
  have u := l.le.trans h
  have ne : (A.proj U).map V ≠ ⊥ := by
    (focus (rewrite [Ne, Arr.map_eq_bot_iff, Ob.ker_proj u]; rotate_left; exact le_trans h (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (Ob.src_proj A U)) (le_refl (Ob.full A)))))
    exact l.not_ge
  have eq : W.η.cut ((A.proj U).map V) = ⊥ := by
    (focus (rewrite [W.η.cut_mapT, ← e, ← W.η.cut_mapT, Ob.map_proj_self, W.η.cut_bot]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (Ob.src_proj A U)) (le_refl (Ob.full A))); exact le_trans h (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (Ob.src_proj A U)) (le_refl (Ob.full A))); with_reducible rfl))
  have pos := W.charge_pos ((A.proj U).map_le_full V) eq ne
  rwa [W.charge.map_proj u h, Charge.gap, inf_eq_right.mpr l.le, sub_pos] at pos

theorem charge_le (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U ≤ W.charge V := by
  rcases l.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (W.charge_lt lt h e).le

theorem eq_of_charge_le (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V)
    (h' : W.charge V ≤ W.charge U) : U = V :=
  l.eq_or_lt.resolve_right fun lt => h'.not_gt (W.charge_lt lt h e)

theorem charge_strict (h : U ≤ A.full) (e : W.η.cut U = ⊥) : W.charge.Strict U := by
  intro L l R r hLR
  apply W.charge_lt hLR (le_trans r h)
  rw [le_bot_iff.mp ((W.η.cut_mono l).trans_eq e), le_bot_iff.mp ((W.η.cut_mono r).trans_eq e)]

theorem Tor.strict {W : Coh} {A} (h : W.Tor A) : W.charge.Strict A.full :=
  W.charge_strict le_rfl (h.cut le_rfl)

theorem eta_iso_of_mono (hf : (Arr.On (f)  (A)  (B))) (m : f.Mono) (h : W.r B ≤ W.r A) :
    (W.η.arr f).Iso :=
  (W.η.mono_arrT m).iso_of_le (by simpa [hf.src, hf.tgt])

theorem eta_iso_of_epi (hf : (Arr.On (f)  (A)  (B))) (m : f.Epi) (h : W.r A ≤ W.r B) :
    (W.η.arr f).Iso :=
  (W.η.epi_arrT m).iso_of_le (by simpa [hf.src, hf.tgt])

theorem d_mono (hf : (Arr.On (f)  (A)  (B))) (m : f.Mono) (e : (W.η.arr f).Epi) : W.d A ≤ W.d B := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt]
  apply W.charge_le f.im_le_full le_rfl
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]

theorem iso_of_mono (hf : (Arr.On (f)  (A)  (B))) (m : f.Mono) (e : (W.η.arr f).Epi)
    (h : W.d B ≤ W.d A) : f.Iso := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt] at h
  refine ⟨m, W.eq_of_charge_le f.im_le_full le_rfl ?_ h⟩
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]

theorem d_epi_eq (hf : (Arr.On (f)  (A)  (B))) (e : f.Epi) : W.d A = W.d B + W.charge f.ker := by
  rw [← hf.src, ← hf.tgt, ← W.charge_obj, ← W.charge.arr_add_ker f, W.charge.arr_epi e]
  rfl

theorem charge_nonneg (h : U ≤ A.full) (e : W.η.cut U = ⊥) : 0 ≤ W.charge U := by
  rw [← W.charge.zero]
  exact W.charge_le bot_le h ((W.η.cut_bot).trans e.symm)

theorem d_epi (hf : (Arr.On (f)  (A)  (B))) (e : f.Epi) (m : (W.η.arr f).Mono) : W.d B ≤ W.d A := by
  rw [W.d_epi_eq hf e, le_add_iff_nonneg_right]
  exact W.charge_nonneg f.ker_le_full ((W.η.cut_kerT f).trans m.ker)

theorem iso_of_epi (hf : (Arr.On (f)  (A)  (B))) (e : f.Epi) (m : (W.η.arr f).Mono)
    (h : W.d A ≤ W.d B) : f.Iso := by
  refine ⟨?_, e⟩
  rw [W.d_epi_eq hf e, add_le_iff_nonpos_right] at h
  exact by_contra fun ne =>
    h.not_gt (W.charge_pos f.ker_le_full ((W.η.cut_kerT f).trans m.ker) ne)

theorem bundle_of_full (h : A.full = ⊥) : W.Bundle A :=
  (W.bundle_iff _).mpr fun _ l _ => le_bot_iff.mp (l.trans_eq h)

@[simp] theorem bundle_zero : W.Bundle 0 := W.bundle_of_full (by simp)

namespace Bundle
variable {W}

theorem cut_eq_bot (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = ⊥) : U = ⊥ :=
  (W.bundle_iff _).mp h u e

theorem full_eq_bot (h : W.Bundle A) (t : W.Tor A) : A.full = ⊥ :=
  h.cut_eq_bot le_rfl (t.cut le_rfl)

theorem eq_zero [W.Strict] (h : W.Bundle A) (t : W.Tor A) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot t)

theorem r_pos' (h : W.Bundle A) (ne : A.full ≠ ⊥) : 0 < W.r A :=
  (W.r_nonneg A).lt_of_ne' fun t => ne (h.full_eq_bot t)

theorem r_pos [W.Strict] (h : W.Bundle A) (ne : A ≠ 0) : 0 < W.r A :=
  (W.r_nonneg A).lt_of_ne' fun t => ne (h.eq_zero t)

theorem map_eq_bot (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U = ⊥) : f.map U = ⊥ := by
  apply h.cut_eq_bot (by exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) ht) (le_refl (Ob.full B))))
  rw [W.η.cut_mapT u, e, Arr.map_bot]

theorem le_ker (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  rw [← Arr.map_eq_bot_iff u]
  apply h.cut_eq_bot (by exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) ht) (le_refl (Ob.full B))))
  rwa [W.η.cut_mapT u, Arr.map_eq_bot_iff (W.η.cut_le_srcT u)]

theorem of_mono (h : W.Bundle B) (hf : (Arr.On (f)  (A)  (B))) (m : f.Mono) : W.Bundle A := by
  rw [← hf.src, W.bundle_iff]
  intro U u e
  apply (m.map_inj u bot_le).mp
  rw [h.map_eq_bot hf.tgt u e, Arr.map_bot]

theorem sub (h : W.Bundle A) (U) : W.Bundle (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

theorem of_iso (h : W.Bundle A) (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso) : W.Bundle B :=
  h.of_mono (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_inv f) (And.right (Iff.mp Arr.on_iff hf)), Eq.trans (Arr.tgt_inv f) (And.left (Iff.mp Arr.on_iff hf))⟩) i.inv.mono

theorem mono (h : W.Bundle A) (s : f.src = A) (m : (W.η.arr f).Mono) : f.Mono :=
  h.cut_eq_bot (by exact le_trans (Arr.ker_le_full f) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) s) (le_refl (Ob.full A)))) ((W.η.cut_kerT f).trans m.ker)

theorem mono_iff (h : W.Bundle A) (s : f.src = A) : (W.η.arr f).Mono ↔ f.Mono :=
  ⟨h.mono s, W.η.mono_arrT⟩

theorem d_le (h : W.Bundle A) (hf : (Arr.On (f)  (A)  (B))) (i : (W.η.arr f).Iso) :
    W.d A ≤ W.d B :=
  W.d_mono hf (h.mono hf.src i.mono) i.epi

theorem iso (h : W.Bundle A) (hf : (Arr.On (f)  (A)  (B))) (i : (W.η.arr f).Iso)
    (d : W.d B ≤ W.d A) : f.Iso :=
  W.iso_of_mono hf (h.mono hf.src i.mono) i.epi d

theorem eq_zero_of_tor (h : W.Bundle B) (hf : (Arr.On (f)  (A)  (B))) (t : W.Tor A) :
    f = A.zero B := by
  rw [Arr.eq_zero_iff_im hf, ← Arr.map_full hf.src]
  exact h.map_eq_bot hf.tgt (by exact Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))) (t.cut le_rfl)

theorem ext (h : W.Bundle B) (hf : (Arr.On (f)  (A)  (B))) (hg : (Arr.On (g)  (A)  (B)))
    (e : W.η.arr f = W.η.arr g) : f = g := by
  have p := hf.par hg
  have zero : f - g = A.zero B := by
    (focus (rewrite [Arr.eq_zero_iff_im]; rotate_left; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_sub f g) (Eq.trans (And.left (Iff.mp Arr.par_iff p)) (And.left (Iff.mp Arr.on_iff hg))), Eq.trans (Arr.tgt_sub f g) (Eq.trans (And.right (Iff.mp Arr.par_iff p)) (And.right (Iff.mp Arr.on_iff hg)))⟩))
    apply h.cut_eq_bot (by exact le_trans (Arr.im_le_full (f - g)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (Eq.trans (Arr.tgt_sub f g) (Eq.trans (And.right (Iff.mp Arr.par_iff p)) (And.right (Iff.mp Arr.on_iff hg))))) (le_refl (Ob.full B))))
    rw [W.η.cut_imT, W.η.arr_subT p, e]
    change (W.η.arr g + -(W.η.arr g)).im = ⊥
    rw [Arr.add_neg_arr, Ob.im_zero]
  refine Arr.ext p.src p.tgt fun x => ?_
  rw [← sub_eq_zero, ← Arr.sub_apply p, zero]
  rfl

end Bundle

theorem bundle_iso (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso) : W.Bundle A ↔ W.Bundle B :=
  ⟨fun h => h.of_iso hf i, fun h => h.of_mono hf i.mono⟩

theorem bundle_exact (ex : Exact f g) (m : f.Mono) (l : W.Bundle f.src) (r : W.Bundle g.tgt) :
    W.Bundle f.tgt := by
  rw [W.bundle_iff]
  intro U u e
  have u' : U ≤ g.src.full := ex.mid ▸ u
  have le := (Arr.map_eq_bot_iff u').mp (r.map_eq_bot rfl u' e)
  rw [← ex.eq] at le
  have eq : f.comap U = ⊥ := by
    apply l.cut_eq_bot (by exact Arr.comap_le_full f U)
    rw [W.η.cut_comapT u, e, Arr.comap_bot, (W.η.mono_arrT m).ker]
  rw [← Arr.map_comap_of_le le, eq, Arr.map_bot]

theorem bundle_shortExact (ex : ShortExact f g) (l : W.Bundle f.src) (r : W.Bundle g.tgt) :
    W.Bundle f.tgt :=
  W.bundle_exact ex.toExact ex.mono l r

theorem bundle_of_sub_quot (h : W.Bundle (A.sub U)) (k : W.Bundle (A.quot U)) :
    W.Bundle A := by
  simpa only [Ob.tgt_incl] using W.bundle_shortExact (A.shortExact U)
    (by rwa [Ob.src_incl]) (by rwa [Ob.tgt_proj])

@[simp] theorem bundle_plus : W.Bundle ((HasPlus.plus (A)  (B))) ↔ W.Bundle A ∧ W.Bundle B := by
  constructor
  · exact fun h => ⟨h.of_mono (by exact Iff.mpr Arr.on_iff ⟨Ob.src_inl A B, Ob.tgt_inl A B⟩) (A.mono_inl B), h.of_mono (by exact Iff.mpr Arr.on_iff ⟨Ob.src_inr A B, Ob.tgt_inr A B⟩) (A.mono_inr B)⟩
  · exact fun h => W.bundle_shortExact (A.shortExact_inl_snd B) h.1 h.2

theorem Bundle.plus {W : Coh} {A B} (h : W.Bundle A) (k : W.Bundle B) :
    W.Bundle ((HasPlus.plus (A)  (B))) :=
  W.bundle_plus.mpr ⟨h,k⟩


end Conjectures.Bsd.SeedC03.Coh
end
-- C03.Coh.Integral
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob

variable (W : Coh)
variable {A B C D : W.C.Ob} {f g : W.G.Arr} {i : W.C.Arr}

structure Isom (A B : W.C.Ob) (f : W.G.Arr) : Prop extends W.Integral A B f where
  iso_lift : (W.lift A B f).Iso

theorem integral (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i)  (A)  (B))) (e : W.η.arr i = f) : W.Integral A B f := by
  subst f
  exact ⟨ha, hb, by exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (η W) i) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp on_iff hi))), Eq.trans (Map.tgt_arr (η W) i) (congrArg (fun x => (η W).5 x) (And.right (Iff.mp on_iff hi)))⟩, i, hi, rfl⟩

theorem integral_eta (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i)  (A)  (B))) : W.Integral A B (W.η.arr i) := W.integral ha hb hi rfl

theorem lift_on (A B f) : (Arr.On (W.lift A B f)  (A)  (B)) := by
  unfold lift
  split
  · rename_i h; exact h.lift.choose_spec.1
  exact Iff.mpr on_iff ⟨src_zero A B, tgt_zero A B⟩

@[simp] theorem src_lift (A B f) : (W.lift A B f).src = A := (lift_on ..).src
@[simp] theorem tgt_lift (A B f) : (W.lift A B f).tgt = B := (lift_on ..).tgt

variable {W} in
theorem Integral.eta_lift (h : W.Integral A B f) :
    W.η.arr (W.lift A B f) = f := by
  rw [Coh.lift, dite_eq_left h]
  exact h.lift.choose_spec.2

theorem lift_eq (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i)  (A)  (B))) (e : W.η.arr i = f) : W.lift A B f = i :=
  hb.ext (lift_on ..) hi ((W.integral ha hb hi e).eta_lift.trans e.symm)

theorem lift_eta (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i)  (A)  (B))) : W.lift A B (W.η.arr i) = i := W.lift_eq ha hb hi rfl

theorem integral_id (ha : W.Bundle A) : W.Integral A A (W.η.ob A).id :=
  W.integral ha ha (by exact Iff.mpr on_iff ⟨src_id A, tgt_id A⟩) (W.η.arr_idT A)

theorem lift_id (ha : W.Bundle A) : W.lift A A (W.η.ob A).id = A.id :=
  W.lift_eq ha ha (by exact Iff.mpr on_iff ⟨src_id A, tgt_id A⟩) (W.η.arr_idT A)

theorem integral_zero (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral A B ((W.η.ob A).zero (W.η.ob B)) :=
  W.integral ha hb (by exact Iff.mpr on_iff ⟨src_zero A B, tgt_zero A B⟩) (W.η.arr_zeroT ..)

theorem lift_zero (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift A B ((W.η.ob A).zero (W.η.ob B)) = A.zero B :=
  W.lift_eq ha hb (by exact Iff.mpr on_iff ⟨src_zero A B, tgt_zero A B⟩) (W.η.arr_zeroT ..)

theorem integral_and_lift (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i)  (A)  (B))) (e : W.η.arr i = f) :
    W.Integral A B f ∧ W.lift A B f = i :=
  ⟨W.integral ha hb hi e, W.lift_eq ha hb hi e⟩

namespace Integral
variable {W}

private theorem comp_both (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C ((Arr.comp (f)  (g))) ∧
      W.lift A C ((Arr.comp (f)  (g))) = (Arr.comp ((W.lift B C f))  ((W.lift A B g))) := by
  apply W.integral_and_lift k.left h.right (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Coh.lift W B C f) (Coh.lift W A B g)) (src_lift W A B g), Eq.trans (tgt_comp (Coh.lift W B C f) (Coh.lift W A B g)) (tgt_lift W B C f)⟩)
  (focus (rewrite [W.η.arr_compT, h.eta_lift, k.eta_lift]; rotate_left; exact Eq.trans (tgt_lift W A B g) (Eq.symm (src_lift W B C f)); with_reducible rfl))

theorem comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C ((Arr.comp (f)  (g))) :=
  (comp_both h k).1

theorem lift_comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.lift A C ((Arr.comp (f)  (g))) = (Arr.comp ((W.lift B C f))  ((W.lift A B g))) :=
  (comp_both h k).2

private theorem add_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) ∧
      W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right (by exact Iff.mpr on_iff ⟨Eq.trans (src_add (Coh.lift W A B f) (Coh.lift W A B g)) (src_lift W A B f), Eq.trans (tgt_add (Coh.lift W A B f) (Coh.lift W A B g)) (tgt_lift W A B f)⟩)
  (focus (rewrite [W.η.arr_addT, h.eta_lift, k.eta_lift]; rotate_left; exact Iff.mpr par_iff ⟨Eq.trans (src_lift W A B f) (Eq.symm (src_lift W A B g)), Eq.trans (tgt_lift W A B f) (Eq.symm (tgt_lift W A B g))⟩; with_reducible rfl))

theorem add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) :=
  (add_both h k).1

theorem lift_add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) :=
  (add_both h k).2

private theorem neg_both (h : W.Integral A B f) :
    W.Integral A B (-f) ∧
      W.lift A B (-f) = -(W.lift A B f) := by
  apply W.integral_and_lift h.left h.right (by exact Iff.mpr on_iff ⟨Eq.trans (src_neg (Coh.lift W A B f)) (src_lift W A B f), Eq.trans (tgt_neg (Coh.lift W A B f)) (tgt_lift W A B f)⟩)
  (focus (rewrite [W.η.arr_negT, h.eta_lift]; with_reducible rfl))

theorem neg (h : W.Integral A B f) :
    W.Integral A B (-f) :=
  (neg_both h).1

theorem lift_neg (h : W.Integral A B f) :
    W.lift A B (-f) = -(W.lift A B f) :=
  (neg_both h).2

private theorem sub_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) ∧
      W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right (by exact Iff.mpr on_iff ⟨Eq.trans (src_sub (Coh.lift W A B f) (Coh.lift W A B g)) (src_lift W A B f), Eq.trans (tgt_sub (Coh.lift W A B f) (Coh.lift W A B g)) (tgt_lift W A B f)⟩)
  (focus (rewrite [W.η.arr_subT, h.eta_lift, k.eta_lift]; rotate_left; exact Iff.mpr par_iff ⟨Eq.trans (src_lift W A B f) (Eq.symm (src_lift W A B g)), Eq.trans (tgt_lift W A B f) (Eq.symm (tgt_lift W A B g))⟩; with_reducible rfl))

theorem sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) :=
  (sub_both h k).1

theorem lift_sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) :=
  (sub_both h k).2

theorem mono_lift (h : W.Integral A B f) :
    (W.lift A B f).Mono ↔ f.Mono :=
  (h.left.mono_iff (W.src_lift A B f)).symm.trans (by rw [h.eta_lift])

theorem d_le (h : W.Integral A B f) (i : f.Iso) : W.d A ≤ W.d B :=
  h.left.d_le (W.lift_on A B f) (by rwa [h.eta_lift])

theorem isom (h : W.Integral A B f) (i : f.Iso) (e : W.d B ≤ W.d A) :
    W.Isom A B f :=
  ⟨h, h.left.iso (W.lift_on A B f) (by rwa [h.eta_lift]) e⟩

end Integral

theorem isom (ha : W.Bundle A)
    (hi : (Arr.On (i)  (A)  (B))) (iso : i.Iso) (e : W.η.arr i = f) :
    W.Isom A B f := by
  obtain ⟨h, eq⟩ := W.integral_and_lift ha (ha.of_iso hi iso) hi e
  exact ⟨h, by rwa [eq]⟩

theorem isom_eta (ha : W.Bundle A)
    (hi : (Arr.On (i)  (A)  (B))) (iso : i.Iso) :
    W.Isom A B (W.η.arr i) := W.isom ha hi iso rfl

theorem isom_id (ha : W.Bundle A) : W.Isom A A (W.η.ob A).id :=
  W.isom ha (by exact Iff.mpr on_iff ⟨src_id A, tgt_id A⟩) (iso_id A) (W.η.arr_idT _)

namespace Isom
variable {W}

theorem iso (h : W.Isom A B f) : f.Iso :=
  h.eta_lift ▸ W.η.iso_arrT h.iso_lift

theorem d (h : W.Isom A B f) : W.d A = W.d B :=
  W.d_iso (by exact Iff.mpr on_iff ⟨src_lift W A B f, tgt_lift W A B f⟩) h.iso_lift

theorem r (h : W.Isom A B f) : W.r A = W.r B :=
  W.r_iso (by exact Iff.mpr on_iff ⟨src_lift W A B f, tgt_lift W A B f⟩) h.iso_lift

theorem comp (h : W.Isom B C g) (k : W.Isom A B f) :
    W.Isom A C ((Arr.comp (g)  (f))) := by
  refine ⟨h.toIntegral.comp k.toIntegral, ?_⟩
  rw [h.lift_comp k.toIntegral]
  exact h.iso_lift.comp k.iso_lift (by exact Eq.trans (tgt_lift W A B f) (Eq.symm (src_lift W B C g)))

theorem inv (h : W.Isom A B f) : W.Isom B A f.inv := by
  apply W.isom h.right (by exact Iff.mpr on_iff ⟨Eq.trans (src_inv (lift W A B f)) (tgt_lift W A B f), Eq.trans (tgt_inv (lift W A B f)) (src_lift W A B f)⟩) h.iso_lift.inv
  rw [W.η.arr_invT h.iso_lift, h.eta_lift]

theorem lift_inv (h : W.Isom A B f) :
    W.lift B A f.inv = (W.lift A B f).inv := by
  apply W.lift_eq h.right h.left (by exact Iff.mpr on_iff ⟨Eq.trans (src_inv (lift W A B f)) (tgt_lift W A B f), Eq.trans (tgt_inv (lift W A B f)) (src_lift W A B f)⟩)
  rw [W.η.arr_invT h.iso_lift, h.eta_lift]

variable [W.Strict]

theorem eq (h : W.Isom A B (W.η.ob A).id) : A = B := by
  have eq := Strict.compare h.iso_lift
    (by rw [h.eta_lift, src_lift])
    (fun n => (n (by rw [src_lift]; exact h.left)).elim)
  simpa only [tgt_id, src_lift, tgt_lift] using congrArg Arr.tgt eq.symm

theorem tgt_unique (h : W.Isom A B f) (k : W.Isom A C f) : B = C := by
  have p := k.comp h.inv
  rw [h.iso.comp_inv, h.on.tgt] at p
  exact p.eq

theorem src_unique (h : W.Isom A C f) (k : W.Isom B C f) : A = B :=
  h.inv.tgt_unique k.inv

end Isom

section
variable [W.Strict]

theorem transport_isom (ha : W.Bundle A)
    (hf : f.src = W.η.ob A) (i : f.Iso) :
    W.Isom A (W.transport A f) f := by
  have ex : ∃ B, ∃ g, ((Arr.On (g)  (A)  (B))) ∧ g.Iso ∧ W.η.arr g = f := by
    obtain ⟨g,s,m,e,-⟩ := Strict.rename (epi_id A) ha i hf
    exact ⟨_, g, ⟨s,rfl⟩, m, e⟩
  obtain ⟨g,h,m,e⟩ := Classical.epsilon_spec ex
  exact W.isom ha h m e

variable {W} in
theorem Isom.transport_eq (h : W.Isom A B f) : W.transport A f = B :=
  (W.transport_isom h.left h.on.src h.iso).tgt_unique h

theorem transport_id (ha : W.Bundle A) :
    W.transport A (W.η.ob A).id = A :=
  (W.isom_id ha).transport_eq

theorem transport_comp (ha : W.Bundle A)
    (hf : f.src = W.η.ob A) (mid : f.tgt = g.src) (i : f.Iso) (j : g.Iso) :
    W.transport A ((Arr.comp (g)  (f))) = W.transport (W.transport A f) g := by
  have h := W.transport_isom ha hf i
  exact ((W.transport_isom h.right (mid.symm.trans h.on.tgt) j).comp h).transport_eq

end

theorem incl_bundle_on (A B) : (Arr.On (W.incl A B)  (A)  (B)) := lift_on ..

@[simp] theorem src_incl_bundle (A B) : (W.incl A B).src = A := (incl_bundle_on ..).src
@[simp] theorem tgt_incl_bundle (A B) : (W.incl A B).tgt = B := (incl_bundle_on ..).tgt

theorem below (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i)  (A)  (B))) (e : W.η.arr i = (W.η.ob A).id) : W.Below A B :=
  ⟨W.integral ha hb hi e⟩

theorem incl_eq (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Arr.On (i)  (A)  (B))) (e : W.η.arr i = (W.η.ob A).id) : W.incl A B = i :=
  W.lift_eq ha hb hi e

theorem incl_self (ha : W.Bundle A) : W.incl A A = A.id := W.lift_id ha

variable {W}

theorem Bundle.below (ha : W.Bundle A) : W.Below A A := ⟨W.integral_id ha⟩

@[simp] theorem below_self : W.Below A A ↔ W.Bundle A :=
  ⟨fun h => h.left, Bundle.below⟩

namespace Below

theorem eta (h : W.Below A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem r (h : W.Below A B) : W.r A = W.r B :=
  congrArg Ob.rk h.eta

theorem eta_incl (h : W.Below A B) :
    W.η.arr (W.incl A B) = (W.η.ob A).id :=
  h.eta_lift

theorem mono_incl (h : W.Below A B) : (W.incl A B).Mono :=
  h.mono_lift.mpr (mono_id _)

theorem d_le (h : W.Below A B) : W.d A ≤ W.d B :=
  h.toIntegral.d_le (iso_id _)

theorem eq_of_d [W.Strict] (h : W.Below A B) (d : W.d B ≤ W.d A) : A = B :=
  (h.isom (iso_id _) d).eq

theorem antisymm [W.Strict] (h : W.Below A B) (k : W.Below B A) : A = B :=
  h.eq_of_d k.d_le

theorem trans (h : W.Below A B) (k : W.Below B C) : W.Below A C := by
  have p := k.toIntegral.comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact ⟨p⟩

instance : Trans W.Below W.Below W.Below := ⟨trans⟩

theorem incl_incl (k : W.Below B C) (h : W.Below A B) :
    (Arr.comp (W.incl B C)  (W.incl A B)) = W.incl A C := by
  have p := k.lift_comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact p.symm

end Below

namespace Integral

theorem shrink (h : W.Integral B C f) (k : W.Below A B) :
    W.Integral A C f := by
  have p := h.comp k.toIntegral
  rwa [k.eta, comp_id h.on.src] at p

theorem grow (h : W.Integral A B f) (k : W.Below B C) :
    W.Integral A C f := by
  have p := k.toIntegral.comp h
  rwa [id_comp h.on.tgt] at p

theorem mono (h : W.Integral B C f) (k : W.Below A B) (l : W.Below C D) :
    W.Integral A D f :=
  (h.shrink k).grow l

theorem lift_incl (h : W.Integral B C f) (k : W.Below A B) :
    (Arr.comp (W.lift B C f)  (W.incl A B)) = W.lift A C f := by
  apply Eq.symm
  apply W.lift_eq k.left h.right (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Coh.lift W B C f) (incl W A B)) (src_incl_bundle W A B), Eq.trans (tgt_comp (Coh.lift W B C f) (incl W A B)) (tgt_lift W B C f)⟩)
  (focus (rewrite [W.η.arr_compT, h.eta_lift, k.eta_incl, k.eta, comp_id h.on.src]; rotate_left; exact Eq.trans (tgt_incl_bundle W A B) (Eq.symm (src_lift W B C f)); with_reducible rfl))

theorem incl_lift (h : W.Integral A B f) (k : W.Below B C) :
    (Arr.comp (W.incl B C)  (W.lift A B f)) = W.lift A C f := by
  have p := k.lift_comp h
  rw [id_comp h.on.tgt] at p
  exact p.symm

end Integral

theorem Isom.below (h : W.Isom A B f) (k : W.Integral A C f) :
    W.Below B C := by
  have p := k.comp h.inv.toIntegral
  rw [h.iso.comp_inv, h.on.tgt] at p
  exact ⟨p⟩

theorem Integral.below (h : W.Integral A C f) (k : W.Isom B C f) :
    W.Below A B := by
  have p := k.inv.toIntegral.comp h
  rw [k.iso.inv_comp, h.on.src] at p
  exact ⟨p⟩

theorem Isom.below_iff (h : W.Isom A B f) :
    W.Below B C ↔ W.Integral A C f :=
  ⟨h.toIntegral.grow, h.below⟩

theorem Isom.below_iff_left (h : W.Isom B C f) :
    W.Below A B ↔ W.Integral A C f :=
  ⟨h.toIntegral.shrink, fun k => k.below h⟩

theorem Isom.below_congr (h : W.Isom A B f) (k : W.Isom C D f) :
    W.Below A C ↔ W.Below B D :=
  k.below_iff_left.trans h.below_iff.symm

end Conjectures.Bsd.SeedC03.Coh
end
-- Cat.Maps.Sub
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr

variable {C D E : Sheet} (F : C.Map D)
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

theorem dom_mono [F.ClosedSub] (m : f.Mono) (d : F.Dom f.tgt) :
    F.Dom f.src := ClosedSub.sub_closed m d
theorem dom_epi [F.ClosedQuot] (e : f.Epi) (d : F.Dom f.src) :
    F.Dom f.tgt := ClosedQuot.quot_closed e d

theorem dom_sub [C.Reg] [F.ClosedSub] (d : F.Dom X) (U) :
    F.Dom (X.sub U) := F.dom_mono (mono_incl X U) (by (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d)))
theorem dom_quot [C.Coker] [F.ClosedQuot] (d : F.Dom X) (U) :
    F.Dom (X.quot U) := F.dom_epi (epi_proj X U) (by (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_proj X U)) d)))
theorem dom_cell [C.Ab] [F.ClosedSub] [F.ClosedQuot] (d : F.Dom X) (L H) :
    F.Dom (X.cell L H) := by unfold cell; (focus (rename_i auxH2 auxH1 auxH0; exact dom_quot F (dom_sub F d H) (comap (Ob.incl X H) L)))

instance (priority := 100) [F.Total] : F.ClosedSub where
  sub_closed _ _ := F.dom_all _
instance (priority := 100) [F.Total] : F.ClosedQuot where
  quot_closed _ _ := F.dom_all _

instance [F.ClosedSub] : F.incl.ClosedSub where
  sub_closed := F.dom_mono
instance [F.ClosedQuot] : F.incl.ClosedQuot where
  quot_closed := F.dom_epi

instance (G : D.Map E) [F.MidExact] [F.ClosedSub] [G.ClosedSub] :
    (G.comp F).ClosedSub where
  sub_closed m d := by
    have h := F.dom_mono m d.1
    refine ⟨h, ?_⟩
    simpa only [src_arr] using G.dom_mono (F.mono_arr m h d.1) (by (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_arr F auxH0)) (And.right (Iff.mp (comp_dom G F (tgt auxH0)) d)))))

instance (G : D.Map E) [F.MidExact] [F.ClosedQuot] [G.ClosedQuot] :
    (G.comp F).ClosedQuot where
  quot_closed e d := by
    have h := F.dom_epi e d.1
    refine ⟨h, ?_⟩
    simpa only [tgt_arr] using G.dom_epi (F.epi_arr e d.1 h) (by (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (src_arr F auxH0)) (And.right (Iff.mp (comp_dom G F (src auxH0)) d)))))

theorem arr_into [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im)
    (d : F.Dom f.src) (e : F.Dom i.src) (k : F.Dom i.tgt) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) := by
  symm
  apply into_eq (by (focus (rename_i auxH0; exact mono_arr F m e k))) (by exact Eq.trans (Eq.trans (tgt_arr F (into f i)) (congrArg (fun x => F.5 x) (tgt_into f i))) (Eq.symm (src_arr F i)))
  (focus (rewrite [← arr_comp, comp_into]; rotate_left; exact m; exact t; exact h; exact tgt_into f i; exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f i)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_into f i)) e; exact k; with_reducible rfl))

theorem arr_outOf [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker)
    (d : F.Dom i.src) (e : F.Dom i.tgt) (k : F.Dom f.tgt) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) := by
  symm
  apply outOf_eq (by (focus (rename_i auxH0; exact epi_arr F m d e))) (by exact Eq.trans (tgt_arr F i) (Eq.symm (Eq.trans (src_arr F (outOf f i)) (congrArg (fun x => F.5 x) (src_outOf f i)))))
  (focus (rewrite [← arr_comp, outOf_comp]; rotate_left; exact m; exact s; exact h; exact Eq.symm (src_outOf f i); exact d; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_outOf f i)) k; with_reducible rfl))

namespace Link
variable {F}

theorem arr_into [F.MidExact] (l m n : F.Link) (hf : (Arr.On (f)  (l.src)  (n.src)))
    (hi : (Arr.On (i)  (m.src)  (n.src))) (a : i.Mono) (h : f.im ≤ i.im) :
    l.arr m (f.into i) = (l.arr n f).into (m.arr n i) := by
  symm
  apply into_eq (by (focus (rename_i auxH0; exact mono_arr m n (Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hi), And.right (Iff.mp on_iff hi)⟩) a))) (by exact Eq.trans (tgt_arr l m (into f i)) (Eq.symm (src_arr m n i)))
  (focus (rewrite [← arr_comp, comp_into]; rotate_left; exact a; exact Eq.trans (And.right (Iff.mp on_iff hf)) (Eq.symm (And.right (Iff.mp on_iff hi))); exact h; exact Iff.mpr on_iff ⟨Eq.trans (src_into f i) (And.left (Iff.mp on_iff hf)), Eq.trans (tgt_into f i) (And.left (Iff.mp on_iff hi))⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hi), And.right (Iff.mp on_iff hi)⟩; with_reducible rfl))

theorem arr_outOf [F.MidExact] (l m n : F.Link) (hf : (Arr.On (f)  (n.src)  (m.src)))
    (hi : (Arr.On (i)  (n.src)  (l.src))) (a : i.Epi) (h : i.ker ≤ f.ker) :
    l.arr m (f.outOf i) = (n.arr m f).outOf (n.arr l i) := by
  symm
  apply outOf_eq (by (focus (rename_i auxH0; exact epi_arr n l (Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hi), And.right (Iff.mp on_iff hi)⟩) a))) (by exact Eq.trans (tgt_arr n l i) (Eq.symm (src_arr l m (outOf f i))))
  (focus (rewrite [← arr_comp, outOf_comp]; rotate_left; exact a; exact Eq.trans (And.left (Iff.mp on_iff hf)) (Eq.symm (And.left (Iff.mp on_iff hi))); exact h; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hi), And.right (Iff.mp on_iff hi)⟩; exact Iff.mpr on_iff ⟨Eq.trans (src_outOf f i) (And.right (Iff.mp on_iff hi)), Eq.trans (tgt_outOf f i) (And.right (Iff.mp on_iff hf))⟩; with_reducible rfl))

variable {j : D.Arr}

theorem exists_link_mono_of (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : (F.arr i).Mono) (b : j.Mono) (h : l.iso.map (F.arr i).im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  rw [← im_comp] at h
  refine ⟨⟨i.src, j.src, d, _, ?_, iso_into (by exact Mono.comp (Iso.mono (isIso l)) a (Eq.trans (Eq.trans (Map.tgt_arr F i) (congrArg (fun x => F.5 x) t)) (Eq.symm (src_iso l)))) b (by exact Eq.trans (Eq.trans (tgt_comp (iso l) (Map.arr F i)) (tgt_iso l)) (Eq.symm t')) h⟩, rfl, rfl, ?_⟩
  · exact Iff.mpr on_iff ⟨Eq.trans (src_into (Arr.comp (iso l) (Map.arr F i)) j) (Eq.trans (src_comp (iso l) (Map.arr F i)) (Map.src_arr F i)), tgt_into (Arr.comp (iso l) (Map.arr F i)) j⟩
  · exact arr_eq _ _ rfl rfl (comp_into b (by exact Eq.trans (Eq.trans (tgt_comp (iso l) (Map.arr F i)) (tgt_iso l)) (Eq.symm t')) h.le)

theorem exists_link_epi_of (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : (F.arr i).Epi) (b : j.Epi) (h : l.iso.map (F.arr i).ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  have h' : ((Arr.comp (j)  (l.iso))).ker = (F.arr i).ker := by
    (focus (rewrite [ker_comp, ← h, Mono.comap_map]; rotate_left; exact Iso.mono (isIso l); exact le_trans (ker_le_full (Map.arr F i)) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (Arr.src (iso l))) (Eq.trans (Map.src_arr F i) (congrArg (fun x => F.5 x) s))) (congrArg (fun x => full (F.5 (src l)) ≤ full x) (src_iso l))) (le_refl (full (F.5 (src l))))); exact Eq.trans (tgt_iso l) (Eq.symm s'); with_reducible rfl))
  refine ⟨⟨i.tgt, j.tgt, d, _, ?_, iso_outOf (by exact Epi.comp b (Iso.epi (isIso l)) (Eq.trans (tgt_iso l) (Eq.symm s'))) a (by exact Eq.trans (Eq.trans (src_comp j (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F i) (congrArg (fun x => F.5 x) s)))) h'⟩, rfl, rfl, ?_⟩
  · exact Iff.mpr on_iff ⟨Eq.trans (src_outOf (Arr.comp j (iso l)) (Map.arr F i)) (Map.tgt_arr F i), Eq.trans (tgt_outOf (Arr.comp j (iso l)) (Map.arr F i)) (tgt_comp j (iso l))⟩
  · exact arr_eq _ _ s s' (outOf_comp a (by exact Eq.trans (Eq.trans (src_comp j (iso l)) (src_iso l)) (Eq.symm (Eq.trans (Map.src_arr F i) (congrArg (fun x => F.5 x) s)))) h'.ge).symm

variable [F.PP]

theorem exists_link_mono (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : i.Mono) (b : j.Mono) (h : l.cut i.im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  (focus (rewrite [cut_eq, F.cut_im] at h; rotate_left; exact d; exact Eq.mpr (congrArg (fun x => F.1 x) t) (dom l); exact le_trans (im_le_full i) (Eq.mpr (congrArg (fun x => full x ≤ full (src l)) t) (le_refl (full (src l))))))
  exact l.exists_link_mono_of t t' (by (focus (rename_i auxH0; exact Map.mono_arr F a d (Eq.mpr (congrArg (fun x => F.1 x) t) (dom l))))) b h d

theorem exists_link_epi (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : i.Epi) (b : j.Epi) (h : l.cut i.ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  (focus (rewrite [cut_eq, F.cut_ker] at h; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) s) (dom l); exact d; exact le_trans (ker_le_full i) (Eq.mpr (congrArg (fun x => full x ≤ full (src l)) s) (le_refl (full (src l))))))
  exact l.exists_link_epi_of s s' (by (focus (rename_i auxH0; exact Map.epi_arr F a (Eq.mpr (congrArg (fun x => F.1 x) s) (dom l)) d))) b h d

section
variable [C.Reg] [D.Reg]

def sub (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.sub U ∧ m.tgt = l.tgt.sub (l.cut U) ∧
    m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)

private theorem sub_spec (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U ∧ (l.sub U).tgt = l.tgt.sub (l.cut U) ∧
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := by
  unfold sub
  have h := l.exists_link_mono (i := l.src.incl U) (j := l.tgt.incl (l.cut U))
    (by (focus (rename_i auxH1 _; exact tgt_incl (src l) U))) (by (focus (rename_i auxH2 _ auxH0; exact tgt_incl (tgt l) (cut l U)))) (by (focus (rename_i auxH1 _; exact mono_incl (src l) U))) (by (focus (rename_i auxH2 _ auxH0; exact mono_incl (tgt l) (cut l U))))
    (by (focus (rewrite [im_incl_inf, cut_inf_src, im_incl]; rotate_left; (focus (rename_i auxH2 _ _; exact cut_le_full l U)); with_reducible rfl))) (by (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (src l) U)) d)))
  rw [src_incl, src_incl] at h
  exact Classical.epsilon_spec h

@[simp] theorem src_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U := (l.sub_spec d).1
@[simp] theorem tgt_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).tgt = l.tgt.sub (l.cut U) := (l.sub_spec d).2.1

theorem arr_incl (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := (l.sub_spec d).2.2

theorem arr_incl_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.sub U)) :
    (l.sub U).arr l (X.incl U) = l.tgt.incl (l.cut U) := by
  subst X
  exact l.arr_incl d

theorem eq_sub {l m : F.Link} (h : m.src = l.src.sub U)
    (e : m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)) : m = (l.sub U) := by
  have d := h ▸ m.dom
  exact ext_mono (by (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans h (Eq.symm (src_sub l d))))) (e.trans (l.arr_incl d).symm) (by (focus (rewrite [arr_incl]; rotate_left; exact d)); (focus (rename_i auxH2 _ auxH0; exact mono_incl (tgt l) (cut l U))))

@[simp] theorem sub_inf (l : F.Link) (U : C.Cut) :
    l.sub (U ⊓ l.src.full) = l.sub U := by
  unfold sub
  rw [Ob.sub_inf, incl_inf, cut_inf_src]

end

section
variable [C.Coker] [D.Coker]

def quot (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.quot U ∧ m.tgt = l.tgt.quot (l.cut U) ∧
    l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)

private theorem quot_spec (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U ∧ (l.quot U).tgt = l.tgt.quot (l.cut U) ∧
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := by
  unfold quot
  have h := l.exists_link_epi (i := l.src.proj U) (j := l.tgt.proj (l.cut U))
    (by (focus (rename_i auxH1 _; exact src_proj (src l) U))) (by (focus (rename_i auxH2 _ auxH0; exact src_proj (tgt l) (cut l U)))) (by (focus (rename_i auxH1 _; exact epi_proj (src l) U))) (by (focus (rename_i auxH2 _ auxH0; exact epi_proj (tgt l) (cut l U))))
    (by (focus (rewrite [ker_proj_inf, cut_inf_src, ker_proj]; rotate_left; (focus (rename_i auxH2 _ _; exact cut_le_full l U)); with_reducible rfl))) (by (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_proj (src l) U)) d)))
  rw [tgt_proj, tgt_proj] at h
  exact Classical.epsilon_spec h

@[simp] theorem src_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U := (l.quot_spec d).1
@[simp] theorem tgt_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).tgt = l.tgt.quot (l.cut U) := (l.quot_spec d).2.1

theorem arr_proj (l : F.Link) (d : F.Dom (l.src.quot U)) :
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := (l.quot_spec d).2.2

theorem arr_proj_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.quot U)) :
    l.arr (l.quot U) (X.proj U) = l.tgt.proj (l.cut U) := by
  subst X
  exact l.arr_proj d

theorem eq_quot {l m : F.Link} (h : m.src = l.src.quot U)
    (e : l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)) : m = (l.quot U) := by
  have d := h ▸ m.dom
  exact ext_epi (by (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans h (Eq.symm (src_quot l d))))) (by (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (tgt_proj (src l) U) (Eq.symm (src_quot l d))))) (e.trans (l.arr_proj d).symm) (by (focus (rewrite [arr_proj]; rotate_left; exact d)); (focus (rename_i auxH2 _ auxH0; exact epi_proj (tgt l) (cut l U))))

@[simp] theorem quot_inf (l : F.Link) (U : C.Cut) :
    l.quot (U ⊓ l.src.full) = l.quot U := by
  unfold quot
  rw [Ob.quot_inf, proj_inf, cut_inf_src]

end

theorem arr_subMap [C.Reg] [D.Reg] (l m : F.Link)
    (t : (Arr.On (f)  (l.src)  (m.src))) (h : f.map U ≤ V)
    (d : F.Dom (l.src.sub U)) (e : F.Dom (m.src.sub V)) :
    (l.sub U).arr (m.sub V) (f.subMap U V) = (l.arr m f).subMap (l.cut U) (m.cut V) := by
  symm
  apply subMap_eq (by (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (tgt_arr (sub l U) (sub m V) (subMap f U V)) (tgt_sub m e)) (Eq.symm (congrArg (fun x => Ob.sub x (cut m V)) (tgt_arr l m f))))))
  (focus (rewrite [tgt_arr, src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, t.incl_subMap]; rotate_left; exact h; (focus (rename_i auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (src l) U) (Eq.symm (src_sub l d)), tgt_incl (src l) U⟩)); exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff t), And.right (Iff.mp on_iff t)⟩; (focus (rename_i auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_subMap f U V) (congrArg (fun x => Ob.sub x U) (And.left (Iff.mp on_iff t)))) (Eq.symm (src_sub l d)), Eq.trans (Eq.trans (tgt_subMap f U V) (congrArg (fun x => Ob.sub x V) (And.right (Iff.mp on_iff t)))) (Eq.symm (src_sub m e))⟩)); (focus (rename_i auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (src m) V) (Eq.symm (src_sub m e)), tgt_incl (src m) V⟩)); exact d; exact e; with_reducible rfl))

theorem arr_quotMap [C.Coker] [D.Coker] (l m : F.Link)
    (t : (Arr.On (f)  (l.src)  (m.src))) (h : f.map U ≤ V)
    (d : F.Dom (l.src.quot U)) (e : F.Dom (m.src.quot V)) :
    (l.quot U).arr (m.quot V) (f.quotMap U V) = (l.arr m f).quotMap (l.cut U) (m.cut V) := by
  symm
  apply quotMap_eq (by (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (src_arr (quot l U) (quot m V) (quotMap f U V)) (tgt_quot l d)) (Eq.symm (congrArg (fun x => Ob.quot x (cut l U)) (src_arr l m f))))))
  (focus (rewrite [src_arr, tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, t.quotMap_proj]; rotate_left; exact h; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff t), And.right (Iff.mp on_iff t)⟩; (focus (rename_i auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨src_proj (src m) V, Eq.trans (tgt_proj (src m) V) (Eq.symm (src_quot m e))⟩)); (focus (rename_i auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨src_proj (src l) U, Eq.trans (tgt_proj (src l) U) (Eq.symm (src_quot l d))⟩)); (focus (rename_i auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_quotMap f U V) (congrArg (fun x => Ob.quot x U) (And.left (Iff.mp on_iff t)))) (Eq.symm (src_quot l d)), Eq.trans (Eq.trans (tgt_quotMap f U V) (congrArg (fun x => Ob.quot x V) (And.right (Iff.mp on_iff t)))) (Eq.symm (src_quot m e))⟩)); exact e; exact d; with_reducible rfl))

theorem cmp_sub [C.Reg] [D.Reg] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.sub U)) :
    (l.sub U).cmp (m.sub U) = (l.cmp m).subMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.sub U) := h ▸ d
  (focus (rewrite [← arr_id_cmp (X := l.src.sub U), ← subMap_id,
    arr_subMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]; rotate_left; exact Eq.refl (src l); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (src l)) h) (Eq.symm h), Eq.trans (tgt_id (src l)) h⟩; (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (congrArg (fun x => Ob.sub x U) h) (Eq.symm (Eq.trans (src_sub l d) (congrArg (fun x => Ob.sub x U) h))))); with_reducible rfl))

theorem cmp_quot [C.Coker] [D.Coker] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.quot U)) :
    (l.quot U).cmp (m.quot U) = (l.cmp m).quotMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.quot U) := h ▸ d
  (focus (rewrite [← arr_id_cmp (X := l.src.quot U), ← quotMap_id,
    arr_quotMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]; rotate_left; exact Eq.refl (src l); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (src l)) h) (Eq.symm h), Eq.trans (tgt_id (src l)) h⟩; (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (congrArg (fun x => Ob.quot x U) h) (Eq.symm (Eq.trans (src_quot l d) (congrArg (fun x => Ob.quot x U) h))))); with_reducible rfl))

section
variable [C.Ab] [D.Ab] {L H : C.Cut}

def cell (l : F.Link) (L H : C.Cut) : F.Link :=
  (l.sub H).quot ((l.src.incl H).comap L)

@[simp] theorem src_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).src = l.src.cell L H := by
  unfold Ob.cell at *
  (focus (rewrite [cell, src_quot, src_sub]; rotate_left; exact d; (focus (rename_i auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => F.1 (Ob.quot x (comap (Ob.incl (src l) H) L))) (src_sub l d)) e)); with_reducible rfl))

@[simp] theorem tgt_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).tgt = l.tgt.cell (l.cut L) (l.cut H) := by
  unfold Ob.cell at *
  (focus (rewrite [cell, tgt_quot, tgt_sub, cut_comap _ l, arr_incl]; rotate_left; exact d; (focus (rename_i auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (src l) H) (Eq.symm (src_sub l d)), tgt_incl (src l) H⟩)); exact d; (focus (rename_i auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => F.1 (Ob.quot x (comap (Ob.incl (src l) H) L))) (src_sub l d)) e)); with_reducible rfl))

theorem arr_cls (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.sub H).arr (l.cell L H) (l.src.cls L H) = l.tgt.cls (l.cut L) (l.cut H) := by
  unfold Ob.cell at e
  (focus (rewrite [cell, cls, arr_proj_of, tgt_sub, cut_comap _ l, arr_incl, cls]; rotate_left; exact d; (focus (rename_i auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (src l) H) (Eq.symm (src_sub l d)), tgt_incl (src l) H⟩)); exact d; (focus (rename_i auxH2 auxH1 auxH0; exact Eq.symm (src_sub l d))); exact e; with_reducible rfl))

end

end Link

variable [F.PP]

section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_incl (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.arr (X.incl U) = (F.ob X).incl (F.cut U) := StrictSub.incl X U d e u

theorem ob_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.ob (X.sub U) = (F.ob X).sub (F.cut U) := by
  simpa using congrArg Arr.src (F.arr_incl d e u)

theorem link_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.link (X.sub U) = (F.link X).sub U := by
  apply Link.eq_sub (by (focus (rename_i auxH2 _ _; exact Eq.trans (src_link F e) (Eq.symm (congrArg (fun x => sub x U) (src_link F d))))))
  (focus (rewrite [src_link, link_arr, arr_incl, tgt_link, link_cut]; rotate_left; exact d; exact u; exact d; exact d; exact e; exact u; (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨src_incl X U, tgt_incl X U⟩)); exact e; exact d; exact d; with_reducible rfl))

instance (G : D.Map E) [E.Reg] [G.PP] [G.StrictSub] :
    (G.comp F).StrictSub where
  incl _ _ d e u := by
    have s := e.2
    (focus (rewrite [ob_sub] at s; rotate_left; (focus (rename_i auxH1 _; exact And.left (Iff.mp (comp_dom G F auxH1) d))); (focus (rename_i auxH7 _ _ _ _ _ auxH1 auxH0; exact And.left (Iff.mp (comp_dom G F (sub auxH1 auxH0)) e))); exact u))
    (focus (rewrite [comp_arr, F.arr_incl, G.arr_incl, comp_ob, comp_cut]; rotate_left; (focus (rename_i auxH1 _; exact And.right (Iff.mp (comp_dom G F auxH1) d))); exact s; (focus (rename_i auxH8 _ _ _ _ _ _ auxH1 auxH0; exact cut_le_full F (And.left (Iff.mp (comp_dom G F auxH1) d)) u)); (focus (rename_i auxH1 _; exact And.left (Iff.mp (comp_dom G F auxH1) d))); (focus (rename_i auxH7 _ _ _ _ _ auxH1 auxH0; exact And.left (Iff.mp (comp_dom G F (sub auxH1 auxH0)) e))); exact u; with_reducible rfl))

end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Reg] :
    (inclusion P).StrictSub where
  incl _ _ _ _ _ := rfl

section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_proj (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.arr (X.proj U) = (F.ob X).proj (F.cut U) := StrictQuot.proj X U d e u

theorem ob_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.ob (X.quot U) = (F.ob X).quot (F.cut U) := by
  simpa using congrArg Arr.tgt (F.arr_proj d e u)

theorem link_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.link (X.quot U) = (F.link X).quot U := by
  apply Link.eq_quot (by (focus (rename_i auxH2 _ _; exact Eq.trans (src_link F e) (Eq.symm (congrArg (fun x => quot x U) (src_link F d))))))
  (focus (rewrite [src_link, link_arr, arr_proj, tgt_link, link_cut]; rotate_left; exact d; exact u; exact d; exact d; exact e; exact u; (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨src_proj X U, tgt_proj X U⟩)); exact d; exact e; exact d; with_reducible rfl))

instance (G : D.Map E) [E.Coker] [G.PP] [G.StrictQuot] :
    (G.comp F).StrictQuot where
  proj _ _ d e u := by
    have s := e.2
    (focus (rewrite [ob_quot] at s; rotate_left; (focus (rename_i auxH1 _; exact And.left (Iff.mp (comp_dom G F auxH1) d))); (focus (rename_i auxH7 _ _ _ _ _ auxH1 auxH0; exact And.left (Iff.mp (comp_dom G F (quot auxH1 auxH0)) e))); exact u))
    (focus (rewrite [comp_arr, F.arr_proj, G.arr_proj, comp_ob, comp_cut]; rotate_left; (focus (rename_i auxH1 _; exact And.right (Iff.mp (comp_dom G F auxH1) d))); exact s; (focus (rename_i auxH8 _ _ _ _ _ _ auxH1 auxH0; exact cut_le_full F (And.left (Iff.mp (comp_dom G F auxH1) d)) u)); (focus (rename_i auxH1 _; exact And.left (Iff.mp (comp_dom G F auxH1) d))); (focus (rename_i auxH7 _ _ _ _ _ auxH1 auxH0; exact And.left (Iff.mp (comp_dom G F (quot auxH1 auxH0)) e))); exact u; with_reducible rfl))

end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Coker] :
    (inclusion P).StrictQuot where
  proj _ _ _ _ _ := rfl

theorem arr_subMap [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.sub U)) (t : F.Dom (f.tgt.sub V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) := by
  symm
  apply subMap_eq (by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (tgt_arr F (subMap f U V)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_subMap f U V)) (ob_sub F e t v))) (Eq.symm (congrArg (fun x => sub x (cut F V)) (tgt_arr F f))))))
  (focus (rewrite [tgt_arr, src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, incl_subMap]; rotate_left; exact h; (focus (rename_i auxH2 _ _; exact tgt_incl (src f) U)); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (src f) U)) s)); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (src f) U)) d)); exact e; (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_subMap f U V) (Eq.symm (src_incl (tgt f) V)))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_subMap f U V)) s)); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_subMap f U V)) t)); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (tgt f) V)) e)); exact d; exact s; exact u; exact e; exact t; exact v; with_reducible rfl))

theorem arr_quotMap [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.quot U)) (t : F.Dom (f.tgt.quot V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) := by
  symm
  apply quotMap_eq (by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (src_arr F (quotMap f U V)) (Eq.trans (congrArg (fun x => F.5 x) (src_quotMap f U V)) (ob_quot F d s u))) (Eq.symm (congrArg (fun x => quot x (cut F U)) (src_arr F f))))))
  (focus (rewrite [src_arr, tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, quotMap_proj]; rotate_left; exact h; (focus (rename_i auxH2 _ _; exact Eq.symm (src_proj (tgt f) V))); exact d; exact e; (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_proj (tgt f) V)) t)); (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_proj (src f) U) (Eq.symm (src_quotMap f U V)))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_proj (src f) U)) d)); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_proj (src f) U)) s)); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_quotMap f U V)) t)); exact e; exact t; exact v; exact d; exact s; exact u; with_reducible rfl))

section
variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_cls (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) := by
  unfold Ob.cell at k
  (focus (rewrite [cls, arr_proj, ob_sub, cut_comap, arr_incl, cls]; rotate_left; exact d; exact e; exact v; (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) e)); (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X V)) d)); (focus (rename_i auxH3 _ _ _; exact le_trans u (Eq.mpr (congrArg (fun x => full X ≤ full x) (tgt_incl X V)) (le_refl (full X))))); exact d; exact e; exact v; exact e; exact k; (focus (rename_i auxH3 _ _ _; exact le_trans (comap_le_full (Ob.incl X V) U) (Eq.mpr (congrArg (fun x => full x ≤ full (sub X V)) (src_incl X V)) (le_refl (full (sub X V)))))); with_reducible rfl))

theorem ob_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) := by
  simpa using congrArg Arr.tgt (F.arr_cls d e k u v)

theorem link_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (v : V ≤ X.full) :
    F.link (X.cell U V) = (F.link X).cell U V := by
  unfold Ob.cell at k
  (focus (rewrite [Ob.cell, link_quot, link_sub, Link.cell, src_link]; rotate_left; exact d; exact d; exact e; exact v; exact e; exact k; (focus (rename_i auxH3 _ _ _; exact le_trans (comap_le_full (Ob.incl X V) U) (Eq.mpr (congrArg (fun x => full x ≤ full (sub X V)) (src_incl X V)) (le_refl (full (sub X V)))))); with_reducible rfl))

end

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.TotalSub
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

theorem arr_intoT [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) :=
  F.arr_into m t h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_outOfT [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) :=
  F.arr_outOf m s h (F.dom_all _) (F.dom_all _) (F.dom_all _)

variable [F.PP]

section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_inclT (u : U ≤ X.full) : F.arr (X.incl U) = (F.ob X).incl (F.cut U) :=
  F.arr_incl (F.dom_all _) (F.dom_all _) u

theorem ob_subT (u : U ≤ X.full) : F.ob (X.sub U) = (F.ob X).sub (F.cut U) :=
  F.ob_sub (F.dom_all _) (F.dom_all _) u

theorem link_subT (u : U ≤ X.full) : F.link (X.sub U) = (F.link X).sub U :=
  F.link_sub (F.dom_all _) (F.dom_all _) u

end

section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_projT (u : U ≤ X.full) : F.arr (X.proj U) = (F.ob X).proj (F.cut U) :=
  F.arr_proj (F.dom_all _) (F.dom_all _) u

theorem ob_quotT (u : U ≤ X.full) : F.ob (X.quot U) = (F.ob X).quot (F.cut U) :=
  F.ob_quot (F.dom_all _) (F.dom_all _) u

theorem link_quotT (u : U ≤ X.full) : F.link (X.quot U) = (F.link X).quot U :=
  F.link_quot (F.dom_all _) (F.dom_all _) u

end

theorem arr_subMapT [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) :=
  F.arr_subMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem arr_quotMapT [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) :=
  F.arr_quotMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_clsT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) :=
  F.arr_cls (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem ob_cellT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) :=
  F.ob_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem link_cellT (U : C.Cut) (v : V ≤ X.full) : F.link (X.cell U V) = (F.link X).cell U V :=
  F.link_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) v

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.StrictZero
section
namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} {X : C.Ob} {U : C.Cut} {f : C.Arr}

theorem Arr.Mono.src_full_eq_bot (m : f.Mono) :
    f.src.full = ⊥ ↔ f.im = ⊥ := by
  simpa only [Arr.map_bot, Arr.map_full] using (m.map_inj le_rfl bot_le).symm

theorem Arr.Epi.tgt_full_eq_bot (e : f.Epi) :
    f.tgt.full = ⊥ ↔ f.ker = f.src.full := by
  rw [eq_comm, ← e.comap_inj bot_le le_rfl, Arr.comap_bot, Arr.comap_full rfl]

theorem Ob.full_sub_eq_bot [C.Reg] (h : U ≤ X.full) :
    (X.sub U).full = ⊥ ↔ U = ⊥ := by
  simpa only [src_incl, im_incl h] using (X.mono_incl U).src_full_eq_bot

theorem Ob.full_quot_eq_bot [C.Coker] (h : U ≤ X.full) :
    (X.quot U).full = ⊥ ↔ U = X.full := by
  simpa only [src_proj, tgt_proj, ker_proj h] using (X.epi_proj U).tgt_full_eq_bot

variable [C.Ab] [C.StrictZero]

namespace Ob

theorem full_eq_bot : X.full = ⊥ ↔ X = 0 :=
  ⟨StrictZero.eq_zero _, fun h => h ▸ full_zero⟩

theorem full_ne_bot : X.full ≠ ⊥ ↔ X ≠ 0 := not_congr full_eq_bot

theorem sub_eq_zero (h : U ≤ X.full) :
    X.sub U = 0 ↔ U = ⊥ :=
  full_eq_bot.symm.trans (full_sub_eq_bot h)

theorem quot_eq_zero (h : U ≤ X.full) :
    X.quot U = 0 ↔ U = X.full :=
  full_eq_bot.symm.trans (full_quot_eq_bot h)

variable (X)

theorem sub_bot : X.sub ⊥ = 0 := (sub_eq_zero bot_le).mpr rfl

theorem quot_full : X.quot X.full = 0 := (quot_eq_zero le_rfl).mpr rfl

theorem incl_bot : X.incl ⊥ = (0 : C.Ob).zero X := by
  rw [← sub_bot X, Arr.eq_zero_iff_im (X.incl_on ⊥)]
  exact im_incl bot_le

theorem proj_full : X.proj X.full = X.zero 0 := by
  rw [← quot_full X, Arr.eq_zero_iff_ker (X.proj_on X.full)]
  exact ker_proj le_rfl

theorem incl_full : X.incl X.full = X.id :=
  StrictZero.incl_full X

theorem proj_bot : X.proj ⊥ = X.id :=
  StrictZero.proj_bot X

theorem sub_full : X.sub X.full = X := by
  simpa using congrArg Arr.src X.incl_full

theorem quot_bot : X.quot ⊥ = X := by
  simpa using congrArg Arr.tgt X.proj_bot

end Ob
end Conjectures.Bsd.SeedC03.Sheet
end
-- C03.Coh.Band
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B C D : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

structure FullCut (A : W.C.Ob) (U : W.C.Cut) : Prop where
  bundle : W.Bundle A
  le : U ≤ A.full
  eta : W.η.cut U = (W.η.ob A).full

variable {W}

theorem Bundle.fullCut (a : W.Bundle A) : W.FullCut A A.full :=
  ⟨a, le_rfl, W.η.cut_fullT _⟩

namespace FullCut

theorem of_le (h : W.FullCut A U) (l : U ≤ V) (v : V ≤ A.full) :
    W.FullCut A V :=
  ⟨h.bundle, v, le_antisymm (W.η.cut_le_fullT v) (h.eta.ge.trans (W.η.cut_mono l))⟩

theorem inf (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊓ V) := by
  refine ⟨h.bundle, inf_le_left.trans h.le, ?_⟩
  rw [W.η.cut_infT h.le k.le, h.eta, k.eta, inf_idem]

theorem sup (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊔ V) := h.of_le le_sup_left (sup_le h.le k.le)

theorem comap (h : W.FullCut B V) (a : W.Bundle A) (hf : (Arr.On (f)  (A)  (B))) :
    W.FullCut A (f.comap V) := by
  have v := h.le
  refine ⟨a, by exact le_trans (Arr.comap_le_full f V) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))), ?_⟩
  (focus (rewrite [W.η.cut_comapT, h.eta, Arr.comap_full, W.η.src_arr, hf.src]; rotate_left; exact Eq.trans (Map.tgt_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.right (Iff.mp Arr.on_iff hf))); exact le_trans v (Eq.mpr (congrArg (fun x => Ob.full B ≤ Ob.full x) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))); with_reducible rfl))

theorem map (h : W.FullCut A U) (b : W.Bundle B) (hf : (Arr.On (f)  (A)  (B)))
    (e : (W.η.arr f).Epi) : W.FullCut B (f.map U) := by
  have u := h.le
  refine ⟨b, by exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))), ?_⟩
  (focus (rewrite [W.η.cut_mapT, h.eta, Arr.map_full, e.im, W.η.tgt_arr, hf.tgt]; rotate_left; exact Eq.trans (Map.src_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp Arr.on_iff hf))); exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))); with_reducible rfl))

theorem tor (h : W.FullCut A U) : W.Tor (A.quot U) := by
  rw [Tor, W.r_quot h.le, h.eta, Ob.len_full, W.rk_eta, sub_self]

variable [W.Strict] (h : W.FullCut A U)
include h

theorem eta_sub : W.η.ob (A.sub U) = W.η.ob A := by
  rw [W.η.ob_subT h.le, h.eta, Ob.sub_full]

theorem eta_incl : W.η.arr (A.incl U) = (W.η.ob A).id := by
  rw [W.η.arr_inclT h.le, h.eta, Ob.incl_full]

theorem below : W.Below (A.sub U) A :=
  W.below (h.bundle.sub _) h.bundle (A.incl_on U) (by rw [h.eta_sub, h.eta_incl])

theorem incl : W.incl (A.sub U) A = A.incl U :=
  W.incl_eq (h.bundle.sub _) h.bundle (A.incl_on U) (by rw [h.eta_sub, h.eta_incl])

theorem im_incl : (W.incl (A.sub U) A).im = U := by
  rw [h.incl, Ob.im_incl h.le]

end FullCut

theorem Bundle.fullCut_im (b : W.Bundle B) (t : f.tgt = B) (e : (W.η.arr f).Epi) :
    W.FullCut B f.im :=
  ⟨b, by exact le_trans (Arr.im_le_full f) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) t) (le_refl (Ob.full B))), by rw [W.η.cut_imT, e.im, W.η.tgt_arr, t]⟩

namespace Below

theorem im_le (A B : W.C.Ob) : (W.incl A B).im ≤ B.full := by exact le_trans (Arr.im_le_full (incl W A B)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (tgt_incl_bundle W A B)) (le_refl (Ob.full B)))

theorem fullCut (h : W.Below A B) : W.FullCut B (W.incl A B).im :=
  h.right.fullCut_im (by exact tgt_incl_bundle W A B) (by rw [h.eta_incl]; exact Ob.epi_id _)

theorem charge_im (h : W.Below A B) : W.charge (W.incl A B).im = W.d A :=
  W.d_im (by exact src_incl_bundle W A B) h.mono_incl

theorem im_trans (h : W.Below A B) (k : W.Below B C) :
    (W.incl B C).map (W.incl A B).im = (W.incl A C).im := by
  rw [← Arr.im_comp, k.incl_incl h]

theorem comap_im (h : W.Below A B) (k : W.Below B C) :
    (W.incl B C).comap (W.incl A C).im = (W.incl A B).im := by
  (focus (rewrite [← h.im_trans k, k.mono_incl.comap_map]; rotate_left; exact le_trans (Arr.im_le_full (incl W A B)) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (incl W B C))) (tgt_incl_bundle W A B)) (congrArg (fun x => Ob.full B ≤ Ob.full x) (src_incl_bundle W B C))) (le_refl (Ob.full B))); with_reducible rfl))

theorem im_mono (h : W.Below A B) (k : W.Below B C) :
    (W.incl A C).im ≤ (W.incl B C).im := by
  rw [← h.im_trans k]
  exact Arr.map_le_im ..

theorem integral_iff (k : W.Below B C) {p : W.G.Arr} (i : W.Integral A C p) :
    W.Integral A B p ↔ (W.lift A C p).im ≤ (W.incl B C).im := by
  constructor
  · intro h
    rw [← h.incl_lift k]
    exact Arr.im_comp_le_im ..
  · intro le
    obtain ⟨f,on,sq⟩ := (Arr.exists_comp_eq_iff k.mono_incl (by exact Eq.trans (tgt_lift W A C p) (Eq.symm (tgt_incl_bundle W B C)))).mpr le
    apply W.integral i.left k.left (i := f) (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (And.left (Iff.mp Arr.on_iff on)) (src_lift W A C p), Eq.trans (And.right (Iff.mp Arr.on_iff on)) (src_incl_bundle W B C)⟩)
    (focus (rewrite [← i.eta_lift, ← sq, W.η.arr_compT, k.eta_incl, Arr.id_comp]; rotate_left; exact Eq.trans (Map.tgt_arr (η W) f) (congrArg (fun x => (η W).5 x) (Eq.trans (And.right (Iff.mp Arr.on_iff on)) (src_incl_bundle W B C))); exact Eq.trans (Eq.trans (And.right (Iff.mp Arr.on_iff on)) (src_incl_bundle W B C)) (Eq.symm (src_incl_bundle W B C)); with_reducible rfl))

theorem below_iff (h : W.Below A C) (k : W.Below B C) :
    W.Below A B ↔ (W.incl A C).im ≤ (W.incl B C).im :=
  Iff.trans ⟨Below.toIntegral, Below.mk⟩ (k.integral_iff h.toIntegral)

theorem integral_between (h : W.Below A B) (k : W.Below C D)
    {p : W.G.Arr} (i : W.Integral B D p) :
    W.Integral A C p ↔ (W.lift B D p).map (W.incl A B).im ≤ (W.incl C D).im := by
  rw [k.integral_iff (i.shrink h), ← Arr.im_comp, i.lift_incl h]

variable [W.Strict]

theorem im_inj (h : W.Below A C) (k : W.Below B C) :
    (W.incl A C).im = (W.incl B C).im ↔ A = B :=
  ⟨fun e => ((h.below_iff k).mpr e.le).antisymm ((k.below_iff h).mpr e.ge),
    congrArg (fun P => (W.incl P C).im)⟩

theorem sub_im (h : W.Below A B) : B.sub (W.incl A B).im = A :=
  (h.fullCut.below.im_inj h).mp h.fullCut.im_incl

theorem incl_im (h : W.Below A B) : B.incl (W.incl A B).im = W.incl A B := by
  rw [← h.fullCut.incl, h.sub_im]

end Below

namespace FullCut
variable [W.Strict]

theorem below_iff (h : W.FullCut C U) (k : W.FullCut C V) :
    W.Below (C.sub U) (C.sub V) ↔ U ≤ V := by
  rw [h.below.below_iff k.below, h.im_incl, k.im_incl]

theorem sub_inj (h : W.FullCut C U) (k : W.FullCut C V) :
    C.sub U = C.sub V ↔ U = V := by
  rw [← h.below.im_inj k.below, h.im_incl, k.im_incl]

theorem integral_iff (h : W.FullCut A U) (k : W.FullCut B V)
    {p : W.G.Arr} (i : W.Integral A B p) :
    W.Integral (A.sub U) (B.sub V) p ↔ (W.lift A B p).map U ≤ V := by
  rw [h.below.integral_between k.below i, h.im_incl, k.im_incl]

theorem sub_sub (h : W.FullCut A U) (k : W.FullCut (A.sub U) V) :
    (A.sub U).sub V = A.sub ((A.incl U).map V) := by
  rw [← h.incl]
  conv_rhs =>
    arg 2
    arg 2
    rw [← k.im_incl]
  rw [k.below.im_trans h.below, (k.below.trans h.below).sub_im]

end FullCut

variable (W)

@[simp] theorem src_bandProj (A B) : (W.bandProj A B).src = B :=
  B.src_proj _

@[simp] theorem tgt_bandProj (A B) : (W.bandProj A B).tgt = W.band A B :=
  B.tgt_proj _

theorem bandProj_on (A B) : (Arr.On (W.bandProj A B)  (B)  (W.band A B)) := by exact Iff.mpr Arr.on_iff ⟨src_bandProj W A B, tgt_bandProj W A B⟩

theorem epi_bandProj (A B) : (W.bandProj A B).Epi := B.epi_proj _

theorem ker_bandProj (A B) : (W.bandProj A B).ker = (W.incl A B).im :=
  Ob.ker_proj (by exact le_trans (Arr.im_le_full (incl W A B)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (tgt_incl_bundle W A B)) (le_refl (Ob.full B))))

theorem bandCut_le (A B C) : W.bandCut A B C ≤ (W.band A B).full :=
  by unfold bandCut; exact le_trans (Arr.map_le_full (bandProj W A B) (Arr.im (incl W C B))) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full (band W A B)) (tgt_bandProj W A B)) (le_refl (Ob.full (band W A B))))

@[simp] theorem bandCut_left (A B) : W.bandCut A B A = ⊥ :=
  B.map_proj_self _

namespace Below
variable {W}

theorem shortExact_band (h : W.Below A B) :
    ShortExact (W.incl A B) (W.bandProj A B) :=
  ⟨⟨by exact Eq.trans (tgt_incl_bundle W A B) (Eq.symm (src_bandProj W A B)), (W.ker_bandProj A B).symm⟩, h.mono_incl, W.epi_bandProj A B⟩

theorem tor_band (h : W.Below A B) : W.Tor (W.band A B) := h.fullCut.tor

theorem d_band (h : W.Below A B) : W.d (W.band A B) = W.d B - W.d A := by
  (focus (rewrite [band, W.d_quot, h.charge_im]; rotate_left; exact le_trans (Arr.im_le_full (incl W A B)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (tgt_incl_bundle W A B)) (le_refl (Ob.full B))); with_reducible rfl))

theorem bandCut_right (h : W.Below A B) :
    W.bandCut A B B = (W.band A B).full := by
  (focus (rewrite [bandCut, W.incl_self h.right, Ob.im_id, Arr.map_full, (W.epi_bandProj A B).im,
    W.tgt_bandProj]; rotate_left; exact src_bandProj W A B; with_reducible rfl))

theorem bandCut_mono (h : W.Below C D) (k : W.Below D B) (A) :
    W.bandCut A B C ≤ W.bandCut A B D := Arr.map_mono _ (h.im_mono k)

theorem comap_bandCut (h : W.Below A C) (k : W.Below C B) :
    (W.bandProj A B).comap (W.bandCut A B C) = (W.incl C B).im :=
  Arr.comap_map_of_le ((W.ker_bandProj A B).le.trans (h.im_mono k)) (by exact le_trans (Arr.im_le_full (incl W C B)) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (bandProj W A B))) (tgt_incl_bundle W C B)) (congrArg (fun x => Ob.full B ≤ Ob.full x) (src_bandProj W A B))) (le_refl (Ob.full B))))

theorem bandCut_le_bandCut (h : W.Below C B) (l : W.Below A D) (k : W.Below D B) :
    W.bandCut A B C ≤ W.bandCut A B D ↔ W.Below C D := by
  (focus (rewrite [h.below_iff k, ← l.comap_bandCut k, ← Arr.map_le_iff_le_comap]; rotate_left; exact le_trans (Arr.im_le_full (incl W C B)) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (bandProj W A B))) (tgt_incl_bundle W C B)) (congrArg (fun x => Ob.full B ≤ Ob.full x) (src_bandProj W A B))) (le_refl (Ob.full B)))))
  rfl

theorem charge_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.charge (W.bandCut A B C) = W.d C - W.d A := by
  (focus (rewrite [bandCut, W.charge.map_eq_gap, W.ker_bandProj, Charge.gap,
    inf_eq_right.mpr (h.im_mono k), k.charge_im, (h.trans k).charge_im]; rotate_left; exact le_trans (Arr.im_le_full (incl W C B)) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (bandProj W A B))) (tgt_incl_bundle W C B)) (congrArg (fun x => Ob.full B ≤ Ob.full x) (src_bandProj W A B))) (le_refl (Ob.full B))); with_reducible rfl))

theorem fullCut_band (h : W.Below A B) (U) :
    W.FullCut B ((W.bandProj A B).comap U) := by
  apply h.fullCut.of_le _ (by exact le_trans (Arr.comap_le_full (bandProj W A B) U) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (src_bandProj W A B)) (le_refl (Ob.full B))))
  rw [← W.ker_bandProj]; exact Arr.ker_le_comap ..

variable [W.Strict]

theorem bandForm_right (h : W.Below A B) (U) : W.Below (W.bandForm A B U) B :=
  (h.fullCut_band U).below

theorem im_bandForm (h : W.Below A B) (U) :
    (W.incl (W.bandForm A B U) B).im = (W.bandProj A B).comap U :=
  (h.fullCut_band U).im_incl

theorem bandForm_left (h : W.Below A B) (U) : W.Below A (W.bandForm A B U) := by
  rw [h.below_iff (h.bandForm_right U), h.im_bandForm, ← W.ker_bandProj]
  exact Arr.ker_le_comap ..

theorem bandCut_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.bandCut A B (W.bandForm A B U) = U := by
  (focus (rewrite [bandCut, h.im_bandForm, (W.epi_bandProj A B).map_comap]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full (band W A B) ≤ Ob.full x) (tgt_bandProj W A B)) (le_refl (Ob.full (band W A B)))); with_reducible rfl))

theorem bandForm_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.bandForm A B (W.bandCut A B C) = C := by
  rw [bandForm, h.comap_bandCut k, k.sub_im]

theorem d_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.d (W.bandForm A B U) = W.d A + W.charge U := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← (h.bandForm_left U).charge_bandCut (h.bandForm_right U),
    h.bandCut_bandForm u]

theorem bandForm_bot (h : W.Below A B) : W.bandForm A B ⊥ = A := by
  rw [← W.bandCut_left A B, h.left.below.bandForm_bandCut h]

theorem bandForm_full (h : W.Below A B) : W.bandForm A B (W.band A B).full = B := by
  rw [← h.bandCut_right, h.bandForm_bandCut h.right.below]

theorem bandForm_mono (h : W.Below A B) (l : U ≤ V) :
    W.Below (W.bandForm A B U) (W.bandForm A B V) :=
  ((h.fullCut_band U).below_iff (h.fullCut_band V)).mpr (Arr.comap_mono _ l)

end Below
end Conjectures.Bsd.SeedC03.Coh
end
-- C03.Coh.Saturation
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

theorem Saturated.le_iff {W : Coh} {A U V} (h : W.Saturated A U) (v : V ≤ A.full) :
    V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨fun k => W.η.cut_mono k, fun e => ?_⟩
  rw [← Ob.ker_proj h.le]
  apply h.bundle.le_ker (by exact Ob.tgt_proj A U) (by exact le_trans v (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (Ob.src_proj A U)) (le_refl (Ob.full A))))
  rwa [← W.η.cut_kerT, Ob.ker_proj h.le]

theorem saturated_of_le (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) : W.Saturated A U := by
  refine ⟨u,(W.bundle_iff _).mpr ?_⟩
  intro V v e
  rw [← (A.epi_proj U).map_comap (show V ≤ (A.proj U).tgt.full by exact le_trans v (Eq.mpr (congrArg (fun x => Ob.full (Ob.quot A U) ≤ Ob.full x) (Ob.tgt_proj A U)) (le_refl (Ob.full (Ob.quot A U)))))]
  (focus (rewrite [Arr.map_eq_bot_iff, Ob.ker_proj u]; rotate_left; exact Arr.comap_le_full (Ob.proj A U) V))
  apply h (by exact le_trans (Arr.comap_le_full (Ob.proj A U) V) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) (Ob.src_proj A U)) (le_refl (Ob.full A))))
  (focus (rewrite [W.η.cut_comapT, e, Arr.comap_bot, ← W.η.cut_kerT, Ob.ker_proj u]; rotate_left; exact le_trans v (Eq.mpr (congrArg (fun x => Ob.full (Ob.quot A U) ≤ Ob.full x) (Ob.tgt_proj A U)) (le_refl (Ob.full (Ob.quot A U)))); with_reducible rfl))

theorem saturated_of_max (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, U ≤ V → V ≤ A.full → W.η.cut V = W.η.cut U → V ≤ U) :
    W.Saturated A U := by
  apply W.saturated_of_le u
  intro V v e
  apply le_trans le_sup_right
  apply h le_sup_left (sup_le u v)
  rw [W.η.cut_sup, sup_eq_left.mpr e]

theorem saturated_bot : W.Saturated A ⊥ ↔ W.Bundle A := by
  constructor
  · exact fun h => h.bundle.of_mono (A.proj_on ⊥) A.iso_proj_bot.mono
  · exact fun h => ⟨bot_le, h.of_iso (A.proj_on ⊥) A.iso_proj_bot⟩

theorem Bundle.saturated_bot {W : Coh} {A} (h : W.Bundle A) : W.Saturated A ⊥ :=
  W.saturated_bot.mpr h

theorem saturated_full (A) : W.Saturated A A.full :=
  W.saturated_of_le le_rfl (fun _ h _ => h)

namespace Saturated
variable {W}

theorem eq_of_eta (h : W.Saturated A U) (k : W.Saturated A V)
    (e : W.η.cut U = W.η.cut V) : U = V :=
  le_antisymm ((k.le_iff h.le).mpr e.le) ((h.le_iff k.le).mpr e.ge)

theorem eta_inj (h : W.Saturated A U) (k : W.Saturated A V) :
    W.η.cut U = W.η.cut V ↔ U = V :=
  ⟨h.eq_of_eta k, congrArg _⟩

theorem map_le_iff (h : W.Saturated B V) (hf : (Arr.On (f)  (A)  (B))) (u : U ≤ A.full) :
    f.map U ≤ V ↔ (W.η.arr f).map (W.η.cut U) ≤ W.η.cut V := by
  (focus (rewrite [h.le_iff, W.η.cut_mapT]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))); exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))); with_reducible rfl))

theorem comap (h : W.Saturated B V) (hf : (Arr.On (f)  (A)  (B))) : W.Saturated A (f.comap V) := by
  have v := h.le
  apply W.saturated_of_le (by exact le_trans (Arr.comap_le_full f V) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))))
  intro U u e
  (focus (rewrite [← Arr.map_le_iff_le_comap, h.map_le_iff hf u, Arr.map_le_iff_le_comap]; rotate_left; exact Map.cut_le_src (η W) (Map.dom_all (η W) (Arr.src f)) (le_trans u (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A)))); exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A)))))
  rwa [← W.η.cut_comapT (by exact le_trans v (Eq.mpr (congrArg (fun x => Ob.full B ≤ Ob.full x) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))))]

theorem inf (h : W.Saturated A U) (k : W.Saturated A V) : W.Saturated A (U ⊓ V) := by
  apply W.saturated_of_le (inf_le_left.trans h.le)
  intro Z z e
  rwa [W.η.cut_infT h.le k.le, le_inf_iff, ← h.le_iff z, ← k.le_iff z, ← le_inf_iff] at e

theorem map (h : W.Saturated A U) (hf : (Arr.On (f)  (A)  (B)))
    (k : W.Saturated B f.im) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  have u := h.le
  apply W.saturated_of_le (by exact le_trans (Arr.map_le_full f U) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))))
  intro V v e
  have le := (k.le_iff v).mpr (e.trans (W.η.cut_mono (f.map_le_im U)))
  rw [← Arr.map_comap_of_le le]
  apply f.map_mono
  (focus (rewrite [h.le_iff, W.η.cut_comapT]; rotate_left; exact le_trans le (Arr.im_le_full f); exact le_trans (Arr.comap_le_full f V) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A)))))
  apply ((W.η.arr f).comap_mono e).trans
  (focus (rewrite [← W.η.cut_comapT, Arr.comap_map_of_le l]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))); exact Arr.map_le_full f U; with_reducible rfl))

theorem map_of_epi (h : W.Saturated A U) (hf : (Arr.On (f)  (A)  (B)))
    (e : f.Epi) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  exact h.map hf (by rw [e.im,hf.tgt]; exact W.saturated_full B) l

theorem map_of_mono (h : W.Saturated A U) (hf : (Arr.On (f)  (A)  (B)))
    (m : f.Mono) (k : W.Saturated B f.im) : W.Saturated B (f.map U) :=
  h.map hf k (by rw [m.ker]; exact bot_le)

theorem map_of_iso (h : W.Saturated A U) (hf : (Arr.On (f)  (A)  (B)))
    (i : f.Iso) : W.Saturated B (f.map U) :=
  h.map_of_epi hf i.epi (by rw [i.mono.ker]; exact bot_le)

end Saturated

theorem Bundle.saturated_ker {W : Coh} {A B} {f : W.C.Arr} (h : W.Bundle B)
    (hf : (Arr.On (f)  (A)  (B))) : W.Saturated A f.ker :=
  h.saturated_bot.comap hf

theorem saturated_ker (hf : (Arr.On (f)  (A)  (B))) (e : f.Epi) :
    W.Saturated A f.ker ↔ W.Bundle B := by
  refine ⟨fun h => ?_, fun k => k.saturated_ker hf⟩
  have := h.map_of_epi hf e le_rfl
  rwa [Arr.map_ker, W.saturated_bot] at this

theorem exists_saturated (u : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := by
  obtain ⟨T,t,e,b⟩ := W.exists_torsion (A.quot U)
  have h : W.Saturated (A.quot U) T := ⟨t,b⟩
  refine ⟨_, h.comap (A.proj_on U), ?_⟩
  (focus (rewrite [W.η.cut_comapT, e, Arr.comap_bot, ← W.η.cut_kerT, Ob.ker_proj u]; rotate_left; exact le_trans t (Eq.mpr (congrArg (fun x => Ob.full (Ob.quot A U) ≤ Ob.full x) (Ob.tgt_proj A U)) (le_refl (Ob.full (Ob.quot A U)))); with_reducible rfl))

theorem sat_of_cut (u : U ≤ A.full) :
    W.Saturated A (W.sat A (W.η.cut U)) ∧ W.η.cut (W.sat A (W.η.cut U)) = W.η.cut U :=
  Classical.epsilon_spec (W.exists_saturated u)

theorem Saturated.sat_eq {W : Coh} {A U X} (h : W.Saturated A U)
    (e : W.η.cut U = X) : W.sat A X = U := by
  subst X
  obtain ⟨k,l⟩ := W.sat_of_cut h.le
  exact k.eq_of_eta h l

theorem le_sat (u : U ≤ A.full) : U ≤ W.sat A (W.η.cut U) := by
  obtain ⟨h,e⟩ := W.sat_of_cut u
  exact (h.le_iff u).mpr e.ge

theorem sat_full (A) : W.sat A (W.η.ob A).full = A.full :=
  (W.saturated_full A).sat_eq (W.η.cut_fullT A)

theorem saturated_sat_bot (A) : W.Saturated A (W.sat A ⊥) := by
  rw [← W.η.cut_bot]; exact (W.sat_of_cut bot_le).1

@[simp] theorem eta_sat_bot (A) : W.η.cut (W.sat A ⊥) = ⊥ := by
  rw [← W.η.cut_bot]; exact (W.sat_of_cut bot_le).2

theorem le_sat_bot_iff (u : U ≤ A.full) : U ≤ W.sat A ⊥ ↔ W.η.cut U = ⊥ := by
  rw [(W.saturated_sat_bot _).le_iff u, eta_sat_bot, le_bot_iff]

theorem tor_pre_bot (A) : W.Tor (W.pre A ⊥) :=
  (W.tor_sub (W.saturated_sat_bot A).le).mpr (W.eta_sat_bot A)

theorem tor_iff_sat_bot : W.Tor A ↔ W.sat A ⊥ = A.full := by
  rw [← (W.saturated_sat_bot A).le.ge_iff_eq, le_sat_bot_iff _ le_rfl, W.η.cut_fullT, tor_iff]

theorem Bundle.sat_bot {W : Coh} {A} (h : W.Bundle A) : W.sat A ⊥ = ⊥ :=
  h.saturated_bot.sat_eq W.η.cut_bot

theorem bundle_iff_sat_bot : W.Bundle A ↔ W.sat A ⊥ = ⊥ :=
  ⟨Bundle.sat_bot, fun e => W.saturated_bot.mp (e ▸ W.saturated_sat_bot A)⟩

namespace Bundle
variable {W}

theorem reg (h : W.Bundle A) (u : U ≤ A.full) : W.Reg A (W.η.cut U) :=
  ⟨⟨h, W.η.cut_le_fullT u⟩, U, u, rfl⟩

theorem reg_of_eq (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = X) :
    W.Reg A X := e ▸ h.reg u

theorem reg_bot (h : W.Bundle A) : W.Reg A ⊥ := h.reg_of_eq bot_le W.η.cut_bot

theorem reg_full (h : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  h.reg_of_eq le_rfl (W.η.cut_fullT A)

theorem reg_im (h : W.Bundle B) (t : f.tgt = B) : W.Reg B (W.η.arr f).im :=
  h.reg_of_eq (by exact le_trans (Arr.im_le_full f) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) t) (le_refl (Ob.full B)))) (W.η.cut_imT f)

theorem reg_ker (h : W.Bundle A) (s : f.src = A) : W.Reg A (W.η.arr f).ker :=
  h.reg_of_eq (by exact le_trans (Arr.ker_le_full f) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) s) (le_refl (Ob.full A)))) (W.η.cut_kerT f)

end Bundle

namespace Reg
variable {W}

theorem saturated (h : W.Reg A X) : W.Saturated A (W.sat A X) := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).1

theorem eta_sat (h : W.Reg A X) : W.η.cut (W.sat A X) = X := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).2

theorem sat_le (h : W.Reg A X) : W.sat A X ≤ A.full := h.saturated.le

theorem le_sat_iff (h : W.Reg A X) (u : U ≤ A.full) :
    U ≤ W.sat A X ↔ W.η.cut U ≤ X := by
  rw [h.saturated.le_iff u, h.eta_sat]

theorem le_sat (h : W.Reg A X) (u : U ≤ A.full) (l : W.η.cut U ≤ X) :
    U ≤ W.sat A X := (h.le_sat_iff u).mpr l

theorem sat_le_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A X ≤ W.sat A Y ↔ X ≤ Y := by
  rw [k.le_sat_iff h.sat_le, h.eta_sat]

theorem sat_mono (h : W.Reg A X) (k : W.Reg A Y) (le : X ≤ Y) :
    W.sat A X ≤ W.sat A Y := (h.sat_le_sat k).mpr le

theorem sat_inj (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A X = W.sat A Y ↔ X = Y := by
  rw [le_antisymm_iff, h.sat_le_sat k, k.sat_le_sat h, ← le_antisymm_iff]

theorem eta_inf_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊓ W.sat A Y) = X ⊓ Y := by
  rw [W.η.cut_infT h.sat_le k.sat_le, h.eta_sat, k.eta_sat]

theorem inf (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) :=
  h.bundle.reg_of_eq (by exact le_trans inf_le_left (sat_le h)) (h.eta_inf_sat k)

theorem sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y :=
  (h.saturated.inf k.saturated).sat_eq (h.eta_inf_sat k)

theorem eta_sup_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊔ W.sat A Y) = X ⊔ Y := by
  rw [W.η.cut_sup, h.eta_sat, k.eta_sat]

theorem sup (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊔ Y) :=
  h.bundle.reg_of_eq (by exact sup_le (sat_le h) (sat_le k)) (h.eta_sup_sat k)

theorem eta_map_sat (h : W.Reg A X) (s : f.src = A) :
    W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map X := by
  (focus (rewrite [W.η.cut_mapT, h.eta_sat]; rotate_left; exact le_trans (sat_le h) (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) s) (le_refl (Ob.full A))); with_reducible rfl))

theorem map (h : W.Reg A X) (b : W.Bundle B) (hf : (Arr.On (f)  (A)  (B))) :
    W.Reg B ((W.η.arr f).map X) :=
  b.reg_of_eq (by exact le_trans (Arr.map_le_full f (sat W A X)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B)))) (h.eta_map_sat hf.src)

theorem eta_comap_sat (k : W.Reg B Y) (t : f.tgt = B) :
    W.η.cut (f.comap (W.sat B Y)) = (W.η.arr f).comap Y := by
  (focus (rewrite [W.η.cut_comapT, k.eta_sat]; rotate_left; exact le_trans (sat_le k) (Eq.mpr (congrArg (fun x => Ob.full B ≤ Ob.full x) t) (le_refl (Ob.full B))); with_reducible rfl))

theorem comap (k : W.Reg B Y) (a : W.Bundle A) (hf : (Arr.On (f)  (A)  (B))) :
    W.Reg A ((W.η.arr f).comap Y) :=
  a.reg_of_eq (by exact le_trans (Arr.comap_le_full f (sat W B Y)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A)))) (k.eta_comap_sat hf.tgt)

theorem sat_comap (k : W.Reg B Y) (hf : (Arr.On (f)  (A)  (B))) :
    W.sat A ((W.η.arr f).comap Y) = f.comap (W.sat B Y) :=
  (k.saturated.comap hf).sat_eq (k.eta_comap_sat hf.tgt)

theorem map_sat_le_iff (h : W.Reg A X) (k : W.Reg B Y) (hf : (Arr.On (f)  (A)  (B))) :
    f.map (W.sat A X) ≤ W.sat B Y ↔ (W.η.arr f).map X ≤ Y := by
  (focus (rewrite [k.le_sat_iff, h.eta_map_sat]; rotate_left; exact And.left (Iff.mp Arr.on_iff hf); exact le_trans (Arr.map_le_full f (sat W A X)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))); with_reducible rfl))

theorem map_sat_le (h : W.Reg A X) (k : W.Reg B Y) (hf : (Arr.On (f)  (A)  (B)))
    (l : (W.η.arr f).map X ≤ Y) :
    f.map (W.sat A X) ≤ W.sat B Y := (h.map_sat_le_iff k hf).mpr l

theorem sat_map_of_mono (h : W.Reg A X) (hf : (Arr.On (f)  (A)  (B)))
    (m : f.Mono) (k : W.Saturated B f.im) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_mono hf m k).sat_eq (h.eta_map_sat hf.src)

theorem sat_map_of_iso (h : W.Reg A X) (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_iso hf i).sat_eq (h.eta_map_sat hf.src)

theorem ker_le_sat_iff (h : W.Reg A X) (s : f.src = A) :
    f.ker ≤ W.sat A X ↔ (W.η.arr f).ker ≤ X := by
  (focus (rewrite [h.le_sat_iff, W.η.cut_kerT]; rotate_left; exact le_trans (Arr.ker_le_full f) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) s) (le_refl (Ob.full A))); with_reducible rfl))

theorem sat_map_of_epi (h : W.Reg A X) (hf : (Arr.On (f)  (A)  (B)))
    (e : f.Epi) (l : (W.η.arr f).ker ≤ X) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_epi hf e ((h.ker_le_sat_iff hf.src).mpr l)).sat_eq
    (h.eta_map_sat hf.src)

end Reg

theorem Bundle.sat_ker {W : Coh} {A B} {f : W.C.Arr} (b : W.Bundle B)
    (hf : (Arr.On (f)  (A)  (B))) : W.sat A (W.η.arr f).ker = f.ker :=
  (b.saturated_ker hf).sat_eq (W.η.cut_kerT f)

theorem charge_sat (A X) : W.charge (W.sat A X) = W.deg A X := rfl

@[simp] theorem deg_full (A) : W.deg A (W.η.ob A).full = W.d A := by
  rw [deg, sat_full, charge_full]

theorem Bundle.deg_bot {W : Coh} {A} (a : W.Bundle A) : W.deg A ⊥ = 0 := by
  rw [deg, a.sat_bot, W.charge.zero]

theorem charge_le_deg (u : U ≤ A.full) (e : W.η.cut U = X) : W.charge U ≤ W.deg A X := by
  subst X
  exact W.charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm

theorem sat_eq_of_le (u : U ≤ A.full) (e : W.η.cut U = X) (l : W.deg A X ≤ W.charge U) :
    W.sat A X = U := by
  subst X
  exact (W.eq_of_charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm l).symm

theorem Saturated.deg_eq {W : Coh} {A U X} (h : W.Saturated A U) (e : W.η.cut U = X) :
    W.deg A X = W.charge U := by
  rw [deg, h.sat_eq e]

namespace Reg
variable {W}

theorem le_deg_map (h : W.Reg A X) (hf : (Arr.On (f)  (A)  (B))) (m : f.Mono) :
    W.deg A X ≤ W.deg B ((W.η.arr f).map X) := by
  have := W.charge_le_deg (show _ ≤ B.full by exact le_trans (Arr.map_le_full f (sat W A X)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B)))) (h.eta_map_sat hf.src)
  rwa [W.charge.map_mono_arr m (by exact le_trans (sat_le h) (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A)))), charge_sat] at this

theorem deg_map_of_mono (h : W.Reg A X) (hf : (Arr.On (f)  (A)  (B))) (m : f.Mono)
    (k : W.Saturated B f.im) :
    W.deg B ((W.η.arr f).map X) = W.deg A X := by
  (focus (rewrite [deg, h.sat_map_of_mono hf m k, W.charge.map_mono_arr m, charge_sat]; rotate_left; exact le_trans (sat_le h) (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))); with_reducible rfl))

theorem deg_map_of_iso (h : W.Reg A X) (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso) :
    W.deg B ((W.η.arr f).map X) = W.deg A X :=
  h.deg_map_of_mono hf i.mono (by rw [i.epi.im, hf.tgt]; exact W.saturated_full B)

theorem deg_map_of_epi (h : W.Reg A X) (hf : (Arr.On (f)  (A)  (B)))
    (e : f.Epi) (l : (W.η.arr f).ker ≤ X) :
    W.deg B ((W.η.arr f).map X) = W.deg A X - W.charge f.ker := by
  (focus (rewrite [deg, h.sat_map_of_epi hf e l, W.charge.map_eq_gap, Charge.gap,
    inf_eq_right.mpr ((h.ker_le_sat_iff hf.src).mpr l), charge_sat]; rotate_left; exact le_trans (sat_le h) (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))); with_reducible rfl))

theorem deg_comap_of_mono (h : W.Reg B Y) (hf : (Arr.On (f)  (A)  (B))) (m : f.Mono)
    (k : W.Saturated B f.im) (l : Y ≤ (W.η.arr f).im) :
    W.deg A ((W.η.arr f).comap Y) = W.deg B Y := by
  have le : W.sat B Y ≤ f.im := by
    rwa [k.le_iff h.sat_le, h.eta_sat, W.η.cut_imT]
  rw [deg, h.sat_comap hf, W.charge.comap_mono_arr m, inf_eq_right.mpr le, charge_sat]

theorem deg_comap_of_epi (h : W.Reg B Y) (hf : (Arr.On (f)  (A)  (B))) (e : f.Epi) :
    W.deg A ((W.η.arr f).comap Y) = W.deg B Y + W.charge f.ker := by
  rw [deg, h.sat_comap hf, W.charge.comap, e.im, hf.tgt,
    inf_eq_right.mpr h.sat_le, charge_sat]

end Reg

theorem supermod (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) := by
  unfold deg
  rw [← W.charge.val, h.sat_inf k]
  exact add_le_add le_rfl (W.charge_le_deg (by exact sup_le (Reg.sat_le h) (Reg.sat_le k)) (h.eta_sup_sat k))

theorem map_balance (hf : (Arr.On (f)  (A)  (B))) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.charge (W.sat B Y ⊔ f.map (W.sat A X)) := by
  have eq := W.charge.gap_map f (show W.sat A X ≤ _ by exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A)))) (W.sat B Y)
  rw [W.charge.gap_eq_sup, sup_comm, Charge.gap] at eq
  unfold deg
  rw [h.sat_inf (k.comap h.bundle hf), k.sat_comap hf]
  exact (sub_eq_sub_iff_add_eq_add.mp eq.symm).trans (add_comm ..)

theorem eta_sup_map_sat (hf : (Arr.On (f)  (A)  (B))) (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat B Y ⊔ f.map (W.sat A X)) = Y ⊔ (W.η.arr f).map X := by
  rw [W.η.cut_sup, k.eta_sat, h.eta_map_sat hf.src]

theorem map_supermod (hf : (Arr.On (f)  (A)  (B))) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B (Y ⊔ (W.η.arr f).map X) := by
  rw [W.map_balance hf h k]
  exact add_le_add le_rfl (W.charge_le_deg (by exact sup_le (Reg.sat_le k) (le_trans (Arr.map_le_full f (sat W A X)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))))) (W.eta_sup_map_sat hf h k))

theorem deg_ker_im (hf : (Arr.On (f)  (A)  (B))) (b : W.Bundle B) :
    W.d A ≤ W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im := by
  have eq : W.charge f.im + W.charge f.ker = W.d A := by
    rw [← hf.src]; exact W.charge.arr_add_ker f
  rw [← eq, deg, b.sat_ker hf, add_comm]
  exact add_le_add le_rfl (W.charge_le_deg (by exact le_trans (Arr.im_le_full f) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B)))) (W.η.cut_imT f))

end Conjectures.Bsd.SeedC03.Coh
end
-- C03.Coh.Plus
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

theorem deg_exact {D : W.C.Ob} (hf : (Arr.On (f)  (A)  (B))) (hg : (Arr.On (g)  (B)  (D)))
    (e : Exact f g) (m : f.Mono) (h : W.Reg B X) :
    W.deg B X ≤ W.deg A ((W.η.arr f).comap X) + W.deg D ((W.η.arr g).map X) := by
  have le := W.charge_le_deg (show _ ≤ D.full by exact le_trans (Arr.map_le_full g (sat W B X)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full D) (And.right (Iff.mp Arr.on_iff hg))) (le_refl (Ob.full D)))) (h.eta_map_sat hg.src)
  apply le_trans _ (add_le_add le_rfl le)
  rw [deg, deg, h.sat_comap hf, W.charge.comap_mono_arr m, e.eq, inf_comm, add_comm]
  exact (W.charge.map g (by exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => Ob.full B ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hg))) (le_refl (Ob.full B))))).ge

variable {W}

theorem Saturated.box (h : W.Saturated A U) (k : W.Saturated B V) :
    W.Saturated ((HasPlus.plus (A)  (B))) (A.box B U V) := by
  rw [Ob.box_eq]
  exact (h.comap (by exact Iff.mpr Arr.on_iff ⟨Ob.src_fst A B, Ob.tgt_fst A B⟩)).inf (k.comap (by exact Iff.mpr Arr.on_iff ⟨Ob.src_snd A B, Ob.tgt_snd A B⟩))

theorem Bundle.saturated_graph (h : W.Bundle B) (hf : (Arr.On (f)  (A)  (B))) :
    W.Saturated ((HasPlus.plus (A)  (B))) f.graph := by
  rw [Arr.graph_eq_ker]; exact h.saturated_ker (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_copair f (-Ob.id (Arr.tgt f))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src (-Ob.id (Arr.tgt f)))) (And.left (Iff.mp Arr.on_iff hf))) (congrArg (fun x => HasPlus.plus A x) (Eq.trans (Arr.src_neg (Ob.id (Arr.tgt f))) (Eq.trans (Ob.src_id (Arr.tgt f)) (And.right (Iff.mp Arr.on_iff hf)))))), Eq.trans (Arr.tgt_copair f (-Ob.id (Arr.tgt f))) (And.right (Iff.mp Arr.on_iff hf))⟩)

namespace Reg

theorem left (h : W.Reg ((HasPlus.plus (A)  (B))) X) : W.Bundle A := (W.bundle_plus.mp h.bundle).1

theorem right (h : W.Reg ((HasPlus.plus (A)  (B))) X) : W.Bundle B := (W.bundle_plus.mp h.bundle).2

variable [W.Strict]

theorem le_plus (h : W.Reg ((HasPlus.plus (A)  (B))) X) :
    X ≤ ((HasPlus.plus (W.η.ob A)  (W.η.ob B))).full := by
  rw [← W.η.ob_plusT]; exact h.le

theorem eta_box_sat (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (A.box B (W.sat A X) (W.sat B Y)) = (W.η.ob A).box (W.η.ob B) X Y := by
  (focus (rewrite [W.η.cut_boxT, h.eta_sat, k.eta_sat]; rotate_left; exact sat_le h; exact sat_le k; with_reducible rfl))

theorem box (h : W.Reg A X) (k : W.Reg B Y) :
    W.Reg ((HasPlus.plus (A)  (B))) ((W.η.ob A).box (W.η.ob B) X Y) :=
  (h.bundle.plus k.bundle).reg_of_eq (by exact Ob.box_le_full A B (sat W A X) (sat W B Y)) (h.eta_box_sat k)

theorem sat_box (h : W.Reg A X) (k : W.Reg B Y) :
    W.sat ((HasPlus.plus (A)  (B))) ((W.η.ob A).box (W.η.ob B) X Y) = A.box B (W.sat A X) (W.sat B Y) :=
  (h.saturated.box k.saturated).sat_eq (h.eta_box_sat k)

theorem deg_box (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg ((HasPlus.plus (A)  (B))) ((W.η.ob A).box (W.η.ob B) X Y) = W.deg A X + W.deg B Y := by
  (focus (rewrite [deg, h.sat_box k, W.charge.box, W.charge_sat, W.charge_sat]; rotate_left; exact sat_le h; exact sat_le k; with_reducible rfl))

theorem map_fst (h : W.Reg ((HasPlus.plus (A)  (B))) X) :
    W.Reg A (((W.η.ob A).fst (W.η.ob B)).map X) := by
  rw [← W.η.arr_fstT]; exact h.map h.left (by exact Iff.mpr Arr.on_iff ⟨Ob.src_fst A B, Ob.tgt_fst A B⟩)

theorem comap_inl (h : W.Reg ((HasPlus.plus (A)  (B))) X) :
    W.Reg A (((W.η.ob A).inl (W.η.ob B)).comap X) := by
  rw [← W.η.arr_inlT]; exact h.comap h.left (by exact Iff.mpr Arr.on_iff ⟨Ob.src_inl A B, Ob.tgt_inl A B⟩)

theorem deg_le_inr_fst (h : W.Reg ((HasPlus.plus (A)  (B))) X) :
    W.deg ((HasPlus.plus (A)  (B))) X ≤
      W.deg B (((W.η.ob A).inr (W.η.ob B)).comap X) +
        W.deg A (((W.η.ob A).fst (W.η.ob B)).map X) := by
  rw [← W.η.arr_fstT, ← W.η.arr_inrT]
  exact W.deg_exact (by exact Iff.mpr Arr.on_iff ⟨Ob.src_inr A B, Ob.tgt_inr A B⟩) (by exact Iff.mpr Arr.on_iff ⟨Ob.src_fst A B, Ob.tgt_fst A B⟩) (A.shortExact_inr_fst B).toExact (by exact Ob.mono_inr A B) h

theorem map_snd (h : W.Reg ((HasPlus.plus (A)  (B))) X) :
    W.Reg B (((W.η.ob A).snd (W.η.ob B)).map X) := by
  rw [← W.η.arr_sndT]; exact h.map h.right (by exact Iff.mpr Arr.on_iff ⟨Ob.src_snd A B, Ob.tgt_snd A B⟩)

theorem comap_inr (h : W.Reg ((HasPlus.plus (A)  (B))) X) :
    W.Reg B (((W.η.ob A).inr (W.η.ob B)).comap X) := by
  rw [← W.η.arr_inrT]; exact h.comap h.right (by exact Iff.mpr Arr.on_iff ⟨Ob.src_inr A B, Ob.tgt_inr A B⟩)

theorem deg_le_inl_snd (h : W.Reg ((HasPlus.plus (A)  (B))) X) :
    W.deg ((HasPlus.plus (A)  (B))) X ≤
      W.deg A (((W.η.ob A).inl (W.η.ob B)).comap X) +
        W.deg B (((W.η.ob A).snd (W.η.ob B)).map X) := by
  rw [← W.η.arr_sndT, ← W.η.arr_inlT]
  exact W.deg_exact (by exact Iff.mpr Arr.on_iff ⟨Ob.src_inl A B, Ob.tgt_inl A B⟩) (by exact Iff.mpr Arr.on_iff ⟨Ob.src_snd A B, Ob.tgt_snd A B⟩) (A.shortExact_inl_snd B).toExact (by exact Ob.mono_inl A B) h

theorem map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.Reg ((HasPlus.plus (A)  (B))) (((W.η.ob A).inl (W.η.ob B)).map X) := by
  rw [← Ob.box_bot_right]; exact h.box b.reg_bot

theorem sat_map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.sat ((HasPlus.plus (A)  (B))) (((W.η.ob A).inl (W.η.ob B)).map X) =
      (A.inl B).map (W.sat A X) := by
  rw [← Ob.box_bot_right, h.sat_box b.reg_bot, b.sat_bot, Ob.box_bot_right]

theorem deg_map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.deg ((HasPlus.plus (A)  (B))) (((W.η.ob A).inl (W.η.ob B)).map X) = W.deg A X := by
  rw [← Ob.box_bot_right, h.deg_box b.reg_bot, b.deg_bot, add_zero]

theorem comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.Reg ((HasPlus.plus (A)  (B))) (((W.η.ob A).fst (W.η.ob B)).comap X) := by
  rw [← Ob.box_full_right]; exact h.box b.reg_full

theorem sat_comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.sat ((HasPlus.plus (A)  (B))) (((W.η.ob A).fst (W.η.ob B)).comap X) =
      (A.fst B).comap (W.sat A X) := by
  rw [← Ob.box_full_right, h.sat_box b.reg_full, W.sat_full, Ob.box_full_right]

theorem deg_comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.deg ((HasPlus.plus (A)  (B))) (((W.η.ob A).fst (W.η.ob B)).comap X) = W.deg A X + W.d B := by
  rw [← Ob.box_full_right, h.deg_box b.reg_full, W.deg_full]

theorem map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.Reg ((HasPlus.plus (A)  (B))) (((W.η.ob A).inr (W.η.ob B)).map X) := by
  rw [← Ob.box_bot_left]; exact b.reg_bot.box h

theorem sat_map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.sat ((HasPlus.plus (A)  (B))) (((W.η.ob A).inr (W.η.ob B)).map X) =
      (A.inr B).map (W.sat B X) := by
  rw [← Ob.box_bot_left, b.reg_bot.sat_box h, b.sat_bot, Ob.box_bot_left]

theorem deg_map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.deg ((HasPlus.plus (A)  (B))) (((W.η.ob A).inr (W.η.ob B)).map X) = W.deg B X := by
  rw [← Ob.box_bot_left, b.reg_bot.deg_box h, b.deg_bot, zero_add]

theorem comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.Reg ((HasPlus.plus (A)  (B))) (((W.η.ob A).snd (W.η.ob B)).comap X) := by
  rw [← Ob.box_full_left]; exact b.reg_full.box h

theorem sat_comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.sat ((HasPlus.plus (A)  (B))) (((W.η.ob A).snd (W.η.ob B)).comap X) =
      (A.snd B).comap (W.sat B X) := by
  rw [← Ob.box_full_left, b.reg_full.sat_box h, W.sat_full, Ob.box_full_left]

theorem deg_comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.deg ((HasPlus.plus (A)  (B))) (((W.η.ob A).snd (W.η.ob B)).comap X) = W.deg B X + W.d A := by
  rw [← Ob.box_full_left, b.reg_full.deg_box h, W.deg_full, add_comm]

end Reg

variable (W) [W.Strict]

theorem reg_box_iff (x : X ≤ (W.η.ob A).full) (y : Y ≤ (W.η.ob B).full) :
    W.Reg ((HasPlus.plus (A)  (B))) ((W.η.ob A).box (W.η.ob B) X Y) ↔ W.Reg A X ∧ W.Reg B Y := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => h.1.box h.2⟩
  · simpa only [Ob.map_fst_box, inf_eq_left.mpr x] using h.map_fst
  · simpa only [Ob.map_snd_box, inf_eq_left.mpr y] using h.map_snd

theorem reg_graph (hf : (Arr.On (f)  (A)  (B))) (a : W.Bundle A) (b : W.Bundle B) :
    W.Reg ((HasPlus.plus (A)  (B))) (W.η.arr f).graph :=
  (a.plus b).reg_of_eq hf.graph_le_full (W.η.cut_graphT f)

theorem sat_graph (hf : (Arr.On (f)  (A)  (B))) (b : W.Bundle B) :
    W.sat ((HasPlus.plus (A)  (B))) (W.η.arr f).graph = f.graph :=
  (b.saturated_graph hf).sat_eq (W.η.cut_graphT f)

theorem deg_graph (hf : (Arr.On (f)  (A)  (B))) (b : W.Bundle B) :
    W.deg ((HasPlus.plus (A)  (B))) (W.η.arr f).graph = W.d A := by
  rw [deg, W.sat_graph hf b, W.charge.graph, W.charge_obj, hf.src]

end Conjectures.Bsd.SeedC03.Coh
end
-- C03.Coh.Interval
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

@[simp] theorem src_inc (A X) : (W.inc A X).src = W.pre A X :=
  A.src_incl _

@[simp] theorem tgt_inc (A X) : (W.inc A X).tgt = A :=
  A.tgt_incl _

@[simp] theorem src_proj (A X) : (W.proj A X).src = A :=
  A.src_proj _

@[simp] theorem tgt_proj (A X) : (W.proj A X).tgt = W.post A X :=
  A.tgt_proj _

theorem inc_on (A X) : (Arr.On (W.inc A X)  (W.pre A X)  (A)) := by exact Iff.mpr Arr.on_iff ⟨src_inc W A X, tgt_inc W A X⟩

theorem proj_on (A X) : (Arr.On (W.proj A X)  (A)  (W.post A X)) := by exact Iff.mpr Arr.on_iff ⟨src_proj W A X, tgt_proj W A X⟩

theorem shortExact (A X) : ShortExact (W.inc A X) (W.proj A X) :=
  A.shortExact _

@[simp] theorem mono_inc (A X) : (W.inc A X).Mono :=
  A.mono_incl _

@[simp] theorem epi_proj (A X) : (W.proj A X).Epi :=
  A.epi_proj _

theorem Bundle.pre {W : Coh} {A} (h : W.Bundle A) (X) :
    W.Bundle (W.pre A X) := h.sub _

namespace Reg
variable {W} (h : W.Reg A X)
include h

theorem im_inc : (W.inc A X).im = W.sat A X :=
  Ob.im_incl h.sat_le

theorem ker_proj : (W.proj A X).ker = W.sat A X :=
  Ob.ker_proj h.sat_le

theorem saturated_inc : W.Saturated A (W.inc A X).im := by
  rw [h.im_inc]; exact h.saturated

theorem bundle_pre : W.Bundle (W.pre A X) :=
  h.bundle.pre X

theorem bundle_post : W.Bundle (W.post A X) :=
  h.saturated.bundle

theorem d_pre : W.d (W.pre A X) = W.deg A X :=
  W.d_sub h.sat_le

theorem d_post : W.d (W.post A X) = W.d A - W.deg A X :=
  W.d_quot h.sat_le

theorem r_pre : W.r (W.pre A X) = len X := by
  rw [pre, W.r_sub h.sat_le, h.eta_sat]

theorem r_post : W.r (W.post A X) = W.r A - len X := by
  rw [post, W.r_quot h.sat_le, h.eta_sat]

variable [W.Strict]

theorem eta_pre :
    W.η.ob (W.pre A X) = (W.η.ob A).sub X := by
  rw [pre, W.η.ob_subT h.sat_le, h.eta_sat]

theorem eta_post :
    W.η.ob (W.post A X) = (W.η.ob A).quot X := by
  rw [post, W.η.ob_quotT h.sat_le, h.eta_sat]

theorem eta_inc :
    W.η.arr (W.inc A X) = (W.η.ob A).incl X := by
  rw [inc, W.η.arr_inclT h.sat_le, h.eta_sat]

theorem eta_proj :
    W.η.arr (W.proj A X) = (W.η.ob A).proj X := by
  rw [proj, W.η.arr_projT h.sat_le, h.eta_sat]

theorem reg_incl_map (k : W.Reg (W.pre A X) Y) :
    W.Reg A (((W.η.ob A).incl X).map Y) := by
  rw [← h.eta_inc]
  exact k.map h.bundle (W.inc_on A X)

theorem reg_incl_comap (k : W.Reg A Y) :
    W.Reg (W.pre A X) (((W.η.ob A).incl X).comap Y) := by
  rw [← h.eta_inc]
  exact k.comap h.bundle_pre (W.inc_on A X)

theorem sat_incl_map (k : W.Reg (W.pre A X) Y) :
    W.sat A (((W.η.ob A).incl X).map Y) = (W.inc A X).map (W.sat (W.pre A X) Y) := by
  rw [← h.eta_inc]
  exact k.sat_map_of_mono (W.inc_on A X) (W.mono_inc ..) h.saturated_inc

theorem sat_incl_comap (k : W.Reg A Y) :
    W.sat (W.pre A X) (((W.η.ob A).incl X).comap Y) = (W.inc A X).comap (W.sat A Y) := by
  rw [← h.eta_inc]
  exact k.sat_comap (W.inc_on A X)

theorem deg_incl_map (k : W.Reg (W.pre A X) Y) :
    W.deg A (((W.η.ob A).incl X).map Y) = W.deg (W.pre A X) Y := by
  rw [← h.eta_inc]
  exact k.deg_map_of_mono (W.inc_on A X) (W.mono_inc ..) h.saturated_inc

theorem deg_incl_comap_inf (k : W.Reg A Y) :
    W.deg (W.pre A X) (((W.η.ob A).incl X).comap Y) = W.deg A (X ⊓ Y) := by
  rw [← h.deg_incl_map (h.reg_incl_comap k), Arr.map_comap, Ob.im_incl h.le]

theorem deg_incl_comap (k : W.Reg A Y) (l : Y ≤ X) :
    W.deg (W.pre A X) (((W.η.ob A).incl X).comap Y) = W.deg A Y := by
  rw [h.deg_incl_comap_inf k, inf_eq_right.mpr l]

theorem le_pre (k : W.Reg (W.pre A X) Y) : Y ≤ ((W.η.ob A).sub X).full := by
  rw [← h.eta_pre]
  exact k.le

theorem reg_incl_map_iff (y : Y ≤ ((W.η.ob A).sub X).full) :
    W.Reg A (((W.η.ob A).incl X).map Y) ↔ W.Reg (W.pre A X) Y := by
  refine ⟨fun k => ?_, h.reg_incl_map⟩
  have := h.reg_incl_comap k
  rwa [((W.η.ob A).mono_incl X).comap_map (by exact le_trans y (Eq.mpr (congrArg (fun x => Ob.full (Ob.sub (Map.ob (η W) A) X) ≤ Ob.full x) (Ob.src_incl (Map.ob (η W) A) X)) (le_refl (Ob.full (Ob.sub (Map.ob (η W) A) X)))))] at this

theorem reg_incl_comap_iff (l : Y ≤ X) :
    W.Reg (W.pre A X) (((W.η.ob A).incl X).comap Y) ↔ W.Reg A Y := by
  refine ⟨fun k => ?_, h.reg_incl_comap⟩
  have := h.reg_incl_map k
  rwa [Arr.map_comap, Ob.im_incl h.le, inf_eq_right.mpr l] at this

theorem reg_proj_map (k : W.Reg A Y) :
    W.Reg (W.post A X) (((W.η.ob A).proj X).map Y) := by
  rw [← h.eta_proj]
  exact k.map h.bundle_post (W.proj_on A X)

theorem reg_proj_comap (k : W.Reg (W.post A X) Y) :
    W.Reg A (((W.η.ob A).proj X).comap Y) := by
  rw [← h.eta_proj]
  exact k.comap h.bundle (W.proj_on A X)

theorem sat_proj_map (k : W.Reg A Y) (l : X ≤ Y) :
    W.sat (W.post A X) (((W.η.ob A).proj X).map Y) = (W.proj A X).map (W.sat A Y) := by
  rw [← h.eta_proj]
  apply k.sat_map_of_epi (W.proj_on A X) (W.epi_proj ..)
  rwa [h.eta_proj, Ob.ker_proj h.le]

theorem sat_proj_comap (k : W.Reg (W.post A X) Y) :
    W.sat A (((W.η.ob A).proj X).comap Y) = (W.proj A X).comap (W.sat (W.post A X) Y) := by
  rw [← h.eta_proj]
  exact k.sat_comap (W.proj_on A X)

theorem deg_proj_comap (k : W.Reg (W.post A X) Y) :
    W.deg A (((W.η.ob A).proj X).comap Y) = W.deg A X + W.deg (W.post A X) Y := by
  rw [← h.eta_proj, k.deg_comap_of_epi (W.proj_on A X) (W.epi_proj ..),
    h.ker_proj, W.charge_sat, add_comm]

theorem deg_proj_map_sup (k : W.Reg A Y) :
    W.deg (W.post A X) (((W.η.ob A).proj X).map Y) = W.deg A (X ⊔ Y) - W.deg A X := by
  rw [eq_sub_iff_add_eq, add_comm, ← h.deg_proj_comap (h.reg_proj_map k), Arr.comap_map,
    Ob.ker_proj h.le, Ob.src_proj, inf_eq_left.mpr k.le]

theorem deg_proj_map (k : W.Reg A Y) (l : X ≤ Y) :
    W.deg (W.post A X) (((W.η.ob A).proj X).map Y) = W.deg A Y - W.deg A X := by
  rw [h.deg_proj_map_sup k, sup_eq_right.mpr l]

theorem le_post (k : W.Reg (W.post A X) Y) : Y ≤ ((W.η.ob A).quot X).full := by
  rw [← h.eta_post]
  exact k.le

theorem reg_proj_comap_iff (y : Y ≤ ((W.η.ob A).quot X).full) :
    W.Reg A (((W.η.ob A).proj X).comap Y) ↔ W.Reg (W.post A X) Y := by
  refine ⟨fun k => ?_, h.reg_proj_comap⟩
  have := h.reg_proj_map k
  rwa [((W.η.ob A).epi_proj X).map_comap (by exact le_trans y (Eq.mpr (congrArg (fun x => Ob.full (Ob.quot (Map.ob (η W) A) X) ≤ Ob.full x) (Ob.tgt_proj (Map.ob (η W) A) X)) (le_refl (Ob.full (Ob.quot (Map.ob (η W) A) X)))))] at this

theorem reg_proj_map_iff (l : X ≤ Y) (y : Y ≤ (W.η.ob A).full) :
    W.Reg (W.post A X) (((W.η.ob A).proj X).map Y) ↔ W.Reg A Y := by
  refine ⟨fun k => ?_, h.reg_proj_map⟩
  have := h.reg_proj_comap k
  rwa [Arr.comap_map, Ob.ker_proj h.le, Ob.src_proj, inf_eq_left.mpr y,
    sup_eq_right.mpr l] at this

end Reg

section
variable [W.Strict]

theorem pre_full (A) : W.pre A (W.η.ob A).full = A := by
  rw [pre, sat_full, Ob.sub_full]

theorem post_full (A) : W.post A (W.η.ob A).full = 0 := by
  rw [post, sat_full, Ob.quot_full]

theorem inc_full (A) : W.inc A (W.η.ob A).full = A.id := by
  rw [inc, sat_full, Ob.incl_full]

theorem proj_full (A) : W.proj A (W.η.ob A).full = A.zero 0 := by
  rw [proj, sat_full, Ob.proj_full]

namespace Bundle
variable {W}

theorem pre_bot (a : W.Bundle A) : W.pre A ⊥ = 0 := by
  rw [Coh.pre, a.sat_bot, Ob.sub_bot]

theorem post_bot (a : W.Bundle A) : W.post A ⊥ = A := by
  rw [post, a.sat_bot, Ob.quot_bot]

theorem inc_bot (a : W.Bundle A) : W.inc A ⊥ = (0 : W.C.Ob).zero A := by
  rw [inc, a.sat_bot, Ob.incl_bot]

theorem proj_bot (a : W.Bundle A) : W.proj A ⊥ = A.id := by
  rw [proj, a.sat_bot, Ob.proj_bot]

end Bundle
end

noncomputable def preMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.subMap (W.sat f.src X) (W.sat f.tgt Y)

noncomputable def postMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.quotMap (W.sat f.src X) (W.sat f.tgt Y)

@[simp] theorem src_preMap (f X Y) : (W.preMap f X Y).src = W.pre f.src X :=
  f.src_subMap ..

@[simp] theorem tgt_preMap (f X Y) : (W.preMap f X Y).tgt = W.pre f.tgt Y :=
  f.tgt_subMap ..

@[simp] theorem src_postMap (f X Y) : (W.postMap f X Y).src = W.post f.src X :=
  f.src_quotMap ..

@[simp] theorem tgt_postMap (f X Y) : (W.postMap f X Y).tgt = W.post f.tgt Y :=
  f.tgt_quotMap ..

theorem preMap_on (hf : (Arr.On (f)  (A)  (B))) (X Y) : (Arr.On (W.preMap f X Y)  (W.pre A X)  (W.pre B Y)) :=
  by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_preMap W f X Y) (congrArg (fun x => pre W x X) (And.left (Iff.mp Arr.on_iff hf))), Eq.trans (tgt_preMap W f X Y) (congrArg (fun x => pre W x Y) (And.right (Iff.mp Arr.on_iff hf)))⟩

theorem postMap_on (hf : (Arr.On (f)  (A)  (B))) (X Y) : (Arr.On (W.postMap f X Y)  (W.post A X)  (W.post B Y)) :=
  by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_postMap W f X Y) (congrArg (fun x => post W x X) (And.left (Iff.mp Arr.on_iff hf))), Eq.trans (tgt_postMap W f X Y) (congrArg (fun x => post W x Y) (And.right (Iff.mp Arr.on_iff hf)))⟩

section
variable (hf : (Arr.On (f)  (A)  (B))) (h : W.Reg A X) (k : W.Reg B Y)
variable (l : (W.η.arr f).map X ≤ Y)
include hf h k l

theorem inc_preMap : (Arr.comp (W.inc B Y)  (W.preMap f X Y)) = (Arr.comp (f)  (W.inc A X)) := by
  rw [preMap, hf.src, hf.tgt]
  exact hf.incl_subMap (h.map_sat_le k hf l)

theorem postMap_proj : (Arr.comp (W.postMap f X Y)  (W.proj A X)) = (Arr.comp (W.proj B Y)  (f)) := by
  rw [postMap, hf.src, hf.tgt]
  exact hf.quotMap_proj (h.map_sat_le k hf l)

theorem mono_preMap (m : f.Mono) : (W.preMap f X Y).Mono := by
  rw [preMap, hf.src, hf.tgt]
  exact m.subMap (h.map_sat_le k hf l)

theorem epi_postMap (e : f.Epi) : (W.postMap f X Y).Epi := by
  rw [postMap, hf.src, hf.tgt]
  exact e.quotMap (h.map_sat_le k hf l)

theorem eta_preMap [W.Strict] : W.η.arr (W.preMap f X Y) = (W.η.arr f).subMap X Y := by
  (focus (rewrite [preMap, hf.src, hf.tgt, W.η.arr_subMapT (h.map_sat_le k hf l), h.eta_sat, k.eta_sat]; rotate_left; exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))); exact le_trans (Reg.sat_le k) (Eq.mpr (congrArg (fun x => Ob.full B ≤ Ob.full x) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))); with_reducible rfl))

theorem eta_postMap [W.Strict] : W.η.arr (W.postMap f X Y) = (W.η.arr f).quotMap X Y := by
  (focus (rewrite [postMap, hf.src, hf.tgt, W.η.arr_quotMapT (h.map_sat_le k hf l), h.eta_sat, k.eta_sat]; rotate_left; exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))); exact le_trans (Reg.sat_le k) (Eq.mpr (congrArg (fun x => Ob.full B ≤ Ob.full x) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))); with_reducible rfl))

end

theorem preMap_id (A : W.C.Ob) (X) : W.preMap A.id X X = (W.pre A X).id :=
  Arr.subMap_id ..

theorem postMap_id (A : W.C.Ob) (X) : W.postMap A.id X X = (W.post A X).id :=
  Arr.quotMap_id ..

section
variable {D : W.C.Ob} {Z : W.G.Cut}
variable (hf : (Arr.On (f)  (A)  (B))) (hg : (Arr.On (g)  (B)  (D)))
variable (h : W.Reg A X) (k : W.Reg B Y) (t : W.Reg D Z)
variable (l : (W.η.arr f).map X ≤ Y) (m : (W.η.arr g).map Y ≤ Z)
include hf hg h k t l m

theorem preMap_comp :
    W.preMap ((Arr.comp (g)  (f))) X Z = (Arr.comp (W.preMap g Y Z)  (W.preMap f X Y)) := by
  simp only [preMap, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src, hg.tgt]
  exact Arr.subMap_comp (by exact Eq.trans (And.right (Iff.mp Arr.on_iff hf)) (Eq.symm (And.left (Iff.mp Arr.on_iff hg)))) (h.map_sat_le k hf l) (k.map_sat_le t hg m)

theorem postMap_comp :
    W.postMap ((Arr.comp (g)  (f))) X Z = (Arr.comp (W.postMap g Y Z)  (W.postMap f X Y)) := by
  simp only [postMap, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src, hg.tgt]
  exact Arr.quotMap_comp (by exact Eq.trans (And.right (Iff.mp Arr.on_iff hf)) (Eq.symm (And.left (Iff.mp Arr.on_iff hg)))) (h.map_sat_le k hf l) (k.map_sat_le t hg m)

end

end Conjectures.Bsd.SeedC03.Coh
end
