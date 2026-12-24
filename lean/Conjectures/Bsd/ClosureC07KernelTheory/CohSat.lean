import Conjectures.Bsd.ClosureC07KernelTheory.LocalTheory

/-!
Saturation, degree, supermodularity, coprime reductions, and loss/defect
helpers for `Conjectures.Bsd.ClosureC07KernelTheory`.

Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
- `Cat/Length/Basic.lean`, `Cat/ImageAdd.lean` (selected lemmas)
- `C03/Coh/Basic.lean`, `C03/Coh/Saturation.lean`
- `C03/Loc/Coprime.lean`
- `C03/Loc/Loss/{Defs,Basic,Generic,CRT,Defect,Sum,Equality,Interval}.lean`
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07KernelAux

open Filter Topology Set
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### Selected Charge / Length / ImageAdd lemmas -/

section LengthExt
variable {C : Sheet} {f g : C.Arr} {U V : C.Cut} {X Y : C.Ob}

theorem map_neg_arr (f : C.Arr) (U : C.Cut) : (-f).map U = f.map U := by
  refine le_antisymm ?_ ?_
  · exact Arr.map_le_iff.mpr fun _ hx => (f.map U).neg_mem (f.mem_map_of_mem hx)
  · exact Arr.map_le_iff.mpr fun _ hx => Cut.neg_mem_iff.mp ((-f).mem_map_of_mem hx)

theorem comap_neg_arr (f : C.Arr) (U : C.Cut) : (-f).comap U = f.comap U := by
  apply Cut.ext; intro x
  rw [Arr.mem_comap, Arr.mem_comap, Arr.src_neg, Arr.neg_apply, Cut.neg_mem_iff]

theorem map_add_le (f g : C.Arr) (U : C.Cut) :
    (f + g).map U ≤ f.map U ⊔ g.map U :=
  Arr.map_le_iff.mpr fun _ hx =>
    cut_add_mem_sup (f.mem_map_of_mem hx) (f.tgt.id_mem_of_mem
      (g.mem_map_of_mem (f.src.id_mem_of_mem hx)))

theorem charge_arr_add_ker (q : C.Charge) (f : C.Arr) :
    q.arr f + q f.ker = q.obj f.src := by
  have h := q.map f (U := f.src.full) le_rfl
  rw [inf_eq_right.mpr f.ker_le_full] at h
  exact h

theorem charge_map_eq_gap (q : C.Charge) (h : U ≤ f.src.full) :
    q (f.map U) = q.gap U f.ker :=
  eq_sub_of_add_eq (by simpa [inf_eq_right.mpr h] using q.map f h)

theorem charge_gap_eq_sup (q : C.Charge) (U V : C.Cut) :
    q.gap U V = q (U ⊔ V) - q V := by
  unfold Charge.gap; linarith [q.val U V]

theorem charge_gap_map (q : C.Charge) (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    q.gap (f.map U) V = q.gap U (f.comap V) := by
  rw [Charge.gap, ← Arr.map_inf_comap, charge_map_eq_gap q h,
    charge_map_eq_gap q (inf_le_left.trans h)]
  unfold Charge.gap
  rw [inf_assoc, inf_eq_right.mpr (f.ker_le_comap V)]
  abel

theorem charge_comap (q : C.Charge) (f : C.Arr) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) + q f.ker := by
  simpa [Arr.map_comap, inf_eq_right.mpr (f.ker_le_comap V)] using
    (q.map f (f.comap_le_full V)).symm

theorem charge_map_mono_arr (q : C.Charge) (m : f.Mono) (h : U ≤ f.src.full) :
    q (f.map U) = q U := by
  have hm := q.map f h
  rw [m.ker, inf_bot_eq, q.zero, add_zero] at hm
  exact hm

theorem charge_comap_mono_arr (q : C.Charge) (m : f.Mono) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) := by
  rw [charge_comap, m.ker, q.zero, add_zero]

theorem charge_arr_epi (q : C.Charge) (e : f.Epi) : q.arr f = q.obj f.tgt := by
  rw [Charge.arr, e.im, Charge.obj]

theorem charge_arr_comp_mono (q : C.Charge) (m : g.Mono) (h : f.tgt = g.src) :
    q.arr (Arr.comp g f) = q.arr f := by
  rw [Charge.arr, Arr.im_comp, charge_map_mono_arr q m (h ▸ f.im_le_full)]
  rfl

theorem charge_arr_comp_epi (q : C.Charge) (e : f.Epi) (h : f.tgt = g.src) :
    q.arr (Arr.comp g f) = q.arr g := by
  rw [Charge.arr, e.im_comp h]
  rfl

theorem charge_map_proj [C.Coker] (q : C.Charge) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    q ((X.proj U).map V) = q.gap V U := by
  rw [charge_map_eq_gap q (by rw [Ob.src_proj]; exact hv), Ob.ker_proj hu]

theorem charge_obj_quot [C.Coker] (q : C.Charge) (hu : U ≤ X.full) :
    q.obj (X.quot U) = q.obj X - q U := by
  have h := eq_sub_of_add_eq (charge_arr_add_ker q (X.proj U))
  rw [charge_arr_epi q (X.epi_proj U), Ob.src_proj, Ob.ker_proj hu] at h
  exact h

variable [C.Length]

theorem len_map_eq_gap (h : U ≤ f.src.full) : len (f.map U) = gap U f.ker :=
  charge_map_eq_gap (Sheet.Length.charge C) h

theorem len_add_ker (f : C.Arr) : len f + len f.ker = f.src.rk :=
  charge_arr_add_ker (Sheet.Length.charge C) f

theorem gap_map_eq (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    gap (f.map U) V = gap U (f.comap V) :=
  charge_gap_map (Sheet.Length.charge C) f h V

theorem len_comap_eq (f : C.Arr) (V : C.Cut) :
    len (f.comap V) = len (f.im ⊓ V) + len f.ker :=
  charge_comap (Sheet.Length.charge C) f V

theorem mono_len_map (m : f.Mono) (h : U ≤ f.src.full) : len (f.map U) = len U :=
  charge_map_mono_arr (Sheet.Length.charge C) m h

theorem mono_len_eq (m : f.Mono) : len f = f.src.rk :=
  mono_len_map m le_rfl

theorem epi_len_eq (e : f.Epi) : len f = f.tgt.rk :=
  charge_arr_epi (Sheet.Length.charge C) e

theorem mono_len_comp (m : g.Mono) (h : f.tgt = g.src) : len (Arr.comp g f) = len f :=
  charge_arr_comp_mono (Sheet.Length.charge C) m h

theorem epi_len_comp (e : f.Epi) (h : f.tgt = g.src) : len (Arr.comp g f) = len g :=
  charge_arr_comp_epi (Sheet.Length.charge C) e h

theorem len_map_le (f : C.Arr) (U : C.Cut) : len (f.map U) ≤ len U := by
  rw [← Arr.map_inf_src, len_map_eq_gap inf_le_right, gap_eq]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (len_mono inf_le_left)

theorem len_le_src (f : C.Arr) : len f ≤ f.src.rk := len_map_le f _
theorem len_le_tgt (f : C.Arr) : len f ≤ f.tgt.rk := len_mono f.im_le_full

theorem gap_map_le (f : C.Arr) (U V : C.Cut) :
    gap (f.map U) (f.map V) ≤ gap U V := by
  rw [← f.map_inf_src U, gap_map_eq f inf_le_right]
  refine le_trans ?_ (gap_inf_right_le U V f.src.full)
  exact gap_anti_right _ (Arr.map_le_iff_inf_le_comap.mp le_rfl)

theorem gap_comap_le (f : C.Arr) (U V : C.Cut) :
    gap (f.comap U) (f.comap V) ≤ gap U V := by
  rw [← gap_map_eq f (Arr.comap_le_full ..), Arr.map_comap]
  exact gap_mono_left inf_le_right _

theorem dist_comap_le (f : C.Arr) (U V : C.Cut) :
    dist (f.comap U) (f.comap V) ≤ dist U V := by
  have h1 := gap_comap_le f U V
  have h2 := gap_comap_le f V U
  exact by linarith [show dist (f.comap U) (f.comap V) = gap (f.comap U) (f.comap V) + gap (f.comap V) (f.comap U) from rfl, show dist U V = gap U V + gap V U from rfl]

variable [C.Ranked]

theorem mono_of_rk_le_len (h : f.src.rk ≤ len f) : f.Mono := by
  rw [← len_add_ker, add_le_iff_nonpos_right] at h
  exact Cut.len_eq_zero.mp (le_antisymm h (Cut.len_nonneg _))

theorem epi_of_rk_le_len (h : f.tgt.rk ≤ len f) : f.Epi :=
  eq_of_len_eq f.im_le_full (le_antisymm (len_le_tgt f) h)

theorem mono_iff_len : f.Mono ↔ len f = f.src.rk :=
  ⟨mono_len_eq, fun h => mono_of_rk_le_len h.ge⟩

theorem epi_iff_len : f.Epi ↔ len f = f.tgt.rk :=
  ⟨epi_len_eq, fun h => epi_of_rk_le_len h.ge⟩

theorem mono_iso_of_rk_le (m : f.Mono) (h : f.tgt.rk ≤ f.src.rk) : f.Iso :=
  ⟨m, epi_of_rk_le_len (mono_len_eq m ▸ h)⟩

theorem epi_iso_of_rk_le (e : f.Epi) (h : f.src.rk ≤ f.tgt.rk) : f.Iso :=
  ⟨mono_of_rk_le_len (epi_len_eq e ▸ h), e⟩

end LengthExt

/-! ### Coh basics, Saturation, Degree, Supermodularity -/

private theorem cut_le_fullT {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) : F.cut U ≤ (F.ob X).full :=
  (cut_mono F hu).trans_eq (cut_fullT F X)

private theorem cut_supT {C D : Sheet} (F : C.Map D) [F.PP] (U V : C.Cut) :
    F.cut (U ⊔ V) = F.cut U ⊔ F.cut V :=
  Map.PP.sup (F := F) U V

private theorem cut_infT {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {X : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  Map.PP.inf (F := F) U V (dom_all F X) hu hv

private theorem shortExact_arrT {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {f g : C.Arr} (h : ShortExact f g) : ShortExact (F.arr f) (F.arr g) :=
  ⟨⟨by rw [F.tgt_arr, F.src_arr, h.mid], by rw [← cut_imT, ← cut_kerT, h.eq]⟩,
   mono_arrT F h.mono, epi_arrT F h.epi⟩

private theorem iso_arrT {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {f : C.Arr} (hf : f.Iso) : (F.arr f).Iso :=
  ⟨mono_arrT F hf.1, epi_arrT F hf.2⟩

private theorem cut_mul_le_mul_left {C : Sheet} [C.Tensor] [C.Rectangle]
    {U V W : C.Cut} (h : U ≤ V) : U * W ≤ V * W := by
  have he : U ⊔ V = V := sup_eq_right.mpr h
  have := congrArg (· * W) he
  rw [Rectangle.sup_mul] at this
  exact le_sup_left.trans_eq this

private theorem cut_mul_le_mul_right {C : Sheet} [C.Tensor] [C.Rectangle]
    {U V W : C.Cut} (h : U ≤ V) : W * U ≤ W * V := by
  have he : U ⊔ V = V := sup_eq_right.mpr h
  have := congrArg (W * ·) he
  rw [Rectangle.mul_sup] at this
  exact le_sup_left.trans_eq this

section CohSat
variable {W : Coh} [W.Strict] {A B D : W.C.Ob} {U V : W.C.Cut} {X Y Z : W.G.Cut} {f g : W.C.Arr}

theorem r_plus (A B : W.C.Ob) : W.r (A.plus B) = W.r A + W.r B := by
  have h := shortExact_inl_snd A B
  have hη := shortExact_arrT W.η h
  have hc := Charge.shortExact (Sheet.Length.charge W.G) hη
  rw [Charge.obj, Charge.obj, Charge.obj, W.η.tgt_arr, W.η.src_arr, W.η.tgt_arr,
      tgt_inl, src_inl, tgt_snd] at hc
  exact hc

theorem d_plus (A B : W.C.Ob) : W.d (A.plus B) = W.d A + W.d B :=
  charge_obj_plus W.charge A B

theorem r_iso (hf : Arr.On f A B) (hi : f.Iso) : W.r A = W.r B := by
  have hi' := iso_arrT W.η hi
  have hc := Charge.obj_iso (Sheet.Length.charge W.G) hi'
  rw [Charge.obj, Charge.obj, W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt] at hc
  exact hc

theorem d_iso (hf : Arr.On f A B) (hi : f.Iso) : W.d A = W.d B := by
  have := Charge.obj_iso W.charge hi
  change W.charge A.full = W.charge B.full
  simpa [Charge.obj, hf.src, hf.tgt] using this

theorem charge_lt_coh (l : U < V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U < W.charge V := by
  have u := l.le.trans h
  have ne : (A.proj U).map V ≠ ⊥ := by
    rw [Ne, Arr.map_eq_bot_iff (by rw [Ob.src_proj]; exact h), Ob.ker_proj u]
    exact l.not_ge
  have eq : W.η.cut ((A.proj U).map V) = ⊥ := by
    rw [cut_mapT W.η (by rw [Ob.src_proj]; exact h), ← e,
      ← cut_mapT W.η (by rw [Ob.src_proj]; exact u), Ob.map_proj_self, cut_botT W.η]
  have pos := charge_pos W ((A.proj U).map_le_full V) eq ne
  rwa [charge_map_proj W.charge u h, Charge.gap, inf_eq_right.mpr l.le, sub_pos] at pos

theorem charge_le_coh (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U ≤ W.charge V := by
  rcases l.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (charge_lt_coh lt h e).le

theorem eq_of_charge_le_coh (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V)
    (h' : W.charge V ≤ W.charge U) : U = V :=
  l.eq_or_lt.resolve_right fun lt => h'.not_gt (charge_lt_coh lt h e)

theorem bundle_le_ker (h : W.Bundle B) (ht : f.tgt = B) (u : U ≤ f.src.full)
    (e : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  rw [← Arr.map_eq_bot_iff u]
  apply (W.bundle_iff B).mp h (ht ▸ f.map_le_full U)
  rwa [cut_mapT W.η u, Arr.map_eq_bot_iff (by rw [W.η.src_arr]; exact cut_le_fullT W.η u)]

theorem sat_le_iff (h : W.Saturated A U) (v : V ≤ A.full) :
    V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨fun k => cut_mono W.η k, fun e => ?_⟩
  rw [← Ob.ker_proj h.le]
  exact bundle_le_ker h.bundle rfl (by rw [Ob.src_proj]; exact v)
    (by rwa [← cut_kerT W.η, Ob.ker_proj h.le])

theorem saturated_of_le (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) : W.Saturated A U := by
  refine ⟨u, (W.bundle_iff _).mpr ?_⟩
  intro V v e
  have hv' : V ≤ (A.proj U).tgt.full := by rw [Ob.tgt_proj]; exact v
  rw [← (A.epi_proj U).map_comap hv', Arr.map_eq_bot_iff (Arr.comap_le_full _ _), Ob.ker_proj u]
  apply h (by have hc := (A.proj U).comap_le_full V; rwa [Ob.src_proj] at hc)
  rw [cut_comapT W.η hv', e, Arr.comap_bot, ← cut_kerT W.η, Ob.ker_proj u]

theorem saturated_full (A : W.C.Ob) : W.Saturated A A.full :=
  saturated_of_le le_rfl fun _ h _ => h

theorem saturated_bot_iff : W.Saturated A ⊥ ↔ W.Bundle A := by
  have hp : A.proj ⊥ = A.id := StrictZero.proj_bot A
  have hq : A.quot ⊥ = A := by change (A.proj ⊥).tgt = A; rw [hp, Ob.tgt_id]
  constructor
  · intro h; exact hq ▸ h.bundle
  · intro h; exact ⟨bot_le, hq.symm ▸ h⟩

theorem exists_saturated (u : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := by
  obtain ⟨T, t, e, b⟩ := W.exists_torsion (A.quot U)
  have h : W.Saturated (A.quot U) T := ⟨t, b⟩
  refine ⟨(A.proj U).comap T, ?_, ?_⟩
  · refine saturated_of_le (by have hc := (A.proj U).comap_le_full T; rwa [Ob.src_proj] at hc) fun V v ev => ?_
    have hv' : (A.proj U).map V ≤ (A.quot U).full := (A.proj U).map_le_full V
    rw [← Arr.map_le_iff_le_comap (by rw [Ob.src_proj]; exact v)]
    refine (sat_le_iff h hv').mpr ?_
    have ht' : T ≤ (A.proj U).tgt.full := by rw [Ob.tgt_proj]; exact t
    rw [cut_mapT W.η (by rw [Ob.src_proj]; exact v)]
    rw [cut_comapT W.η ht'] at ev
    exact (Arr.map_le_iff_le_comap (by rw [W.η.src_arr, Ob.src_proj]; exact cut_le_fullT W.η v)).mpr ev
  · have ht' : T ≤ (A.proj U).tgt.full := by rw [Ob.tgt_proj]; exact t
    rw [cut_comapT W.η ht', e, Arr.comap_bot, ← cut_kerT W.η, Ob.ker_proj u]

theorem sat_of_cut_coh (u : U ≤ A.full) :
    W.Saturated A (W.sat A (W.η.cut U)) ∧ W.η.cut (W.sat A (W.η.cut U)) = W.η.cut U :=
  Classical.epsilon_spec (exists_saturated u)

theorem sat_eq_coh (h : W.Saturated A U) (e : W.η.cut U = X) : W.sat A X = U := by
  subst X
  obtain ⟨k, l⟩ := sat_of_cut_coh h.le
  exact le_antisymm ((sat_le_iff h k.le).mpr l.le) ((sat_le_iff k h.le).mpr l.ge)

theorem sat_full (A : W.C.Ob) : W.sat A (W.η.ob A).full = A.full :=
  sat_eq_coh (saturated_full A) (cut_fullT W.η A)

theorem bundle_sat_bot (h : W.Bundle A) : W.sat A ⊥ = ⊥ :=
  sat_eq_coh (saturated_bot_iff.mpr h) (cut_botT W.η)

theorem deg_full (A : W.C.Ob) : W.deg A (W.η.ob A).full = W.d A := by
  rw [Coh.deg, sat_full]; rfl

theorem bundle_deg_bot (h : W.Bundle A) : W.deg A ⊥ = 0 := by
  rw [Coh.deg, bundle_sat_bot h, W.charge.zero]

theorem charge_le_deg (u : U ≤ A.full) (e : W.η.cut U = X) : W.charge U ≤ W.deg A X := by
  subst X
  have hs := sat_of_cut_coh u
  have le : U ≤ W.sat A (W.η.cut U) := (sat_le_iff hs.1 u).mpr hs.2.ge
  exact charge_le_coh le hs.1.le hs.2.symm

theorem sat_comap_eq (h : W.Saturated B V) (hf : Arr.On f A B) :
    W.Saturated A (f.comap V) := by
  refine saturated_of_le (by rw [← hf.src]; exact f.comap_le_full V) fun U u e => ?_
  rw [← Arr.map_le_iff_le_comap (by rw [hf.src]; exact u)]
  refine (sat_le_iff h (by rw [← hf.tgt]; exact f.map_le_full U)).mpr ?_
  rw [cut_mapT W.η (by rw [hf.src]; exact u)]
  refine (Arr.map_le_iff_le_comap (by rw [W.η.src_arr, hf.src]; exact cut_le_fullT W.η u)).mpr ?_
  rwa [← cut_comapT W.η (by rw [hf.tgt]; exact h.le)]

theorem sat_inf_eq (h : W.Saturated A U) (k : W.Saturated A V) :
    W.Saturated A (U ⊓ V) := by
  refine saturated_of_le (inf_le_left.trans h.le) fun Z z e => ?_
  rw [cut_infT W.η h.le k.le, le_inf_iff, ← sat_le_iff h z, ← sat_le_iff k z, ← le_inf_iff] at e
  exact e

theorem sat_map_of_epi (h : W.Saturated A U) (hf : Arr.On f A B) (e : f.Epi) (l : f.ker ≤ U) :
    W.Saturated B (f.map U) := by
  refine saturated_of_le (by rw [← hf.tgt]; exact f.map_le_full U) fun V v ev => ?_
  have hv' : V ≤ f.im := by rw [e.im, hf.tgt]; exact v
  rw [← Arr.map_comap_of_le hv']
  apply f.map_mono
  refine (sat_le_iff h (by rw [← hf.src]; exact f.comap_le_full V)).mpr ?_
  rw [cut_comapT W.η (by rw [hf.tgt]; exact v)]
  refine (W.η.arr f).comap_mono ev |>.trans ?_
  rw [← cut_comapT W.η (f.map_le_full U), Arr.comap_map_of_le l]
  rw [hf.src]; exact h.le

theorem sat_map_of_iso (h : W.Saturated A U) (hf : Arr.On f A B) (hi : f.Iso) :
    W.Saturated B (f.map U) :=
  sat_map_of_epi h hf hi.epi (by rw [hi.mono.ker]; exact bot_le)

theorem bundle_reg (h : W.Bundle A) (u : U ≤ A.full) : W.Reg A (W.η.cut U) :=
  ⟨⟨h, cut_le_fullT W.η u⟩, U, u, rfl⟩

theorem bundle_reg_of_eq (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = X) :
    W.Reg A X := e ▸ bundle_reg h u

theorem bundle_reg_bot (h : W.Bundle A) : W.Reg A ⊥ :=
  bundle_reg_of_eq h bot_le (cut_botT W.η)

theorem bundle_reg_full (h : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  bundle_reg_of_eq h le_rfl (cut_fullT W.η A)

theorem bundle_reg_im (h : W.Bundle B) (t : f.tgt = B) : W.Reg B (W.η.arr f).im :=
  bundle_reg_of_eq h (t ▸ f.im_le_full) (cut_imT W.η f)

theorem bundle_reg_ker (h : W.Bundle A) (s : f.src = A) : W.Reg A (W.η.arr f).ker :=
  bundle_reg_of_eq h (s ▸ f.ker_le_full) (cut_kerT W.η f)

theorem reg_saturated (h : W.Reg A X) : W.Saturated A (W.sat A X) := by
  obtain ⟨_, u, rfl⟩ := h.lift; exact (sat_of_cut_coh u).1

theorem reg_eta_sat (h : W.Reg A X) : W.η.cut (W.sat A X) = X := by
  obtain ⟨_, u, rfl⟩ := h.lift; exact (sat_of_cut_coh u).2

theorem reg_sat_le (h : W.Reg A X) : W.sat A X ≤ A.full := (reg_saturated h).le

theorem reg_inf (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) :=
  bundle_reg_of_eq h.bundle (inf_le_left.trans (reg_sat_le h))
    (by rw [cut_infT W.η (reg_sat_le h) (reg_sat_le k), reg_eta_sat h, reg_eta_sat k])

theorem reg_sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y :=
  sat_eq_coh (sat_inf_eq (reg_saturated h) (reg_saturated k))
    (by rw [cut_infT W.η (reg_sat_le h) (reg_sat_le k), reg_eta_sat h, reg_eta_sat k])

theorem reg_sup (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊔ Y) :=
  bundle_reg_of_eq h.bundle (sup_le (reg_sat_le h) (reg_sat_le k))
    (by rw [cut_supT W.η, reg_eta_sat h, reg_eta_sat k])

theorem reg_eta_map_sat (h : W.Reg A X) (s : f.src = A) :
    W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map X := by
  rw [cut_mapT W.η (by rw [s]; exact reg_sat_le h), reg_eta_sat h]

theorem reg_map (h : W.Reg A X) (hb : W.Bundle B) (hf : Arr.On f A B) :
    W.Reg B ((W.η.arr f).map X) :=
  bundle_reg_of_eq hb (hf.tgt ▸ f.map_le_full _) (reg_eta_map_sat h hf.src)

theorem reg_eta_comap_sat (k : W.Reg B Y) (t : f.tgt = B) :
    W.η.cut (f.comap (W.sat B Y)) = (W.η.arr f).comap Y := by
  rw [cut_comapT W.η (by rw [t]; exact reg_sat_le k), reg_eta_sat k]

theorem reg_comap (k : W.Reg B Y) (ha : W.Bundle A) (hf : Arr.On f A B) :
    W.Reg A ((W.η.arr f).comap Y) :=
  bundle_reg_of_eq ha (hf.src ▸ f.comap_le_full _) (reg_eta_comap_sat k hf.tgt)

theorem reg_sat_comap (k : W.Reg B Y) (hf : Arr.On f A B) :
    W.sat A ((W.η.arr f).comap Y) = f.comap (W.sat B Y) :=
  sat_eq_coh (sat_comap_eq (reg_saturated k) hf) (reg_eta_comap_sat k hf.tgt)

theorem reg_deg_map_of_iso (h : W.Reg A X) (hf : Arr.On f A B) (hi : f.Iso) :
    W.deg B ((W.η.arr f).map X) = W.deg A X := by
  have hs := sat_eq_coh (sat_map_of_iso (reg_saturated h) hf hi) (reg_eta_map_sat h hf.src)
  rw [Coh.deg, hs, charge_map_mono_arr W.charge hi.mono (by rw [hf.src]; exact reg_sat_le h)]
  rfl

theorem supermod_coh (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) := by
  unfold Coh.deg
  rw [← W.charge.val, reg_sat_inf h k]
  exact add_le_add le_rfl (charge_le_deg (sup_le (reg_sat_le h) (reg_sat_le k))
    (by rw [cut_supT W.η, reg_eta_sat h, reg_eta_sat k]))

theorem map_balance (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.charge (W.sat B Y ⊔ f.map (W.sat A X)) := by
  obtain ⟨rfl, rfl⟩ := hf
  have eq := charge_gap_map W.charge f (reg_sat_le h) (W.sat f.tgt Y)
  rw [charge_gap_eq_sup, sup_comm, Charge.gap] at eq
  unfold Coh.deg
  rw [reg_sat_inf h (reg_comap k h.bundle ⟨rfl, rfl⟩), reg_sat_comap k ⟨rfl, rfl⟩]
  exact (sub_eq_sub_iff_add_eq_add.mp eq.symm).trans (add_comm ..)

theorem eta_sup_map_sat (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat B Y ⊔ f.map (W.sat A X)) = Y ⊔ (W.η.arr f).map X := by
  rw [cut_supT W.η, reg_eta_sat k, reg_eta_map_sat h hf.src]

theorem map_supermod_coh (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B (Y ⊔ (W.η.arr f).map X) := by
  rw [map_balance hf h k]
  exact add_le_add le_rfl (charge_le_deg
    (sup_le (reg_sat_le k) (hf.tgt ▸ f.map_le_full _)) (eta_sup_map_sat hf h k))

theorem bundle_sat_ker (hb : W.Bundle B) (hf : Arr.On f A B) :
    W.sat A (W.η.arr f).ker = f.ker := by
  have hs : W.Saturated A f.ker := by
    simpa [Arr.comap_bot] using sat_comap_eq (saturated_bot_iff.mpr hb) hf
  exact sat_eq_coh hs (cut_kerT W.η f)

theorem deg_ker_im (hf : Arr.On f A B) (hb : W.Bundle B) :
    W.d A ≤ W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im := by
  have eq : W.charge f.im + W.charge f.ker = W.d A := by
    rw [← hf.src]; exact charge_arr_add_ker W.charge f
  rw [← eq, Coh.deg, bundle_sat_ker hb hf, add_comm]
  exact add_le_add le_rfl (charge_le_deg (by rw [← hf.tgt]; exact f.im_le_full) (cut_imT W.η f))

theorem d_mono_coh (hf : Arr.On f A B) (m : f.Mono) (e : (W.η.arr f).Epi) :
    W.d A ≤ W.d B := by
  rw [← d_im W hf.src m]
  exact charge_le_coh (hf.tgt ▸ f.im_le_full) le_rfl
    (by rw [cut_imT W.η f, cut_fullT W.η B, e.im, W.η.tgt_arr, hf.tgt])

theorem iso_of_mono_coh (hf : Arr.On f A B) (m : f.Mono) (e : (W.η.arr f).Epi)
    (h : W.d B ≤ W.d A) : f.Iso := by
  rw [← d_im W hf.src m] at h
  refine ⟨m, ?_⟩
  rw [Arr.Epi, hf.tgt]
  exact eq_of_charge_le_coh (hf.tgt ▸ f.im_le_full) le_rfl
    (by rw [cut_imT W.η f, cut_fullT W.η B, e.im, W.η.tgt_arr, hf.tgt]) h

/-! ### Loss, CutLoss, QDeg, Defect, CutDefect, TotalDefect -/

def cohLoss (W : Coh) (f : W.C.Arr) : ℝ :=
  W.deg f.src (W.η.arr f).ker + W.deg f.tgt (W.η.arr f).im - W.d f.src

def cohCutLoss (W : Coh) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  W.deg f.src (X ⊓ (W.η.arr f).comap Y)
    + W.deg f.tgt ((W.η.arr f).map X ⊔ Y)
    - W.deg f.src X - W.deg f.tgt Y

def cohQdeg (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : ℝ :=
  W.d A - W.deg A X

def cohDefect (W : Coh) (v : W.Place) (h : ℝ) (f : W.C.Arr) : ℝ :=
  v.weight * h * len (W.η.arr f) - W.charge (v.redArr h f).im

def cohCutDefect (W : Coh) (v : W.Place) (h : ℝ) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  v.weight * h * gap ((W.η.arr f).map X) Y
    - W.charge.gap ((v.redArr h f).map (v.spec h f.src X)) (v.spec h f.tgt Y)

def cohTotalCutDefect (W : Coh) (v : W.Place) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), cohCutDefect W v h f X Y

theorem cohLoss_eq (hf : Arr.On f A B) :
    cohLoss W f = W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im - W.d A := by
  rw [cohLoss, hf.src, hf.tgt]

theorem cohCutLoss_eq (hf : Arr.On f A B) (X Y : W.G.Cut) :
    cohCutLoss W f X Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B ((W.η.arr f).map X ⊔ Y) -
        W.deg A X - W.deg B Y := by
  rw [cohCutLoss, hf.src, hf.tgt]

theorem cohLoss_eq_sub (hf : Arr.On f A B) (hb : W.Bundle B) :
    cohLoss W f = W.deg B (W.η.arr f).im - W.charge f.im := by
  have e : W.charge f.im + W.charge f.ker = W.d A := hf.src ▸ charge_arr_add_ker W.charge f
  rw [cohLoss_eq hf, Coh.deg, bundle_sat_ker hb hf, ← e]; abel

theorem cohLoss_nonneg (hf : Arr.On f A B) (hb : W.Bundle B) : 0 ≤ cohLoss W f := by
  rw [cohLoss_eq hf]; exact sub_nonneg.mpr (deg_ker_im hf hb)

theorem cohLoss_of_eta_epi (hf : Arr.On f A B) (he : (W.η.arr f).Epi) :
    cohLoss W f = W.deg A (W.η.arr f).ker + W.d B - W.d A := by
  rw [cohLoss_eq hf, he.im, W.η.tgt_arr, hf.tgt, deg_full]

theorem cohCutLoss_nonneg (hf : Arr.On f A B) (hx : W.Reg A X) (hy : W.Reg B Y) :
    0 ≤ cohCutLoss W f X Y := by
  rw [cohCutLoss_eq hf, sup_comm, sub_sub]
  exact sub_nonneg.mpr (map_supermod_coh hf hx hy)

theorem cohCutLoss_eq_sub (hf : Arr.On f A B) (hx : W.Reg A X) (hy : W.Reg B Y) :
    cohCutLoss W f X Y =
      W.deg B ((W.η.arr f).map X ⊔ Y) - W.charge (f.map (W.sat A X) ⊔ W.sat B Y) := by
  rw [cohCutLoss_eq hf, sub_sub, map_balance hf hx hy, sup_comm (f.map _)]
  abel

theorem cohCutLoss_full_bot (hf : Arr.On f A B) (hb : W.Bundle B) :
    cohCutLoss W f (W.η.ob A).full ⊥ = cohLoss W f := by
  rw [cohCutLoss_eq hf, bundle_deg_bot hb, deg_full, sub_zero, Arr.comap_bot,
    Arr.map_full (by rw [W.η.src_arr, hf.src]), sup_bot_eq,
    inf_of_le_right (by rw [← hf.src, ← W.η.src_arr f]; exact (W.η.arr f).ker_le_full),
    cohLoss_eq hf]

theorem cohCutLoss_split (h : Y ≤ Z) (h' : Z ≤ (W.η.arr f).map X ⊔ Y) :
    cohCutLoss W f X Y =
      cohCutLoss W f (X ⊓ (W.η.arr f).comap Z) Y + cohCutLoss W f X Z := by
  have hm : (W.η.arr f).map X ⊔ Z = (W.η.arr f).map X ⊔ Y :=
    le_antisymm (sup_le le_sup_left h') (sup_le_sup_left h _)
  unfold cohCutLoss
  rw [inf_assoc, inf_of_le_right ((W.η.arr f).comap_mono h), hm, Arr.map_inf_comap,
    inf_comm _ Z, inf_sup_assoc_of_le _ h, inf_of_le_left h']
  abel

theorem cohCutLoss_le_of_split (hf : Arr.On f A B)
    (hx : W.Reg A X) (hy : W.Reg B Y) (hy' : W.Reg B Z)
    (h : Y ≤ Z) (h' : Z ≤ (W.η.arr f).map X ⊔ Y) :
    cohCutLoss W f X Z ≤ cohCutLoss W f X Y := by
  rw [cohCutLoss_split h h']
  exact le_add_of_nonneg_left (cohCutLoss_nonneg hf (reg_inf hx (reg_comap hy' hx.bundle hf)) hy)

theorem cohCutLoss_split' (h : Z ≤ X) (h' : X ⊓ (W.η.arr f).comap Y ≤ Z)
    (hx : Z ≤ (W.η.ob f.src).full) :
    cohCutLoss W f X Y =
      cohCutLoss W f Z Y + cohCutLoss W f X ((W.η.arr f).map Z ⊔ Y) := by
  rw [cohCutLoss_split (Z := (W.η.arr f).map Z ⊔ Y) le_sup_right
    (sup_le_sup ((W.η.arr f).map_mono h) le_rfl), sup_comm _ Y,
    Arr.comap_sup_map, W.η.src_arr, inf_of_le_left hx, ← inf_sup_assoc_of_le _ h,
    sup_of_le_right h']

theorem isogeny_mono (hf : W.Isogeny A B f) : f.Mono :=
  (W.bundle_iff A).mp hf.source (hf.on.src ▸ f.ker_le_full)
    ((cut_kerT W.η f).trans hf.generic.mono.ker)

theorem isogeny_r_eq (hf : W.Isogeny A B f) : W.r A = W.r B := by
  have hc := Charge.obj_iso (Sheet.Length.charge W.G) hf.generic
  rw [Charge.obj, Charge.obj, W.η.src_arr, W.η.tgt_arr, hf.on.src, hf.on.tgt] at hc
  exact hc

theorem isogeny_loss (hf : W.Isogeny A B f) : cohLoss W f = W.d B - W.d A := by
  rw [cohLoss_eq_sub hf.on hf.target, hf.generic.epi.im, W.η.tgt_arr, hf.on.tgt, deg_full,
    d_im W hf.on.src (isogeny_mono hf)]

theorem isogeny_deg_map_diff (hf : W.Isogeny A B f) (hx : W.Reg A X) :
    W.deg B ((W.η.arr f).map X) - W.deg A X = cohCutLoss W f X ⊥ := by
  rw [cohCutLoss_eq hf.on, Arr.comap_bot, hf.generic.mono.ker, inf_bot_eq, sup_bot_eq,
    bundle_deg_bot hx.bundle, bundle_deg_bot hf.target, zero_add, sub_zero]

theorem isogeny_deg_map_diff_sub (hf : W.Isogeny A B f)
    (hx : W.Reg A X) (hx' : W.Reg A Y) (le : X ≤ Y) :
    (W.deg B ((W.η.arr f).map Y) - W.deg A Y) -
      (W.deg B ((W.η.arr f).map X) - W.deg A X) =
      cohCutLoss W f Y ((W.η.arr f).map X) := by
  rw [isogeny_deg_map_diff hf hx', isogeny_deg_map_diff hf hx,
    cohCutLoss_split' le (by rw [Arr.comap_bot, hf.generic.mono.ker, inf_bot_eq]; exact bot_le)
      (by rw [hf.on.src]; exact hx.le), sup_bot_eq, add_sub_cancel_left]

/-! ### Place defect & CRT sum bound (requires `[W.Strict]`) -/

section PlaceLoss
variable {v w : W.Place} {h k : ℝ}

private theorem power_one_mul_eq (v : W.Place) (h : ℝ) (A : W.C.Ob) :
    v.power h A = v.power h 1 * A.full := by
  have := power_mul v h 1 A
  rwa [one_mul] at this

private theorem power_one_mul_le_cut (v : W.Place) (h : ℝ) {A : W.C.Ob} {U : W.C.Cut}
    (hu : U ≤ A.full) : v.power h 1 * U ≤ U := by
  have hp : v.power h 1 ≤ (1 : W.C.Ob).full := by
    have ht : (v.incoming h 1).tgt = 1 := by
      rw [Coh.Place.incoming, tgt_mul, (incl_on W _ 1).tgt, Ob.tgt_id, one_mul]
    have hi := (v.incoming h 1).im_le_full
    rwa [ht] at hi
  calc v.power h 1 * U ≤ (1 : W.C.Ob).full * U := cut_mul_le_mul_left hp
    _ = U := by rw [full_one, one_mul]

theorem coprime_crt (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (u : U ≤ A.full) :
    U ⊓ (v.reduce h A).ker ⊔ U ⊓ (w.reduce k A).ker = U := by
  have sup_mul : v.power h 1 * U ⊔ w.power k 1 * U = U := by
    rw [← Rectangle.sup_mul, c p q, full_one, one_mul]
  rw [(exact_reduce v h A).eq.symm, (exact_reduce w k A).eq.symm]
  change U ⊓ v.power h A ⊔ U ⊓ w.power k A = U
  rw [power_one_mul_eq v h A, power_one_mul_eq w k A]
  refine le_antisymm (sup_le inf_le_left inf_le_left) (sup_mul.symm.trans_le ?_)
  exact sup_le_sup
    (le_inf (power_one_mul_le_cut v h u) (cut_mul_le_mul_right u))
    (le_inf (power_one_mul_le_cut w k u) (cut_mul_le_mul_right u))

theorem sum_gap_map_le {ι : Type*} (s : Finset ι) (fs : ι → W.C.Arr)
    (hfs : ∀ i ∈ s, (fs i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (fs i).ker) ⊔ (J ⊓ (fs j).ker) = J)
    {K : W.C.Cut} (hX : U ≤ A.full) (hK : K ≤ U)
    (he : W.η.cut K = W.η.cut U)
    (hmap : ∀ i ∈ s, (fs i).map K ≤ (fs i).map V) :
    ∑ i ∈ s, W.charge.gap ((fs i).map U) ((fs i).map V)
      ≤ W.charge U - W.charge K := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (charge_le_coh hK hX he)
  | @insert i s hi ih =>
    let U' := U ⊓ (fs i).comap ((fs i).map V)
    have hi₁ := Finset.mem_insert_self i s
    have hIU : U ≤ (fs i).src.full := (hfs i hi₁).symm ▸ hX
    have hK' : K ≤ U' := le_inf hK
      ((Arr.map_le_iff_le_comap (hK.trans hIU)).mp (hmap i hi₁))
    have h' : U' ≤ U := inf_le_left
    have he' : W.η.cut K = W.η.cut U' :=
      le_antisymm (cut_mono W.η hK') ((cut_mono W.η h').trans he.ge)
    have hsame (j) (hj : j ∈ s) : (fs j).map U = (fs j).map U' := by
      refine le_antisymm ?_ ((fs j).map_mono h')
      have hj₁ : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : U ⊓ (fs i).ker ≤ U' := inf_le_inf_left _ ((fs i).ker_le_comap _)
      rw [← crt i hi₁ j hj₁ (by rintro rfl; exact hi hj) U hX, Arr.map_sup]
      exact sup_le ((fs j).map_mono hker)
        (((fs j).map_mono inf_le_right).trans (by rw [Arr.map_ker]; exact bot_le))
    have hsum := ih
      (fun j hj => hfs j (Finset.mem_insert_of_mem hj))
      (fun j hj m hm => crt j (Finset.mem_insert_of_mem hj) m (Finset.mem_insert_of_mem hm))
      (h'.trans hX) hK' he' (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, charge_gap_map W.charge (fs i) hIU]
    change W.charge U - W.charge U' + _ ≤ _
    rw [← sub_add_sub_cancel (W.charge U) (W.charge U') (W.charge K)]
    refine add_le_add le_rfl (le_trans ?_ hsum)
    exact le_of_eq (Finset.sum_congr rfl fun j hj => by rw [hsame j hj])

theorem spec_eq_reduce_reg (hr : W.Reg A X) (v : W.Place) (hp : 0 ≤ h) :
    v.spec h A X = (v.reduce h A).map (W.sat A X) := by
  rw [v.spec_reg hp hr, map_reduce v h (reg_sat_le hr)]
  rfl

private theorem redArr_incl_sat_mono (hr : W.Reg A X) (v : W.Place) (hp : 0 ≤ h) :
    (v.redArr h (A.incl (W.sat A X))).Mono := by
  let U := W.sat A X
  let B := A.sub U
  let Q := A.quot U
  let i := A.incl U
  let p := A.proj U
  have hi : Arr.On i B A := ⟨rfl, Ob.tgt_incl A U⟩
  have hpi : Arr.On p A Q := ⟨Ob.src_proj A U, rfl⟩
  have hb : W.Bundle B := bundle_of_mono hr.bundle hi (Ob.mono_incl (X := A) (U := U))
  have hq : W.Bundle Q := (reg_saturated hr).bundle
  have hex : Exact i p := ⟨by rw [Ob.tgt_incl, Ob.src_proj], by rw [Ob.im_incl (reg_sat_le hr), Ob.ker_proj (reg_sat_le hr)]⟩
  have hsh : Exact (v.shiftArr (-h) i) (v.shiftArr (-h) p) := (line_bundle v (-h)).flat hex |> fun e => by
    have hc (r : W.C.Arr) : v.shiftArr (-h) r = r * (v.line (-h)).id :=
      commute_of_apart (line_central (v.isLine (-h)) _) (line_central (v.isLine (-h)) _)
    rw [hc i, hc p]; exact e
  have hmi : (v.shiftArr (-h) i).Mono := by
    have hc : v.shiftArr (-h) i = i * (v.line (-h)).id :=
      commute_of_apart (line_central (v.isLine (-h)) _) (line_central (v.isLine (-h)) _)
    rw [hc]
    exact flat_mono_mul_id (line_bundle v (-h)).flat (Ob.mono_incl (X := A) (U := U))
  apply bot_unique
  intro y hy
  have hy' := Arr.mem_ker.mp hy
  have hye : y ∈ (v.reduce h B).im := by
    rw [epi_im_full (epi_reduce v h B), tgt_reduce]
    have h1 := hy'.1
    rwa [src_redArr, Ob.src_incl] at h1
  obtain ⟨b, hb_mem, rfl⟩ := Arr.mem_im.mp hye
  rw [src_reduce] at hb_mem
  have h0 : (v.reduce h A) (i b) = 0 := by
    have := congrArg (fun a : W.C.Arr => a.run b) (redArr_reduce v h hi)
    rw [Arr.comp_apply, Arr.comp_apply, hy'.2] at this
    exact this.symm
  have hib_ker : i b ∈ (v.reduce h A).ker :=
    Arr.mem_ker.mpr ⟨by rw [src_reduce, ← hi.tgt]; exact i.apply_mem b, h0⟩
  rw [← (exact_reduce v h A).eq] at hib_ker
  obtain ⟨a, ha_mem, hab⟩ := Arr.mem_im.mp hib_ker
  have hq0 : (v.incoming h Q) (v.shiftArr (-h) p a) = 0 := by
    have := congrArg (fun r : W.C.Arr => r.run a) (incoming_nat (h := h) v hpi)
    rw [Arr.comp_apply, Arr.comp_apply, hab, show p (i b) = 0 from by
      have : i b ∈ p.ker := hex.eq ▸ i.apply_mem_im b
      exact (Arr.mem_ker.mp this).2] at this
    exact this
  have hpa_ker : v.shiftArr (-h) p a = 0 := by
    have hm := mono_incoming v hp hq
    have hm_mem : v.shiftArr (-h) p a ∈ (v.incoming h Q).ker :=
      Arr.mem_ker.mpr ⟨by
        have ha1 := (v.shiftArr (-h) p).apply_mem a
        rw [Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, hpi.tgt] at ha1
        rw [Coh.Place.incoming, src_mul, (incl_on W _ 1).src, Ob.src_id]
        exact ha1, hq0⟩
    rw [hm] at hm_mem
    exact mem_cut_bot.mp hm_mem
  have ha_ker : a ∈ (v.shiftArr (-h) p).ker :=
    Arr.mem_ker.mpr ⟨by rw [Coh.Place.shiftArr, src_mul, Ob.src_id, hpi.src]; rwa [Coh.Place.incoming, src_mul, (incl_on W _ 1).src, Ob.src_id] at ha_mem, hpa_ker⟩
  rw [← hsh.eq] at ha_ker
  obtain ⟨b', _, hb'⟩ := Arr.mem_im.mp ha_ker
  have heq : i b = i (v.incoming h B b') := by
    rw [← hab, ← hb']
    exact congrArg (fun r : W.C.Arr => r.run b') (incoming_nat (h := h) v hi)
  have hb_eq : b = v.incoming h B b' := by
    have hmem_inc : v.incoming h B b' ∈ B.full := by
      have hm := (v.incoming h B).apply_mem b'
      rw [Coh.Place.incoming, tgt_mul, (incl_on W _ 1).tgt, Ob.tgt_id, one_mul] at hm
      exact hm
    have hd : b - v.incoming h B b' ∈ i.ker :=
      Arr.mem_ker.mpr ⟨B.full.sub_mem hb_mem hmem_inc, by rw [map_sub, heq, sub_self]⟩
    rw [Ob.mono_incl (X := A) (U := U)] at hd
    exact sub_eq_zero.mp (mem_cut_bot.mp hd)
  have hz : (v.reduce h B) b = 0 := by
    rw [hb_eq]
    have : v.incoming h B b' ∈ (v.reduce h B).ker :=
      (exact_reduce v h B).eq ▸ (v.incoming h B).apply_mem_im b'
    exact (Arr.mem_ker.mp this).2
  exact mem_cut_bot.mpr hz

private theorem reg_charge_spec (hr : W.Reg A X) (v : W.Place) (hp : 0 ≤ h) :
    W.charge (v.spec h A X) = v.weight * h * len X := by
  let U := W.sat A X
  let B := A.sub U
  let i := A.incl U
  have hi : Arr.On i B A := ⟨rfl, Ob.tgt_incl A U⟩
  have hb : W.Bundle B := bundle_of_mono hr.bundle hi (Ob.mono_incl (X := A) (U := U))
  have hm := redArr_incl_sat_mono hr v hp
  have him : (v.redArr h i).im = (v.reduce h A).map U := by
    rw [im_redArr v h hi.tgt, Ob.im_incl (reg_sat_le hr)]
  have hrB : W.r B = len X := by
    have m := mono_arrT W.η (Ob.mono_incl (X := A) (U := U))
    change (W.η.ob (A.sub U)).rk = len X
    rw [← Ob.src_incl A U, ← W.η.src_arr i, ← Arr.Mono.len_eq m,
        ← Arr.len_im, ← cut_imT W.η i, Ob.im_incl (reg_sat_le hr), reg_eta_sat hr]
  rw [spec_eq_reduce_reg hr v hp, ← him]
  have hc := W.charge.arr_mono hm
  rw [Charge.arr, Charge.obj, src_redArr, Ob.src_incl] at hc
  rw [hc]
  change W.d (v.red h B) = v.weight * h * len X
  rw [d_red v hp hb, hrB]

private theorem dom_charge_spec (v : W.Place) (p : 0 ≤ h) (d : v.Dom A X) :
    W.charge (v.spec h A X) = v.weight * h * len X := by
  rcases d.ok with ev | hr
  · exact ev.charge_spec p d.toHost
  · exact reg_charge_spec hr v p

private theorem dom_spec_le (v : W.Place) (p : 0 ≤ h) (d : v.Dom A X) :
    v.spec h A X ≤ (v.red h A).full := by
  rcases d.ok with ev | hr
  · exact ev.spec_le p d.toHost
  · rw [spec_eq_reduce_reg hr v p, ← tgt_reduce v h A]
    exact (v.reduce h A).map_le_full _

theorem cohCutDefect_eq (v : W.Place) (h : ℝ) (hf : Arr.On f A B) (X Y : W.G.Cut) :
    cohCutDefect W v h f X Y =
      v.weight * h * gap ((W.η.arr f).map X) Y
        - W.charge.gap ((v.redArr h f).map (v.spec h A X)) (v.spec h B Y) := by
  rw [cohCutDefect, hf.src, hf.tgt]

theorem cohCutDefect_eq_sup (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    cohCutDefect W v h f X Y =
      W.charge (v.spec h B ((W.η.arr f).map X ⊔ Y)) -
        W.charge ((v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y) := by
  have c : v.Dom B ((W.η.arr f).map X ⊔ Y) := by
    rcases a.ok with ev | ha
    · exact ev.dom ⟨b.bundle, sup_le (by rw [← hf.tgt, ← W.η.tgt_arr f]; exact (W.η.arr f).map_le_full X) b.le⟩
    · rcases b.ok with ev | hb
      · exact ev.dom ⟨b.bundle, sup_le (by rw [← hf.tgt, ← W.η.tgt_arr f]; exact (W.η.arr f).map_le_full X) b.le⟩
      · exact (reg_sup (reg_map ha b.bundle hf) hb).dom v
  rw [cohCutDefect_eq v h hf, gap_eq_sup, mul_sub, charge_gap_eq_sup,
    dom_charge_spec v p b, dom_charge_spec v p c]
  abel

theorem cohCutDefect_sup_le (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y ≤
      v.spec h B ((W.η.arr f).map X ⊔ Y) := by
  by_cases ev : v.Extended
  · have hm : W.Host B ((W.η.arr f).map X) :=
      ⟨b.bundle, by rw [← hf.tgt, ← W.η.tgt_arr f]; exact (W.η.arr f).map_le_full X⟩
    have hs : W.Host B ((W.η.arr f).map X ⊔ Y) := ⟨b.bundle, sup_le hm.le b.le⟩
    exact sup_le
      (ev.map_spec p a.toHost hs hf le_sup_left)
      (by
        have := ev.map_spec p b.toHost hs (id_on B) (by rw [arr_idT W.η, Ob.map_id, inf_eq_left.mpr b.le]; exact le_sup_right)
        rwa [redArr_id, Ob.map_id, inf_eq_left.mpr (ev.spec_le p b.toHost)] at this)
  · have ha : W.Reg A X := a.ok.resolve_left ev
    have hb : W.Reg B Y := b.ok.resolve_left ev
    have hr := reg_sup (reg_map ha hb.bundle hf) hb
    rw [spec_eq_reduce_reg hr v p, spec_eq_reduce_reg ha v p, spec_eq_reduce_reg hb v p,
        map_redArr_reduce v h hf, ← Arr.map_sup]
    refine Arr.map_mono _ ((sat_le_iff (reg_saturated hr) (sup_le (hf.tgt ▸ f.map_le_full _) (reg_sat_le hb))).mpr ?_)
    rw [reg_eta_sat hr, sup_comm, eta_sup_map_sat hf ha hb, sup_comm]

theorem cohCutDefect_nonneg (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) : 0 ≤ cohCutDefect W v h f X Y := by
  have c : v.Dom B ((W.η.arr f).map X ⊔ Y) := by
    rcases a.ok with ev | ha
    · exact ev.dom ⟨b.bundle, sup_le (by rw [← hf.tgt, ← W.η.tgt_arr f]; exact (W.η.arr f).map_le_full X) b.le⟩
    · rcases b.ok with ev | hb
      · exact ev.dom ⟨b.bundle, sup_le (by rw [← hf.tgt, ← W.η.tgt_arr f]; exact (W.η.arr f).map_le_full X) b.le⟩
      · exact (reg_sup (reg_map ha b.bundle hf) hb).dom v
  rw [cohCutDefect_eq_sup v p hf a b, sub_nonneg]
  exact charge_strict_mono_le (tor_strict (tor_red v p B))
    (dom_spec_le v p c) (cohCutDefect_sup_le v p hf a b)

theorem cohCutDefect_le (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (_a : v.Dom A X) (_b : v.Dom B Y) :
    cohCutDefect W v h f X Y ≤ v.weight * h * gap ((W.η.arr f).map X) Y := by
  rw [cohCutDefect_eq v h hf, Charge.gap, sub_le_self_iff, sub_nonneg]
  exact charge_strict_mono_le (tor_strict (tor_red v p B))
    (((v.redArr h f).map_le_full _).trans_eq (by rw [tgt_redArr, hf.tgt])) inf_le_left

private theorem dom_down_spec (v : W.Place) (p : 0 ≤ h) (le : h ≤ k) (d : v.Dom A X) :
    (v.down k h A).map (v.spec k A X) = v.spec h A X := by
  rcases d.ok with ev | hr
  · exact ev.down_spec p le d.toHost
  · rw [spec_eq_reduce_reg hr v (p.trans le), spec_eq_reduce_reg hr v p, Coh.Place.down,
        ← Arr.map_comp]
    have hcomp : Arr.comp (v.reduce h (v.red k A)) (v.reduce k A) = v.reduce h A := by
      have heq_ob : v.red h (v.red k A) = v.red h A := red_red_of_le v p le A
      rcases p.eq_or_lt with rfl | hpos
      · have z0 : v.red 0 A = 0 := red_zero v A
        have z1 : v.red 0 (v.red k A) = 0 := red_zero v (v.red k A)
        refine Arr.ext (by rw [Arr.src_comp, src_reduce, src_reduce])
          (by rw [Arr.tgt_comp, tgt_reduce, tgt_reduce, z0, z1]) fun x => ?_
        have h1 : (Arr.comp (v.reduce 0 (v.red k A)) (v.reduce k A)) x ∈ (0 : W.C.Ob).full := by
          have hm := (Arr.comp (v.reduce 0 (v.red k A)) (v.reduce k A)).apply_mem x
          rwa [Arr.tgt_comp, tgt_reduce, z1] at hm
        have h2 : (v.reduce 0 A) x ∈ (0 : W.C.Ob).full := by
          have hm := (v.reduce 0 A).apply_mem x
          rwa [tgt_reduce, z0] at hm
        rw [Ob.full_zero, mem_cut_bot] at h1 h2
        rw [h1, h2]
      · have hq_on : Arr.On (Arr.comp (v.reduce h (v.red k A)) (v.reduce k A)) A (v.red h A) :=
          ⟨by rw [Arr.src_comp, src_reduce], by rw [Arr.tgt_comp, tgt_reduce, heq_ob]⟩
        have hq_epi : (Arr.comp (v.reduce h (v.red k A)) (v.reduce k A)).Epi :=
          epi_comp (epi_reduce v h (v.red k A)) (epi_reduce v k A) (by rw [tgt_reduce, src_reduce])
        have hpow_map : v.power h (v.red k A) = (v.reduce k A).map (v.power h A) := by
          have nat := incoming_nat (h := h) v (reduce_on v k A)
          have he : (v.shiftArr (-h) (v.reduce k A)).Epi := by
            have hc : v.shiftArr (-h) (v.reduce k A) = v.reduce k A * (v.line (-h)).id :=
              commute_of_apart (line_central (v.isLine (-h)) _) (line_central (v.isLine (-h)) _)
            rw [hc]; exact RightExact.epi (v.line (-h)) (epi_reduce v k A)
          have h1 : (Arr.comp (v.incoming h (v.red k A)) (v.shiftArr (-h) (v.reduce k A))).im =
              v.power h (v.red k A) := by
            rw [Arr.im_comp, epi_im_full he,
                show (v.shiftArr (-h) (v.reduce k A)).tgt = (v.incoming h (v.red k A)).src by
                  rw [Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, tgt_reduce,
                      Coh.Place.incoming, src_mul, (incl_on W _ 1).src, Ob.src_id]]
            rfl
          rw [← h1, nat, Arr.im_comp]
          rfl
        have hq_ker : (Arr.comp (v.reduce h (v.red k A)) (v.reduce k A)).ker = v.power h A := by
          rw [Arr.ker_comp (by rw [tgt_reduce, src_reduce]),
              (exact_reduce v h (v.red k A)).eq.symm]
          change (v.reduce k A).comap (v.power h (v.red k A)) = v.power h A
          rw [hpow_map, Arr.comap_map_of_le (by
                rw [(exact_reduce v k A).eq.symm]
                exact power_anti v p le A) (by
                rw [src_reduce]
                have ht : (v.incoming h A).tgt = A := by
                  rw [Coh.Place.incoming, tgt_mul, (incl_on W _ 1).tgt, Ob.tgt_id, one_mul]
                have hi := (v.incoming h A).im_le_full
                rwa [ht] at hi)]
        have hq_eq := force_proj_tor W hq_on hq_epi hq_ker (tor_red v p A) fun nb => by
          have hrr := hasRoofRed_red v (p.trans le) hr.bundle hpos
          rw [heq_ob] at hrr
          rw [hrr, roof_red_bundle v (hpos.trans_le le) hr.bundle,
              roof_id hr.bundle, Arr.comp_id (by rw [Arr.src_comp, src_reduce])]
        exact hq_eq.trans (reduce_eq_proj v p A).symm
    rw [hcomp]

theorem cohCutDefect_mono (v : W.Place) (p : 0 ≤ h) (le : h ≤ k) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    cohCutDefect W v h f X Y ≤ cohCutDefect W v k f X Y := by
  have q := p.trans le
  have c : v.Dom B ((W.η.arr f).map X ⊔ Y) := by
    rcases a.ok with ev | ha
    · exact ev.dom ⟨b.bundle, sup_le (by rw [← hf.tgt, ← W.η.tgt_arr f]; exact (W.η.arr f).map_le_full X) b.le⟩
    · rcases b.ok with ev | hb
      · exact ev.dom ⟨b.bundle, sup_le (by rw [← hf.tgt, ← W.η.tgt_arr f]; exact (W.η.arr f).map_le_full X) b.le⟩
      · exact (reg_sup (reg_map ha b.bundle hf) hb).dom v
  have down_map : (v.down k h B).map ((v.redArr k f).map (v.spec k A X)) =
      (v.redArr h f).map (v.spec h A X) := by
    have t := redArr_reduce v h (redArr_on (h := k) v hf)
    rw [redArr_redArr_of_le v p le] at t
    rw [← dom_down_spec v p le a, Coh.Place.down, Coh.Place.down, ← Arr.map_comp, ← t, Arr.map_comp]
  rw [cohCutDefect_eq_sup v p hf a b, cohCutDefect_eq_sup v q hf a b,
    ← dom_down_spec v p le c, ← dom_down_spec v p le b, ← down_map, ← Arr.map_sup]
  rw [charge_map_eq_gap W.charge (by rw [Coh.Place.down, src_reduce]; exact dom_spec_le v q c),
    charge_map_eq_gap W.charge (by rw [Coh.Place.down, src_reduce]; exact (cohCutDefect_sup_le v q hf a b).trans (dom_spec_le v q c)),
    Charge.gap, Charge.gap, sub_sub_sub_comm, sub_le_self_iff, sub_nonneg]
  exact charge_strict_mono_le (tor_strict (tor_red v q B))
    (inf_le_left.trans (dom_spec_le v q c)) (inf_le_inf (cohCutDefect_sup_le v q hf a b) le_rfl)

theorem sum_cohCutDefect_le {ι : Type*} (s : Finset ι) (vs : ι → W.Place) (H : ι → ℝ)
    (c : (s : Set ι).Pairwise fun i j => (vs i).Coprime (vs j))
    (p : ∀ i ∈ s, 0 ≤ H i) (hf : Arr.On f A B) (a : W.Reg A X) (b : W.Reg B Y) :
    ∑ i ∈ s, cohCutDefect W (vs i) (H i) f X Y ≤ cohCutLoss W f X Y := by
  have r := reg_sup (reg_map a b.bundle hf) b
  rw [cohCutLoss_eq_sub hf a b, sup_comm (f.map _)]
  have heq : ∀ i ∈ s, cohCutDefect W (vs i) (H i) f X Y =
      W.charge (((vs i).reduce (H i) B).map (W.sat B ((W.η.arr f).map X ⊔ Y))) -
        W.charge (((vs i).reduce (H i) B).map (W.sat B Y ⊔ f.map (W.sat A X))) := by
    intro i hi
    rw [cohCutDefect_eq_sup (vs i) (p i hi) hf (a.dom (vs i)) (b.dom (vs i)),
      spec_eq_reduce_reg r (vs i) (p i hi), spec_eq_reduce_reg a (vs i) (p i hi),
      spec_eq_reduce_reg b (vs i) (p i hi), map_redArr_reduce (vs i) (H i) hf,
      Arr.map_sup, sup_comm (((vs i).reduce (H i) B).map (W.sat B Y))]
  rw [Finset.sum_congr rfl heq]
  have le : W.sat B Y ⊔ f.map (W.sat A X) ≤ W.sat B ((W.η.arr f).map X ⊔ Y) := by
    refine (sat_le_iff (reg_saturated r) (sup_le (reg_sat_le b) (hf.tgt ▸ f.map_le_full _))).mpr ?_
    rw [reg_eta_sat r, eta_sup_map_sat hf a b, sup_comm]
  have gap_eq (i) (hi : i ∈ s) :
      W.charge (((vs i).reduce (H i) B).map (W.sat B ((W.η.arr f).map X ⊔ Y))) -
        W.charge (((vs i).reduce (H i) B).map (W.sat B Y ⊔ f.map (W.sat A X))) =
      W.charge.gap (((vs i).reduce (H i) B).map (W.sat B ((W.η.arr f).map X ⊔ Y)))
        (((vs i).reduce (H i) B).map (W.sat B Y ⊔ f.map (W.sat A X))) := by
    rw [Charge.gap, inf_of_le_right (Arr.map_mono _ le)]
  rw [Finset.sum_congr rfl gap_eq]
  exact sum_gap_map_le s (fun i => (vs i).reduce (H i) B) (fun i _ => src_reduce (vs i) (H i) B)
    (fun i hi j hj n J hJ => coprime_crt (c hi hj n) (p i hi) (p j hj) hJ)
    (reg_sat_le r) le (by rw [eta_sup_map_sat hf a b, reg_eta_sat r, sup_comm])
    (fun _ _ => le_rfl)

theorem cohCutDefect_le_loss (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) :
    cohCutDefect W v h f X Y ≤ cohCutLoss W f X Y := by
  simpa using sum_cohCutDefect_le {()} (fun _ => v) (fun _ => h) (by simp)
    (fun _ _ => p) hf a b

theorem cohCutDefect_le_total (v : W.Place) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) (p : 0 ≤ h) :
    cohCutDefect W v h f X Y ≤ cohTotalCutDefect W v f X Y :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => cohCutDefect W v h f X Y)
    ⟨cohCutLoss W f X Y, Set.forall_mem_range.mpr fun h => cohCutDefect_le_loss v h.prop hf a b⟩
    ⟨h, p⟩

theorem cohTotalCutDefect_nonneg (v : W.Place) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) : 0 ≤ cohTotalCutDefect W v f X Y :=
  (cohCutDefect_nonneg v le_rfl hf (a.dom v) (b.dom v)).trans
    (cohCutDefect_le_total v hf a b le_rfl)

theorem tendsto_cohCutDefect (v : W.Place) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) :
    Tendsto (fun h : Set.Ici (0 : ℝ) => cohCutDefect W v h f X Y) atTop
      (𝓝 (cohTotalCutDefect W v f X Y)) :=
  tendsto_atTop_ciSup (fun h _ l => cohCutDefect_mono v h.prop l hf (a.dom v) (b.dom v))
    ⟨cohCutLoss W f X Y, Set.forall_mem_range.mpr fun h => cohCutDefect_le_loss v h.prop hf a b⟩

theorem sum_cohTotalCutDefect_le {ι : Type*} (vs : ι → W.Place)
    (c : Pairwise fun i j => (vs i).Coprime (vs j))
    (hf : Arr.On f A B) (a : W.Reg A X) (b : W.Reg B Y) (s : Finset ι) :
    ∑ i ∈ s, cohTotalCutDefect W (vs i) f X Y ≤ cohCutLoss W f X Y :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => tendsto_cohCutDefect (vs i) hf a b)
    fun h => sum_cohCutDefect_le s vs (fun _ => h) (fun _ _ _ _ n => c n) (fun _ _ => h.prop) hf a b

theorem defect_eq_im (v : W.Place) (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    cohDefect W v h f = W.charge (v.spec h B (W.η.arr f).im) - W.charge (v.redArr h f).im := by
  rw [reg_charge_spec (bundle_reg_im b t) v p, cohDefect, Arr.len_im]

theorem defect_nonneg (v : W.Place) (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    0 ≤ cohDefect W v h f := by
  rw [defect_eq_im v p t b, sub_nonneg]
  have im_le : (v.redArr h f).im ≤ v.spec h B (W.η.arr f).im := by
    rw [im_redArr v h t, spec_eq_reduce_reg (bundle_reg_im b t) v p]
    exact Arr.map_mono _ ((sat_le_iff (reg_saturated (bundle_reg_im b t)) (t ▸ f.im_le_full)).mpr
      (by rw [cut_imT W.η f, reg_eta_sat (bundle_reg_im b t)]))
  exact charge_strict_mono_le (tor_strict (tor_red v p B))
    (dom_spec_le v p ((bundle_reg_im b t).dom v)) im_le

theorem defect_zero_epi (v : W.Place) (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) : cohDefect W v h f = 0 ↔ (v.redArr h f).Epi := by
  rw [defect_eq_im v p t b, sub_eq_zero, e.im, W.η.tgt_arr, t,
    spec_eq_reduce_reg (bundle_reg_full b) v p, sat_full,
    Arr.map_full (src_reduce v h B), epi_im_full (epi_reduce v h B), tgt_reduce]
  refine ⟨fun eq => ?_, fun he => by rw [he.im, tgt_redArr, t]⟩
  have im_le : (v.redArr h f).im ≤ (v.red h B).full :=
    by rw [← t, ← tgt_redArr v h f]; exact (v.redArr h f).im_le_full
  refine by_contra fun hn => ?_
  have hlt : (v.redArr h f).im < (v.red h B).full :=
    lt_of_le_of_ne im_le (by intro h'; exact hn (by rw [Arr.Epi, tgt_redArr, t, h']))
  have := charge_strict_mono_lt (tor_strict (tor_red v p B)) le_rfl hlt
  linarith [eq]

theorem defect_eq_loss_of_power (v : W.Place) (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (le : v.power h B ≤ f.im) : cohDefect W v h f = cohLoss W f := by
  have r := bundle_reg_im b t
  rw [defect_eq_im v p t b, cohLoss_eq_sub ⟨rfl, t⟩ b,
    im_redArr v h t, spec_eq_reduce_reg r v p, Coh.deg]
  have hsub : W.sat B (W.η.arr f).im ⊓ v.power h B ≤ f.im := inf_le_right.trans le
  have hle : f.im ≤ W.sat B (W.η.arr f).im :=
    (sat_le_iff (reg_saturated r) (t ▸ f.im_le_full)).mpr (by rw [cut_imT W.η f, reg_eta_sat r])
  rw [charge_map_eq_gap W.charge (by rw [src_reduce]; exact reg_sat_le r),
    charge_map_eq_gap W.charge (by rw [src_reduce]; exact hle.trans (reg_sat_le r)),
    Charge.gap, Charge.gap, (exact_reduce v h B).eq.symm]
  change W.charge (W.sat B (W.η.arr f).im) - W.charge (W.sat B (W.η.arr f).im ⊓ v.power h B) -
      (W.charge f.im - W.charge (f.im ⊓ v.power h B)) =
    W.charge (W.sat B (W.η.arr f).im) - W.charge f.im
  rw [show f.im ⊓ v.power h B = W.sat B (W.η.arr f).im ⊓ v.power h B from
      le_antisymm (inf_le_inf hle le_rfl) (le_inf hsub inf_le_right)]
  abel

theorem cutDefect_eq_loss (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y)
    (lo : (W.η.arr f).ker ≤ X) (hi : Y ≤ (W.η.arr f).map X)
    (e : v.power h B ≤ f.im) :
    cohCutDefect W v h f X Y = cohCutLoss W f X Y := by
  have r := reg_map a b.bundle hf
  have hsup : (W.η.arr f).map X ⊔ Y = (W.η.arr f).map X := sup_of_le_left hi
  rw [cohCutDefect_eq_sup v p hf (a.dom v) (b.dom v), cohCutLoss_eq_sub hf a b, hsup,
    spec_eq_reduce_reg r v p, spec_eq_reduce_reg a v p, spec_eq_reduce_reg b v p,
    map_redArr_reduce v h hf, ← Arr.map_sup]
  have hI_le : f.map (W.sat A X) ⊔ W.sat B Y ≤ W.sat B ((W.η.arr f).map X) := by
    refine (sat_le_iff (reg_saturated r) (sup_le (hf.tgt ▸ f.map_le_full _) (reg_sat_le b))).mpr ?_
    rw [reg_eta_sat r, sup_comm (f.map (W.sat A X)), eta_sup_map_sat hf a b, sup_comm, hsup]
  have hsub : W.sat B ((W.η.arr f).map X) ⊓ v.power h B ≤ f.map (W.sat A X) ⊔ W.sat B Y := by
    have h1 : W.sat B ((W.η.arr f).map X) ⊓ v.power h B ≤ f.im := inf_le_right.trans e
    have c : W.sat A X = f.comap (W.sat B ((W.η.arr f).map X)) := by
      have hc := reg_sat_comap r hf
      rwa [Arr.comap_map_of_le lo (by rw [W.η.src_arr, hf.src]; exact a.le)] at hc
    refine le_trans ?_ le_sup_left
    rw [c, Arr.map_comap]
    exact le_inf h1 inf_le_left
  rw [charge_map_eq_gap W.charge (by rw [src_reduce]; exact reg_sat_le r),
    charge_map_eq_gap W.charge (by rw [src_reduce]; exact hI_le.trans (reg_sat_le r)),
    Charge.gap, Charge.gap, (exact_reduce v h B).eq.symm]
  change W.charge (W.sat B ((W.η.arr f).map X)) -
      W.charge (W.sat B ((W.η.arr f).map X) ⊓ v.power h B) -
      (W.charge (f.map (W.sat A X) ⊔ W.sat B Y) -
        W.charge ((f.map (W.sat A X) ⊔ W.sat B Y) ⊓ v.power h B)) =
    W.deg B ((W.η.arr f).map X) - W.charge (f.map (W.sat A X) ⊔ W.sat B Y)
  rw [show (f.map (W.sat A X) ⊔ W.sat B Y) ⊓ v.power h B =
      W.sat B ((W.η.arr f).map X) ⊓ v.power h B from
      le_antisymm (inf_le_inf hI_le le_rfl) (le_inf hsub inf_le_right), Coh.deg]
  abel

end PlaceLoss

end CohSat

end Conjectures.Bsd.ClosureC07KernelAux
