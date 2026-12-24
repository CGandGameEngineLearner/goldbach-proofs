import Conjectures.Bsd.ClosureC07PrslotTheory.CohLoc

/-!
Saturation, rational cuts, bundle intervals, diagram quotients, and Coh helper lemmas
for `Conjectures.Bsd.ClosureC07PrslotTheory`.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
Cat/Diagram/Basic, C03/Coh/{Basic,Saturation,Interval}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07PrslotTheoryAux

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### Diagram helpers (`Cat/Diagram/Basic`) -/

section DiagramBasic
variable {C : Sheet} {N : Net} {X Y Z : C.Table N} {f g : N.V → C.Arr}
  {U V : N.V → C.Cut}

lemma tbl_src (h : X.Valid) (e : N.E) : (X.arr e).src = X.obj (N.src e) := (h e).src
lemma tbl_tgt (h : X.Valid) (e : N.E) : (X.arr e).tgt = X.obj (N.tgt e) := (h e).tgt

lemma tbl_ext_of_id (hx : X.Valid) (hy : Y.Valid)
    (h : X.IsHom Y fun i => (X.obj i).id) : X = Y := by
  have ho i : X.obj i = Y.obj i := (h.on i).tgt
  apply Table.ext_obj ho
  intro e
  have hc := h.comm e
  rw [Arr.id_comp (tbl_tgt hx e), ho, Arr.comp_id (tbl_src hy e)] at hc
  exact hc

lemma tbl_isHom_comp (hg : Y.IsHom Z g) (hf : X.IsHom Y f) :
    X.IsHom Z fun i => Arr.comp (g i) (f i) where
  on i := ⟨(hf.on i).src, (hg.on i).tgt⟩
  comm e := by
    rw [Arr.comp_assoc, hf.comm, ← Arr.comp_assoc, hg.comm, Arr.comp_assoc]

lemma cut_supT {C G : Sheet} (F : Sheet.Map C G) [F.Total] [F.PP] (U V : C.Cut) :
    F.cut (U ⊔ V) = F.cut U ⊔ F.cut V :=
  Map.PP.sup U V

lemma cut_infT {C G : Sheet} (F : Sheet.Map C G) [F.Total] [F.PP]
    {A : C.Ob} {U V : C.Cut} (hu : U ≤ A.full) (hv : V ≤ A.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  Map.PP.inf U V (dom_all F A) hu hv

lemma cut_le_fullT {C G : Sheet} (F : Sheet.Map C G) [F.Total] [F.PP]
    {A : C.Ob} {U : C.Cut} (hu : U ≤ A.full) :
    F.cut U ≤ (F.ob A).full :=
  (cut_mono F hu).trans_eq (cut_fullT F A)

lemma cut_le_srcT {C G : Sheet} (F : Sheet.Map C G) [F.Total] [F.PP]
    {f : C.Arr} {U : C.Cut} (hu : U ≤ f.src.full) :
    F.cut U ≤ (F.arr f).src.full := by
  rw [F.src_arr]; exact cut_le_fullT F hu

lemma ker_proj_comp {C : Sheet} [C.Coker] {Y : C.Ob} {f : C.Arr}
    (t : f.tgt = Y) (V : C.Cut) :
    (Arr.comp (Y.proj V) f).ker = f.comap V := by
  rw [Arr.ker_comp (by rw [Ob.src_proj, t]), Ob.ker_proj_inf, ← t, Arr.comap_inf_tgt]

lemma quotMap_proj {C : Sheet} [C.Coker] {f : C.Arr} {U V : C.Cut}
    (h : f.map U ≤ V) :
    Arr.comp (f.quotMap U V) (f.src.proj U) = Arr.comp (f.tgt.proj V) f := by
  have hk : (f.src.proj U).ker ≤ (Arr.comp (f.tgt.proj V) f).ker := by
    rw [ker_proj_comp rfl, Ob.ker_proj_inf]
    exact Arr.map_le_iff_inf_le_comap.mp h
  obtain ⟨r, hr_on, hr_sq, _⟩ := outOf_exists (Ob.epi_proj f.src U)
    (by rw [Arr.src_comp, Ob.src_proj]) hk
  have huniq : ∃! g, Arr.On g (f.src.proj U).tgt (Arr.comp (f.tgt.proj V) f).tgt ∧
      Arr.comp g (f.src.proj U) = Arr.comp (f.tgt.proj V) f := by
    refine ⟨r, ⟨hr_on, hr_sq⟩, fun g ⟨hg_on, hg_sq⟩ => ?_⟩
    exact (Ob.epi_proj f.src U).cancel hg_on.src.symm hr_on.src.symm (hg_sq.trans hr_sq.symm)
  have hspec : Arr.comp (Arr.outOf (Arr.comp (f.tgt.proj V) f) (f.src.proj U)) (f.src.proj U) =
      Arr.comp (f.tgt.proj V) f := by
    have hex : ∃ f_1, Arr.On f_1 (f.src.proj U).tgt (Arr.comp (f.tgt.proj V) f).tgt ∧
        (fun g => Arr.comp g (f.src.proj U) = Arr.comp (f.tgt.proj V) f) f_1 ∧
        ∀ g, Arr.On g (f.src.proj U).tgt (Arr.comp (f.tgt.proj V) f).tgt →
          (fun g => Arr.comp g (f.src.proj U) = Arr.comp (f.tgt.proj V) f) g → g = f_1 :=
      ⟨r, hr_on, hr_sq, fun g hg_on hg_sq =>
        (Ob.epi_proj f.src U).cancel hg_on.src.symm hr_on.src.symm (hg_sq.trans hr_sq.symm)⟩
    unfold Arr.outOf Arr.pick
    rw [dif_pos hex]
    exact hex.choose_spec.2.1
  exact hspec

lemma quotMap_proj_eq {C : Sheet} [C.Coker] {A B : C.Ob} {f : C.Arr}
    {U V : C.Cut} (hf : Arr.On f A B) (h : f.map U ≤ V) :
    Arr.comp (f.quotMap U V) (A.proj U) = Arr.comp (B.proj V) f := by
  rw [← hf.src, ← hf.tgt]; exact quotMap_proj h

lemma quotMap_eq {C : Sheet} [C.Coker] {f g : C.Arr} {U V : C.Cut}
    (s : g.src = f.src.quot U)
    (sq : Arr.comp g (f.src.proj U) = Arr.comp (f.tgt.proj V) f) :
    f.quotMap U V = g := by
  have h : f.map U ≤ V := by
    rw [Arr.map_le_iff_inf_le_comap, ← ker_proj_comp rfl, ← sq, ← Ob.ker_proj_inf]
    exact Arr.ker_le_ker_comp ..
  exact (Ob.epi_proj f.src U).cancel (by rw [Ob.tgt_proj, Arr.src_quotMap])
    (by rw [Ob.tgt_proj, s]) ((quotMap_proj h).trans sq.symm)

lemma quotMap_id {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) :
    X.id.quotMap U U = (X.quot U).id := by
  apply quotMap_eq (by rw [Ob.src_id, Ob.src_id])
  rw [Ob.src_id, Ob.tgt_id, Arr.id_comp (Ob.tgt_proj X U), Arr.comp_id (Ob.src_proj X U)]

lemma quotMap_comp {C : Sheet} [C.Coker] {f g : C.Arr} {U V W : C.Cut}
    (mid : f.tgt = g.src) (hf : f.map U ≤ V) (hg : g.map V ≤ W) :
    (Arr.comp g f).quotMap U W = Arr.comp (g.quotMap V W) (f.quotMap U V) := by
  apply quotMap_eq (by rw [Arr.src_comp, Arr.src_quotMap, Arr.src_comp])
  rw [Arr.tgt_comp, Arr.src_comp, Arr.comp_assoc, quotMap_proj hf, mid,
    ← Arr.comp_assoc, quotMap_proj hg, Arr.comp_assoc]

lemma ker_quotMap {C : Sheet} [C.Coker] {f : C.Arr} {U V : C.Cut}
    (h : f.map U ≤ V) :
    (f.quotMap U V).ker = (f.src.proj U).map (f.comap V) := by
  rw [← ker_proj_comp rfl, ← quotMap_proj h, Arr.ker_comp (by rw [Ob.tgt_proj, Arr.src_quotMap])]
  exact ((Ob.epi_proj f.src U).map_comap (by rw [Ob.tgt_proj, ← Arr.src_quotMap]; exact (f.quotMap U V).ker_le_full)).symm

lemma mono_quotMap {C : Sheet} [C.Coker] {f : C.Arr} {U V : C.Cut}
    (hu : U ≤ f.src.full) (h : f.comap V = U) : (f.quotMap U V).Mono := by
  have hle : f.map U ≤ V := by rw [Arr.map_le_iff_inf_le_comap, h]; exact inf_le_left
  unfold Arr.Mono
  rw [ker_quotMap hle, h, Arr.map_eq_bot_iff (by rw [Ob.src_proj]; exact hu), Ob.ker_proj hu]

lemma epi_quotMap {C : Sheet} [C.Coker] {f : C.Arr} {U V : C.Cut}
    (e : f.Epi) (h : f.map U ≤ V) : (f.quotMap U V).Epi := by
  apply Arr.Epi.of_comp (f := f.src.proj U)
  rw [quotMap_proj h]
  exact (Ob.epi_proj f.tgt V).comp e (by rw [Ob.src_proj])

end DiagramBasic

section DiagramQuot
variable {C : Sheet} [C.Coker] {N : Net} {X Y Z : C.Table N} {f g : N.V → C.Arr}
  {U V : N.V → C.Cut}

lemma tbl_valid_quot (hx : X.Valid) (U : N.V → C.Cut) :
    (X.quot U).Valid := fun e =>
  ⟨by rw [Table.arr_quot, Arr.src_quotMap, (hx e).src, Table.obj_quot],
   by rw [Table.arr_quot, Arr.tgt_quotMap, (hx e).tgt, Table.obj_quot]⟩

lemma tbl_cancel_epi (hf : X.IsHom Y f) (hy : Y.Valid) (m : ∀ i, (f i).Epi)
    (t : ∀ i, Arr.On (g i) (Y.obj i) (Z.obj i))
    (h : X.IsHom Z fun i => Arr.comp (g i) (f i)) :
    Y.IsHom Z g where
  on := t
  comm e :=
    (m (N.src e)).cancel
      (by rw [(hf.on (N.src e)).tgt, Arr.src_comp, tbl_src hy e])
      (by rw [(hf.on (N.src e)).tgt, Arr.src_comp, (t (N.src e)).src])
      (by rw [Arr.comp_assoc, ← hf.comm e, ← Arr.comp_assoc, h.comm e, Arr.comp_assoc])

lemma tbl_isCut_isHom_proj (hu : X.IsCut U) (hx : X.Valid) :
    X.IsHom (X.quot U) (X.proj U) where
  on i := by rw [Table.proj_apply, Table.obj_quot]; exact Ob.proj_on (X.obj i) (U i)
  comm e := by
    rw [Table.proj_apply, Table.proj_apply, Table.arr_quot,
      ← (hx e).src, ← (hx e).tgt]
    exact (quotMap_proj (hu.stable e)).symm

lemma tbl_isHom_quotMap (hf : X.IsHom Y f)
    (hx : X.Valid) (hy : Y.Valid) (hu : X.IsCut U) (hv : Y.IsCut V)
    (h : ∀ i, (f i).map (U i) ≤ V i) :
    (X.quot U).IsHom (Y.quot V) fun i => (f i).quotMap (U i) (V i) := by
  refine tbl_cancel_epi (tbl_isCut_isHom_proj hu hx) (tbl_valid_quot hx U)
    (fun i => by rw [Table.proj_apply]; exact Ob.epi_proj _ _)
    (fun i => ⟨by rw [Arr.src_quotMap, (hf.on i).src, Table.obj_quot],
               by rw [Arr.tgt_quotMap, (hf.on i).tgt, Table.obj_quot]⟩) ?_
  have heq : (fun i => Arr.comp ((f i).quotMap (U i) (V i)) (X.proj U i)) =
      (fun i => Arr.comp (Y.proj V i) (f i)) := by
    funext i; exact quotMap_proj_eq (hf.on i) (h i)
  rw [heq]
  exact tbl_isHom_comp (tbl_isCut_isHom_proj hv hy) hf

end DiagramQuot

/-! ### Coh basics (`C03/Coh/Basic` remainder) -/

section CohMore
variable (W : Coh) [W.Strict] {A B D : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {f g : W.C.Arr}

lemma r_iso (hf : Arr.On f A B) (m : f.Iso) : W.r A = W.r B :=
  (r_mono W hf m.1).antisymm (r_epi W hf m.2)

lemma r_shortExact (h : ShortExact f g) : W.r f.tgt = W.r f.src + W.r g.tgt := by
  have hm := mono_arrT W.η h.mono
  have he := epi_arrT W.η h.epi
  have ex : Exact (W.η.arr f) (W.η.arr g) :=
    ⟨by rw [W.η.tgt_arr, W.η.src_arr, h.toExact.mid], by rw [← cut_imT, ← cut_kerT, h.toExact.eq]⟩
  have hlen := Exact.rk_eq ex
  rw [W.η.tgt_arr, hm.len_eq, he.len_eq, W.η.src_arr, W.η.tgt_arr] at hlen
  exact hlen

lemma r_sub (h : U ≤ A.full) : W.r (A.sub U) = len (W.η.cut U) := by
  have m := mono_arrT W.η (Ob.mono_incl (X := A) (U := U))
  have hm := m.len_eq
  rw [W.η.src_arr, Ob.src_incl, ← Arr.len_im, ← cut_imT W.η, Ob.im_incl h] at hm
  exact hm.symm

lemma r_quot (h : U ≤ A.full) : W.r (A.quot U) = W.r A - len (W.η.cut U) := by
  rw [eq_sub_iff_add_eq, add_comm, ← r_sub W h]
  simpa only [Ob.src_incl, Ob.tgt_incl, Ob.tgt_proj] using (r_shortExact W (A.shortExact U)).symm

lemma d_sub (h : U ≤ A.full) : W.d (A.sub U) = W.charge U := W.charge.obj_sub A U h
lemma d_quot (h : U ≤ A.full) : W.d (A.quot U) = W.d A - W.charge U := W.charge.obj_quot A U h

lemma d_iso (hf : Arr.On f A B) (i : f.Iso) : W.d A = W.d B := by
  rw [← hf.src, ← hf.tgt]; exact W.charge.obj_iso i

lemma charge_le_of_eta_eq (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U ≤ W.charge V := by
  rcases l.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (charge_lt W lt h e).le

lemma eq_of_charge_le_eta_eq (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V)
    (h' : W.charge V ≤ W.charge U) : U = V :=
  l.eq_or_lt.resolve_right fun lt => h'.not_gt (charge_lt W lt h e)

lemma charge_nonneg_of_tor (h : U ≤ A.full) (e : W.η.cut U = ⊥) : 0 ≤ W.charge U := by
  rw [← W.charge.zero]
  exact charge_le_of_eta_eq W bot_le h ((show W.η.cut ⊥ = ⊥ from Map.PP.bot).trans e.symm)

lemma eta_iso_of_mono (hf : Arr.On f A B) (m : f.Mono) (h : W.r B ≤ W.r A) :
    (W.η.arr f).Iso :=
  (mono_arrT W.η m).iso_of_le (by rw [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt]; exact h)

lemma eta_iso_of_epi (hf : Arr.On f A B) (m : f.Epi) (h : W.r A ≤ W.r B) :
    (W.η.arr f).Iso :=
  (epi_arrT W.η m).iso_of_le (by rw [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt]; exact h)

lemma d_mono_of_eta_epi (hf : Arr.On f A B) (m : f.Mono) (e : (W.η.arr f).Epi) :
    W.d A ≤ W.d B := by
  rw [← d_im W hf.src m, show W.d B = W.charge B.full from rfl]
  apply charge_le_of_eta_eq W (hf.tgt ▸ f.im_le_full) le_rfl
  rw [cut_imT W.η, cut_fullT W.η, e.im, W.η.tgt_arr, hf.tgt]

lemma iso_of_mono_d_le (hf : Arr.On f A B) (m : f.Mono) (e : (W.η.arr f).Epi)
    (h : W.d B ≤ W.d A) : f.Iso := by
  rw [← d_im W hf.src m, show W.d B = W.charge B.full from rfl] at h
  refine ⟨m, ?_⟩
  unfold Arr.Epi
  rw [hf.tgt]
  apply eq_of_charge_le_eta_eq W (hf.tgt ▸ f.im_le_full) le_rfl _ h
  rw [cut_imT W.η, cut_fullT W.η, e.im, W.η.tgt_arr, hf.tgt]

end CohMore

section CohMoreImp
variable {W : Coh} [W.Strict] {A B D : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {f g : W.C.Arr}

lemma bundle_cut_eq_bot (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = ⊥) :
    U = ⊥ :=
  (W.bundle_iff A).mp h u e

lemma bundle_map_eq_bot (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U = ⊥) : f.map U = ⊥ :=
  bundle_cut_eq_bot h (ht ▸ f.map_le_full U) (by rw [cut_mapT W.η u, e, Arr.map_bot])

lemma bundle_le_ker (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  rw [← Arr.map_eq_bot_iff u]
  apply bundle_cut_eq_bot h (ht ▸ f.map_le_full U)
  rwa [cut_mapT W.η u, Arr.map_eq_bot_iff (cut_le_srcT W.η u)]

lemma bundle_sub (h : W.Bundle A) (U : W.C.Cut) : W.Bundle (A.sub U) :=
  bundle_of_mono h ⟨Ob.src_incl A U, Ob.tgt_incl A U⟩ (Ob.mono_incl A U)

lemma bundle_of_iso (h : W.Bundle A) (hf : Arr.On f A B) (i : f.Iso) :
    W.Bundle B :=
  (bundle_iso_iff hf i).mp h

lemma bundle_mono (h : W.Bundle A) (s : f.src = A) (m : (W.η.arr f).Mono) :
    f.Mono :=
  bundle_cut_eq_bot h (s ▸ f.ker_le_full) ((cut_kerT W.η f).trans m.ker)

lemma bundle_d_le (h : W.Bundle A) (hf : Arr.On f A B) (i : (W.η.arr f).Iso) :
    W.d A ≤ W.d B :=
  d_mono_of_eta_epi W hf (bundle_mono h hf.src i.1) i.2

lemma bundle_iso (h : W.Bundle A) (hf : Arr.On f A B) (i : (W.η.arr f).Iso)
    (d : W.d B ≤ W.d A) : f.Iso :=
  iso_of_mono_d_le W hf (bundle_mono h hf.src i.1) i.2 d

end CohMoreImp

/-! ### Saturation (`C03/Coh/Saturation`) -/

section Sat
variable (W : Coh) [W.Strict] {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {f g : W.C.Arr}

lemma saturated_of_le (u : U ≤ A.full)
    (h : ∀ ⦃V : W.C.Cut⦄, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) :
    W.Saturated A U := by
  refine ⟨u, (W.bundle_iff _).mpr ?_⟩
  intro V v e
  have v' : V ≤ (A.proj U).tgt.full := by rw [Ob.tgt_proj]; exact v
  have hc : (A.proj U).comap V ≤ A.full := by
    have := (A.proj U).comap_le_full V; rwa [Ob.src_proj] at this
  rw [← (Ob.epi_proj A U).map_comap v', Arr.map_eq_bot_iff ((A.proj U).comap_le_full V),
    Ob.ker_proj u]
  apply h hc
  rw [cut_comapT W.η v', e, Arr.comap_bot, ← cut_kerT W.η, Ob.ker_proj u]

lemma saturated_full (A : W.C.Ob) : W.Saturated A A.full :=
  saturated_of_le W le_rfl (fun _ h _ => h)

lemma exists_saturated (u : U ≤ A.full) :
    ∃ S, W.Saturated A S ∧ W.η.cut S = W.η.cut U := by
  obtain ⟨V, hV_le, hV_tor, hV_bundle⟩ := W.exists_torsion (A.quot U)
  let S := (A.proj U).comap V
  have hS_le : S ≤ A.full := by
    have := (A.proj U).comap_le_full V; rwa [Ob.src_proj] at this
  have hS_eta : W.η.cut S = W.η.cut U := by
    rw [cut_comapT W.η (by rw [Ob.tgt_proj]; exact hV_le), hV_tor, Arr.comap_bot,
      ← cut_kerT W.η, Ob.ker_proj u]
  let q := Arr.comp ((A.quot U).proj V) (A.proj U)
  have hq_epi : q.Epi := epi_comp (Ob.epi_proj (A.quot U) V) (Ob.epi_proj A U) (by rw [Ob.tgt_proj, Ob.src_proj])
  have hq_ker : q.ker = S := by
    rw [Arr.ker_comp (by rw [Ob.tgt_proj, Ob.src_proj]), Ob.ker_proj hV_le]
  have hq_src : q.src = (A.proj S).src := by rw [Arr.src_comp, Ob.src_proj, Ob.src_proj]
  obtain ⟨r, hr_on, hr_sq, hr_mono⟩ := outOf_exists (Ob.epi_proj A S) hq_src (by rw [Ob.ker_proj hS_le, hq_ker])
  have hr_epi : r.Epi := by
    apply le_antisymm r.im_le_full
    rw [hr_on.tgt, ← hq_epi.im, ← hr_sq]
    exact Arr.im_comp_le_im r (A.proj S)
  have hr_iso : r.Iso := ⟨hr_mono (by rw [Ob.ker_proj hS_le, hq_ker]), hr_epi⟩
  have hS_bundle : W.Bundle (A.quot S) :=
    (bundle_iso_iff (by rwa [Ob.tgt_proj, Arr.tgt_comp, Ob.tgt_proj] at hr_on) hr_iso).mpr hV_bundle
  exact ⟨S, ⟨hS_le, hS_bundle⟩, hS_eta⟩

lemma sat_of_cut (u : U ≤ A.full) :
    W.Saturated A (W.sat A (W.η.cut U)) ∧ W.η.cut (W.sat A (W.η.cut U)) = W.η.cut U :=
  Classical.epsilon_spec (exists_saturated W u)

lemma le_sat (u : U ≤ A.full) : U ≤ W.sat A (W.η.cut U) := by
  obtain ⟨h, e⟩ := sat_of_cut W u
  have h' : W.η.cut U ≤ W.η.cut (W.sat A (W.η.cut U)) := e.ge
  rw [← Ob.ker_proj h.le]
  exact bundle_le_ker h.bundle (Ob.tgt_proj A _) (by rw [Ob.src_proj]; exact u)
    (by rwa [← cut_kerT W.η, Ob.ker_proj h.le])

lemma sat_full (A : W.C.Ob) : W.sat A (W.η.ob A).full = A.full := by
  have h := sat_of_cut W (le_rfl : A.full ≤ A.full)
  have h1 := cut_fullT W.η A
  rw [← h1]
  have hs := saturated_full W A
  have k1 : W.sat A (W.η.cut A.full) ≤ A.full := h.1.le
  have k2 : A.full ≤ W.sat A (W.η.cut A.full) := le_sat W le_rfl
  exact le_antisymm k1 k2

lemma charge_sat (A : W.C.Ob) (X : W.G.Cut) : W.charge (W.sat A X) = W.deg A X := rfl

lemma deg_full (A : W.C.Ob) : W.deg A (W.η.ob A).full = W.d A := by
  rw [Coh.deg, sat_full]; rfl

lemma charge_le_deg (u : U ≤ A.full) (e : W.η.cut U = X) : W.charge U ≤ W.deg A X := by
  subst X
  exact charge_le_of_eta_eq W (le_sat W u) (sat_of_cut W u).1.le (sat_of_cut W u).2.symm

lemma sat_eq_of_deg_le (u : U ≤ A.full) (e : W.η.cut U = X) (l : W.deg A X ≤ W.charge U) :
    W.sat A X = U := by
  subst X
  exact (eq_of_charge_le_eta_eq W (le_sat W u) (sat_of_cut W u).1.le
    (sat_of_cut W u).2.symm l).symm

end Sat

section SatImp
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {f g : W.C.Arr}

lemma sat_le_iff (h : W.Saturated A U) (v : V ≤ A.full) :
    V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨fun k => cut_mono W.η k, fun e => ?_⟩
  rw [← Ob.ker_proj h.le]
  apply bundle_le_ker h.bundle (Ob.tgt_proj A U) (by rw [Ob.src_proj]; exact v)
  rwa [← cut_kerT W.η, Ob.ker_proj h.le]

lemma bundle_saturated_bot (h : W.Bundle A) : W.Saturated A ⊥ :=
  ⟨bot_le, bundle_of_iso h ⟨Ob.src_proj A ⊥, Ob.tgt_proj A ⊥⟩ A.iso_proj_bot⟩

lemma sat_eq_of_eta (h : W.Saturated A U) (k : W.Saturated A V)
    (e : W.η.cut U = W.η.cut V) : U = V :=
  le_antisymm ((sat_le_iff k h.le).mpr e.le) ((sat_le_iff h k.le).mpr e.ge)

lemma sat_comap (h : W.Saturated B V) (hf : Arr.On f A B) :
    W.Saturated A (f.comap V) := by
  have v : V ≤ f.tgt.full := hf.tgt.symm ▸ h.le
  apply saturated_of_le W (hf.src ▸ f.comap_le_full V)
  intro U u e
  have u' : U ≤ f.src.full := hf.src.symm ▸ u
  rw [← Arr.map_le_iff_le_comap u', sat_le_iff h (hf.tgt ▸ f.map_le_full U),
    cut_mapT W.η u', Arr.map_le_iff_le_comap (cut_le_srcT W.η u')]
  rwa [← cut_comapT W.η v]

lemma sat_inf (h : W.Saturated A U) (k : W.Saturated A V) :
    W.Saturated A (U ⊓ V) := by
  apply saturated_of_le W (inf_le_left.trans h.le)
  intro Z z e
  rwa [cut_infT W.η h.le k.le, le_inf_iff, ← sat_le_iff h z, ← sat_le_iff k z, ← le_inf_iff] at e

lemma sat_map (h : W.Saturated A U) (hf : Arr.On f A B)
    (k : W.Saturated B f.im) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  have u : U ≤ f.src.full := hf.src.symm ▸ h.le
  apply saturated_of_le W (hf.tgt ▸ f.map_le_full U)
  intro V v e
  have v' : V ≤ f.tgt.full := hf.tgt.symm ▸ v
  have le : V ≤ f.im := (sat_le_iff k v).mpr (e.trans (cut_mono W.η (f.map_le_im U)))
  rw [← Arr.map_comap_of_le le]
  apply f.map_mono
  rw [sat_le_iff h (hf.src ▸ f.comap_le_full V), cut_comapT W.η v']
  apply ((W.η.arr f).comap_mono e).trans
  rw [← cut_comapT W.η (hf.tgt ▸ f.map_le_full U), Arr.comap_map_of_le l u]

lemma sat_map_of_epi (h : W.Saturated A U) (hf : Arr.On f A B)
    (e : f.Epi) (l : f.ker ≤ U) : W.Saturated B (f.map U) :=
  sat_map h hf (by rw [e.im, hf.tgt]; exact saturated_full W B) l

lemma sat_map_of_mono (h : W.Saturated A U) (hf : Arr.On f A B)
    (m : f.Mono) (k : W.Saturated B f.im) : W.Saturated B (f.map U) :=
  sat_map h hf k (by rw [m]; exact bot_le)

lemma bundle_saturated_ker (h : W.Bundle B) (hf : Arr.On f A B) :
    W.Saturated A f.ker :=
  sat_comap (bundle_saturated_bot h) hf

lemma sat_eq_of_saturated (h : W.Saturated A U) (e : W.η.cut U = X) :
    W.sat A X = U := by
  subst X
  obtain ⟨k, l⟩ := sat_of_cut W h.le
  exact sat_eq_of_eta k h l

lemma bundle_sat_bot (h : W.Bundle A) : W.sat A ⊥ = ⊥ :=
  sat_eq_of_saturated (bundle_saturated_bot h) (show W.η.cut ⊥ = ⊥ from Map.PP.bot)

lemma bundle_reg (h : W.Bundle A) (u : U ≤ A.full) : W.Reg A (W.η.cut U) :=
  ⟨⟨h, cut_le_fullT W.η u⟩, U, u, rfl⟩

lemma bundle_reg_of_eq (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = X) :
    W.Reg A X := e ▸ bundle_reg h u

lemma bundle_reg_bot (h : W.Bundle A) : W.Reg A ⊥ :=
  bundle_reg_of_eq h bot_le (show W.η.cut ⊥ = ⊥ from Map.PP.bot)

lemma bundle_reg_full (h : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  bundle_reg_of_eq h le_rfl (cut_fullT W.η A)

lemma bundle_reg_im (h : W.Bundle B) (t : f.tgt = B) : W.Reg B (W.η.arr f).im :=
  bundle_reg_of_eq h (t ▸ f.im_le_full) (cut_imT W.η f)

lemma bundle_reg_ker (h : W.Bundle A) (s : f.src = A) : W.Reg A (W.η.arr f).ker :=
  bundle_reg_of_eq h (s ▸ f.ker_le_full) (cut_kerT W.η f)

lemma reg_saturated (h : W.Reg A X) : W.Saturated A (W.sat A X) := by
  obtain ⟨_, u, rfl⟩ := h.lift; exact (sat_of_cut W u).1

lemma reg_eta_sat (h : W.Reg A X) : W.η.cut (W.sat A X) = X := by
  obtain ⟨_, u, rfl⟩ := h.lift; exact (sat_of_cut W u).2

lemma reg_sat_le (h : W.Reg A X) : W.sat A X ≤ A.full := (reg_saturated h).le

lemma reg_le_sat_iff (h : W.Reg A X) (u : U ≤ A.full) :
    U ≤ W.sat A X ↔ W.η.cut U ≤ X := by
  rw [sat_le_iff (reg_saturated h) u, reg_eta_sat h]

lemma reg_sat_le_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A X ≤ W.sat A Y ↔ X ≤ Y := by
  rw [reg_le_sat_iff k (reg_sat_le h), reg_eta_sat h]

lemma reg_eta_inf_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊓ W.sat A Y) = X ⊓ Y := by
  rw [cut_infT W.η (reg_sat_le h) (reg_sat_le k), reg_eta_sat h, reg_eta_sat k]

lemma reg_inf (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) :=
  bundle_reg_of_eq h.bundle (inf_le_left.trans (reg_sat_le h)) (reg_eta_inf_sat h k)

lemma reg_sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y :=
  sat_eq_of_saturated (sat_inf (reg_saturated h) (reg_saturated k)) (reg_eta_inf_sat h k)

lemma reg_eta_sup_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊔ W.sat A Y) = X ⊔ Y := by
  rw [cut_supT W.η, reg_eta_sat h, reg_eta_sat k]

lemma reg_sup (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊔ Y) :=
  bundle_reg_of_eq h.bundle (sup_le (reg_sat_le h) (reg_sat_le k)) (reg_eta_sup_sat h k)

lemma reg_eta_map_sat (h : W.Reg A X) (s : f.src = A) :
    W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map X := by
  rw [cut_mapT W.η (s.symm ▸ reg_sat_le h), reg_eta_sat h]

lemma reg_map (h : W.Reg A X) (b : W.Bundle B) (hf : Arr.On f A B) :
    W.Reg B ((W.η.arr f).map X) :=
  bundle_reg_of_eq b (hf.tgt ▸ f.map_le_full _) (reg_eta_map_sat h hf.src)

lemma reg_eta_comap_sat (k : W.Reg B Y) (t : f.tgt = B) :
    W.η.cut (f.comap (W.sat B Y)) = (W.η.arr f).comap Y := by
  rw [cut_comapT W.η (t.symm ▸ reg_sat_le k), reg_eta_sat k]

lemma reg_comap (k : W.Reg B Y) (a : W.Bundle A) (hf : Arr.On f A B) :
    W.Reg A ((W.η.arr f).comap Y) :=
  bundle_reg_of_eq a (hf.src ▸ f.comap_le_full _) (reg_eta_comap_sat k hf.tgt)

lemma reg_sat_comap (k : W.Reg B Y) (hf : Arr.On f A B) :
    W.sat A ((W.η.arr f).comap Y) = f.comap (W.sat B Y) :=
  sat_eq_of_saturated (sat_comap (reg_saturated k) hf) (reg_eta_comap_sat k hf.tgt)

lemma reg_map_sat_le (h : W.Reg A X) (k : W.Reg B Y) (hf : Arr.On f A B)
    (l : (W.η.arr f).map X ≤ Y) :
    f.map (W.sat A X) ≤ W.sat B Y :=
  (reg_le_sat_iff k (hf.tgt ▸ f.map_le_full _)).mpr ((reg_eta_map_sat h hf.src).le.trans l)

lemma reg_ker_le_sat_iff (h : W.Reg A X) (s : f.src = A) :
    f.ker ≤ W.sat A X ↔ (W.η.arr f).ker ≤ X := by
  rw [reg_le_sat_iff h (s ▸ f.ker_le_full), cut_kerT W.η f]

lemma bundle_sat_ker (b : W.Bundle B) (hf : Arr.On f A B) :
    W.sat A (W.η.arr f).ker = f.ker :=
  sat_eq_of_saturated (bundle_saturated_ker b hf) (cut_kerT W.η f)

lemma bundle_deg_bot (a : W.Bundle A) : W.deg A ⊥ = 0 := by
  rw [Coh.deg, bundle_sat_bot a, W.charge.zero]

lemma sat_deg_eq (h : W.Saturated A U) (e : W.η.cut U = X) :
    W.deg A X = W.charge U := by
  rw [Coh.deg, sat_eq_of_saturated h e]

lemma supermod (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) := by
  unfold Coh.deg
  rw [← W.charge.val, reg_sat_inf h k]
  exact add_le_add le_rfl (charge_le_deg W (sup_le (reg_sat_le h) (reg_sat_le k))
    (reg_eta_sup_sat h k))

lemma map_balance (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.charge (W.sat B Y ⊔ f.map (W.sat A X)) := by
  have eq := W.charge.gap_map f (hf.src.symm ▸ reg_sat_le h) (W.sat B Y)
  rw [hf.src] at eq
  rw [W.charge.gap_eq_sup, sup_comm, Charge.gap] at eq
  unfold Coh.deg
  rw [reg_sat_inf h (reg_comap k h.bundle hf), reg_sat_comap k hf]
  exact (sub_eq_sub_iff_add_eq_add.mp eq.symm).trans (add_comm ..)

lemma eta_sup_map_sat (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat B Y ⊔ f.map (W.sat A X)) = Y ⊔ (W.η.arr f).map X := by
  rw [cut_supT W.η, reg_eta_sat k, reg_eta_map_sat h hf.src]

lemma map_supermod (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B (Y ⊔ (W.η.arr f).map X) := by
  rw [map_balance hf h k]
  exact add_le_add le_rfl (charge_le_deg W (sup_le (reg_sat_le k) (hf.tgt ▸ f.map_le_full _))
    (eta_sup_map_sat hf h k))

lemma deg_ker_im (hf : Arr.On f A B) (b : W.Bundle B) :
    W.d A ≤ W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im := by
  have eq : W.charge f.im + W.charge f.ker = W.d A := by
    rw [← hf.src]; exact W.charge.arr_add_ker f
  rw [← eq, Coh.deg, bundle_sat_ker b hf, add_comm]
  exact add_le_add le_rfl (charge_le_deg W (hf.tgt ▸ f.im_le_full) (cut_imT W.η f))

end SatImp

/-! ### Bundle intervals (`C03/Coh/Interval`) -/

section Interval
variable (W : Coh) [W.Strict] {A B D : W.C.Ob} {X Y Z : W.G.Cut} {f g : W.C.Arr}

lemma src_inc (A : W.C.Ob) (X : W.G.Cut) : (W.inc A X).src = W.pre A X := A.src_incl _
lemma tgt_inc (A : W.C.Ob) (X : W.G.Cut) : (W.inc A X).tgt = A := A.tgt_incl _
lemma src_proj (A : W.C.Ob) (X : W.G.Cut) : (W.proj A X).src = A := A.src_proj _
lemma tgt_proj (A : W.C.Ob) (X : W.G.Cut) : (W.proj A X).tgt = W.post A X := A.tgt_proj _
lemma inc_on (A : W.C.Ob) (X : W.G.Cut) : Arr.On (W.inc A X) (W.pre A X) A :=
  ⟨src_inc W A X, tgt_inc W A X⟩
lemma proj_on (A : W.C.Ob) (X : W.G.Cut) : Arr.On (W.proj A X) A (W.post A X) :=
  ⟨src_proj W A X, tgt_proj W A X⟩
lemma coh_shortExact (A : W.C.Ob) (X : W.G.Cut) : ShortExact (W.inc A X) (W.proj A X) :=
  A.shortExact _
lemma mono_inc (A : W.C.Ob) (X : W.G.Cut) : (W.inc A X).Mono := A.mono_incl _
lemma epi_proj (A : W.C.Ob) (X : W.G.Cut) : (W.proj A X).Epi := A.epi_proj _

def cohPostMap (W : Coh) (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.quotMap (W.sat f.src X) (W.sat f.tgt Y)

lemma postMap_on (hf : Arr.On f A B) (X Y : W.G.Cut) :
    Arr.On (cohPostMap W f X Y) (W.post A X) (W.post B Y) :=
  ⟨by rw [cohPostMap, Arr.src_quotMap, hf.src]; rfl,
   by rw [cohPostMap, Arr.tgt_quotMap, hf.tgt]; rfl⟩

lemma postMap_id (A : W.C.Ob) (X : W.G.Cut) : cohPostMap W A.id X X = (W.post A X).id :=
  quotMap_id ..

end Interval

section IntervalImp
variable {W : Coh} [W.Strict] {A B D : W.C.Ob} {X Y Z : W.G.Cut} {f g : W.C.Arr}

lemma reg_im_inc (h : W.Reg A X) : (W.inc A X).im = W.sat A X :=
  Ob.im_incl (reg_sat_le h)
lemma reg_ker_proj (h : W.Reg A X) : (W.proj A X).ker = W.sat A X :=
  Ob.ker_proj (reg_sat_le h)
lemma reg_saturated_inc (h : W.Reg A X) : W.Saturated A (W.inc A X).im := by
  rw [reg_im_inc h]; exact reg_saturated h
lemma reg_bundle_pre (h : W.Reg A X) : W.Bundle (W.pre A X) :=
  bundle_sub h.bundle _
lemma reg_bundle_post (h : W.Reg A X) : W.Bundle (W.post A X) :=
  (reg_saturated h).bundle
lemma reg_d_pre (h : W.Reg A X) : W.d (W.pre A X) = W.deg A X :=
  d_sub W (reg_sat_le h)
lemma reg_d_post (h : W.Reg A X) : W.d (W.post A X) = W.d A - W.deg A X :=
  d_quot W (reg_sat_le h)
lemma reg_r_pre (h : W.Reg A X) : W.r (W.pre A X) = len X := by
  rw [Coh.pre, r_sub W (reg_sat_le h), reg_eta_sat h]
lemma reg_r_post (h : W.Reg A X) : W.r (W.post A X) = W.r A - len X := by
  rw [Coh.post, r_quot W (reg_sat_le h), reg_eta_sat h]

lemma bundle_proj_bot (a : W.Bundle A) : W.proj A ⊥ = A.id := by
  rw [Coh.proj, bundle_sat_bot a, StrictZero.proj_bot]

lemma postMap_proj_eq (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    Arr.comp (cohPostMap W f X Y) (W.proj A X) = Arr.comp (W.proj B Y) f := by
  rw [cohPostMap, hf.src, hf.tgt]
  exact quotMap_proj_eq hf (reg_map_sat_le h k hf l)

lemma postMap_comp (hf : Arr.On f A B) (hg : Arr.On g B D)
    (h : W.Reg A X) (k : W.Reg B Y) (t : W.Reg D Z)
    (l : (W.η.arr f).map X ≤ Y) (m : (W.η.arr g).map Y ≤ Z) :
    cohPostMap W (Arr.comp g f) X Z = Arr.comp (cohPostMap W g Y Z) (cohPostMap W f X Y) := by
  simp only [cohPostMap, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src, hg.tgt]
  exact quotMap_comp (hf.tgt.trans hg.src.symm)
    (reg_map_sat_le h k hf l) (reg_map_sat_le k t hg m)

lemma iso_quotMap {C : Sheet} [C.Coker] {f : C.Arr} {U V : C.Cut}
    (i : f.Iso) (hu : U ≤ f.src.full) (hv : f.map U = V) : (f.quotMap U V).Iso := by
  have hc : f.comap V = U := by
    rw [← hv, Arr.comap_map_of_le (by rw [i.1.ker]; exact bot_le) hu]
  refine ⟨?_, epi_quotMap i.2 hv.le⟩
  unfold Arr.Mono
  have hk : (f.quotMap U V).ker = (f.src.proj U).map (f.comap V) := by
    rw [← ker_proj_comp rfl, ← quotMap_proj hv.le,
      Arr.ker_comp (by rw [Ob.tgt_proj, Arr.src_quotMap])]
    exact ((Ob.epi_proj f.src U).map_comap
      (by rw [Ob.tgt_proj, ← Arr.src_quotMap]; exact (f.quotMap U V).ker_le_full)).symm
  rw [hk, hc, Arr.map_eq_bot_iff (by rw [Ob.src_proj]; exact hu), Ob.ker_proj hu]

lemma eta_postMap (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    W.η.arr (cohPostMap W f X Y) = (W.η.arr f).quotMap X Y := by
  have : W.η.StrictQuot := (Coh.Strict.strict (W := W)).toStrictQuot
  have hpA : W.η.arr (W.proj A X) = (W.η.ob A).proj X := by
    rw [Coh.proj, Map.StrictQuot.proj A (W.sat A X) (dom_all W.η A) (dom_all W.η _) (reg_sat_le h),
      reg_eta_sat h]
  have hpB : W.η.arr (W.proj B Y) = (W.η.ob B).proj Y := by
    rw [Coh.proj, Map.StrictQuot.proj B (W.sat B Y) (dom_all W.η B) (dom_all W.η _) (reg_sat_le k),
      reg_eta_sat k]
  symm
  refine quotMap_eq (by
      rw [W.η.src_arr, (postMap_on W hf X Y).src, Coh.post,
        show W.η.ob (A.quot (W.sat A X)) = (W.η.ob A).quot X by
          have h1 := congrArg Arr.tgt hpA
          rw [W.η.tgt_arr, tgt_proj W, Coh.post, Ob.tgt_proj] at h1
          exact h1,
        W.η.src_arr, hf.src]) ?_
  rw [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt,
    ← hpA, ← arr_compT W.η ((proj_on W A X).tgt.trans (postMap_on W hf X Y).src.symm),
    postMap_proj_eq hf h k l, arr_compT W.η (hf.tgt.trans (proj_on W B Y).src.symm), hpB]

end IntervalImp

end Conjectures.Bsd.ClosureC07PrslotTheoryAux
