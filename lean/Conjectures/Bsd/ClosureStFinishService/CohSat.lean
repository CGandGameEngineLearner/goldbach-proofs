import Conjectures.Bsd.ClosureStFinishService.CohLoc

/-
Charge, saturation, degree, clear-cut, and tensor-saturation helpers.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Coh/{Basic,Mul,Saturation,Tensor}, C03/Clear/{Defs,Basic}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### Charge and Sheet helpers -/

section ChargeAux
variable {C : Sheet} [C.Ab] (q : C.Charge) {A B : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem charge_arr_eq_obj (hf : f.tgt = B) (he : f.Epi) : q.arr f = q.obj B := by
  rw [Charge.arr, Charge.obj, he, hf]

theorem charge_map_mono_arr (m : f.Mono) (hu : U ≤ f.src.full) :
    q (f.map U) = q U := by
  have hm := q.map f hu
  rw [m, inf_bot_eq, q.zero, add_zero] at hm
  exact hm

theorem charge_map_eq_gap (hu : U ≤ f.src.full) :
    q (f.map U) = q.gap U f.ker := by
  have hm := q.map f hu
  unfold Charge.gap
  linarith

theorem charge_comap (ht : V ≤ f.tgt.full) :
    q (f.comap V) = q (V ⊓ f.im) + q f.ker := by
  have hm := q.map f (f.comap_le_full V)
  rw [Arr.map_comap, inf_eq_right.mpr (f.ker_le_comap V), inf_comm] at hm
  linarith

theorem charge_comap_mono_arr (m : f.Mono) (ht : V ≤ f.tgt.full) :
    q (f.comap V) = q (V ⊓ f.im) := by
  rw [charge_comap q ht, m, q.zero, add_zero]

theorem charge_arr_add_ker (f : C.Arr) :
    q.arr f + q f.ker = q.obj f.src := by
  have hm := q.map f le_rfl
  rw [Arr.map_full rfl, inf_eq_right.mpr f.ker_le_full] at hm
  exact hm

theorem charge_obj_iso (i : f.Iso) : q.obj f.src = q.obj f.tgt := by
  have h := charge_arr_add_ker q f
  rw [i.1, q.zero, add_zero, Charge.arr, i.2] at h
  exact h.symm

theorem charge_obj_sub (hu : U ≤ A.full) : q.obj (A.sub U) = q U := by
  have h := q.arr_mono (A.mono_incl U)
  rw [Charge.arr, Ob.im_incl hu, Ob.src_incl] at h
  exact h.symm

theorem charge_obj_quot (hu : U ≤ A.full) : q.obj (A.quot U) = q.obj A - q U := by
  have h := charge_arr_add_ker q (A.proj U)
  rw [charge_arr_eq_obj q (Ob.tgt_proj A U) (A.epi_proj U), Ob.ker_proj hu, Ob.src_proj] at h
  linarith

theorem charge_map_proj (hu : U ≤ A.full) (hv : V ≤ A.full) :
    q ((A.proj U).map V) = q.gap V U := by
  rw [charge_map_eq_gap q (by rw [Ob.src_proj]; exact hv), Ob.ker_proj hu]

theorem charge_gap_map (f : C.Arr) (hu : U ≤ f.src.full) (V : C.Cut) :
    q.gap (f.map U) V = q.gap U (f.comap V) := by
  have h2 : f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
    apply le_antisymm
    · refine le_inf (f.map_mono inf_le_left) ?_
      exact (f.map_mono inf_le_right).trans ((Arr.map_comap f V).trans_le inf_le_right)
    · intro y ⟨hy1, hy2⟩
      obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy1
      exact Arr.mem_map_of_mem f ⟨hx, Arr.mem_comap.mpr ⟨hu hx, hy2⟩⟩
  have h3 := q.map f (inf_le_left.trans hu) (U := U ⊓ f.comap V)
  have hinf : (U ⊓ f.comap V) ⊓ f.ker = U ⊓ f.ker := by
    apply le_antisymm (inf_le_inf_right f.ker inf_le_left)
    exact le_inf (le_inf inf_le_left (inf_le_right.trans (f.ker_le_comap V))) inf_le_right
  rw [h2, hinf] at h3
  have h1 := q.map f hu
  unfold Charge.gap
  linarith

theorem charge_gap_eq_sup (U V : C.Cut) :
    q.gap U V = q (U ⊔ V) - q V := by
  have hv := q.val U V
  unfold Charge.gap
  linarith

end ChargeAux

section SheetCutAux
variable {C : Sheet} [C.Ab] {A B : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem cut_inf_map_comap (f : C.Arr) (hu : U ≤ f.src.full) (V : C.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  apply le_antisymm
  · exact le_inf (f.map_mono inf_le_left)
      ((f.map_mono inf_le_right).trans ((Arr.map_comap f V).trans_le inf_le_right))
  · intro y ⟨hy1, hy2⟩
    obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy1
    exact Arr.mem_map_of_mem f ⟨hx, Arr.mem_comap.mpr ⟨hu hx, hy2⟩⟩

theorem arr_map_sup (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊔ V) = f.map U ⊔ f.map V := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_cut_sup.mp hx
    rw [map_add]
    exact mem_cut_sup.mpr ⟨f a, Arr.mem_map_of_mem f ha, f b, Arr.mem_map_of_mem f hb, rfl⟩
  · exact sup_le (f.map_mono le_sup_left) (f.map_mono le_sup_right)

theorem arr_comap_map_of_le (f : C.Arr) (hu : f.ker ≤ U) (hfull : U ≤ f.src.full) :
    f.comap (f.map U) = U := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hxf, hfx⟩ := Arr.mem_comap.mp hx
    obtain ⟨u, hu', heq⟩ := Arr.mem_map.mp hfx
    have hd : x - u ∈ f.ker :=
      ⟨f.src.full.sub_mem hxf (hfull hu'), by change f.run (x - u) = 0; rw [map_sub, heq, sub_self]⟩
    have := U.sg.add_mem (hu hd) hu'
    rwa [sub_add_cancel] at this
  · intro u hu'
    exact Arr.mem_comap.mpr ⟨hfull hu', Arr.mem_map_of_mem f hu'⟩

theorem arr_map_comap_of_le (f : C.Arr) (hv : V ≤ f.im) :
    f.map (f.comap V) = V := by
  rw [Arr.map_comap, inf_eq_right.mpr hv]

theorem arr_map_le_iff_le_comap (f : C.Arr) (hu : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V := by
  constructor
  · intro h x hx; exact Arr.mem_comap.mpr ⟨hu hx, h (Arr.mem_map_of_mem f hx)⟩
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy
    exact (Arr.mem_comap.mp (h hx)).2

theorem arr_ker_le_comap (f : C.Arr) (V : C.Cut) : f.ker ≤ f.comap V := by
  intro x hx
  obtain ⟨hxf, hz⟩ := Arr.mem_ker.mp hx
  exact Arr.mem_comap.mpr ⟨hxf, hz ▸ V.zero_mem⟩

theorem arr_map_ker (f : C.Arr) : f.map f.ker = ⊥ :=
  Arr.map_ker f

theorem arr_comap_bot (f : C.Arr) : f.comap ⊥ = f.ker :=
  Arr.comap_bot f

theorem epi_im_eq_tgt (e : f.Epi) : f.im = f.tgt.full := e

theorem mono_ker_eq_bot (m : f.Mono) : f.ker = ⊥ := m

theorem mono_cancel_eq_rk [C.Length] (hf : Arr.On f A B) (m : f.Mono) :
    len f.im = A.rk := by
  rw [← hf.src]
  exact Arr.Mono.len_eq m

theorem cut_infT {D : Sheet} (F : C.Map D) [F.Total] [F.PP] (hu : U ≤ A.full) (hv : V ≤ A.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := by
  have heq : (A.incl U).map ((A.incl U).comap V) = U ⊓ V := by
    rw [Arr.map_comap, Ob.im_incl hu, inf_comm]
  rw [← heq, cut_mapT F ((A.incl U).comap_le_full V),
      cut_comapT F (by rw [Ob.tgt_incl]; exact hv), Arr.map_comap,
      ← cut_imT F, Ob.im_incl hu, inf_comm]

theorem cut_mul_mono {C : Sheet} [C.Tensor] [C.Rectangle] {U₁ U₂ V₁ V₂ : C.Cut}
    (hu : U₁ ≤ U₂) (hv : V₁ ≤ V₂) : U₁ * V₁ ≤ U₂ * V₂ := by
  have h1 : U₁ * V₁ ≤ U₂ * V₁ := by
    rw [← sup_eq_right.mpr hu, Rectangle.sup_mul]; exact le_sup_left
  have h2 : U₂ * V₁ ≤ U₂ * V₂ := by
    rw [← sup_eq_right.mpr hv, Rectangle.mul_sup]; exact le_sup_left
  exact h1.trans h2

theorem cut_mul_le_full {C : Sheet} [C.Tensor] [C.Rectangle] {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) : U * V ≤ (X * Y).full := by
  rw [Rectangle.full_mul]; exact cut_mul_mono hu hv

theorem flat_mono_id_mul {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] {X : C.Ob} {f : C.Arr}
    (hX : X.Flat) (hf : f.Mono) : (X.id * f).Mono := by
  have hc : Arr.comp (f.tgt.swap X) (Arr.comp (f * X.id) (X.swap f.src)) = X.id * f := by
    have n := swap_nat X.id f
    rw [Ob.src_id, Ob.tgt_id] at n
    calc Arr.comp (f.tgt.swap X) (Arr.comp (f * X.id) (X.swap f.src))
        = Arr.comp (f.tgt.swap X) (Arr.comp (X.swap f.tgt) (X.id * f)) := by rw [← n]
      _ = Arr.comp (Arr.comp (f.tgt.swap X) (X.swap f.tgt)) (X.id * f) := (Arr.comp_assoc _ _ _).symm
      _ = X.id * f := by rw [swap_swap, Arr.id_comp (by rw [tgt_mul, Ob.tgt_id])]
  have hm : (f * X.id).Mono := by
    have ex : Exact ((0 : C.Ob).zero f.src) f := ⟨Ob.tgt_zero _ _, by rw [Ob.im_zero, hf]⟩
    have ex' := hX ex
    have hz : ((0 : C.Ob).zero f.src * X.id).im = ⊥ := by rw [zero_mul_arr, Ob.im_zero]
    exact ex'.eq.symm.trans hz
  rw [← hc]
  exact mono_comp (iso_swap f.tgt X).1 (mono_comp hm (iso_swap X f.src).1
    (by rw [(swap_on X f.src).tgt, src_mul, Ob.src_id]))
    (by rw [Arr.tgt_comp, tgt_mul, Ob.tgt_id, (swap_on f.tgt X).src])

end SheetCutAux

/-! ### Extra Coh basics and tensor formulas -/

section CohExtra
variable (W : Coh) [W.Strict] {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {f g : W.C.Arr}

theorem r_iso (hf : Arr.On f A B) (i : f.Iso) : W.r A = W.r B :=
  le_antisymm (r_mono W hf i.1) (r_epi W hf i.2)

theorem r_shortExact (h : ShortExact f g) : W.r f.tgt = W.r f.src + W.r g.tgt := by
  have ex : Exact (W.η.arr f) (W.η.arr g) :=
    ⟨by rw [W.η.tgt_arr, W.η.src_arr, h.mid],
     by rw [← cut_imT, ← cut_kerT]; exact congrArg W.η.cut h.eq⟩
  have hl := Exact.rk_eq ex
  rw [Arr.Mono.len_eq (mono_arrT W.η h.mono), Arr.Epi.len_eq (epi_arrT W.η h.epi),
      W.η.src_arr, W.η.tgt_arr, W.η.tgt_arr] at hl
  exact hl

theorem r_plus (A B : W.C.Ob) : W.r (A.plus B) = W.r A + W.r B := by
  have se : ShortExact (A.inl B) (A.snd B) := ⟨exact_inl_snd A B, mono_inl A B, epi_snd A B⟩
  simpa only [tgt_inl, src_inl, tgt_snd] using r_shortExact W se

theorem r_sub (hu : U ≤ A.full) : W.r (A.sub U) = len (W.η.cut U) := by
  have m := mono_arrT W.η (A.mono_incl U)
  rw [← Ob.im_incl hu, cut_imT, Arr.len_im, Arr.Mono.len_eq m,
      W.η.src_arr, Ob.src_incl, rk_eta, Ob.im_incl hu]

theorem r_quot (hu : U ≤ A.full) : W.r (A.quot U) = W.r A - len (W.η.cut U) := by
  have := r_shortExact W (A.shortExact U)
  rw [Ob.src_incl, Ob.tgt_incl, Ob.tgt_proj, r_sub W hu] at this
  linarith

theorem tor_sub (hu : U ≤ A.full) : W.Tor (A.sub U) ↔ W.η.cut U = ⊥ := by
  rw [Coh.Tor, r_sub W hu, Cut.len_eq_zero]

theorem d_plus (A B : W.C.Ob) : W.d (A.plus B) = W.d A + W.d B :=
  charge_obj_plus W.charge A B

theorem d_iso (hf : Arr.On f A B) (i : f.Iso) : W.d A = W.d B := by
  rw [← hf.src, ← hf.tgt]
  exact charge_obj_iso W.charge i

theorem d_sub (hu : U ≤ A.full) : W.d (A.sub U) = W.charge U :=
  charge_obj_sub W.charge hu

theorem d_quot (hu : U ≤ A.full) : W.d (A.quot U) = W.d A - W.charge U :=
  charge_obj_quot W.charge hu

theorem charge_le (l : U ≤ V) (hv : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U ≤ W.charge V := by
  rcases l.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (charge_lt W lt hv e).le

theorem eq_of_charge_le (l : U ≤ V) (hv : V ≤ A.full) (e : W.η.cut U = W.η.cut V)
    (h' : W.charge V ≤ W.charge U) : U = V :=
  l.eq_or_lt.resolve_right fun lt => h'.not_gt (charge_lt W lt hv e)

theorem d_epi_eq (hf : Arr.On f A B) (e : f.Epi) : W.d A = W.d B + W.charge f.ker := by
  have h := charge_arr_add_ker W.charge f
  rw [charge_arr_eq_obj W.charge hf.tgt e, hf.src] at h
  exact h.symm

theorem r_mul (A B : W.C.Ob) : W.r (A * B) = W.r A * W.r B := by
  rw [← rk_eta, ob_mulT W.η]
  change len (W.η.ob A * W.η.ob B).full = W.r A * W.r B
  rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl]
  rfl

theorem d_one : W.d 1 = 0 := by
  have h := W.d_mul W.bundle_one 1
  rw [r_one W, one_mul, one_mul, mul_one] at h
  linarith

theorem d_mul_comm (A B : W.C.Ob) : W.d (A * B) = W.d (B * A) :=
  d_iso W (swap_on A B) (iso_swap A B)

theorem d_mul' (A : W.C.Ob) (hb : W.Bundle B) :
    W.d (A * B) = W.r A * W.d B + W.d A * W.r B := by
  rw [d_mul_comm W A B, W.d_mul hb A]
  ring

theorem charge_mul_full (hu : U ≤ A.full) (hb : W.Bundle B) :
    W.charge (U * B.full) = len (W.η.cut U) * W.d B + W.charge U * W.r B := by
  have m := flat_mono_mul_id hb.flat (A.mono_incl U)
  have h := d_im W (src_mul _ _) m
  rwa [im_mul, Ob.im_id, Ob.im_incl hu, Ob.src_incl, Ob.src_id,
       d_mul' W _ hb, r_sub W hu, d_sub W hu] at h

theorem charge_full_mul (ha : W.Bundle A) (hu : U ≤ B.full) :
    W.charge (A.full * U) = W.r A * W.charge U + W.d A * len (W.η.cut U) := by
  have m := flat_mono_id_mul ha.flat (B.mono_incl U)
  have h := d_im W (src_mul _ _) m
  rwa [im_mul, Ob.im_id, Ob.im_incl hu, Ob.src_id, Ob.src_incl,
       W.d_mul ha _, r_sub W hu, d_sub W hu] at h

theorem charge_mul_comm (hu : U ≤ A.full) (hv : V ≤ B.full) :
    W.charge (U * V) = W.charge (V * U) := by
  rw [← Rectangle.map_swap (X := A) (Y := B) hu hv]
  exact (charge_map_mono_arr W.charge (iso_swap A B).1 (by rw [(swap_on A B).src]; exact cut_mul_le_full hu hv)).symm

end CohExtra

/-! ### Saturation, Regularity, and Degree -/

section CohSat
variable (W : Coh) [W.Strict] {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {f : W.C.Arr}

theorem saturated_le_iff {W : Coh} [W.Strict] {A : W.C.Ob} {U V : W.C.Cut}
    (h : W.Saturated A U) (v : V ≤ A.full) :
    V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨fun k => cut_mono W.η k, fun e => ?_⟩
  rw [← Ob.ker_proj h.le]
  have hmap : (A.proj U).map V = ⊥ :=
    (W.bundle_iff _).mp h.bundle ((A.proj U).map_le_full V)
      (by rw [cut_mapT W.η (by rw [Ob.src_proj]; exact v)]
          have hk : (W.η.arr (A.proj U)).ker = W.η.cut U := by
            rw [← cut_kerT W.η, Ob.ker_proj h.le]
          exact le_bot_iff.mp (by rw [← Arr.map_ker (W.η.arr (A.proj U)), hk]
                                  exact (W.η.arr (A.proj U)).map_mono e))
  exact (Arr.map_eq_bot_iff (by rw [Ob.src_proj]; exact v)).mp hmap

theorem saturated_of_le (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) : W.Saturated A U := by
  refine ⟨u, (W.bundle_iff _).mpr ?_⟩
  intro V v e
  have hcle : (A.proj U).comap V ≤ A.full := by
    have := (A.proj U).comap_le_full V; rwa [Ob.src_proj] at this
  have hle : (A.proj U).comap V ≤ U := by
    apply h hcle
    rw [cut_comapT W.η (by rw [Ob.tgt_proj]; exact v), e, Arr.comap_bot, ← cut_kerT W.η, Ob.ker_proj u]
  rw [← arr_map_comap_of_le (A.proj U) (V := V) (by rw [A.epi_proj U]; exact v)]
  have hk : (A.proj U).ker = U := Ob.ker_proj u
  exact le_bot_iff.mp (((A.proj U).map_mono (hle.trans_eq hk.symm)).trans_eq (Arr.map_ker _))

theorem saturated_bot : W.Saturated A ⊥ ↔ W.Bundle A := by
  have hi : (A.proj ⊥).Iso :=
    ⟨by rw [StrictZero.proj_bot]; exact Ob.ker_id A, by rw [StrictZero.proj_bot]; exact Ob.im_id A⟩
  constructor
  · intro h
    exact (bundle_iso_iff (A.proj_on ⊥) hi).mpr h.bundle
  · intro h
    exact ⟨bot_le, (bundle_iso_iff (A.proj_on ⊥) hi).mp h⟩

theorem saturated_full (A : W.C.Ob) : W.Saturated A A.full :=
  saturated_of_le W le_rfl fun _ h _ => h

end CohSat

section CohSatImpl
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {f : W.C.Arr}

theorem saturated_eq_of_eta
    (h : W.Saturated A U) (k : W.Saturated A V) (e : W.η.cut U = W.η.cut V) : U = V :=
  le_antisymm ((saturated_le_iff k h.le).mpr e.le) ((saturated_le_iff h k.le).mpr e.ge)

theorem saturated_comap
    (h : W.Saturated B V) (hf : Arr.On f A B) : W.Saturated A (f.comap V) := by
  apply saturated_of_le W (hf.src ▸ f.comap_le_full V)
  intro U u e
  have hu' : U ≤ f.src.full := hf.src.symm ▸ u
  rw [← arr_map_le_iff_le_comap f hu', saturated_le_iff h (hf.tgt ▸ f.map_le_full U)]
  rw [cut_mapT W.η hu']
  exact (arr_map_le_iff_le_comap (W.η.arr f)
      ((cut_mono W.η hu').trans_eq ((cut_fullT W.η f.src).trans (congrArg Ob.full (W.η.src_arr f).symm)))).mpr
    (e.trans_eq (cut_comapT W.η (hf.tgt.symm ▸ h.le)))

theorem saturated_inf
    (h : W.Saturated A U) (k : W.Saturated A V) : W.Saturated A (U ⊓ V) := by
  apply saturated_of_le W (inf_le_left.trans h.le)
  intro Z z e
  exact le_inf ((saturated_le_iff h z).mpr (e.trans (cut_mono W.η inf_le_left)))
    ((saturated_le_iff k z).mpr (e.trans (cut_mono W.η inf_le_right)))

theorem saturated_map
    (h : W.Saturated A U) (hf : Arr.On f A B)
    (k : W.Saturated B f.im) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  have hu' : U ≤ f.src.full := hf.src.symm ▸ h.le
  apply saturated_of_le W (hf.tgt ▸ f.map_le_full U)
  intro V v e
  have hv' : V ≤ f.tgt.full := hf.tgt.symm ▸ v
  have le_im : V ≤ f.im :=
    (saturated_le_iff k v).mpr (e.trans (cut_mono W.η (f.map_le_im U)))
  rw [← arr_map_comap_of_le f le_im]
  apply f.map_mono
  rw [saturated_le_iff h (hf.src ▸ f.comap_le_full V), cut_comapT W.η hv']
  have h1 : (W.η.arr f).comap (W.η.cut V) ≤ (W.η.arr f).comap (W.η.cut (f.map U)) :=
    (W.η.arr f).comap_mono e
  rw [← cut_comapT W.η (f.map_le_full U)] at h1
  rwa [arr_comap_map_of_le f l hu'] at h1

theorem saturated_ker
    (h : W.Bundle B) (hf : Arr.On f A B) : W.Saturated A f.ker := by
  rw [← arr_comap_bot f]
  exact saturated_comap ((saturated_bot W).mpr h) hf

theorem exists_saturated (W : Coh) [W.Strict] {A : W.C.Ob} {U : W.C.Cut} (u : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := by
  obtain ⟨T, t, e, b⟩ := W.exists_torsion (A.quot U)
  have h : W.Saturated (A.quot U) T := ⟨t, b⟩
  refine ⟨(A.proj U).comap T, saturated_comap h (A.proj_on U), ?_⟩
  rw [cut_comapT W.η (by rw [Ob.tgt_proj]; exact t), e, Arr.comap_bot, ← cut_kerT W.η, Ob.ker_proj u]

theorem sat_of_cut (W : Coh) [W.Strict] {A : W.C.Ob} {U : W.C.Cut} (u : U ≤ A.full) :
    W.Saturated A (W.sat A (W.η.cut U)) ∧ W.η.cut (W.sat A (W.η.cut U)) = W.η.cut U :=
  Classical.epsilon_spec (exists_saturated W u)

theorem saturated_sat_eq
    (h : W.Saturated A U) (e : W.η.cut U = X) : W.sat A X = U := by
  subst X
  obtain ⟨k, l⟩ := sat_of_cut W h.le
  exact saturated_eq_of_eta k h l

theorem le_sat (W : Coh) [W.Strict] {A : W.C.Ob} {U : W.C.Cut} (u : U ≤ A.full) :
    U ≤ W.sat A (W.η.cut U) := by
  obtain ⟨h, e⟩ := sat_of_cut W u
  exact (saturated_le_iff h u).mpr e.ge

theorem sat_full (W : Coh) [W.Strict] (A : W.C.Ob) : W.sat A (W.η.ob A).full = A.full :=
  saturated_sat_eq (saturated_full W A) (cut_fullT W.η A)

theorem bundle_sat_bot (h : W.Bundle A) : W.sat A ⊥ = ⊥ :=
  saturated_sat_eq ((saturated_bot W).mpr h) (cut_botT W.η)

theorem bundle_reg (h : W.Bundle A) (u : U ≤ A.full) :
    W.Reg A (W.η.cut U) :=
  ⟨⟨h, (cut_mono W.η u).trans_eq (cut_fullT W.η A)⟩, U, u, rfl⟩

theorem bundle_reg_of_eq (h : W.Bundle A) (u : U ≤ A.full)
    (e : W.η.cut U = X) : W.Reg A X := e ▸ bundle_reg h u

theorem bundle_reg_bot (h : W.Bundle A) : W.Reg A ⊥ :=
  bundle_reg_of_eq h bot_le (cut_botT W.η)

theorem bundle_reg_full (h : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  bundle_reg_of_eq h le_rfl (cut_fullT W.η A)

theorem bundle_reg_im (h : W.Bundle B) (t : f.tgt = B) :
    W.Reg B (W.η.arr f).im :=
  bundle_reg_of_eq h (t ▸ f.im_le_full) (cut_imT W.η f)

theorem bundle_reg_ker (h : W.Bundle A) (s : f.src = A) :
    W.Reg A (W.η.arr f).ker :=
  bundle_reg_of_eq h (s ▸ f.ker_le_full) (cut_kerT W.η f)

theorem reg_saturated (h : W.Reg A X) :
    W.Saturated A (W.sat A X) := by
  obtain ⟨_, u, rfl⟩ := h.lift; exact (sat_of_cut W u).1

theorem reg_eta_sat (h : W.Reg A X) :
    W.η.cut (W.sat A X) = X := by
  obtain ⟨_, u, rfl⟩ := h.lift; exact (sat_of_cut W u).2

theorem reg_sat_le (h : W.Reg A X) :
    W.sat A X ≤ A.full := (reg_saturated h).le

theorem reg_le_sat_iff (h : W.Reg A X) (u : U ≤ A.full) :
    U ≤ W.sat A X ↔ W.η.cut U ≤ X := by
  rw [saturated_le_iff (reg_saturated h) u, reg_eta_sat h]

theorem reg_sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y ∧ W.η.cut (W.sat A X ⊓ W.sat A Y) = X ⊓ Y := by
  have he : W.η.cut (W.sat A X ⊓ W.sat A Y) = X ⊓ Y := by
    rw [cut_infT W.η (reg_sat_le h) (reg_sat_le k), reg_eta_sat h, reg_eta_sat k]
  exact ⟨saturated_sat_eq (saturated_inf (reg_saturated h) (reg_saturated k)) he, he⟩

theorem reg_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.Reg A (X ⊓ Y) :=
  bundle_reg_of_eq h.bundle (inf_le_left.trans (reg_sat_le h)) (reg_sat_inf h k).2

theorem reg_eta_sup_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊔ W.sat A Y) = X ⊔ Y := by
  rw [cut_supT W.η, reg_eta_sat h, reg_eta_sat k]

theorem reg_sup (h : W.Reg A X) (k : W.Reg A Y) :
    W.Reg A (X ⊔ Y) :=
  bundle_reg_of_eq h.bundle (sup_le (reg_sat_le h) (reg_sat_le k)) (reg_eta_sup_sat h k)

theorem reg_eta_map_sat (h : W.Reg A X) (s : f.src = A) :
    W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map X := by
  rw [cut_mapT W.η (s.symm ▸ reg_sat_le h), reg_eta_sat h]

theorem reg_map (h : W.Reg A X)
    (b : W.Bundle B) (hf : Arr.On f A B) : W.Reg B ((W.η.arr f).map X) :=
  bundle_reg_of_eq b (hf.tgt ▸ f.map_le_full _) (reg_eta_map_sat h hf.src)

theorem reg_eta_comap_sat (k : W.Reg B Y) (t : f.tgt = B) :
    W.η.cut (f.comap (W.sat B Y)) = (W.η.arr f).comap Y := by
  rw [cut_comapT W.η (t.symm ▸ reg_sat_le k), reg_eta_sat k]

theorem reg_comap (k : W.Reg B Y)
    (a : W.Bundle A) (hf : Arr.On f A B) : W.Reg A ((W.η.arr f).comap Y) :=
  bundle_reg_of_eq a (hf.src ▸ f.comap_le_full _) (reg_eta_comap_sat k hf.tgt)

theorem reg_sat_comap (k : W.Reg B Y) (hf : Arr.On f A B) :
    W.sat A ((W.η.arr f).comap Y) = f.comap (W.sat B Y) :=
  saturated_sat_eq (saturated_comap (reg_saturated k) hf) (reg_eta_comap_sat k hf.tgt)

theorem bundle_sat_ker
    (b : W.Bundle B) (hf : Arr.On f A B) : W.sat A (W.η.arr f).ker = f.ker :=
  saturated_sat_eq (saturated_ker b hf) (cut_kerT W.η f)

theorem deg_full (W : Coh) [W.Strict] (A : W.C.Ob) : W.deg A (W.η.ob A).full = W.d A := by
  rw [Coh.deg, sat_full]; rfl

theorem bundle_deg_bot (a : W.Bundle A) : W.deg A ⊥ = 0 := by
  rw [Coh.deg, bundle_sat_bot a, W.charge.zero]

theorem charge_le_deg (W : Coh) [W.Strict] {A : W.C.Ob} {U : W.C.Cut} {X : W.G.Cut}
    (u : U ≤ A.full) (e : W.η.cut U = X) : W.charge U ≤ W.deg A X := by
  subst X
  exact charge_le W (le_sat W u) (sat_of_cut W u).1.le (sat_of_cut W u).2.symm

theorem sat_eq_of_le (W : Coh) [W.Strict] {A : W.C.Ob} {U : W.C.Cut} {X : W.G.Cut}
    (u : U ≤ A.full) (e : W.η.cut U = X) (l : W.deg A X ≤ W.charge U) :
    W.sat A X = U := by
  subst X
  exact (eq_of_charge_le W (le_sat W u) (sat_of_cut W u).1.le (sat_of_cut W u).2.symm l).symm

theorem saturated_deg_eq
    (h : W.Saturated A U) (e : W.η.cut U = X) : W.deg A X = W.charge U := by
  rw [Coh.deg, saturated_sat_eq h e]

theorem supermod (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) := by
  unfold Coh.deg
  rw [← W.charge.val, (reg_sat_inf h k).1]
  exact add_le_add le_rfl (charge_le_deg W (sup_le (reg_sat_le h) (reg_sat_le k)) (reg_eta_sup_sat h k))

theorem map_balance
    (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.charge (W.sat B Y ⊔ f.map (W.sat A X)) := by
  have eq := charge_gap_map W.charge f (hf.src.symm ▸ reg_sat_le h) (W.sat B Y)
  rw [hf.src, charge_gap_eq_sup, Charge.gap, sup_comm (f.map (W.sat A X))] at eq
  have h1 : W.deg A (X ⊓ (W.η.arr f).comap Y) = W.charge (W.sat A X ⊓ f.comap (W.sat B Y)) := by
    unfold Coh.deg
    rw [(reg_sat_inf h (reg_comap k h.bundle hf)).1, reg_sat_comap k hf]
  rw [h1]
  unfold Coh.deg
  linarith [eq]

theorem eta_sup_map_sat
    (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat B Y ⊔ f.map (W.sat A X)) = Y ⊔ (W.η.arr f).map X := by
  rw [cut_supT W.η, reg_eta_sat k, reg_eta_map_sat h hf.src]

theorem map_supermod
    (hf : Arr.On f A B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B (Y ⊔ (W.η.arr f).map X) := by
  rw [map_balance hf h k]
  exact add_le_add le_rfl (charge_le_deg W
    (sup_le (reg_sat_le k) (hf.tgt ▸ f.map_le_full _)) (eta_sup_map_sat hf h k))

theorem deg_ker_im
    (hf : Arr.On f A B) (b : W.Bundle B) :
    W.d A ≤ W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im := by
  have eq : W.charge f.im + W.charge f.ker = W.d A := by
    rw [← hf.src]; exact charge_arr_add_ker W.charge f
  rw [← eq, Coh.deg, bundle_sat_ker b hf, add_comm]
  exact add_le_add le_rfl (charge_le_deg W (hf.tgt ▸ f.im_le_full) (cut_imT W.η f))

end CohSatImpl

/-! ### Clear cuts on neutral bundles -/

structure Clear (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : Prop extends W.Reg A X where
  neutral : W.Neutral A
  eq : W.deg A X = 0

section ClearOps
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {X Y : W.G.Cut}

theorem clear_of_nonneg (hx : W.Reg A X) (h : W.Neutral A) (h' : 0 ≤ W.deg A X) :
    Clear W A X :=
  ⟨hx, h, le_antisymm (h.le hx) h'⟩

theorem neutral_clear_bot (a : W.Neutral A) : Clear W A ⊥ :=
  ⟨bundle_reg_bot a.bundle, a, bundle_deg_bot a.bundle⟩

theorem neutral_clear_full (a : W.Neutral A) : Clear W A (W.η.ob A).full :=
  ⟨bundle_reg_full a.bundle, a, (deg_full W A).trans a.eq⟩

theorem clear_inf (h : Clear W A X) (k : Clear W A Y) : Clear W A (X ⊓ Y) := by
  apply clear_of_nonneg (reg_inf h.toReg k.toReg) h.neutral
  have := supermod h.toReg k.toReg
  have := h.neutral.le (reg_sup h.toReg k.toReg)
  linarith [h.eq, k.eq]

theorem clear_sup (h : Clear W A X) (k : Clear W A Y) : Clear W A (X ⊔ Y) := by
  apply clear_of_nonneg (reg_sup h.toReg k.toReg) h.neutral
  have := supermod h.toReg k.toReg
  have := h.neutral.le (reg_inf h.toReg k.toReg)
  linarith [h.eq, k.eq]

theorem clear_sat_sup (h : Clear W A X) (k : Clear W A Y) :
    W.sat A (X ⊔ Y) = W.sat A X ⊔ W.sat A Y := by
  apply sat_eq_of_le W (sup_le (reg_sat_le h.toReg) (reg_sat_le k.toReg))
    (reg_eta_sup_sat h.toReg k.toReg)
  have v := W.charge.val (W.sat A X) (W.sat A Y)
  rw [← (reg_sat_inf h.toReg k.toReg).1] at v
  have hx := h.eq
  have hy := k.eq
  have hi := (clear_inf h k).eq
  have hs := (clear_sup h k).eq
  unfold Coh.deg at hx hy hi hs ⊢
  linarith

theorem clear_map_sat (h : Clear W A X) {g : W.C.Arr} (hg : Arr.On g A B) (b : W.Neutral B) :
    Clear W B ((W.η.arr g).map X) ∧ W.sat B ((W.η.arr g).map X) = g.map (W.sat A X) := by
  have hm := map_supermod hg h.toReg (bundle_reg_bot b.bundle)
  rw [bundle_deg_bot b.bundle, add_zero, bot_sup_eq] at hm
  have hc_map : Clear W B ((W.η.arr g).map X) :=
    clear_of_nonneg (reg_map h.toReg b.bundle hg) b
      (by linarith [h.eq, h.neutral.le (reg_inf h.toReg (reg_comap (bundle_reg_bot b.bundle) h.bundle hg))])
  refine ⟨hc_map, ?_⟩
  apply sat_eq_of_le W (hg.tgt ▸ g.map_le_full _) (reg_eta_map_sat h.toReg hg.src)
  have hk := map_supermod hg (bundle_reg_full h.bundle) (bundle_reg_bot b.bundle)
  rw [deg_full, h.neutral.eq, bundle_deg_bot b.bundle] at hk
  have hc_ker : Clear W A (W.η.arr g).ker := by
    apply clear_of_nonneg (bundle_reg_ker h.bundle hg.src) h.neutral
    have heq : (W.η.ob A).full ⊓ (W.η.arr g).comap ⊥ = (W.η.arr g).ker := by
      rw [Arr.comap_bot, inf_eq_right.mpr ((cut_kerT W.η g).symm ▸ (cut_mono W.η (hg.src ▸ g.ker_le_full)).trans_eq (cut_fullT W.η A))]
    rw [heq] at hk
    have := b.le (bundle_reg_im b.bundle hg.tgt)
    rw [Arr.map_full (by rw [W.η.src_arr, hg.src]), bot_sup_eq] at hk
    linarith [h.neutral.eq]
  have hx := h.eq
  have hm_eq := hc_map.eq
  have hinf := (clear_inf h hc_ker).eq
  rw [charge_map_eq_gap W.charge (hg.src.symm ▸ reg_sat_le h.toReg), Charge.gap,
      ← bundle_sat_ker b.bundle hg, ← (reg_sat_inf h.toReg hc_ker.toReg).1]
  unfold Coh.deg at hx hm_eq hinf ⊢
  linarith

end ClearOps

end Conjectures.Bsd.ClosureStFinishService.LocalAux
