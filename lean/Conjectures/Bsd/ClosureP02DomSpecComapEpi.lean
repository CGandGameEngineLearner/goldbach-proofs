import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04b
import Conjectures.Bsd.ClosureP02DomChargeSpec

theorem Conjectures.Bsd.ClosureP02DomSpecComapEpi : (∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Strict] (v : W.Place) (A B : W.C.Ob) (Y : W.G.Cut) (f : W.C.Arr) (h : ℝ), v.Dom B Y → 0 ≤ h → W.Bundle A → Conjectures.Bsd.SeedC03.Sheet.Arr.On f A B → (v.redArr h f).Epi → v.spec h A ((W.η.arr f).comap Y) = (v.redArr h f).comap (v.spec h B Y)) := by
  classical
  open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
    ClosureP02DomChargeSpecAux in
    intro W inst v A B Y f h dy hh ha hf epi
    have proj_zero {D : W.C.Ob} {U V : W.C.Cut} (hu : U ≤ D.full) (hv : V ≤ D.full)
        (hUV : W.η.cut U ≤ W.η.cut V) : W.η.cut ((D.proj V).map U) = ⊥ := by
      have src : (D.proj V).src = D := Sheet.Coker.proj_src D _ _
      have ker : (D.proj V).ker = V := (Sheet.Coker.proj_ker D _ _).trans (inf_eq_left.mpr hv)
      have e := rho_map W.η (D.proj V) U (by rwa [src])
      have eq : W.η.cut (U ⊓ V) = W.η.cut U ⊓ W.η.cut V :=
        Sheet.Map.PP.inf U V (Sheet.Map.Total.all D) hu hv
      rw [ker,eq,inf_eq_left.mpr hUV] at e
      exact cut_eq_bot_of_len (by linarith only [e])
    have proj_le {D : W.C.Ob} {U V : W.C.Cut} (hu : U ≤ D.full) (hv : V ≤ D.full)
        (hp : (D.proj V).map U = ⊥) : U ≤ V := by
      have src : (D.proj V).src = D := Sheet.Coker.proj_src D _ _
      have ker : (D.proj V).ker = V := (Sheet.Coker.proj_ker D _ _).trans (inf_eq_left.mpr hv)
      intro x hx
      have hm : (D.proj V).run x ∈ (D.proj V).map U := mem_map.mpr ⟨x,hx,rfl⟩
      rw [hp] at hm
      have hk : x ∈ (D.proj V).ker := mem_ker.mpr ⟨by rw [src]; exact hu hx,mem_bot.mp hm⟩
      rwa [ker] at hk
    have sat_le {D : W.C.Ob} {U V : W.C.Cut} (hu : U ≤ D.full) (hv : W.Saturated D V)
        (hUV : W.η.cut U ≤ W.η.cut V) : U ≤ V :=
      proj_le hu hv.le ((W.bundle_iff _).mp hv.bundle (map_le (D.proj V) U) (proj_zero hu hv.le hUV))
    have tor_cut {D : W.C.Ob} {U : W.C.Cut} (hu : U ≤ D.full)
        (hzero : W.η.cut U = ⊥) (small : W.charge U ≤ 0) : U = ⊥ := by
      let i := D.incl U
      have hi : i.im = U := (Sheet.Reg.incl_im D _ _).trans (inf_eq_left.mpr hu)
      have hk : i.ker = ⊥ := Sheet.Reg.incl_mono D _ _
      have e := phi_im (fun X => len (W.η.cut X)) (rho_map W.η) i
      rw [hi,hk,hzero,cut_bot,Sheet.Cut.len_bot,rho_full,zero_add] at e
      have c := phi_im W.charge (fun g _ => W.charge.map g) i
      rw [hi,hk,W.charge.zero,add_zero] at c
      have hbot : i.src.full = ⊥ := by
        by_contra hn
        exact (not_lt.mpr small) (c.symm ▸ (W.tor_pos (A:=i.src) e.symm hn) : 0 < W.charge U)
      rw [← hi,Sheet.Arr.im,hbot,map_bot]
    have tor_red (D : W.C.Ob) : W.η.cut (v.red h D).full = ⊥ := by
      have eq : W.η.ob (v.tape h * D) = W.η.ob (v.tape h) * W.η.ob D := by
        have g : (W.η.split (v.tape h) D).src = W.η.ob (v.tape h * D) :=
          (W.η.splits.split_on _ _).src
        rw [Sheet.Map.StrictMul.split_id _ _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)] at g
        exact g.symm
      apply cut_eq_bot_of_len
      rw [rho_full]
      change len (W.η.ob (v.tape h * D)).full = 0
      rw [eq, Sheet.Rectangle.full_mul,Sheet.ProductLength.len_mul (X:=W.η.ob (v.tape h)) (Y:=W.η.ob D) le_rfl le_rfl]
      exact mul_eq_zero_of_left (tape_r v hh) _
    let g := W.η.arr f
    let r := v.redArr h f
    let X := g.comap Y
    have gs : g.src = W.η.ob A := (W.η.src_arr f).trans (congrArg W.η.ob hf.src)
    have gt : g.tgt = W.η.ob B := (W.η.tgt_arr f).trans (congrArg W.η.ob hf.tgt)
    have rs : r.src = v.red h A := by
      change ((v.tape h).id * f).src = _
      rw [Sheet.Tensor.src_mul,hf.src]
      rfl
    have rt : r.tgt = v.red h B := by
      change ((v.tape h).id * f).tgt = _
      rw [Sheet.Tensor.tgt_mul,hf.tgt]
      rfl
    have host : W.Host A X := ⟨ha,by rw [← gs]; exact comap_le g Y⟩
    have mkreg (yr : W.Reg B Y) : W.Reg A X := by
      obtain ⟨U,hu,eu⟩ := yr.lift
      refine ⟨host, f.comap U, ?_, ?_⟩
      · rw [← hf.src]
        exact comap_le f U
      · have eq : W.η.cut (f.comap U) = (W.η.arr f).comap (W.η.cut U) :=
          Sheet.Map.PP.comap f U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)
          (by rw [hf.tgt]; exact hu)
        rw [eq,eu]
    have dx : v.Dom A X := ⟨host,dy.ok.imp_right mkreg⟩
    have bound {D : W.C.Ob} {Z : W.G.Cut} (k : v.Dom D Z) :
        v.spec h D Z ≤ (v.red h D).full := by
      rcases k.ok with e|e
      · exact e.spec_le hh k.toHost
      rw [v.spec_reg hh e,Coh.Place.red,Sheet.Rectangle.full_mul]
      exact mul_le_mul_cut le_rfl (sat_spec e).1.le
    have xy : g.map X ≤ Y := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact (mem_comap.mp hy).2
    have mapxy : r.map (v.spec h A X) ≤ v.spec h B Y := by
      rcases dy.ok with e|e
      · exact e.map_spec hh host dy.toHost hf xy
      have xr := mkreg e
      have sa := sat_spec xr
      have sb := sat_spec e
      have us : W.sat A X ≤ f.src.full := by rw [hf.src]; exact sa.1.le
      have atB : f.map (W.sat A X) ≤ B.full := by rw [← hf.tgt]; exact map_le f _
      have st : f.map (W.sat A X) ≤ W.sat B Y := by
        apply sat_le atB sb.1
        have eq : W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map (W.η.cut (W.sat A X)) :=
          Sheet.Map.PP.map f _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) us
        rw [eq,sa.2,sb.2]
        exact xy
      rw [v.spec_reg hh xr,v.spec_reg hh e]
      change ((v.tape h).id * f).map ((v.tape h).full * W.sat A X) ≤ (v.tape h).full * W.sat B Y
      rw [Sheet.Rectangle.map_mul (by exact le_rfl) us]
      exact mul_le_mul_cut (map_le _ _) st
    let U := v.spec h A X
    let V := r.comap (v.spec h B Y)
    have uv : U ≤ V := by
      intro x hx
      apply mem_comap.mpr
      refine ⟨?_, mapxy (mem_map.mpr ⟨x,hx,rfl⟩)⟩
      rw [rs]
      exact bound dx hx
    have vb : V ≤ (v.red h A).full := by rw [← rs]; exact comap_le r _
    have ge : W.r A + len Y - W.r B ≤ len X := by
      have yb : Y ≤ g.tgt.full := by rw [gt]; exact dy.le
      have ib : g.im ≤ g.tgt.full := map_le g _
      have inter : g.map X = g.im ⊓ Y := by
        refine le_antisymm (le_inf ?_ xy) ?_
        · intro t ht
          obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
          exact mem_map.mpr ⟨x,(mem_comap.mp hx).1,rfl⟩
        · intro t ht
          have hi : t ∈ g.im := (inf_le_left (b:=Y) : g.im ⊓ Y ≤ g.im) ht
          have hy : t ∈ Y := (inf_le_right : g.im ⊓ Y ≤ Y) ht
          obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
          exact mem_map.mpr ⟨x,mem_comap.mpr ⟨hx,hy⟩,rfl⟩
      have l1 := g.len_map_add (comap_le g Y)
      rw [inf_eq_right.mpr (ker_le_comap g Y),inter] at l1
      have l2 := phi_im len (fun f _ => f.len_map_add) g
      have l3 := len_val g.im Y
      have l4 := len_mono (sup_le ib yb)
      rw [gs] at l2
      rw [gt] at l4
      change len (W.η.ob A).full + len Y - len (W.η.ob B).full ≤ len (g.comap Y)
      linarith only [l1,l2,l3,l4]
    have redCost {D : W.C.Ob} (hd : W.Bundle D) :
        W.charge (v.red h D).full = v.weight * h * W.r D := by
      have sw := charge_swap W.charge (X:=D) (Y:=v.tape h) le_rfl le_rfl
      have val := W.d_mul hd (v.tape h)
      change W.charge (D * v.tape h).full = _ at val
      have td : W.d (v.tape h) = v.weight * h := tape_d v hh
      have tr : W.r (v.tape h) = 0 := tape_r v hh
      rw [Sheet.Rectangle.full_mul,td,tr,mul_zero,add_zero] at val
      rw [Coh.Place.red,Sheet.Rectangle.full_mul,sw,val,mul_comm]
    have cv : W.charge V ≤ W.charge U := by
      have im : r.im = r.tgt.full := epi
      have yb : v.spec h B Y ≤ r.im := by rw [im,rt]; exact bound dy
      have cr := W.charge.map r (comap_le r (v.spec h B Y))
      rw [map_comap_of_le_im r _ yb,inf_eq_right.mpr (ker_le_comap r _)] at cr
      have cf := phi_im W.charge (fun k _ => W.charge.map k) r
      rw [im,rt,rs,redCost ha,redCost dy.bundle] at cf
      rw [Conjectures.Bsd.ClosureP02DomChargeSpec W v B Y h dy hh] at cr
      have ig := mul_le_mul_of_nonneg_left ge (mul_nonneg v.pos.le hh)
      unfold V U
      rw [Conjectures.Bsd.ClosureP02DomChargeSpec W v A X h dx hh]
      linarith only [cr,cf,ig]
    have ub := uv.trans vb
    apply le_antisymm uv
    apply proj_le vb ub
    have vz : W.η.cut V ≤ W.η.cut U := (cut_mono W.η vb).trans (by rw [tor_red]; exact bot_le)
    apply tor_cut (map_le _ _) (proj_zero vb ub vz)
    let q := (v.red h A).proj U
    have qs : q.src = v.red h A := Sheet.Coker.proj_src _ _ _
    have qk : q.ker = U := (Sheet.Coker.proj_ker _ _ _).trans (inf_eq_left.mpr ub)
    have e := W.charge.map q (U:=V) (by rw [qs]; exact vb)
    rw [qk,inf_eq_right.mpr uv] at e
    exact (add_le_iff_nonpos_left).mp (e.le.trans cv)
