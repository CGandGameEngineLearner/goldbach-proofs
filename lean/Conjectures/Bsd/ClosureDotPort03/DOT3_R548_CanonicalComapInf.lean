import Conjectures.Bsd.ClosureDotPort03.DOT3_R546_CanonicalMapSup
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem rel_comap_R548 {C : Sheet} (f i a b : C.Arr)
    (hs : a.src=b.src) (ha : a.tgt=f.src) (hb : b.tgt=i.src) (ht : f.tgt=i.tgt)
    (hpair : ∀ x : C.El, x ∈ f.src.full → ∀ y : C.El, y ∈ i.src.full →
      ∃ z ∈ a.src.full, a z=x ∧ b z=y) :
    f.comap i.im = a.map ((f.comp a)-(i.comp b)).ker := by
  have pa : (f.comp a).Par (i.comp b) := ⟨hs,ht⟩
  have e (z : C.El) : z ∈ ((f.comp a)-(i.comp b)).ker ↔
      z ∈ a.src.full ∧ f (a z)=i (b z) := by
    rw [Sheet.Arr.mem_ker,Sheet.Arr.sub_apply pa]
    change (z ∈ a.src.full ∧ f (a z)-i (b z)=0) ↔ _
    exact and_congr_right (fun _ => ⟨sub_eq_zero.mp,sub_eq_zero.mpr⟩)
  apply Sheet.Cut.ext
  intro x
  constructor
  · intro hx
    obtain ⟨hx,hfim⟩ := Sheet.Arr.mem_comap.mp hx
    obtain ⟨y,hy,ey⟩ := Sheet.Arr.mem_im.mp hfim
    obtain ⟨z,hz,az,bz⟩ := hpair x hx y hy
    refine Sheet.Arr.mem_map.mpr ⟨z,(e z).mpr ⟨hz,?_⟩,az⟩
    exact (congrArg f.run az).trans (ey.symm.trans (congrArg i.run bz).symm)
  · intro hx
    obtain ⟨z,hz,az⟩ := Sheet.Arr.mem_map.mp hx
    obtain ⟨_,eq⟩ := (e z).mp hz
    refine Sheet.Arr.mem_comap.mpr ⟨?_,?_⟩
    · have zz : a z ∈ f.src.full := ha ▸ a.apply_mem z
      exact az ▸ zz
    · exact Sheet.Arr.mem_im.mpr ⟨b z,hb ▸ b.apply_mem z,eq.symm.trans (congrArg f.run az)⟩

theorem map_neg_dom_R548 {C D : Sheet} (F : C.Map D) (f : C.Arr)
    (a : F.Dom f.src) (b : F.Dom f.tgt) : F.arr (-f) = -(F.arr f) := by
  let u := F.arr f
  let v := F.arr (-f)
  have p : u.Par v := ⟨(F.src_arr f).trans (F.src_arr (-f)).symm,(F.tgt_arr f).trans (F.tgt_arr (-f)).symm⟩
  have e : u+v = (F.ob f.src).zero (F.ob f.tgt) :=
    (F.arr_add' f (-f) (Sheet.Arr.Par.refl f) a b).symm.trans ((congrArg F.arr (Sheet.Arr.add_neg_arr f)).trans (map_zero_dom_R544 F a b))
  refine Sheet.Arr.extA v (-u) p.src.symm p.tgt.symm ?_
  intro x
  have z : u x+v x=0 := (Sheet.Arr.add_apply p x).symm.trans ((Sheet.Arr.congr_apply e x).trans (Sheet.Ob.zero_apply _ _ x))
  change v x = -u x
  exact add_left_cancel (z.trans (add_neg_cancel (u x)).symm)

theorem map_sub_dom_R548 {C D : Sheet} (F : C.Map D) {f k : C.Arr} (p : f.Par k)
    (a : F.Dom f.src) (b : F.Dom f.tgt) : F.arr (f-k)=F.arr f-F.arr k :=
  (F.arr_add' f (-k) (show f.Par (-k) from p) a b).trans
    (congrArg (fun z : D.Arr => F.arr f+z) (map_neg_dom_R548 F k (p.src ▸ a) (p.tgt ▸ b)))

theorem mapped_projections_pair_R548 {C D : Sheet} (F : C.Map D) (A B : C.Ob)
    (da : F.Dom A) (db : F.Dom B) : ∀ x : D.El, x ∈ (F.ob A).full → ∀ y : D.El, y ∈ (F.ob B).full →
    ∃ z ∈ (F.arr (A.fst B)).src.full, F.arr (A.fst B) z=x ∧ F.arr (A.snd B) z=y := by
  let a := F.arr (A.fst B)
  let b := F.arr (A.snd B)
  let l := F.arr (A.inl B)
  let r := F.arr (A.inr B)
  have ds := F.dom_plus da db
  have al : a.comp l = (F.ob A).id := (F.arr_comp' (A.fst B) (A.inl B) rfl da ds da).symm.trans ((congrArg F.arr (Sheet.Ob.fst_inl (X:=A) (Y:=B))).trans (F.arr_id' A da))
  have ar : a.comp r = (F.ob B).zero (F.ob A) := (F.arr_comp' (A.fst B) (A.inr B) rfl db ds da).symm.trans ((congrArg F.arr (Sheet.Ob.fst_inr (X:=A) (Y:=B))).trans (map_zero_dom_R544 F db da))
  have bl : b.comp l = (F.ob A).zero (F.ob B) := (F.arr_comp' (A.snd B) (A.inl B) rfl da ds db).symm.trans ((congrArg F.arr (Sheet.Ob.snd_inl (X:=A) (Y:=B))).trans (map_zero_dom_R544 F da db))
  have br : b.comp r = (F.ob B).id := (F.arr_comp' (A.snd B) (A.inr B) rfl db ds db).symm.trans ((congrArg F.arr (Sheet.Ob.snd_inr (X:=A) (Y:=B))).trans (F.arr_id' B db))
  have lt : l.tgt=a.src := (F.tgt_arr (A.inl B)).trans (F.src_arr (A.fst B)).symm
  have rt : r.tgt=a.src := (F.tgt_arr (A.inr B)).trans (F.src_arr (A.fst B)).symm
  intro x hx y hy
  refine ⟨l x+r y,Sheet.Cut.add_mem _ (lt ▸ l.apply_mem x) (rt ▸ r.apply_mem y),?_,?_⟩
  · change a (l x+r y)=x
    calc
      _ = a (l x)+a (r y) := map_add a.run _ _
      _ = (F.ob A).id x+ (F.ob B).zero (F.ob A) y := congrArg₂ (· + ·) (Sheet.Arr.congr_apply al x) (Sheet.Arr.congr_apply ar y)
      _ = x := by rw [Sheet.Ob.id_apply hx,Sheet.Ob.zero_apply,add_zero]
  · change b (l x+r y)=y
    calc
      _ = b (l x)+b (r y) := map_add b.run _ _
      _ = (F.ob A).zero (F.ob B) x+(F.ob B).id y := congrArg₂ (· + ·) (Sheet.Arr.congr_apply bl x) (Sheet.Arr.congr_apply br y)
      _ = y := by rw [Sheet.Ob.zero_apply,Sheet.Ob.id_apply hy,zero_add]

theorem canonicalAct_comap_R548 {C D : Sheet} [C.Reg] (F : C.Map D) [F.MidExact] [F.ClosedSub]
    (f : C.Arr) (da : F.Dom f.src) (db : F.Dom f.tgt) {U : C.Cut} (u : U ≤ f.tgt.full) :
    canonicalAct_R544 F f.src (f.comap U) = (F.arr f).comap (canonicalAct_R544 F f.tgt U) := by
  let i := f.tgt.incl U
  have it : i.tgt=f.tgt := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have mi : i.Mono := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have ii : i.im=U := by unfold i Sheet.Ob.incl; exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr u)
  have di : F.Dom i.src := Sheet.Map.ClosedSub.sub_closed (F:=F) mi (it.symm ▸ db)
  let a := f.src.fst i.src
  let b := f.src.snd i.src
  let k := (f.comp a)-(i.comp b)
  have ds : F.Dom (f.src.plus i.src) := F.dom_plus da di
  have pc : (f.comp a).Par (i.comp b) := ⟨rfl,it.symm⟩
  have hsrc : f.comap i.im = a.map k.ker := rel_comap_R548 f i a b rfl rfl rfl it.symm (by
    intro x hx y hy
    refine ⟨f.src.zip i.src x y,Sheet.Ob.zip_mem _ _,?_,?_⟩
    · exact (Sheet.Ob.fst_zip (X:=f.src) (Y:=i.src) x y).trans (Sheet.Ob.id_apply hx)
    · exact (Sheet.Ob.snd_zip (X:=f.src) (Y:=i.src) x y).trans (Sheet.Ob.id_apply hy))
  have hk : F.arr k = ((F.arr f).comp (F.arr a))-((F.arr i).comp (F.arr b)) := calc
    _ = F.arr (f.comp a)-F.arr (i.comp b) := map_sub_dom_R548 F pc ds db
    _ = _ := congrArg₂ (· - ·) (F.arr_comp' f a rfl ds da db) (F.arr_comp' i b rfl ds di (it.symm ▸ db))
  have fsa : (F.arr a).tgt=(F.arr f).src := (F.tgt_arr a).trans (F.src_arr f).symm
  have fsb : (F.arr b).tgt=(F.arr i).src := (F.tgt_arr b).trans (F.src_arr i).symm
  have ss : (F.arr a).src=(F.arr b).src := (F.src_arr a).trans (F.src_arr b).symm
  have tt : (F.arr f).tgt=(F.arr i).tgt := (F.tgt_arr f).trans ((congrArg F.ob it.symm).trans (F.tgt_arr i).symm)
  have htgt := rel_comap_R548 (F.arr f) (F.arr i) (F.arr a) (F.arr b) ss fsa fsb tt (by
    intro x hx y hy
    exact mapped_projections_pair_R548 F f.src i.src da di x ((F.src_arr f) ▸ hx) y ((F.src_arr i) ▸ hy))
  have ia : canonicalAct_R544 F f.tgt U = (F.arr i).im := by
    have e := canonicalAct_image_R545 F i di (it.symm ▸ db)
    rwa [it,ii] at e
  have e : f.comap U = a.map k.ker := (congrArg f.comap ii).symm.trans hsrc
  calc
    _ = canonicalAct_R544 F f.src (a.map k.ker) := congrArg (canonicalAct_R544 F f.src) e
    _ = (F.arr a).map (canonicalAct_R544 F a.src k.ker) := canonicalAct_map_R546 F a ds da k.ker_le_full
    _ = (F.arr a).map (F.arr k).ker := congrArg (fun Z : D.Cut => (F.arr a).map Z) (canonicalAct_kernel_R544 F k ds db)
    _ = (F.arr a).map (((F.arr f).comp (F.arr a))-((F.arr i).comp (F.arr b))).ker := congrArg (fun z : D.Arr => (F.arr a).map z.ker) hk
    _ = (F.arr f).comap (F.arr i).im := htgt.symm
    _ = _ := congrArg (fun Z : D.Cut => (F.arr f).comap Z) ia.symm

theorem canonicalAct_inf_R548 {C D : Sheet} [C.Reg] (F : C.Map D) [F.MidExact] [F.ClosedSub]
    {X : C.Ob} (d : F.Dom X) {U V : C.Cut} (u : U ≤ X.full) (v : V ≤ X.full) :
    canonicalAct_R544 F X (U ⊓ V) = canonicalAct_R544 F X U ⊓ canonicalAct_R544 F X V := by
  let i := X.incl U
  have it : i.tgt=X := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have mi : i.Mono := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have ii : i.im=U := by unfold i Sheet.Ob.incl; exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr u)
  have dt : F.Dom i.tgt := it.symm ▸ d
  have ds : F.Dom i.src := Sheet.Map.ClosedSub.sub_closed (F:=F) mi dt
  have vi : V ≤ i.tgt.full := it.symm ▸ v
  have me : i.map (i.comap V)=U⊓V := (Sheet.Arr.map_comap i V).trans (congrArg (fun Z : C.Cut => Z ⊓ V) ii)
  have ca := canonicalAct_map_R546 F i ds dt (Sheet.Arr.comap_le_full i V)
  have cb := canonicalAct_comap_R548 F i ds dt vi
  have ci := canonicalAct_image_R545 F i ds dt
  rw [it,me] at ca
  rw [it] at cb
  rw [it,ii] at ci
  calc
    _ = (F.arr i).map (canonicalAct_R544 F i.src (i.comap V)) := ca
    _ = (F.arr i).map ((F.arr i).comap (canonicalAct_R544 F X V)) := congrArg (fun Z : D.Cut => (F.arr i).map Z) cb
    _ = (F.arr i).im ⊓ canonicalAct_R544 F X V := Sheet.Arr.map_comap (F.arr i) _
    _ = _ := congrArg (fun Z : D.Cut => Z ⊓ canonicalAct_R544 F X V) ci.symm
end Dot3Private
