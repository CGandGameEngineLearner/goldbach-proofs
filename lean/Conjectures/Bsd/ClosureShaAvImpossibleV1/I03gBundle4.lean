import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03eBundle2
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03fBundle3



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.Tower

open Stage Obj Filter

variable {H : Stage} {M : H.Motion} {T S R : Tower M}

namespace Hom

def restrict (f : Tower.Hom (T) (S)) (V : S.Sub) (h : ∀ x, f x ∈ V) : Tower.Hom (T) (V.sub) where
  toAdd := f.toAdd.codRestrict V.sg h
  rolls s x := Subtype.ext (f.map_roll s x)
  safe := by
    intro a
    filter_upwards [f.safe a] with c hc d
    filter_upwards [hc d] with b hb
    obtain ⟨g,hg⟩ := hb
    have hr : g.range ≤ V.piece c d := by
      intro y hy
      obtain ⟨x,rfl⟩ := Obj.Hom.mem_range.mp hy
      obtain ⟨x,rfl⟩ := T.surj a b x
      obtain ⟨_,he⟩ := hg x
      exact Sub.mem_piece.mpr ⟨_,h x,he.symm⟩
    refine ⟨g.restrict _ hr, fun x => ?_⟩
    obtain ⟨hx,he⟩ := hg x
    exact ⟨hx, Subtype.ext he⟩

theorem incl_restrict (f : Tower.Hom (T) (S)) (V : S.Sub) (h : ∀ x, f x ∈ V) (x) :
    V.incl (f.restrict V h x) = f x := rfl

def descend (f : Tower.Hom (T) (S)) (U : T.Sub) (h : ∀ x ∈ U, f x = 0) : Tower.Hom (U.quot) (S) where
  toAdd := QuotientAddGroup.lift U.sg f.toAdd (fun _ hx => h _ hx)
  rolls s x := by
    obtain ⟨x,rfl⟩ := U.proj_surjective x
    exact f.map_roll s x
  safe := by
    intro a
    filter_upwards [f.safe a] with c hc d
    filter_upwards [hc d] with b hb
    obtain ⟨g,hg⟩ := hb
    have hk : U.piece a b ≤ g.ker := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Sub.mem_piece.mp hy
      obtain ⟨_,he⟩ := hg x
      rw [Obj.Hom.mem_ker, he, S.see_eq_zero]
      change f x ∈ _
      rw [h _ hx]
      exact (S.suf d).zero_mem
    refine ⟨g.descend _ hk, fun x => ?_⟩
    obtain ⟨x,rfl⟩ := U.qmap_surj x
    obtain ⟨hx,he⟩ := hg x
    refine ⟨hx, ?_⟩
    change g.descend _ hk (U.qsee a b (U.qmap a x)) = _
    rw [U.qsee_qmap, Obj.Hom.descend_proj]
    exact he

theorem descend_proj (f : Tower.Hom (T) (S)) (U : T.Sub) (h : ∀ x ∈ U, f x = 0) (x) :
    f.descend U h (U.proj x) = f x := rfl

variable (f : Tower.Hom (T) (S)) (U : T.Sub) (V : S.Sub) (h : f.Carries U V)
include h

def subMap : Tower.Hom (U.sub) (V.sub) :=
  (f.comp U.incl).restrict V fun x => h x.property

theorem incl_subMap (x) : V.incl (f.subMap U V h x) = f (U.incl x) := rfl

def quotMap : Tower.Hom (U.quot) (V.quot) :=
  (V.proj.comp f).descend U fun _ hx => (V.proj_eq_zero _).mpr (h hx)

theorem quotMap_proj (x) : f.quotMap U V h (U.proj x) = V.proj (f x) := rfl

variable {f U V}

theorem Sends.subMap {L K} (hs : f.Sends L K) :
    (f.subMap U V h).Sends (U.subLat L) (V.subLat K) := fun _ hx => hs hx

theorem Sends.quotMap {L K} (hs : f.Sends L K) :
    (f.quotMap U V h).Sends (U.quotLat L) (V.quotLat K) := by
  intro x hx
  obtain ⟨x,hx',rfl⟩ := U.mem_quotLat.mp hx
  exact V.mem_quotLat.mpr ⟨_,hs hx',rfl⟩

theorem Carries.subMap {U' V'} (hs : f.Carries U' V') (u : U' ≤ U) (v : V' ≤ V) :
    (f.subMap U V h).Carries (U.subSub U' u) (V.subSub V' v) :=
  fun _ hx => hs hx

theorem Carries.quotMap {U' V'} (hs : f.Carries U' V') (u : U ≤ U') (v : V ≤ V') :
    (f.quotMap U V h).Carries (U.quotSub U' u) (V.quotSub V' v) := by
  intro x hx
  obtain ⟨x,rfl⟩ := U.proj_surjective x
  rw [quotMap_proj, Sub.proj_mem_quotSub]
  exact hs (U.proj_mem_quotSub.mp hx)

end Hom

namespace Sub

theorem quotSub_mono (U : T.Sub) {V W} (v : U ≤ V) (w : U ≤ W) (h : V ≤ W) :
    U.quotSub V v ≤ U.quotSub W w :=
  AddSubgroup.map_mono h

variable (D N : T.Sub) (h : D ≤ N)

abbrev interval : Tower M := (D.quotSub N h).sub

def intervalLat (L : T.Lat) : (D.interval N h).Lat :=
  (D.quotSub N h).subLat (D.quotLat L)

def intervalSub (U : T.Sub) (hd : D ≤ U) (hn : U ≤ N) : (D.interval N h).Sub :=
  (D.quotSub N h).subSub (D.quotSub U hd) (D.quotSub_mono _ _ hn)

theorem intervalLat_mono : Monotone (D.intervalLat N h) :=
  (D.quotSub N h).subLat_mono.comp D.quotLat_mono

theorem intervalLat_down (L : T.Lat) (s) :
    D.intervalLat N h (L.down s) = (D.intervalLat N h L).down s := by
  rw [intervalLat, quotLat_down, subLat_down]; rfl

def cls : Tower.Hom N.sub (D.interval N h) :=
  D.proj.subMap N (D.quotSub N h) (fun _ hx => D.proj_mem_quotSub.mpr hx)

theorem incl_cls (x) :
    (D.quotSub N h).incl (D.cls N h x) = D.proj (N.incl x) := rfl

theorem cls_eq_zero (x) : D.cls N h x = 0 ↔ N.incl x ∈ D := by
  exact Subtype.ext_iff.trans (D.proj_eq_zero _)

theorem cls_surjective : Function.Surjective (D.cls N h) := by
  intro y
  obtain ⟨x,hx⟩ := D.proj_surjective y.val
  have hxN : x ∈ N := (D.proj_mem_quotSub (h := h)).mp (hx.symm ▸ y.property)
  exact ⟨⟨x,hxN⟩,Subtype.ext hx⟩

theorem mem_intervalLat (L) (y) : y ∈ D.intervalLat N h L ↔
    ∃ x ∈ N.subLat L, D.cls N h x = y := by
  rw [intervalLat, mem_subLat, mem_quotLat]
  constructor
  · rintro ⟨x,hx,e⟩
    have hxN : x ∈ N := (D.proj_mem_quotSub (h := h)).mp
      (by rw [e]; exact y.property)
    exact ⟨⟨x,hxN⟩,hx,Subtype.ext e⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨N.incl x,hx,rfl⟩

theorem cls_mem_intervalSub {U hd hn} (x) :
    D.cls N h x ∈ D.intervalSub N h U hd hn ↔ N.incl x ∈ U :=
  D.proj_mem_quotSub (h := hd)

theorem rank_interval : (D.interval N h).rank = N.rank - D.rank :=
  D.rank_quotSub h

theorem idx_intervalLat (L K) :
    (D.intervalLat N h L).idx (D.intervalLat N h K) = N.idx L K - D.idx L K := by
  rw [intervalLat, intervalLat, idx_subLat, idx_quotSub]

variable (U : T.Sub) (hd : D ≤ U) (hn : U ≤ N)

theorem rank_intervalSub :
    (D.intervalSub N h U hd hn).rank = U.rank - D.rank := by
  rw [intervalSub, rank_subSub, rank_quotSub]

theorem idx_intervalSub (L K) :
    (D.intervalSub N h U hd hn).idx (D.intervalLat N h L) (D.intervalLat N h K) =
    U.idx L K - D.idx L K := by
  rw [intervalSub, intervalLat, intervalLat, idx_subSub, idx_quotSub]

end Sub

namespace Hom
variable (f : Tower.Hom (T) (S)) (D N : T.Sub) (h : D ≤ N) (E P : S.Sub) (k : E ≤ P)
  (hd : f.Carries D E) (hn : f.Carries N P)

def intervalMap : Tower.Hom (D.interval N h) (E.interval P k) :=
  (f.quotMap _ _ hd).subMap _ _ (hd.quotMap hn h k)

theorem intervalMap_cls (x) :
    f.intervalMap D N h E P k hd hn (D.cls N h x) = E.cls P k (f.subMap N P hn x) := rfl

variable {f D N E P}

theorem Sends.intervalMap {L K} (hs : f.Sends L K) :
    (f.intervalMap D N h E P k hd hn).Sends (D.intervalLat N h L) (E.intervalLat P k K) :=
  (hs.quotMap hd).subMap _

theorem Carries.intervalMap {U V} (hs : f.Carries U V) {hu : D ≤ U} {hu' : U ≤ N}
    {hv : E ≤ V} {hv' : V ≤ P} :
    (f.intervalMap D N h E P k hd hn).Carries (D.intervalSub N h U hu hu')
      (E.intervalSub P k V hv hv') :=
  (hd.quotMap hn h k).subMap (hd.quotMap hs hu hv) _ _

end Hom
end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.Tower

open Stage Obj Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

variable {H : Stage} {M : H.Motion} {T S R : Tower M}

namespace Hom

theorem sends_tail (f : Tower.Hom (T) (S)) (L : T.Lat) : ∃ b, f.Sends L (S.tail b) := by
  obtain ⟨a,ha⟩ := L.upper
  obtain ⟨b,hb⟩ := (f.safe a).exists
  obtain ⟨_,_,h⟩ := (hb b).exists
  exact ⟨b, fun x hx => (h ⟨x,ha hx⟩).choose⟩

theorem sends_of_tail (f : Tower.Hom (T) (S)) (K : S.Lat) : ∃ a, f.Sends (T.tail a) K := by
  obtain ⟨b,hb⟩ := f.sends_tail (T.tail 0)
  obtain ⟨c,hc⟩ := K.lower
  have h := hb.down (c-b)
  rw [Lat.tail_down, Lat.tail_down, add_sub_cancel] at h
  exact ⟨_, fun _ hx => hc (h hx)⟩

end Hom

namespace Iso

variable (e : Tower.Iso (T) (S))

theorem bijective : Function.Bijective e := e.toEquiv.bijective

theorem hom_apply (x) : e.hom x = e x := rfl
theorem inv_apply (x) : e.inv x = e.symm x := rfl
theorem refl_apply (x : T) : refl T x = x := rfl
theorem trans_apply (f : Tower.Iso (S) (R)) (x) : e.trans f x = f (e x) := rfl
theorem symm_symm : e.symm.symm = e := rfl

theorem map_roll (s x) : e (T.roll s x) = S.roll s (e x) := e.hom.map_roll s x

theorem adm {P} (h : T.Adm P) : S.Adm (fun x => P (e.symm x)) := by
  intro a b
  obtain ⟨c,hc⟩ := e.inv.sends_tail (S.tail a)
  refine (h.project ((Reads.see a b).pre e.hom.safe) c).congr ?_
  intro y
  constructor
  · rintro ⟨x,hx,h',rfl⟩
    refine ⟨_,?_,rfl⟩
    change P (e.symm (e x))
    rwa [symm_apply_apply]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨e.symm x, hc x.property⟩,hx,?_⟩
    change ∃ h, S.see a b ⟨e (e.symm x),h⟩ = _
    rw [apply_symm_apply]
    exact ⟨x.property,rfl⟩

def lat (L : T.Lat) : S.Lat where
  sg := L.sg.comap e.inv.toAdd
  adm := e.adm L.adm
  lower := e.inv.sends_of_tail L
  upper := by
    obtain ⟨b,hb⟩ := e.hom.sends_tail L
    refine ⟨b, fun y hy => ?_⟩
    rw [← e.apply_symm_apply y]
    exact hb hy
  rolls := by
    intro s hs y hy
    change e.symm (S.roll s y) ∈ L
    rw [map_roll]
    exact L.rolls hs hy

def sub (U : T.Sub) : S.Sub where
  sg := U.sg.comap e.inv.toAdd
  adm := e.adm U.adm
  closed := by
    intro x hx
    apply U.closed (e.symm x)
    intro a
    obtain ⟨b,hb⟩ := e.inv.sends_of_tail (T.tail a)
    obtain ⟨y,hy,hxy⟩ := hx b
    exact ⟨e.symm y,hy,by rw [← map_sub]; exact hb hxy⟩
  rolls := by
    intro s y hy
    change e.symm (S.roll s y) ∈ U
    rw [map_roll]
    exact U.rolls s hy

theorem mem_lat (L x) : x ∈ e.lat L ↔ e.symm x ∈ L := Iff.rfl

private theorem i_lat_ext {T : Tower M} {L K : T.Lat} (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

private theorem i_sub_ext {T : Tower M} {U V : T.Sub} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

theorem apply_mem_lat (L x) : e x ∈ e.lat L ↔ x ∈ L := by simp [mem_lat, e.symm_apply_apply]

theorem lat_refl (L : T.Lat) : (refl T).lat L = L := i_lat_ext fun _ => Iff.rfl

theorem lat_trans (f : Tower.Iso (S) (R)) (L) : (e.trans f).lat L = f.lat (e.lat L) := i_lat_ext fun _ => Iff.rfl

theorem lat_symm_lat (L) : e.symm.lat (e.lat L) = L := i_lat_ext fun x => by
  change e.symm (e x) ∈ L ↔ x ∈ L; rw [e.symm_apply_apply]

theorem lat_lat_symm (L) : e.lat (e.symm.lat L) = L := e.symm.lat_symm_lat _

theorem lat_mono : Monotone e.lat := fun _ _ h _ hx => h hx

theorem mem_sub (L x) : x ∈ e.sub L ↔ e.symm x ∈ L := Iff.rfl

theorem apply_mem_sub (L x) : e x ∈ e.sub L ↔ x ∈ L := by simp [mem_sub, e.symm_apply_apply]

theorem sub_refl (L : T.Sub) : (refl T).sub L = L := i_sub_ext fun _ => Iff.rfl

theorem sub_trans (f : Tower.Iso (S) (R)) (L) : (e.trans f).sub L = f.sub (e.sub L) := i_sub_ext fun _ => Iff.rfl

theorem sub_symm_sub (L) : e.symm.sub (e.sub L) = L := i_sub_ext fun x => by
  change e.symm (e x) ∈ L ↔ x ∈ L; rw [e.symm_apply_apply]

theorem sub_sub_symm (L) : e.sub (e.symm.sub L) = L := e.symm.sub_symm_sub _

theorem sub_mono : Monotone e.sub := fun _ _ h _ hx => h hx

theorem lat_le {L K} : e.lat L ≤ K ↔ e.hom.Sends L K := by
  constructor
  · exact fun h _ hx => h ((e.apply_mem_lat ..).mpr hx)
  · intro h y
    obtain ⟨x,rfl⟩ := e.bijective.2 y
    rw [apply_mem_lat]
    exact fun hx => h hx

theorem sub_le {U V} : e.sub U ≤ V ↔ e.hom.Carries U V := by
  constructor
  · exact fun h _ hx => h ((e.apply_mem_sub ..).mpr hx)
  · intro h y
    obtain ⟨x,rfl⟩ := e.bijective.2 y
    rw [apply_mem_sub]
    exact fun hx => h hx

theorem lat_down (L : T.Lat) (s) : e.lat (L.down s) = (e.lat L).down s := i_lat_ext fun x => by
  obtain ⟨x,rfl⟩ := (S.roll s).surjective x
  simp [mem_lat, Lat.roll_mem_down, e.symm.map_roll]

theorem sends (L) : e.hom.Sends L (e.lat L) := e.lat_le.mp le_rfl
theorem carries (U) : e.hom.Carries U (e.sub U) := e.sub_le.mp le_rfl

theorem sub_eq {U V} (h : e.hom.Carries U V) (k : e.inv.Carries V U) : e.sub U = V :=
  le_antisymm (e.sub_le.mpr h) k

theorem lat_eq {L K} (h : e.hom.Sends L K) (k : e.inv.Sends K L) : e.lat L = K :=
  le_antisymm (e.lat_le.mpr h) k

theorem cut_sub (U L K) :
    (e.sub U).cut (e.lat L) (e.lat K) =
      (e.hom.win (e.sends L) (e.sends K)).map (U.cut L K) := Cut.ext fun z => by
  rw [Obj.Hom.mem_map, Sub.mem_cut]
  constructor
  · rintro ⟨⟨y,hy⟩,hyU,rfl⟩
    obtain ⟨x,rfl⟩ := e.bijective.2 y
    refine ⟨L.cls K ⟨x,(e.apply_mem_lat ..).mp hy⟩,
      Sub.mem_cut.mpr ⟨_,(e.apply_mem_sub U x).mp hyU,rfl⟩,?_⟩
    rw [Tower.Hom.win_cls]; rfl
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp hz
    rw [Tower.Hom.win_cls]
    exact ⟨_,(e.apply_mem_sub U x).mpr hx,rfl⟩

theorem win_injective (L K) :
    Function.Injective (e.hom.win (e.sends L) (e.sends K)) := by
  rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
  intro z
  obtain ⟨x,rfl⟩ := L.cls_surj K z
  simp [Obj.Hom.mem_ker, Tower.Hom.win_cls, Lat.cls_eq_zero, Cut.mem_bot, mem_lat,
    show ∀ a, e.symm (e.hom a) = a from e.symm_apply_apply]

theorem len_cut_sub (U L K) :
    len ((e.sub U).cut (e.lat L) (e.lat K)) = len (U.cut L K) := by
  rw [cut_sub, Obj.Hom.len_map_of_injective (e.win_injective L K)]

theorem idx_sub (U L K) : (e.sub U).idx (e.lat L) (e.lat K) = U.idx L K := by
  rw [Sub.idx, Sub.idx, len_cut_sub, len_cut_sub]

theorem rank_sub (U) : (e.sub U).rank = U.rank := by
  rw [U.rank_eq_idx 0, Sub.rank_eq_idx _ (e.lat 0), ← e.lat_down, idx_sub]

theorem sub_top : e.sub ⊤ = ⊤ := i_sub_ext fun _ => Iff.rfl

theorem idx_lat (L K) : (e.lat L).idx (e.lat K) = L.idx K := by
  simpa [sub_top, Sub.idx_top] using e.idx_sub ⊤ L K

include e in
theorem rank_eq : T.rank = S.rank := by
  simpa [sub_top, Sub.rank_top] using (e.rank_sub ⊤).symm

end Iso
end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

open Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tower.Hom

variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable (f : Tower.Hom (T) (S))

def shear : Tower.Iso (Tower.prod T S) (Tower.prod T S) :=
  ⟨(T.fst S).prod (T.snd S + f.comp (T.fst S)),
    (T.fst S).prod (T.snd S - f.comp (T.fst S)),
    fun _ => Prod.ext rfl (add_sub_cancel_right ..),
    fun _ => Prod.ext rfl (sub_add_cancel ..)⟩

def graph : (Tower.prod (T) (S)).Sub :=
  f.shear.sub ((⊤ : T.Sub).prod ⊥)

theorem mem_graph {z} : z ∈ f.graph ↔ f z.1 = z.2 := by
  change (True ∧ z.2 - f z.1 = 0) ↔ _
  rw [true_and,sub_eq_zero,eq_comm]

def graphIso : Tower.Iso (T) (f.graph.sub) :=
  ⟨(T.id.prod f).restrict _ (fun _ => (mem_graph _).mpr rfl),
    (T.fst S).comp f.graph.incl, fun _ => rfl,
    fun z => Subtype.ext (Prod.ext rfl ((mem_graph _).mp z.property))⟩

theorem rank_graph : f.graph.rank = T.rank :=
  f.graphIso.rank_eq.symm

variable {f}

theorem Sends.graphIso_lat {L K} (h : f.Sends L K) :
    f.graphIso.lat L = f.graph.subLat (L.prod K) :=
  f.graphIso.lat_eq (fun _ hx => ⟨hx,h hx⟩) (fun _ hx => hx.1)

theorem idx_graph {L K L' K'} (h : f.Sends L K) (h' : f.Sends L' K') :
    f.graph.idx (L.prod K) (L'.prod K') = L.idx L' := by
  rw [← Sub.idx_subLat, ← h.graphIso_lat, ← h'.graphIso_lat, Iso.idx_lat]

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Hom



section
noncomputable section
open Filter
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Stage Stage.Obj

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable {L K R : T.Lat} {a b c d : ℝ}

namespace Lat

theorem ev_down_le (L K : T.Lat) : ∀ᶠ s in atTop, L.down s ≤ K := by
  obtain ⟨a, ha⟩ : ∃ a, L ≤ T.tail a := L.upper
  obtain ⟨b, hb⟩ : ∃ b, T.tail b ≤ K := K.lower
  filter_upwards [eventually_ge_atTop (b-a)] with s hs
  refine (down_mono s ha).trans ?_
  beta_reduce
  rw [tail_down]
  exact (tail_anti (by linarith : b ≤ a+s)).trans hb

theorem ev_le_down (L K : T.Lat) : ∀ᶠ s in atBot, L ≤ K.down s := by
  obtain ⟨a, h⟩ := (ev_down_le L K).exists
  filter_upwards [eventually_le_atBot (-a)] with s hs
  exact le_trans (by simpa [Lat.down_down, Lat.down_zero] using Lat.down_mono (-a) h) (K.down_anti hs)

theorem ev_mem_down (L : T.Lat) (x : T) : ∀ᶠ s in atBot, x ∈ L.down s :=
  let ⟨a, h⟩ := T.cover x
  ((T.tail a).ev_le_down L).mono fun _ k => k h

theorem sep_down (L : T.Lat) {x : T} (h : ∀ b, x ∈ L.down b) : x = 0 :=
  T.sep x fun a => let ⟨b, hb⟩ := (L.ev_down_le (T.tail a)).exists; hb (h b)

end Lat

structure Rigid (T : Tower M) where
  sg : AddSubgroup T
  adm : T.Adm (· ∈ sg)
  closed (x) : (∀ a, ∃ y ∈ sg, x-y ∈ T.suf a) → x ∈ sg

def Sub.rigid (U : T.Sub) : T.Rigid :=
  ⟨_, U.adm, U.closed⟩

def Lat.rigid (L : T.Lat) : T.Rigid :=
  ⟨_, L.adm, fun x h => by
    obtain ⟨a, ha⟩ := L.lower
    obtain ⟨y, hy, ex⟩ := h a
    simpa using L.sg.add_mem (ha ex) hy⟩

namespace Rigid

variable {U V : T.Rigid}

theorem sg_injective : Function.Injective (sg : T.Rigid → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl

def cut (U : T.Rigid) (L K : T.Lat) : (L.window K).Cut :=
  (U.adm.isCut L K).cut

theorem mem_cut {z} :
    z ∈ U.cut L K ↔ ∃ x : L.sg, x.val ∈ U.sg ∧ L.cls K x = z := .rfl

theorem cls_mem (x : L.sg) (hx : x.val ∈ U.sg) :
    L.cls K x ∈ U.cut L K := mem_cut.mpr ⟨_, hx, rfl⟩

theorem cut_mono (h : U.sg ≤ V.sg) (L K : T.Lat) :
    U.cut L K ≤ V.cut L K := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
  exact cls_mem _ (h hx)

theorem mem_of_cuts (x : L.sg) (R : T.Lat)
    (h : ∀ᶠ b in atTop, L.cls (R.down b) x ∈ U.cut L (R.down b)) :
    x.val ∈ U.sg := by
  refine U.closed _ fun a => ?_
  obtain ⟨b, hb, k⟩ := (h.and (R.ev_down_le (T.tail a))).exists
  obtain ⟨y, hy, e⟩ := mem_cut.mp hb
  exact ⟨_, hy, k ((L.cls_eq_cls ..).mp e.symm)⟩

theorem le_of_cuts (R : T.Lat) (h : ∀ a b,
    U.cut (R.down a) (R.down b) ≤ V.cut (R.down a) (R.down b)) :
    U.sg ≤ V.sg := by
  intro x hx
  obtain ⟨a, ha⟩ := (R.ev_mem_down x).exists
  exact mem_of_cuts ⟨x, ha⟩ R (Eventually.of_forall fun b => h a b (cls_mem _ hx))

theorem cut_right (U : T.Rigid) (h : K ≤ R) :
    (Lat.trim (le_refl L) h).map (U.cut L K) = U.cut L R := Cut.ext fun z => by
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_cut.mp hw
    rw [Lat.trim_cls]
    exact cls_mem _ hx
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
    exact ⟨_, cls_mem x hx, Lat.trim_cls ..⟩

theorem cut_left' (U : T.Rigid) (hle : K ≤ L ∨ L ≤ K) (h : L ≤ R) :
    (Lat.trim h (le_refl K)).comap (U.cut R K) = U.cut L K := Cut.ext fun z => by
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rcases hle with k|k
  · rw [Obj.Hom.mem_comap, Lat.trim_cls]
    constructor
    · intro hz
      obtain ⟨y, hy, e⟩ := mem_cut.mp hz
      have d : y.val - x.val ∈ K := (R.cls_eq_cls ..).mp e
      have yl : y.val ∈ L := by simpa using L.add_mem (k d) x.property
      exact mem_cut.mpr ⟨⟨_, yl⟩, hy, (L.cls_eq_cls ..).mpr d⟩
    · intro hz
      obtain ⟨y, hy, e⟩ := mem_cut.mp hz
      exact mem_cut.mpr ⟨⟨_, h y.property⟩, hy, (R.cls_eq_cls ..).mpr ((L.cls_eq_cls ..).mp e)⟩
  · rw [(L.cls_eq_zero ..).mpr (k x.property)]
    exact iff_of_true (Cut.zero_mem _) (Cut.zero_mem _)

theorem cut_left (U : T.Rigid) (hle : K ≤ L) (h : L ≤ R) :
    (Lat.trim h (le_refl K)).comap (U.cut R K) = U.cut L K :=
  U.cut_left' (.inl hle) h

end Rigid

theorem Lat.complete_of_small {K : ℕ → T.Lat} (h : Antitone K)
    (hs : ∀ n, K n ≤ T.tail n) (x : ℕ → T)
    (hx : ∀ n, x (n+1) - x n ∈ K n) :
    ∃ y, ∀ n, y - x n ∈ K n := by
  obtain ⟨y, hy⟩ := T.complete x fun n => hs n (hx n)
  refine ⟨y, fun n => ?_⟩
  have approx (m : ℕ) (hm : n ≤ m) : x m - x n ∈ K n := by
    induction m, hm using Nat.le_induction with
    | base => simp [(K n).zero_mem]
    | succ m hm ih => simpa using (K n).add_mem (h hm (hx m)) ih
  obtain ⟨d, hd⟩ := (K n).lower
  let m := max n ⌈d⌉₊
  have dm : d ≤ m := (Nat.le_ceil d).trans (by exact_mod_cast le_max_right n ⌈d⌉₊)
  have i : y - x m ∈ K n := hd (T.anti dm (hy m))
  simpa using (K n).add_mem i (approx m (le_max_left ..))

structure Profile (R : T.Lat) where
  C (a b : ℝ) : ((R.down a).window (R.down b)).Cut
  right (a : ℝ) {b d : ℝ} (h : d ≤ b) :
    (Lat.trim le_rfl (R.down_anti h)).map (C a b) = C a d
  left {a c : ℝ} (h : c ≤ a) (b : ℝ) :
    (Lat.trim (R.down_anti h) le_rfl).comap (C c b) = C a b

def Rigid.profile (U : T.Rigid) (R : T.Lat) : Profile R where
  C _ _ := U.cut _ _
  right _ _ _ h := U.cut_right (R.down_anti h)
  left {a _} h b := U.cut_left' ((le_total a b).imp (fun h => R.down_anti h) (fun h => R.down_anti h)) (R.down_anti h)

namespace Profile

variable (P : Profile R)

def Good (x : T) : Prop :=
  ∀ a (hx : x ∈ R.down a), ∀ b, (R.down a).cls (R.down b) ⟨x, hx⟩ ∈ P.C a b

theorem agree (x : T) (ha : x ∈ R.down a) (hc : x ∈ R.down c) (b : ℝ) :
    (R.down a).cls (R.down b) ⟨x, ha⟩ ∈ P.C a b ↔
    (R.down c).cls (R.down b) ⟨x, hc⟩ ∈ P.C c b := by
  rcases le_total a c with h|h <;> rw [← P.left h, Obj.Hom.mem_comap, Lat.trim_cls]

theorem good_of_one (x : T) (hx : x ∈ R.down a)
    (h : ∀ b, (R.down a).cls (R.down b) ⟨x, hx⟩ ∈ P.C a b) : P.Good x :=
  fun _ k b => (P.agree x hx k b).mp (h b)

def sg : AddSubgroup T :=
  { carrier := Set.ofPred P.Good, zero_mem' := fun a _ b => show (R.down a).cls (R.down b) 0 ∈ _ from by simp [Cut.zero_mem], add_mem' := by
      intro x y hx hy
      obtain ⟨a, ha, k⟩ := ((R.ev_mem_down x).and (R.ev_mem_down y)).exists
      apply P.good_of_one _ ((R.down a).add_mem ha k)
      intro b
      change (R.down a).cls (R.down b) ((⟨x, ha⟩ : (R.down a).sg) + ⟨y, k⟩) ∈ _
      rw [map_add]
      exact Cut.add_mem _ (hx _ ha b) (hy _ k b), neg_mem' := by
      intro x hx
      obtain ⟨a, ha⟩ := (R.ev_mem_down x).exists
      apply P.good_of_one _ ((R.down a).neg_mem ha)
      intro b
      change (R.down a).cls (R.down b) (- (⟨x, ha⟩ : (R.down a).sg)) ∈ _
      rw [map_neg]
      exact Cut.neg_mem _ (hx _ ha b) }

private theorem seq {X : ℕ → Type*} (r : ∀ n, X n → X (n+1) → Prop)
    (h : ∀ n x, ∃ y, r n x y) (x : X 0) :
    ∃ z : ∀ n, X n, z 0 = x ∧ ∀ n, r n (z n) (z (n+1)) := by
  choose f hf using h
  exact ⟨Nat.rec x f, rfl, fun _ => hf _ _⟩

theorem lift {z} (hz : z ∈ P.C a b) :
    ∃ x : (R.down a).sg, P.Good x ∧ (R.down a).cls (R.down b) x = z := by
  obtain ⟨s, hsa, hsb, hsmall⟩ := ((eventually_ge_atTop a).and
    ((eventually_ge_atTop b).and (R.ev_down_le (T.tail 0)))).exists
  let t (n : ℕ) := s+n
  let K (n : ℕ) := R.down (t n)
  have tm : Monotone t := fun _ _ h => add_le_add_right (by exact_mod_cast h) _
  have k (n) : K n ≤ T.tail n := by
    simpa [K, t, Lat.down_down, Lat.tail_down] using Lat.down_mono (n:ℝ) hsmall
  let L := R.down a
  have link (n : ℕ) (d : ℝ) (h : d ≤ t n) {w} (hw : w ∈ P.C a d) :
      ∃ y : { y : L.sg // L.cls (K n) y ∈ P.C a (t n) }, L.cls (R.down d) y.val = w := by
    rw [← P.right a h, Obj.Hom.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨y, rfl⟩ := L.cls_surj _ v
    exact ⟨⟨y, hv⟩, (Lat.trim_cls le_rfl (R.down_anti h) y).symm⟩
  obtain ⟨x, hx⟩ := link 0 b (by simpa [t]) hz
  let X (n : ℕ) := { y : L.sg // L.cls (K n) y ∈ P.C a (t n) }

  obtain ⟨p, p0, step⟩ := seq (fun n (u : X n) (v : X (n+1)) =>
      L.cls (K n) v.val = L.cls (K n) u.val)
    (fun n u => link (n+1) _ (tm n.le_succ) u.property) x
  obtain ⟨y, hy⟩ := Lat.complete_of_small (R.down_anti.comp_monotone tm) k
    (fun n => (p n).val.val) (fun n => (L.cls_eq_cls ..).mp (step n))
  have yl : y ∈ L := by
    have h := R.down_anti (show a ≤ t 0 by simpa [t]) (hy 0)
    simpa using L.add_mem h (p 0).val.property
  refine ⟨⟨_, yl⟩, P.good_of_one _ yl (fun d => ?_), ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (d-s)
    have he : L.cls (K n) ⟨_, yl⟩ ∈ P.C a (t n) := by
      rw [(L.cls_eq_cls _ _ (p n).val).mpr (hy n)]
      exact (p n).property
    rw [← P.right a (by dsimp [t]; linarith : d ≤ t n), Obj.Hom.mem_map]
    exact ⟨_, he, Lat.trim_cls ..⟩
  · rw [← hx, ← p0]
    exact (L.cls_eq_cls ..).mpr (R.down_anti (show b ≤ t 0 by simpa [t]) (hy 0))

theorem adm : T.Adm P.Good := by
  intro c d
  let L := T.tail c
  let K := T.tail d
  obtain ⟨a, ha⟩ := (L.ev_le_down R).exists
  obtain ⟨b, hb, hb'⟩ := ((R.ev_down_le L).and (R.ev_down_le K)).exists
  let U := (Lat.trim ha (le_refl (R.down b))).comap (P.C a b)
  let f := T.tailIso c d
  let g := f.hom.comp (Lat.trim (le_refl L) hb')
  have e (x : L.sg) : g (L.cls (R.down b) x) = T.see c d x := by
    rw [show g = _ from rfl, Obj.Hom.comp_apply, Lat.trim_cls]
    exact T.tailIso_cls _ _ x
  refine (g.map U).isCut.congr fun z => ?_
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, rfl⟩ := L.cls_surj _ v
    rw [show U = _ from rfl, Obj.Hom.mem_comap, Lat.trim_cls] at hv
    obtain ⟨y, hy, eq⟩ := P.lift hv
    have dxy : y.val - x.val ∈ R.down b := ((R.down a).cls_eq_cls ..).mp eq
    have yl : y.val ∈ L := by simpa using L.add_mem (hb dxy) x.property
    rw [e]
    exact ⟨⟨_, yl⟩, hy, (T.see_eq_see ..).mpr (hb' dxy)⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ?_, e x⟩
    erw [show U = _ from rfl, Obj.Hom.mem_comap, Lat.trim_cls]
    exact hx _ _ _

def realize : T.Rigid where
  sg := P.sg
  adm := P.adm
  closed x h a ha b := by
    obtain ⟨d, hd⟩ := (R.down a ⊓ R.down b).lower
    obtain ⟨y, hy, k⟩ := h d
    have yl : y ∈ R.down a := by simpa using (R.down a).sub_mem ha (hd k).1
    rw [((R.down a).cls_eq_cls _ _ ⟨_, yl⟩).mpr (hd k).2]
    exact hy _ _ _

theorem realize_cut (a b : ℝ) :
    P.realize.cut (R.down a) (R.down b) = P.C a b := Cut.ext fun z => by
  rw [Rigid.mem_cut]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx _ _ _, P.lift⟩

end Profile

end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

namespace Tower
variable {H : Stage} {M : H.Motion} {T S : Tower M}

structure Challenge (f : Tower.Hom (T) (S)) where
  X : T.Sub
  Y : S.Sub
  U : T.Sub
  V : S.Sub
  left : U ≤ X
  right : Y ≤ V
  stop : f.Carries U Y
  pass : f.Carries X V
  balance : X.rank + Y.rank = U.rank + V.rank

namespace Challenge

structure Endpt (f : Tower.Hom (T) (S)) where
  src : T.Lat
  dst : S.Lat
  sends : f.Sends src dst

variable {f : Tower.Hom (T) (S)} (C : Challenge f) (a b : Endpt f)

namespace Endpt

instance : Preorder (Endpt f) := .lift (fun a => (a.src,a.dst))

def down (t : ℝ) : Endpt f := ⟨_,_,a.sends.down t⟩

def map : Stage.Obj.Hom (a.src.window b.src) (a.dst.window b.dst) :=
  f.win a.sends b.sends

theorem map_le {U V} (h : f.Carries U V) :
    (a.map b).map (U.cut a.src b.src) ≤ V.cut a.dst b.dst := by
  apply Obj.Hom.map_le.mpr
  intro _ hz
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp hz
  rw [map, Hom.win_cls]
  exact Tower.Sub.mem_cut.mpr ⟨_,h hx,rfl⟩

theorem trim_map {a b a' b' : Endpt f} (h : a ≤ a') (k : b ≤ b') :
    (Lat.trim h.2 k.2).comp (a.map b) = (a'.map b').comp (Lat.trim h.1 k.1) := by
  exact Obj.Hom.ext fun z => by
    obtain ⟨x, rfl⟩ := a.src.cls_surj b.src z
    simp only [map, Obj.Hom.comp_apply, Hom.win_cls, Lat.trim_cls]

end Endpt

def stopCut :=
  C.X.cut a.src b.src ⊓ (a.map b).comap (C.Y.cut a.dst b.dst)

def passCut :=
  (a.map b).map (C.X.cut a.src b.src) ⊔ C.Y.cut a.dst b.dst

theorem le_stopCut : C.U.cut a.src b.src ≤ C.stopCut a b :=
  le_inf (Tower.Sub.cut_mono C.left ..)
    (((a.map b).gc _ _).mp (a.map_le b C.stop))

theorem passCut_le : C.passCut a b ≤ C.V.cut a.dst b.dst :=
  sup_le (a.map_le b C.pass) (Tower.Sub.cut_mono C.right ..)

def loss : ℝ :=
  len (C.V.cut a.dst b.dst) - len (C.passCut a b)

def excess : ℝ :=
  len (C.stopCut a b) - len (C.U.cut a.src b.src)

theorem loss_nonneg : 0 ≤ C.loss a b :=
  sub_nonneg.mpr (len_mono (C.passCut_le a b))

theorem loss_le {b b' : Endpt f} (h : b ≤ b') :
    C.loss a b' ≤ C.loss a b := by
  have e : (Lat.trim (le_refl a.dst) h.2).map (C.passCut a b) = C.passCut a b' := by
    rw [passCut, passCut, Obj.Hom.map_sup, ← Obj.Hom.comp_map,
      Endpt.trim_map (le_refl a) h, Obj.Hom.comp_map]
    exact congrArg₂ (· ⊔ ·) (congrArg _ (C.X.rigid.cut_right h.1)) (C.Y.rigid.cut_right h.2)
  have e' : (Lat.trim (le_refl a.dst) h.2).map (C.V.cut a.dst b.dst) =
      C.V.cut a.dst b'.dst :=
    C.V.rigid.cut_right h.2
  rw [loss, loss, ← gap_of_ge (C.passCut_le _ _), ← gap_of_ge (C.passCut_le _ _),
    ← e, ← e']
  exact Obj.Hom.gap_map_le_map ..

theorem excess_le {a a' b : Endpt f} (k : b ≤ a) (h : a ≤ a') :
    C.excess a b ≤ C.excess a' b := by
  have e : (Lat.trim h.1 (le_refl b.src)).comap (C.stopCut a' b) = C.stopCut a b := by
    rw [stopCut, stopCut, Obj.Hom.comap_inf, ← Obj.Hom.comp_comap,
      ← Endpt.trim_map h (le_refl b), Obj.Hom.comp_comap]
    exact congrArg₂ (· ⊓ ·) (C.X.rigid.cut_left k.1 h.1)
      (congrArg _ (C.Y.rigid.cut_left k.2 h.2))
  have e' : (Lat.trim h.1 (le_refl b.src)).comap (C.U.cut a'.src b.src) =
      C.U.cut a.src b.src :=
    C.U.rigid.cut_left k.1 h.1
  rw [excess, excess, ← gap_of_ge (C.le_stopCut _ _), ← gap_of_ge (C.le_stopCut _ _),
    ← e, ← e']
  exact Obj.Hom.gap_comap_le_comap ..

def charge : ℝ :=
  C.X.idx a.src b.src + C.Y.idx a.dst b.dst -
    C.U.idx a.src b.src - C.V.idx a.dst b.dst

theorem charge_add (c) : C.charge a b + C.charge b c = C.charge a c := by
  unfold charge
  rw [← C.X.idx_add a.src b.src c.src, ← C.Y.idx_add a.dst b.dst c.dst,
    ← C.U.idx_add a.src b.src c.src, ← C.V.idx_add a.dst b.dst c.dst]
  ring

theorem charge_down (d) : C.charge a (a.down d) = 0 := by
  simp only [charge, Endpt.down, Tower.Sub.idx_down]
  rw [← add_mul, C.balance]
  ring

theorem excess_eq (m : M.unit = 1) {a b : Endpt f} (h : b ≤ a) :
    C.excess a b = C.loss a b + C.charge a b := by
  obtain ⟨h₁,h₂⟩ : b.src ≤ a.src ∧ b.dst ≤ a.dst := h
  simp only [excess, loss, stopCut, passCut, charge,
    Tower.Sub.idx_of_le _ h₁, Tower.Sub.idx_of_le _ h₂, m, div_one]
  linarith [(a.map b).len_grade (C.X.cut a.src b.src) (C.Y.cut a.dst b.dst)]

end Challenge
end Tower

end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

namespace Tower
variable {H : Stage} {M : H.Motion} {T S : Tower M}

theorem Sub.rollWin_mem_cut (U : T.Sub) (L K : T.Lat) (s) (z) :
    L.rollWin K s z ∈ U.cut (L.down s) (K.down s) ↔ z ∈ U.cut L K := by
  rw [Tower.Sub.mem_cut, Tower.Sub.mem_cut]
  constructor
  · rintro ⟨⟨x,hx⟩,hu,e⟩
    obtain ⟨x,rfl⟩ := (T.roll s).surjective x
    refine ⟨⟨x, Lat.roll_mem_down.mp hx⟩, (U.roll_mem s x).mp hu,
      (L.rollWin K s).injective ?_⟩
    rw [Lat.rollWin_cls]
    exact e
  · rintro ⟨x,hx,rfl⟩
    rw [Lat.rollWin_cls]
    exact ⟨_,(U.roll_mem _ _).mpr hx,rfl⟩

theorem Lat.len_eq_rollWin {L K : T.Lat} {s} {U : (L.window K).Cut}
    {V : ((L.down s).window (K.down s)).Cut}
    (h : ∀ z, L.rollWin K s z ∈ V ↔ z ∈ U) : len V = len U := by
  let g : Stage.Obj.Hom (M.twist s (L.window K)) ((L.down s).window (K.down s)) :=
    ⟨_,Motion.as_src.mp (L.semi_rollWin K s)⟩
  have e : g.map (M.twistCut s U) = V := by
    apply le_antisymm
    · exact Obj.Hom.map_le.mpr fun z hz => (h z).mpr hz
    intro y hy
    obtain ⟨z,rfl⟩ := (L.rollWin K s).surjective y
    exact Obj.Hom.mem_map.mpr ⟨z,(h z).mp hy,rfl⟩
  rw [← e, Obj.Hom.len_map_of_injective, Motion.len_twistCut]
  exact (L.rollWin K s).injective

namespace Challenge
variable {f : Tower.Hom (T) (S)} (C : Challenge f) (a b : Endpt f)

theorem Endpt.map_roll (s z) :
    (a.down s).map (b.down s) (a.src.rollWin b.src s z) =
      a.dst.rollWin b.dst s (a.map b z) := by
  obtain ⟨x,rfl⟩ := a.src.cls_surj b.src z
  simp only [Endpt.map, Endpt.down, Lat.rollWin_cls, Hom.win_cls]
  erw [Hom.win_cls]
  apply congrArg
  exact Subtype.ext (f.map_roll ..)

theorem excess_down (s) : C.excess (a.down s) (b.down s) = C.excess a b := by
  unfold excess
  refine congrArg₂ (· - ·) (Lat.len_eq_rollWin (s:=s) fun z => ?_)
    (Lat.len_eq_rollWin (C.U.rollWin_mem_cut _ _ s))
  erw [stopCut, stopCut, Cut.mem_inf, Cut.mem_inf,
    Obj.Hom.mem_comap, Obj.Hom.mem_comap, Endpt.map_roll]
  exact and_congr (C.X.rollWin_mem_cut ..) (C.Y.rollWin_mem_cut ..)

theorem Endpt.ev_down_le : ∀ᶠ s in atTop, a.down s ≤ b :=
  (a.src.ev_down_le b.src).and (a.dst.ev_down_le b.dst)

theorem Endpt.down_down (s t) : (a.down s).down t = a.down (s+t) := by
  simp [Endpt.down, Lat.down_down]

theorem compare (m : M.unit = 1) (d) :
    ∃ d', C.loss a (a.down d) + C.charge a b ≤ C.loss b (b.down d') := by
  obtain ⟨s,hs⟩ : ∃ s, a ≤ b.down s :=
    ((a.src.ev_le_down b.src).and (a.dst.ev_le_down b.dst)).exists
  obtain ⟨t,hst,hta,htd⟩ := ((eventually_ge_atTop s).and ((b.ev_down_le a).and
    (b.ev_down_le (a.down d)))).exists
  refine ⟨t-s, ?_⟩
  have k : b.down (t-s) ≤ b :=
    ⟨b.src.down_le (sub_nonneg.mpr hst), b.dst.down_le (sub_nonneg.mpr hst)⟩
  calc
    _ ≤ C.loss a (b.down t) + C.charge a b := add_le_add (C.loss_le _ htd) le_rfl
    _ = C.excess a (b.down t) := by
      rw [C.excess_eq m hta, ← C.charge_add a b (b.down t), C.charge_down, add_zero]
    _ ≤ C.excess (b.down s) (b.down t) := C.excess_le hta hs
    _ = C.excess b (b.down (t-s)) := by
      simpa [Endpt.down_down] using C.excess_down b (b.down (t-s)) s
    _ = _ := by rw [C.excess_eq m k, C.charge_down, add_zero]

end Challenge
end Tower

end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable {a b c d : ℝ}

theorem Lat.Pane.q_eq {L K : T.Lat} (P : L.Pane K) (x y) :
    P.q x = P.q y ↔ x.val - y.val ∈ K := by
  rw [← sub_eq_zero, ← map_sub, P.ker]
  rfl

namespace Frame
variable (F : T.Frame)

theorem ev_le (L : T.Lat) : ∀ᶠ a in atBot, L ≤ F.lat a := by
  simpa only [down, zero_add] using L.ev_le_down (F.lat 0)

theorem ev_small (L : T.Lat) : ∀ᶠ a in atTop, F.lat a ≤ L := by
  simpa only [down, zero_add] using (F.lat 0).ev_down_le L

theorem ev_mem (x : T) : ∀ᶠ a in atBot, x ∈ F.lat a := by
  simpa only [down, zero_add] using (F.lat 0).ev_mem_down x

theorem sep {x : T} (h : ∀ a, x ∈ F.lat a) : x = 0 :=
  (F.lat 0).sep_down (fun a ↦ by rw [down]; exact h _)

theorem ext_of_mem {x y : T} (hx : x ∈ F.lat a) (hy : y ∈ F.lat a)
    (h : ∀ b, (F.pane a b).q ⟨x, hx⟩ = (F.pane a b).q ⟨y, hy⟩) :
    x = y :=
  sub_eq_zero.mp (F.sep fun b ↦ ((F.pane a b).q_eq ..).mp (h b))

theorem reconstruct (z : ∀ b, (F.pane a b).obj)
    (h : ∀ {b d} (hb : d ≤ b), F.trim le_rfl hb (z b) = z d) :
    ∃ x, ∀ b, (F.pane a b).q x = z b := by
  choose x hx using fun b ↦ (F.pane a b).surj (z b)
  have eq {b d} (hb : d ≤ b) : (x b).val - (x d).val ∈ F.lat d := by
    apply ((F.pane a d).q_eq (x b) (x d)).mp
    rw [hx d, ← h hb, ← hx b, trim_q]
  obtain ⟨s, hs⟩ := (F.ev_small (T.tail 0)).exists
  let t (n : ℕ) := s+n
  have mt : Monotone t := fun _ _ h ↦ by dsimp [t]; gcongr
  obtain ⟨y, hy⟩ := Lat.complete_of_small (F.anti.comp_monotone mt)
    (fun n ↦ by simpa [down, Lat.tail_down, t] using Lat.down_mono (n : ℝ) hs)
    (fun n ↦ (x (t n)).val)
    (fun n ↦ eq (mt n.le_succ))
  have close (b) : y - (x b).val ∈ F.lat b := by
    obtain ⟨n, hn⟩ := exists_nat_gt (b - s)
    have bn : b ≤ t n := by dsimp [t]; linarith
    simpa using (F.lat b).add_mem (F.anti bn (hy n)) (eq bn)
  have ya : y ∈ F.lat a := by
    simpa using (F.lat a).add_mem (close a) (x a).property
  refine ⟨⟨y, ya⟩, fun b ↦ ?_⟩
  rw [← hx b, Lat.Pane.q_eq]
  exact close b

theorem safe_of_panes (G : S.Frame) (f : T → S)
    (h : ∀ a b, ∃ g : Stage.Obj.Hom (F.pane a b).obj (G.pane a b).obj, ∀ x,
      ∃ hx, g ((F.pane a b).q x) = (G.pane a b).q ⟨f x.val, hx⟩) :
    Safe T S f := by
  intro i
  obtain ⟨a, ha⟩ := (F.ev_le (T.tail i)).exists
  filter_upwards [(G.lat a).upper_ev] with j hj l
  obtain ⟨b, hb⟩ := (G.ev_small (S.tail l)).exists
  filter_upwards [(F.lat b).lower_ev] with k hk
  obtain ⟨u, hu⟩ := (T.tailPane i k).map_ex (F.pane a b) T.id ha hk
  obtain ⟨v, hv⟩ := (G.pane a b).map_ex (S.tailPane j l) S.id hj hb
  obtain ⟨g, hg⟩ := h a b
  refine ⟨v.comp (g.comp u), fun x ↦ ?_⟩
  obtain ⟨hx, e⟩ := hg ⟨T.id x.val, ha x.property⟩
  refine ⟨hj hx, ?_⟩
  change v (g (u ((T.tailPane i k).q x))) = _
  erw [hu, e, hv]
  rfl

theorem liftHom (G : S.Frame)
    (g : ∀ a b, Stage.Obj.Hom (F.pane a b).obj (G.pane a b).obj)
    (comm : ∀ (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x),
      g c d (F.shift s ha hb x) = G.shift s ha hb (g a b x)) :
    ∃ f : Tower.Hom (T) (S), ∃ h : ∀ a, f.Sends (F.lat a) (G.lat a), ∀ a b x,
      g a b ((F.pane a b).q x) = (G.pane a b).q ⟨_, h a x.property⟩ := by
  have trim {a b c d} (ha : c ≤ a) (hb : d ≤ b) (x) :
      g c d (F.trim ha hb x) = G.trim ha hb (g a b x) := by
    have f0 := F.bars.trim_eq ha hb x
    have g0 := G.bars.trim_eq ha hb (g a b x)
    exact (congrArg (g c d) f0).trans ((comm 0 _ _ x).trans g0.symm)
  choose p hp using fun a x ↦ G.reconstruct (fun b ↦ g a b ((F.pane a b).q x))
    (by intro b d hb; rw [← trim, trim_q])
  have eq {a c} (h : c ≤ a) (x : (F.lat a).sg) :
      (p a x).val = (p c ⟨_, F.anti h x.property⟩).val := by
    apply G.ext_of_mem (G.anti h (p a x).property) (p c _).property
    intro b
    change _ = (G.pane c b).q (p c _)
    rw [← G.trim_q h le_rfl (p a x), hp, hp, ← trim, trim_q]
  choose depth hd using fun x ↦ (F.ev_mem x).exists
  let f (x : T) := (p (depth x) ⟨x, hd x⟩).val
  have rep (a) (x : (F.lat a).sg) : f x.val = (p a x).val := by
    rcases le_total a (depth x.val) with h | h
    · exact eq h _
    · exact (eq h x).symm
  have sends (a) {x} (hx : x ∈ F.lat a) : f x ∈ G.lat a := by
    have e : f x = _ := rep a ⟨x, hx⟩
    rw [e]
    exact (p a _).property
  have sq (a b) (x) :
      g a b ((F.pane a b).q x) = (G.pane a b).q ⟨_, sends a x.property⟩ := by
    rw [← hp]
    exact congrArg _ (Subtype.ext (rep a x).symm)
  have add (x y) : f (x+y) = f x + f y := by
    obtain ⟨a, hx, hy⟩ := ((F.ev_mem x).and (F.ev_mem y)).exists
    apply G.ext_of_mem (sends a ((F.lat a).add_mem hx hy))
      ((G.lat a).add_mem (sends a hx) (sends a hy))
    intro b
    refine (sq a b (⟨x, hx⟩ + ⟨y, hy⟩)).symm.trans ?_
    rw [map_add, map_add, sq, sq, ← map_add]
    rfl
  have zero : f 0 = 0 := by simpa using add 0 0
  have roll (s x) : f (T.roll s x) = S.roll s (f x) := by
    obtain ⟨a, hx⟩ := (F.ev_mem x).exists
    apply G.ext_of_mem (sends _ (F.roll_mem s hx)) (G.roll_mem s (sends _ hx))
    intro d
    have ha := le_refl (a + s)
    have hb := le_of_eq (sub_add_cancel d s).symm
    rw [← sq _ _ ⟨_, F.roll_mem s hx⟩, ← F.shift_q s ha hb ⟨_, hx⟩, comm, sq, shift_q]
  have safe := F.safe_of_panes G f (fun a b ↦ ⟨g a b, fun x ↦ ⟨_, sq a b x⟩⟩)
  exact ⟨⟨⟨⟨f, zero⟩, add⟩, roll, safe⟩, fun a _ hx ↦ sends a hx, sq⟩

end Frame

theorem liftHom (T S : Tower M) (g : ∀ a b, Stage.Obj.Hom (T.bar a b) (S.bar a b))
    (comm : ∀ (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x),
      g c d (T.bars.shift s ha hb x) = S.bars.shift s ha hb (g a b x)) :
    ∃ f : Tower.Hom (T) (S), ∃ h : ∀ a, f.Sends (T.tail a) (S.tail a), ∀ a b x,
      g a b (T.see a b x) = S.see a b ⟨_, h a x.property⟩ :=
  T.frame.liftHom S.frame g comm

namespace Lat

theorem liftHom (L : T.Lat) (K : S.Lat)
    (g : ∀ a b, Stage.Obj.Hom ((L.down a).window (L.down b)) ((K.down a).window (K.down b)))
    (comm : ∀ (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x),
      g c d (shiftWin s (L.down_down_le ha) (L.down_down_le hb) x) =
        shiftWin s (K.down_down_le ha) (K.down_down_le hb) (g a b x)) :
    ∃ f : Tower.Hom (T) (S), ∃ h : f.Sends L K, ∀ a b,
      f.win (h.down a) (h.down b) = g a b := by
  obtain ⟨f, hf, sq⟩ := L.frame.liftHom K.frame g comm
  change ∀ a, f.Sends (L.down a) (K.down a) at hf
  have h : f.Sends L K := by simpa [Lat.down_zero] using hf 0
  refine ⟨f, h, fun a b ↦ Obj.Hom.ext fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (L.down a).cls_surj (L.down b) z
  rw [Hom.win_cls]
  exact (sq a b x).symm

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Lat



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.Tower
open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR Stage Stage.Obj
variable {D : Stage} {M : D.Motion} {T S : Tower M}

theorem Lat.complete (L : T.Lat) (x : ℕ → T)
    (hx : ∀ n : ℕ, x (n+1) - x n ∈ L.down n) :
    ∃ y, ∀ n : ℕ, y - x n ∈ L.down n := by
  obtain ⟨d,h⟩ := (L.ev_down_le (T.tail 0)).exists
  obtain ⟨z,hz⟩ := Lat.complete_of_small
    ((L.down d).down_anti.comp_monotone (show Monotone ((↑) : ℕ → ℝ) by
      intro a b; exact_mod_cast fun h => h))
    (fun n => by simpa [Lat.tail_down] using Lat.down_mono (n:ℝ) h)
    (fun n => T.roll d (x n)) (fun n => by
      rw [Function.comp_apply,← map_sub, Lat.down_down,add_comm,← Lat.down_down,Lat.roll_mem_down]
      exact hx n)
  obtain ⟨y,rfl⟩ := (T.roll d).surjective z
  exact ⟨y, fun n => by
    rw [← Lat.roll_mem_down (s:=d),map_sub, Lat.down_down,add_comm,← Lat.down_down]; exact hz n⟩

namespace Hom

structure Onto (f : Tower.Hom (T) (S)) (L : T.Lat) (K : S.Lat) : Prop where
  sends : f.Sends L K
  lift : ∀ y ∈ K, ∃ x ∈ L, f x = y

variable {f : Tower.Hom (T) (S)} {L : T.Lat} {K : S.Lat}

theorem Onto.image (h : f.Onto L K) : L.sg.map f.toAdd = K.sg :=
  le_antisymm (AddSubgroup.map_le_iff_le_comap.mpr h.sends) fun _ => h.lift _

theorem Onto.down (h : f.Onto L K) (d) : f.Onto (L.down d) (K.down d) := by
  refine ⟨h.sends.down d,?_⟩
  intro y hy
  obtain ⟨_,h',rfl⟩ := Lat.mem_down.mp hy
  obtain ⟨x,hx,rfl⟩ := h.lift _ h'
  exact ⟨_,Lat.roll_mem_down.mpr hx,f.map_roll ..⟩

theorem Onto.surjective (h : f.Onto L K) : Function.Surjective f := by
  intro y
  obtain ⟨d,hy⟩ := (K.ev_mem_down y).exists
  obtain ⟨x,_,hx⟩ := (h.down d).lift y hy
  exact ⟨x,hx⟩

theorem Sends.onto (hf : f.Sends L K)
    (h : ∀ y ∈ K, ∃ x ∈ L, y - f x ∈ K.down 1) :
    f.Onto L K := by
  refine ⟨hf, ?_⟩
  intro y hy
  let Q (n : ℕ) := {x : T // x ∈ L ∧ y - f x ∈ K.down n}

  have step (n) (x : Q n) : ∃ z : Q (n+1), z.val - x.val ∈ L.down n := by
    obtain ⟨u,hu,e⟩ := Lat.mem_down.mp x.property.2
    obtain ⟨a,ha,k⟩ := h u hu
    have a' : T.roll n a ∈ L.down n := Lat.roll_mem_down.mpr ha
    refine ⟨⟨x.val + T.roll n a, L.add_mem x.property.1
      (L.down_le (Nat.cast_nonneg n) a'), ?_⟩,by simpa using a'⟩
    rw [map_add, ← sub_sub,← e,f.map_roll,← map_sub,
      Nat.cast_add,Nat.cast_one,add_comm,← Lat.down_down,Lat.roll_mem_down]
    exact k
  choose g hg using step
  let x (n) : Q n := Nat.rec (motive:=Q) ⟨0,L.zero_mem,by simpa [Lat.down_zero]⟩ g n
  obtain ⟨z,hz⟩ := L.complete (fun n => (x n).val) (fun n => hg n (x n))
  have z₀ : z - (x 0).val ∈ L := by simpa [Lat.down_zero] using hz 0
  refine ⟨z, by simpa using L.add_mem z₀ (x 0).property.1, ?_⟩
  apply sub_eq_zero.mp
  apply K.sep_down
  intro a
  obtain ⟨n,hn⟩ := exists_nat_gt a
  apply K.down_anti hn.le
  simpa using (K.down n).sub_mem (hf.down _ (hz n)) (x n).property.2

theorem Onto.iso [D.Strict] (h : f.Onto L K) (rank : T.rank = S.rank) :
    ∃ e : Tower.Iso (T) (S), e.hom = f ∧ e.lat L = K := by
  let w (a b : ℝ) := f.win (h.sends.down a) (h.sends.down b)
  have win (a b : ℝ) : Function.Bijective (w a b) := by
    have surj : Function.Surjective (w a b) := by
      intro y
      obtain ⟨⟨y,hy⟩,rfl⟩ := (K.down a).cls_surj _ y
      obtain ⟨x,hx,rfl⟩ := (h.down a).lift y hy
      exact ⟨_, f.win_cls _ _ ⟨x,hx⟩⟩
    refine ⟨Obj.Hom.ker_eq_bot.mp ?_,surj⟩
    have t := (w a b).rank ⊤
    rw [Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr surj,top_inf_eq,Obj.len_top,Obj.len_top] at t
    have aeq : ((L.down a).window (L.down b)).vol = ((K.down a).window (K.down b)).vol := by
      rw [Lat.vol_window, Lat.vol_window, gap,gap]
      rcases le_total a b with ab|ab
      · rw [inf_eq_right.mpr (L.down_anti ab),inf_eq_right.mpr (K.down_anti ab)]
        simp only [Lat.len_down,rank]; ring
      · rw [inf_eq_left.mpr (L.down_anti ab),inf_eq_left.mpr (K.down_anti ab),sub_self,sub_self]
    rw [aeq] at t
    exact (eq_of_len_eq bot_le (by rw [Cut.len_bot]; linarith)).symm

  have inj : Function.Injective f := by
    intro x y e
    obtain ⟨a,hx,hy⟩ := ((L.ev_mem_down x).and (L.ev_mem_down y)).exists
    apply sub_eq_zero.mp
    refine L.sep_down fun b => ((L.down a).cls_eq_cls _ ⟨x,hx⟩ ⟨y,hy⟩).mp ?_
    apply (win a b).1
    dsimp [w]
    rw [win_cls,win_cls]; congr 1; exact Subtype.ext e
  let g : S →+ T :=
    (AddEquiv.ofBijective f.toAdd ⟨inj,h.surjective⟩).symm.toAddMonoidHom
  have left (x) : g (f x) = x :=
    (AddEquiv.ofBijective f.toAdd ⟨inj,h.surjective⟩).symm_apply_apply _
  have right (y) : f (g y) = y :=
    (AddEquiv.ofBijective f.toAdd ⟨inj,h.surjective⟩).apply_symm_apply _
  have safe : Safe S T g := by
    refine K.frame.safe_of_panes L.frame g (fun a b => ?_)
    let d : Stage.Obj.Iso (((L.down a).window (L.down b))) (((K.down a).window (K.down b))) :=
      ⟨w a b,win a b⟩
    refine ⟨d.symm.hom,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,rfl⟩ := (h.down a).lift y hy
    dsimp only
    rw [left]
    refine ⟨hx, d.injective ?_⟩
    exact (d.apply_symm_apply _).trans (f.win_cls (h.sends.down a) (h.sends.down b) ⟨x,hx⟩).symm

  let e : Tower.Iso (T) (S) :=
    ⟨f,⟨g, fun s y => inj (by rw [right,map_roll,right]), safe⟩,left,right⟩
  refine ⟨e,rfl,e.lat_eq h.sends (fun y hy => ?_)⟩
  obtain ⟨x,hx,rfl⟩ := h.lift y hy
  change g (f x) ∈ L
  rwa [left]

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Hom



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

namespace Tower.Hom
variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable {f : Tower.Hom (T) (S)} {L : T.Lat} {N : S.Lat}

namespace Onto
variable (h : f.Onto L N)
include h

variable {U : T.Sub}

omit h in
private theorem mem_subImage_iff (hk : ∀ x, f x = 0 → x ∈ U) (x) :
    f x ∈ U.sg.map f.toAdd ↔ x ∈ U := by
  constructor
  · rintro ⟨y,hy,e : f y = f x⟩
    simpa using U.add_mem (hk (x-y) (by simp [e])) hy
  exact fun hx => ⟨x,hx,rfl⟩

def subImage (h : f.Onto L N) (hk : ∀ x, f x = 0 → x ∈ U) : S.Sub where
  sg := U.sg.map f.toAdd
  adm a b := by
    obtain ⟨s,hs⟩ := ((S.tail a).ev_le_down N).exists
    obtain ⟨c,hc⟩ := (L.down s).upper
    refine (U.adm.project ((Reads.see a b).pre f.safe) c).congr (fun z => ?_)
    constructor
    · rintro ⟨x,hx,_,e⟩; exact ⟨_, ⟨x,hx,rfl⟩,e⟩
    rintro ⟨⟨y,hy⟩,hu,e⟩
    obtain ⟨x,hx,rfl⟩ := (h.down s).lift _ (hs hy)
    exact ⟨⟨x,hc hx⟩,(mem_subImage_iff hk x).mp hu,hy,e⟩
  closed y hy := by
    obtain ⟨x,rfl⟩ := h.surjective y
    refine (mem_subImage_iff hk x).mpr (U.closed x (fun a => ?_))
    obtain ⟨s,hs⟩ := (L.ev_down_le (T.tail a)).exists
    obtain ⟨b,hb⟩ := (N.down s).lower
    obtain ⟨z,hz,e⟩ := hy b
    obtain ⟨d,hd,k⟩ := (h.down s).lift _ (hb e)
    exact ⟨x-d,(mem_subImage_iff hk _).mp (by simpa [k] using hz),by simpa [mem_tail] using hs hd⟩
  rolls := by
    rintro s _ ⟨x,hx,rfl⟩
    exact ⟨_, U.rolls s hx, f.map_roll ..⟩

theorem mem_subImage (hk : ∀ x, f x = 0 → x ∈ U) (x) :
    f x ∈ h.subImage hk ↔ x ∈ U :=
  mem_subImage_iff hk x

end Onto
end Tower.Hom
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}

theorem Reads.adm_zero {X : H.Obj} {R} (h : T.Reads X R) :
    T.Adm (fun x ↦ R x 0) := fun a b ↦
  (Adm.top.project ((h.arg 0).and (Reads.see a b)) a).congr fun _ ↦
    ⟨fun ⟨x, _, hx, _, e⟩ ↦ ⟨x, hx, e⟩,
     fun ⟨x, hx, e⟩ ↦ ⟨x, trivial, hx, x.property, e⟩⟩

namespace Lat
variable {L K P Q : T.Lat}

def Stable (U : (L.window K).Cut) : Prop :=
  ∀ ⦃s⦄ (hs : 0 ≤ s), ∀ ⦃x⦄, x ∈ U → shiftWin s (L.down_le hs) (K.down_le hs) x ∈ U

theorem stable_cut (P L K : T.Lat) : Stable (P.cut L K) := by
  intro s hs z hz
  obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
  rw [shiftWin_cls]
  exact mem_cut.mpr ⟨_, P.rolls hs hx, rfl⟩

theorem cut_mono (h : P ≤ Q) (L K) : P.cut L K ≤ Q.cut L K := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨_, h hx, rfl⟩

theorem cls_mem_cut_of_inf (h : L ⊓ K ≤ P) (x) :
    L.cls K x ∈ P.cut L K ↔ x.val ∈ P := by
  rw [mem_cut]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, e⟩
  have h' : x.val - y.val ∈ P :=
    h ⟨L.sub_mem x.property y.property, (L.cls_eq_cls ..).mp e.symm⟩
  simpa using P.add_mem h' hy

theorem cls_mem_cut (h : K ≤ P) (x) :
    L.cls K x ∈ P.cut L K ↔ x.val ∈ P :=
  cls_mem_cut_of_inf (inf_le_right.trans h) _

theorem cut_le_cut_iff (h : P ≤ L) (k : K ≤ Q) :
    P.cut L K ≤ Q.cut L K ↔ P ≤ Q :=
  ⟨fun g _ hx ↦ (cls_mem_cut k ⟨_, h hx⟩).mp (g (mem_cut.mpr ⟨_, hx, rfl⟩)),
    fun g ↦ cut_mono g _ _⟩

theorem ker_trim (h : L ≤ P) (k : K ≤ Q) : (trim h k).ker = Q.cut L K := Cut.ext fun z => by
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [cls_mem_cut k, Obj.Hom.mem_ker, trim_cls, cls_eq_zero]

theorem range_trim (h : P ≤ L) (K) : (trim h (le_refl K)).range = P.cut L K := Cut.ext fun z => by
  rw [Obj.Hom.mem_range, mem_cut]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := P.cls_surj K y
    rw [trim_cls]
    exact ⟨_, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, trim_cls h le_rfl ⟨_, hx⟩⟩

theorem inf_cut (L P K : T.Lat) : (L ⊓ P).cut L K = P.cut L K := by
  refine le_antisymm (cut_mono inf_le_right _ _) ?_
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨_, ⟨x.property, hx⟩, rfl⟩

theorem len_cut (P L K : T.Lat) : len (P.cut L K) = M.unit * gap (L ⊓ P) K := by
  rw [← inf_cut, ← range_trim inf_le_left, ← Obj.Hom.map_top,
    Obj.Hom.len_map_of_injective (trim_inj _ _ inf_le_right), Obj.len_top, vol_window]

theorem len_cut_of_le (h : K ≤ P) (k : P ≤ L) :
    len (P.cut L K) = M.unit * (len P - len K) := by
  rw [len_cut, inf_eq_right.mpr k, gap, inf_eq_right.mpr h]

variable {U V : (L.window K).Cut}

theorem adm_cls_mem (U : (L.window K).Cut) :
    T.Adm (fun x ↦ ∃ h, L.cls K ⟨x, h⟩ ∈ U) :=
  ((L.reads_cls K).post U.proj).adm_zero.congr fun _ ↦
    ⟨by rintro ⟨_, ⟨_, rfl⟩, e⟩; exact ⟨_, (U.proj_eq_zero _).mp e⟩,
     fun ⟨h, hx⟩ ↦ ⟨_, ⟨h, rfl⟩, (U.proj_eq_zero _).mpr hx⟩⟩

namespace Stable

def pull (h : Stable U) : T.Lat where
  sg := {
    carrier := {x | ∃ hx, L.cls K ⟨x, hx⟩ ∈ U}
    zero_mem' := ⟨L.zero_mem, by change L.cls K 0 ∈ U; simp [Cut.zero_mem]⟩, add_mem' := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨L.add_mem hx hy, ?_⟩
      change L.cls K (⟨x, hx⟩ + ⟨y, hy⟩) ∈ U
      rw [map_add]
      exact U.sg.add_mem hx' hy'
    neg_mem' := by
      rintro x ⟨hx, hx'⟩
      refine ⟨L.neg_mem hx, ?_⟩
      change L.cls K (-⟨x, hx⟩) ∈ U
      rw [map_neg]
      exact U.sg.neg_mem hx'
  }
  adm := adm_cls_mem U
  rolls := by
    rintro s hs x ⟨hx, hx'⟩
    have g := h hs hx'
    rw [shiftWin_cls] at g
    exact ⟨L.rolls hs hx, g⟩
  upper := by
    obtain ⟨a, ha⟩ := L.upper
    exact ⟨a, fun _ ⟨hx, _⟩ ↦ ha hx⟩
  lower := by
    obtain ⟨a, ha⟩ := (L ⊓ K).lower
    refine ⟨a, fun x hx ↦ ⟨(ha hx).1, ?_⟩⟩
    rw [(L.cls_eq_zero _ _).mpr (ha hx).2]
    exact U.sg.zero_mem

variable (h : Stable U)

theorem mem_pull {x} : x ∈ h.pull ↔ ∃ hx, L.cls K ⟨x, hx⟩ ∈ U := .rfl

theorem val_mem_pull (x : L.sg) : x.val ∈ h.pull ↔ L.cls K x ∈ U :=
  ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.property, hx⟩⟩

theorem pull_le : h.pull ≤ L := fun _ ⟨hx, _⟩ ↦ hx

theorem inf_le_pull : L ⊓ K ≤ h.pull := by
  rintro x ⟨hx, hx'⟩
  refine h.mem_pull.mpr ⟨hx, ?_⟩
  rw [(L.cls_eq_zero _ _).mpr hx']
  exact U.sg.zero_mem

theorem le_pull (k : K ≤ L) : K ≤ h.pull :=
  (le_inf k le_rfl).trans h.inf_le_pull

theorem cut_pull : h.pull.cut L K = U := Cut.ext fun z => by
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [cls_mem_cut_of_inf h.inf_le_pull, val_mem_pull]

theorem len_pull (k : K ≤ L) : len h.pull = len K + len U / M.unit := by
  rw [← congrArg len h.cut_pull, len_cut_of_le (h.le_pull k) h.pull_le,
    mul_div_cancel_left₀ _ M.pos.ne', add_sub_cancel]

end Stable

theorem pull_cut (h : K ≤ P) (k : P ≤ L) : (P.stable_cut L K).pull = P := by
  have extL : ∀ {A B : T.Lat}, (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
    intro A B hab; cases A; cases B; congr; exact SetLike.ext hab
  apply extL; intro x
  simp only [Stable.mem_pull, cls_mem_cut h]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨k hx, hx⟩⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Lat