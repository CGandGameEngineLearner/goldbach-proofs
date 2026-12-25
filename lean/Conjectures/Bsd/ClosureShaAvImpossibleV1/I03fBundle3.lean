import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03eBundle2
import Mathlib.Algebra.Colimit.DirectLimit



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

namespace Lat

structure Pane (L K : T.Lat) where
  obj : H.Obj
  q : L.sg →+ obj
  surj : Function.Surjective q
  ker (x) : q x = 0 ↔ x.val ∈ K
  reads : T.Reads obj (fun x z => ∃ h, q ⟨x,h⟩ = z)

theorem pane_exists (L K : T.Lat) : Nonempty (L.Pane K) := by
  obtain ⟨a,ha⟩ := L.upper
  obtain ⟨b,hb⟩ := K.lower
  let D := K.adm.trace a b
  let g := D.proj
  let r : L.sg →+ D.quot :=
    g.toAdd.comp ((T.see a b).comp (AddSubgroup.inclusion ha))
  have hr : T.Reads D.quot (fun x z => ∃ h, r ⟨x,h⟩ = z) :=
    ((L.adm.reads L.lower.choose_spec).and ((Reads.see a b).post g)).congr fun x z =>
      ⟨by rintro ⟨h,_,⟨_,rfl⟩,e⟩; exact ⟨h,e⟩,
       fun ⟨h,e⟩ => ⟨h,_,⟨ha h,rfl⟩,e⟩⟩
  have k : D.quot.IsCut (fun z => ∃ x, r x = z) :=
    (Adm.top.project hr a).congr fun _ =>
      ⟨fun ⟨_,_,_,e⟩ => ⟨_,e⟩,
       fun ⟨x,e⟩ => ⟨⟨_,ha x.property⟩,trivial,x.property,e⟩⟩

  let U := k.cut
  let q := r.codRestrict U.sg fun x => ⟨x,rfl⟩
  refine ⟨U.sub, q, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x,e⟩ := z.property
    exact ⟨x,Subtype.ext e⟩
  · intro x
    change (q x : U.sub) = 0 ↔ _
    rw [← U.incl_injective.eq_iff, map_zero]
    change D.proj (T.see a b ⟨_,ha x.property⟩) = 0 ↔ _
    rw [Cut.proj_eq_zero]
    constructor
    · rintro ⟨y,hy,e⟩
      have ht : (x:T) - (y:T) ∈ K := hb ((T.see_eq_see ..).mp e.symm)
      simpa using K.add_mem ht hy
    · exact fun hx => ⟨_,hx,rfl⟩
  · exact (hr.arg U.incl).congr fun x z =>
      exists_congr fun _ => ⟨fun h => U.incl_injective h, fun h => congrArg U.incl h⟩

def pane (L K : T.Lat) : L.Pane K := Classical.choice (pane_exists L K)

def window (L K : T.Lat) : H.Obj := (L.pane K).obj
def cls (L K : T.Lat) : L.sg →+ L.window K := (L.pane K).q

theorem cls_surj (L K : T.Lat) : Function.Surjective (L.cls K) := (L.pane K).surj
theorem cls_eq_zero (L K : T.Lat) (x) : L.cls K x = 0 ↔ x.val ∈ K :=
  (L.pane K).ker x

theorem cls_eq_cls (L K : T.Lat) (x y) :
    L.cls K x = L.cls K y ↔ x.val - y.val ∈ K := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]; rfl

theorem reads_cls (L K : T.Lat) :
    T.Reads (L.window K) (fun x y => ∃ h, L.cls K ⟨x,h⟩ = y) :=
  (L.pane K).reads

end Lat

theorem Adm.isCut {P} (h : T.Adm P) (L K : T.Lat) :
    (L.window K).IsCut (fun z => ∃ x : L.sg, P x ∧ L.cls K x = z) := by
  obtain ⟨a,ha⟩ := L.upper
  exact (h.project (L.reads_cls K) a).congr fun _ =>
    ⟨fun ⟨_,hx,_,e⟩ => ⟨_,hx,e⟩,
     fun ⟨x,hx,e⟩ => ⟨⟨_,ha x.property⟩,hx,x.property,e⟩⟩

def Sub.cut (U : T.Sub) (L K : T.Lat) : (L.window K).Cut :=
  (U.adm.isCut L K).cut

theorem Sub.mem_cut {U : T.Sub} {L K : T.Lat} {z} :
    z ∈ U.cut L K ↔ ∃ x : L.sg, x.val ∈ U ∧ L.cls K x = z := .rfl

def Lat.cut (U L K : T.Lat) : (L.window K).Cut :=
  (U.adm.isCut L K).cut

theorem Lat.mem_cut {U L K : T.Lat} {z} :
    z ∈ U.cut L K ↔ ∃ x : L.sg, x.val ∈ U ∧ L.cls K x = z := .rfl

theorem Lat.Pane.map_ex {L K : T.Lat} {N D : S.Lat}
    (P : L.Pane K) (Q : N.Pane D)
    (f : Tower.Hom (T) (S)) (h : f.Sends L N) (k : f.Sends K D) :
    ∃ g : Stage.Obj.Hom (P.obj) (Q.obj), ∀ x, g (P.q x) = Q.q ⟨_,h x.property⟩ := by
  obtain ⟨a,ha⟩ := L.upper
  choose r hr using P.surj
  let g (z : P.obj) := Q.q ⟨_,h (r z).property⟩
  have e (x : L.sg) : g (P.q x) = Q.q ⟨_,h x.property⟩ := by
    let y := r (P.q x)
    have he : P.q y = P.q x := hr _
    change Q.q ⟨_,h y.property⟩ = _
    rw [← sub_eq_zero, ← map_sub, P.ker] at he
    rw [← sub_eq_zero, ← map_sub, Q.ker]
    change f _ - f _ ∈ D
    rw [← map_sub]
    exact k he
  refine ⟨⟨g,?_⟩,e⟩
  refine (Adm.top.project ((P.reads.arg (Obj.fst P.obj Q.obj)).and
      ((Q.reads.pre f.safe).arg (Obj.snd ..))) a).congr ?_

  rintro ⟨z,w⟩
  constructor
  · rintro ⟨x,_,⟨hx,hx'⟩,_,k'⟩
    exact (congrArg g hx'.symm).trans ((e _).trans k')
  · intro hz
    exact ⟨⟨_, ha (r z).property⟩, trivial, ⟨_,hr z⟩, _, hz⟩

def Hom.win {L K : T.Lat} {N D : S.Lat}
    (f : Tower.Hom (T) (S)) (h : f.Sends L N) (k : f.Sends K D) : Stage.Obj.Hom (L.window K) (N.window D) :=
  ((L.pane K).map_ex (N.pane D) f h k).choose

theorem Hom.win_cls {L K : T.Lat} {N D : S.Lat}
    (f : Tower.Hom (T) (S)) (h : f.Sends L N) (k : f.Sends K D) (x) :
    f.win h k (L.cls K x) = N.cls D ⟨_,h x.property⟩ :=
  ((L.pane K).map_ex (N.pane D) f h k).choose_spec x

def Lat.idx (L K : T.Lat) : ℝ := ((L.window K).vol - (K.window L).vol) / M.unit

instance : Len T.Lat := ⟨fun L => L.idx 0⟩

def Sub.idx (U : T.Sub) (L K : T.Lat) : ℝ :=
  (len (U.cut L K) - len (U.cut K L)) / M.unit

end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

theorem Reads.roll {X : H.Obj} {P} (h : T.Reads X P) (s) :
    T.Reads (M.twist (-s) X) (fun x z => P (T.roll s x) z) := by
  apply Reads.cofinal
  intro a
  obtain ⟨d,hd⟩ := (h (a+s)).exists
  obtain ⟨b,rfl⟩ : ∃ b, b+s=d := ⟨_,sub_add_cancel d s⟩
  obtain ⟨U,u⟩ := hd
  let Y := M.twist (-s) X
  have k : M.Semi s Y X (fun x => x) := by simpa using! M.pull (-s) X
  have g := ((T.semi_slide s a b).pre (IsHom.fst _ Y)).prod
    (k.pre (IsHom.snd _ _))
  have c : (Stage.Obj.prod (T.bar a b) Y).IsCut (fun p => (T.slide s a b p.1, p.2) ∈ U) :=
    Motion.twist_cut.mp (U.isCut.comp (Motion.as_src.mp g))
  refine ⟨a,le_rfl,b,c.cut, fun x z => ?_⟩
  change (T.slide s a b (T.see a b x), z) ∈ U ↔ _
  rw [T.slide_see]
  exact u ⟨(T.roll s) ↑x, _⟩ z

namespace Lat

theorem Pane.iso_ex {L K : T.Lat} (P : L.Pane K) :
    ∃ f : Stage.Obj.Iso (L.window K) (P.obj), ∀ x, f (L.cls K x) = P.q x := by
  obtain ⟨f,h⟩ : ∃ f : Stage.Obj.Hom (L.window K) (P.obj), ∀ x, f (L.cls K x) = P.q x :=
    (L.pane K).map_ex P T.id (fun _ k => k) (fun _ k => k)

  refine ⟨⟨f, ?_, ?_⟩, h⟩
  · intro x y e
    obtain ⟨z,hz⟩ := L.cls_surj K (x-y)
    rw [← sub_eq_zero, ← hz, cls_eq_zero, ← P.ker, ← h, hz, map_sub, e, sub_self]
  · intro z
    obtain ⟨x,rfl⟩ := P.surj z
    exact ⟨_, h x⟩

def Pane.iso {L K : T.Lat} (P : L.Pane K) : Stage.Obj.Iso (L.window K) (P.obj) :=
  P.iso_ex.choose

theorem Pane.iso_cls {L K : T.Lat} (P : L.Pane K) (x) :
    P.iso (L.cls K x) = P.q x := P.iso_ex.choose_spec x

def rollPane (L K : T.Lat) (s : ℝ) : L.Pane K where
  obj := M.twist (-s) ((L.down s).window (K.down s))
  q :=
    let r : L.sg →+ (L.down s).sg :=
      ((T.roll s).toAddMonoidHom.comp L.sg.subtype).codRestrict _
        (fun x => roll_mem_down.mpr x.property)
    ((L.down s).cls (K.down s)).comp r
  surj := by
    intro z
    obtain ⟨⟨x,hx⟩,e⟩ := (L.down s).cls_surj (K.down s) z
    obtain ⟨y,hy,rfl⟩ := mem_down.mp hx
    exact ⟨⟨y,hy⟩,e⟩
  ker x := ((L.down s).cls_eq_zero (K.down s) _).trans roll_mem_down
  reads := (((L.down s).reads_cls (K.down s)).roll s).congr fun _ _ =>
    ⟨fun ⟨h,e⟩ => ⟨roll_mem_down.mp h,e⟩, fun ⟨h,e⟩ => ⟨roll_mem_down.mpr h,e⟩⟩

def rollWin (L K : T.Lat) (s) :
    L.window K ≃+ (L.down s).window (K.down s) :=
  (L.rollPane K s).iso.toEquiv

theorem rollWin_cls (L K : T.Lat) (s) (x) :
    L.rollWin K s (L.cls K x) =
      (L.down s).cls (K.down s) ⟨_,roll_mem_down.mpr x.property⟩ :=
  (L.rollPane K s).iso_cls x

theorem semi_rollWin (L K : T.Lat) (s) :
    M.Semi s (L.window K) ((L.down s).window (K.down s)) (L.rollWin K s) :=
  Motion.as_tgt.mpr (L.rollPane K s).iso.hom.isHom

theorem vol_window_down (L K : T.Lat) (s) :
    ((L.down s).window (K.down s)).vol = (L.window K).vol :=
  ((L.semi_rollWin K s).vol_eq (L.rollWin K s).bijective).symm

end Lat

def tailPane (T : Tower M) (a b) : (T.tail a).Pane (T.tail b) :=
  ⟨T.bar a b, T.see a b, T.surj a b, fun x => T.see_eq_zero x, Reads.see a b⟩

def tailIso (T : Tower M) (a b) : Stage.Obj.Iso ((T.tail a).window (T.tail b)) (T.bar a b) :=
  (T.tailPane a b).iso

theorem tailIso_cls (a b) (x) :
    T.tailIso a b ((T.tail a).cls (T.tail b) x) = T.see a b x :=
  (T.tailPane a b).iso_cls x

end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

namespace Lat

variable {L K P Q : T.Lat}

def trim (h : L ≤ P) (k : K ≤ Q) : Stage.Obj.Hom (L.window K) (P.window Q) :=
  T.id.win h k

theorem trim_cls (h : L ≤ P) (k : K ≤ Q) (x) :
    trim h k (L.cls K x) = P.cls Q ⟨_,h x.property⟩ :=
  T.id.win_cls h k x

theorem trim_inj (h : L ≤ P) (k : K ≤ Q) (e : L ⊓ Q ≤ K) :
    Function.Injective (trim h k) := by
  rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
  intro z
  obtain ⟨x,rfl⟩ := L.cls_surj K z
  rw [Obj.Hom.mem_ker,Cut.mem_bot,trim_cls,cls_eq_zero,cls_eq_zero]
  exact fun hx => e ⟨x.property,hx⟩

theorem trim_surj (h : L ≤ P) (k : K ≤ Q) (e : P ≤ L ⊔ Q) :
    Function.Surjective (trim h k) := by
  intro z
  obtain ⟨x,rfl⟩ := P.cls_surj Q z
  obtain ⟨y,hy,w,hw,he⟩ := mem_sup.mp (e x.property)
  refine ⟨L.cls K ⟨y,hy⟩, ?_⟩
  rw [trim_cls,cls_eq_cls]
  change y - x.val ∈ Q
  rw [← he]
  simpa using Q.neg_mem hw

theorem vol_eq (h : L ≤ P) (k : K ≤ Q) (i : L ⊓ Q ≤ K) (s : P ≤ L ⊔ Q) :
    (L.window K).vol = (P.window Q).vol :=
  Obj.Hom.vol_eq ⟨trim_inj h k i, trim_surj h k s⟩

theorem vol_add (h : K ≤ P) (k : P ≤ L) :
    (L.window P).vol + (P.window K).vol = (L.window K).vol := by
  let f := trim (le_refl L) h
  let g := trim k (le_refl K)
  have hf : f.range = ⊤ :=
    Obj.Hom.range_eq_top.mpr (trim_surj _ _ le_sup_left)
  have hg : Function.Injective g := trim_inj _ _ inf_le_right
  have ker : f.ker = g.range := Cut.ext fun z => by
    rw [Obj.Hom.mem_range,Obj.Hom.mem_ker]
    constructor
    · obtain ⟨x,rfl⟩ := L.cls_surj K z
      rw [show f = _ from rfl, trim_cls, cls_eq_zero]
      exact fun hx => ⟨P.cls K ⟨_,hx⟩,trim_cls ..⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨x,rfl⟩ := P.cls_surj K w
      simp only [g,f,trim_cls,cls_eq_zero]
      exact x.property
  have len := Obj.Hom.len_map_of_injective hg ⊤
  rw [Obj.Hom.map_top,Obj.len_top] at len
  simpa only [Obj.Hom.map_top,hf,top_inf_eq,ker,len,Obj.len_top] using f.rank ⊤

theorem vol_zero (h : L ≤ K) : (L.window K).vol = 0 := by
  have e : (⊤ : (L.window K).Cut) ≤ ⊥ := by
    intro z _
    obtain ⟨x,rfl⟩ := L.cls_surj K z
    exact (L.cls_eq_zero K x).mpr (h x.property)
  rw [Obj.vol,le_bot_iff.mp e,Cut.len_bot]

theorem idx_of_le (h : K ≤ L) :
    L.idx K = (L.window K).vol / M.unit := by rw [idx,vol_zero h,sub_zero]

theorem idx_via (h : P ≤ L) (k : P ≤ K) :
    L.idx K = L.idx P - K.idx P := by
  have hl := vol_add (le_inf h k) inf_le_left
  have hk := vol_add (le_inf h k) inf_le_right
  rw [vol_eq (le_refl L) inf_le_right le_rfl le_sup_left] at hl
  rw [vol_eq (le_refl K) inf_le_left (le_of_eq (inf_comm ..)) le_sup_left] at hk
  rw [idx_of_le h,idx_of_le k,idx, ← hl, ← hk, ← sub_div, add_sub_add_right_eq_sub]

theorem idx_eq (L K : T.Lat) : L.idx K = len L - len K := by
  let P := (L ⊓ K) ⊓ 0
  have lp : P ≤ L := inf_le_left.trans inf_le_left
  have kp : P ≤ K := inf_le_left.trans inf_le_right
  have zp : P ≤ 0 := inf_le_right
  change _ = L.idx 0 - K.idx 0
  rw [idx_via lp kp, idx_via lp zp, idx_via kp zp, sub_sub_sub_cancel_right]

theorem gap_eq_vol' (L K : T.Lat) :
    len L - len (L ⊓ K) = (L.window K).vol / M.unit := by
  rw [← idx_eq, idx_of_le inf_le_left, vol_eq le_rfl inf_le_right le_rfl le_sup_left]

instance : ValLat T.Lat where
  len_mono := fun _ _ h => by
    rw [← sub_nonneg, ← idx_eq, idx_of_le h]
    exact div_nonneg (vol_nonneg _) M.pos.le
  len_val L K := by
    have e := gap_eq_vol' L K
    rw [vol_eq (show L ≤ L ⊔ K from le_sup_left) le_rfl inf_le_right le_rfl,
        ← idx_of_le le_sup_right, idx_eq] at e
    linarith

theorem vol_window (L K : T.Lat) :
    (L.window K).vol = M.unit * gap L K := by
  rw [gap, gap_eq_vol', mul_div_cancel₀ _ M.pos.ne']

instance [H.Strict] : Conjectures.Bsd.ShaAvImpossibleV1.AR.Strict T.Lat where
  strictMono_len := by
    intro L K lt
    by_contra! h
    have e := idx_of_le lt.le
    rw [idx_eq, le_antisymm h (len_mono lt.le), sub_self] at e
    have ez := (div_eq_zero_iff.mp e.symm).resolve_right M.pos.ne'
    have ee : (⊤ : (K.window L).Cut) = ⊥ := by
      by_contra he
      have p := strictMono_len (lt_top_iff_ne_top.mpr (Ne.symm he))
      rw [Obj.len_top,Cut.len_bot,ez] at p
      exact lt_irrefl _ p
    apply lt.not_ge
    intro x hx
    have hx' : K.cls L ⟨x,hx⟩ ∈ (⊥ : (K.window L).Cut) :=
      ee ▸ Cut.mem_top
    exact (K.cls_eq_zero L _).mp hx'

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Lat



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

theorem linear_of_monotone (f : ℝ →+ ℝ) (h : Monotone f) (x) : f x = f 1 * x := by
  have h0 : 0 ≤ f 1 := by simpa using h (show (0:ℝ) ≤ 1 from zero_le_one)
  have bound (x) : f x ≤ f 1 * x := by
    by_contra! k
    obtain ⟨n,hn⟩ := exists_nat_gt (f 1 / (f x - f 1 * x))
    rw [div_lt_iff₀ (by linarith)] at hn
    have e : n • x ≤ ⌈(n:ℝ) * x⌉ • (1:ℝ) := by
      simpa using (Int.le_ceil ((n:ℝ) * x))
    have a := h e
    rw [map_nsmul,map_zsmul,nsmul_eq_mul,zsmul_eq_mul] at a
    have b := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one ((n:ℝ)*x)).le h0
    linarith
  exact le_antisymm (bound x) (by simpa using bound (-x))

namespace Lat

private theorem lat_ext {L K : T.Lat} (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

theorem down_zero (L : T.Lat) : L.down 0 = L := lat_ext fun x => by simp [mem_down, roll_zero]

theorem down_down (L : T.Lat) (s t) :
    (L.down s).down t = L.down (s+t) := lat_ext fun x => by
  simp only [mem_down]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [roll_roll]; exact ⟨y,hy,rfl⟩
  · rintro ⟨_,hy,rfl⟩
    exact ⟨_, ⟨_,hy,rfl⟩, roll_roll ..⟩

theorem down_le (L : T.Lat) {s} (hs : 0 ≤ s) : L.down s ≤ L := by
  intro x hx
  obtain ⟨_,hy,rfl⟩ := mem_down.mp hx
  exact L.rolls hs hy

theorem down_anti (L : T.Lat) : Antitone L.down :=
  fun a _ h => by simpa [down_down] using (L.down a).down_le (sub_nonneg.mpr h)

theorem down_mono (s) : Monotone (fun L : T.Lat => L.down s) := by
  intro L K h x hx
  obtain ⟨_,hy,rfl⟩ := mem_down.mp hx
  exact roll_mem_down.mpr (h hy)

theorem idx_down (L K : T.Lat) (s) :
    (L.down s).idx (K.down s) = L.idx K := by
  simp only [idx]
  have e (A B : T.Lat) : ((A.down s).window (B.down s)).vol = (A.window B).vol := by
    have := A.semi_rollWin B s
    exact ((this.vol_eq (A.rollWin B s).bijective)).symm
  rw [e, e]

theorem tail_down (s t) : (T.tail s).down t = T.tail (s+t) := lat_ext fun x => by
  obtain ⟨x,rfl⟩ := (T.roll t).surjective x
  simp [mem_down, mem_tail, roll_mem_iff]

theorem tail_zero : T.tail 0 = 0 := rfl

private theorem len0 : len (0 : T.Lat) = 0 := by
  change (0 : T.Lat).idx 0 = 0
  rw [idx_eq, sub_self]

private theorem tail_rate (a) : -len (T.tail a) = T.rank * a := by
  let f : ℝ →+ ℝ := {
    toFun := fun a => -len (T.tail a)
    map_zero' := by rw [tail_zero,len0,neg_zero]
    map_add' := fun x y => by
      have e := idx_down (T.tail x) (T.tail 0) y
      rw [tail_down,tail_down,zero_add,idx_eq,idx_eq,tail_zero,len0] at e
      linarith }

  have m : Monotone f := fun _ _ h => neg_le_neg (len_mono (show T.tail _ ≤ T.tail _ from T.anti h))
  have e : f 1 = T.rank := by
    have k : T.tail 1 ≤ T.tail 0 := T.anti zero_le_one
    have h := idx_of_le k
    rw [idx_eq,(T.tailIso ..).vol_eq,tail_zero,len0,zero_sub] at h
    exact h
  change f a = _
  rw [linear_of_monotone f m a,e]

theorem len_down (L : T.Lat) (s) :
    len (L.down s) = len L - T.rank * s := by
  have e := idx_down L (T.tail 0) s
  rw [idx_eq,idx_eq,tail_down,zero_add,tail_zero,len0] at e
  linarith [tail_rate (T := T) s]

theorem shift_def (L : T.Lat) (s) : shift L s = L.down (-s) := rfl
theorem rate_eq : rate T.Lat = T.rank := rfl

instance : ShiftLat T.Lat where
  rate_nonneg := T.rank_nonneg
  shift_zero L := by simp [shift_def, down_zero]
  shift_shift L s t := by simp [shift_def, down_down, add_comm]
  len_zero := by change (0 : T.Lat).idx 0 = 0; rw [idx_eq, sub_self]
  len_shift L s := by simp [shift_def, len_down, rate_eq]
  shift_mono _ := down_mono _
  monotone_shift L _ _ h := L.down_anti (neg_le_neg h)

theorem anchor_def (s) : anchor s = T.tail (-s) := by
  have := tail_down (T := T) 0 (-s)
  rw [zero_add] at this
  exact this

theorem capped (L : T.Lat) : Capped L := by
  obtain ⟨a,ha⟩ := L.lower
  obtain ⟨b,hb⟩ := L.upper
  refine ⟨-a,-b,?_,?_⟩ <;> rw [anchor_def,neg_neg]
  · exact ha
  · exact hb

theorem vol_down (L : T.Lat) {s} (hs : 0 ≤ s) :
    (L.window (L.down s)).vol = M.unit * (T.rank * s) := by
  rw [vol_window, gap, inf_eq_right.mpr (L.down_le hs), len_down, sub_sub_cancel]

end Lat

theorem tail_anti : Antitone T.tail := fun _ _ h => T.anti h

theorem vol_bar {a b} (h : a ≤ b) :
    (T.bar a b).vol = M.unit * (T.rank * (b-a)) := by
  have k := (T.tail a).vol_down (sub_nonneg.mpr h)
  rw [Lat.tail_down, add_sub_cancel] at k
  exact ((T.tailIso a b).vol_eq.symm).trans k

end Conjectures.Bsd.ShaAvImpossibleV1.Tower







section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion}

structure Bars (M : H.Motion) where
  bar : ℝ → ℝ → H.Obj
  trim {a b c d} (ha : c ≤ a) (hb : d ≤ b) : Stage.Obj.Hom (bar a b) (bar c d)
  trim_self {a b} (x : bar a b) : trim le_rfl le_rfl x = x
  inj {a b c} (h : c ≤ a) : Function.Injective (trim h (le_refl b))
  surj {a b d} (h : d ≤ b) : Function.Surjective (trim (le_refl a) h)
  exact {a b c} (h : a ≤ b) (k : b ≤ c) :
    (trim h (le_refl c)).range = (trim (le_refl a) k).ker
  
  
  shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) : bar a b → bar c d
  semi_shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) :
    M.Semi s _ _ (shift s ha hb)
  shift_zero {a b c d} (ha : c ≤ a+0) (hb : d ≤ b+0) (x : bar a b) :
    shift 0 ha hb x = trim (by simpa using ha) (by simpa using hb) x
  shift_shift (s t) {a b c d e f} (ha : c ≤ a+s) (hb : d ≤ b+s)
      (hc : e ≤ c+t) (hd : f ≤ d+t) (x : bar a b) :
    shift t hc hd (shift s ha hb x) =
      shift (s+t) (by linarith) (by linarith) x

structure Frame (T : Tower M) where
  lat : ℝ → T.Lat
  anti : Antitone lat
  down (a s) : (lat a).down s = lat (a+s)
  pane (a b) : (lat a).Pane (lat b)
  trim {a b c d} (ha : c ≤ a) (hb : d ≤ b) : Stage.Obj.Hom (pane a b).obj (pane c d).obj
  trim_q {a b c d} (ha : c ≤ a) (hb : d ≤ b) (x) :
    trim ha hb ((pane a b).q x) = (pane c d).q ⟨_, anti ha x.property⟩
  shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) :
    (pane a b).obj → (pane c d).obj
  semi_shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) :
    M.Semi s _ _ (shift s ha hb)
  shift_q (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    shift s ha hb ((pane a b).q x) = (pane c d).q
      ⟨T.roll s x.val, anti ha (by
        rw [← down]
        exact Lat.roll_mem_down.mpr x.property)⟩

variable {T : Tower M}
variable {a b c d e f s t : ℝ}


namespace Bars
variable (B : Bars M)

theorem shift_congr (ha : c ≤ a+s) (hb : d ≤ b+s) (h : s = t) :
    B.shift s ha hb = B.shift t (h ▸ ha) (h ▸ hb) := by subst s; rfl

theorem trim_eq (ha : c ≤ a) (hb : d ≤ b) (x) :
    B.trim ha hb x = B.shift 0 (by simpa using ha) (by simpa using hb) x := by simp [B.shift_zero]

theorem trim_shift (s) (ha : c ≤ a+s) (hb : d ≤ b+s)
    (hc : e ≤ c) (hd : f ≤ d) (x) :
    B.trim hc hd (B.shift s ha hb x) = B.shift s (hc.trans ha) (hd.trans hb) x := by
  rw [trim_eq, shift_shift, B.shift_congr _ _ (add_zero _)]

theorem shift_trim (s) (ha : c ≤ a) (hb : d ≤ b)
    (hc : e ≤ c+s) (hd : f ≤ d+s) (x) :
    B.shift s hc hd (B.trim ha hb x) = B.shift s (by linarith) (by linarith) x := by
  rw [trim_eq, shift_shift, B.shift_congr _ _ (zero_add _)]

theorem trim_trim (ha : c ≤ a) (hb : d ≤ b) (hc : e ≤ c) (hd : f ≤ d) (x) :
    B.trim hc hd (B.trim ha hb x) = B.trim (hc.trans ha) (hd.trans hb) x := by
  rw [trim_eq, shift_trim, shift_zero]

theorem zero (h : b ≤ a) (x : B.bar a b) : x = 0 := by
  obtain ⟨x, rfl⟩ := B.surj h x
  have hx : x ∈ (B.trim le_rfl le_rfl).ker := by
    rw [← B.exact le_rfl le_rfl, Obj.Hom.mem_range]
    exact ⟨x, B.trim_self x⟩
  rw [Obj.Hom.mem_ker, B.trim_self] at hx
  rw [hx, map_zero]

theorem shift_add (s) (ha : c ≤ a+s) (hb : d ≤ b+s) (x y) :
    B.shift s ha hb (x + y) = B.shift s ha hb x + B.shift s ha hb y :=
  map_add (⟨_, Motion.as_src.mp (B.semi_shift s ha hb)⟩ : Stage.Obj.Hom (_) (_)) x y

end Bars

namespace Frame
variable (F : Frame T)

theorem roll_mem (s) {x : T} (hx : x ∈ F.lat a) : T.roll s x ∈ F.lat (a+s) := by
  rw [← F.down, Lat.roll_mem_down]
  exact hx

def bars : Bars M where
  bar a b := (F.pane a b).obj
  trim := F.trim
  trim_self {a b} x := by
    obtain ⟨x, rfl⟩ := (F.pane a b).surj x
    exact F.trim_q le_rfl le_rfl x
  inj {a b c} h := by
    rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
    intro x
    obtain ⟨x, rfl⟩ := (F.pane a b).surj x
    rw [Obj.Hom.mem_ker, trim_q, Lat.Pane.ker, Cut.mem_bot, Lat.Pane.ker]
    exact fun h ↦ h
  surj {a b d} h x := by
    obtain ⟨x, rfl⟩ := (F.pane a d).surj x
    exact ⟨_, F.trim_q le_rfl h x⟩
  exact {a b c} h k := Cut.ext fun z => by
    rw [Obj.Hom.mem_range, Obj.Hom.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := (F.pane b c).surj x
      rw [trim_q, trim_q, Lat.Pane.ker]
      exact x.property
    · obtain ⟨x, rfl⟩ := (F.pane a c).surj z
      rw [trim_q, Lat.Pane.ker]
      exact fun hx ↦ ⟨_, F.trim_q h le_rfl ⟨_, hx⟩⟩
  shift := F.shift
  semi_shift := F.semi_shift
  shift_zero {a b c d} ha hb x := by
    obtain ⟨x, rfl⟩ := (F.pane a b).surj x
    simp [F.shift_q, F.trim_q, roll_zero]
  shift_shift s t {a b c d e f} ha hb hc hd x := by
    obtain ⟨x, rfl⟩ := (F.pane a b).surj x
    simp only [shift_q, roll_roll]

end Frame

def frame (T : Tower M) : T.Frame where
  lat := T.tail
  anti := T.tail_anti
  down := Lat.tail_down
  pane := T.tailPane
  trim := T.trim
  trim_q ha hb x := T.trim_see ha hb x
  shift s _ _ _ _ ha hb x := T.trim ha hb (T.slide s _ _ x)
  semi_shift s _ _ _ _ ha hb := (T.semi_slide s _ _).post (T.trim ha hb).isHom
  shift_q s _ _ _ _ ha hb x := by
    change T.trim _ _ (T.slide _ _ _ (T.see _ _ x)) = _
    erw [slide_see, trim_see]
    rfl

def bars (T : Tower M) : Bars M := T.frame.bars

theorem bars_shift_see (s) (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    T.bars.shift s ha hb (T.see a b x) =
      T.see c d ⟨_, T.anti ha (T.roll_mem s x.property)⟩ :=
  T.frame.shift_q s ha hb x

namespace Lat
variable {L K P Q : T.Lat}

def shiftWin (s : ℝ) (ha : L.down s ≤ P) (hb : K.down s ≤ Q)
    (x : L.window K) : P.window Q :=
  trim ha hb (L.rollWin K s x)

theorem semi_shiftWin (s) (ha : L.down s ≤ P) (hb : K.down s ≤ Q) :
    M.Semi s _ _ (shiftWin s ha hb) :=
  (L.semi_rollWin K s).post (trim ha hb).isHom

theorem shiftWin_cls (s) (ha : L.down s ≤ P) (hb : K.down s ≤ Q) (x) :
    shiftWin s ha hb (L.cls K x) = P.cls Q ⟨_, ha (roll_mem_down.mpr x.property)⟩ := by
  rw [shiftWin, rollWin_cls, trim_cls]

theorem shiftWin_zero (ha : L.down 0 ≤ P) (hb : K.down 0 ≤ Q) (x) :
    shiftWin 0 ha hb x = trim (by simpa [down_zero] using ha) (by simpa [down_zero] using hb) x := by
  obtain ⟨x, rfl⟩ := L.cls_surj K x
  simp [shiftWin_cls, trim_cls, roll_zero]

theorem down_trans {R : T.Lat} (h : L.down s ≤ P) (k : P.down t ≤ R) :
    L.down (s+t) ≤ R := by rw [← down_down]; exact (down_mono _ h).trans k

theorem shiftWin_shiftWin {R S : T.Lat} (s t)
    (ha : L.down s ≤ P) (hb : K.down s ≤ Q)
    (hc : P.down t ≤ R) (hd : Q.down t ≤ S) (x) :
    shiftWin t hc hd (shiftWin s ha hb x) =
      shiftWin (s+t) (down_trans ha hc) (down_trans hb hd) x := by
  obtain ⟨x, rfl⟩ := L.cls_surj K x
  simp only [shiftWin_cls, roll_roll]

variable (L : T.Lat)

theorem down_down_le (h : c ≤ a+s) : (L.down a).down s ≤ L.down c := by
  rw [down_down]; exact L.down_anti h

def frame : Frame T where
  lat := L.down
  anti := L.down_anti
  down := L.down_down
  pane a b := (L.down a).pane (L.down b)
  trim ha hb := trim (L.down_anti ha) (L.down_anti hb)
  trim_q _ _ x := trim_cls _ _ x
  shift s _ _ _ _ ha hb := shiftWin s (L.down_down_le ha) (L.down_down_le hb)
  semi_shift _ _ _ _ _ _ _ := semi_shiftWin _ _ _
  shift_q _ _ _ _ _ _ _ _ := shiftWin_cls _ _ _ _

def bars : Bars M := L.frame.bars

theorem bars_shift (s) (ha : c ≤ a+s) (hb : d ≤ b+s) :
    L.bars.shift s ha hb = shiftWin s (L.down_down_le ha) (L.down_down_le hb) :=
  rfl

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Lat



noncomputable section

open Filter
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower.Bars
variable {H : Stage} {M : H.Motion}

section

structure Witness (B : Bars M) where
  α : Type 1
  [group : AddCommGroup α]
  suf : ℝ → AddSubgroup α
  run : ℝ → α →+ α
  anti : Antitone suf
  cover (x) : ∃ a, x ∈ suf a
  sep (x) : (∀ a, x ∈ suf a) → x = 0
  complete (x : ℕ → α) : (∀ n : ℕ, x (n+1) - x n ∈ suf n) →
    ∃ y, ∀ n : ℕ, y - x n ∈ suf n
  run_zero (x) : run 0 x = x
  run_add (s t x) : run (s+t) x = run t (run s x)
  run_mem (s) {x a} : x ∈ suf a → run s x ∈ suf (a+s)
  see (a b) : suf a →+ B.bar a b
  surj (a b) : Function.Surjective (see a b)
  see_eq_zero {a b} (x) : see a b x = 0 ↔ x.val ∈ suf b
  trim {a b c d} (ha : c ≤ a) (hb : d ≤ b) (x) :
    B.trim ha hb (see a b x) = see c d ⟨_, anti ha x.property⟩
  shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    B.shift s ha hb (see a b x) = see c d ⟨_, anti ha (run_mem s x.property)⟩

end

variable (B : Bars M) {a b c d e f s t : ℝ}

def trans (b : ℝ) (a c : ℝᵒᵈ) (h : a ≤ c) :
    Stage.Obj.Hom (B.bar (a.ofDual) b) (B.bar (c.ofDual) b) :=
  B.trim h le_rfl

local instance (b : ℝ) :
    DirectedSystem (fun a : ℝᵒᵈ ↦ (B.bar a.ofDual b).α) (fun _ _ h ↦ B.trans b _ _ h) where
  map_self _ x := B.trim_self x
  map_map _ _ _ _ _ x := B.trim_trim _ _ _ _ x

def Cap (b : ℝ) := DirectLimit (fun a : ℝᵒᵈ ↦ (B.bar a.ofDual b).α) (B.trans b)

local instance (b : ℝ) : AddCommGroup (B.Cap b) := by unfold Cap; infer_instance

def incl (a b : ℝ) : B.bar a b →+ B.Cap b where
  toFun x := ⟦⟨a, x⟩⟧
  map_zero' := (DirectLimit.zero_def _).symm
  map_add' x y := (DirectLimit.add_def
    (f := B.trans b) (G := fun a : ℝᵒᵈ ↦ B.bar a.ofDual b) a x y).symm

theorem rep : ∀ z : B.Cap b, ∃ a x, B.incl a b x = z :=
  DirectLimit.induction _ (fun a x ↦ ⟨a, x, rfl⟩)

theorem incl_inj : Function.Injective (B.incl a b) := by
  intro x y e
  obtain ⟨c, h, _, e⟩ := Quotient.exact e
  exact B.inj h e

theorem incl_trim (h : c ≤ a) (x) :
    B.incl c b (B.trim h le_rfl x) = B.incl a b x :=
  Quotient.sound ⟨c, le_rfl, h, B.trim_self _⟩

def send (s : ℝ) (hb : d ≤ b+s) : B.Cap b →+ B.Cap d :=
  let g (a : ℝᵒᵈ) : B.bar a.ofDual b →+ B.Cap d :=
    (B.incl _ _).comp {
      toFun := B.shift s le_rfl hb
      map_zero' := by
        have h := B.shift_add s (le_refl (a.ofDual+s)) hb 0 0
        simpa using h
      map_add' := B.shift_add _ _ _
    }
  have conn (a c : ℝᵒᵈ) (h : a ≤ c) (x) :
      g a x = g c (B.trans b a c h x) := by
    change B.incl _ _ (B.shift _ _ _ _) =
      B.incl _ _ (B.shift _ _ _ (B.trim _ _ x))
    have k : c.ofDual + s ≤ a.ofDual + s := by gcongr; exact h
    erw [← B.incl_trim k, trim_shift, shift_trim]
  { toFun := DirectLimit.lift (B.trans b) (fun i ↦ g i) conn
    map_zero' := DirectLimit.lift_zero g conn
    map_add' := DirectLimit.lift_add g conn }

theorem send_incl (s : ℝ) (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    B.send s hb (B.incl a b x) = B.incl c d (B.shift s ha hb x) := by
  change B.incl _ _ (B.shift s le_rfl hb x) = _
  rw [← B.incl_trim ha, trim_shift]

theorem send_congr (hb : d ≤ b+s) (h : s = t) :
    B.send s hb = B.send t (h ▸ hb) := by subst t; rfl

theorem send_send (s t : ℝ) (hb : d ≤ b+s) (hd : f ≤ d+t) (z) :
    B.send t hd (B.send s hb z) = B.send (s+t) (by linarith) z := by
  obtain ⟨a, x, rfl⟩ := B.rep z
  rw [B.send_incl s le_rfl, B.send_incl t le_rfl, shift_shift, ← send_incl]

def proj (h : d ≤ b) : B.Cap b →+ B.Cap d :=
  B.send 0 (by simpa using h)

theorem proj_send (s : ℝ) (hb : d ≤ b+s) (hd : f ≤ d) (z) :
    B.proj hd (B.send s hb z) = B.send s (hd.trans hb) z := by
  rw [proj, send_send, B.send_congr _ (add_zero _)]

theorem send_proj (s : ℝ) (hb : d ≤ b) (hd : f ≤ d+s) (z) :
    B.send s hd (B.proj hb z) = B.send s (by linarith) z := by
  rw [proj, send_send, B.send_congr _ (zero_add _)]

theorem proj_proj (hb : d ≤ b) (hd : f ≤ d) (z) :
    B.proj hd (B.proj hb z) = B.proj (hd.trans hb) z :=
  B.proj_send _ _ _ _

theorem proj_incl (ha : c ≤ a) (hb : d ≤ b) (x) :
    B.proj hb (B.incl a b x) = B.incl c d (B.trim ha hb x) := by
  rw [proj, B.send_incl 0 (show c ≤ a+0 by simpa using ha), shift_zero]

theorem proj_self (z : B.Cap b) : B.proj le_rfl z = z := by
  obtain ⟨a, x, rfl⟩ := B.rep z
  rw [B.proj_incl le_rfl, trim_self]

theorem proj_surj (h : d ≤ b) : Function.Surjective (B.proj h) := by
  intro z
  obtain ⟨a, x, rfl⟩ := B.rep z
  obtain ⟨y, rfl⟩ := B.surj h x
  exact ⟨_, B.proj_incl le_rfl h y⟩

theorem proj_zero (h : d ≤ b) (z) :
    B.proj h z = 0 ↔ ∃ x, B.incl d b x = z := by
  constructor
  · obtain ⟨a, x, rfl⟩ := B.rep z
    rcases le_total d a with k | k
    · exact fun _ ↦ ⟨_, B.incl_trim k x⟩
    · rw [B.proj_incl le_rfl, ← map_zero (B.incl a d), B.incl_inj.eq_iff,
        ← Obj.Hom.mem_ker, ← B.exact k h, Obj.Hom.mem_range]
      rintro ⟨y, rfl⟩
      exact ⟨y, (B.incl_trim k y).symm⟩
  · rintro ⟨x, rfl⟩
    rw [B.proj_incl le_rfl, B.zero le_rfl (B.trim le_rfl h x), map_zero]

def whole : AddSubgroup (∀ b, B.Cap b) := { carrier := {x | ∀ ⦃b d⦄ (h : d ≤ b), B.proj h (x b) = x d}, zero_mem' := fun _ _ _ ↦ map_zero _, add_mem' := by intro x y hx hy b d h; simp [hx h, hy h], neg_mem' := by intro x hx b d h; simp [hx h] }

def get (b) : B.whole →+ B.Cap b where
  toFun x := x.val b
  map_zero' := rfl
  map_add' _ _ := rfl

theorem proj_get (h : d ≤ b) (x) : B.proj h (B.get b x) = B.get d x := x.property h

theorem ext {x y : B.whole} (h : ∀ b, B.get b x = B.get b y) : x = y :=
  Subtype.ext (funext h)

theorem of_seq {r : ℕ → ℝ} (hr : Monotone r) (cof : ∀ b, ∃ n, b ≤ r n)
    (z : ∀ n, B.Cap (r n)) (step : ∀ n, B.proj (hr (Nat.le_succ n)) (z (n+1)) = z n) :
    ∃ x, ∀ n, B.get (r n) x = z n := by
  have agree {i j} (h : i ≤ j) {b} (hb : b ≤ r i) :
      B.proj hb (z i) = B.proj (hb.trans (hr h)) (z j) := by
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact ih.trans (by rw [← step j, proj_proj])
  choose m hm using cof
  let x b := B.proj (hm b) (z _)
  have ex {b} {i} (h : b ≤ r i) : x b = B.proj h (z i) := by
    rcases le_total (m b) i with k | k
    · exact agree k (hm b)
    · exact (agree k h).symm
  have hx : x ∈ B.whole := by
    intro b d h
    rw [ex (hm b), proj_proj, ex (h.trans (hm b))]
  exact ⟨⟨x, hx⟩, fun _ ↦ (ex le_rfl).trans (B.proj_self _)⟩

theorem get_surj (b : ℝ) : Function.Surjective (B.get b) := by
  intro v
  let r (n : ℕ) := b+n
  have hr : Monotone r := by intro i j h; dsimp [r]; gcongr
  have cof (a) : ∃ n, a ≤ r n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (a-b)
    exact ⟨n, by dsimp [r]; linarith⟩
  obtain ⟨w, hw⟩ := B.proj_surj (show b ≤ r 0 by simp [r]) v
  choose f hf using fun n z ↦ B.proj_surj (hr (Nat.le_succ n)) z
  let z : ∀ n, B.Cap (r n) := Nat.rec w f
  obtain ⟨x, hx⟩ := B.of_seq hr cof z (fun n ↦ hf n (z n))
  refine ⟨x, ?_⟩
  rw [← hw, show w = z 0 from rfl, ← hx, proj_get]

def run (s : ℝ) : B.whole →+ B.whole where
  toFun x := ⟨fun b ↦ B.send s (sub_add_cancel b s).ge (B.get (b-s) x), by
    intro b d h
    dsimp only
    rw [proj_send, ← B.proj_get (show d-s ≤ b-s by gcongr), send_proj]⟩
  map_zero' := Subtype.ext (funext fun b ↦ by simp)
  map_add' x y := Subtype.ext (funext fun b ↦ by simp)

theorem send_get (s : ℝ) (h : d ≤ b+s) (x) :
    B.send s h (B.get b x) = B.get d (B.run s x) := by
  change _ = B.send s _ (B.get (d-s) x)
  rw [← B.proj_get (show d-s ≤ b by linarith), send_proj]

def suf (a : ℝ) : AddSubgroup B.whole := (B.get a).ker

theorem mem_suf {x} : x ∈ B.suf a ↔ B.get a x = 0 := .rfl

theorem anti : Antitone B.suf := by
  intro a b h x hx
  rw [mem_suf, ← B.proj_get h, B.mem_suf.mp hx, map_zero]

theorem range_incl {x} (hx : x ∈ B.suf a) : ∃ z, B.incl a b z = B.get b x := by
  rcases le_total a b with h | h
  · rw [← B.proj_zero h, proj_get]
    exact hx
  · exact ⟨0, by rw [map_zero, B.mem_suf.mp (B.anti h hx)]⟩

theorem see_ex (a b) : ∃ g : B.suf a →+ B.bar a b, ∀ x, B.incl a b (g x) = B.get b x := by
  choose g hg using fun x : B.suf a ↦ B.range_incl (b := b) x.property
  exact ⟨⟨⟨g, B.incl_inj (by simp [hg])⟩, fun _ _ ↦ B.incl_inj (by simp [hg])⟩, hg⟩

theorem hasWitness : Nonempty B.Witness := by
  choose see he using B.see_ex
  refine ⟨⟨B.whole, B.suf, B.run, B.anti, ?_, ?_, ?_, ?_, ?_, ?_, see, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    obtain ⟨a, z, e⟩ := B.rep (B.get 0 x)
    refine ⟨min a 0, ?_⟩
    rw [mem_suf, ← B.proj_get (min_le_right a 0), ← e, proj_zero]
    exact ⟨_, B.incl_trim (min_le_left ..) z⟩
  · intro x hx
    exact B.ext (fun b ↦ by rw [map_zero]; exact hx b)
  · intro x hx
    simp only [mem_suf, map_sub, sub_eq_zero] at hx ⊢
    apply B.of_seq (r := fun n ↦ n) (fun _ _ h ↦ Nat.cast_le.mpr h)
      (fun b ↦ ⟨_, Nat.le_ceil b⟩) (fun n ↦ B.get n (x n))
    intro n
    rw [proj_get, hx]
  · intro x
    apply B.ext
    intro b
    rw [← B.send_get 0 (add_zero b).ge]
    exact B.proj_self _
  · intro s t x
    apply B.ext
    intro b
    rw [← B.send_get t (sub_add_cancel b t).ge,
      ← B.send_get s (sub_add_cancel _ s).ge, send_send, send_get]
  · intro s x a hx
    rw [mem_suf, ← B.send_get s le_rfl, B.mem_suf.mp hx, map_zero]
  · intro a b z
    rcases le_total a b with h | h
    · obtain ⟨x, hx⟩ := B.get_surj b (B.incl a b z)
      have hy : x ∈ B.suf a := by
        rw [mem_suf, ← B.proj_get h, hx, proj_zero]
        exact ⟨_, rfl⟩
      exact ⟨⟨x, hy⟩, B.incl_inj ((he ..).trans hx)⟩
    · exact ⟨0, by rw [map_zero, B.zero h z]⟩
  · intro a b x
    rw [← B.incl_inj.eq_iff, he, map_zero, mem_suf]
  · intro a b c d ha hb x
    apply B.incl_inj
    rw [← proj_incl, he, he, proj_get]
  · intro s a b c d ha hb x
    apply B.incl_inj
    rw [← send_incl, he, he, send_get]

section

def witness : B.Witness := Classical.choice B.hasWitness

def tower : Tower M where
  __ := B.witness
  bar := B.bar
  trim_ex ha hb := ⟨_, B.witness.trim ha hb⟩
  slide_ex s _ _ := ⟨_, B.semi_shift .., B.witness.shift s le_rfl le_rfl⟩

theorem tower_trim (ha : c ≤ a) (hb : d ≤ b) :
    B.tower.trim ha hb = B.trim ha hb := Obj.Hom.ext fun x => by
  obtain ⟨x, rfl⟩ := B.tower.surj a b x
  exact (B.tower.trim_see ha hb x).trans (B.witness.trim ha hb x).symm

theorem tower_shift (s : ℝ) (ha : c ≤ a+s) (hb : d ≤ b+s) :
    B.tower.bars.shift s ha hb = B.shift s ha hb := by
  funext x
  obtain ⟨x, rfl⟩ := B.tower.surj a b x
  exact (B.tower.bars_shift_see s ha hb x).trans (B.witness.shift s ha hb x).symm

theorem tower_slide (s a b : ℝ) :
    B.tower.slide s a b = B.shift s le_rfl le_rfl := by
  funext x
  obtain ⟨x, rfl⟩ := B.tower.surj a b x
  exact (B.tower.slide_see s x).trans (B.witness.shift s le_rfl le_rfl x).symm

end

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Bars



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.Tower

open Stage Obj Conjectures.Bsd.ShaAvImpossibleV1.AR
variable {H : Stage} {M : H.Motion} {T : Tower M}

namespace Lat

theorem idx_self (L : T.Lat) : L.idx L = 0 := by rw [idx_eq, sub_self]

theorem idx_add (L K N : T.Lat) : L.idx K + K.idx N = L.idx N := by
  simp only [idx_eq, sub_add_sub_cancel]

theorem idx_comm (L K : T.Lat) : L.idx K = -K.idx L := by rw [idx_eq, idx_eq, neg_sub]

end Lat

namespace Sub

variable (U : T.Sub)

def inclWin (L K : T.Lat) :
    Stage.Obj.Hom ((U.subLat L).window (U.subLat K)) (L.window K) :=
  U.incl.win (fun _ h => h) (fun _ h => h)

theorem inclWin_cls (L K) (x) :
    U.inclWin L K ((U.subLat L).cls (U.subLat K) x) =
      L.cls K ⟨U.incl x,x.property⟩ :=
  U.incl.win_cls _ _ x

theorem inclWin_injective (L K) : Function.Injective (U.inclWin L K) := by
  rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
  intro z
  obtain ⟨x,rfl⟩ := (U.subLat L).cls_surj (U.subLat K) z
  simp [Obj.Hom.mem_ker, inclWin_cls, Lat.cls_eq_zero, Cut.mem_bot, mem_subLat]

theorem range_inclWin (L K) : (U.inclWin L K).range = U.cut L K := Cut.ext fun z => by
  rw [Obj.Hom.mem_range, mem_cut]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := (U.subLat L).cls_surj (U.subLat K) z
    rw [inclWin_cls]
    exact ⟨_,x.val.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,U.inclWin_cls L K ⟨⟨x,hx⟩,x.property⟩⟩

theorem len_cut (L K) :
    len (U.cut L K) = ((U.subLat L).window (U.subLat K)).vol := by
  rw [← range_inclWin, ← Obj.Hom.map_top,
    Obj.Hom.len_map_of_injective (U.inclWin_injective ..), len_top]

theorem idx_subLat (L K) : (U.subLat L).idx (U.subLat K) = U.idx L K := by
  rw [Lat.idx, idx, len_cut, len_cut]

theorem idx_add (L K N) : U.idx L K + U.idx K N = U.idx L N := by
  simp only [← idx_subLat, Lat.idx_add]

theorem idx_self (L) : U.idx L L = 0 := by rw [← idx_subLat, Lat.idx_self]

theorem idx_comm (L K) : U.idx L K = -U.idx K L := by
  rw [← idx_subLat, ← idx_subLat, Lat.idx_comm]

theorem subLat_mono : Monotone U.subLat :=
  fun _ _ h _ hx => h hx

theorem idx_of_le {L K} (h : K ≤ L) : U.idx L K = len (U.cut L K) / M.unit := by
  rw [← idx_subLat, Lat.idx_of_le (U.subLat_mono h), len_cut]

theorem idx_nonneg {L K} (h : K ≤ L) : 0 ≤ U.idx L K := by
  rw [idx_of_le U h]
  exact div_nonneg (Cut.len_nonneg _) M.pos.le

theorem idx_mono_left {L K} (h : K ≤ L) (N) : U.idx K N ≤ U.idx L N := by
  rw [← U.idx_add L K]
  exact le_add_of_nonneg_left (U.idx_nonneg h)

theorem idx_anti_right (N) {L K} (h : K ≤ L) : U.idx N L ≤ U.idx N K := by
  rw [← U.idx_add N L K]
  exact le_add_of_nonneg_right (U.idx_nonneg h)

theorem cut_mono {U V : T.Sub} (h : U ≤ V) (L K) : U.cut L K ≤ V.cut L K := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨x,h hx,rfl⟩

theorem idx_mono {U V : T.Sub} (h : U ≤ V) {L K} (hk : K ≤ L) :
    U.idx L K ≤ V.idx L K := by
  rw [idx_of_le U hk, idx_of_le V hk]
  exact div_le_div_of_nonneg_right (len_mono (cut_mono h L K)) M.pos.le

theorem idx_le_gap (L K) : U.idx L K ≤ gap L K := by
  have h := sub_le_self (len (U.cut L K)) (U.cut K L).len_nonneg
  rw [idx, div_le_iff₀ M.pos, mul_comm, ← Lat.vol_window]
  exact h.trans (U.cut L K).len_le_vol

theorem rank_nonneg : 0 ≤ U.rank := U.sub.rank_nonneg

private theorem u_lat_ext {T : Tower M} {L K : T.Lat} (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

private theorem u_sub_ext {T : Tower M} {U V : T.Sub} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := by
  cases U; cases V; congr; exact SetLike.ext h

theorem subLat_down (L : T.Lat) (s) : U.subLat (L.down s) = (U.subLat L).down s := u_lat_ext fun x => by
  obtain ⟨x,rfl⟩ := (U.sub.roll s).surjective x
  simp [mem_subLat, Lat.roll_mem_down, U.incl.map_roll]

theorem idx_down (L : T.Lat) (s) : U.idx L (L.down s) = U.rank * s := by
  rw [← idx_subLat, subLat_down, Lat.idx_eq, Lat.len_down, sub_sub_cancel, rank]

theorem len_cut_down (L : T.Lat) {s} (hs : 0 ≤ s) :
    len (U.cut L (L.down s)) = M.unit * (U.rank * s) := by
  rw [← U.idx_down L s, U.idx_of_le (L.down_le hs), mul_div_cancel₀ _ M.pos.ne']

theorem len_piece {a b} (hab : a ≤ b) :
    len (U.piece a b) = M.unit * (U.rank * (b-a)) := by
  rw [rank, ← vol_bar hab]
  exact (Cut.vol_sub _).symm

theorem rank_eq_idx (L : T.Lat) : U.rank = U.idx L (L.down 1) := by rw [idx_down, mul_one]

theorem rank_mono : Monotone (rank (T := T)) := by
  intro U V h
  rw [U.rank_eq_idx 0, V.rank_eq_idx 0]
  exact idx_mono h (Lat.down_le 0 zero_le_one)

theorem eq_of_rank [H.Strict] {U V : T.Sub} (h : U ≤ V) (hr : V.rank ≤ U.rank) :
    U = V := by
  have e : U.rank = V.rank := le_antisymm (rank_mono h) hr
  apply le_antisymm h
  intro x hx
  apply U.closed
  intro b
  obtain ⟨a,hxa⟩ := T.cover x
  have le : U.piece a (max a b) ≤ V.piece a (max a b) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_piece.mp hz
    exact mem_piece.mpr ⟨y,h hy,rfl⟩

  have he := eq_of_len_eq le (by rw [U.len_piece (le_max_left ..),
    V.len_piece (le_max_left ..), e])
  have hm : T.see a (max a b) ⟨x,hxa⟩ ∈ U.piece a (max a b) := he.symm ▸
    mem_piece.mpr ⟨_,hx,rfl⟩
  obtain ⟨y,hy,hy'⟩ := mem_piece.mp hm
  exact ⟨y,hy,T.anti (le_max_right ..) ((T.see_eq_see ..).mp hy'.symm)⟩

theorem cut_top (L K : T.Lat) : (⊤ : T.Sub).cut L K = ⊤ := by
  apply top_le_iff.mp
  intro z _
  obtain ⟨x,rfl⟩ := L.cls_surj K z
  exact mem_cut.mpr ⟨x,trivial,rfl⟩

theorem cut_bot (L K : T.Lat) : (⊥ : T.Sub).cut L K = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_cut.mp hz
  rw [Cut.mem_bot, Lat.cls_eq_zero, mem_bot.mp hx]
  exact K.zero_mem

theorem idx_top (L K : T.Lat) : (⊤ : T.Sub).idx L K = L.idx K := by
  rw [idx, Lat.idx, cut_top, cut_top, len_top, len_top]

theorem idx_bot (L K : T.Lat) : (⊥ : T.Sub).idx L K = 0 := by
  simp [idx, cut_bot, Cut.len_bot]

theorem rank_top : (⊤ : T.Sub).rank = T.rank := by
  rw [rank_eq_idx _ 0, idx_top, Lat.idx_eq, Lat.len_down, mul_one, sub_sub_cancel]

theorem rank_bot : (⊥ : T.Sub).rank = 0 := by rw [rank_eq_idx _ 0, idx_bot]

theorem inclWin_cut {V} (h : V ≤ U) (L K) :
    (U.inclWin L K).map ((U.subSub V h).cut (U.subLat L) (U.subLat K)) = V.cut L K := Cut.ext fun z => by
  rw [Obj.Hom.mem_map, mem_cut]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_cut.mp hz
    rw [inclWin_cls]
    exact ⟨⟨U.incl x,x.property⟩,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_, ?_, U.inclWin_cls L K ⟨⟨x,h hx⟩,x.property⟩⟩
    exact mem_cut.mpr ⟨⟨⟨x,h hx⟩,x.property⟩,hx,rfl⟩

theorem len_cut_subSub {V} (h : V ≤ U) (L K) :
    len ((U.subSub V h).cut (U.subLat L) (U.subLat K)) = len (V.cut L K) := by
  rw [← U.inclWin_cut h, Obj.Hom.len_map_of_injective (U.inclWin_injective ..)]

theorem idx_subSub {V} (h : V ≤ U) (L K) :
    (U.subSub V h).idx (U.subLat L) (U.subLat K) = V.idx L K := by
  rw [idx, idx, len_cut_subSub, len_cut_subSub]

theorem rank_subSub {V} (h : V ≤ U) : (U.subSub V h).rank = V.rank := by
  rw [V.rank_eq_idx 0, rank_eq_idx _ (U.subLat 0), ← subLat_down, idx_subSub]

theorem sends_proj (L) : U.proj.Sends L (U.quotLat L) :=
  fun _ hx => U.mem_quotLat.mpr ⟨_,hx,rfl⟩

def projWin (L K) := U.proj.win (U.sends_proj L) (U.sends_proj K)

theorem projWin_cls (L K) (x) :
    U.projWin L K (L.cls K x) =
      (U.quotLat L).cls (U.quotLat K) ⟨U.proj x, U.sends_proj L x.property⟩ :=
  U.proj.win_cls _ _ x

theorem projWin_surjective (L K) : Function.Surjective (U.projWin L K) := by
  intro z
  obtain ⟨⟨x,hx⟩,rfl⟩ := (U.quotLat L).cls_surj (U.quotLat K) z
  obtain ⟨y,hy,rfl⟩ := U.mem_quotLat.mp hx
  exact ⟨_,U.projWin_cls L K ⟨y,hy⟩⟩

theorem ker_projWin {L K} (h : K ≤ L) : (U.projWin L K).ker = U.cut L K := Cut.ext fun z => by
  rw [Obj.Hom.mem_ker, mem_cut]
  constructor
  · obtain ⟨x,rfl⟩ := L.cls_surj K z
    rw [projWin_cls, Lat.cls_eq_zero]
    intro hx
    obtain ⟨y,hy,e⟩ := U.mem_quotLat.mp hx
    refine ⟨⟨x.val-y, L.sub_mem x.property (h hy)⟩, (U.qeq ..).mp e.symm, ?_⟩
    rw [Lat.cls_eq_cls]
    simpa using K.neg_mem hy
  · rintro ⟨x,hx,rfl⟩
    rw [projWin_cls, Lat.cls_eq_zero]
    change U.proj x ∈ _
    rw [(U.proj_eq_zero _).mpr hx]
    exact Lat.zero_mem _

theorem quotient_cut {V} (h : U ≤ V) (L K) :
    (U.quotSub V h).cut (U.quotLat L) (U.quotLat K) = (U.projWin L K).map (V.cut L K) := Cut.ext fun z => by
  rw [Obj.Hom.mem_map, mem_cut]
  constructor
  · rintro ⟨⟨x,hx⟩,hV,rfl⟩
    obtain ⟨y,hy,rfl⟩ := U.mem_quotLat.mp hx
    refine ⟨_, ?_, U.projWin_cls L K ⟨y,hy⟩⟩
    exact mem_cut.mpr ⟨_,U.proj_mem_quotSub.mp hV,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_cut.mp hz
    rw [projWin_cls]
    exact ⟨_,U.proj_mem_quotSub.mpr hx,rfl⟩

theorem len_cut_quotSub {V} (h : U ≤ V) {L K} (hk : K ≤ L) :
    len ((U.quotSub V h).cut (U.quotLat L) (U.quotLat K)) =
      len (V.cut L K) - len (U.cut L K) := by
  rw [quotient_cut, Obj.Hom.len_map, U.ker_projWin hk, gap_of_ge (cut_mono h ..)]

theorem quotLat_mono : Monotone U.quotLat :=
  fun _ _ h => AddSubgroup.map_mono h

theorem quotLat_down (L : T.Lat) (s) : U.quotLat (L.down s) = (U.quotLat L).down s := u_lat_ext fun x => by
  rw [U.mem_quotLat, Lat.mem_down]
  simp only [Lat.mem_down, U.mem_quotLat]
  constructor

  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,(U.proj.map_roll ..).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,U.proj.map_roll ..⟩

theorem idx_quotSub {V} (h : U ≤ V) (L K) :
    (U.quotSub V h).idx (U.quotLat L) (U.quotLat K) = V.idx L K - U.idx L K := by
  have step {L K} (hk : K ≤ L) :
      (U.quotSub V h).idx (U.quotLat L) (U.quotLat K) = V.idx L K - U.idx L K := by
    rw [idx_of_le _ (U.quotLat_mono hk), U.len_cut_quotSub h hk,
      V.idx_of_le hk, U.idx_of_le hk, sub_div]
  rw [← idx_add _ _ (U.quotLat (L ⊓ K)), step inf_le_left, idx_comm (U.quotSub ..),
    step inf_le_right, V.idx_comm K, U.idx_comm K,
    ← V.idx_add L (L ⊓ K) K, ← U.idx_add L (L ⊓ K) K]
  ring

theorem rank_quotSub {V} (h : U ≤ V) :
    (U.quotSub V h).rank = V.rank - U.rank := by
  rw [V.rank_eq_idx 0, U.rank_eq_idx 0, rank_eq_idx _ (U.quotLat 0),
    ← quotLat_down, idx_quotSub]

theorem quotSub_top : U.quotSub ⊤ le_top = ⊤ := u_sub_ext fun x => by
  obtain ⟨x,rfl⟩ := U.proj_surjective x
  exact ⟨fun _ => Sub.mem_top _, fun _ => U.proj_mem_quotSub.mpr (Sub.mem_top _)⟩

theorem rank_quot : U.quot.rank = T.rank - U.rank := by
  simpa [quotSub_top, rank_top] using U.rank_quotSub le_top

theorem idx_quotLat (L K) :
    (U.quotLat L).idx (U.quotLat K) = L.idx K - U.idx L K := by
  simpa [quotSub_top, idx_top] using U.idx_quotSub le_top L K

end Sub
end Conjectures.Bsd.ShaAvImpossibleV1.Tower