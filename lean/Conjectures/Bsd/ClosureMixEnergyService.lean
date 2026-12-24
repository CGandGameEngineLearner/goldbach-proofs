import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC14C15a

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {Q : HMat ℕ}
theorem pureMark (h : M.MarkerEnergy) (hk : b.OK Q) (hs : b.slots = ∅) :
    W.r (M.obj b Q) = (Q.restr b.mark).det ∧ W.Semi (M.obj b Q) (frameEnergy b Q) := by
  have zero : frameIncidence b = 0 := by simp [frameIncidence,hs]
  have ez : frameEnergy b Q = 0 := by
    simp [frameEnergy,frameGram,zero,hmatInner]
  rw [ez]
  exact ⟨h.rank hk hs,h.neutral hk hs⟩
theorem emptyElim (R : HMat ℕ) : hmatElimOn R ∅ = R := by
  have ze : QMat.select (Subtype.val : (∅ : Finset ℕ) → ℕ) = 0 := by
    apply QMat.ext
    intro i _
    exact False.elim (Finset.notMem_empty _ i.2)
  apply HMat.ext
  simp [hmatElimOn,hmatSchur,ze]
theorem emptyDet (R : HMat ℕ) : (R.restr ∅).det = 1 := by
  let _ : Subsingleton (QMat (∅ : Finset ℕ) Unit) :=
    ⟨fun _ _ => QMat.ext fun i _ => False.elim (Finset.notMem_empty _ i.2)⟩
  have h : QMat.colMap (R.restr ∅).mat = LinearMap.id := by
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [HMat.det,QMat.gdet,h,LinearMap.det_id]
  simp
theorem pureAux (h : M.AuxEnergy) (hk : b.OK Q) (hs : b.mark = ∅) :
    W.r (M.obj b Q) = (Q.restr b.mark).det ∧ W.Semi (M.obj b Q) (frameEnergy b Q) := by
  unfold frameEnergy
  rw [hs,emptyElim,emptyDet]
  exact ⟨h.rank hk hs,h.semi hk hs⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b c : Frame a} {Q R : HMat ℕ}
theorem prodRank [W.Strict] (A B : W.C.Ob) :
    W.r (A * B) = W.r A * W.r B := by
  have s : Sheet.Arr.On (W.η.split A B) (W.η.ob (A * B)) (W.η.ob A * W.η.ob B) :=
    W.η.splits.split_on A B
  rw [Sheet.Map.StrictMul.split_id (F := W.η) A B (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)] at s
  unfold Coh.r
  rw [show W.η.ob (A * B) = W.η.ob A * W.η.ob B from s.src.symm]
  unfold Sheet.Ob.rk
  rw [Sheet.Rectangle.full_mul]
  exact Sheet.ProductLength.len_mul (le_refl _) (le_refl _)
theorem splitData [W.Strict] [M.Laws] (hm : M.MarkerEnergy) (ha : M.AuxEnergy)
    (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R) (hs : b.slots = ∅) (he : c.mark = ∅) :
    let X := M.obj (b ⊔ c) (Q+R)
    W.Bundle X ∧ W.r X = (Q.restr b.mark).det ∧ W.d X = hmatInner R (frameGram c) * W.r X := by
  have m := (hm.neutral hb hs).semi
  have u := ha.semi hk he
  have hm0 : W.d (M.obj b Q) = 0 := by simpa using m.eq
  have hu : W.d (M.obj c R) = hmatInner R (frameGram c) := by
    rw [u.eq,ha.rank hk he,mul_one]
  dsimp only
  rw [Mix.Laws.obj_add hc hb hk,prodRank,ha.rank hk he,mul_one]
  refine ⟨W.over.mul m.bundle u.bundle,hm.rank hb hs,?_⟩
  have d : W.d (M.obj b Q * M.obj c R) = W.r (M.obj b Q) * W.d (M.obj c R) +
      W.d (M.obj b Q) * W.r (M.obj c R) := W.over.d_mul m.bundle _
  rw [d,hm0,hu,zero_mul,add_zero,mul_comm]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open Finset
namespace ExactFrame
variable {a : ℕ} {b c : Frame a} {Q R : HMat ℕ}
theorem off {ι κ : Type} {U V : Finset ℕ} {A : QMat ι ℕ} {B : QMat ℕ κ}
    (h : Disjoint U V) (ha : A.Cols U) (hb : B.Rows V) : A * B = 0 := by
  apply QMat.ext
  intro i j
  rw [QMat.mul_apply_of_cols ha,QMat.zero_apply]
  exact sum_eq_zero fun k hk => by rw [hb.eq_zero (disjoint_left.mp h hk) j,mul_zero]
theorem picker (b : Frame a) :
    (QMat.select (Subtype.val : b.mark → ℕ)).Cols b.axes := by
  intro i j h
  by_cases e : i.val = j
  · exact mem_union_left _ (e ▸ i.property)
  exact (h (by simp [QMat.select_apply,e])).elim
theorem sumRows {ι κ : Type} {u : Finset ℕ} {t : Finset κ} {f : κ → QMat ℕ ι}
    (h : ∀ k ∈ t, (f k).Rows u) : (∑ k ∈ t, f k).Rows u := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact fun _ _ a => (a rfl).elim
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem incRows (b : Frame a) : (frameIncidence b).Rows b.axes := by
  apply sumRows
  intro l hl
  apply sumRows
  intro j _ i y h
  by_cases he : i = μ l j
  · subst i
    exact mem_union_right _ (Frame.μ_mem_aux.mpr hl)
  exact (h (by simp [QMat.single_apply,he])).elim
theorem restrictAdd (s : Finset ℕ) (hz : QMat.select (Subtype.val : s → ℕ) * R.mat = 0) :
    (Q+R).restr s = Q.restr s := by
  apply HMat.ext
  simp only [HMat.restr,HMat.mat_select,HMat.mat_add,QMat.mul_add,hz,add_zero]
theorem blockInner (s : Finset ℕ) (F : HMat ℕ)
    (hz : QMat.select (Subtype.val : s → ℕ) * R.mat = 0)
    (hg : Q.mat * F.mat = 0) :
    hmatInner (hmatElimOn (Q+R) s) F = hmatInner R F := by
  unfold hmatInner hmatElimOn hmatSchur
  rw [HMat.mat_sub,HMat.mat_pull,HMat.mat_add,QMat.mul_add,hz,add_zero,
      QMat.sub_mul,QMat.add_mul,hg,zero_add,QMat.mul_assoc _ (_ * Q.mat) _,
      QMat.mul_assoc _ Q.mat _,hg,QMat.mul_zero,QMat.mul_zero,sub_zero]
theorem block (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R)
    (hs : b.slots = ∅) (he : c.mark = ∅) :
    ((Q+R).restr (b ⊔ c).mark).det = (Q.restr b.mark).det ∧
    frameEnergy (b ⊔ c) (Q+R) = hmatInner R (frameGram c) := by
  have hz := off hc.disj (picker b) hk.width.on.1
  have hg : Q.mat * (frameGram c).mat = 0 := off hc.disj hb.width.on.2 ((incRows c).mul _)
  have gm : frameGram (b ⊔ c) = frameGram c := by
    simp [frameGram,frameIncidence,hs]
  have mm : (b ⊔ c).mark = b.mark := by simp [he]
  constructor
  · rw [mm,restrictAdd (Q := Q) b.mark hz]
  · unfold frameEnergy
    rw [mm,gm]
    exact blockInner b.mark _ hz hg
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b c : Frame a} {Q R : HMat ℕ}
theorem split [W.Strict] [M.Laws] (hm : M.MarkerEnergy) (ha : M.AuxEnergy)
    (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R) (hs : b.slots = ∅) (he : c.mark = ∅) :
    let X := M.obj (b ⊔ c) (Q+R)
    W.r X = ((Q+R).restr (b ⊔ c).mark).det ∧
    W.d X = frameEnergy (b ⊔ c) (Q+R) * W.r X ∧
    (W.Semi X (frameEnergy (b ⊔ c) (Q+R)) ↔ ∀ U, W.Reg X U → W.deg X U ≤ frameEnergy (b ⊔ c) (Q+R) * len U) := by
  intro X
  obtain ⟨bundle,rank,deg⟩ := splitData hm ha hc hb hk hs he
  obtain ⟨det,e⟩ := block hc hb hk hs he
  rw [det,e]
  exact ⟨rank,deg,fun h _ hU=>h.le hU,fun h => ⟨bundle,deg,fun {U} => h U⟩⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u d : HMat ℕ}
theorem penExact [T.Laws] [W.Strict] (M : Mix T W Fn a) [M.Laws]
    (hb : b.OK u) (hd : d.On b.axes) (hs : d.Step) :
    ∃ s t, Sheet.ShortExact ((M.pen b).col u d s t) ((M.pen b).row u d s t) := by
  obtain ⟨s,t,h⟩ := T.exists_pencil hs
  have hu : u ∈ (M.pen b).dom := by rw [Mix.Laws.dom hb.valid]; exact hb.dom
  have hv : d.On (M.pen b).supp := by rw [Mix.Laws.supp hb.valid]; exact hd
  have hl := Mix.Laws.ex (M := M) hb.valid
  have hx := hl.lexAt hu hv hs h
  exact ⟨s,t,hx.exact,hx.mono,hl.epi hu hv hs h⟩
theorem chargeSum {C : Sheet} (q : C.Charge) {f g : C.Arr} (h : Sheet.ShortExact f g) :
    q.obj f.tgt = q.obj f.src + q.obj g.tgt := by
  have hf := q.map f (le_refl _)
  have hg := q.map g (le_refl _)
  have hk : g.ker ≤ g.src.full := fun _ hx => hx.1
  change q f.im + q (f.src.full ⊓ f.ker) = _ at hf
  change q g.im + q (g.src.full ⊓ g.ker) = _ at hg
  rw [h.mono,inf_bot_eq,q.zero,add_zero,h.eq] at hf
  rw [h.epi,inf_eq_right.mpr hk,hf] at hg
  rw [Sheet.Charge.obj,h.mid,←hg,add_comm]
  rfl
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
theorem plusSEQ {C : Sheet} (X Y : C.Ob) : Sheet.ShortExact (X.inl Y) (X.snd Y) := by
  refine ⟨⟨rfl, le_antisymm ?_ ?_⟩, le_antisymm ?_ bot_le, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    refine ⟨C.tgt_rule (C.inl_rule X Y) x,?_⟩
    change C.snd X Y (C.inl X Y x) = 0
    simpa using C.snd_pair X Y x 0
  · rintro z ⟨hz,h⟩
    change C.snd X Y z = 0 at h
    refine ⟨C.fst X Y z, C.tgt_rule (C.fst_rule X Y) z,?_⟩
    change C.inl X Y (C.fst X Y z) = z
    simpa [h,C.pr_self (C.plus X Y) hz] using C.pair_fst_snd X Y z
  · rintro x ⟨hx,h⟩
    change C.inl X Y x = 0 at h
    change x = 0
    simpa [h,C.pr_self X hx] using (C.fst_pair X Y x 0).symm
  · rintro _ ⟨z,_,rfl⟩
    exact C.tgt_rule (C.snd_rule X Y) z
  · intro y hy
    refine ⟨C.inr X Y y, C.tgt_rule (C.inr_rule X Y) y,?_⟩
    change C.snd X Y (C.inr X Y y) = y
    simpa [C.pr_self Y hy] using C.snd_pair X Y 0 y
theorem plusAdd {C : Sheet} (q : C.Charge) (X Y : C.Ob) :
    q.obj (Sheet.HasPlus.plus X Y) = q.obj X + q.obj Y := chargeSum q (plusSEQ X Y)
end ExactFrame

namespace ExactFrame
variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
theorem sendImage (f : C.Arr) : F.cut f.im = (F.arr f).im := by
  unfold Sheet.Arr.im Sheet.Map.cut
  rw [Sheet.Map.PP.map (F := F) f _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) (le_refl _),
    Sheet.Map.PP.full (F := F) _ (Sheet.Map.Total.all _),F.src_arr]
theorem sendKer (f : C.Arr) : F.cut f.ker = (F.arr f).ker := by
  unfold Sheet.Arr.ker Sheet.Map.cut
  rw [Sheet.Map.PP.comap (F := F) f _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) bot_le,
    Sheet.Map.PP.bot (F := F)]
theorem sendExact {f g : C.Arr} (h : Sheet.ShortExact f g) :
    Sheet.ShortExact (F.arr f) (F.arr g) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [F.tgt_arr,F.src_arr,h.mid]
  · rw [←sendImage,←sendKer,h.eq]
  · unfold Sheet.Arr.Mono
    rw [←sendKer,h.mono]
    exact Sheet.Map.PP.bot (F := F)
  · unfold Sheet.Arr.Epi
    rw [←sendImage,h.epi,F.tgt_arr]
    exact Sheet.Map.PP.full (F := F) _ (Sheet.Map.Total.all _)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u d : HMat ℕ}
theorem radd {f g : W.C.Arr} (h : Sheet.ShortExact f g) :
    W.r f.tgt = W.r f.src + W.r g.tgt := by
  have e := chargeSum (Sheet.Length.charge W.G) (sendExact W.η h)
  rw [W.η.tgt_arr,W.η.tgt_arr,W.η.src_arr] at e
  exact e
theorem midpoint [T.Laws] [W.Strict] (M : Mix T W Fn a) [M.Laws]
    (hb : b.OK u) (hd : d.On b.axes) (hs : d.Step) :
    let X := M.obj b u
    let Y := M.obj b (u + d)
    let Z := M.obj b (u + d + d)
    2 * W.r Y = W.r X + W.r Z ∧ 2 * W.d Y = W.d X + W.d Z := by
  intro X Y Z
  obtain ⟨s,t,h⟩ := penExact M hb hd hs
  have src : ((M.pen b).col u d s t).src = X := ((M.pen b).map_on u (u + d) s).src
  have tgt : ((M.pen b).row u d s t).tgt = Z :=
    ((M.pen b).map_on (u+d) (u+d+d) t).tgt
  have mid : ((M.pen b).col u d s t).tgt = Sheet.HasPlus.plus Y Y := by
    change Sheet.HasPlus.plus ((M.pen b).map u (u+d) s).tgt ((M.pen b).map u (u+d) t).tgt = _
    rw [Pen.tgt_map,Pen.tgt_map]
  have p : W.r (Sheet.HasPlus.plus Y Y) = W.r Y + W.r Y := radd (W:=W) (plusSEQ Y Y)
  have r := radd (W:=W) h
  have e := chargeSum W.charge h
  rw [src,tgt,mid,p,←two_mul] at r
  rw [src,tgt,mid,plusAdd,←two_mul] at e
  exact ⟨r,e⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type}
variable {b : Frame a} {u d : HMat ℕ}
theorem seqAffine (f : ℕ → ℝ) (h : ∀ n : ℕ, 2 * f (n+1) = f n + f (n+2)) (n : ℕ) :
    f n = f 0 + (n:ℝ) * (f 1 - f 0) := by
  suffices f n = f 0 + (n:ℝ) * (f 1 - f 0) ∧ f (n+1) = f n + (f 1 - f 0) from this.1
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · push_cast
      linarith [ih.1,ih.2]
    · linarith [h n,ih.2]
theorem along [T.Laws] [W.Strict] (M : Mix T W Fn a) [M.Laws]
    (hok : ∀ n : ℕ, b.OK (u + n • d)) (hd : d.On b.axes) (hs : d.Step) (n : ℕ) :
    let X := M.obj b u
    let Y := M.obj b (u+d)
    let Z := M.obj b (u+n • d)
    W.r Z = W.r X + (n:ℝ) * (W.r Y - W.r X) ∧
    W.d Z = W.d X + (n:ℝ) * (W.d Y - W.d X) := by
  let P := fun i : ℕ => M.obj b (u+i • d)
  have h (i : ℕ) : 2 * W.r (P (i+1)) = W.r (P i) + W.r (P (i+2)) ∧
      2 * W.d (P (i+1)) = W.d (P i) + W.d (P (i+2)) := by
    simpa only [P,show i+2 = (i+1)+1 from rfl,add_smul,one_smul,←add_assoc]
      using midpoint M (hok i) hd hs
  exact ⟨by simpa [P] using seqAffine (fun i => W.r (P i)) (fun i => (h i).1) n,
         by simpa [P] using seqAffine (fun i => W.d (P i)) (fun i => (h i).2) n⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type}
variable {b : Frame a} {u d : HMat ℕ}
theorem affineSlope (x y c : ℝ) (h : ∀ n : ℕ, x + (n:ℝ) * y ≤ c) : y ≤ 0 := by
  by_contra! hy
  obtain ⟨n,hn⟩ := exists_nat_gt ((c-x)/y)
  have := (div_lt_iff₀ hy).mp hn
  linarith [h n]
theorem rankStep [T.Laws] [W.Strict] (M : Mix T W Fn a) [M.Laws]
    (hok : ∀ n : ℕ, b.OK (u + n • d)) (hd : d.On b.axes) (hs : d.Step) :
    W.r (M.obj b u) ≤ W.r (M.obj b (u+d)) ∧
    ((∃ c, ∀ n : ℕ, W.r (M.obj b (u+n • d)) ≤ c) ↔
      ∀ n : ℕ, W.r (M.obj b (u+n • d)) = W.r (M.obj b u)) := by
  have e := fun n => (along M hok hd hs n).1
  have lo : -(W.r (M.obj b (u+d)) - W.r (M.obj b u)) ≤ 0 := by
    apply affineSlope (-W.r (M.obj b u)) _ 0
    intro n
    have h : 0 ≤ W.r (M.obj b (u+n • d)) := Sheet.Ob.rk_nonneg _
    rw [e n] at h
    rw [mul_neg]
    linarith
  refine ⟨by linarith,?_,?_⟩
  · rintro ⟨c,h⟩
    have hi := affineSlope (W.r (M.obj b u)) (W.r (M.obj b (u+d)) - W.r (M.obj b u)) c
      (fun n => (e n) ▸ h n)
    intro n
    rw [e n,le_antisymm hi (neg_nonpos.mp lo),mul_zero,add_zero]
  · exact fun h => ⟨_, fun n => (h n).le⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {S : Finset ℕ} {u d : HMat ℕ}
theorem stepData (T : Tower) [T.Laws] (hs : d.Step) : d.Allowed ∧ 0 ≤ d := by
  obtain ⟨s,t,h⟩ := T.exists_pencil hs
  have pt : T.pts.Nonempty := by
    by_contra bad
    exact one_ne_zero (T.pts_ext (s := 1) (t := 0) fun p hp => (bad ⟨p,hp⟩).elim)
  obtain ⟨p,hp⟩ := pt
  rcases h.bpf p hp with hl|hr
  · have hn : s ≠ 0 := fun eq => hl (by rw [eq, map_zero])
    exact ⟨T.allowed h.left hn,T.nonneg h.left hn⟩
  · have hn : t ≠ 0 := fun eq => hr (by rw [eq, map_zero])
    exact ⟨T.allowed h.right hn,T.nonneg h.right hn⟩
theorem widthSum (hu : u.Width S) (hd : d.Width S) : (u+d).Width S := by
  constructor
  · constructor
    · intro i j he
      by_contra hn
      rw [HMat.mat_add,QMat.add_apply,hu.allowed.mat.eq_zero hn,hd.allowed.mat.eq_zero hn,add_zero] at he
      exact he rfl
    · intro i j
      rw [HMat.mat_add,QMat.add_apply]
      exact add_mem (hu.allowed.mat.mem i j) (hd.allowed.mat.mem i j)
  · unfold HMat.On
    rw [HMat.mat_add]
    refine ⟨hu.on.1.add hd.on.1,?_⟩
    intro i j hij
    by_contra hj
    have h1 : u.mat i j = 0 := Classical.byContradiction fun hh => hj (hu.on.2 hh)
    have h2 : d.mat i j = 0 := Classical.byContradiction fun hh => hj (hd.on.2 hh)
    simp [QMat.add_apply,h1,h2] at hij
theorem rayOK (T : Tower) [T.Laws] (hb : b.OK u) (hd : d.On b.axes) (hs : d.Step)
    (n : ℕ) : b.OK (u+n • d) := by
  obtain ⟨ha,hp⟩ := stepData T hs
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    refine ⟨hb.valid,widthSum ih.width ⟨ha,hd⟩,?_⟩
    intro x hx hn
    rw [HMat.add_quad]
    exact add_pos_of_pos_of_nonneg (ih.pd hx hn) (HMat.quad_nonneg hp x)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type}
variable {b : Frame a} {u v : HMat ℕ}
theorem upperOK (hu : b.OK u) (hv : v.Width b.axes) (h : u ≤ v) : b.OK v :=
    ⟨hu.valid,hv,fun {_} hx ne => (hu.pd hx ne).trans_le (HMat.quad_le h _)⟩
theorem monotone [T.Laws] [W.Strict] (ps : PenSteps) (M : Mix T W Fn a) [M.Laws]
    (hu : b.OK u) (hv : v.Width b.axes) (h : u ≤ v) :
    W.r (M.obj b u) ≤ W.r (M.obj b v) := by
  apply ps.walk hu.width hv h (q:=1) one_pos
    (P:=fun q => W.r (M.obj b u) ≤ W.r (M.obj b q)) (le_refl _)
  intro z d hz hd hs _ hl _ ih
  exact ih.trans (rankStep M (rayOK T (upperOK hu hz hl) hd hs) hd hs).1
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b c : Frame a} {u d Q R : HMat ℕ}
theorem widthMono {S V : Finset ℕ} (h : u.Width S) (hle : S ⊆ V) : u.Width V :=
  ⟨h.allowed,h.on.1.mono hle,h.on.2.mono hle⟩
theorem auxFlat (ps : PenSteps) [T.Laws] [W.Strict] [M.Laws] (hm : M.MarkerEnergy) (ha : M.AuxEnergy)
    (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R) (hs : b.slots = ∅) (he : c.mark = ∅)
    (hu : (b ⊔ c).OK u) (h : u ≤ Q+R) (hd : d.On c.axes) (ht : d.Step) :
    ∀ n : ℕ, W.r (M.obj (b ⊔ c) (u+n • d)) = W.r (M.obj (b ⊔ c) u) := by
  let _ : PenSteps := ps
  have cx : c.axes ⊆ (b ⊔ c).axes := by rw [Frame.axes_sup];exact Finset.subset_union_right
  have bx : b.axes ⊆ (b ⊔ c).axes := by rw [Frame.axes_sup];exact Finset.subset_union_left
  have dx : d.On (b ⊔ c).axes := ⟨hd.1.mono cx,hd.2.mono cx⟩
  have rays := rayOK T hu dx ht
  apply (rankStep M rays dx ht).2.mp
  refine ⟨(Q.restr b.mark).det,fun n => ?_⟩
  have ok := rayOK T hk hd ht n
  have hi : u + n • d ≤ Q + (R + n • d) := by rw [←add_assoc];exact add_le_add_left h _
  have hw := widthSum (widthMono hb.width bx) (widthMono ok.width cx)
  exact (monotone ps M (rays n) hw hi).trans_eq (splitData hm ha hc hb ok hs he).2.1
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b c : Frame a} {u v Q R : HMat ℕ}
theorem auxAll (ps : PenSteps) [T.Laws] [W.Strict] [M.Laws] (hm : M.MarkerEnergy) (ha : M.AuxEnergy)
    (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R) (hs : b.slots = ∅) (he : c.mark = ∅)
    (hu : (b ⊔ c).OK u) (h : u ≤ Q+R) (hv : v.Width c.axes) (hp : 0 ≤ v) :
    W.r (M.obj (b ⊔ c) (u+v)) = W.r (M.obj (b ⊔ c) u) := by
  have cx : c.axes ⊆ (b ⊔ c).axes := by rw [Frame.axes_sup];exact Finset.subset_union_right
  let P := fun z : HMat ℕ => (b ⊔ c).OK (u + (z-R)) ∧ u + (z-R) ≤ Q+z ∧
    W.r (M.obj (b ⊔ c) (u+(z-R))) = W.r (M.obj (b ⊔ c) u)
  have goal : P (R+v) := by
    refine @PenSteps.walk ps _ _ _ hk.width (widthSum hk.width hv) (le_add_of_nonneg_right hp)
      1 one_pos P (by simpa [P] using And.intro hu h) ?_
    intro z d hz hd ht _ hl _ ih
    have dx : d.On (b ⊔ c).axes := ⟨hd.1.mono cx,hd.2.mono cx⟩
    have hz' := upperOK hk hz hl
    have ok := rayOK T ih.1 dx ht 1
    have eq := auxFlat ps hm ha hc hb hz' hs he ih.1 ih.2.1 hd ht 1
    simp only [one_smul] at eq ok
    unfold P
    rw [show u + (z+d-R) = u + (z-R) + d by abel,←add_assoc Q z d]
    exact ⟨ok,add_le_add_left ih.2.1 d,eq.trans ih.2.2⟩
  simpa using goal.2.2
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open scoped Quaternion
namespace PenRoute
open Finset
variable {s : Finset ℕ} {a : HMat ℕ}
theorem qcast (q : ℚ) (A : HMat ℕ) : q • A = (q : ℝ) • A := by
  apply HMat.ext_apply
  intro i j
  simp only [HMat.mat_rat_smul,HMat.mat_smul,QMat.rat_smul_apply,QMat.smul_apply]
  exact (Rat.cast_smul_eq_qsmul ℝ q _).symm
theorem ns (x : ℍ) : 0 ≤ Quaternion.normSq x := by
  rw [Quaternion.normSq_def']
  positivity
theorem real_sum (f : ℕ → ℍ) (u : Finset ℕ) :
    (∑ i ∈ u, f i).re = ∑ i ∈ u, (f i).re := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u h ih => simp [h,ih]
theorem qexp (ha : a.On s) (x : QCol ℕ) :
    a.quad x = ∑ j ∈ s, ∑ i ∈ s, (star (x i ()) * a i j * x j ()).re := by
  rw [HMat.quad,QMat.tr_fintype,Fintype.sum_unique]
  change ((x.adj * a.mat * x) () ()).re = _
  rw [QMat.mul_apply_of_cols (ha.2.mul _),real_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [QMat.mul_apply_of_rows _ ha.1,sum_mul,real_sum]
  simp only [QMat.adj_apply]
theorem onDiag (u : Finset ℕ) : (HMat.diagId u).On u := by
  constructor
  · intro i j h
    by_contra hi
    exact h (by simp [QMat.diagId_apply,hi])
  · intro i j h
    by_contra hj
    exact h (by by_cases he : i = j <;> simp [QMat.diagId_apply,he,hj])
theorem diag (u : Finset ℕ) (x : QCol ℕ) :
    (HMat.diagId u).quad x = ∑ i ∈ u, Quaternion.normSq (x i ()) := by
  rw [qexp (onDiag u)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem j hj]
  · simp [QMat.diagId_apply,hj,Quaternion.star_mul_self]
  · intro i hi h
    simp [QMat.diagId_apply,h]
theorem term (u v t : ℍ) {M : ℝ} (hu : Quaternion.normSq u ≤ M)
    (hv : Quaternion.normSq v ≤ M) :
    (star u * t * v).re ≤ (Quaternion.normSq t + 1)*M := by
  have h := ns t
  have hm := (ns u).trans hu
  have sq (d : ℍ) : d.re ^ 2 ≤ Quaternion.normSq d := by
    rw [Quaternion.normSq_def']
    nlinarith [sq_nonneg d.imI,sq_nonneg d.imJ,sq_nonneg d.imK]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sq _).trans ?_
  rw [map_mul,map_mul,show Quaternion.normSq (star u) = Quaternion.normSq u by
    simp [Quaternion.normSq_def']]
  calc
    _ ≤ M * (Quaternion.normSq t + 1)^2 * M :=
      mul_le_mul (mul_le_mul hu (by nlinarith [sq_nonneg (Quaternion.normSq t)]) h hm)
        hv (ns v) (by positivity)
    _ = _ := by ring
theorem upper (ha : a.On s) : ∃ q : ℚ, 0 < q ∧ a ≤ q • HMat.diagId s := by
  let m := ∑ j ∈ s, ∑ i ∈ s, (Quaternion.normSq (a i j) + 1)
  obtain ⟨r,hr⟩ := exists_nat_gt (max m 0)
  have m1 := (le_max_left m 0).trans hr.le
  have m2 := (le_max_right m 0).trans_lt hr
  refine ⟨r,by exact_mod_cast m2,?_⟩
  rw [qcast,HMat.le_iff]
  intro x
  rw [qexp ha,HMat.smul_quad,diag,Rat.cast_natCast]
  let M := ∑ i ∈ s, Quaternion.normSq (x i ())
  have h (i) (hi : i ∈ s) : Quaternion.normSq (x i ()) ≤ M :=
    single_le_sum (f := fun i => Quaternion.normSq (x i ())) (fun _ _ => ns _) hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m1 (show 0 ≤ M from sum_nonneg fun _ _ => ns _))
  unfold m
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [sum_mul]
  exact sum_le_sum fun i hi => term _ _ _ (h i hi) (h j hj)
end PenRoute
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {q : ℚ}
theorem diagWidth (S : Finset ℕ) (q : ℚ) : (q • HMat.diagId S).Width S := by
  constructor
  · constructor
    · intro i j h
      by_cases e : i = j
      · rw [e]
      · simp [HMat.mat_rat_smul,QMat.rat_smul_apply,QMat.diagId_apply,e] at h
    · intro i j
      rw [HMat.mat_rat_smul,HMat.mat_diagId,QMat.rat_smul_apply,QMat.diagId_apply]
      split
      · rw [Rat.smul_def,mul_one]
        rw [Rat.cast_def]
        exact div_mem (intCast_mem _ _) (natCast_mem _ _)
      · rw [smul_zero]
        exact zero_mem _
  · rw [PenRoute.qcast]
    unfold HMat.On
    rw [HMat.mat_smul]
    refine ⟨(PenRoute.onDiag S).1.smul _,?_⟩
    intro i j h
    by_contra hn
    have e : (HMat.diagId S).mat i j = 0 := Classical.byContradiction fun hh => hn ((PenRoute.onDiag S).2 hh)
    exact h (by rw [QMat.smul_apply,e,smul_zero])
theorem diagOK (hv : b.Valid) (hq : 0 < q) : b.OK (q • HMat.diagId b.axes) := by
  refine ⟨hv,diagWidth _ _,?_⟩
  intro x hx hn
  rw [PenRoute.qcast,HMat.smul_quad,PenRoute.diag]
  apply mul_pos (by exact_mod_cast hq : 0 < (q:ℝ))
  have nex : ∃ i, x i () ≠ 0 := by
    by_contra! h
    apply hn
    apply QMat.ext
    intro i j
    cases j
    exact h i
  obtain ⟨i,hi⟩ := nex
  exact Finset.sum_pos' (fun _ _ => PenRoute.ns _) ⟨i,b.mark_sub (hx hi),lt_of_le_of_ne (PenRoute.ns _) (fun e => hi (Quaternion.normSq_eq_zero.mp e.symm))⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b c : Frame a} {u v : HMat ℕ}
theorem diagUnion (hc : Frame.Apart b c) :
    HMat.diagId (b ⊔ c).axes = HMat.diagId b.axes + HMat.diagId c.axes := by
  apply HMat.ext_apply
  intro i j
  by_cases h : i ∈ b.axes
  · have h' : i ∉ c.axes := Finset.disjoint_left.mp hc.disj h
    simp [QMat.diagId_apply,h,h']
  · simp [QMat.diagId_apply,h]
theorem uncondAux (ps : PenSteps) [T.Laws] [W.Strict] [M.Laws] (hm : M.MarkerEnergy) (ha : M.AuxEnergy)
    (hc : Frame.Apart b c) (hs : b.slots = ∅) (he : c.mark = ∅)
    (hu : (b ⊔ c).OK u) (hv : v.Width c.axes) (hp : 0 ≤ v) :
    W.r (M.obj (b ⊔ c) (u+v)) = W.r (M.obj (b ⊔ c) u) := by
  obtain ⟨q,hq,h⟩ := @PenSteps.bound ps _ _ hu.on
  rw [diagUnion hc,smul_add] at h
  exact auxAll ps hm ha hc (diagOK hc.left hq) (diagOK hc.right hq) hs he hu h hv hp
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ}
theorem auxInvariant (ps : PenSteps) [T.Laws] [W.Strict] [M.Laws] (hm : M.MarkerEnergy) (ha : M.AuxEnergy)
    (hu : b.OK u) (hv : v.Width b.aux) (hp : 0 ≤ v) :
    W.r (M.obj b (u+v)) = W.r (M.obj b u) := by
  let L : Frame a := ⟨b.mark,∅⟩
  let R : Frame a := ⟨∅,b.slots⟩
  have eq : L ⊔ R = b := by apply Frame.ext <;> simp [L,R]
  have hL : L.Valid := hu.valid.mono (by rw [←eq];exact le_sup_left)
  have hR : R.Valid := hu.valid.mono (by rw [←eq];exact le_sup_right)
  have x : L.axes = b.mark := by simp [Frame.axes,Frame.aux,L]
  have y : R.axes = b.aux := by simp [Frame.axes,Frame.aux,R]
  have apart : L.Apart R := ⟨hL,hR,by rw [x,y];exact hu.valid.disj⟩
  have h := uncondAux ps hm ha apart rfl rfl (show (L ⊔ R).OK u by rw [eq];exact hu)
    (show v.Width R.axes by rw [y];exact hv) hp
  rwa [eq] at h
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem diagStep (i : ℕ) (hq : 0 < q) : (q • HMat.diagId {i}).Step := by
  refine ⟨color i,QMat.unitRow i,q,?_,hq,?_⟩
  · constructor
    · intro l j h
      by_cases h' : j = i
      · rw [h']
      · simp [QMat.unitRow,QMat.single_apply,h'] at h
    · intro l j
      simp only [QMat.unitRow,QMat.single_apply]
      split <;> [exact one_mem _;exact zero_mem _]
  · rw [PenRoute.qcast]
    congr 1
    apply HMat.ext_apply
    intro j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [QMat.diagId_apply,QMat.mul_apply_fintype,QMat.adj_apply,QMat.unitRow,QMat.single_apply,hj,hk,eq_comm]
    grind
theorem diagLe (S : Finset ℕ) (h : q ≤ r) : q • HMat.diagId S ≤ r • HMat.diagId S := by
  rw [PenRoute.qcast,PenRoute.qcast,HMat.le_iff]
  intro x
  rw [HMat.smul_quad,HMat.smul_quad,PenRoute.diag]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Finset.sum_nonneg fun _ _ => PenRoute.ns _)
theorem diagPlus (h : i ∉ S) :
    HMat.diagId (insert i S) = HMat.diagId {i} + HMat.diagId S := by
  apply HMat.ext_apply
  intro j k
  by_cases he : j = i
  · simp [QMat.diagId_apply,he,h]
  · simp [QMat.diagId_apply,he]
theorem addDiag (hu : b.OK u) (h : S ⊆ b.axes) (hq : 0 ≤ q) : b.OK (u + q • HMat.diagId S) := by
  refine upperOK hu (widthSum hu.width (widthMono (diagWidth _ _) h)) (le_add_of_nonneg_right ?_)
  simpa using diagLe S hq
theorem removeOne [T.Laws] [W.Strict] (M : Mix T W Fn a) [M.Laws]
    (hu : b.OK u) (hi : i ∈ b.axes) {c : ℝ} 
    (h : ∀ t : ℚ, 0 < t → c ≤ W.r (M.obj b (u + t • HMat.diagId {i}))) :
    c ≤ W.r (M.obj b u) := by
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((W.r (M.obj b (u+HMat.diagId {i})) - W.r (M.obj b u)) /
      (c-W.r (M.obj b u))) 0)
  have hpos : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ 0) hn)
  have ha := (div_lt_iff₀ (sub_pos.mpr lt)).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  let t := (n:ℚ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hd := (widthMono (diagWidth {i} t) (Finset.singleton_subset_iff.mpr hi)).on
  have hs := diagStep i ht
  have hsum := (along M (rayOK T hu hd hs) hd hs n).1
  have ee : n • (t • HMat.diagId {i}) = HMat.diagId {i} := by
    unfold t
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul, mul_inv_cancel₀ (by positivity : (n:ℚ) ≠ 0),one_smul]
  rw [ee] at hsum
  linarith [mul_le_mul_of_nonneg_left (h t ht) (Nat.cast_nonneg (α:=ℝ) n)]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem removeMany (ps : PenSteps) [T.Laws] [W.Strict] (M : Mix T W Fn a) [M.Laws]
    (hu : b.OK u) (hS : S ⊆ b.axes) {c : ℝ} 
    (h : ∀ t : ℚ, 0 < t → c ≤ W.r (M.obj b (u + t • HMat.diagId S))) :
    c ≤ W.r (M.obj b u) := by
  let _ : PenSteps := ps
  induction S using Finset.induction_on with
  | empty =>
    have ez : HMat.diagId (∅ : Finset ℕ) = 0 := by
      apply HMat.ext_apply
      intro i j
      simp [QMat.diagId_apply]
    simpa only [ez, smul_zero,add_zero] using h 1 one_pos
  | @insert i s hi ih =>
    have hc := Finset.insert_subset_iff.mp hS
    apply ih hc.2
    intro t ht
    refine removeOne M (addDiag hu hc.2 ht.le) hc.1 ?_
    intro r hr
    have hv := addDiag (addDiag hu hc.2 ht.le) (Finset.singleton_subset_iff.mpr hc.1) hr.le
    refine (h (min t r) (lt_min ht hr)).trans
      (monotone ps M (addDiag hu hS (lt_min ht hr).le) hv.width ?_)
    rw [diagPlus hi,smul_add,add_comm (_ • HMat.diagId {i}),add_assoc]
    exact add_le_add le_rfl (add_le_add (diagLe s (min_le_left t r)) (diagLe _ (min_le_right t r)))
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem smallTerm (p t z : ℍ) {δ D A : ℝ} (hd : 0 < δ) (hA : 0 ≤ A)
    (hp : Quaternion.normSq p ≤ D) (hz : Quaternion.normSq z ≤ D)
    (h : t = 0 ∨ Quaternion.normSq p ≤ A ∨ Quaternion.normSq z ≤ A) :
    (star p * t * z).re ≤ δ*D + (Quaternion.normSq t / δ)*A := by
  have nd := (PenRoute.ns _).trans hp
  have nt := PenRoute.ns t
  have sqre (x : ℍ) : x.re ^ 2 ≤ Quaternion.normSq x := by
    rw [Quaternion.normSq_def']
    nlinarith [sq_nonneg x.imI,sq_nonneg x.imJ,sq_nonneg x.imK]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sqre _).trans ?_
  rw [map_mul,map_mul,show Quaternion.normSq (star p) = Quaternion.normSq p by
    simp [Quaternion.normSq_def']]
  rw [mul_right_comm]
  have pq : Quaternion.normSq p * Quaternion.normSq z * Quaternion.normSq t ≤ D*A*Quaternion.normSq t := by
    rcases h with e|e|e
    · simp [e]
    · rw [mul_comm D A]
      exact mul_le_mul_of_nonneg_right (mul_le_mul e hz (PenRoute.ns _) hA) nt
    · exact mul_le_mul_of_nonneg_right (mul_le_mul hp e (PenRoute.ns _) nd) nt
  refine pq.trans ?_
  rw [show D*A*Quaternion.normSq t = (δ*D)*((Quaternion.normSq t / δ)*A) by field_simp]
  rw [pow_two]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    (by positivity) (by positivity)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Finset
theorem crossBound (hu : u.On b.axes) (hz : ∀ i ∈ b.mark, ∀ j ∈ b.mark, u i j = 0)
    (hq : 0 < q) : ∃ r : ℚ, 0 < r ∧
    u ≤ q • HMat.diagId b.axes + r • HMat.diagId b.aux := by
  let n : ℝ := b.axes.card
  let δ := (q:ℝ) / (n*n+1)
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 < δ := by unfold δ; positivity
  let M := ∑ j ∈ b.axes, ∑ i ∈ b.axes, Quaternion.normSq (u i j) / δ
  obtain ⟨m,hm⟩ := exists_nat_gt (max M 0)
  have hM := (le_max_left M 0).trans hm.le
  have hm0 := (le_max_right M 0).trans_lt hm
  refine ⟨m,by exact_mod_cast hm0,?_⟩
  rw [PenRoute.qcast,PenRoute.qcast,HMat.le_iff]
  intro x
  rw [PenRoute.qexp hu,HMat.add_quad,HMat.smul_quad,HMat.smul_quad,
    PenRoute.diag,PenRoute.diag,Rat.cast_natCast]
  let D := ∑ k ∈ b.axes, Quaternion.normSq (x k ())
  let A := ∑ k ∈ b.aux, Quaternion.normSq (x k ())
  have d0 : 0 ≤ D := sum_nonneg fun _ _ => PenRoute.ns _
  have a0 : 0 ≤ A := sum_nonneg fun _ _ => PenRoute.ns _
  have dx (k) (hk : k ∈ b.axes) : Quaternion.normSq (x k ()) ≤ D :=
    single_le_sum (f:=fun i => Quaternion.normSq (x i ())) (fun _ _ => PenRoute.ns _) hk
  have ax (k) (hk : k ∈ b.aux) : Quaternion.normSq (x k ()) ≤ A :=
    single_le_sum (f:=fun i => Quaternion.normSq (x i ())) (fun _ _ => PenRoute.ns _) hk
  have he : (n*n+1)*δ = (q:ℝ) := mul_div_cancel₀ _ (by positivity)
  have hδ : n*n*δ ≤ (q:ℝ) := by linarith
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hδ d0) (mul_le_mul_of_nonneg_right hM a0))
  have mulsum : n*n*δ*D = ∑ _ ∈ b.axes, ∑ _ ∈ b.axes, δ*D := by
    simp [n]; ring
  rw [mulsum]
  unfold M
  rw [sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  apply smallTerm _ _ _ hd a0 (dx i hi) (dx j hj)
  rcases mem_union.mp hi with him|hia
  · rcases mem_union.mp hj with hjm|hja
    · exact Or.inl (hz i him j hjm)
    · exact Or.inr (Or.inr (ax j hja))
  · exact Or.inr (Or.inl (ax i hia))
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem rankCompare (ps : PenSteps) [T.Laws] [W.Strict] [M.Laws]
    (hm : M.MarkerEnergy) (ha : M.AuxEnergy) (hu : b.OK u) (hv : b.OK v)
    (hz : ∀ i ∈ b.mark, ∀ j ∈ b.mark, u i j = v i j) :
    W.r (M.obj b u) ≤ W.r (M.obj b v) := by
  let _ : PenSteps := ps
  apply removeMany ps M hv (Finset.Subset.refl b.axes)
  intro t ht
  have hh : (u-v).On b.axes := by
    unfold HMat.On
    rw [HMat.mat_sub]
    constructor
    · intro i j hij
      by_contra h
      have e : u i j = 0 := Classical.byContradiction fun hh => h (hu.on.1 hh)
      have f : v i j = 0 := Classical.byContradiction fun hh => h (hv.on.1 hh)
      exact hij (by rw [QMat.sub_apply,e,f,sub_zero])
    · intro i j hij
      by_contra h
      have e : u i j = 0 := Classical.byContradiction fun hh => h (hu.on.2 hh)
      have f : v i j = 0 := Classical.byContradiction fun hh => h (hv.on.2 hh)
      exact hij (by rw [QMat.sub_apply,e,f,sub_zero])
  obtain ⟨r,hr,he⟩ := crossBound (b:=b) hh
    (by intro i hi j hj;rw [HMat.mat_sub,QMat.sub_apply,hz i hi j hj,sub_self]) ht
  have hb := addDiag hv (Finset.Subset.refl _) ht.le
  have hy := addDiag hb b.aux_sub hr.le
  have ne : 0 ≤ r • HMat.diagId b.aux := by simpa using diagLe b.aux hr.le
  rw [←auxInvariant ps hm ha hb (diagWidth _ r) ne]
  apply monotone ps M hu hy.width
  rw [add_assoc]
  exact sub_le_iff_le_add'.mp he
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Finset
noncomputable abbrev clip (u : HMat ℕ) (S : Finset ℕ) : HMat ℕ := hmatOnSet (↑S) u
theorem clipApply (i j : ℕ) : (clip u S) i j = if i ∈ S ∧ j ∈ S then u i j else 0 := by
  unfold clip hmatOnSet
  simp only [QMat.of_apply, Finset.mem_coe]
theorem clipWidth (hu : u.Allowed) (S : Finset ℕ) : (clip u S).Width S := by
  constructor
  · constructor
    · intro i j h
      rw [clipApply] at h
      split at h
      · exact hu.color h
      · contradiction
    · intro i j
      rw [clipApply]
      split
      · exact hu.mem i j
      · exact zero_mem _
  · constructor <;> intro i j h <;> rw [clipApply] at h <;> split at h <;> simp_all
theorem sandwich {ι : Type} {P : QMat ι ℕ} (hp : P.Cols S)
    (he : ∀ i ∈ S, ∀ j ∈ S, u i j = v i j) :
    P * u.mat * P.adj = P * v.mat * P.adj := by
  apply QMat.ext
  intro i j
  rw [QMat.mul_apply_of_rows _ hp.adj,QMat.mul_apply_of_rows _ hp.adj]
  refine sum_congr rfl fun k hk => ?_
  rw [QMat.mul_apply_of_cols hp,QMat.mul_apply_of_cols hp]
  congr 1
  exact sum_congr rfl fun l hl => by rw [he l hl k hk]
theorem clipPd (h : u.PosDefOn S) : (clip u S).PosDefOn S := by
  intro x hx hn
  have ht := sandwich (u:=clip u S) (v:=u) hx.adj (by
    intro i hi j hj
    simp [clipApply,hi,hj])
  rw [QMat.adj_adj] at ht
  rw [HMat.quad,ht]
  exact h hx hn
theorem clipRestr (u : HMat ℕ) (S : Finset ℕ) : (clip u S).restr S = u.restr S := by
  have hp : (QMat.select (Subtype.val : S → ℕ)).Cols S := by
    intro i j h
    by_cases e : i.val = j
    · exact e ▸ i.property
    exact (h (by simp [QMat.select_apply,e])).elim
  apply HMat.ext
  exact sandwich hp (by intro i hi j hj; simp [clipApply,hi,hj])
end ExactFrame


open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem generalRank (ps : PenSteps) [T.Laws] [W.Strict] [M.Laws] (hm : M.MarkerEnergy)
    (ha : M.AuxEnergy) (hu : b.OK u) : W.r (M.obj b u) = (u.restr b.mark).det := by
  let L : Frame a := ⟨b.mark,∅⟩
  let R : Frame a := ⟨∅,b.slots⟩
  have eq : L ⊔ R = b := by apply Frame.ext <;> simp [L,R]
  have hL : L.Valid := hu.valid.mono (by rw [←eq];exact le_sup_left)
  have hR : R.Valid := hu.valid.mono (by rw [←eq];exact le_sup_right)
  have x : L.axes = b.mark := by simp [Frame.axes,Frame.aux,L]
  have y : R.axes = b.aux := by simp [Frame.axes,Frame.aux,R]
  have apart : L.Apart R := ⟨hL,hR,by rw [x,y];exact hu.valid.disj⟩
  have ok : L.OK (clip u b.mark) :=
    ⟨hL,by rw [x];exact clipWidth hu.allowed _,clipPd hu.pd⟩
  have ok' : R.OK 0 := by
    refine ⟨hR, by simpa using diagWidth R.axes 0,?_⟩
    intro z hz hn
    exfalso
    apply hn
    apply QMat.ext
    intro i j
    exact hz.eq_zero (Finset.notMem_empty i) j
  have okb : b.OK (clip u b.mark) :=
    ⟨hu.valid,widthMono (clipWidth hu.allowed _) b.mark_sub,clipPd hu.pd⟩
  have main := (splitData hm ha apart ok ok' rfl rfl).2.1
  rw [eq,add_zero,show L.mark = b.mark from rfl,clipRestr] at main
  refine Eq.trans (le_antisymm (rankCompare ps hm ha hu okb ?_) (rankCompare ps hm ha okb hu ?_)) main
  all_goals intro i hi j hj; simp [clipApply,hi,hj]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Sheet
theorem kerKill {C : Sheet} (f : C.Arr) : f.map f.ker = ⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2
theorem fullQuot {C : Sheet} [C.Ab] (X : C.Ob) : (X.quot X.full).full = ⊥ := by
  have h : (X.proj X.full).Epi := Coker.proj_epi _ _ _
  have he : (X.proj X.full).src.full = (X.proj X.full).ker := by
    unfold Ob.proj
    rw [Coker.proj_src,Coker.proj_ker,inf_idem]
  unfold Ob.quot
  rw [←h,Arr.im,he,kerKill]
theorem satFull (W : Coh) (X : W.C.Ob) : W.sat X (W.η.ob X).full = X.full := by
  have hF : W.η.cut X.full = (W.η.ob X).full :=
    Sheet.Map.PP.full (F:=W.η) _ (Sheet.Map.Total.all _)
  have witness : ∃ U, W.Saturated X U ∧ W.η.cut U = (W.η.ob X).full := by
    refine ⟨X.full, ⟨le_rfl, (W.bundle_iff _).mpr ?_⟩,hF⟩
    intro V hV _
    rw [fullQuot] at hV
    exact bot_unique hV
  suffices ∀ U, W.Saturated X U ∧ W.η.cut U = (W.η.ob X).full → U = X.full from
    this _ (Classical.epsilon_spec witness)
  rintro U ⟨hs,h⟩
  let p := X.proj U
  have hker : p.ker = U := by
    unfold p Ob.proj
    rw [Coker.proj_ker,inf_eq_left.mpr hs.le]
  have hsrc : p.src = X := Coker.proj_src _ _ _
  have hcut : W.η.cut p.im = ⊥ := by
    have hpp (V : W.C.Cut) (hv : V ≤ p.src.full) :
        W.η.cut (p.map V) = (W.η.arr p).map (W.η.cut V) :=
      Sheet.Map.PP.map (F:=W.η) p V (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hv
    rw [Arr.im,hpp _ le_rfl,hsrc,hF,←h,←hker,←hpp p.ker (fun _ hx => hx.1),kerKill]
    exact Sheet.Map.PP.bot (F:=W.η)
  have him : p.im = ⊥ := (W.bundle_iff _).mp hs.bundle (by
    change p.im ≤ p.tgt.full
    exact (show p.Epi from Coker.proj_epi _ _ _).le) hcut
  refine le_antisymm hs.le ?_
  rw [←hker,←hsrc]
  intro x hx
  exact ⟨hx,show p.run x ∈ (⊥ : W.C.Cut) by rw [←him]; exact ⟨x,hx,rfl⟩⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Sheet
theorem satBot [W.Strict] {X : W.C.Ob} (hx : W.Bundle X) : W.sat X ⊥ = ⊥ := by
  have w : ∃ U, W.Saturated X U ∧ W.η.cut U = ⊥ := by
    refine ⟨⊥, ⟨bot_le,?_⟩,Sheet.Map.PP.bot (F:=W.η)⟩
    rw [Ob.quot,StrictZero.proj_bot]
    exact hx
  have ht := Classical.epsilon_spec w
  exact (W.bundle_iff X).mp hx ht.1.le ht.2
theorem botReg {X : W.C.Ob} (hx : W.Bundle X) : W.Reg X ⊥ :=
  ⟨⟨hx,bot_le⟩,⊥,bot_le,Sheet.Map.PP.bot (F:=W.η)⟩
theorem fullReg {X : W.C.Ob} (hx : W.Bundle X) : W.Reg X (W.η.ob X).full :=
  ⟨⟨hx,le_rfl⟩,X.full,le_rfl,Sheet.Map.PP.full (F:=W.η) _ (Sheet.Map.Total.all _)⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped NNReal
variable {A : W.C.Ob} {t : ℝ}
theorem semiH [W.Strict] (hs : W.Semi A t) (x : ℝ) :
    (W.D A).H x = max (t-x) 0 * W.r A := by
  let L := (W.D A).score x '' {U | (W.D A).Reg U}
  have he : max (t-x) 0 * W.r A ∈ L := by
    rcases le_total t x with h|h
    · refine ⟨⊥,botReg hs.bundle,?_⟩
      change W.charge (W.sat A ⊥) - x * len (⊥ : W.G.Cut) = _
      rw [satBot hs.bundle,W.charge.zero, Sheet.Cut.len_bot, max_eq_right (sub_nonpos.mpr h)]
      ring
    · refine ⟨(W.η.ob A).full,fullReg hs.bundle,?_⟩
      change W.charge (W.sat A (W.η.ob A).full) - x * W.r A = _
      rw [satFull,max_eq_left (sub_nonneg.mpr h)]
      change W.d A - _ = _
      rw [hs.eq,sub_mul]
  have hL : ∀ y ∈ L, y ≤ max (t-x) 0 * W.r A := by
    rintro _ ⟨U,(hu : W.Reg A U),rfl⟩
    change W.deg A U - x * len U ≤ _
    calc
      _ ≤ (t-x)*len U := by rw [sub_mul]; exact sub_le_sub (hs.le hu) le_rfl
      _ ≤ max (t-x) 0 * len U := mul_le_mul_of_nonneg_right (le_max_left _ _) U.len_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left (len_mono hu.le) (le_max_right _ _)
  exact le_antisymm (csSup_le ⟨_,he⟩ hL) (le_csSup ⟨_,fun y hy => hL y hy⟩ he)
theorem semiCall [W.Strict] (hs : W.Semi A t) :
    (W.slope A).call = (W.D A).H := by
  refine Classical.epsilon_spec (p:=fun s : SLaw => s.call = (W.D A).H) ?_
  refine ⟨(W.r A).toNNReal • SLaw.dirac t, ?_⟩
  funext x
  rw [semiH hs, SLaw.call,SLaw.μ_smul,integral_smul_nnreal_measure,SLaw.dirac]
  simp [NNReal.smul_def, max_eq_left (show 0 ≤ W.r A from (W.η.ob A).rk_nonneg), mul_comm]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped NNReal
variable {A B : W.C.Ob} {t s : ℝ}
theorem bounded [W.Strict] (hs : W.Semi A t) : ∀ᵐ x ∂(W.slope A).μ, x ≤ t := by
  have h : (W.slope A).call t = 0 := by rw [semiCall hs,semiH hs]; simp
  have hi : Integrable (fun x : ℝ => max (x-t) 0) (W.slope A).μ :=
    ((W.slope A).integrable.sub (integrable_const t)).sup (integrable_const 0)
  have e := (integral_eq_zero_iff_of_nonneg (fun x => le_max_right (x-t) 0) hi).mp h
  filter_upwards [e] with x hx
  exact sub_nonpos.mp ((le_max_left (x-t) 0).trans (le_of_eq hx))
theorem joint [W.Strict] [W.TensorCompat] (hs : W.Semi A s) (ht : W.Semi B t) :
    (W.slope (A*B)).call (s+t) = 0 := by
  rw [W.slope_mul hs.bundle ht.bundle,SLaw.call,SLaw.μ_mul,Measure.conv]
  rw [integral_map (by fun_prop) (by fun_prop)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (W.slope B).μ)).ae (bounded hs), (Measure.quasiMeasurePreserving_snd (μ := (W.slope A).μ)).ae (bounded ht)] with z hz hw
  exact max_eq_right (sub_nonpos.mpr (add_le_add hz hw))
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Sheet
variable {A : W.C.Ob} {U V : W.C.Cut}
theorem mapCutMono {C D : Sheet} (F : C.Map D) [F.PP] :
    Monotone F.cut := by
  intro U V h
  rw [←sup_eq_right]
  unfold Map.cut
  rw [←Map.PP.sup (F:=F),sup_eq_right.mpr h]
theorem maximal {f : W.C.Arr} (hf : W.Bundle f.tgt) (hV : V ≤ f.src.full)
    (h : W.η.cut V ≤ W.η.cut f.ker) : V ≤ f.ker := by
  have h0 : W.η.cut (f.map V) = ⊥ := by
    rw [show W.η.cut (f.map V) = (W.η.arr f).map (W.η.cut V) from
      Map.PP.map (F:=W.η) _ _ (Map.Total.all _) (Map.Total.all _) hV]
    rw [sendKer] at h
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (show x ∈ (W.η.arr f).ker from h hx).2
  have hv0 : f.map V = ⊥ := (W.bundle_iff _).mp hf (by
    rintro _ ⟨x,_,rfl⟩; exact W.C.tgt_rule f.good x) h0
  intro x hx
  exact ⟨hV hx,show f.run x ∈ (⊥ : W.C.Cut) by rw [←hv0];exact ⟨x,hx,rfl⟩⟩
theorem maxSat (hs : W.Saturated A U) (hv : V ≤ A.full) (h : W.η.cut V ≤ W.η.cut U) :
    V ≤ U := by
  have he : (A.proj U).ker = U := by unfold Ob.proj; rw [Coker.proj_ker,inf_eq_left.mpr hs.le]
  rw [←he] at h ⊢
  exact maximal (f:=A.proj U) hs.bundle (by unfold Ob.proj;rw [Coker.proj_src];exact hv) h
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Sheet
variable {A : W.C.Ob} {U V : W.C.Cut}
theorem vertical {f : W.C.Arr} (h : V ≤ f.tgt.full) (hz : W.η.cut V = ⊥) :
    W.η.cut (f.comap V) = W.η.cut f.ker := by
  rw [sendKer, show W.η.cut (f.comap V) = (W.η.arr f).comap (W.η.cut V) from
    Map.PP.comap (F:=W.η) f V (Map.Total.all _) (Map.Total.all _) h, hz]
  rfl
theorem saturatedOfMax (hu : U ≤ A.full)
    (hm : ∀ V, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) :
    W.Saturated A U := by
  refine ⟨hu,(W.bundle_iff _).mpr ?_⟩
  intro V hv hz
  let f := A.proj U
  have hf : f.Epi := Coker.proj_epi _ _ _
  have he : f.ker = U := by unfold f Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hu]
  have e := vertical (f:=f) hv hz
  rw [he] at e
  have h := hm (f.comap V) (by
    rw [←show f.src = A from Coker.proj_src _ _ _]
    exact fun _ hx => hx.1) e.le
  rw [←he] at h
  apply bot_unique
  intro y hy
  have hry : y ∈ f.im := hf.symm ▸ (show y ∈ f.tgt.full from hv hy)
  obtain ⟨x,hx,rfl⟩ := hry
  exact (show x ∈ f.ker from h ⟨hx,hy⟩).2
theorem satData {X : W.G.Cut} (hr : W.Reg A X) :
    W.Saturated A (W.sat A X) ∧ W.η.cut (W.sat A X) = X := by
  refine Classical.epsilon_spec (p:=fun V => W.Saturated A V ∧ W.η.cut V = X) ?_
  obtain ⟨U,hu,rfl⟩ := hr.lift
  let f := A.proj U
  have he : f.ker = U := by unfold f Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hu]
  have hs : f.src = A := Coker.proj_src _ _ _
  obtain ⟨Z,hz,h0,hq⟩ := W.exists_torsion f.tgt
  have h := vertical (f:=f) hz h0
  rw [he] at h
  refine ⟨f.comap Z,saturatedOfMax ?_ ?_,h⟩
  · rw [←hs]; exact fun _ hx => hx.1
  intro V hv hh
  rw [h,←he] at hh
  have hsub : V ≤ (Arr.comp (f.tgt.proj Z) f).ker := maximal (f:=Arr.comp (f.tgt.proj Z) f) hq (show V ≤ f.src.full by rw [hs];exact hv) (by
    have H : f.ker ≤ (Arr.comp (f.tgt.proj Z) f).ker := by
      intro x hx
      refine ⟨hx.1,?_⟩
      change (f.tgt.proj Z).run (f.run x) = 0
      rw [show f.run x = 0 from hx.2,map_zero]
    exact hh.trans (mapCutMono W.η H))
  have ho : (f.tgt.proj Z).ker = Z := by unfold Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hz]
  intro x hx
  refine ⟨(show x ∈ (Arr.comp (f.tgt.proj Z) f).ker from hsub hx).1,?_⟩
  rw [←ho]
  refine ⟨?_,(show x ∈ (Arr.comp (f.tgt.proj Z) f).ker from hsub hx).2⟩
  unfold Ob.proj
  rw [Coker.proj_src]
  exact W.C.tgt_rule f.good x
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem imVal {C : Sheet} (q : C.Charge) {f : C.Arr} (hf : f.Mono) :
    q f.im = q f.src.full := by
  have h := q.map f (le_refl _)
  rw [hf,inf_bot_eq,q.zero,add_zero] at h
  exact h
theorem imRank {f : W.C.Arr} (hf : f.Mono) : len (W.η.cut f.im) = W.r f.src := by
  rw [sendImage]
  have hm : (W.η.arr f).Mono := by
    unfold Arr.Mono
    rw [←sendKer,hf]
    exact Map.PP.bot (F:=W.η)
  have h := imVal (Length.charge W.G) hm
  rw [W.η.src_arr] at h
  exact h
theorem imSat {f g : W.C.Arr} (h : ShortExact f g) (hq : W.Bundle g.tgt) :
    W.Saturated f.tgt f.im := by
  apply saturatedOfMax
  · rintro _ ⟨x,_,rfl⟩
    exact W.C.tgt_rule f.good x
  intro V hv e
  rw [h.mid] at hv
  rw [h.eq] at e ⊢
  exact maximal hq hv e
theorem semi_test (hs : W.Semi A t) {f g : W.C.Arr}
    (h : ShortExact f g) (he : f.tgt = A) (hq : W.Bundle g.tgt) :
    W.d f.src ≤ t * W.r f.src := by
  subst A
  have hu := imSat h hq
  have hr : W.Reg f.tgt (W.η.cut f.im) :=
    ⟨⟨hs.bundle,by
      have hh := mapCutMono W.η hu.le
      rw [show W.η.cut f.tgt.full = (W.η.ob f.tgt).full from Map.PP.full (F:=W.η) _ (Map.Total.all _)] at hh
      exact hh⟩,f.im,hu.le,rfl⟩
  obtain ⟨hv,he⟩ := satData hr
  have heq := le_antisymm (maxSat hu hv.le he.le) (maxSat hv hu.le he.ge)
  have hh := hs.le hr
  rw [Coh.deg,heq,imVal W.charge h.mono,imRank h.mono] at hh
  exact hh
theorem short_mul {f g : W.C.Arr} (h : ShortExact f g) (hb : W.Bundle B) :
    ShortExact (f*B.id) (g*B.id) := by
  refine ⟨hb.flat h.toExact,?_, RightExact.epi _ h.epi⟩
  let z := f.src.zero f.src
  have he : z.im = ⊥ := by
    apply bot_unique; rintro _ ⟨x,_,rfl⟩; rfl
  have heq := hb.flat (f:=z) (g:=f) ⟨rfl,he.trans (Eq.symm h.mono)⟩
  unfold Arr.Mono
  rw [←heq.eq,Arr.im,Tensor.src_mul,Rectangle.full_mul,
    Rectangle.map_mul (le_refl _) (le_refl _)]
  change z.im * B.id.im = _
  rw [he,Rectangle.bot_mul]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem monoBundle {f : W.C.Arr} (hb : W.Bundle f.tgt) (hf : f.Mono) :
    W.Bundle f.src := by
  rw [W.bundle_iff]
  intro U h hu
  have h0 := maximal (f:=f) hb h (hu.le.trans bot_le)
  exact bot_unique (h0.trans (le_of_eq hf))
theorem descend [W.Strict] (ha : W.Bundle A) (ea : W.d A = t * W.r A)
    (hb : W.Semi B s) (hp : 0 < W.r B) (hh : W.Semi (A*B) (t+s)) :
    W.Semi A t := by
  refine ⟨ha,ea,?_⟩
  intro U hu
  obtain ⟨hv,he⟩ := satData hu
  let V := W.sat A U
  let f := A.incl V
  let g := A.proj V
  have ht : f.tgt = A := Reg.incl_tgt _ _ _
  have hi : f.im = V := by unfold f Ob.incl;rw [Reg.incl_im, inf_eq_left.mpr hv.le]
  have sk : g.ker = V := by unfold g Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hv.le]
  have h : ShortExact f g := ⟨⟨ht.trans (Eq.symm (Coker.proj_src _ _ _)),hi.trans sk.symm⟩,
    Reg.incl_mono _ _ _, Coker.proj_epi _ _ _⟩
  have h0 : W.Bundle f.src := monoBundle (by rw [ht];exact ha) h.mono
  have he' := semi_test hh (short_mul h hb.bundle) (by rw [Tensor.tgt_mul,ht];rfl)
    (by rw [Tensor.tgt_mul]; exact hv.bundle.mul hb.bundle)
  rw [Tensor.src_mul, W.d_mul h0, prodRank,show B.id.src = B from rfl,hb.eq] at he'
  have hz := imVal W.charge h.mono
  have hr := imRank (W:=W) h.mono
  rw [hi] at hz hr
  rw [he] at hr
  change W.charge V ≤ t * len U
  rw [hz,hr]
  change W.d f.src ≤ _
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [he']
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

open MeasureTheory
theorem lowerMass [W.Strict] (ha : W.Semi A t) :
    W.r A ≤ (W.slope A).mass := by
  have e : (W.slope A).call (t-1) = W.r A := by
    rw [semiCall ha,semiH ha,sub_sub_cancel,max_eq_left zero_le_one,one_mul]
  rw [←e,SLaw.call]
  have hi : Integrable (fun x : ℝ => max (x-(t-1)) 0) (W.slope A).μ :=
    ((W.slope A).integrable.sub (integrable_const _)).sup (integrable_const 0)
  have h := integral_mono_ae hi (integrable_const (1:ℝ)) (by
    filter_upwards [bounded ha] with x hx
    exact max_le (by linarith) zero_le_one)
  simpa [SLaw.mass,integral_const] using h
theorem massTimes (S T : SLaw) : (S*T).mass = S.mass * T.mass := by
  simp [SLaw.mass,Measure.conv,measureReal_def,Measure.map_apply (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1+p.2)) MeasurableSet.univ]
  rw [←Set.univ_prod_univ,Measure.prod_prod, ENNReal.toReal_mul]
theorem sameBad {C : W.C.Ob} (ha : (W.slope A).call ≠ (W.D A).H)
    (hc : (W.slope C).call ≠ (W.D C).H) : W.slope A = W.slope C := by
  have h (X : W.C.Ob) (hh : (W.slope X).call ≠ (W.D X).H) : 
      (fun s : SLaw => s.call = (W.D X).H) = fun _ => False := by
    funext s
    exact propext ⟨fun hs => hh (Classical.epsilon_spec (p:=fun z : SLaw => z.call = (W.D X).H) ⟨s,hs⟩),False.elim⟩
  unfold Coh.slope Deg.slope
  rw [h A ha,h C hc]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem productCut {C D : Sheet} [D.Length] (F : C.Map D) [F.Total] [F.PP] (f : C.Arr)
    {V : C.Cut} (hv : V ≤ f.src.full) :
    len (F.cut (f.map V)) + len (F.cut (V ⊓ f.ker)) = len (F.cut V) := by
  have ha : F.cut V ≤ (F.arr f).src.full := by
    have hh := mapCutMono F hv
    rw [show F.cut f.src.full = (F.ob f.src).full from Map.PP.full (F:=F) _ (Map.Total.all _)] at hh
    rw [F.src_arr]; exact hh
  have h := (Length.charge D).map (F.arr f) ha
  have hm : F.cut (f.map V) = (F.arr f).map (F.cut V) :=
    Map.PP.map (F:=F) _ _ (Map.Total.all _) (Map.Total.all _) hv
  have hi : F.cut (V ⊓ f.ker) = F.cut V ⊓ F.cut f.ker :=
    Map.PP.inf (F:=F) _ _ (Map.Total.all _) hv (fun _ hx => hx.1)
  rw [hm,hi,sendKer]
  exact h
theorem posCharge {V : W.C.Cut} (hv : V ≤ A.full) (h : W.η.cut V = ⊥) :
    0 ≤ W.charge V := by
  let f := A.incl V
  have hm : f.Mono := Reg.incl_mono _ _ _
  have hi : f.im = V := by unfold f Ob.incl;rw [Reg.incl_im, inf_eq_left.mpr hv]
  have hr := imRank (W:=W) hm
  have hd := imVal W.charge hm
  rw [hi,h,Cut.len_bot] at hr
  rw [←hi,hd]
  by_cases he : f.src.full = ⊥
  · rw [he,W.charge.zero]
  exact (W.tor_pos (A:=f.src) hr.symm he).le
theorem allCuts (hs : W.Semi A t) {U : W.C.Cut} (hu : U ≤ A.full) :
    W.charge U ≤ t * len (W.η.cut U) := by
  have hr : W.Reg A (W.η.cut U) :=
    ⟨⟨hs.bundle,by
      have hh := mapCutMono W.η hu
      rw [show W.η.cut A.full = (W.η.ob A).full from Map.PP.full (F:=W.η) _ (Map.Total.all _)] at hh
      exact hh⟩,U,hu,rfl⟩
  let V := W.sat A (W.η.cut U)
  obtain ⟨hv,he⟩ := satData hr
  have huv : U ≤ V := maxSat hv hu he.ge
  let p := A.proj U
  have hk : p.ker = U := by unfold p Ob.proj;rw [Coker.proj_ker,inf_eq_left.mpr hu]
  have hl : V ≤ p.src.full := by rw [show p.src = A from Coker.proj_src _ _ _];exact hv.le
  have hp : W.η.cut (p.map V) = ⊥ := by
    have eq : W.η.cut V = W.η.cut p.ker := he.trans (congrArg _ hk.symm)
    rw [show W.η.cut (p.map V) = (W.η.arr p).map (W.η.cut V) from
      Map.PP.map (F:=W.η) _ _ (Map.Total.all _) (Map.Total.all _) hl,eq,sendKer,kerKill]
  have hn := posCharge (A:=p.tgt) (V:=p.map V) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule p.good x) hp
  have eq := W.charge.map p hl
  rw [hk,inf_eq_right.mpr huv] at eq
  refine le_trans ?_ (hs.le hr)
  change W.charge U ≤ W.charge V
  rw [←eq]
  exact le_add_of_nonneg_left hn
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem sepPlus {C : Sheet} (X : C.Ob) : (X.snd X).ker ⊓ (X.fst X).ker = ⊥ := by
  apply bot_unique
  rintro z ⟨⟨hz,hz2⟩,_,hz1⟩
  change C.fst X X z = 0 at hz1
  change C.snd X X z = 0 at hz2
  change z = 0
  simpa [hz1,hz2,C.pr_self (C.plus X X) hz] using (C.pair_fst_snd X X z).symm
theorem doubleSemi (hs : W.Semi A t) : W.Semi (HasPlus.plus A A) t := by
  refine ⟨?_,?_,?_⟩
  · rw [W.bundle_iff]
    intro V hv e
    have h1 : V ≤ (A.snd A).ker := maximal (f:=A.snd A) hs.bundle hv (e.le.trans bot_le)
    have h2 : V ≤ (A.fst A).ker := maximal (f:=A.fst A) hs.bundle hv (e.le.trans bot_le)
    exact bot_unique ((le_inf h1 h2).trans (sepPlus A).le)
  · have hp : W.r (HasPlus.plus A A) = W.r A + W.r A := radd (W:=W) (plusSEQ A A)
    have hd : W.d (HasPlus.plus A A) = W.d A + W.d A := plusAdd W.charge A A
    rw [hp,hd,hs.eq,mul_add]
  intro X hx
  obtain ⟨hu,he⟩ := satData hx
  let U := W.sat (HasPlus.plus A A) X
  let V := U ⊓ (A.snd A).ker
  have hv : V ≤ (A.fst A).src.full := inf_le_left.trans hu.le
  have hh : V ⊓ (A.fst A).ker = ⊥ :=
    bot_unique ((inf_le_inf_right _ (inf_le_right (a:=U) (b:=(A.snd A).ker))).trans (sepPlus A).le)
  have h₁ := W.charge.map (A.snd A) hu.le
  have h₂ := W.charge.map (A.fst A) hv
  have l₁ := productCut W.η (A.snd A) hu.le
  have l₂ := productCut W.η (A.fst A) hv
  rw [hh,W.charge.zero,add_zero] at h₂
  rw [hh,show W.η.cut ⊥ = ⊥ from Map.PP.bot (F:=W.η),Cut.len_bot,add_zero] at l₂
  have s₁ := allCuts hs (U:=(A.snd A).map U) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule (W.C.snd_rule A A) x)
  have s₂ := allCuts hs (U:=(A.fst A).map V) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule (W.C.fst_rule A A) x)
  rw [h₂,l₂] at s₂
  rw [Coh.deg,←h₁,←show len (W.η.cut U) = len X from congrArg _ he,←l₁,mul_add]
  exact add_le_add s₁ s₂
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

open MeasureTheory
theorem upperProd [W.TensorCompat] (ha : W.Bundle A) (hb : W.Bundle B)
    (sa : ∀ᵐ x ∂(W.slope A).μ, x ≤ s) (sb : ∀ᵐ x ∂(W.slope B).μ, x ≤ t) :
    ∀ᵐ x ∂(W.slope (A*B)).μ, x ≤ s+t := by
  rw [W.slope_mul ha hb,SLaw.μ_mul,Measure.conv]
  apply (ae_map_iff (by fun_prop) (measurableSet_Iic)).mpr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (W.slope B).μ)).ae sa,
    (Measure.quasiMeasurePreserving_snd (μ := (W.slope A).μ)).ae sb] with z hz hw
  exact add_le_add hz hw
theorem ofUpper [W.Metric] (ha : W.Bundle A) (ea : W.d A = t*W.r A)
    (sa : ∀ᵐ x ∂(W.slope A).μ, x ≤ t)
    (h : (W.slope A).call = (W.D A).H) : W.Semi A t := by
  have hz : (W.D A).H t = 0 := by
    rw [←h,SLaw.call]
    apply integral_eq_zero_of_ae
    filter_upwards [sa] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)
  obtain ⟨C,hC⟩ := Coh.Metric.bdd (W:=W) ha
  have hd : BddAbove ((W.D A).score t '' {U | (W.D A).Reg U}) := by
    refine ⟨C + |t| * W.r A, ?_⟩
    rintro _ ⟨V,(hv : W.Reg A V),rfl⟩
    change W.deg A V - t * len V ≤ _
    rw [sub_eq_add_neg,←neg_mul]
    exact add_le_add (hC hv) ((mul_le_mul_of_nonneg_right (neg_le_abs t) V.len_nonneg).trans
      (mul_le_mul_of_nonneg_left (len_mono hv.le) (abs_nonneg _)))
  refine ⟨ha,ea,?_⟩
  intro U hu
  apply sub_nonpos.mp
  rw [←hz]
  exact le_csSup hd ⟨U,hu,rfl⟩
theorem viaDouble [W.Strict] [W.TensorCompat] [W.Metric]
    (ha : W.Bundle A) (ea : W.d A = t*W.r A) (hb : W.Semi B s) (hr : W.r B = 1)
    (sa : ∀ᵐ x ∂(W.slope A).μ, x ≤ t) (pm : 0 < (W.slope A).mass) :
    W.Semi A t := by
  let C := HasPlus.plus B B
  have hc := doubleSemi hb
  have rc : W.r C = 2 := by
    have hh : W.r C = W.r B + W.r B := radd (W:=W) (plusSEQ B B)
    rw [hh,hr];norm_num
  by_cases h : (W.slope A).call = (W.D A).H
  · exact ofUpper ha ea sa h
  have e : (W.slope (A*C)).call = (W.D (A*C)).H := by
    by_contra hh
    have he := congrArg SLaw.mass (sameBad h hh)
    rw [W.slope_mul ha hc.bundle,massTimes] at he
    have hl : 2 ≤ (W.slope C).mass := rc ▸ (lowerMass hc)
    nlinarith only [he,pm,hl]
  refine descend ha ea hc (by change 0 < W.r C;rw [rc];norm_num) ?_
  apply ofUpper (ha.mul hc.bundle) _ (upperProd ha hc.bundle sa (bounded hc)) e
  rw [W.d_mul ha,prodRank,ea,hc.eq];ring
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem flatZero (ha : W.Bundle A) (ea : W.d A = t * W.r A)
    (hz : W.r A = 0) : W.Semi A t := by
  have h0 : A.full = ⊥ := by
    by_contra h
    have he := W.tor_pos (A:=A) hz h
    rw [ea,hz,mul_zero] at he
    exact (lt_irrefl _) he
  refine ⟨ha,ea,?_⟩
  intro U hu
  obtain ⟨hv,he⟩ := satData hu
  have hs := bot_unique (hv.le.trans h0.le)
  rw [hs,show W.η.cut ⊥ = ⊥ from Map.PP.bot (F:=W.η)] at he
  rw [Coh.deg,hs,W.charge.zero,←he,Cut.len_bot,mul_zero]
theorem tensorLine [W.Strict] [W.TensorCompat] [W.Metric]
    (ha : W.Semi A t) (hb : W.Semi B s) (hr : W.r B = 1) :
    W.Semi (A*B) (t+s) := by
  have h := ha.bundle.mul hb.bundle
  have d : W.d (A*B) = (t+s)*W.r (A*B) := by
    rw [W.d_mul ha.bundle,prodRank,ha.eq,hb.eq];ring
  rcases (show 0 ≤ W.r A from (W.η.ob A).rk_nonneg).eq_or_lt with hz|hp
  · exact flatZero h d (by rw [prodRank,←hz,zero_mul])
  refine viaDouble h d hb hr (upperProd ha.bundle hb.bundle (bounded ha) (bounded hb)) ?_
  rw [W.slope_mul ha.bundle hb.bundle, massTimes]
  exact mul_pos (hp.trans_le (lowerMass ha)) (lt_of_lt_of_le (by rw [hr];norm_num) (lowerMass hb))
end ExactFrame
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

variable {c : Frame a}
theorem splitSemi [W.Strict] [W.Metric] [W.TensorCompat] [M.Laws]
    (hm : M.MarkerEnergy) (ha : M.AuxEnergy)
    (hc : Frame.Apart b c) (hb : b.OK u) (hk : c.OK v) (hs : b.slots = ∅) (he : c.mark = ∅) :
    W.Semi (M.obj (b ⊔ c) (u+v)) (frameEnergy (b ⊔ c) (u+v)) := by
  have h := tensorLine (hm.neutral hb hs).semi (ha.semi hk he) (ha.rank hk he)
  rw [Mix.Laws.obj_add hc hb hk,(block hc hb hk hs he).2]
  simpa only [zero_add] using h
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

def Lower (W : Coh) (A : W.C.Ob) (t : ℝ) : Prop :=
  ∀ U : W.C.Cut, U ≤ A.full →
    W.charge U - t * len (W.η.cut U) ≤ W.d A - t * W.r A

theorem semiLower (h : W.Semi A t) : Lower W A t := by
  intro U hu
  rw [h.eq,sub_self]
  exact sub_nonpos.mpr (allCuts h hu)

theorem lowerDegree (h : Lower W A t) : t * W.r A ≤ W.d A := by
  have e := h ⊥ bot_le
  rw [W.charge.zero, show W.η.cut ⊥ = ⊥ from Map.PP.bot (F:=W.η),Cut.len_bot,
    mul_zero,sub_zero] at e
  exact sub_nonneg.mp e

theorem semiLowerIff (ha : W.Bundle A) : W.Semi A t ↔ Lower W A t ∧ W.d A = t * W.r A := by
  refine ⟨fun h => ⟨semiLower h,h.eq⟩,?_⟩
  rintro ⟨h,he⟩
  refine ⟨ha,he,?_⟩
  intro U hu
  obtain ⟨hv,eq⟩ := satData hu
  have p := h _ hv.le
  rw [eq,he,sub_self] at p
  exact sub_nonpos.mp p

theorem epiLower {g : W.C.Arr} (hg : g.Epi) (h : Lower W g.src t) :
    Lower W g.tgt t := by
  intro U hu
  let V := g.comap U
  have hv : V ≤ g.src.full := fun _ hx => hx.1
  have hk : g.ker ≤ V := by
    intro x hx
    exact ⟨hx.1,show g.run x ∈ U from (show (⊥ : W.C.Cut) ≤ U from bot_le) hx.2⟩
  have he : g.map V = U := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩;exact (show x ∈ g.comap U from hx).2
    · intro y hy
      have h1 : y ∈ g.im := hg.symm ▸ (show y ∈ g.tgt.full from hu hy)
      obtain ⟨x,hx,rfl⟩ := h1
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  have l1 := productCut W.η g hv
  have v1 := W.charge.map g hv
  rw [he,inf_eq_right.mpr hk] at l1 v1
  have l2 := productCut W.η g (le_refl _)
  have v2 := W.charge.map g (le_refl _)
  have hkg : g.ker ≤ g.src.full := fun _ hx => hx.1
  have full (Y : W.C.Ob) : W.η.cut Y.full = (W.η.ob Y).full :=
    Map.PP.full (F:=W.η) _ (Map.Total.all _)
  rw [←Arr.im,hg,inf_eq_right.mpr hkg,full,full] at l2
  rw [←Arr.im,hg,inf_eq_right.mpr hkg] at v2
  have p := h _ hv
  change W.r g.tgt + len (W.η.cut g.ker) = W.r g.src at l2
  change W.d g.tgt + W.charge g.ker = W.d g.src at v2
  rw [←l1,←v1,←l2,←v2] at p
  linarith
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
open Sheet
variable {W : Coh} {A B : W.C.Ob} {t s : ℝ}

theorem doubleLower (h : Lower W A t) : Lower W (HasPlus.plus A A) t := by
  intro U hu
  have hp : W.r (HasPlus.plus A A) = W.r A + W.r A := radd (W:=W) (plusSEQ A A)
  have hd : W.d (HasPlus.plus A A) = W.d A + W.d A := plusAdd W.charge A A
  let V := U ⊓ (A.snd A).ker
  have hv : V ≤ (A.fst A).src.full := inf_le_left.trans hu
  have hh : V ⊓ (A.fst A).ker = ⊥ :=
    bot_unique ((inf_le_inf_right _ (inf_le_right (a:=U) (b:=(A.snd A).ker))).trans (sepPlus A).le)
  have h₁ := W.charge.map (A.snd A) hu
  have h₂ := W.charge.map (A.fst A) hv
  have l₁ := productCut W.η (A.snd A) hu
  have l₂ := productCut W.η (A.fst A) hv
  rw [hh,W.charge.zero,add_zero] at h₂
  rw [hh,show W.η.cut ⊥ = ⊥ from Map.PP.bot (F:=W.η),Cut.len_bot,add_zero] at l₂
  have s₁ := h ((A.snd A).map U) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule (W.C.snd_rule A A) x)
  have s₂ := h ((A.fst A).map V) (by
    rintro _ ⟨x,_,rfl⟩;exact W.C.tgt_rule (W.C.fst_rule A A) x)
  rw [h₂,l₂] at s₂

  rw [←h₁,←l₁,hp,hd,mul_add,mul_add]
  linarith
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

variable {d : HMat ℕ} {t : ℝ}
theorem widthNeg (hd : d.Width S) : (-d).Width S := by
  constructor
  · constructor
    · intro i j ne
      exact hd.allowed.mat.color (i:=i) (j:=j) (fun he => ne (by simp [he]))
    · intro i j
      rw [HMat.mat_neg,QMat.neg_apply]
      exact neg_mem (hd.allowed.mat.mem i j)
  · constructor
    · intro i j ne
      exact hd.on.1 (i:=i) (j:=j) (fun he => ne (by simp [he]))
    · intro i j ne
      exact hd.on.2 (i:=i) (j:=j) (fun he => ne (by simp [he]))
theorem lowerStep [T.Laws] [W.Strict] (M : Mix T W Fn a) [M.Laws]
    (hu : b.OK (u-d)) (hd : d.On b.axes) (hs : d.Step)
    (h : Lower W (M.obj b u) t) : Lower W (M.obj b (u+d)) t := by
  obtain ⟨s,z,hp⟩ := penExact M hu hd hs
  have em : ((M.pen b).row (u-d) d s z).src = Sheet.HasPlus.plus (M.obj b u) (M.obj b u) := by
    rw [←hp.mid]
    change Sheet.HasPlus.plus ((M.pen b).map (u-d) (u-d+d) s).tgt
      ((M.pen b).map (u-d) (u-d+d) z).tgt = _
    rw [Pen.tgt_map,Pen.tgt_map,sub_add_cancel]
  have et : ((M.pen b).row (u-d) d s z).tgt = M.obj b (u+d) := by
    have h0 : ((M.pen b).row (u-d) d s z).tgt = M.obj b (u-d+d+d) := ((M.pen b).map_on (u-d+d) (u-d+d+d) z).tgt
    rw [sub_add_cancel] at h0
    exact h0
  rw [←et]
  apply epiLower hp.epi
  rw [em]
  exact doubleLower h
theorem lowerWalk [T.Laws] [W.Strict] (ps : PenSteps) (M : Mix T W Fn a) [M.Laws]
    (hu : b.OK u) (hv : v.Width b.axes) (h : u ≤ v) (hq : 0 < q)
    (pad : b.OK (u - q • HMat.diagId b.axes))
    (base : Lower W (M.obj b u) t) : Lower W (M.obj b v) t := by
  apply ps.walk hu.width hv h hq (P:=fun x => Lower W (M.obj b x) t) base
  intro x d hx hd hs hdb hle _ ih
  apply lowerStep M _ hd hs ih
  apply upperOK pad _ (sub_le_sub hle hdb)
  rw [sub_eq_add_neg]
  exact widthSum hx (widthNeg ⟨(stepData T hs).1,hd⟩)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {d : HMat ℕ} {t : ℝ}
def Approximable (b : Frame a) (v : HMat ℕ) : Prop :=
  ∀ t : ℝ, t < frameEnergy b v → ∃ L R : Frame a, ∃ Q Z : HMat ℕ, ∃ q : ℚ,
    L ⊔ R = b ∧ L.Apart R ∧ L.OK Q ∧ R.OK Z ∧ L.slots = ∅ ∧ R.mark = ∅ ∧
    b.OK (Q+Z) ∧ Q+Z ≤ v ∧ 0 < q ∧ b.OK (Q+Z-q • HMat.diagId b.axes) ∧
    t ≤ frameEnergy b (Q+Z)
def MixedMid (b : Frame a) : Prop :=
  ∀ u d : HMat ℕ, b.OK u → d.On b.axes → d.Step →
    2 * ((u+d).restr b.mark).det * frameEnergy b (u+d) =
      (u.restr b.mark).det * frameEnergy b u +
        ((u+d+d).restr b.mark).det * frameEnergy b (u+d+d)
theorem lowerMono {A : W.C.Ob} {s : ℝ} (h : Lower W A s) (ht : t ≤ s) :
    Lower W A t := by
  intro U hu
  have hn : len (W.η.cut U) ≤ W.r A := by
    have hl := mapCutMono W.η hu
    rw [show W.η.cut A.full = (W.η.ob A).full from Sheet.Map.PP.full (F:=W.η) _ (Sheet.Map.Total.all _)] at hl
    exact Conjectures.Bsd.SeedC03.HeckeWeil.AR.len_mono hl
  linarith only [h U hu,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hn)]
theorem lowerLimit {A : W.C.Ob} (h : ∀ s, s < t → Lower W A s) :
    Lower W A t := by
  intro U hu
  have e : ∀ᶠ s in nhdsWithin t (Set.Iio t), W.charge U - s * Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (W.η.cut U)
      ≤ W.d A - s * W.r A :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun _ hs => h _ hs U hu)
  exact le_of_tendsto_of_tendsto (b:=nhdsWithin t (Set.Iio t))
    (f:=fun s : ℝ => W.charge U - s * len (W.η.cut U)) (g:=fun s : ℝ => W.d A - s * W.r A)
    (Continuous.tendsto (by fun_prop) t |>.mono_left nhdsWithin_le_nhds)
    (Continuous.tendsto (by fun_prop) t |>.mono_left nhdsWithin_le_nhds) e
theorem lowerGeneral (ps : PenSteps) [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat] [M.Laws]
    (hm : M.MarkerEnergy) (ha : M.AuxEnergy) (hu : b.OK u) (hu' : Approximable b u) :
    Lower W (M.obj b u) (frameEnergy b u) := by
  apply lowerLimit
  intro s hs
  obtain ⟨L,R,Q,Z,k,eq,hc,hb,hz,hl,hr,hok,hq,hk,hpad,he⟩ := hu' s hs
  have h := splitSemi hm ha hc hb hz hl hr
  rw [eq] at h
  exact lowerWalk ps M hok hu.width hq hk hpad (lowerMono (semiLower h) he)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {Fn : Type} {M : Mix T W Fn a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem fromMatrices (ps : PenSteps) [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat] [M.Laws]
    (hm : M.MarkerEnergy) (ha : M.AuxEnergy)
    (approx : ∀ v, b.OK v → Approximable b v) (mid : MixedMid b) (hv : b.OK v) :
    W.Semi (M.obj b v) (frameEnergy b v) := by
  have low := fun z hz => lowerGeneral ps hm ha (u:=z) hz (approx z hz)
  refine (semiLowerIff (Mix.Laws.bundle hv)).mpr ⟨low v hv,?_⟩
  obtain ⟨L,R,Q,Z,k,eq,hc,hb,hz,hl,hr,hok,hq,hk,hpad,_⟩ :=
    approx v hv _ (sub_lt_self _ zero_lt_one)
  have h0 := splitSemi hm ha hc hb hz hl hr
  rw [eq] at h0
  apply ps.walk hok.width hv.width hq hk
    (P:=fun z => W.d (M.obj b z) = frameEnergy b z * W.r (M.obj b z)) h0.eq
  intro z d hw hd hs hdq hx hy ih
  have hz0 : b.OK z := upperOK hok hw hx
  have hdw : d.Width b.axes := ⟨(stepData T hs).1,hd⟩
  have h₁ : b.OK (z-d) := upperOK hpad
    (by rw [sub_eq_add_neg];exact widthSum hw (widthNeg hdw)) (sub_le_sub hx hdq)
  have h₂ : b.OK (z+d) := upperOK hz0 (widthSum hw hdw) (le_add_of_nonneg_right (stepData T hs).2)
  have r₁ := lowerDegree (low _ h₁)
  have r₂ := lowerDegree (low _ h₂)
  have m := (midpoint M h₁ hd hs).2
  have n := mid (z-d) d h₁ hd hs
  rw [sub_add_cancel] at m n
  rw [←generalRank ps hm ha hz0,←generalRank ps hm ha h₁,←generalRank ps hm ha h₂] at n
  linarith only [n,m,ih,r₁,r₂]
theorem energyOfTwo (ps : PenSteps)
    (approx : ∀ {a : ℕ} (b : Frame a) (v : HMat ℕ), b.OK v → Approximable b v)
    (mid : ∀ {a : ℕ} (b : Frame a), MixedMid b) : Mix.EnergyService := by
  constructor
  intro T W Fn a _ _ _ _ M _ hm ha
  exact ⟨fun {_ _} h => generalRank ps hm ha h,fun {b _} h => fromMatrices ps hm ha (approx b) (mid b) h⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι] [Finite κ]
omit [Finite ι] [Finite κ] in
theorem actMul (X : QMat ι κ) (Y : QMat κ ι) :
    (X*Y : QMat ι ι).colMap = X.colMap.comp Y.colMap :=
  LinearMap.ext fun _ => QMat.mul_assoc _ _ _
theorem actId : (1 : QMat ι ι).colMap = LinearMap.id :=
  LinearMap.ext fun _ => QMat.one_mul _
theorem gdetMul (A B : QMat ι ι) : (A*B).gdet = A.gdet * B.gdet := by
  unfold QMat.gdet
  rw [actMul,LinearMap.det_comp,abs_mul,Real.sqrt_mul (abs_nonneg _),Real.sqrt_mul (Real.sqrt_nonneg _)]
theorem rotate (X : QMat ι κ) (Y : QMat κ ι) :
    (1 + X*Y : QMat ι ι).gdet = (1 + Y*X : QMat κ κ).gdet := by
  let b := Module.finBasis ℝ (QMat ι Unit)
  let c := Module.finBasis ℝ (QMat κ Unit)
  have e₁ : (1 + X*Y : QMat ι ι).colMap = LinearMap.id + X.colMap.comp Y.colMap := by
    rw [←actMul,←actId];exact map_add QMat.mulLinear _ _
  have e₂ : (1 + Y*X : QMat κ κ).colMap = LinearMap.id + Y.colMap.comp X.colMap := by
    rw [←actMul,←actId];exact map_add QMat.mulLinear _ _
  unfold QMat.gdet
  rw [e₁,e₂,←LinearMap.det_toMatrix b,←LinearMap.det_toMatrix c,map_add,map_add,
    LinearMap.toMatrix_id,LinearMap.toMatrix_id,LinearMap.toMatrix_comp _ c,
    LinearMap.toMatrix_comp c b c,Matrix.det_one_add_mul_comm]
theorem singletonDim : Module.finrank ℝ (QMat Unit Unit) = 4 := by
  let F : QMat Unit Unit →ₗ[ℝ] ℍ :=
    ⟨⟨fun A => A () (),fun _ _ => rfl⟩,fun _ _=> rfl⟩
  have h : Function.Bijective F := by
    constructor
    · intro A B e
      exact QMat.ext fun | (),() => e
    · intro x
      refine ⟨QMat.single () () x,?_⟩
      change QMat.single () () x () () = _
      simp [QMat.single_apply]
  exact (LinearEquiv.ofBijective F h).finrank_eq.trans Quaternion.finrank_eq_four
theorem gdetUnit (t : ℝ) : (t • (1 : QMat Unit Unit)).gdet = |t| := by
  have h : (t • (1 : QMat Unit Unit)).colMap = t • LinearMap.id := by
    rw [←actId];exact map_smul QMat.mulLinear _ _
  unfold QMat.gdet
  rw [h,LinearMap.det_smul,singletonDim,LinearMap.det_id,mul_one,show t^4=(t^2)^2 by ring]
  simp [Real.sqrt_sq_eq_abs]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι]
variable {A X : QMat ι ι} {u : QMat Unit ι} {t : ℝ}

theorem detRankOne (e : A * X = 1) (s : u * X * u.adj = t • (1:QMat Unit Unit))
    (z : ℝ) :
    (A + z • (u.adj * u)).gdet = A.gdet * |1+z*t| := by
  have h : A + z • (u.adj * u) = A * (1 + (z • (X * u.adj)) * u) := by
    rw [QMat.mul_add, QMat.mul_one, ← QMat.mul_assoc A, QMat.mul_smul, ← QMat.mul_assoc,
        e, QMat.one_mul, QMat.smul_mul]
  rw [h,gdetMul,rotate,QMat.mul_smul,← QMat.mul_assoc,s,smul_smul,
    show (1 : QMat Unit Unit) + (z*t) • (1:QMat Unit Unit) = (1+z*t) • (1:QMat Unit Unit) by
      rw [add_smul,one_smul],gdetUnit]
theorem coefficient_nonneg (e : A * X = 1) (s : u * X * u.adj = t • (1:QMat Unit Unit))
    (hp : ∀ z : ℝ, 0 ≤ z → 0 < (A + z • (u.adj * u)).gdet) : 0 ≤ t := by
  by_contra! ht
  have h := hp (-t⁻¹) (neg_nonneg.mpr (inv_nonpos.mpr ht.le))
  rw [detRankOne e s, neg_mul,inv_mul_cancel₀ ht.ne,add_neg_cancel,abs_zero,mul_zero] at h
  exact lt_irrefl _ h
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {ι : Type} [Finite ι] {A : QMat ι ι}

theorem unitOfRegular (h : ∀ x : QMat ι Unit, A*x=0 → x=0) : IsUnit A := by
  classical
  let f : QMat ι ι →ₗ[ℝ] QMat ι ι := QMat.mulLinear A
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro B e
    change A * B = 0 at e
    apply QMat.ext
    intro i j
    let _ := Fintype.ofFinite ι
    have hx := h (B * QMat.single j () 1) (by rw [←QMat.mul_assoc,e,QMat.zero_mul])
    have w := congrArg (fun v : QMat ι Unit => v i ()) hx
    simpa [QMat.mul_apply_fintype, QMat.single_apply] using w
  obtain ⟨X,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) 1
  change A * X = 1 at hx
  have h' : X*A = 1 := by
    apply inj
    change A*(X*A)=A*1
    rw [←QMat.mul_assoc,hx,QMat.one_mul,QMat.mul_one]
  exact ⟨⟨A,X,hx,h'⟩,rfl⟩

theorem unitDetPos (hu : IsUnit A) : 0 < A.gdet := by
  have e : (1 : QMat ι ι).gdet = 1 := by simp [QMat.gdet,actId]
  rw [←Ring.mul_inverse_cancel A hu,gdetMul] at e
  exact lt_of_le_of_ne (QMat.gdet_nonneg _) (fun h => by rw [←h,zero_mul] at e;exact zero_ne_one e)

theorem scalarHerm (a : QMat Unit Unit) (ha : a.adj = a) : a = a.tr • (1:QMat Unit Unit) := by
  have e := QMat.self_add_adj_unit a
  rw [ha, ←two_smul ℝ, mul_smul] at e
  exact (smul_right_injective (QMat Unit Unit) (two_ne_zero : (2:ℝ) ≠ 0)) e
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {ι : Type}

theorem extendInj {s : Finset ℕ} {x : QMat s Unit} (hn : x ≠ 0) :
    (QMat.select (Subtype.val : s → ℕ)).adj * x ≠ 0 := by
  intro e
  apply hn
  apply QMat.ext
  intro i j
  have w := congrArg (fun v : QMat ℕ Unit => v i.val j) e
  simpa [QMat.mul_apply_fintype,QMat.select_apply,←Subtype.ext_iff,apply_ite (star : ℍ → ℍ),ite_mul] using w

theorem markedPD {v : HMat ℕ} {S s : Finset ℕ} (hv : v.PosDefOn S) (hs : s ⊆ S) :
    (v.restr s).PosDef := by
  have hp : (QMat.select (Subtype.val : s → ℕ)).Cols s := by
    intro i j h
    by_cases e : i.val = j
    · exact e ▸ i.property
    exact (h (by simp [QMat.select_apply,e])).elim
  intro x hn
  have h := hv ((hp.adj.mul x).mono hs) (extendInj hn)
  simp only [HMat.quad,HMat.restr,HMat.mat_select,QMat.adj_mul,QMat.adj_adj,QMat.mul_assoc] at h ⊢
  exact h

theorem pdUnit [Finite ι] {A : HMat ι} (hp : A.PosDef) : IsUnit A.mat := by
  apply unitOfRegular
  intro x e
  by_contra hn
  have ht := hp hn
  simp only [HMat.quad,QMat.mul_assoc,e,QMat.mul_zero,QMat.tr_zero,lt_self_iff_false] at ht

theorem sqRowNonneg (u : QMat Unit ι) : 0 ≤ u.sq := by
  apply HMat.nonneg_iff.mpr
  intro x
  have eq : u.sq.quad x = ((u*x).adj * (u*x)).tr := by
    simp [HMat.quad,QMat.sq,QMat.mul_assoc]
  rw [eq]
  generalize u*x = y
  simp [QMat.tr_fintype,QMat.mul_apply_fintype]
  nlinarith [sq_nonneg (y () ()).re,sq_nonneg (y () ()).imI,sq_nonneg (y () ()).imJ,sq_nonneg (y () ()).imK]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι]
variable {A X : QMat ι ι} {u : QMat Unit ι} {t : ℝ}

theorem scaledSolve (e : A * X = 1) (s : u * X * u.adj = t • (1:QMat Unit Unit))
    (B : QMat ι κ) (w : QMat Unit κ) (z : ℝ) (Y : QMat ι ι)
    (hy : Y * (A + z • (u.adj * u)) = 1) :
    (1+z*t) • (Y * (B + z • (u.adj * w))) =
      (1+z*t) • (X * B) + z • ((X * u.adj) * (w - u * (X * B))) := by
  let L := A + z • (u.adj * u)
  have h₁ : L * (X * B) = B + z • (u.adj * (u * (X * B))) := by
    dsimp [L]
    rw [QMat.add_mul,
      ← QMat.mul_assoc A,e,QMat.one_mul,QMat.smul_mul,QMat.mul_assoc u.adj]
  have h₂ : L * (X * u.adj) = (1+z*t) • u.adj := by
    dsimp [L]
    rw [QMat.add_mul,← QMat.mul_assoc A,e,QMat.one_mul,QMat.smul_mul,QMat.mul_assoc u.adj,
       ← QMat.mul_assoc u,s,QMat.mul_smul,QMat.mul_one,add_smul,one_smul,smul_smul]
  let R := (1+z*t) • (X * B) + z • ((X * u.adj) * (w - u * (X * B)))
  have h₃ : L * R = (1+z*t) • (B + z • (u.adj * w)) := by
    unfold R
    rw [QMat.mul_add,QMat.mul_smul,QMat.mul_smul,h₁,← QMat.mul_assoc L,h₂,
        QMat.smul_mul,QMat.mul_sub]
    module
  rw [← QMat.mul_smul,← h₃,← QMat.mul_assoc,show Y * L = 1 from hy,QMat.one_mul]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι]
variable {A X : QMat ι ι} {u : QMat Unit ι} {t : ℝ}

theorem scaledSchur (e : A * X = 1) (s : u * X * u.adj = t • (1:QMat Unit Unit))
    (hx : X.adj = X) (B : QMat ι κ) (C : QMat κ κ) (w : QMat Unit κ) (z : ℝ)
    (Y : QMat ι ι) (hy : Y * (A + z • (u.adj * u)) = 1) :
    (1+z*t) • ((C + z • (w.adj*w)) -
      (B+z • (u.adj*w)).adj * (Y * (B+z • (u.adj*w)))) =
      (1+z*t) • (C - B.adj * (X*B)) +
      z • ((w-u*(X*B)).adj * (w-u*(X*B))) := by
  let R := w-u*(X*B)
  have h₁ : (w.adj*u) * (X*u.adj*R) = t • (w.adj*R) := by
    rw [QMat.mul_assoc w.adj, ← QMat.mul_assoc u, ← QMat.mul_assoc u,s,QMat.smul_mul,
      QMat.one_mul,QMat.mul_smul]
  have h₂ : (u*(X*B)).adj = B.adj * (X*u.adj) := by
    rw [QMat.adj_mul,QMat.adj_mul,hx,QMat.mul_assoc]
  rw [smul_sub,←QMat.mul_smul (B+z • (u.adj*w)).adj,scaledSolve e s B w z Y hy,QMat.adj_add,QMat.adj_smul,
      QMat.adj_mul,QMat.adj_adj,QMat.add_mul,QMat.smul_mul,QMat.mul_add,QMat.mul_add]
  simp only [QMat.mul_smul]
  rw [h₁,QMat.adj_sub,h₂,QMat.sub_mul]
  dsimp only [R]
  simp only [QMat.mul_sub,QMat.mul_assoc]
  module
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {ι κ : Type} [Finite ι]
variable {A X : QMat ι ι} {u : QMat Unit ι} {t : ℝ}

omit [Finite ι] in
theorem pdStep {M : HMat ι} (h : M.PosDef) (v : QMat Unit ι) {z : ℝ} (hz : 0 ≤ z) :
    (M + z • v.sq).PosDef := by
  intro x hx
  rw [HMat.add_quad,HMat.smul_quad]
  exact add_pos_of_pos_of_nonneg (h hx) (mul_nonneg hz (HMat.quad_nonneg (sqRowNonneg v) _))

theorem schurLine {M : HMat ι} (h : M.PosDef) (B : QMat ι κ) (C : HMat κ)
    (v : QMat Unit ι) (w : QMat Unit κ) {z : ℝ} (hz : 0 ≤ z) :
    (M + z • v.sq).det • (hmatSchur (M + z • v.sq) (B + z • (v.adj*w)) (C + z • w.sq)).mat =
     M.det • ((hmatSchur M B C).mat + z • (w - v*((hmatInv M).mat*B)).sq.mat) +
       (M.det * (z * (v * (hmatInv M).mat * v.adj).tr)) • (hmatSchur M B C).mat := by
  let X := (hmatInv M).mat
  let Y := (hmatInv (M+z • v.sq)).mat
  let a := (v*X*v.adj).tr
  have hx : X.adj = X := HMat.mat_adj _
  have s : v*X*v.adj = a • (1:QMat Unit Unit) :=
    scalarHerm _ (by rw [QMat.adj_mul,QMat.adj_mul,hx,QMat.adj_adj,←QMat.mul_assoc])
  have e : M.mat * X = 1 := Ring.mul_inverse_cancel _ (pdUnit h)
  have hy : Y * (M.mat + z • (v.adj*v)) = 1 :=
    Ring.inverse_mul_cancel _ (pdUnit (pdStep h v hz))
  have hn : 0 ≤ a := coefficient_nonneg e s (fun k hk => unitDetPos (pdUnit (pdStep h v hk)))
  have eq : (M+z • v.sq).det = M.det * (1+z*a) := by
    unfold HMat.det
    rw [HMat.mat_add,HMat.mat_smul,HMat.mat_sq,detRankOne e s,abs_of_nonneg (by positivity)]
  rw [eq,mul_smul]
  simp only [hmatSchur,HMat.mat_sub,HMat.mat_add,HMat.mat_smul,HMat.mat_sq,HMat.mat_pull]
  rw [QMat.mul_assoc (B+z • (v.adj*w)).adj,scaledSchur e s hx B C.mat w z Y hy]
  simp only [QMat.mul_assoc B.adj,a,X]
  module
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame

theorem lineElim {s : Finset ℕ} {C : HMat ℕ} (hp : C.PosDefOn s) (w : QMat Unit ℕ) :
    ∃ D : QMat ℕ ℕ, ∀ z : ℝ, 0 ≤ z →
      ((C + z • w.sq).restr s).det • (hmatElimOn (C + z • w.sq) s).mat =
        (C.restr s).det • (hmatElimOn C s).mat + z • D := by
  let P := QMat.select (Subtype.val : s → ℕ)
  let v := w*P.adj
  let M := C.restr s
  let B := P*C.mat
  let X := (hmatInv M).mat
  have h : M.PosDef := markedPD hp (Finset.Subset.refl _)
  let R := (w-v*(X*B)).sq.mat
  let E := (hmatSchur M B C).mat
  refine ⟨M.det • R + (M.det * (v * X * v.adj).tr) • E,?_⟩
  intro z hz
  have eq : (C + z • w.sq).restr s = M + z • v.sq := by
    apply HMat.ext
    simp only [HMat.restr,HMat.mat_select,HMat.mat_add,HMat.mat_smul,HMat.mat_sq,
      QMat.mul_add,QMat.add_mul,QMat.smul_mul,QMat.mul_smul,QMat.adj_mul,QMat.adj_adj,
      QMat.mul_assoc,M,v,P]
  have eb : P * (C + z • w.sq).mat = B + z • (v.adj*w) := by
    simp only [HMat.mat_add,HMat.mat_smul,HMat.mat_sq,QMat.mul_add,QMat.mul_smul,
      QMat.adj_mul,QMat.adj_adj,QMat.mul_assoc,B,v]
  unfold hmatElimOn
  rw [eq,eb,schurLine h B C v w hz]
  dsimp only [R,X,E,M,B,P]
  module
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ}
theorem weightedLine (b : Frame a) {C : HMat ℕ} (hp : C.PosDefOn b.mark) (w : QMat Unit ℕ) :
    ∃ k : ℝ, ∀ z : ℝ, 0 ≤ z →
      ((C + z • w.sq).restr b.mark).det * frameEnergy b (C + z • w.sq) =
        (C.restr b.mark).det * frameEnergy b C + z * k := by
  obtain ⟨D,h⟩ := lineElim hp w
  refine ⟨(D*(frameGram b).mat).tr,?_⟩
  intro z hz
  have e := congrArg (fun V : QMat ℕ ℕ => (V*(frameGram b).mat).tr) (h z hz)
  simpa only [QMat.add_mul,QMat.smul_mul,QMat.tr_add,QMat.tr_smul,frameEnergy,hmatInner] using e

theorem mixedMid (b : Frame a) : MixedMid b := by
  intro u d hu _ hd
  obtain ⟨c,w,q,_,hq,rfl⟩ := hd
  obtain ⟨k,h⟩ := weightedLine b hu.pd w
  have h₁ := h (q:ℝ) (by positivity)
  have h₂ := h ((q:ℝ)+q) (by positivity)
  rw [add_smul,←add_assoc] at h₂
  linarith only [h₁,h₂]

theorem serviceOfApprox (ps : PenSteps)
    (approx : ∀ {a : ℕ} (b : Frame a) (v : HMat ℕ), b.OK v → Approximable b v) :
    Mix.EnergyService := energyOfTwo ps approx mixedMid
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open Conjectures.Bsd.SeedC04
open scoped Quaternion
namespace ExactFrame

theorem retractField (S : QField) :
    ∃ f : ℍ →+ ℍ, (∀ x, f x ∈ S) ∧ (∀ x ∈ S, f x = x) ∧
      (∀ x ∈ S, ∀ y, f (x*y) = x * f y) := by
  let K := S.toSubfield
  let i := LinearMap.toSpanSingleton (↥K) ℍ (1 : ℍ)
  have ieq (a : ↥K) : i a = (a:ℍ) := by
    change (a:ℍ) * 1 = _
    exact mul_one _
  have hi : Function.Injective i := fun x y e => Subtype.ext (by rwa [ieq,ieq] at e)
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  let g := i.comp p
  refine ⟨g.toAddMonoidHom,?_,?_,?_⟩
  · intro x
    change i (p x) ∈ S
    rw [ieq];exact (p x).property
  · intro x hx
    let a : ↥K := ⟨x,hx⟩
    change i (p x) = x
    have he : i a = x := ieq _
    have : p x = a := by rw [←he];exact LinearMap.congr_fun hp a
    rw [this,he]
  · intro x hx y
    exact map_smul g (⟨x,hx⟩ : ↥K) y
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame

theorem inverseGraded {ι : Type} [Finite ι] {c : ι → Color} {A X : QMat ι ι}
    (ha : A.Graded Color.coeff c c) (h₁ : A*X=1) (h₂ : X*A=1) :
    X.Graded Color.coeff c c := by
  classical
  let _ := Fintype.ofFinite ι
  choose f mem fix prod using fun i : Color => retractField (Color.coeff i)
  let g (i j : ι) : ℍ →+ ℍ := if c i = c j then f (c i) else 0
  let Y : QMat ι ι := QMat.ofMatrix (Matrix.of fun i j => g i j (X i j))
  have e : A * Y = 1 := by
    apply QMat.ext
    intro i j
    have he : (A*Y) i j = g i j ((A*X) i j) := by
      rw [QMat.mul_apply_fintype,QMat.mul_apply_fintype,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change A i k * g k j (X k j) = g i j (A i k * X k j)
      by_cases h : A i k = 0
      · simp [h]
      simp only [g,←ha.color h]
      split
      · exact (prod _ _ (ha.mem i k) _).symm
      · simp
    rw [he,h₁,QMat.one_apply]
    split
    · rename_i heq
      subst j
      simpa only [g,ite_eq_left rfl] using fix (c i) _ (one_mem _)
    · exact map_zero _
  have eq : Y=X := by
    calc
      Y = (X*A)*Y := by rw [h₂,QMat.one_mul]
      _ = X := by rw [QMat.mul_assoc,e,QMat.mul_one]
  rw [←eq]
  constructor
  · intro i j hn
    by_contra hne
    exact hn (by simp [Y,QMat.ofMatrix_apply,g,hne])
  · intro i j
    change g i j (X i j) ∈ _
    unfold g
    split
    · exact mem _ _
    · exact zero_mem _
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {ι κ γ : Type} {c : ι → Color} {d : κ → Color} {e : γ → Color}
    {A : QMat ι κ} {B : QMat κ γ}
theorem gradeAdj (h : A.Graded Color.coeff c d) : A.adj.Graded Color.coeff d c := by
  constructor
  · intro i j hij
    exact (h.color (i:=j) (j:=i) (fun eq => hij (by simp [eq]))).symm
  · intro i j
    rw [QMat.adj_apply]
    by_cases h' : A j i = 0
    · rw [h',star_zero];exact zero_mem _
    rw [← h.color h']
    exact star_mem (h.mem _ _)
theorem gradeProd (ha : A.Graded Color.coeff c d) (hb : B.Graded Color.coeff d e) :
    (A*B : QMat ι γ).Graded Color.coeff c e := by
  obtain ⟨s,h⟩ := B.exists_rows
  constructor
  · intro i j he
    by_contra hn
    apply he
    rw [QMat.mul_apply_of_rows A h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases ht : A i k = 0
    · rw [ht,zero_mul]
    rw [hb.eq_zero (fun h' => hn ((ha.color ht).trans h')),mul_zero]
  · intro i j
    rw [QMat.mul_apply_of_rows A h]
    refine sum_mem fun k _ => ?_
    by_cases ht : A i k = 0
    · rw [ht,zero_mul];exact zero_mem _
    exact mul_mem (ha.mem _ _) (by rw [ha.color ht];exact hb.mem _ _)
theorem gradeSel (S : Finset ℕ) :
    (QMat.select (Subtype.val : S → ℕ)).Graded Color.coeff (fun i => color i.val) color := by
  constructor
  · intro i j he
    have h : i.val = j := by by_contra hn;exact he (by simp [QMat.select_apply,hn])
    rw [h]
  · intro i j
    rw [QMat.select_apply]
    split
    · exact one_mem _
    · exact zero_mem _
theorem lossAllowed {V : HMat ℕ} {S : Finset ℕ} (h : V.Allowed) (hp : V.PosDefOn S) :
    ((hmatInv (V.restr S)).pull (QMat.select (Subtype.val : S → ℕ)*V.mat)).Allowed := by
  have d := gradeProd (gradeSel S) h.mat
  have g := gradeProd d (gradeAdj (gradeSel S))
  have p := pdUnit (markedPD hp (Finset.Subset.refl _))
  have gi := inverseGraded g (Ring.mul_inverse_cancel _ p) (Ring.inverse_mul_cancel _ p)
  exact gradeProd (gradeProd (gradeAdj d) gi) d
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

noncomputable abbrev proj (S : Finset ℕ) := QMat.select (Subtype.val : S → ℕ)
noncomputable abbrev lossPart (V : HMat ℕ) (S : Finset ℕ) :=
  (hmatInv (V.restr S)).pull (proj S * V.mat)

theorem invPSD {ι : Type} [Finite ι] {A : HMat ι} (hp : A.PosDef) : 0 ≤ hmatInv A := by
  apply HMat.nonneg_iff.mpr
  intro x
  have h := HMat.quad_nonneg hp.nonneg ((hmatInv A).mat*x)
  have e : A.mat * (hmatInv A).mat = 1 := Ring.mul_inverse_cancel _ (pdUnit hp)
  rw [HMat.quad,QMat.adj_mul,HMat.mat_adj,QMat.mul_assoc _ A.mat,←QMat.mul_assoc A.mat,
    e,QMat.one_mul] at h
  exact h
theorem lossPSD (hp : V.PosDefOn S) : 0 ≤ lossPart V S := by
  apply HMat.nonneg_iff.mpr
  intro x
  have h := HMat.quad_nonneg (invPSD (markedPD hp (Finset.Subset.refl _))) ((proj S*V.mat)*x)
  simpa only [HMat.quad,lossPart,HMat.mat_pull,QMat.adj_mul,QMat.mul_assoc] using h

theorem projectLoss (hp : V.PosDefOn S) :
    proj S * (lossPart V S).mat = proj S * V.mat := by
  have e : (proj S * V.mat * (proj S).adj) * (hmatInv (V.restr S)).mat = 1 :=
    Ring.mul_inverse_cancel _ (pdUnit (markedPD hp (Finset.Subset.refl _)))
  rw [lossPart,HMat.mat_pull,QMat.adj_mul,HMat.mat_adj,←QMat.mul_assoc,
      ←QMat.mul_assoc (proj S),←QMat.mul_assoc (proj S) V.mat,e,QMat.one_mul]

theorem projRow {ι : Type} (A : QMat ℕ ι) (i : S) (j : ι) :
    (proj S*A) i j = A i.val j := by
  have hc : (proj S).Cols S := by
    intro k l h
    by_cases e : k.val = l
    · exact e ▸ k.property
    exact (h (by simp [proj,QMat.select_apply,e])).elim
  rw [QMat.mul_apply_of_cols hc]
  simp [proj,QMat.select_apply,ite_mul,i.property]

theorem lossRow (hp : V.PosDefOn S) {i : ℕ} (hi : i ∈ S) (j : ℕ) : lossPart V S i j = V i j := by
  have e := congrArg (fun M : QMat S ℕ => M ⟨i,hi⟩ j) (projectLoss hp)
  simpa only [projRow] using e
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem scaleWidth (h : V.Width S) (r : ℚ) : (r • V).Width S := by
  constructor
  · constructor
    · intro i j ne
      apply h.allowed.mat.color (i:=i) (j:=j)
      intro e
      exact ne (by rw [HMat.mat_rat_smul,QMat.rat_smul_apply,e,smul_zero])
    · intro i j
      rw [HMat.mat_rat_smul,QMat.rat_smul_apply,Rat.smul_def,Rat.cast_def]
      exact mul_mem (div_mem (intCast_mem _ _) (natCast_mem _ _)) (h.allowed.mat.mem _ _)
  · rw [PenRoute.qcast]
    unfold HMat.On
    rw [HMat.mat_smul]
    refine ⟨h.on.1.smul _,?_⟩
    intro i j ne
    apply h.on.2 (i:=i) (j:=j)
    intro e
    exact ne (by rw [QMat.smul_apply,e,smul_zero])

theorem lossWidth (h : b.OK V) : (lossPart V b.mark).Width b.axes := by
  refine ⟨lossAllowed h.allowed h.pd,?_⟩
  unfold HMat.On lossPart
  rw [HMat.mat_pull]
  have e := h.on.2.mul (proj b.mark)
  exact ⟨(e.adj.mul _).mul _,e.mul _⟩
theorem residualWidth (h : b.OK V) : (hmatElimOn V b.mark).Width b.aux := by
  have e : (V - lossPart V b.mark).Width b.axes := by
    rw [sub_eq_add_neg]
    exact widthSum h.width (widthNeg (lossWidth h))
  have r : (V - lossPart V b.mark).mat.Rows b.aux := by
    intro i j ne
    rcases Finset.mem_union.mp (e.on.1 ne) with hi|hi
    · exact (ne (by rw [HMat.mat_sub,QMat.sub_apply,lossRow h.pd hi,sub_self])).elim
    · exact hi
  refine ⟨e.allowed, r,?_⟩
  have k := r.adj
  rw [HMat.mat_adj] at k
  exact k
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem diagLeft {ι : Type} (S : Finset ℕ) (A : QMat ℕ ι) (i : ℕ) (j : ι) :
    ((HMat.diagId S).mat * A) i j = if i ∈ S then A i j else 0 := by
  rw [QMat.mul_apply_of_cols (PenRoute.onDiag S).2]
  by_cases hi : i ∈ S <;> simp [QMat.diagId_apply,ite_mul,hi]

theorem diagRight {ι : Type} (S : Finset ℕ) (A : QMat ι ℕ) (i : ι) (j : ℕ) :
    (A * (HMat.diagId S).mat) i j = if j ∈ S then A i j else 0 := by
  rw [QMat.mul_apply_of_rows A (PenRoute.onDiag S).1]
  simp only [HMat.mat_diagId,QMat.diagId_apply]
  by_cases hj : j ∈ S
  · rw [Finset.sum_eq_single_of_mem j hj]
    · simp [hj]
    · intro k _ hne
      simp [hne]
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun k hk => by simp [show k ≠ j from fun e => hj (e ▸ hk)]

theorem pullClip (S : Finset ℕ) (V : HMat ℕ) :
    V.pull (HMat.diagId S).mat = clip V S := by
  apply HMat.ext_apply
  intro i j
  rw [HMat.mat_pull,HMat.mat_adj,diagRight,diagLeft,clipApply]
  split_ifs <;> simp_all
theorem pullNonneg {ι κ : Type} {A : HMat ι} (h : 0 ≤ A) (X : QMat ι κ) :
    0 ≤ A.pull X := by
  apply HMat.nonneg_iff.mpr
  intro y
  simpa only [HMat.quad,HMat.mat_pull,QMat.adj_mul,QMat.mul_assoc] using HMat.quad_nonneg h (X*y)
theorem diagCover (hv : b.Valid) (h : V.On b.axes) :
    ((HMat.diagId b.mark).mat + (HMat.diagId b.aux).mat)*V.mat = V.mat := by
  rw [QMat.add_mul]
  apply QMat.ext
  intro i j
  rw [QMat.add_apply,diagLeft,diagLeft]
  by_cases hi : i ∈ b.mark
  · simp [hi,Finset.disjoint_left.mp hv.disj hi]
  by_cases he : i ∈ b.aux
  · simp [he,hi]
  have z := h.1.eq_zero (show i ∉ b.axes from by simp [Frame.axes,hi,he]) j
  simp [z]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem pullSquare (hv : b.Valid) (h : L.On b.axes) (r : ℝ) :
    L.pull ((HMat.diagId b.mark).mat + (1+r) • (HMat.diagId b.aux).mat) +
      r • clip L b.mark = (1+r) • (L + r • clip L b.aux) := by
  let P := (HMat.diagId b.mark).mat
  let Q := (HMat.diagId b.aux).mat
  have d : (P+Q)*L.mat = L.mat := diagCover hv h
  have e := congrArg QMat.adj d
  have pp : P.adj = P := HMat.mat_adj _
  have qq : Q.adj = Q := HMat.mat_adj _
  rw [QMat.adj_mul,QMat.adj_add,pp,qq,HMat.mat_adj] at e
  have hh : ((P+Q)*L.mat)*(P+Q)=L.mat := by rw [d,e]
  rw [←pullClip,←pullClip]
  apply HMat.ext
  simp only [HMat.mat_add,HMat.mat_smul,HMat.mat_pull,QMat.adj_add,QMat.adj_smul,HMat.mat_adj]
  have id : (P+(1+r) • Q)*L.mat*(P+(1+r) • Q) + r • (P*L.mat*P) =
      (1+r) • ((P+Q)*L.mat*(P+Q) + r • (Q*L.mat*Q)) := by
    simp only [QMat.add_mul,QMat.mul_add,QMat.smul_mul,QMat.mul_smul]
    module
  rw [hh] at id
  exact id

theorem lossOrder (hv : b.Valid) (h : L.On b.axes) (hl : 0 ≤ L) {r : ℝ} (hr : 0 < r) :
    (r/(1+r)) • clip L b.mark ≤ L + r • clip L b.aux := by
  have e := le_add_of_nonneg_left (a:=r • clip L b.mark)
    (pullNonneg hl ((HMat.diagId b.mark).mat + (1+r) • (HMat.diagId b.aux).mat))
  rw [pullSquare hv h] at e
  intro x
  have t := HMat.quad_le e x
  rw [HMat.smul_quad,HMat.smul_quad] at t
  change ((r/(1+r)) • clip L b.mark).quad x ≤ _
  rw [HMat.smul_quad,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < (1+r))).mpr (by linarith only [t])
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem quadPull {ι κ : Type} (A : HMat ι) (M : QMat ι κ) (x : QCol κ) :
    (A.pull M).quad x = A.quad (M*x) := by
  simp only [HMat.quad,HMat.mat_pull,QMat.adj_mul,QMat.mul_assoc]
theorem quadInvBound {ι : Type} [Finite ι] (A : HMat ι) (hp : A.PosDef)
    (x : QCol ι) (r : ℝ) :
    0 ≤ r^2 * A.quad x - 2*r*(x.adj*x).tr + (hmatInv A).quad x := by
  let X := (hmatInv A).mat
  have e : A.mat * X = 1 := Ring.mul_inverse_cancel _ (pdUnit hp)
  have e' : X * A.mat = 1 := Ring.inverse_mul_cancel _ (pdUnit hp)
  have hx : X.adj = X := HMat.mat_adj _
  have he : (x.adj*X)*(A.mat*x) = x.adj*x := by
    rw [QMat.mul_assoc,←QMat.mul_assoc X,e',QMat.one_mul]
  have h := HMat.quad_nonneg hp.nonneg (r • x - X*x)
  rw [HMat.quad,QMat.mul_assoc _ A.mat,QMat.adj_sub,QMat.adj_mul,QMat.adj_smul,hx,
      QMat.mul_sub A.mat,QMat.mul_smul,←QMat.mul_assoc A.mat,e,QMat.one_mul,
      QMat.sub_mul,QMat.mul_sub,QMat.mul_sub,QMat.smul_mul,QMat.smul_mul,
      QMat.mul_smul,QMat.mul_smul,he] at h
  simp only [QMat.tr_sub,QMat.tr_smul,←QMat.mul_assoc] at h
  unfold HMat.quad
  dsimp only [X] at h
  linarith only [h]
theorem projDiag (S : Finset ℕ) :
    (proj S).adj * proj S = (HMat.diagId S).mat := by
  apply QMat.ext
  intro i j
  rw [QMat.mul_apply_fintype,HMat.mat_diagId,QMat.diagId_apply]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single_of_mem (⟨i,hi⟩ : S) (Finset.mem_univ _)]
    · simp [proj,QMat.select_apply,hi]
    · intro k _ h
      have hn : k.val ≠ i := fun he => h (Subtype.ext he)
      simp [proj,QMat.select_apply,hn]
  · rw [ite_eq_right (fun h => hi h.1)]
    exact Finset.sum_eq_zero fun k _ => by
      have hn : k.val ≠ i := fun he => hi (he ▸ k.property)
      simp [proj,QMat.select_apply,hn]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem diagActs {x : QCol ℕ} (h : x.Rows S) : (HMat.diagId S).mat * x = x := by
  apply QMat.ext
  intro i j
  rw [diagLeft]
  split
  · rfl
  · rename_i hn; exact (h.eq_zero hn j).symm

theorem restrictQuad {x : QCol ℕ} (h : x.Rows S) :
    (V.restr S).quad (proj S*x) = V.quad x := by
  have e : (proj S).adj * (proj S * x) = x := by
    rw [←QMat.mul_assoc,projDiag,diagActs h]
  have e' : V.restr S = V.pull (proj S).adj := by
    apply HMat.ext
    rw [HMat.mat_pull,QMat.adj_adj]
    rfl
  rw [e',quadPull,e]
theorem normProj {x : QCol ℕ} (h : x.Rows S) {T : Finset ℕ} (ht : S ⊆ T) :
    ((proj S*x).adj*(proj S*x)).tr = (HMat.diagId T).quad x := by
  rw [HMat.quad,QMat.adj_mul,QMat.mul_assoc,←QMat.mul_assoc (proj S).adj,projDiag,diagActs h,
    QMat.mul_assoc,diagActs (h.mono ht)]

theorem padOK (ps : PenSteps) (h : b.OK V) :
    ∃ q : ℚ, 0 < q ∧ b.OK (V - q • HMat.diagId b.axes) := by
  let P := proj b.mark
  let A := V.restr b.mark
  have hd : ((hmatInv A).pull P).On b.axes := by
    rw [HMat.On,HMat.mat_pull]
    exact ⟨((picker b).adj.mul _).mul _,(picker b).mul _⟩
  obtain ⟨r,hr,e⟩ := ps.bound hd
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  let q : ℚ := 1/(2*r)
  refine ⟨q,by unfold q; positivity,h.valid,?_,?_⟩
  · rw [sub_eq_add_neg]
    exact widthSum h.width (widthNeg (diagWidth _ _))
  intro x hx hn
  have a := HMat.quad_le e x
  rw [quadPull,PenRoute.qcast,HMat.smul_quad] at a
  have z := quadInvBound A (markedPD h.pd (Finset.Subset.refl _)) (proj b.mark*x) r
  unfold A at z
  rw [restrictQuad hx,normProj hx b.mark_sub] at z
  have lower : (HMat.diagId b.axes).quad x ≤ r * V.quad x := by
    apply le_of_mul_le_mul_left _ hr'
    dsimp only [A,P] at a
    linarith only [a,z]
  rw [HMat.sub_quad,PenRoute.qcast,HMat.smul_quad]
  have eq : (q:ℝ) = 1/(2*(r:ℝ)) := by unfold q;push_cast;rfl
  rw [eq,sub_pos,div_mul_eq_mul_div,one_mul]
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*r)).mpr
  linarith only [lower,mul_pos hr' (h.pd hx hn)]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem reduceOrder {X Y Q Z : HMat ℕ} (e : Z = V-X) (h : Q ≤ X+Y) :
    Q + (Z-Y) ≤ V := by
  rw [e]
  exact le_trans (add_le_add_left h _) (le_of_eq (by abel))

theorem lowerSplit (h : b.OK V) {t : ℝ} (ht : t < frameEnergy b V) :
    ∃ Q Z : HMat ℕ, Q.Width b.mark ∧ Q.PosDefOn b.mark ∧ Z.Width b.aux ∧
      Q+Z ≤ V ∧ t ≤ hmatInner Z (frameGram b) := by
  let L := lossPart V b.mark
  let G := clip L b.aux
  let E := hmatElimOn V b.mark
  let c := hmatInner G (frameGram b)
  obtain ⟨r,hr,hs⟩ := exists_rat_btwn (show (0:ℝ) < (frameEnergy b V-t)/(|c|+1) from
    div_pos (sub_pos.mpr ht) (by positivity))
  have rpos : (0:ℚ)<r := by exact_mod_cast hr
  let δ : ℚ := r/(1+r)
  have dpos : (0:ℝ)<δ := by exact_mod_cast (show (0:ℚ)<δ by unfold δ;positivity)
  let Q := δ • clip V b.mark
  let Z := E-r • G
  refine ⟨Q,Z,scaleWidth (clipWidth h.allowed _) _,?_,?_,?_,?_⟩
  · intro x hx hn
    unfold Q
    rw [PenRoute.qcast,HMat.smul_quad]
    exact mul_pos dpos (clipPd h.pd hx hn)
  · unfold Z
    rw [sub_eq_add_neg]
    exact widthSum (residualWidth h)
      (widthNeg (scaleWidth (clipWidth (lossWidth h).allowed _) _))
  · have eq : clip L b.mark = clip V b.mark := by
      apply HMat.ext_apply
      intro i j
      rw [clipApply,clipApply]
      split
      · rename_i hm; exact lossRow h.pd hm.1 _
      · rfl
    have hq : Q ≤ L + r • G := by
      unfold Q G
      rw [←eq,PenRoute.qcast,PenRoute.qcast,show (δ:ℝ)=r/(1+(r:ℝ)) from by unfold δ;push_cast;rfl]
      exact lossOrder h.valid (lossWidth h).on (lossPSD h.pd) hr
    have ee : E = V - L := rfl
    exact reduceOrder ee hq
  · have le : (r:ℝ)*c < frameEnergy b V - t :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) hr.le)
        ((lt_div_iff₀ (by positivity : (0:ℝ)< |c|+1)).mp hs)
    unfold Z hmatInner
    rw [PenRoute.qcast,HMat.mat_sub,HMat.mat_smul,QMat.sub_mul,QMat.smul_mul,QMat.tr_sub,QMat.tr_smul]
    change t ≤ frameEnergy b V - (r:ℝ)*c
    linarith only [le]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC10C13.Mix
open Conjectures.Bsd.RadcomC14C15A
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {V L : HMat ℕ} {S : Finset ℕ}

theorem approximate (ps : PenSteps) (b : Frame a) (V : HMat ℕ) (h : b.OK V) :
    Approximable b V := by
  intro t ht
  obtain ⟨Q,Z,hQ,hP,hZ,hv,he⟩ := lowerSplit h ht
  let L : Frame a := ⟨b.mark,∅⟩
  let R : Frame a := ⟨∅,b.slots⟩
  have eq : L ⊔ R = b := by apply Frame.ext <;> simp [L,R]
  have hL : L.Valid := h.valid.mono (by rw [←eq];exact le_sup_left)
  have hR : R.Valid := h.valid.mono (by rw [←eq];exact le_sup_right)
  have x : L.axes = b.mark := by simp [Frame.axes,Frame.aux,L]
  have y : R.axes = b.aux := by simp [Frame.axes,Frame.aux,R]
  have apart : L.Apart R := ⟨hL,hR,by rw [x,y];exact h.valid.disj⟩
  have oq : L.OK Q := ⟨hL,by rw [x]; exact hQ,hP⟩
  have oz : R.OK Z := by
    refine ⟨hR,by rw [y];exact hZ,?_⟩
    intro z hz hn
    exact (hn (QMat.ext fun i j => hz.eq_zero (Finset.notMem_empty i) j)).elim
  have ok : b.OK (Q+Z) := by
    refine ⟨h.valid,widthSum (widthMono hQ b.mark_sub) (widthMono hZ b.aux_sub),?_⟩
    intro z hz hn
    have e : Z.mat * z = 0 := off h.valid.disj.symm hZ.on.2 hz
    have ez : Z.quad z = 0 := by rw [HMat.quad,QMat.mul_assoc,e,QMat.mul_zero,QMat.tr_zero]
    rw [HMat.add_quad,ez,add_zero]
    exact hP hz hn
  obtain ⟨q,hq,hpad⟩ := padOK ps ok
  refine ⟨L,R,Q,Z,q,eq,apart,oq,oz,rfl,rfl,ok,hv,hq,hpad,?_⟩
  have hm := (block apart oq oz rfl rfl).2
  rw [eq] at hm
  rw [hm]
  exact he
theorem fullService (ps : PenSteps) : Mix.EnergyService :=
  serviceOfApprox ps (fun b V h => approximate ps b V h)
end ExactFrame
end

theorem Conjectures.Bsd.ClosureMixEnergyService : (∀ [Conjectures.Bsd.RadcomC14C15A.PenSteps], Conjectures.Bsd.RadcomC14C15A.Mix.EnergyService) := by
  intro ps
  exact ExactFrame.fullService ps
