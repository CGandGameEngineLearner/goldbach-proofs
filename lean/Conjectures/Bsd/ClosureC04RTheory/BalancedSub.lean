import Mathlib
import Conjectures.Bsd.ClosureC04RTheory.Compat

import Conjectures.Bsd.ClosureC04RTheory.TestTransport

/- Adapted from openai/math, Copyright OpenAI contributors, Apache-2.0,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/BSD/RADCOM/C04/Exact/Proof/{Balanced,Frame,Degree}.lean,
   C04/Slot/{LawCut,Period,DepthBasic}.lean.
   Changes: construct the quotient using outOf, prove diagram relations
   by cancellation, and use the verified two-sided transport result.
   Period completion uses an explicit half-open interval subdivision. -/
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Sheet.Map.Total RNeutral Conjectures.Bsd.C04RTheoryKB
open MeasureTheory Filter Topology
noncomputable section
open BStage
namespace BSub

section
variable {C : Sheet} [C.Ab] [C.Tensor] {F : C.RF} {U : SlotV → C.Cut}
def Q (F : C.RF) (U : SlotV → C.Cut) : C.RF where
  obj i := (F.obj i).quot (U i)
  arr e := (((F.obj e.tgt).proj (U e.tgt)).comp (F.arr e)).outOf ((F.obj e.src).proj (U e.src))

def π (F : C.RF) (U : SlotV → C.Cut) (i : SlotV) := (F.obj i).proj (U i)

theorem validQ (F : C.RF) (U : SlotV → C.Cut) : (Q F U).Valid := by
  intro e
  exact ⟨Arr.src_outOf ..,Arr.tgt_outOf ..⟩

theorem homQ (h : F.Valid) (c : F.IsCut U) : F.IsHom (Q F U) (π F U) where
  on i := ⟨Ob.src_proj ..,rfl⟩
  comm e := by
    let p := (F.obj e.src).proj (U e.src)
    let q := (F.obj e.tgt).proj (U e.tgt)
    change q.comp (F.arr e) = ((q.comp (F.arr e)).outOf p).comp p
    symm
    apply Conjectures.Bsd.C04RTheoryCompat.outOf_comp (Ob.epi_proj ..)
    · rw [Arr.src_comp,(h e).src,Ob.src_proj]
    · rw [Arr.ker_comp ((h e).tgt.trans (Ob.src_proj ..).symm),Ob.ker_proj (c.le _),Ob.ker_proj (c.le _)]
      intro x hx
      exact (memComap _ _ _).mpr ⟨by rw [(h e).src];exact c.le _ hx,
        c.stable e ((memMap _ _ _).mpr ⟨x,hx,rfl⟩)⟩

theorem validL (h : F.Valid) (U : SlotV → C.Cut) : (F.sub U).Valid := by
  intro e
  rw [Table.arr_sub,Table.obj_sub,Table.obj_sub]
  exact ⟨by rw [Arr.src_subMap,(h e).src],by rw [Arr.tgt_subMap,(h e).tgt]⟩

theorem homL (h : F.Valid) (c : F.IsCut U) : (F.sub U).IsHom F (F.incl U) where
  on i := ⟨rfl,Ob.tgt_incl ..⟩
  comm e := by
    rw [Table.arr_sub,Arr.subMap,Table.incl_apply,Table.incl_apply,(h e).src,(h e).tgt]
    apply Conjectures.Bsd.C04RTheoryCompat.comp_into (Ob.mono_incl ..)
    · rw [Arr.tgt_comp,(h e).tgt,Ob.tgt_incl]
    · rw [Arr.im_comp,Ob.im_incl (c.le _),Ob.im_incl (c.le _)]
      exact c.stable e
end

section
variable {C : Sheet} {F G : C.RF} {P : GoodSet}
structure Link (F G : C.RF) where
  m : SlotV → C.Arr
  side : (F.IsHom G m ∧ ∀ i, (m i).Mono) ∨ (G.IsHom F m ∧ ∀ i, (m i).Epi)

namespace Link
variable (l : Link F G)
structure R (i j : SlotV) (a b : C.Arr) : Prop where
  on : a.On (F.obj i) (F.obj j)
  left : F.IsHom G l.m → (l.m j).comp a = b.comp (l.m i)
  right : G.IsHom F l.m → (l.m j).comp b = a.comp (l.m i)

variable {l} {i j k : SlotV} {a b c d : C.Arr}
theorem R.comp (y : l.R j k c d) (x : l.R i j a b) : l.R i k (c.comp a) (d.comp b) where
  on := y.on.comp x.on
  left h := by rw [← Arr.comp_assoc,y.left h,Arr.comp_assoc,x.left h,Arr.comp_assoc]
  right h := by rw [← Arr.comp_assoc,y.right h,Arr.comp_assoc,x.right h,Arr.comp_assoc]

theorem R.eq (x : l.R i j a b) (y : l.R i j c d) (e : b = d) : a = c := by
  rcases l.side with ⟨h,m⟩ | ⟨h,p⟩
  · apply (m j).cancel (x.on.tgt.trans (h.on _).src.symm) (y.on.tgt.trans (h.on _).src.symm)
    rw [x.left h,y.left h,e]
  · apply (p i).cancel ((h.on _).tgt.trans x.on.src.symm) ((h.on _).tgt.trans y.on.src.symm)
    rw [← x.right h,← y.right h,e]

theorem R.zero (x : l.R i j a b) (e : b = (G.obj i).zero (G.obj j)) :
    a = (F.obj i).zero (F.obj j) := by
  refine x.eq ⟨⟨rfl,rfl⟩,?_,?_⟩ e
  · intro h; rw [Arr.comp_zero,Arr.zero_comp,(h.on j).tgt,(h.on i).src]
  · intro h; rw [Arr.comp_zero,Arr.zero_comp,(h.on j).tgt,(h.on i).src]

theorem R.self (x : l.R i i a b) (e : b = (G.obj i).id) : a = (F.obj i).id := by
  refine x.eq ⟨⟨rfl,rfl⟩,?_,?_⟩ e
  · intro h; rw [Arr.comp_id (h.on i).src,Arr.id_comp (h.on i).tgt]
  · intro h; rw [Arr.comp_id (h.on i).src,Arr.id_comp (h.on i).tgt]

variable (l)
theorem edge (x : F.Valid) (e : SlotE) : l.R e.src e.tgt (F.arr e) (G.arr e) :=
  ⟨x e,fun h => h.comm e,fun h => h.comm e⟩

theorem radial {L M : C.Radial} (z : ℝ → SlotV) (x : L.Valid) (y : M.RadialLaws P)
    (r : ∀ p u v, l.R (z u) (z v) (L.rad p u v) (M.rad p u v))
    (o : ∀ u, L.obj u = F.obj (z u)) (q : ∀ u, M.obj u = G.obj (z u)) :
    L.RadialLaws P where
  valid := x
  rad_zero {p u v} a := by
    rw [o,o]
    exact (r p u v).zero (by rw [y.rad_zero a,q,q])
  rad_self {p} hp u := by
    rw [o];exact (r p u u).self (by rw [y.rad_self hp,q])
  rad_comp p {u v w} hu hv := ((r p v w).comp (r p u v)).eq (r p u w) (y.rad_comp p hu hv)
  rad_comm p q {u v v' w} e :=
    ((r q v w).comp (r p u v)).eq ((r p v' w).comp (r q u v')) (y.rad_comm p q e)

include l in
theorem laws (x : F.Valid) (y : G.RFLaws P) : F.RFLaws P where
  tape_laws := l.radial SlotV.tape x.tape y.tape_laws
    (fun p u v => l.edge x (.tape ⟨p,u,v⟩)) (fun _ => rfl) (fun _ => rfl)
  slot_laws B := l.radial (SlotV.slot B) (x.slot B) (y.slot_laws B)
    (fun p u v => l.edge x (.slot B ⟨p,u,v⟩)) (fun _ => rfl) (fun _ => rfl)
  eval_hom B := {
    on := x.eval B
    comm := fun e => ((l.edge x (.eval B e.tgt)).comp (l.edge x (.tape e))).eq
      ((l.edge x (.slot B e)).comp (l.edge x (.eval B e.src))) ((y.eval_hom B).comm e) }
  res_hom B A := {
    on := x.res B A
    comm := fun e => ((l.edge x (.res B A e.tgt)).comp (l.edge x (.slot B e))).eq
      ((l.edge x (.slot A e)).comp (l.edge x (.res B A e.src))) ((y.res_hom B A).comm e) }
  res_zero {B A} h w := (l.edge x (.res B A w)).zero (y.res_zero h w)
  res_self B w := (l.edge x (.res B B w)).self (y.res_self B w)
  res_comp {B A D} a d w := ((l.edge x (.res A D w)).comp (l.edge x (.res B A w))).eq
    (l.edge x (.res B D w)) (y.res_comp a d w)
  res_eval {B A} a w := ((l.edge x (.res B A w)).comp (l.edge x (.eval B w))).eq
    (l.edge x (.eval A w)) (y.res_eval a w)
end Link
end

section
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {U : SlotV → W.C.Cut}
theorem subB {A : W.C.Ob} (a : W.Bundle A) (X : W.C.Cut) : W.Bundle (A.sub X) := by
  let i := A.incl X
  have b : W.Bundle i.tgt := by rw [Ob.tgt_incl];exact a
  rw [W.bundle_iff]
  intro V le e
  exact bot_unique ((leKerOfCut W i b le (by rw [e];exact bot_le)).trans (A.mono_incl X).le)

theorem quotN {A : W.C.Ob} {X : W.C.Cut} (a : W.Neutral A)
    (s : W.Saturated A X) (k : W.Neutral (A.sub X)) : W.Neutral (A.quot X) := by
  have z : W.charge X = 0 := (W.charge.obj_sub A X s.le).symm.trans k.eq
  refine Coh.neutral_iff.mpr ⟨s.bundle,(W.charge.obj_quot _ _ s.le).trans
    (sub_eq_zero.mpr (a.eq.trans z.symm)),?_⟩
  intro Y r
  let q := A.proj X
  let V := W.sat (A.quot X) Y
  have w : V ≤ q.tgt.full := (Conjectures.Bsd.C04RTheoryCompat.sat_spec r).1.le
  have le : q.ker ≤ q.comap V := Conjectures.Bsd.C04RTheoryCompat.ker_le_comap q V
  have eq := W.charge.map q (q.comap_le_full V)
  rw [(Ob.epi_proj A X).map_comap w,inf_eq_right.mpr le,Ob.ker_proj s.le,z,add_zero] at eq
  exact eq.trans_le (chargeNonpos W a (by rw [← Ob.src_proj A X];exact q.comap_le_full _))

theorem splitD (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) (i : SlotV) :
    W.d (F.obj i) = W.d ((F.sub U).obj i) + W.d ((Q F U).obj i) := by
  change W.charge.obj (F.obj i) = W.charge.obj ((F.obj i).sub (U i)) + W.charge.obj ((F.obj i).quot (U i))
  rw [Charge.obj_sub _ _ _ (h.le i),Charge.obj_quot _ _ _ (h.le i)]
  ring

theorem splitR (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) (i : SlotV) :
    W.r (F.obj i) = W.r ((F.sub U).obj i) + W.r ((Q F U).obj i) := by
  rw [Table.obj_sub,rankSub W _ (h.le i),add_comm]
  exact (rankQuot W _ (h.le i)).symm

theorem rSplit (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) : F.ρ = (F.sub U).ρ + (Q F U).ρ := splitR h (.tape 1)

theorem bunF (f : F.IsRF P) (i : SlotV) : W.Bundle (F.obj i) := by
  cases i with
  | tape w => exact f.tape.bundle w
  | slot B w => exact f.bundle_S B w

theorem rankF (f : F.IsRF P) (i : SlotV) : W.r (F.obj i) = F.ρ * i.scale := by
  cases i with
  | tape w => exact f.tape.rank w
  | slot B w => exact f.rank_S B w

theorem leftData (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) : BStage.Data (F.sub U) P := by
  have v := f.toRFLaws.valid
  let l : Link (F.sub U) F := ⟨F.incl U,Or.inl ⟨homL v h.toIsCut,fun _ => Ob.mono_incl ..⟩⟩
  refine ⟨l.laws (validL v U) f.toRFLaws,fun i => subB (bunF f i) _,h.neutral,?_⟩
  obtain ⟨z,e⟩ := h.rank
  have eq : (F.sub U).ρ = z := (e (.tape 1)).trans (by norm_num [SlotV.scale])
  rw [eq]
  exact e

theorem rightData (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) : BStage.Data (Q F U) P := by
  have v := f.toRFLaws.valid
  let l : Link (Q F U) F := ⟨π F U,Or.inr ⟨homQ v h.toIsCut,fun _ => Ob.epi_proj ..⟩⟩
  refine ⟨l.laws (validQ F U) f.toRFLaws,fun i => (h.saturated i).bundle,
    fun w => quotN (f.tape.neutral w) (h.saturated (.tape w)) (h.neutral w),?_⟩
  intro i
  have e := splitR h i
  rw [rankF f,(leftData f h).rank,rSplit h,add_mul] at e
  exact add_left_cancel e.symm

structure Stage (F : W.C.RF) (P : GoodSet) : Prop extends F.SharpRF P where
  mass (B : Box) : (W.η.arr (F.eval B B.mass)).Iso

theorem stages [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) :
    Stage (F.sub U) P ∧ Stage (Q F U) P := by
  have v := f.toRFLaws.valid
  have l := leftData f h
  have r := rightData f h
  have sat (i : SlotV) : W.Saturated (F.obj i) (F.incl U i).im := by
    rw [Table.incl_apply,Ob.im_incl (h.le i)]
    exact h.saturated i
  obtain ⟨pl,sl,ml⟩ := (Conjectures.Bsd.C04RTheoryImpl_TestTransport W P _ _ f.toWeakRF
    l.law l.bun l.neu l.rank).1 (F.incl U) (homL v h.toIsCut) (fun i => Ob.mono_incl ..) sat
  obtain ⟨pr,sr,mr⟩ := (Conjectures.Bsd.C04RTheoryImpl_TestTransport W P _ _ f.toWeakRF
    r.law r.bun r.neu r.rank).2 (π F U) (homQ v h.toIsCut) (fun i => Ob.epi_proj ..)
  exact ⟨⟨⟨pl,fun B {_} hp {_ _} hu => sl B _ _ _ hp hu⟩,ml⟩,
    ⟨⟨pr,fun B {_} hp {_ _} hu => sr B _ _ _ hp hu⟩,mr⟩⟩
end

section
def consB {ι : Type} (I : Band) (f : ι → Band) : Option ι → Band
  | none => I
  | some i => f i

theorem appendB {ι : Type} (I : Band) {b : ℝ} {f : ι → Band}
    (p : Band.Partition I.hi b f) (le : ∀ i, I.hi ≤ (f i).lo) (e : I.hi ≤ b) :
    Band.Partition I.lo b (consB I f) := by
  constructor
  · intro i j ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact Or.inl (le _)
    · exact Or.inr (le _)
    · exact p.disj (fun h => ne (congrArg some h))
  · ext x
    rw [Set.mem_iUnion]
    have aux : (∃ i, x ∈ (f i).oc) ↔ I.hi < x ∧ x ≤ b := by
      rw [← Set.mem_iUnion,p.union_oc]; rfl
    constructor
    · rintro ⟨_|i,h⟩
      · exact ⟨h.1,h.2.trans e⟩
      · obtain ⟨l,u⟩ := aux.mp ⟨i,h⟩
        exact ⟨I.lo_lt_hi.trans l,u⟩
    · intro h
      by_cases q : x ≤ I.hi
      · exact ⟨none,h.1,q⟩
      · obtain ⟨i,hi⟩ := aux.mpr ⟨lt_of_not_ge q,h.2⟩
        exact ⟨some i,hi⟩

theorem subdivide (n : ℕ) {a b : ℝ} (l : a < b) (u : b - a ≤ n * 0.54) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Band.Partition a b f ∧ ∀ i, a ≤ (f i).lo := by
  induction n generalizing a with
  | zero => norm_num at u; linarith
  | succ n ih =>
    by_cases e : b-a ≤ 0.54
    · let I : Band := ⟨a,b,l,e⟩
      refine ⟨Unit,inferInstance,fun _ => I,⟨?_,?_⟩,fun _ => le_rfl⟩
      · intro i j hij;exact (hij (Subsingleton.elim _ _)).elim
      · ext x
        rw [Set.mem_iUnion]
        exact ⟨fun ⟨_,hx⟩ => hx,fun hx => ⟨(),hx⟩⟩
    · let I : Band := ⟨a,a+0.54,by linarith,by linarith⟩
      have b' : I.hi < b := by dsimp [I];linarith
      obtain ⟨ι,ins,f,p,q⟩ := ih b' (by push_cast at u;dsimp [I];linarith)
      refine ⟨Option ι,inferInstance,consB I f,appendB I p q b'.le,?_⟩
      rintro (_|i)
      · exact le_rfl
      · exact I.lo_lt_hi.le.trans (q i)

theorem extendB (B : Box) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), Box.Period p B.h X ∧ ∃ i, X i = B := by
  have l : B.hi < B.lo + logPrime p := by
    have h := B.band.ell_lt_logPrime p
    unfold Band.ell at h;linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((B.lo + logPrime p - B.hi) / 0.54)
  obtain ⟨ι,ins,f,e,q⟩ := subdivide n l ((div_lt_iff₀ (by norm_num : (0:ℝ)<0.54)).mp hn).le
  exact ⟨Option ι,inferInstance,fun i => ⟨consB B.band f i,B.h,B.h_nonneg⟩,
    ⟨⟨B.lo,appendB B.band e q l.le⟩,fun _ => rfl⟩,none,rfl⟩

variable {C : Sheet} {ι : Type} [Finite ι]
theorem project (s : C.Stack ι) (X : C.Ob) {a : ι → C.Arr} (h : ∀ i, (a i).On X (s.part i))
    (i : ι) : (s.pr i).comp (s.lift X a) = a i := by
  classical
  let _ := Fintype.ofFinite ι
  refine Arr.ext (h i).src.symm ((s.pr_on i).tgt.trans (h i).tgt.symm) fun x => ?_
  unfold Stack.lift
  rw [Arr.comp_apply,Ob.sumAll_apply (fun j => (s.inc_on j).comp (h j)),map_sum,Finset.sum_eq_single i]
  · rw [Arr.comp_apply,← Arr.comp_apply (s.pr i),s.pr_inc,← Arr.comp_apply,Arr.id_comp (h i).tgt]
  · intro j _ hji
    rw [Arr.comp_apply,← Arr.comp_apply (s.pr i),s.pr_inc_ne (Ne.symm hji)]
    rfl
  · simp
end

section
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
theorem eventuallyEpi (s : Stage F P) {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
    (B : Box) : ∀ᶠ w in atTop, (F.eval B w * ((W.place p).tape d).id).Epi := by
  obtain ⟨ι,ins,X,t,i,e⟩ := extendB B p
  let u := B.h * logPrime p
  let T := (W.place p).tape d
  have v := s.toRFLaws.valid
  have j : (F.joint X u * T.id).Epi := swapE (s.period hp t d hd).2
  have pr := (F.slots X u).pr_on i
  have pe : ((F.slots X u).pr i).Epi := Arr.epi_of_right_inv (g:=(F.slots X u).inc i)
    (((F.slots X u).pr_inc i).trans (congrArg Ob.id pr.tgt.symm))
  have a := (RightExact.epi T pe).comp j
    ((onR (F.joint_on X u) T).tgt.trans (onR pr T).src.symm)
  have eq : ((F.slots X u).pr i).comp (F.joint X u) = F.eval B u :=
    (project (F.slots X u) _ (fun j => v.eval (X j) u) i).trans (congrArg (fun A => F.eval A u) e)
  rw [← rcomp ((F.joint_on X u).tgt.trans pr.src.symm),eq] at a
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  filter_upwards [eventually_ge_atTop u] with w hw
  have b := (swapE (s.other B hp hq ne.symm hw d hd).2).comp a
    ((onR (v.eval B u) T).tgt.trans (onR ((v.slot B).rad q u w) T).src.symm)
  rw [← rcomp ((v.eval B u).tgt.trans ((v.slot B).rad q u w).src.symm),
    ← (s.eval_hom B).rad q u w,rcomp ((v.tape.rad q u w).tgt.trans (v.eval B w).src.symm)] at b
  exact b.of_comp
end

section
variable {C : Sheet} [C.Tensor]
theorem swapK (f g : C.Arr) :
    (Tensor.braid f.src g.src).map (f*g).ker = (g*f).ker := by
  have e := (braidI f.tgt g.tgt).1.ker_comp
    ((Tensor.tgt_mul f g).trans (Tensor.braid_on _ _).src.symm)
  rw [Tensor.braid_nat,Arr.ker_comp ((Tensor.braid_on _ _).tgt.trans (Tensor.src_mul g f).symm)] at e
  rw [← e]
  apply (braidI _ _).2.map_comap
  rw [(Tensor.braid_on _ _).tgt,← Tensor.src_mul]
  exact Arr.ker_le_full _

theorem flipLe {a b t : C.Arr} (e : a.src = b.src) (l : (t*a).ker ≤ (t*b).ker) :
    (a*t).ker ≤ (b*t).ker := by
  rw [← swapK t a,← swapK t b,e]
  exact Arr.map_mono _ l

theorem kerQ {a b c i j q r : C.Arr}
    (l : i.im = q.ker) (s : j.im = r.ker) (eq : q.Epi)
    (p : a.tgt = j.src) (w : b.tgt = r.src) (y : q.tgt = c.src)
    (sq : j.comp a = b.comp i) (sq' : r.comp b = c.comp q) (ep : a.Epi) :
    c.ker = q.map b.ker := by
  have e : b.map q.ker = r.ker := by
    rw [← l,← Arr.im_comp,← sq,ep.im_comp p,s]
  have g : c.ker ≤ q.tgt.full := by rw [y];exact c.ker_le_full
  rw [← eq.map_comap g,← Arr.ker_comp y,← sq',Arr.ker_comp w,← e,Arr.comap_map,
    Arr.map_sup]
  have z : q.map (q.ker ⊓ b.src.full) = ⊥ := bot_unique ((q.map_mono inf_le_left).trans q.map_ker.le)
  rw [z,sup_bot_eq]
end

section
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {U : SlotV → W.C.Cut}

theorem evalSrc {G : W.C.RF} (v : G.Valid) (B A : Box) (w : ℝ) :
    (G.eval B w).src = (G.eval A w).src := (v.eval B w).src.trans (v.eval A w).src.symm

theorem kerL (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) {T : W.C.Ob} (t : W.Tor T)
    (B : Box) (w : ℝ) :
    ((F.sub U).eval B w * T.id).ker =
      (F.incl U (.tape w) * T.id).comap (F.eval B w * T.id).ker := by
  have v := f.toRFLaws.valid
  have a := homL v h.toIsCut
  have e := congrArg (· * T.id) (a.eval B w)
  change _ * T.id = _ * T.id at e
  have z := (validL v U).eval B w
  have i := a.on (.tape w)
  have j := a.on (.slot B w)
  have sat : W.Saturated (F.S B w) (F.incl U (.slot B w)).im := by
    rw [Table.incl_apply,Ob.im_incl (h.le _)]
    exact h.saturated _
  have mon := monoR t ((leftData f h).bun (.slot B w)) (f.bundle_S B w) j (Ob.mono_incl ..) sat
  rw [rcomp (z.tgt.trans j.src.symm),rcomp (i.tgt.trans (v.eval B w).src.symm)] at e
  rw [← Arr.ker_comp ((onR i T).tgt.trans (onR (v.eval B w) T).src.symm),← e,
    mon.ker_comp ((onR z T).tgt.trans (onR j T).src.symm)]

theorem exactR (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) (T : W.C.Ob) (i : SlotV) :
    (F.incl U i * T.id).im = (π F U i * T.id).ker := by
  have e : Exact (F.incl U i) (π F U i) := by
    refine ⟨(Ob.tgt_incl ..).trans (Ob.src_proj ..).symm,?_⟩
    exact (Ob.im_incl (h.le i)).trans (Ob.ker_proj (h.le i)).symm
  exact (RightExact.exact T e (Ob.epi_proj ..)).eq

theorem kerQR (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) (T : W.C.Ob)
    (B : Box) (w : ℝ) (ep : ((F.sub U).eval B w * T.id).Epi) :
    ((Q F U).eval B w * T.id).ker = (π F U (.tape w) * T.id).map (F.eval B w * T.id).ker := by
  have v := f.toRFLaws.valid
  have a := homL v h.toIsCut
  have b := homQ v h.toIsCut
  have x := (validL v U).eval B w
  have y := v.eval B w
  have z := (validQ F U).eval B w
  have i := a.on (.tape w)
  have j := a.on (.slot B w)
  have q := b.on (.tape w)
  have r := b.on (.slot B w)
  refine kerQ (exactR h T (.tape w)) (exactR h T (.slot B w)) (RightExact.epi T (Ob.epi_proj ..))
    ((onR x T).tgt.trans (onR j T).src.symm) ((onR y T).tgt.trans (onR r T).src.symm)
    ((onR q T).tgt.trans (onR z T).src.symm) ?_ ?_ ep
  · rw [← rcomp (x.tgt.trans j.src.symm),← rcomp (i.tgt.trans y.src.symm),a.eval]
  · rw [← rcomp (y.tgt.trans r.src.symm),← rcomp (q.tgt.trans z.src.symm),b.eval]
end

section
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {U : SlotV → W.C.Cut}
theorem crossL (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) {p : Nat.Primes} (hp : p ∈ P)
    {d : ℝ} (hd : 0 ≤ d) {B A : Box} (al : Box.Aligned p d B A) :
    ∀ᶠ w in atTop, ((W.place p).redArr d ((F.sub U).eval B w)).ker ≤
      ((W.place p).redArr d ((F.sub U).eval A w)).ker := by
  let T := (W.place p).tape d
  have t : W.Tor T := Conjectures.Bsd.C04RTheoryCompat.tape_r (W.place p) hd
  filter_upwards [f.crossing hp hd al] with w e
  have r := flipLe (t:=T.id) (evalSrc f.toRFLaws.valid B A w) e
  have l : ((F.sub U).eval B w*T.id).ker ≤ ((F.sub U).eval A w*T.id).ker := by
    rw [kerL f h t,kerL f h t]
    exact comapMono _ r
  rw [Coh.Place.redArr,Coh.Place.redArr,← swapK ((F.sub U).eval B w) T.id,
    ← swapK ((F.sub U).eval A w) T.id,evalSrc (validL f.toRFLaws.valid U) B A w]
  exact Arr.map_mono _ l

theorem crossQ (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) (s : Stage (F.sub U) P)
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d) {B A : Box} (al : Box.Aligned p d B A) :
    ∀ᶠ w in atTop, ((W.place p).redArr d ((Q F U).eval B w)).ker ≤
      ((W.place p).redArr d ((Q F U).eval A w)).ker := by
  let T := (W.place p).tape d
  filter_upwards [f.crossing hp hd al,eventuallyEpi s hp hd B,eventuallyEpi s hp hd A] with w e eB eA
  have r := flipLe (t:=T.id) (evalSrc f.toRFLaws.valid B A w) e
  have l : ((Q F U).eval B w*T.id).ker ≤ ((Q F U).eval A w*T.id).ker := by
    rw [kerQR f h T B w eB,kerQR f h T A w eA]
    exact Arr.map_mono _ r
  rw [Coh.Place.redArr,Coh.Place.redArr,← swapK ((Q F U).eval B w) T.id,
    ← swapK ((Q F U).eval A w) T.id,evalSrc (validQ F U) B A w]
  exact Arr.map_mono _ l
end

section
variable {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF} {U : SlotV → W.C.Cut}
theorem nonnegR (F : W.C.RF) : 0 ≤ F.ρ := (W.η.ob (F.T 1)).rk_nonneg

theorem full_zero {A : W.C.Ob} (a : W.Bundle A) (e : W.r A = 0) : A.full = ⊥ := by
  apply (W.bundle_iff A).mp a le_rfl
  rw [Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (all _)]
  exact Ob.rk_eq_zero.mp e

theorem slot_zero (f : F.SharpRF P) (e : F.ρ = 0) (B : Box) (w : ℝ) :
    W.d (F.S B w) = 0 := by
  have eq := full_zero (f.bundle_S B w) (by rw [f.rank_S,e,zero_mul])
  rw [Coh.d,eq];exact W.charge.zero

theorem posImg {f : W.C.Arr} (e : (W.η.arr f).Epi) :
    W.charge f.im ≤ W.d f.tgt := by
  apply chargeLeOfCut W (A:=f.tgt) f.im_le_full le_rfl
  rw [cutIm,Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (all _),show (W.η.arr f).im = _ from
    (e : (W.η.arr f).im = (W.η.arr f).tgt.full),(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).tgt]

theorem massDeg (s : Stage F P) (B : Box) : 0 ≤ W.d (F.S B B.mass) := by
  have e := posImg (s.mass B).2
  have a := s.toRFLaws.valid.eval B B.mass
  have mono : (F.eval B B.mass).Mono := by
    apply (W.bundle_iff _).mp (s.tape.bundle B.mass)
    · exact (Arr.ker_le_full _).trans (congrArg Ob.full a.src).le
    · rw [cutKer];exact (s.mass B).1
  have z := chargeKerAdd W.charge (F.eval B B.mass)
  rw [show (F.eval B B.mass).ker = ⊥ from mono,W.charge.zero,add_zero,a.src] at z
  rw [a.tgt,z] at e
  exact (s.tape.neutral B.mass).eq.ge.trans e

theorem defectPos [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] (f : F.WeakRF P) (B : Box) (w : ℝ) (hw : B.mass ≤ w) :
    0 ≤ F.defect B w := by
  have a := f.toRFLaws.valid.eval B w
  have b : W.Bundle (F.eval B w).tgt := by rw [a.tgt];exact f.bundle_S B w
  have e := posImg ((Conjectures.Bsd.C04RTheoryCompat.maxEval_of f).eval_epi hw)
  rw [a.tgt] at e
  have z := chargeKerAdd W.charge (F.eval B w)
  rw [a.src] at z
  have k : W.charge (F.T w).full = 0 := (f.tape.neutral w).eq
  rw [k] at z
  rw [Table.defect,Table.evalKer,Coh.deg,(sat_kernel (f.tape.bundle w) b a.src).1]
  linarith

theorem bound [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] (s : Stage G P) (f : F.WeakRF P)
    (le : ∀ B, W.d (G.S B B.mass) ≤ W.d (F.S B B.mass)) :
    ∃ K, G.Bound K := by
  rcases (nonnegR G).eq_or_lt with z|pos
  · refine ⟨0,fun B w => ?_⟩
    rw [slot_zero s.toSharpRF z.symm,← z,zero_mul,zero_mul]
  obtain ⟨k,bd⟩ := f.bound
  let K := F.ρ * (1+k) / G.ρ
  have c : G.ρ * K = F.ρ * (1+k) := mul_div_cancel₀ _ pos.ne'
  refine ⟨K,fun B w => ?_⟩
  calc
    _ = W.d (G.S B B.mass) + G.ρ * B.vol * (w - B.mass) := by
      rw [← Conjectures.Bsd.C04RTheoryCompat.degree_slope_of s.toSharpRF]; ring
    _ ≤ F.ρ * B.vol * (B.allowance + k * B.allowance) + G.ρ * B.vol * w := by
      exact add_le_add ((le B).trans ((bd B B.mass).trans (mul_le_mul_of_nonneg_left
        (add_le_add B.mass_le_allowance le_rfl) (mul_nonneg (nonnegR F) B.vol_nonneg))))
        (mul_le_mul_of_nonneg_left (sub_le_self w B.mass_nonneg) (mul_nonneg pos.le B.vol_nonneg))
    _ = _ := by linear_combination -B.vol * B.allowance * c

theorem weak [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) :
    (F.sub U).WeakRF P ∧ (Q F U).WeakRF P := by
  obtain ⟨l,r⟩ := stages f h
  have d (B : Box) : W.d (F.S B B.mass) =
      W.d ((F.sub U).S B B.mass) + W.d ((Q F U).S B B.mass) := splitD h (.slot B B.mass)
  constructor
  · refine ⟨l.toSharpRF,bound l f.toWeakRF ?_,fun {_} hp {_} hd {_ _} al => crossL f h hp hd al⟩
    intro B;rw [d];exact le_add_of_nonneg_right (massDeg r B)
  · refine ⟨r.toSharpRF,bound r f.toWeakRF ?_,fun {_} hp {_} hd {_ _} al => crossQ f h l hp hd al⟩
    intro B;rw [d];exact le_add_of_nonneg_left (massDeg l B)

theorem finish [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] [W.KD P] (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) :
    (F.sub U).IsRF P := by
  obtain ⟨l,r⟩ := weak f h
  refine ⟨l,fun B => ?_⟩
  by_cases z : F.ρ = 0
  · have e := rSplit h
    rw [z,eq_comm,add_eq_zero_iff_of_nonneg (nonnegR _) (nonnegR _)] at e
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop B.mass] with w hw
    have k := defectPos l B w hw
    have a := l.toRFLaws.valid.eval B w
    have b : W.Bundle ((F.sub U).eval B w).tgt := by rw [a.tgt]; exact l.bundle_S B w
    have nn := chargeNonpos W (l.tape.neutral w)
      (show ((F.sub U).eval B w).ker ≤ ((F.sub U).T w).full by rw [← a.src]; exact Arr.ker_le_full _)
    refine le_antisymm k ?_
    rw [Table.defect,slot_zero l.toSharpRF e.1,zero_add,Table.evalKer,Coh.deg,
      (sat_kernel (l.tape.bundle w) b a.src).1]
    exact nn
  have sum (w : ℝ) : (F.sub U).defect B w + (Q F U).defect B w = F.defect B w := by
    have d : W.d (F.S B w) = W.d ((F.sub U).S B w) + W.d ((Q F U).S B w) := splitD h (.slot B w)
    apply mul_right_cancel₀ z
    unfold Table.defect
    linear_combination Coh.deg_evalKer_prop l f.toWeakRF B w +
      Coh.deg_evalKer_prop r f.toWeakRF B w - F.ρ * d - W.deg (F.T w) (F.evalKer B w) * rSplit h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (f.full B)
    ((eventually_ge_atTop B.mass).mono (defectPos l B)) ?_
  filter_upwards [eventually_ge_atTop B.mass] with w hw
  rw [← sum w]
  exact le_add_of_nonneg_right (defectPos r B w hw)
end

end BSub
end

theorem Conjectures.Bsd.C04RTheoryImpl_BalancedSub : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Here]
    {P : Conjectures.Bsd.SeedC04.GoodSet} [W.KD P]
    [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine]
    {F : W.C.RF} {U : Conjectures.Bsd.SeedC04.SlotV → W.C.Cut},
    F.IsRF P → Conjectures.Bsd.RadcomC06Faithful.Balanced W F U → (F.sub U).IsRF P) := by
  intro W inst P kd slot affine F U f h
  exact BSub.finish f h
