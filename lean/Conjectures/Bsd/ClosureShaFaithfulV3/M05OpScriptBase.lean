import Conjectures.Bsd.ClosureShaFaithfulV3.M03PlacePasEc
import Conjectures.Bsd.ClosureShaFaithfulV3.M04StageTowerWC

/-!
Pure no-sugar, transparent Op.Basic, Op.Script, Base.Param, Scale, Flags, Menu, and Layout layer
(faithful port of OAI.NumberTheory.ShaFiniteness.{Op.{Basic,Script,Space}, Base, ActData (dyLen/Sized),
Scale, Flags.{Bits,Gate,Meter,Ch,Reg}, FSq.Menu, Slots, Layout}).
Replaces pow2Aux and upDySpec with pure `def` / `Classical.choice`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

open Filter Topology MeasureTheory ProbabilityTheory Classical
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaFaithfulV3.NSA Conjectures.Bsd.ShaFaithfulV3.Growth

/-! ## Operators and Script (Op.Basic, Op.Space, Op.Script) -/

class Fits (S : Obj.{0}) (n : HNat) : Prop where
  large : Much2 1 (hnatToReal n)
  small : Much2 (hlog (hnatToReal (hcard S))) (hnatToReal n)

def opSeq (S : Obj.{0}) (K G : Type) [Field K] (i : ShelfModel.Sample) : Type :=
  Matrix (repSeq S i) (repSeq S i) (MonoidAlgebra K G)

def opObj (S : Obj.{0}) (K G : Type) [Field K] : Obj.{0} :=
  objOfSeq (repStage S) (opSeq S K G)

abbrev Op (S : Obj.{0}) (K G : Type) [Field K] := (opObj S K G).El

def opFiberEquiv (S : Obj.{0}) (K G : Type) [Field K] :
    Op S K G ≃ GermKit.Fiber (GermKit.g (repStage S) (opSeq S K G)) :=
  (GermKit.fiberEquiv (opObj S K G)).trans
    (Equiv.subtypeEquivRight fun _ => by
      change _ = GermKit.image (objOfSeq (repStage S) (opSeq S K G)) ↔ _
      have h : GermKit.image (objOfSeq (repStage S) (opSeq S K G)) =
          GermKit.g (repStage S) (opSeq S K G) :=
        (GermKit.imageEquiv (Type 0)).apply_symm_apply _
      rw [h])

def opPay {S : Obj.{0}} {K G : Type} [Field K] (j : Reidx (repStage S))
    (f : ∀ i, opSeq S K G (j i)) : Op S K G :=
  (opFiberEquiv S K G).symm ⟨GermKit.pay j.stage f,
    (GermKit.tok_pay j.stage f).trans (GermKit.g_reidx j (opSeq S K G))⟩

def opUnpack {S : Obj.{0}} {K G : Type} [Field K] (A : Op S K G) :
    Σ r : Reidx (repStage S), ∀ i, opSeq S K G (r i) :=
  let d := opFiberEquiv S K G A
  let h := GermKit.exists_pay d.2
  ⟨h.choose, h.choose_spec.choose⟩

def opIdxFinSeq (S : Obj.{0}) [HIdx S] :
    Σ r : Reidx (repStage S), ∀ i, Fintype (repSeq S (r i)) :=
  let d := (GermKit.fiberEquiv (objOfSeq (repStage S) fun i => Fintype (repSeq S i))) HIdx.idxFin
  let h := GermKit.exists_pay (show GermKit.tok d.1 = GermKit.g (repStage S) (fun i => Fintype (repSeq S i)) by
    exact d.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  ⟨h.choose, h.choose_spec.choose⟩

def opIdxDecSeq (S : Obj.{0}) [HIdx S] :
    Σ r : Reidx (repStage S), ∀ i, DecidableEq (repSeq S (r i)) :=
  let d := (GermKit.fiberEquiv (objOfSeq (repStage S) fun i => DecidableEq (repSeq S i))) HIdx.idxDec
  let h := GermKit.exists_pay (show GermKit.tok d.1 = GermKit.g (repStage S) (fun i => DecidableEq (repSeq S i)) by
    exact d.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  ⟨h.choose, h.choose_spec.choose⟩

def Op.coeff {S : Obj.{0}} {K G : Type} [Field K]
    (A : Op S K G) (i j : S) (g : Hy G) : Hy K :=
  let dA := opUnpack A
  let hi_eq : GermKit.tok ((GermKit.fiberEquiv S) i).1 = GermKit.g (repStage S) (repSeq S) :=
    ((GermKit.fiberEquiv S) i).2.trans (GermKit.g_surj _ (GermKit.image S)).choose_spec.choose_spec.symm
  let hj_eq : GermKit.tok ((GermKit.fiberEquiv S) j).1 = GermKit.g (repStage S) (repSeq S) :=
    ((GermKit.fiberEquiv S) j).2.trans (GermKit.g_surj _ (GermKit.image S)).choose_spec.choose_spec.symm
  let di := (GermKit.exists_pay hi_eq).choose
  let vi := (GermKit.exists_pay hi_eq).choose_spec.choose
  let dj := (GermKit.exists_pay hj_eq).choose
  let vj := (GermKit.exists_pay hj_eq).choose_spec.choose
  let jg := (GermKit.g_surj G (hyEquivG G g)).choose
  let vg := (GermKit.g_surj G (hyEquivG G g)).choose_spec.choose
  let k := (dA.1.stage.joint di.stage).joint (dj.stage.joint jg)
  let pA := Reidx.grow ((ShelfModel.Stage.le_joint_left dA.1.stage di.stage).trans (ShelfModel.Stage.le_joint_left (dA.1.stage.joint di.stage) (dj.stage.joint jg)))
  let pi := Reidx.grow ((ShelfModel.Stage.le_joint_right dA.1.stage di.stage).trans (ShelfModel.Stage.le_joint_left (dA.1.stage.joint di.stage) (dj.stage.joint jg)))
  let pj := Reidx.grow ((ShelfModel.Stage.le_joint_left dj.stage jg).trans (ShelfModel.Stage.le_joint_right (dA.1.stage.joint di.stage) (dj.stage.joint jg)))
  let pg := Reidx.grow ((ShelfModel.Stage.le_joint_right dj.stage jg).trans (ShelfModel.Stage.le_joint_right (dA.1.stage.joint di.stage) (dj.stage.joint jg)))
  germ k fun w =>
    if h1 : repSeq S (di (pi w)) = repSeq S (dA.1 (pA w)) then
      if h2 : repSeq S (dj (pj w)) = repSeq S (dA.1 (pA w)) then
        (dA.2 (pA w) (cast h1 (vi (pi w))) (cast h2 (vj (pj w)))).coeff (vg (pg w))
      else 0
    else 0

def Op.Integral {S : Obj.{0}} {K G : Type} [Field K] (A : Op S K G) : Prop :=
  let u := opUnpack A
  ∀ᶠ i in base u.1.stage, ∀ a b g, IsIntegral ℤ ((u.2 i a b).coeff g)

def Op.IntegralAt {S : Obj.{0}} {K G : Type} [Field K]
    {p : Nat.Primes} (v : FinEmb K p) (A : Op S K G) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  let u := opUnpack A
  ∀ᶠ i in base u.1.stage, ∀ a b g, ‖v ((u.2 i a b).coeff g)‖ ≤ 1

def Op.logHouse {S : Obj.{0}} {K G : Type} [Field K] (A : Op S K G) : HReal :=
  let u := opUnpack A
  germ u.1.stage fun i =>
    sInf {c : ℝ | 0 ≤ c ∧ ∀ a b g (v : Arch K), ‖v ((u.2 i a b).coeff g)‖ ≤ Real.exp c}

def Op.cost {S : Obj.{0}} {K G : Type} [Field K] (n : HNat) (A : Op S K G) : ℝ :=
  sts (A.logHouse / hnatToReal n)

def Op.Supported {S : Obj.{0}} {K G : Type} [Field K] (A : Op S K G) (s : Set G) : Prop :=
  let u := opUnpack A
  ∀ᶠ i in base u.1.stage, ∀ a b g, (u.2 i a b).coeff g ≠ 0 → g ∈ s

def Op.FiniteSupport {S : Obj.{0}} {K G : Type} [Field K] (A : Op S K G) : Prop :=
  ∃ s : Set G, s.Finite ∧ A.Supported s

structure Op.Good {S : Obj.{0}} {K G : Type} [Field K] (n : HNat) (A : Op S K G) : Prop where
  supp : A.FiniteSupport
  integral : A.Integral
  bound : Grow2 A.logHouse (hnatToReal n)

structure Op.Local {S : Obj.{0}} {K G : Type} [Field K]
    {p : Nat.Primes} (v : FinEmb K p) (A : Op S K G) : Prop where
  supp : A.FiniteSupport
  integral : A.IntegralAt v

def Op.Pure {S : Obj.{0}} {K G : Type} [Field K] [Group G] (A : Op S K G) : Prop :=
  A.Supported {1}

def opZeroEl {S : Obj.{0}} {K G : Type} [Field K] : Op S K G :=
  opPay (Reidx.grow le_rfl) fun _ => (0 : Matrix _ _ (MonoidAlgebra K G))

instance instNonemptyOp {S : Obj.{0}} {K G : Type} [Field K] : Nonempty (Op S K G) :=
  ⟨opZeroEl⟩

def Op.ofMatrix {S : Obj.{0}} {K G : Type} [Field K] [Group G]
    (M : (HMatrix S S K).El) : Op S K G :=
  let d := (GermKit.fiberEquiv (HMatrix S S K)) M
  let jM := (repStage S).joint (repStage S)
  let α := (GermKit.support_le (ShelfModel.Stage.le_joint_left (repStage S) (repStage S))).choose
  let β := (GermKit.support_le (ShelfModel.Stage.le_joint_right (repStage S) (repStage S))).choose
  let hM := GermKit.exists_pay (show GermKit.tok d.1 =
      GermKit.g jM (fun i => Matrix (α i) (β i) K) from
    d.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  let rM := hM.choose
  let vM := hM.choose_spec.choose
  let pS := Reidx.grow (ShelfModel.Stage.le_joint_left (repStage S) (repStage S))
  let rS : Reidx (repStage S) := pS.comp (Reidx.grow rM.le)
  opPay rS fun i =>
    if h1 : α (rM i) = repSeq S (rS i) then
      if h2 : β (rM i) = repSeq S (rS i) then
        fun a b => MonoidAlgebra.single 1 (vM i (cast h1.symm a) (cast h2.symm b))
      else fun _ _ => 0
    else fun _ _ => 0

def Op.scalar {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] (x : Hy K) : Op S K G :=
  let uDec := opIdxDecSeq S
  let jx := (GermKit.g_surj K (hyEquivG K x)).choose
  let vx := (GermKit.g_surj K (hyEquivG K x)).choose_spec.choose
  let k := uDec.1.stage.joint jx
  let pD := Reidx.grow (ShelfModel.Stage.le_joint_left uDec.1.stage jx)
  let px := Reidx.grow (ShelfModel.Stage.le_joint_right uDec.1.stage jx)
  opPay (uDec.1.comp pD) fun i =>
    letI : DecidableEq (repSeq S (uDec.1 (pD i))) := uDec.2 (pD i)
    Matrix.diagonal fun _ => MonoidAlgebra.single 1 (vx (px i))

def Op.gate {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] (g : G) : Op S K G :=
  let uDec := opIdxDecSeq S
  opPay uDec.1 fun i =>
    letI : DecidableEq (repSeq S (uDec.1 i)) := uDec.2 i
    Matrix.diagonal fun _ => MonoidAlgebra.single g 1

def Op.control {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (g : (Arr S (fixed G)).El) : Op S K G :=
  let uDec := opIdxDecSeq S
  let jA := (repStage S).joint (repStage (fixed G))
  let α := (GermKit.support_le (ShelfModel.Stage.le_joint_left (repStage S) (repStage (fixed G)))).choose
  let β := (GermKit.support_le (ShelfModel.Stage.le_joint_right (repStage S) (repStage (fixed G)))).choose
  let dg := (GermKit.fiberEquiv (Arr S (fixed G))) g
  let hg := GermKit.exists_pay (show GermKit.tok dg.1 = GermKit.g jA (fun i => α i → β i) from
    dg.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  let rg := hg.choose
  let vg := hg.choose_spec.choose
  let k := uDec.1.stage.joint rg.stage
  let pD := Reidx.grow (ShelfModel.Stage.le_joint_left uDec.1.stage rg.stage)
  let pg := Reidx.grow (ShelfModel.Stage.le_joint_right uDec.1.stage rg.stage)
  opPay (uDec.1.comp pD) fun i =>
    letI : DecidableEq (repSeq S (uDec.1 (pD i))) := uDec.2 (pD i)
    Matrix.diagonal fun a =>
      if h1 : repSeq S (uDec.1 (pD i)) = α (rg (pg i)) then
        if h2 : β (rg (pg i)) = G then
          MonoidAlgebra.single (cast h2 (vg (pg i) (cast h1 a))) 1
        else 1
      else 1

def Op.mask {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (f : (IPred S).El) : Op S K G :=
  let uDec := opIdxDecSeq S
  let jA := (repStage S).joint (repStage (fixed Prop))
  let α := (GermKit.support_le (ShelfModel.Stage.le_joint_left (repStage S) (repStage (fixed Prop)))).choose
  let β := (GermKit.support_le (ShelfModel.Stage.le_joint_right (repStage S) (repStage (fixed Prop)))).choose
  let df := (GermKit.fiberEquiv (IPred S)) f
  let hf := GermKit.exists_pay (show GermKit.tok df.1 = GermKit.g jA (fun i => α i → β i) from
    df.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  let rf := hf.choose
  let vf := hf.choose_spec.choose
  let k := uDec.1.stage.joint rf.stage
  let pD := Reidx.grow (ShelfModel.Stage.le_joint_left uDec.1.stage rf.stage)
  let pf := Reidx.grow (ShelfModel.Stage.le_joint_right uDec.1.stage rf.stage)
  opPay (uDec.1.comp pD) fun i =>
    letI : DecidableEq (repSeq S (uDec.1 (pD i))) := uDec.2 (pD i)
    Matrix.diagonal fun a =>
      if h1 : repSeq S (uDec.1 (pD i)) = α (rf (pf i)) then
        if h2 : β (rf (pf i)) = Prop then
          if cast h2 (vf (pf i) (cast h1 a)) then 1 else 0
        else 0
      else 0

def Op.mul {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (A B : Op S K G) : Op S K G :=
  let uFin := opIdxFinSeq S
  let uA := opUnpack A
  let uB := opUnpack B
  let pA := Reidx.grow ((ShelfModel.Stage.le_joint_left uA.1.stage uB.1.stage).trans (ShelfModel.Stage.le_joint_left (uA.1.stage.joint uB.1.stage) uFin.1.stage))
  let pB := Reidx.grow ((ShelfModel.Stage.le_joint_right uA.1.stage uB.1.stage).trans (ShelfModel.Stage.le_joint_left (uA.1.stage.joint uB.1.stage) uFin.1.stage))
  let pF := Reidx.grow (ShelfModel.Stage.le_joint_right (uA.1.stage.joint uB.1.stage) uFin.1.stage)
  let rA : Reidx (repStage S) := uA.1.comp pA
  opPay rA fun i =>
    if hB : repSeq S (uB.1 (pB i)) = repSeq S (rA i) then
      if hF : repSeq S (uFin.1 (pF i)) = repSeq S (rA i) then
        letI : Fintype (repSeq S (rA i)) := cast (congrArg Fintype hF) (uFin.2 (pF i))
        let MA : Matrix (repSeq S (rA i)) (repSeq S (rA i)) (MonoidAlgebra K G) := uA.2 (pA i)
        let MB : Matrix (repSeq S (rA i)) (repSeq S (rA i)) (MonoidAlgebra K G) :=
          fun a b => uB.2 (pB i) (cast hB.symm a) (cast hB.symm b)
        MA * MB
      else fun _ _ => 0
    else fun _ _ => 0

def Op.add {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (A B : Op S K G) : Op S K G :=
  let uA := opUnpack A
  let uB := opUnpack B
  let pA := Reidx.grow (ShelfModel.Stage.le_joint_left uA.1.stage uB.1.stage)
  let pB := Reidx.grow (ShelfModel.Stage.le_joint_right uA.1.stage uB.1.stage)
  let rA : Reidx (repStage S) := uA.1.comp pA
  opPay rA fun i =>
    if hB : repSeq S (uB.1 (pB i)) = repSeq S (rA i) then
      fun a b => uA.2 (pA i) a b + uB.2 (pB i) (cast hB.symm a) (cast hB.symm b)
    else uA.2 (pA i)

def Op.neg {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (A : Op S K G) : Op S K G :=
  let uA := opUnpack A
  opPay uA.1 fun i a b => -(uA.2 i a b)

def Op.sub {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (A B : Op S K G) : Op S K G :=
  Op.add A (Op.neg B)

def Op.one {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] : Op S K G :=
  Op.scalar (std 1)

def Op.zero {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] : Op S K G :=
  Op.scalar (std 0)

def Op.rawRank {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] (A : Op S K G) : HNat :=
  let uFin := opIdxFinSeq S
  let uA := opUnpack A
  let k := uA.1.stage.joint uFin.1.stage
  let pA := Reidx.grow (ShelfModel.Stage.le_joint_left uA.1.stage uFin.1.stage)
  let pF := Reidx.grow (ShelfModel.Stage.le_joint_right uA.1.stage uFin.1.stage)
  germ k fun i =>
    if hF : repSeq S (uFin.1 (pF i)) = repSeq S (uA.1 (pA i)) then
      letI : Fintype (repSeq S (uA.1 (pA i))) := cast (congrArg Fintype hF) (uFin.2 (pF i))
      Matrix.rank (fun a b => (uA.2 (pA i) a b).coeff 1)
    else 0

def Op.rank {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] (A : Op S K G) : ℝ :=
  sts (hnatToReal A.rawRank / hnatToReal (hcard S))

def Op.Scalar {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] (A : Op S K G) : Prop :=
  ∃ x : Hy K, A = Op.scalar x

def Op.Rat {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (n : HNat) (A : Op S K G) : Prop :=
  ∃ x : Hy K, x ≠ std 0 ∧
    Op.Good n (Op.scalar x : Op S K G) ∧
    Op.Good n (Op.mul (Op.scalar x) A)

def Op.block {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    {ι : Type} (b : (Arr S (fixed ι)).El) (x : ι) : Op S K G :=
  let jA := (repStage S).joint (repStage (fixed ι))
  let α := (GermKit.support_le (ShelfModel.Stage.le_joint_left (repStage S) (repStage (fixed ι)))).choose
  let β := (GermKit.support_le (ShelfModel.Stage.le_joint_right (repStage S) (repStage (fixed ι)))).choose
  let db := (GermKit.fiberEquiv (Arr S (fixed ι))) b
  let hb := GermKit.exists_pay (show GermKit.tok db.1 = GermKit.g jA (fun i => α i → β i) from
    db.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  let rb := hb.choose
  let vb := hb.choose_spec.choose
  let uDec := opIdxDecSeq S
  let pD := Reidx.grow (ShelfModel.Stage.le_joint_left uDec.1.stage rb.stage)
  let pb := Reidx.grow (ShelfModel.Stage.le_joint_right uDec.1.stage rb.stage)
  opPay (uDec.1.comp pD) fun i =>
    letI : DecidableEq (repSeq S (uDec.1 (pD i))) := uDec.2 (pD i)
    Matrix.diagonal fun a =>
      if h1 : repSeq S (uDec.1 (pD i)) = α (rb (pb i)) then
        if h2 : β (rb (pb i)) = ι then
          if cast h2 (vb (pb i) (cast h1 a)) = x then 1 else 0
        else 0
      else 0

def Op.blocks {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    {ι : Type} (b : (Arr S (fixed ι)).El) (s : Set ι) : Op S K G :=
  let jA := (repStage S).joint (repStage (fixed ι))
  let α := (GermKit.support_le (ShelfModel.Stage.le_joint_left (repStage S) (repStage (fixed ι)))).choose
  let β := (GermKit.support_le (ShelfModel.Stage.le_joint_right (repStage S) (repStage (fixed ι)))).choose
  let db := (GermKit.fiberEquiv (Arr S (fixed ι))) b
  let hb := GermKit.exists_pay (show GermKit.tok db.1 = GermKit.g jA (fun i => α i → β i) from
    db.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  let rb := hb.choose
  let vb := hb.choose_spec.choose
  let uDec := opIdxDecSeq S
  let pD := Reidx.grow (ShelfModel.Stage.le_joint_left uDec.1.stage rb.stage)
  let pb := Reidx.grow (ShelfModel.Stage.le_joint_right uDec.1.stage rb.stage)
  opPay (uDec.1.comp pD) fun i =>
    letI : DecidableEq (repSeq S (uDec.1 (pD i))) := uDec.2 (pD i)
    Matrix.diagonal fun a =>
      if h1 : repSeq S (uDec.1 (pD i)) = α (rb (pb i)) then
        if h2 : β (rb (pb i)) = ι then
          if cast h2 (vb (pb i) (cast h1 a)) ∈ s then 1 else 0
        else 0
      else 0

def Op.inflate {T S : Obj.{0}} [HIdx T] {K G : Type} [Field K] [Group G]
    (p : Pas.HP T S) (A : Op S K G) : Op T K G :=
  let jP := (repStage T).joint (repStage S)
  let α := (GermKit.support_le (ShelfModel.Stage.le_joint_left (repStage T) (repStage S))).choose
  let β := (GermKit.support_le (ShelfModel.Stage.le_joint_right (repStage T) (repStage S))).choose
  let dp := (GermKit.fiberEquiv (objOfSeq jP fun i => Pas.Port (α i) (β i))) p
  let hp := GermKit.exists_pay (show GermKit.tok dp.1 = GermKit.g jP (fun i => Pas.Port (α i) (β i)) from
    dp.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  let rp := hp.choose
  let vp := hp.choose_spec.choose
  let uA := opUnpack A
  let uDec := opIdxDecSeq T
  let pD := Reidx.grow ((ShelfModel.Stage.le_joint_left uDec.1.stage rp.stage).trans (ShelfModel.Stage.le_joint_left (uDec.1.stage.joint rp.stage) uA.1.stage))
  let pp := Reidx.grow ((ShelfModel.Stage.le_joint_right uDec.1.stage rp.stage).trans (ShelfModel.Stage.le_joint_left (uDec.1.stage.joint rp.stage) uA.1.stage))
  let pA := Reidx.grow (ShelfModel.Stage.le_joint_right (uDec.1.stage.joint rp.stage) uA.1.stage)
  opPay (uDec.1.comp pD) fun i =>
    letI : DecidableEq (repSeq T (uDec.1 (pD i))) := uDec.2 (pD i)
    fun a b =>
      if h1 : repSeq T (uDec.1 (pD i)) = α (rp (pp i)) then
        if h2 : β (rp (pp i)) = repSeq S (uA.1 (pA i)) then
          uA.2 (pA i) (cast h2 ((vp (pp i)).proj (cast h1 a)))
            (cast h2 ((vp (pp i)).proj (cast h1 b)))
        else 0
      else 0

structure Room (S : Obj.{0}) (n : HNat) : Prop where
  dyadic : PowTwo (hcard S)
  large : ∀ k : ℕ, hyRel2 (· ≤ ·) (hyLift1 (fun m : ℕ => m ^ k) n) (hcard S)

structure Spectator where
  S : Obj.{0}
  n : HNat
  idx : HIdx S
  ne : Nonempty S
  fits : Fits S n
  room : Room S n

structure Script where
  K : Type
  field : Field K
  numberField : NumberField K
  galois : IsGalois ℚ K
  S : Obj.{0}
  n : HNat
  idx : HIdx S
  ne : Nonempty S
  fits : Fits S n

def qExponent (n : HNat) (p : Nat.Primes) : ℝ →+ HInt :=
  Classical.epsilon fun f => ∀ d : ℝ,
    HasSt (hintToReal (f d) / hnatToReal n) (d / Real.log p.val)

def qScalar {K : Type} [Field K] (n : HNat) (p : Nat.Primes) (d : ℝ) : Hy K :=
  hpowInt K (std (p.val : K)) (qExponent n p d)

def Op.qpow {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (n : HNat) (p : Nat.Primes) (d : ℝ) : Op S K G :=
  Op.scalar (qScalar n p d)

def Op.DivAt {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (n : HNat) {p : Nat.Primes} (v : FinEmb K p) (d : ℝ) (A : Op S K G) : Prop :=
  Op.IntegralAt v (Op.mul (Op.qpow n p (-d)) A)

/-! ## Parameters (Base.lean — transparent!) -/

structure Param where
  t : ℕ
  t_big : Real.exp 1e100 ≤ t

def large : Filter Param := comap Param.t atTop

namespace Param

def a : ℕ := 200
def A : ℕ := 2000
def C : ℕ := 20000000
def B : ℕ := 200000000

def pow2Aux (n : ℕ) : { x : ℕ // x = 2 ^ n } := ⟨2 ^ n, rfl⟩

def r (u : Param) : ℕ := (pow2Aux u.t).val
def X (u : Param) : ℝ := u.r
def P (u : Param) : ℝ := u.X ^ 100
def h (u : Param) : ℝ := Real.log u.X
def L (u : Param) : ℝ := u.h * 100
def D (u : Param) : ℕ := (pow2Aux ((100 * B) * u.t)).val
def d (u : Param) : ℕ := (pow2Aux (10000 * u.t)).val
def W (u : Param) : ℕ := (pow2Aux (6000100 * u.t)).val
def cap (u : Param) : ℕ := (pow2Aux ((100 * A) * u.t)).val
def dF (u : Param) : ℕ := u.r ^ 5

instance (u : Param) : NeZero u.r := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.D := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.d := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.W := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.cap := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.dF := ⟨pow_ne_zero _ (NeZero.ne _)⟩

abbrev Γ (u : Param) := ZMod u.D × ZMod u.D
abbrev Box (u : Param) := Fin u.d → Fin u.W
abbrev Index (u : Param) := Option (Fin u.cap)

def lvl (u : Param) : u.Index → ℕ
  | none => u.dF
  | some _ => u.D

def allowance (u : Param) : u.Index → ℝ
  | none => u.X ^ 22
  | some _ => 1 / u.X ^ (50 * B)

def g (u : Param) : ℝ := Real.log (Nat.card u.Γ)
def C0 : ℝ := 1e20
def r0 : ℝ := 64 * C0
def fog (u : Param) : ℝ := 1 / u.L ^ (0.05 : ℝ)

lemma L_pos (u : Param) : 0 < u.L := by
  have ht : (1 : ℝ) < u.t := lt_of_lt_of_le (by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    exact h1.trans_le (Real.exp_le_exp.mpr (by norm_num))) u.t_big
  have hr : 1 < u.r := by
    change 1 < 2 ^ u.t
    have ht0 : 0 < u.t := by exact_mod_cast (zero_lt_one.trans ht)
    exact one_lt_pow₀ (by decide) ht0.ne'
  have hx : 1 < u.X := by
    change (1 : ℝ) < (u.r : ℝ)
    exact_mod_cast hr
  exact mul_pos (Real.log_pos hx) (by norm_num)

end Param

def IsEdge {u : Param} (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def tag {u : Param} (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (x : u.Box) (z : u.Γ) (b : Fin u.r) : u.Γ :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z

def horiz {u : Param} (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ :=
  ∑ i, (x i : ℤ) • q i

def upDySpec (x : ℝ) :
    { k : ℕ // (∃ l : ℕ, k = 2 ^ l) ∧ x ≤ k ∧ k ≤ 2 * max 1 x } :=
  Classical.choice <| by
    obtain ⟨l, _, h₂⟩ := exists_nat_pow_near (le_max_left 1 x) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨⟨2 ^ (l + 1), ⟨l + 1, rfl⟩, ?_, ?_⟩⟩
    · push_cast
      exact (le_max_right ..).trans h₂.le
    · push_cast
      rw [pow_succ']
      gcongr

def upDy (x : ℝ) : ℕ := (upDySpec x).val
def dyLen (n : HNat) (x : ℝ) : HNat := hyLift1 (fun m : ℕ => upDy ((m : ℝ) * x)) n

def scale (q : ℚ) : ℝ := Real.exp q

lemma scale_pos (q : ℚ) : 0 < scale q := Real.exp_pos _

/-! ## TapeBits, Gates, Registers, Chambers, Meters (Flags.*) -/

abbrev TapeBits := ℕ → Bool

def Agree (I : Set ℕ) (x y : TapeBits) : Prop := ∀ i ∈ I, x i = y i
def DependsOn {α : Type*} (f : TapeBits → α) (I : Set ℕ) : Prop :=
  ∀ ⦃x y⦄, Agree I x y → f x = f y

structure Based (f : TapeBits → TapeBits) (I : Set ℕ) : Prop where
  out (w) {i} : i ∉ I → f w i = w i
  agree ⦃x y⦄ : Agree I x y → Agree I (f x) (f y)

structure Gate where
  perm : Equiv.Perm TapeBits
  finite : ∃ I : Finset ℕ, Based perm I

instance : CoeFun Gate (fun _ => TapeBits → TapeBits) := ⟨fun g => g.perm⟩

def Gate.On (g : Gate) (I : Set ℕ) : Prop := Based g I

instance : One Gate :=
  ⟨⟨Equiv.refl _, ⟨∅, ⟨fun _ _ _ => rfl, fun _ _ _ _ h => absurd h (Finset.notMem_empty _)⟩⟩⟩⟩

instance : Mul Gate := ⟨fun g h => ⟨g.perm.trans h.perm, by
  obtain ⟨Ig, hg⟩ := g.finite
  obtain ⟨Ih, hh⟩ := h.finite
  refine ⟨Ig ∪ Ih, ?_, ?_⟩
  · intro w i hi
    have h1 : i ∉ (Ig : Set ℕ) := fun m => hi (Finset.mem_union_left _ m)
    have h2 : i ∉ (Ih : Set ℕ) := fun m => hi (Finset.mem_union_right _ m)
    change h.perm (g.perm w) i = w i
    rw [hh.out _ h2, hg.out _ h1]
  · intro x y hxy i hi
    by_cases h1 : i ∈ (Ih : Set ℕ)
    · apply hh.agree ?_ i h1
      intro j hj
      by_cases h2 : j ∈ (Ig : Set ℕ)
      · exact hg.agree (fun k hk => hxy k (Finset.mem_union_left _ hk)) j h2
      · rw [hg.out _ h2, hg.out _ h2]
        exact hxy j (Finset.mem_union_right _ hj)
    · change h.perm (g.perm x) i = h.perm (g.perm y) i
      rw [hh.out _ h1, hh.out _ h1]
      have h2 : i ∈ (Ig : Set ℕ) := (Finset.mem_union.mp hi).resolve_right h1
      exact hg.agree (fun k hk => hxy k (Finset.mem_union_left _ hk)) i h2⟩⟩

instance : Inv Gate := ⟨fun g => ⟨g.perm.symm, by
  obtain ⟨I, hg⟩ := g.finite
  have hout : ∀ w i, i ∉ (I : Set ℕ) → g.perm.symm w i = w i := fun w i hi => by
    have e := hg.out (g.perm.symm w) hi
    simpa using e.symm
  let restr : (I → Bool) → (I → Bool) := fun f k =>
    g.perm (fun j => if hj : j ∈ I then f ⟨j, hj⟩ else false) k.1
  have hrestr_eq : ∀ (w : TapeBits) (k : I),
      g.perm w k.1 = restr (fun j => w j.1) k := fun w k =>
    hg.agree (fun j hj => by
      change w j = if h : j ∈ I then w j else false
      have hj' : j ∈ I := Finset.mem_coe.mp hj
      simp only [hj', ↓reduceDIte]) k.1 k.2
  have hinj : Function.Injective restr := by
    intro f1 f2 h
    let w1 : TapeBits := fun j => if hj : j ∈ I then f1 ⟨j, hj⟩ else false
    let w2 : TapeBits := fun j => if hj : j ∈ I then f2 ⟨j, hj⟩ else false
    have hgw : g.perm w1 = g.perm w2 := funext fun j => by
      by_cases hj : j ∈ I
      · exact congrFun h ⟨j, hj⟩
      · rw [hg.out w1 hj, hg.out w2 hj]; simp [w1, w2, hj]
    have hw : w1 = w2 := g.perm.injective hgw
    funext ⟨j, hj⟩
    have := congrFun hw j
    simpa [w1, w2, hj] using this
  have hsurj : Function.Surjective restr := Finite.injective_iff_surjective.mp hinj
  refine ⟨I, hout, fun x y hxy => ?_⟩
  obtain ⟨fx, hfx⟩ := hsurj (fun k => x k.1)
  obtain ⟨fy, hfy⟩ := hsurj (fun k => y k.1)
  have hfxy : fx = fy := by
    apply hinj
    rw [hfx, hfy]
    funext ⟨j, hj⟩
    exact hxy j hj
  have hx_eq : ∀ k : I, g.perm.symm x k.1 = fx k := fun k => by
    let gx : ↥I → Bool := fun j => g.perm.symm x j.1
    have h1 : restr gx = restr fx := by
      rw [hfx]
      funext j
      rw [← hrestr_eq (g.perm.symm x) j]
      exact congrFun (g.perm.apply_symm_apply x) j.1
    exact congrFun (hinj h1) k
  have hy_eq : ∀ k : I, g.perm.symm y k.1 = fy k := fun k => by
    let gy : ↥I → Bool := fun j => g.perm.symm y j.1
    have h1 : restr gy = restr fy := by
      rw [hfy]
      funext j
      rw [← hrestr_eq (g.perm.symm y) j]
      exact congrFun (g.perm.apply_symm_apply y) j.1
    exact congrFun (hinj h1) k
  intro i hi
  rw [hx_eq ⟨i, hi⟩, hy_eq ⟨i, hi⟩, hfxy]⟩⟩

lemma Gate.ext {a b : Gate} (h : a.perm = b.perm) : a = b := by
  cases a; cases b; cases h; rfl

def gateGroup : Group Gate where
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc a b c := Gate.ext (Equiv.ext fun _ => rfl)
  one_mul a := Gate.ext (Equiv.ext fun _ => rfl)
  mul_one a := Gate.ext (Equiv.ext fun _ => rfl)
  inv_mul_cancel a := Gate.ext (Equiv.ext fun x => a.perm.apply_symm_apply x)

instance : Group Gate := gateGroup

abbrev Vec := ℕ →₀ ℝ

def varianceBits (a : Vec) : ℝ := Real.log 2 * ∑ i ∈ a.support, (a i) ^ 2
def ones (S : Finset ℕ) : Vec := ∑ i ∈ S, Finsupp.single i (1 : ℝ)

structure Chamber where
  gate : Gate
  vec : Vec

structure Chamber.On (z : Chamber) (I : Set ℕ) : Prop where
  gate : z.gate.On I
  support : ↑z.vec.support ⊆ I

abbrev GateAction (L : Type*) [RankLat L] := Gate →* RIso L L

def gateAct {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) : X → X :=
  push (ρ g)

structure Meter (X : Type*) [Flags X] where
  action : GateAction (Obj X)
  dial : Vec → X
  dial_zero : dial 0 = 0
  dial_dist_sq (a b) : dist (dial a) (dial b) ^ 2 = rate X * varianceBits (a - b)
  dial_law (a) : displ 0 (dial a) =
    ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits a).toNNReal
  pos (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree S x y ↔ Agree T (g x) (g y)) →
      gateAct action g (dial (ones S)) = dial (ones T)
  neg (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree (S : Set ℕ)ᶜ x y ↔ Agree (T : Set ℕ)ᶜ (g x) (g y)) →
      gateAct action g (dial (-ones S)) = dial (-ones T)

def Presents {α : Type*} (r : TapeBits → α) (g : Gate) (S : Finset ℕ) : Prop :=
  ∀ x y, Agree S x y ↔ r (g x) = r (g y)

def reading {α : Type*} (r : TapeBits → α) : Chamber :=
  if h : ∃ g S, Presents r g S ∧
      ∀ I, DependsOn r I → Chamber.On ⟨g, ones S⟩ I then
    ⟨h.choose, ones h.choose_spec.choose⟩
  else ⟨1, 0⟩

namespace Meter
variable {X : Type*} [Flags X] (m : Meter X)

abbrev act : Gate → X → X := gateAct m.action
def eval (z : Chamber) : X := m.act z.gate (m.dial z.vec)
def read {α : Type*} (r : TapeBits → α) : X := m.eval (reading r)
def Ch (I : Set ℕ) (x : X) : Prop := ∃ c : Chamber, c.On I ∧ m.eval c = x

def Tensor : Prop :=
  ∀ ⦃I J : Set ℕ⦄, Disjoint I J →
  ∀ ⦃x x' y y' : Chamber⦄, x.On I → x'.On I → y.On J → y'.On J →
    dist (cadd (m.eval x) (m.eval y)) (cadd (m.eval x') (m.eval y')) ^ 2 =
      dist (m.eval x) (m.eval x') ^ 2 + dist (m.eval y) (m.eval y') ^ 2

def f (u : Param) {α : Type*} (r : TapeBits → α) : X :=
  dil (Real.sqrt u.g) (m.read r)

end Meter

structure Reg (α : Type*) where
  bits : Finset ℕ
  toFun : TapeBits → α
  dep : DependsOn toFun bits
  code : α ≃ (bits → Bool)
  code_eq : ∀ w (i : bits), code (toFun w) i = w i.1

def Reg.put {α : Type*} (r : Reg α) (w : TapeBits) (a : α) : TapeBits :=
  fun i => if h : i ∈ r.bits then r.code a ⟨i, h⟩ else w i

lemma Reg.put_apply {α : Type*} (r : Reg α) (w : TapeBits) (a : α) :
    r.toFun (r.put w a) = a :=
  r.code.injective (funext fun i => by rw [r.code_eq]; exact dite_eq_left i.2)

def Reg.gate {α : Type*} (r : Reg α) (e : Equiv.Perm α) : Gate :=
  ⟨{ toFun := fun w => r.put w (e (r.toFun w))
     invFun := fun w => r.put w (e.symm (r.toFun w))
     left_inv := fun w => funext fun i => by
       by_cases hi : i ∈ r.bits
       · simp only [Reg.put, dite_eq_left hi, r.put_apply, e.symm_apply_apply, r.code_eq]
       · simp only [Reg.put, dite_eq_right hi]
     right_inv := fun w => funext fun i => by
       by_cases hi : i ∈ r.bits
       · simp only [Reg.put, dite_eq_left hi, r.put_apply, e.apply_symm_apply, r.code_eq]
       · simp only [Reg.put, dite_eq_right hi] },
   ⟨r.bits, fun w i hi => dite_eq_right hi, fun x y hxy i hi => by
     have hi' : i ∈ r.bits := Finset.mem_coe.mp hi
     change r.put x (e (r.toFun x)) i = r.put y (e (r.toFun y)) i
     rw [Reg.put, Reg.put, dite_eq_left hi', dite_eq_left hi', r.dep hxy]⟩⟩

/-! ## Slot Menus, Target Menu, and Layout -/

structure Menu where
  carrier : Set Stamp
  reserved (n : ℕ) : Stamp.long n ∈ carrier

instance : LE Menu := ⟨fun M N => M.carrier ⊆ N.carrier⟩
instance : Membership Stamp Menu := ⟨fun M s => s ∈ M.carrier⟩

def Menu.top : Menu := ⟨Set.univ, fun _ => Set.mem_univ _⟩

def actSlot (q : ℚ) : Stamp where
  a := scale q
  b := scale q * Real.exp 0.1
  a_pos := scale_pos q
  a_lt_b := lt_mul_of_one_lt_right (scale_pos q) (Real.one_lt_exp_iff.mpr (by norm_num))
  t := scale q
  t_pos := scale_pos q
  b_le := by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (scale_pos q).le
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    exact le_trans (by norm_num : (0.1 : ℝ) ≤ 1 - 2⁻¹)
      (Real.one_sub_inv_le_log_of_pos (by norm_num))

def thinSlot (q : ℚ) (f : ℚ) (hf : 0 < f) : Stamp :=
  { actSlot q with
    t := scale q * f
    t_pos := mul_pos (scale_pos q) (by exact_mod_cast hf) }

def targetMenu : Menu where
  carrier := (Set.range fun p : ℚ × {f : ℚ // 0 < f} => thinSlot p.1 p.2.val p.2.prop) ∪
    Set.range Stamp.long
  reserved n := Or.inr ⟨n, rfl⟩

structure Layout (u : Param) (M : Type) where
  y : Reg u.Γ
  mark : Reg M
  disj : Disjoint y.bits mark.bits

def Layout.bits {u : Param} {M : Type} (l : Layout u M) : Finset ℕ :=
  l.y.bits ∪ l.mark.bits

def Reg.prod {α β : Type*} (a : Reg α) (b : Reg β) (hd : Disjoint a.bits b.bits) : Reg (α × β) where
  bits := a.bits ∪ b.bits
  toFun w := (a.toFun w, b.toFun w)
  dep _ _ h := Prod.ext
    (a.dep fun i hi => h i (Finset.mem_union_left _ hi))
    (b.dep fun i hi => h i (Finset.mem_union_right _ hi))
  code :=
    { toFun := fun p i =>
        if h : i.1 ∈ a.bits then a.code p.1 ⟨i.1, h⟩
        else b.code p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
      invFun := fun f =>
        (a.code.symm fun i => f ⟨i.1, Finset.mem_union_left _ i.2⟩,
         b.code.symm fun i => f ⟨i.1, Finset.mem_union_right _ i.2⟩)
      left_inv := fun p => Prod.ext
        (a.code.injective (funext fun i => by
          simp only [Equiv.apply_symm_apply, dite_eq_left i.2]))
        (b.code.injective (funext fun i => by
          have hna : i.1 ∉ a.bits := Finset.disjoint_right.mp hd i.2
          simp only [Equiv.apply_symm_apply, dite_eq_right hna]))
      right_inv := fun f => funext fun i => by
        by_cases ha : i.1 ∈ a.bits
        · simp only [dite_eq_left ha, Equiv.apply_symm_apply]
        · simp only [dite_eq_right ha, Equiv.apply_symm_apply] }
  code_eq w i := by
    by_cases ha : i.1 ∈ a.bits
    · show (if h : i.1 ∈ a.bits then a.code (a.toFun w) ⟨i.1, h⟩ else b.code (b.toFun w) ⟨i.1, _⟩) = w i.1
      rw [dite_eq_left ha, a.code_eq]
    · show (if h : i.1 ∈ a.bits then a.code (a.toFun w) ⟨i.1, h⟩ else b.code (b.toFun w) ⟨i.1, _⟩) = w i.1
      rw [dite_eq_right ha, b.code_eq]

def Layout.shift {u : Param} {M : Type} (l : Layout u M) (f : M → u.Γ) : Gate :=
  (l.y.prod l.mark l.disj).gate
    { toFun := fun p => (p.1 - f p.2, p.2)
      invFun := fun p => (p.1 + f p.2, p.2)
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp }

def Balanced {α : Type*} (r : TapeBits → α) : Prop :=
  ∃ reg : Reg α, ∀ w, reg.toFun w = r w

def Op.OnPort {S A : Obj.{0}} {K G : Type} [Field K] (p : Pas.HP S A) (f : Op S K G) : Prop :=
  let jP := (repStage S).joint (repStage A)
  let α := (GermKit.support_le (ShelfModel.Stage.le_joint_left (repStage S) (repStage A))).choose
  let β := (GermKit.support_le (ShelfModel.Stage.le_joint_right (repStage S) (repStage A))).choose
  let dp := (GermKit.fiberEquiv (objOfSeq jP fun i => Pas.Port (α i) (β i))) p
  let hp := GermKit.exists_pay (show GermKit.tok dp.1 = GermKit.g jP (fun i => Pas.Port (α i) (β i)) from
    dp.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  let rp := hp.choose
  let vp := hp.choose_spec.choose
  let uf := opUnpack f
  let k := uf.1.stage.joint rp.stage
  let pf := Reidx.grow (ShelfModel.Stage.le_joint_left uf.1.stage rp.stage)
  let pp := Reidx.grow (ShelfModel.Stage.le_joint_right uf.1.stage rp.stage)
  ∀ᶠ i in base k, ∀ (a b : repSeq S (uf.1 (pf i))) (g : G),
    (uf.2 (pf i) a b).coeff g ≠ 0 →
      ∀ (h : repSeq S (uf.1 (pf i)) = α (rp (pp i))),
        (vp (pp i)).proj (cast h a) = (vp (pp i)).proj (cast h b)

def tilt (N : ℕ) (i : Fin N) : ℝ := -(Param.r0 * (i.val : ℝ) / (N : ℝ))

def bucketStd (N : ℕ) [NeZero N] (k : ℕ) (j : Fin k) : Fin N :=
  ⟨j.val * N / k, by
    have hk : 0 < k := Fin.pos j
    rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm N k]
    exact Nat.mul_lt_mul_of_pos_right j.isLt (NeZero.pos _)⟩

def ArrFixed (S : Obj.{0}) (β : Type) : Obj.{0} :=
  objOfSeq (repStage S) fun i => repSeq S i → β

def Op.blocksFixed {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    {ι : Type} (b : (ArrFixed S ι).El) (s : Set ι) : Op S K G :=
  let db := (GermKit.fiberEquiv (ArrFixed S ι)) b
  let hb := GermKit.exists_pay (show GermKit.tok db.1 = GermKit.g (repStage S) (fun i => repSeq S i → ι) from
    db.2.trans (by dsimp only [ArrFixed, objOfSeq]; exact (GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  let rb := hb.choose
  let vb := hb.choose_spec.choose
  let uDec := opIdxDecSeq S
  let pD := Reidx.grow (ShelfModel.Stage.le_joint_left uDec.1.stage rb.stage)
  let pb := Reidx.grow (ShelfModel.Stage.le_joint_right uDec.1.stage rb.stage)
  opPay (uDec.1.comp pD) fun i =>
    letI : DecidableEq (repSeq S (uDec.1 (pD i))) := uDec.2 (pD i)
    Matrix.diagonal fun a =>
      if h1 : repSeq S (uDec.1 (pD i)) = repSeq S (rb (pb i)) then
        if vb (pb i) (cast h1 a) ∈ s then 1 else 0
      else 0

def labelMap {S : Obj.{0}} (N : ℕ) [NeZero N] (k : HNat) (p : Pas.HP S (HFin k)) :
    (ArrFixed S (Fin N)).El :=
  let jk := (GermKit.g_surj _ (hyEquivG ℕ k)).choose
  let xk := (GermKit.g_surj _ (hyEquivG ℕ k)).choose_spec.choose
  let jP := (repStage S).joint (repStage (HFin k))
  let α := (GermKit.support_le (ShelfModel.Stage.le_joint_left (repStage S) (repStage (HFin k)))).choose
  let β := (GermKit.support_le (ShelfModel.Stage.le_joint_right (repStage S) (repStage (HFin k)))).choose
  let dp := (GermKit.fiberEquiv (objOfSeq jP fun i => Pas.Port (α i) (β i))) p
  let hp := GermKit.exists_pay (show GermKit.tok dp.1 = GermKit.g jP (fun i => Pas.Port (α i) (β i)) from
    dp.2.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _))
  let rp := hp.choose
  let vp := hp.choose_spec.choose
  let rS : Reidx (repStage S) :=
    (Reidx.grow (ShelfModel.Stage.le_joint_left (repStage S) (repStage (HFin k)))).comp (Reidx.grow rp.le)
  let rK := Reidx.grow (ShelfModel.Stage.le_joint_left rp.stage jk)
  let rk := Reidx.grow (ShelfModel.Stage.le_joint_right rp.stage jk)
  let rSF : Reidx (repStage S) := rS.comp rK
  (GermKit.fiberEquiv (ArrFixed S (Fin N))).symm ⟨GermKit.pay rSF.stage fun i x =>
    if h1 : repSeq S (rSF i) = α (rp (rK i)) then
      if h2 : β (rp (rK i)) = Fin (xk (rk i)) then
        bucketStd N (xk (rk i)) (cast h2 ((vp (rK i)).proj (cast h1 x)))
      else ⟨0, NeZero.pos N⟩
    else ⟨0, NeZero.pos N⟩, by
    change GermKit.tok (GermKit.pay rSF.stage _) =
      GermKit.image (objOfSeq (repStage S) fun i => repSeq S i → Fin N)
    rw [GermKit.tok_pay]
    have himg : GermKit.image (objOfSeq (repStage S) fun i => repSeq S i → Fin N) =
        GermKit.g (repStage S) (fun i => repSeq S i → Fin N) :=
      (GermKit.imageEquiv (Type 0)).apply_symm_apply _
    rw [himg]
    exact GermKit.g_reidx rSF (fun i => repSeq S i → Fin N)⟩

end Conjectures.Bsd.ShaFaithfulV3
