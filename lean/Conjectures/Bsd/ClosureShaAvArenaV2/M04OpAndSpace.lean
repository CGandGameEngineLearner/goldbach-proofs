import Conjectures.Bsd.ClosureShaAvArenaV2.M03PasAndFlags

/-!
Verbatim pure-germ port of ShaFiniteness Op, Space, Script, Branch, and Gauge layers:
  - OAI.NumberTheory.ShaFiniteness.Op.{Basic, Port, Script, Space}
  - OAI.NumberTheory.ShaFiniteness.Branch
  - OAI.NumberTheory.ShaFiniteness.Gauge.Basic
  - OAI.NumberTheory.ShaFiniteness.Arch.Test (Op.control)

Note: upstream qExponent uses Classical.epsilon verbatim from Op/Script.lean.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2

open Conjectures.Bsd.ShaAvCoarseV1
open NSA NSA.GermKit Pas Growth ShelfModel

/-- Spectator size requirement: log size infinitesimal compared with precision. -/
class Fits (S : Obj.{0}) (n : Hy ℕ) : Prop where
  large : Much 2 (1 : Hy ℝ) (hnatToReal n)
  small : Much 2 (hlog (hnatToReal (hcard S))) (hnatToReal n)

def opObj (S : Obj.{0}) (K G : Type) [Field K] : Obj.{0} :=
  HMatrix S S (MonoidAlgebra K G)

abbrev Op (S : Obj.{0}) (K G : Type) [Field K] := (opObj S K G).El

namespace Op

variable {S A : Obj.{0}} {K G : Type} [Field K]

/-- Internal coefficient extraction (pure-germ realization of ★((A i j).coeff g)). -/
def coeff (M : Op S K G) (i j : S) (g : Hy G) : Hy K := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : S.token = NSA.GermKit.g s α := ps.choose_spec.choose_spec
  have hM : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS]; rfl
  let pm := exists_pay ((tok_payload M).trans hM)
  let rm := pm.choose
  let mv := pm.choose_spec.choose
  let pi := exists_pay ((tok_payload i).trans (hS.trans (g_reidx rm α).symm))
  let ri := pi.choose
  let iv := pi.choose_spec.choose
  let pj := exists_pay ((tok_payload j).trans (hS.trans (g_reidx (rm.comp ri) α).symm))
  let rj := pj.choose
  let jv := pj.choose_spec.choose
  let pg := g_surj G (germEquiv G g)
  let sg := pg.choose
  let gv := pg.choose_spec.choose
  let rtot := (rm.comp (ri.comp rj)).stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left (rm.comp (ri.comp rj)).stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right (rm.comp (ri.comp rj)).stage sg)
  exact germ rtot (fun k => (mv (ri (rj (r1 k))) (iv (rj (r1 k))) (jv (r1 k))).coeff (gv (r2 k)))

/-- Pure-germ predicate lifting over Op S K G. -/
private def opPred (M : Op S K G) (p : ∀ {α : Type}, Matrix α α (MonoidAlgebra K G) → Prop) : Prop := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : S.token = NSA.GermKit.g s α := ps.choose_spec.choose_spec
  have hM : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS]; rfl
  let pm := exists_pay ((tok_payload M).trans hM)
  exact ∀ᶠ k in base pm.choose.stage, p (pm.choose_spec.choose k)

/-- Integral at all finite places. -/
def Integral (M : Op S K G) : Prop :=
  opPred M (fun A => ∀ i j g, IsIntegral ℤ ((A i j).coeff g))

/-- Integral at one finite place. -/
def IntegralAt {p : Nat.Primes} (v : FinEmb K p) (M : Op S K G) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  opPred M (fun A => ∀ i j g, ‖v ((A i j).coeff g)‖ ≤ 1)

/-- Least nonnegative log house bound. -/
def logHouse [NumberField K] (M : Op S K G) : Hy ℝ := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : S.token = NSA.GermKit.g s α := ps.choose_spec.choose_spec
  have hM : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS]; rfl
  let pm := exists_pay ((tok_payload M).trans hM)
  exact germ pm.choose.stage (fun k =>
    sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((pm.choose_spec.choose k i j).coeff g)‖ ≤ Real.exp c})

def cost [NumberField K] (n : Hy ℕ) (M : Op S K G) : ℝ :=
  sts (M.logHouse / hnatToReal n)

/-- All gate coefficients supported on a given standard set. -/
def Supported (M : Op S K G) (t : Set G) : Prop :=
  opPred M (fun A => ∀ i j g, (A i j).coeff g ≠ 0 → g ∈ t)

def FiniteSupport (M : Op S K G) : Prop := ∃ t : Set G, t.Finite ∧ M.Supported t

structure Good [NumberField K] (n : Hy ℕ) (M : Op S K G) : Prop where
  supp : M.FiniteSupport
  integral : M.Integral
  bound : Grow 2 M.logHouse (hnatToReal n)

structure Local {p : Nat.Primes} (v : FinEmb K p) (M : Op S K G) : Prop where
  supp : M.FiniteSupport
  integral : M.IntegralAt v

/-- No gates. -/
def Pure [Group G] (M : Op S K G) : Prop := M.Supported {1}

/-- Internal embedding of a standard/hyperfinite matrix into Op. -/
def ofMatrix [Group G] (M : HMatrix S S K) : Op S K G := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : S.token = NSA.GermKit.g s α := ps.choose_spec.choose_spec
  have hIn : (HMatrix S S K).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hS]; rfl
  have hOut : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS]; rfl
  let pm := exists_pay ((tok_payload M).trans hIn)
  let r := pm.choose
  let mv := pm.choose_spec.choose
  let d := pay r.stage (fun k => (mv k).map (MonoidAlgebra.single (1 : G)))
  have hd : tok d = (opObj S K G).token := (tok_pay ..).trans (by
    change NSA.GermKit.g r.stage (fun k => Matrix (α (r k)) (α (r k)) (MonoidAlgebra K G)) = _
    rw [g_reidx r (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)), hOut])
  exact fromPayload _ d hd

/-- Internal rank for pure operators. -/
def rawRank [HIdx S] [Group G] (M : Op S K G) : Hy ℕ := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : S.token = NSA.GermKit.g s α := ps.choose_spec.choose_spec
  have hF : (FintObj S).token = NSA.GermKit.g s (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hS]; rfl
  have hM : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS]; rfl
  let pf := exists_pay ((tok_payload (inferInstance : HIdx S).idxFin).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let pm := exists_pay ((tok_payload M).trans (hM.trans (g_reidx rf _).symm))
  let rm := pm.choose
  let mv := pm.choose_spec.choose
  exact germ rm.stage (fun k =>
    letI := fv (rm k)
    ((mv k).map (fun a => a.coeff 1)).rank)

/-- Relative rank for pure operators (standard part). -/
def rank [HIdx S] [Group G] (M : Op S K G) : ℝ :=
  sts (hnatToReal M.rawRank / hnatToReal (hcard S))

/-- Internal diagonal helper using HIdx on S. -/
private def diagOp [hS : HIdx S] [Group G]
    (f : ∀ {α : Type}, α → MonoidAlgebra K G) : Op S K G := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have htok : S.token = NSA.GermKit.g s α := ps.choose_spec.choose_spec
  have hF : (FintObj S).token = NSA.GermKit.g s (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, htok]; rfl
  have hD : (DecEqObj S).token = NSA.GermKit.g s (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, htok]; rfl
  have hM : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, htok]; rfl
  let pf := exists_pay ((tok_payload hS.idxFin).trans hF)
  let rf := pf.choose
  let pd := exists_pay ((tok_payload hS.idxDec).trans (hD.trans (g_reidx rf _).symm))
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let r1 := rf.comp rd
  let d := pay r1.stage (fun k =>
    letI := dv k
    Matrix.diagonal (fun i : α (r1 k) => f i))
  have hd : tok d = (opObj S K G).token := (tok_pay ..).trans (by
    change NSA.GermKit.g rd.stage (fun k => Matrix (α (rf (rd k))) (α (rf (rd k))) (MonoidAlgebra K G)) = _
    rw [g_reidx rd (fun k => Matrix (α (rf k)) (α (rf k)) (MonoidAlgebra K G)),
      g_reidx rf (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)), hM])
  exact fromPayload _ d hd

def scalar [hS : HIdx S] [Group G] (x : Hy K) : Op S K G := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have htok : S.token = NSA.GermKit.g s α := ps.choose_spec.choose_spec
  have hD : (DecEqObj S).token = NSA.GermKit.g s (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, htok]; rfl
  have hM : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, htok]; rfl
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let px := g_surj K (germEquiv K x)
  let sx := px.choose
  let xv := px.choose_spec.choose
  let rtot := rd.stage.joint sx
  let r1 := Reidx.grow (Stage.le_joint_left rd.stage sx)
  let r2 := Reidx.grow (Stage.le_joint_right rd.stage sx)
  let d := pay rtot (fun k =>
    letI := dv (r1 k)
    Matrix.diagonal (fun _ : α (rd (r1 k)) => MonoidAlgebra.single (1 : G) (xv (r2 k))))
  have hd : tok d = (opObj S K G).token := (tok_pay ..).trans (by
    change NSA.GermKit.g r1.stage (fun k => Matrix (α (rd (r1 k))) (α (rd (r1 k))) (MonoidAlgebra K G)) = _
    rw [g_reidx r1 (fun k => Matrix (α (rd k)) (α (rd k)) (MonoidAlgebra K G)),
      g_reidx rd (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)), hM])
  exact fromPayload _ d hd

def gate [Group G] [HIdx S] (g₀ : G) : Op S K G :=
  diagOp (fun _ => MonoidAlgebra.single g₀ 1)

def mask [hS : HIdx S] [Group G] (p : IPred S) : Op S K G := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have htok : S.token = NSA.GermKit.g s α := ps.choose_spec.choose_spec
  have hD : (DecEqObj S).token = NSA.GermKit.g s (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, htok]; rfl
  have hP : (IPred S).token = NSA.GermKit.g s (fun k => α k → Prop) := by
    rw [IPred, Arr, obj₂, Obj.token_ofToken, htok]; rfl
  have hM : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, htok]; rfl
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let pp := exists_pay ((tok_payload p).trans (hP.trans (g_reidx rd _).symm))
  let rp := pp.choose
  let pv := pp.choose_spec.choose
  let r1 := rd.comp rp
  let d := pay r1.stage (fun k =>
    letI := dv (rp k)
    Matrix.diagonal (fun i => if pv k i then (1 : MonoidAlgebra K G) else 0))
  have hd : tok d = (opObj S K G).token := (tok_pay ..).trans (by
    change NSA.GermKit.g rp.stage (fun k => Matrix (α (rd (rp k))) (α (rd (rp k))) (MonoidAlgebra K G)) = _
    rw [g_reidx rp (fun k => Matrix (α (rd k)) (α (rd k)) (MonoidAlgebra K G)),
      g_reidx rd (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)), hM])
  exact fromPayload _ d hd

def control [hS : HIdx S] [Group G] (fn : Arr S (fixed G)) : Op S K G := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have htok : S.token = NSA.GermKit.g s α := ps.choose_spec.choose_spec
  have hD : (DecEqObj S).token = NSA.GermKit.g s (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, htok]; rfl
  have hF : (Arr S (fixed G)).token = NSA.GermKit.g s (fun k => α k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, htok]; rfl
  have hM : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, htok]; rfl
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let pf := exists_pay ((tok_payload fn).trans (hF.trans (g_reidx rd _).symm))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let r1 := rd.comp rf
  let d := pay r1.stage (fun k =>
    letI := dv (rf k)
    Matrix.diagonal (fun i => MonoidAlgebra.single (fv k i) (1 : K)))
  have hd : tok d = (opObj S K G).token := (tok_pay ..).trans (by
    change NSA.GermKit.g rf.stage (fun k => Matrix (α (rd (rf k))) (α (rd (rf k))) (MonoidAlgebra K G)) = _
    rw [g_reidx rf (fun k => Matrix (α (rd k)) (α (rd k)) (MonoidAlgebra K G)),
      g_reidx rd (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)), hM])
  exact fromPayload _ d hd

def inflate (x : HP S A) (M : Op A K G) : Op S K G := by
  classical
  let pt := obj_pair_tok S A
  let s := pt.choose
  let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hS : S.token = NSA.GermKit.g s α := pt.choose_spec.choose_spec.choose_spec.1
  have hA : A.token = NSA.GermKit.g s β := pt.choose_spec.choose_spec.choose_spec.2
  have hP : (HP S A).token = NSA.GermKit.g s (fun k => Port (α k) (β k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS, hA]; rfl
  have hMa : (opObj A K G).token = NSA.GermKit.g s (fun k => Matrix (β k) (β k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hA]; rfl
  have hMs : (opObj S K G).token = NSA.GermKit.g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS]; rfl
  let px := exists_pay ((tok_payload x).trans hP)
  let rx := px.choose
  let xv := px.choose_spec.choose
  let pm := exists_pay ((tok_payload M).trans (hMa.trans (g_reidx rx _).symm))
  let rm := pm.choose
  let mv := pm.choose_spec.choose
  let r1 := rx.comp rm
  let d := pay r1.stage (fun k => (xv (rm k)).infM (mv k))
  have hd : tok d = (opObj S K G).token := (tok_pay ..).trans (by
    change NSA.GermKit.g rm.stage (fun k => Matrix (α (rx (rm k))) (α (rx (rm k))) (MonoidAlgebra K G)) = _
    rw [g_reidx rm (fun k => Matrix (α (rx k)) (α (rx k)) (MonoidAlgebra K G)),
      g_reidx rx (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)), hMs])
  exact fromPayload _ d hd

/-- Internal ring instance on Op inherited directly from HMatrix I I R. -/
instance {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S] : Ring (Op S K G) :=
  show Ring (HMatrix S S (MonoidAlgebra K G)) from inferInstance

def Rat [NumberField K] [Group G] [HIdx S] (n : Hy ℕ) (M : Op S K G) : Prop :=
  ∃ x : Hy K, x ≠ 0 ∧ Good n (scalar (S := S) (G := G) x) ∧ Good n (scalar (S := S) (G := G) x * M)

/-- Upstream Script.qExponent verbatim (uses Classical.epsilon in upstream Op/Script.lean). -/
def qExponent (n : Hy ℕ) (p : Nat.Primes) : ℝ →+ Hy ℤ :=
  Classical.epsilon fun f => ∀ d : ℝ,
    HasSt (hintToReal (f d) / hnatToReal n) (d / Real.log p.val)

def qScalar (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) : Hy K :=
  hyMap₂ (fun (q : ℕ) (k : ℤ) => (q : K) ^ k) (std p.val) (qExponent n p d)

def qpow [Group G] [HIdx S] (n : Hy ℕ) (p : Nat.Primes) (d : ℝ) : Op S K G :=
  scalar (qScalar (K := K) n p d)

def DivAt [Group G] [HIdx S] (n : Hy ℕ) {p : Nat.Primes} (v : FinEmb K p) (d : ℝ) (M : Op S K G) : Prop :=
  Op.IntegralAt v (qpow (S := S) (G := G) n p (-d) * M)

end Op

/-! ## Spectator Sizes (ShaFiniteness.Op.Space) -/

def PowTwo (m : Hy ℕ) : Prop := ∃ k : Hy ℕ, m = hyMap (fun e : ℕ => 2 ^ e) k

structure SmallPort (A : Obj.{0}) (n : Hy ℕ) : Prop where
  dyadic : PowTwo (hcard A)
  small : ∃ k : ℕ, hcard A ≤ hyMap (fun m : ℕ => m ^ k) n

structure Room (S : Obj.{0}) (n : Hy ℕ) : Prop where
  dyadic : PowTwo (hcard S)
  large : ∀ k : ℕ, hyMap (fun m : ℕ => m ^ k) n ≤ hcard S

structure Spectator where
  S : Obj.{0}
  n : Hy ℕ
  idx : HIdx S
  ne : Nonempty S
  fits : Fits S n
  room : Room S n

/-! ## Structural Parameters and Folded Square Branches (Op.Script, Branch) -/

structure Script where
  K : Type
  field : Field K
  numberField : NumberField K
  galois : IsGalois ℚ K
  S : Obj.{0}
  n : Hy ℕ
  idx : HIdx S
  ne : Nonempty S
  fits : Fits S n

namespace Script

abbrev R (D : Script) : Type :=
  letI := D.field
  Op D.S D.K Gate

abbrev Br (D : Script) : Type :=
  letI := D.field
  letI := D.numberField
  Gal(D.K/ℚ)

def emb (D : Script) {q : Nat.Primes} (u : letI := D.field; FinEmb D.K q) (σ : D.Br) :
    letI := D.field; FinEmb D.K q :=
  letI := D.field
  u.comp σ

def Block (D : Script) {q : Nat.Primes} (u : letI := D.field; FinEmb D.K q) (σ τ : D.Br) : Prop :=
  letI := D.field
  letI := D.numberField
  IsInertia u (σ * τ⁻¹)

abbrev Bop (D : Script) : Type := D.Br → D.R

def Bop.Local {D : Script} (T : D.Bop) {q : Nat.Primes}
    (u : letI := D.field; FinEmb D.K q) : Prop :=
  letI := D.field
  ∀ σ, Op.Local (D.emb u σ) (T σ)

def Bop.BlockConst {D : Script} (T : D.Bop) {q : Nat.Primes}
    (u : letI := D.field; FinEmb D.K q) : Prop :=
  ∀ σ τ, D.Block u σ τ → T σ = T τ

end Script

/-! ## Pascal Gauge (ShaFiniteness.Gauge.Basic) -/

structure Gauge (D : Script) where
  theta : D.K
  unit : letI := D.field; ∀ q (v : FinEmb D.K q),
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖v theta‖ = 1
  arch : letI := D.field; ∀ v : Arch D.K, ‖v theta‖ ≤ Real.exp 1
  J : Hy ℕ
  port : HP D.S (HFin J)
  fits : Grow 2 (hnatToReal J) (hnatToReal D.n)

namespace Gauge

def rows {K : Type} [Field K] (h : K) (J r : ℕ) : Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j => h ^ (i.val + r * J) * (i.val + r * J).choose j.val

def h {D : Script} (g : Gauge D) (σ : D.Br) : D.K :=
  letI := D.field; letI := D.numberField
  σ⁻¹ g.theta

def Gmat {K : Type} [Field K] (J : Hy ℕ) (x : Hy K) (r : Hy ℕ) : Op (HFin J) K Gate := by
  classical
  let s := (support (germEquiv ℕ J)).joint ((support (germEquiv K x)).joint (support (germEquiv ℕ r)))
  let jv := (support_le (d := germEquiv ℕ J) (j := s) (Stage.le_joint_left ..)).choose
  have hj : NSA.GermKit.g s jv = germEquiv ℕ J :=
    (support_le (d := germEquiv ℕ J) (j := s) (Stage.le_joint_left ..)).choose_spec
  let xv := (support_le (d := germEquiv K x) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  let rv := (support_le (d := germEquiv ℕ r) (j := s) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hM : (opObj (HFin J) K Gate).token = NSA.GermKit.g s (fun k => Matrix (Fin (jv k)) (Fin (jv k)) (MonoidAlgebra K Gate)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, HFin, Obj.token_ofToken, ← hj]; rfl
  let d := pay s (fun k => (rows (xv k) (jv k) (rv k)).map (MonoidAlgebra.single (1 : Gate)))
  exact fromPayload _ d ((tok_pay ..).trans hM.symm)

def G {D : Script} (g : Gauge D) (r : ℕ) : D.Bop :=
  letI := D.field
  fun σ => Op.inflate g.port (Gmat g.J (std (g.h σ)) (std r))

end Gauge

end Conjectures.Bsd.ShaAvArenaV2
