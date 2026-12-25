import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03iWc
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I02FlagsAndMeter
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Filter Topology

structure Band where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

namespace Band

def ell (B : Band) : ℝ := Real.log (B.b / B.a)
def mu (B : Band) : ℝ := B.a⁻¹ - B.b⁻¹
theorem pos' (B : Band) : 0 < B.b := B.pos.trans B.lt
theorem ell_pos (B : Band) : 0 < B.ell := Real.log_pos ((one_lt_div B.pos).mpr B.lt)
theorem mu_pos (B : Band) : 0 < B.mu := sub_pos.mpr ((inv_lt_inv₀ B.pos' B.pos).mpr B.lt)

end Band

structure Stamp extends Band where
  t : ℝ
  t_pos : 0 < t
  b_le : b ≤ 2 * a

namespace Stamp

theorem ext {s v : Stamp} (ha : s.a = v.a) (hb : s.b = v.b) (ht : s.t = v.t) : s = v := by
  cases s with | mk sb st stp sbl =>
  cases v with | mk vb vt vtp vbl =>
  cases sb; cases vb; simp only at ha hb ht; subst ha; subst hb; subst ht; rfl

def width (s : Stamp) : ℝ := s.t * s.toBand.ell
def nu (s : Stamp) : ℝ := s.t * (s.a⁻¹ - s.b⁻¹)
def rate (s : Stamp) : ℝ := s.nu / s.width
def m (s : Stamp) (n : ℕ) : ℕ := ⌈n * s.t⌉₊
def err (s : Stamp) (q : Nat.Primes) : ℝ := s.t * Real.log q.val / s.a
def lo (s : Stamp) (q : Nat.Primes) (d : ℝ) : ℝ := min (d / s.a) (d / s.b) - s.err q
def Thin (s v : Stamp) : Prop := s.toBand = v.toBand ∧ s.t ≤ v.t
def Apart (s v : Stamp) : Prop := s.b ≤ v.a ∨ v.b ≤ s.a

def long (n : ℕ) : Stamp where
  a := 1
  b := Real.exp (1 / 4)
  pos := one_pos
  lt := Real.one_lt_exp_iff.mpr (by norm_num)
  t := 4 * (n + 1)
  t_pos := by positivity
  b_le := by
    rw [mul_one, ← Real.le_log_iff_exp_le (by norm_num)]
    exact le_trans (by norm_num : (1 : ℝ) / 4 ≤ 1 - 2⁻¹) (Real.one_sub_inv_le_log_of_pos (by norm_num))

end Stamp

structure Menu where
  carrier : Set Stamp
  reserved (n : ℕ) : Stamp.long n ∈ carrier

namespace Menu

instance : SetLike Menu Stamp where
  coe := Menu.carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance : PartialOrder Menu := PartialOrder.lift (fun M : Menu => M.carrier)
  (by rintro ⟨_, _⟩ ⟨_, _⟩ h; congr)

instance : OrderTop Menu where
  top := ⟨Set.univ, fun _ => trivial⟩
  le_top _ _ _ := trivial

def generated (S : Set Stamp) : Menu :=
  ⟨S ∪ Set.range Stamp.long, fun n => Or.inr ⟨n, rfl⟩⟩

theorem subset_generated (S : Set Stamp) : S ⊆ generated S := fun _ h => Or.inl h

theorem countable_generated {S : Set Stamp} (h : S.Countable) :
    (generated S : Set Stamp).Countable :=
  h.union (Set.countable_range Stamp.long)

end Menu

def actSlot (q : ℚ) : Stamp where
  a := scale q
  b := scale q * Real.exp 0.1
  pos := scale_pos q
  lt := lt_mul_of_one_lt_right (scale_pos q) (Real.one_lt_exp_iff.mpr (by norm_num))
  t := scale q
  t_pos := scale_pos q
  b_le := by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (scale_pos q).le
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    exact le_trans (by norm_num : (0.1 : ℝ) ≤ 1 - 2⁻¹) (Real.one_sub_inv_le_log_of_pos (by norm_num))

def thinSlot (q : ℚ) (f : ℚ) (hf : 0 < f) : Stamp :=
  { actSlot q with
    t := scale q * f
    t_pos := mul_pos (scale_pos q) (by exact_mod_cast hf) }

def targetMenu : Menu :=
  Menu.generated (Set.range fun p : ℚ × {f : ℚ // 0 < f} => thinSlot p.1 p.2 p.2.prop)

theorem targetMenu_countable : (targetMenu : Set Stamp).Countable :=
  Menu.countable_generated (Set.countable_range _)

/-! ## Script Instance Bridges & Branch/Op Helpers (reusing ShaAvArenaV2.Script verbatim!) -/

open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit

instance instScriptField (D : Script) : Field D.K := D.field
instance instScriptNF (D : Script) : NumberField D.K := D.numberField
instance instScriptGalois (D : Script) : IsGalois ℚ D.K := D.galois
instance instScriptHIdx (D : Script) : HIdx D.S := D.idx
instance instScriptNonempty (D : Script) : Nonempty D.S := D.ne
instance instScriptFits (D : Script) : Fits D.S D.n := D.fits
instance instScriptBopRing (D : Script) : Ring D.Bop := Pi.ring

abbrev FinPlace (K : Type) [Field K] := Σ p : Nat.Primes, VPlace K p

def scriptWt (D : Script) : FinPlace D.K → ℝ := fun u => VPlaceWeight u.2

def scriptG (D : Script) : ℝ :=
  Real.log (1 + Real.exp 1) + (Module.finrank ℚ D.K : ℝ)

def scriptPow (D : Script) (q : Nat.Primes) (d : ℝ) : D.R :=
  Op.qpow D.n q d

def scriptLift (D : Script) (T : D.R) : D.Bop := fun _ => T

open Classical in
def scriptProj (D : Script) (A : Set D.Br) : D.Bop :=
  fun br => if br ∈ A then 1 else 0

def scriptBopRat (D : Script) (T : D.Bop) : Prop :=
  ∀ br, Op.Rat D.n (T br)

def scriptBopIntegralAt (D : Script) (T : D.Bop) {p : Nat.Primes} (v : FinEmb D.K p) : Prop :=
  ∀ br, Op.IntegralAt v (T br)

def Stamp.ram (s : Stamp) (D : Script) (q : Nat.Primes) : ℝ :=
  6 * s.t * diffLog D.K q / s.a

def scriptRdLog (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log (Module.finrank ℚ K : ℝ)

def scriptIdx : Hy ℕ := germ .first Conjectures.Bsd.ShaAvArenaV2.ShelfModel.Sample.idx

def scriptQbits (i : ℕ) : Hy ℕ :=
  hyMap (fun m : ℕ => 2 ^ (m ^ (i + 1))) scriptIdx

def scriptQN (i : ℕ) : Hy ℕ :=
  hyMap (fun b : ℕ => 2 ^ b) (scriptQbits i)

def scriptSlack (i : ℕ) : Hy ℝ :=
  hnatToReal (hyMap (fun b : ℕ => 2 ^ b) (hyMap₂ (fun b m : ℕ => b / m ^ i) (scriptQbits 510000000) scriptIdx))

def scriptCloud (i : ℕ) : Hy ℝ := hexp (scriptSlack i)

def scriptInvites (D : Script) : Prop :=
  (∃ i : D.K, i ^ 2 = -1) ∧
  D.n = scriptQN 1000000000 ∧
  hnatToReal (hcard D.S) ≤ scriptCloud 650000000

def CoreStamp (s : Stamp) : Prop := s.a = s.t ∧ s.toBand.ell = 1 / 10

abbrev FeeBranchMat (D : Script) := Gal(D.K/ℚ) → Op D.S D.K Gate

def FeeOkMat (D : Script) (A : FeeBranchMat D) : Prop :=
  ∀ g, Op.Good D.n (A g) ∧ Op.Pure (A g)

structure FeeProbe (D : Script) where
  N : ℕ
  block : Arr D.S (HFin (std N))
  thinner : Fin N → Option Stamp
  A : FeeBranchMat D
  B : FeeBranchMat D
  extra : Finset (FeeBranchMat D)
  okA : FeeOkMat D A
  okB : FeeOkMat D B
  okExtra : ∀ x ∈ extra, FeeOkMat D x
  inv₁ : ∀ br, B br * A br = 1
  inv₂ : ∀ br, A br * B br = 1

structure Fee (D : Script) where
  slot : Stamp
  probe : Option (FeeProbe D)

namespace Fee

variable {D : Script}

def ordinary (s : Stamp) : Fee D := ⟨s, none⟩

structure Valid (M : Menu) (f : Fee D) : Prop where
  mem : f.slot ∈ M
  thinner {p : FeeProbe D} : f.probe = some p → ∀ i t, p.thinner i = some t → t ∈ M ∧ t.Thin f.slot

end Fee

structure GaugeRamp (D : Script) (g : Gauge D) where
  slot : Stamp
  N : ℕ
  [pos : NeZero N]
  thinner : Fin N → Option Stamp
  thin (i : Fin N) (s : Stamp) : thinner i = some s → s.Thin slot

structure Opening (C : ℝ) (D : Script) (fee : Fee D → ℝ) : Prop where
  ordinary {s} : CoreStamp s → fee (.ordinary s) ≤ C * s.t
  ramp (g : Gauge D) (r : GaugeRamp D g) :
    CoreStamp r.slot → ∃ b : Fee D, b.slot = r.slot ∧
      fee b ≤ C * sts (hnatToReal g.J / hnatToReal D.n)

/-! ## Flows, BActions, Boards (FoldedSq.{Flow, BAction, Plate}) -/

namespace Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}

structure Flow (T : Tower M) where
  act : ℝ → Tower.Hom T T
  zero : act 0 = T.id
  add (x y) : act (x + y) = (act x).comp (act y)
  pos : ∃ L : T.Lat, ∀ x, 0 ≤ x → (act x).Sends L L

namespace Flow

variable (F : T.Flow)

def iso (x : ℝ) : Tower.Iso T T where
  hom := F.act x
  inv := F.act (-x)
  left y := by
    change ((F.act (-x)).comp (F.act x)) y = y
    rw [← F.add, neg_add_cancel, F.zero]
    rfl
  right y := by
    change ((F.act x).comp (F.act (-x))) y = y
    rw [← F.add, add_neg_cancel, F.zero]
    rfl

def shift (x : ℝ) : T.Lat → T.Lat := (F.iso x).lat

def response (U : T.Sub) : ℝ := U.idx 0 (F.shift 1 0)

end Flow
end Tower

structure BAction (D : Script) {C : Stage} (V : C.Obj) where
  act : D.Bop → Stage.Obj.Hom V V
  act_one : act 1 = Stage.Obj.id V
  act_add {T U : D.Bop} : scriptBopRat D T → scriptBopRat D U → act (T + U) = act T + act U
  act_mul {T U : D.Bop} : scriptBopRat D T → scriptBopRat D U → act (T * U) = (act T).comp (act U)

namespace BAction
variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)

abbrev vert (T : D.R) : Stage.Obj.Hom V V := P.act (scriptLift D T)
abbrev pr (A : Set D.Br) : Stage.Obj.Hom V V := P.act (scriptProj D A)
def branch (br : D.Br) (X : V.Cut) : V.Cut := (P.pr {br}).map X
def Stable (X : V.Cut) : Prop := ∀ q d, (P.vert (scriptPow D q d)).Stable X
def Split (X : V.Cut) : Prop := ∀ br, P.branch br X ≤ X

end BAction

structure Board (D : Script) (W : WC (scriptWt D)) (s : Stamp) extends
    toFace : W.Face, BAction D toFace.obj where
  coat (w : ℝ) : W.Coat toFace
  enf (u : FinPlace D.K) : (loc u).Lat
  enf_fin : ∀ᶠ u in Filter.cofinite, enf u = base u
  hot (u : FinPlace D.K) : D.Bop → Tower.Hom (loc u) (loc u)
  sync {T : D.Bop} : scriptBopRat D T → ∀ w w' u,
    ((coat w).bundle).Sync (coat w').bundle (act T) u (hot u T)
  pow_pos (u) {d} : 0 ≤ d → (hot u (scriptLift D (scriptPow D u.1 d))).Sends (base u) (base u)
  pow_lo (u) (d) : (hot u (scriptLift D (scriptPow D u.1 d))).Sends (base u) ((base u).down (s.lo u.1 d))

namespace Board
variable {D : Script} {W : WC (scriptWt D)} {s : Stamp} (P : Board D W s)

abbrev can (w : ℝ) : W.Bundle := (P.coat w).bundle
abbrev sep (w : ℝ) : W.Bundle := (P.can w).modify P.enf P.enf_fin
abbrev power (u : FinPlace D.K) (d : ℝ) : Tower.Hom (P.loc u) (P.loc u) :=
  P.hot u (scriptLift D (scriptPow D u.1 d))

def HasFlowRate (u : FinPlace D.K) (X : P.obj.Cut) (r : ℝ) : Prop :=
  ∃ F : (P.loc u).Flow, (∀ d, F.act d = P.power u d) ∧ F.response (P.red u X) = r

structure Cal (X : P.obj.Cut) : Prop where
  stable : P.Stable X
  eq (u) : P.HasFlowRate u X (s.rate * len X)

end Board

end Conjectures.Bsd.ShaAvImpossibleV1
