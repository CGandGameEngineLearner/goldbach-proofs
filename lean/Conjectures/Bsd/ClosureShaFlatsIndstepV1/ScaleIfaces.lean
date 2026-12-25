import Mathlib
import Conjectures.Bsd.ClosurePatchUpperFaithfulV3.EViewPaidV3
import Conjectures.Bsd.ClosureShaFlatsIndstepV1.WireIfaces

/-!
Pure signature-only Scale, Feedback, Speed, Trip, and Deploy definitions
for the HeckeWeil Flats Euclidean induction step (carrier prime 607).

Reuses verbatim already-merged definitions from
`Conjectures.Bsd.ClosurePatchUpperFaithfulV3.EViewPaidV3`:
`EViewV3`, `PointV3`, `PaidV3`, `NearV3`, `TipV3`, `poleV3`, `railViewV3`,
`returnRailV3`.

Zero theorems, zero lemmas, zero custom tactics, and zero custom sugar.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/Flats/Scale.lean
- OAI/NumberTheory/HeckeWeil/Flats/FeedbackSpec.lean
- OAI/NumberTheory/HeckeWeil/Flats/SpeedSpec.lean
- OAI/NumberTheory/HeckeWeil/Flats/TripSpec.lean
- OAI/NumberTheory/HeckeWeil/Flats/TaskSpec.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1

open Filter
open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

/-- Hierarchy gap constant `shield 10^18` (exact port of OAI Scale.lean). -/
def scaleGap : ℕ := shield 1000000000000000000

/-- Full asymptotic scale bundle (exact port of OAI Flats.Scale). -/
structure Scale where
  k : ℕ
  M : ℕ
  R0 : ℕ
  R : ℕ
  dS : ℕ
  S : ℕ
  dp : ℕ
  dJ : ℕ
  dH : ℕ
  dT : ℕ
  r0 : ℕ
  r : ℕ
  s : ℕ
  p : ℕ
  J : ℕ
  H : ℕ
  T : ℕ
  h : ℕ
  P : ℕ
  E : ℕ
  q : ℕ
  k_upper : k ≤ M
  k_lower : k ≥ 1
  M_lower : M ≥ scaleGap
  R0_lower : R0 ≥ scaleGap * M
  R_lower : R ≥ scaleGap * R0
  dS_lower : dS ≥ scaleGap * R
  S_eq : S = 2 ^ dS
  S_lower : S ≥ scaleGap * dS
  dp_eq : dp = M * S
  dp_lower : dp ≥ scaleGap * S
  dJ_eq : dJ = S ^ 2
  dJ_lower : dJ ≥ scaleGap * dp
  dH_eq : dH = 10 * dJ
  dT_eq : dT = S ^ 4
  dT_lower : dT ≥ scaleGap * dJ
  r0_eq : r0 = 2 ^ R0
  r_eq : r = 2 ^ R
  s_eq : s = 2 ^ S
  p_eq : p = 2 ^ dp
  J_eq : J = 2 ^ dJ
  H_eq : H = 2 ^ dH
  T_eq : T = 2 ^ dT
  h_eq : h = p ^ shield 10000
  h_lower : h ≥ scaleGap * dT
  P_eq : P = 2 ^ h * h / s ^ 4
  E_eq : E = T * P
  q_eq : q = H / p ^ 20

namespace Scale

/-- Exact port of OAI Flats.Scale.Large. -/
def Large (k : ℕ) (P : Scale → Prop) : Prop :=
  ∀ᶠ M in atTop, ∀ᶠ R0 in atTop, ∀ᶠ R in atTop, ∀ᶠ dS in atTop,
  ∀ c : Scale, c.k = k → c.M = M → c.R0 = R0 → c.R = R → c.dS = dS → P c

/-! ## Feedback Specification (OAI FeedbackSpec.lean) -/

def pageCount (c : Scale) : ℕ := 2 * c.k * (c.P / c.q / c.T)
def extFill (c : Scale) : ℕ := c.T ^ 2 - c.T ^ 2 / c.r ^ shield 1000
def innerFill (c : Scale) : ℕ := c.T ^ 2 / c.r ^ shield 2000

abbrev Page (c : Scale) := Fin c.pageCount
abbrev Outer (c : Scale) := c.Page × Fin c.extFill
abbrev Inner (c : Scale) := c.Page × Fin c.innerFill
abbrev Addr (c : Scale) := Fin (c.extFill + c.innerFill)
abbrev Slot (c : Scale) := c.Page × Fin c.T
abbrev Exterior (c : Scale) := c.Outer → Bits c.q
abbrev Scratch (c : Scale) := c.Inner → Bits c.q

def settingLen (c : Scale) : ℕ := c.P / c.J ^ 8
abbrev Setting (c : Scale) := Bits c.settingLen
abbrev Socket (c : Scale) := c.Slot → Bits c.q
abbrev Worker (c : Scale) := c.Setting × c.Socket → ℚ

def workerCost (c : Scale) : ℕ := c.P * c.s ^ shield 128
def topWidth (c : Scale) : ℕ := c.h * c.s ^ shield 104

def Taggable (c : Scale) (w : c.Worker) : Prop :=
  Tagged w (2 ^ c.h) c.topWidth c.s c.workerCost c.workerCost

def shellExp (c : Scale) : ℕ := c.r ^ 3 * c.E
def planCost (c : Scale) : ℕ := c.E / c.J ^ 6

structure Cmd (c : Scale) where
  setting : Fin c.T → c.Setting
  addr : Fin c.T → c.Slot → c.Addr
  exponent : Signed c.shellExp

def cmdEquiv (c : Scale) :
    c.Cmd ≃ (Fin c.T → c.Setting) × (Fin c.T → c.Slot → c.Addr) × Signed c.shellExp where
  toFun d := (d.setting, d.addr, d.exponent)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv d := by cases d; rfl
  right_inv p := by cases p; rfl

instance (c : Scale) : Bus c.Cmd := Bus.equiv (cmdEquiv c)
instance (c : Scale) : Finite (Bus.Pin c.Cmd) :=
  inferInstanceAs
    (Finite (Bus.Pin ((Fin c.T → c.Setting) × (Fin c.T → c.Slot → c.Addr) × Signed c.shellExp)))
instance (c : Scale) : Fintype c.Cmd := Fintype.ofEquiv _ (cmdEquiv c).symm

/-- Small controller plan (exact port of OAI Scale.Plan). -/
structure Plan (c : Scale) where
  bits : ℕ
  small : bits ≤ c.planCost
  cmd : Bits bits → Option c.Cmd
  gates : Gates cmd c.planCost

def fetch {c : Scale} (x : c.Exterior) (u : c.Scratch) (p : c.Page) (a : c.Addr) : Bits c.q :=
  Fin.addCases (motive := fun _ => Bits c.q) (fun i => x (p, i)) (fun i => u (p, i)) a

def Cmd.socket {c : Scale} (d : c.Cmd) (x : c.Exterior) (u : c.Scratch) (t : Fin c.T) : c.Socket :=
  fun i => fetch x u i.1 (d.addr t i)

def Cmd.eval {c : Scale} (d : c.Cmd) (w : c.Worker) (x : c.Exterior) : ℚ :=
  2 ^ d.exponent.val * ∑ u, ∏ t, w (d.setting t, d.socket x u t)

def Plan.eval {c : Scale} (p : c.Plan) (w : c.Worker) (x : c.Exterior) : ℚ :=
  ∑ b, (p.cmd b).elim 0 (fun d => d.eval w x)

abbrev Lane (c : Scale) := Fin c.dH → ZMod 2
abbrev Slice (c : Scale) := Fin (c.H / c.q)
abbrev Unlane (c : Scale) := c.Lane ≃ c.Slice × Fin c.q

def graphExp (c : Scale) : ℕ := c.E * c.s ^ shield 400
def graphSize (c : Scale) : ℕ := c.graphExp / c.H
abbrev GraphIndex (c : Scale) := Signed c.graphExp
abbrev Dir := Fin 6

/-- Prepared signed network (exact port of OAI Scale.Prepared). -/
structure Prepared (c : Scale) where
  n : ℕ
  small : n ≤ c.graphSize
  pin : c.Outer ↪ Fin n × c.Slice
  step : Dir → Equiv.Perm (Fin n)
  shift : Dir → Fin n → c.Lane
  coord : Fin n → Fin c.dH
  flag : Fin n → c.GraphIndex → Bool
  gates : ∀ v, Gates (flag v) (c.h ^ 2)
  sign : Fin n → (Dir → Bool) → (Dir → Bool) → Bool → ZMod 2 → Bool → SignType

namespace Prepared

def input {c : Scale} (g : c.Prepared) (u : c.Unlane) (x : c.Exterior)
    (v : Fin g.n) (l : c.Lane) : Bool :=
  Function.extend g.pin x (fun _ _ => false) (v, (u l).1) (u l).2

abbrev Cables {c : Scale} (g : c.Prepared) := Fin g.n → c.Lane → Dir → Bool

def incoming {c : Scale} (g : c.Prepared) (b : g.Cables)
    (v : Fin g.n) (l : c.Lane) (d : Dir) : Bool :=
  let s := (g.step d).symm v
  b s (l + g.shift d s) d

def atCell {c : Scale} (g : c.Prepared) (u : c.Unlane) (x : c.Exterior)
    (j : c.GraphIndex) (b : g.Cables) (v : Fin g.n) (l : c.Lane) : SignType :=
  g.sign v (g.incoming b v l) (b v l) (g.input u x v l) (l (g.coord v)) (g.flag v j)

def coeff {c : Scale} (g : c.Prepared) (u : c.Unlane) (x : c.Exterior)
    (j : c.GraphIndex) : ℚ :=
  ∑ b, ∏ v, ∏ l, (g.atCell u x j b v l : ℚ)

def eval {c : Scale} (g : c.Prepared) (u : c.Unlane) (x : c.Exterior) : ℚ :=
  ∑ j : c.GraphIndex, 2 ^ j.val * g.coeff u x j

end Prepared

/-- Feedback: one worker approximating all prepared graphs via small plans. -/
def Feedback (c : Scale) : Prop :=
  ∃ w : c.Worker, c.Taggable w ∧
    ∃ u : c.Unlane, ∀ g : c.Prepared, ∃ p : c.Plan,
      ∀ x, NearV3 (10 * c.r * c.E) (g.eval u x) (p.eval w x)

/-! ## Speed Specification (OAI SpeedSpec.lean) -/

abbrev Partition (c : Scale) := c.Page ≃ TipV3 c.k × Fin (c.P / c.q / c.T)
abbrev Tick (c : Scale) := Fin c.T
abbrev Input (c : Scale) := c.Setting × c.Socket

def fastPublic (c : Scale) : ℕ := c.T ^ shield 100000
def fastExp (c : Scale) : ℕ := c.E * c.s ^ shield 300
def fastCost (c : Scale) : ℕ := c.fastExp / c.H

structure FastInst (c : Scale) (b : ℕ) where
  exponent : Signed c.fastExp
  code : Fin c.H → Bits b
  read : Fin c.H → Fin (c.T / c.H) → c.Tick

def fastInstEquiv (c : Scale) (b : ℕ) :
    c.FastInst b ≃ Signed c.fastExp × (Fin c.H → Bits b) × (Fin c.H → Fin (c.T / c.H) → c.Tick) where
  toFun p := (p.exponent, p.code, p.read)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl

instance (c : Scale) (b : ℕ) : Bus (c.FastInst b) := Bus.equiv (fastInstEquiv c b)
instance (c : Scale) (b : ℕ) : Finite (Bus.Pin (c.FastInst b)) :=
  inferInstanceAs
    (Finite (Bus.Pin (Signed c.fastExp × (Fin c.H → Bits b) × (Fin c.H → Fin (c.T / c.H) → c.Tick))))
instance (c : Scale) (b : ℕ) : Fintype (c.FastInst b) :=
  Fintype.ofEquiv _ (fastInstEquiv c b).symm

/-- Low-cost fast representation with no Tag calls (exact port of OAI Scale.Fast). -/
structure Fast (c : Scale) where
  a : ℕ
  b : ℕ
  a_le : a ≤ c.fastPublic
  b_le : b ≤ c.fastPublic
  inst : Bits a → Option (c.FastInst b)
  gates : Gates inst c.fastPublic
  localSum : Bits b × (Fin (c.T / c.H) → c.Input) → ℚ
  cheap : Checks localSum c.fastCost c.fastCost

def Fast.eval {c : Scale} (f : c.Fast) (x : c.Tick → c.Input) : ℚ :=
  ∑ u, (f.inst u).elim 0 (fun p =>
    2 ^ p.exponent.val * ∏ i, f.localSum (p.code i, x ∘ p.read i))

/-! ## Trip and Speed Predicates (OAI TripSpec.lean) -/

def fullPrice (c : Scale) : ℕ := 2 * c.k * c.E
def speedSave (c : Scale) : ℕ := c.E / c.r ^ shield 100
def tripSave (c : Scale) : ℕ := c.E / c.r ^ shield 500

def slotPole (c : Scale) (π : c.Partition) (s : c.Slot) : PointV3 c.k :=
  poleV3 (π s.1).1

def socketView (c : Scale) (π : c.Partition) : EViewV3 (PointV3 c.k) (c.Tick → c.Socket) :=
  EViewV3.pi fun _ => EViewV3.pi fun s => EViewV3.atom (c.slotPole π s) (Bits c.q)

/-- Accelerator goal (exact port of OAI Scale.Speed, reusing EViewV3/PaidV3/NearV3). -/
def Speed (c : Scale) : Prop :=
  ∀ (π : c.Partition) (w : c.Worker), c.Taggable w →
    ∃ (f : c.Fast) (d : (c.Tick → c.Input) → ℚ),
      (∀ x, NearV3 (c.r ^ 5 * c.E) (∏ t, w (x t)) (f.eval x + d x)) ∧
      (∀ x, |d x| ≤ 2 ^ (c.E * c.s ^ shield 400)) ∧
      ∀ s : c.Tick → c.Setting,
        PaidV3 (c.socketView π) (fun x => d (fun t => (s t, x t)))
          ((c.fullPrice : ℝ) - c.speedSave)

/-- Cheap pole-to-pole trip (exact port of OAI Scale.Trip, reusing EViewV3/PaidV3/NearV3). -/
def Trip (c : Scale) : Prop :=
  ∃ n ≤ c.E, c.E ≤ n + c.E / c.r ^ shield 900 ∧
  ∃ (A : Type) (_ : Finite A), Nat.card A = 2 ^ n ∧
  ∃ d : (TipV3 c.k → A) → ℚ,
    (∀ x, NearV3 (c.r * c.E) (returnRailV3 x) (d x)) ∧
    (∀ x, |d x| ≤ 2 ^ (c.E * c.s ^ shield 500)) ∧
    PaidV3 (railViewV3 c.k A) d ((c.fullPrice : ℝ) - c.tripSave)

/-! ## Task Deployment Specification (OAI TaskSpec.lean) -/

def maxInputs (c : Scale) : ℕ := c.p ^ shield 128
def keyBits (c : Scale) : ℕ := c.p ^ shield 512
def stateBits (c : Scale) : ℕ := c.p ^ shield 4096

abbrev Size (c : Scale) := Fin c.maxInputs
abbrev TaskKey (c : Scale) := Bits c.keyBits
abbrev TaskState (c : Scale) := Bits c.stateBits

structure Processor (c : Scale) where
  start : c.TaskState
  query : c.TaskState → Option (c.Size × Fin c.q)
  step : c.TaskState → Bool → c.TaskState
  finish : c.TaskState → SignType

abbrev Dictionary (c : Scale) := c.Size → c.TaskKey → c.Processor

structure Job (c : Scale) where
  size : c.Size
  key : c.TaskKey
  src : c.Size → c.Page × c.Addr

def jobEquiv (c : Scale) : c.Job ≃ c.Size × c.TaskKey × (c.Size → c.Page × c.Addr) where
  toFun j := (j.size, j.key, j.src)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv j := by cases j; rfl
  right_inv p := by cases p; rfl

instance (c : Scale) : Bus c.Job := Bus.equiv (jobEquiv c)
instance (c : Scale) : Finite (Bus.Pin c.Job) :=
  inferInstanceAs (Finite (Bus.Pin (c.Size × c.TaskKey × (c.Size → c.Page × c.Addr))))

structure Roster (c : Scale) (n : ℕ) where
  jobs : Fin n → c.Job
  exponent : Signed c.shellExp

def rosterEquiv (c : Scale) (n : ℕ) : c.Roster n ≃ (Fin n → c.Job) × Signed c.shellExp where
  toFun r := (r.jobs, r.exponent)
  invFun p := ⟨p.1, p.2⟩
  left_inv r := by cases r; rfl
  right_inv p := by cases p; rfl

instance (c : Scale) (n : ℕ) : Bus (c.Roster n) := Bus.equiv (rosterEquiv c n)
instance (c : Scale) (n : ℕ) : Finite (Bus.Pin (c.Roster n)) :=
  inferInstanceAs (Finite (Bus.Pin ((Fin n → c.Job) × Signed c.shellExp)))

def taskCost (c : Scale) : ℕ := c.E / c.J ^ 9
def quota (c : Scale) : ℕ := c.T ^ 2 - c.T ^ 2 / c.r ^ shield 1100

def Processor.run {c : Scale} (p : c.Processor) (x : c.Size → Bits c.q)
    (s : c.TaskState) : c.TaskState :=
  p.step s ((p.query s).elim false fun i => x i.1 i.2)

def Processor.eval {c : Scale} (p : c.Processor) (arity : ℕ)
    (x : c.Size → Bits c.q) : SignType :=
  p.finish (((p.run x)^[8 * arity * c.q]) p.start)

def Job.uses {c : Scale} (j : c.Job) (p : c.Page) : ℕ :=
  ∑ i, if i ≤ j.size ∧ (j.src i).1 = p then 1 else 0

def Job.input {c : Scale} (j : c.Job) (x : c.Exterior) (u : c.Scratch) :
    c.Size → Bits c.q :=
  fun i => if i ≤ j.size then fetch x u (j.src i).1 (j.src i).2 else fun _ => false

def Job.eval {c : Scale} (j : c.Job) (d : c.Dictionary) (x : c.Exterior) (u : c.Scratch) :
    SignType :=
  (d j.size j.key).eval (j.size.val + 1) (j.input x u)

def Roster.eval {c : Scale} {n : ℕ} (r : c.Roster n) (d : c.Dictionary)
    (x : c.Exterior) : ℚ :=
  2 ^ r.exponent.val * ∑ u, ∏ i, ((r.jobs i).eval d x u : ℚ)

structure Tasks (c : Scale) where
  dictionary : c.Dictionary
  n : ℕ
  small : n ≤ c.taskCost
  bits : ℕ
  short : bits ≤ c.taskCost
  plan : Bits bits → Option (c.Roster n)
  gates : Gates plan c.taskCost
  uses : ∀ b r x p, plan b = some r → r.eval dictionary x ≠ 0 →
    (∑ i, (r.jobs i).uses p) ≤ c.quota

def Tasks.eval {c : Scale} (t : c.Tasks) (x : c.Exterior) : ℚ :=
  ∑ b, (t.plan b).elim 0 (fun r => r.eval t.dictionary x)

def Deploy (c : Scale) : Prop :=
  ∃ w : c.Worker, c.Taggable w ∧
    ∀ t : c.Tasks, ∃ p : c.Plan, ∀ x, t.eval x = p.eval w x

class DeployAPI : Prop where
  large (k : ℕ) : Large k Deploy

end Scale

end Conjectures.Bsd.ShaFlatsIndstepV1
