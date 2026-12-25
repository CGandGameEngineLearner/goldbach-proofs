import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix

/-!
Verbatim non-tactic port of Pas, VPlace, Flags, and TapeBits layers:
  - OAI.NumberTheory.RankCircuits.Pas.Axis.Port (Port, Orth, sub, pair, coord, full, fst, snd)
  - OAI.NumberTheory.RankCircuits.Pas.Axis.Matrix (Port.vary, Port.infM)
  - OAI.NumberTheory.RankCircuits.Pas.Axis (HP, hpGet, hpOrth, hpSub, hpPair, hpFst, hpSnd, hpInflate)
  - OAI.NumberTheory.RankCircuits.Pas.Cabin (Cabin, Air)
  - OAI.NumberTheory.ShaFiniteness.Op.VPlace (VPlace, AllVPlace, weight)
  - OAI.NumberTheory.ShaFiniteness.Flags.{Gate, Bits, Reg} (TapeBits, Agree, Based, Gate, Reg)
  - OAI.NumberTheory.ShaAV.SF.Grid (Xtor, gridV, GridV)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2

open NSA NSA.GermKit ShelfModel Filter

/-! ## Pas.Axis.Port & Matrix -/

namespace Pas

/-- A port exhibiting A as a coordinate in S. -/
structure Port (S A : Type*) where
  get : S → A
  put : S → A → S
  get_put : ∀ s a, get (put s a) = a
  put_get : ∀ s, put s (get s) = s
  put_put : ∀ s a b, put (put s a) b = put s b

namespace Port

variable {S A B C D : Type*} (x : Port S A)

/-- f independent of port value. -/
def Free (f : S → B) : Prop := ∀ s a, f (x.put s a) = f s

/-- Ports are orthogonal. -/
structure Orth (y : Port S B) : Prop where
  free : x.Free y.get
  other : y.Free x.get
  put : ∀ s a b, y.put (x.put s a) b = x.put (y.put s b) a

/-- Same complement coordinates. -/
def Fiber (s t : S) : Prop := x.put s (x.get t) = t

def full (e : S ≃ A) : Port S A where
  get := e
  put _ := e.symm
  get_put _ := e.right_inv
  put_get := e.left_inv
  put_put _ _ _ := rfl

def fst : Port (A × B) A where
  get := Prod.fst
  put s a := (a, s.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

def snd : Port (A × B) B where
  get := Prod.snd
  put s b := (s.1, b)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-- Restrict to a sub-coordinate. -/
def sub (z : Port A C) : Port S C where
  get s := z.get (x.get s)
  put s c := x.put s (z.put (x.get s) c)
  get_put _ _ := by rw [x.get_put, z.get_put]
  put_get _ := by rw [z.put_get, x.put_get]
  put_put _ _ _ := by rw [x.get_put, z.put_put, x.put_put]

def pair (y : Port S B) (h : x.Orth y) : Port S (A × B) where
  get s := (x.get s, y.get s)
  put s a := x.put (y.put s a.2) a.1
  get_put _ _ := by rw [x.get_put, h.free, y.get_put]
  put_get _ := by rw [y.put_get, x.put_get]
  put_put _ _ _ := by rw [h.put, x.put_put, y.put_put]

def coord {ι : Type*} [DecidableEq ι] (T : ι → Type*) (i : ι) :
    Port ((k : ι) → T k) (T i) where
  get s := s i
  put s a := Function.update s i a
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := Function.update_idem ..

open Classical in
/-- Matrix on S varying only the indicated port. -/
def vary {R : Type*} [Zero R] (M : S → Matrix A A R) : Matrix S S R :=
  Matrix.of fun s t => if x.Fiber s t then M s (x.get s) (x.get t) else 0

/-- Inflate a matrix to the indicated port. -/
def infM {R : Type*} [Zero R] (M : Matrix A A R) : Matrix S S R :=
  x.vary (fun _ => M)

end Port

/-! ## Hyperfinite Ports (Pas.Axis, Pas.Cabin) -/

def HP (S A : Obj.{0}) : Obj.{0} := obj₂ (fun α β => Port α β) S A

private def hpPairTok {S A : Obj.{0}} (x : HP S A) :=
  obj_pair_tok S A

def hpGet {S A : Obj.{0}} (x : HP S A) : Arr S A := by
  classical
  let pt := obj_pair_tok S A
  let s := pt.choose
  let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hS : S.token = g s α := pt.choose_spec.choose_spec.choose_spec.1
  have hA : A.token = g s β := pt.choose_spec.choose_spec.choose_spec.2
  have hP : (HP S A).token = g s (fun k => Port (α k) (β k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS, hA]; rfl
  have hArr : (Arr S A).token = g s (fun k => α k → β k) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS, hA]; rfl
  let px := exists_pay ((tok_payload x).trans hP)
  let r := px.choose
  let xv := px.choose_spec.choose
  let d := pay r.stage (fun k => (xv k).get)
  have hd : tok d = (Arr S A).token := (tok_pay ..).trans (by
    change g r.stage (fun k => α (r k) → β (r k)) = _
    rw [g_reidx r (fun k => α k → β k), hArr])
  exact fromPayload _ d hd

instance {S A : Obj.{0}} : CoeFun (HP S A) (fun _ => S → A) :=
  ⟨fun x s => hpGet x s⟩

def hpOrth {S A B : Obj.{0}} (x : HP S A) (y : HP S B) : Prop := by
  classical
  let s := (support S.token).joint ((support A.token).joint (support B.token))
  let α := (support_le (d := S.token) (j := s) (Stage.le_joint_left ..)).choose
  let β := (support_le (d := A.token) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  let γ := (support_le (d := B.token) (j := s) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hS : g s α = S.token := (support_le (d := S.token) (j := s) (Stage.le_joint_left ..)).choose_spec
  have hA : g s β = A.token := (support_le (d := A.token) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
  have hB : g s γ = B.token := (support_le (d := B.token) (j := s) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec
  have hPx : (HP S A).token = g s (fun k => Port (α k) (β k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS, ← hA]; rfl
  have hPy : (HP S B).token = g s (fun k => Port (α k) (γ k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS, ← hB]; rfl
  let px := exists_pay ((tok_payload x).trans hPx)
  let rx := px.choose
  let xv := px.choose_spec.choose
  let py := exists_pay ((tok_payload y).trans (hPy.trans (g_reidx rx _).symm))
  let ry := py.choose
  let yv := py.choose_spec.choose
  exact ∀ᶠ k in base ry.stage, (xv (ry k)).Orth (yv k)

def hpSub {S A B : Obj.{0}} (x : HP S A) (y : HP A B) : HP S B := by
  classical
  let s := (support S.token).joint ((support A.token).joint (support B.token))
  let α := (support_le (d := S.token) (j := s) (Stage.le_joint_left ..)).choose
  let β := (support_le (d := A.token) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  let γ := (support_le (d := B.token) (j := s) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hS : g s α = S.token := (support_le (d := S.token) (j := s) (Stage.le_joint_left ..)).choose_spec
  have hA : g s β = A.token := (support_le (d := A.token) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
  have hB : g s γ = B.token := (support_le (d := B.token) (j := s) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec
  have hPx : (HP S A).token = g s (fun k => Port (α k) (β k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS, ← hA]; rfl
  have hPy : (HP A B).token = g s (fun k => Port (β k) (γ k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hA, ← hB]; rfl
  have hPz : (HP S B).token = g s (fun k => Port (α k) (γ k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS, ← hB]; rfl
  let px := exists_pay ((tok_payload x).trans hPx)
  let rx := px.choose
  let xv := px.choose_spec.choose
  let py := exists_pay ((tok_payload y).trans (hPy.trans (g_reidx rx _).symm))
  let ry := py.choose
  let yv := py.choose_spec.choose
  let d := pay ry.stage (fun k => (xv (ry k)).sub (yv k))
  have hd : tok d = (HP S B).token := (tok_pay ..).trans (by
    change g ry.stage (fun k => Port (α (rx (ry k))) (γ (rx (ry k)))) = _
    rw [g_reidx ry (fun k => Port (α (rx k)) (γ (rx k))), g_reidx rx (fun k => Port (α k) (γ k)), hPz])
  exact fromPayload _ d hd

def hpPair {S A B : Obj.{0}} (x : HP S A) (y : HP S B) (h : hpOrth x y) :
    HP S (ProdObj A B) := by
  classical
  let s := (support S.token).joint ((support A.token).joint (support B.token))
  let α := (support_le (d := S.token) (j := s) (Stage.le_joint_left ..)).choose
  let β := (support_le (d := A.token) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  let γ := (support_le (d := B.token) (j := s) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hS : g s α = S.token := (support_le (d := S.token) (j := s) (Stage.le_joint_left ..)).choose_spec
  have hA : g s β = A.token := (support_le (d := A.token) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
  have hB : g s γ = B.token := (support_le (d := B.token) (j := s) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec
  have hPx : (HP S A).token = g s (fun k => Port (α k) (β k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS, ← hA]; rfl
  have hPy : (HP S B).token = g s (fun k => Port (α k) (γ k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS, ← hB]; rfl
  have hPz : (HP S (ProdObj A B)).token = g s (fun k => Port (α k) (β k × γ k)) := by
    rw [HP, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, ← hS, ← hA, ← hB]; rfl
  let px := exists_pay ((tok_payload x).trans hPx)
  let rx := px.choose
  let xv := px.choose_spec.choose
  let py := exists_pay ((tok_payload y).trans (hPy.trans (g_reidx rx _).symm))
  let ry := py.choose
  let yv := py.choose_spec.choose
  let p0 := (show ∃ r : Reidx ry.stage, r.stage = ry.stage ∧ ∀ i, (xv (ry (r i))).Orth (yv (r i)) from
    reindex_of_eventually h |>.imp fun r hr => ⟨hr.1, hr.2⟩)
  let rr := p0.choose
  let hrr := p0.choose_spec.2
  let d := pay rr.stage (fun k => (xv (ry (rr k))).pair (yv (rr k)) (hrr k))
  have hd : tok d = (HP S (ProdObj A B)).token := (tok_pay ..).trans (by
    change g rr.stage (fun k => Port (α (rx (ry (rr k)))) (β (rx (ry (rr k))) × γ (rx (ry (rr k))))) = _
    rw [g_reidx rr (fun k => Port (α (rx (ry k))) (β (rx (ry k)) × γ (rx (ry k)))),
      g_reidx ry (fun k => Port (α (rx k)) (β (rx k) × γ (rx k))),
      g_reidx rx (fun k => Port (α k) (β k × γ k)), hPz])
  exact fromPayload _ d hd

def hpFst {A B : Obj.{0}} : HP (ProdObj A B) A := by
  classical
  let pt := obj_pair_tok A B
  let s := pt.choose
  let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hA : A.token = g s α := pt.choose_spec.choose_spec.choose_spec.1
  have hB : B.token = g s β := pt.choose_spec.choose_spec.choose_spec.2
  have hP : (HP (ProdObj A B) A).token = g s (fun k => Port (α k × β k) (α k)) := by
    rw [HP, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, hA, hB]; rfl
  exact fromPayload _ (pay s (fun _ => Port.fst)) ((tok_pay ..).trans hP.symm)

def hpSnd {A B : Obj.{0}} : HP (ProdObj A B) B := by
  classical
  let pt := obj_pair_tok A B
  let s := pt.choose
  let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hA : A.token = g s α := pt.choose_spec.choose_spec.choose_spec.1
  have hB : B.token = g s β := pt.choose_spec.choose_spec.choose_spec.2
  have hP : (HP (ProdObj A B) B).token = g s (fun k => Port (α k × β k) (β k)) := by
    rw [HP, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken, hA, hB]; rfl
  exact fromPayload _ (pay s (fun _ => Port.snd)) ((tok_pay ..).trans hP.symm)

/-- Pure-germ orthogonality lemmas (from Pas.Axis & ShaFiniteness.Op.Port). -/
lemma Port.Orth.sub_left {S A B C : Type*} {x : Port S A} {y : Port S B}
    (h : x.Orth y) (z : Port A C) : (x.sub z).Orth y where
  free := fun s a => h.free s _
  other := fun s b => congrArg z.get (h.other s b)
  put := fun s a b => by
    change y.put (x.put s (z.put (x.get s) a)) b = x.put (y.put s b) (z.put (x.get (y.put s b)) a)
    rw [h.other, h.put]

lemma Port.Orth.inside {S A C D : Type*} {z : Port A C} {w : Port A D}
    (h : z.Orth w) (x : Port S A) : (x.sub z).Orth (x.sub w) where
  free := fun s a => by
    change w.get (x.get (x.put s (z.put (x.get s) a))) = w.get (x.get s)
    rw [x.get_put]; exact h.free ..
  other := fun s a => by
    change z.get (x.get (x.put s (w.put (x.get s) a))) = z.get (x.get s)
    rw [x.get_put]; exact h.other ..
  put := fun s a b => by
    change x.put (x.put s (z.put (x.get s) a)) (w.put (x.get (x.put s (z.put (x.get s) a))) b) =
      x.put (x.put s (w.put (x.get s) b)) (z.put (x.get (x.put s (w.put (x.get s) b))) a)
    simp only [x.get_put, x.put_put, h.put]

lemma Port.fst_orth_snd {A B : Type*} : (Port.fst : Port (A × B) A).Orth Port.snd where
  free := fun _ _ => rfl
  other := fun _ _ => rfl
  put := fun _ _ _ => rfl

/-- Helper: extract a Port sequence from payload at any stage extending S and A tokens. -/
theorem hp_exists_pay {S A : Obj.{0}} {s : Stage} {α β : Sample → Type}
    (hS : S.token = g s α) (hA : A.token = g s β) (x : HP S A) :
    ∃ (r : Reidx s) (xv : ∀ k, Port (α (r k)) (β (r k))),
      pay r.stage xv = payload x := by
  have hP : (HP S A).token = g s (fun k => Port (α k) (β k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS, hA]; rfl
  exact exists_pay ((tok_payload x).trans hP)

private lemma port_orth_congr {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    (eA : A₁ = A₂) (eB : B₁ = B₂) (eC : C₁ = C₂)
    {x₁ : Port A₁ B₁} {x₂ : Port A₂ B₂} {y₁ : Port A₁ C₁} {y₂ : Port A₂ C₂}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (h : x₂.Orth y₂) : x₁.Orth y₁ := by
  subst eA; subst eB; subst eC
  cases eq_of_heq hx; cases eq_of_heq hy
  exact h

/-- Helper: characterize hpOrth in terms of any common stage presentation. -/
theorem hpOrth_of_pay {S A B : Obj.{0}} {x : HP S A} {y : HP S B}
    {s : Stage} {α β γ : Sample → Type}
    (hS : S.token = g s α) (hA : A.token = g s β) (hB : B.token = g s γ)
    {xv : ∀ k, Port (α k) (β k)} {yv : ∀ k, Port (α k) (γ k)}
    (hx : payload x = pay s xv) (hy : payload y = pay s yv)
    (h : ∀ᶠ k in base s, (xv k).Orth (yv k)) : hpOrth x y := by
  classical
  unfold hpOrth
  let s0 := (support S.token).joint ((support A.token).joint (support B.token))
  let α0 := (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose
  let β0 := (support_le (d := A.token) (j := s0) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  let γ0 := (support_le (d := B.token) (j := s0) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hS0 : g s0 α0 = S.token := (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose_spec
  have hA0 : g s0 β0 = A.token := (support_le (d := A.token) (j := s0) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
  have hB0 : g s0 γ0 = B.token := (support_le (d := B.token) (j := s0) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec
  have hPx0 : (HP S A).token = g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hA0]; rfl
  have hPy0 : (HP S B).token = g s0 (fun k => Port (α0 k) (γ0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hB0]; rfl
  let px := exists_pay ((tok_payload x).trans hPx0)
  let rx := px.choose
  let xv0 := px.choose_spec.choose
  let py := exists_pay ((tok_payload y).trans (hPy0.trans (g_reidx rx _).symm))
  let ry := py.choose
  let yv0 := py.choose_spec.choose
  dsimp only
  let w := ry.stage.joint s
  let q0 : Reidx ry.stage := Reidx.grow (Stage.le_joint_left ry.stage s)
  let q1 : Reidx s := Reidx.grow (Stage.le_joint_right ry.stage s)
  have hq0 : q0.stage = w := rfl
  have hq1 : q1.stage = w := rfl
  have hS_eq : (fun k => α0 (rx (ry (q0 k)))) =ᶠ[base w] (fun k => α (q1 k)) := by
    apply geq.mp
    change g q0.stage (fun k => α0 (rx (ry (q0 k)))) = g q1.stage (fun k => α (q1 k))
    rw [g_reidx q0 (fun k => α0 (rx (ry k))), g_reidx ry (fun k => α0 (rx k)), g_reidx rx α0, hS0, hS,
      g_reidx q1 α]
  have hA_eq : (fun k => β0 (rx (ry (q0 k)))) =ᶠ[base w] (fun k => β (q1 k)) := by
    apply geq.mp
    change g q0.stage (fun k => β0 (rx (ry (q0 k)))) = g q1.stage (fun k => β (q1 k))
    rw [g_reidx q0 (fun k => β0 (rx (ry k))), g_reidx ry (fun k => β0 (rx k)), g_reidx rx β0, hA0, hA,
      g_reidx q1 β]
  have hB_eq : (fun k => γ0 (rx (ry (q0 k)))) =ᶠ[base w] (fun k => γ (q1 k)) := by
    apply geq.mp
    change g q0.stage (fun k => γ0 (rx (ry (q0 k)))) = g q1.stage (fun k => γ (q1 k))
    rw [g_reidx q0 (fun k => γ0 (rx (ry k))), g_reidx ry (fun k => γ0 (rx k)), g_reidx rx γ0, hB0, hB,
      g_reidx q1 γ]
  have hx_eq : (fun k => (⟨Port (α0 (rx (ry (q0 k)))) (β0 (rx (ry (q0 k)))), xv0 (ry (q0 k))⟩ : D.{0})) =ᶠ[base w]
      (fun k => ⟨Port (α (q1 k)) (β (q1 k)), xv (q1 k)⟩) := by
    apply geq.mp
    have e1 := px.choose_spec.choose_spec.trans hx
    rw [← pay_reidx ry xv0, ← pay_reidx q0 (fun k => xv0 (ry k)), ← pay_reidx q1 xv] at e1
    exact e1
  have hy_eq : (fun k => (⟨Port (α0 (rx (ry (q0 k)))) (γ0 (rx (ry (q0 k)))), yv0 (q0 k)⟩ : D.{0})) =ᶠ[base w]
      (fun k => ⟨Port (α (q1 k)) (γ (q1 k)), yv (q1 k)⟩) := by
    apply geq.mp
    have e2 := py.choose_spec.choose_spec.trans hy
    rw [← pay_reidx q0 yv0, ← pay_reidx q1 yv] at e2
    exact e2
  have h' : ∀ᶠ k in base w, (xv (q1 k)).Orth (yv (q1 k)) := by
    change ∀ᶠ u in full, (xv (q1 (trim w u))).Orth (yv (q1 (trim w u)))
    change ∀ᶠ u in full, (xv (trim s u)).Orth (yv (trim s u)) at h
    refine (q1.eqv.and h).mono fun u ⟨eq, hu⟩ => ?_
    have eq' : q1 (trim w u) = trim s u := eq
    exact eq' ▸ hu
  have hw : ∀ᶠ k in base w, (xv0 (ry (q0 k))).Orth (yv0 (q0 k)) :=
    (hS_eq.and (hA_eq.and (hB_eq.and (hx_eq.and (hy_eq.and h'))))).mono fun k ⟨eS, eA, eB, ex, ey, hk⟩ =>
      port_orth_congr eS eA eB (D.mk.inj ex).2 (D.mk.inj ey).2 hk
  change ∀ᶠ u in full, (xv0 (ry (trim ry.stage u))).Orth (yv0 (trim ry.stage u))
  change ∀ᶠ u in full, (xv0 (ry (q0 (trim w u)))).Orth (yv0 (q0 (trim w u))) at hw
  refine (q0.eqv.and hw).mono fun u ⟨eq, hu⟩ => ?_
  have eq' : q0 (trim w u) = trim ry.stage u := eq
  exact eq' ▸ hu

/-- Simplified hpOrth predicate directly via common stage presentation. -/
def hpOrth' {S A B : Obj.{0}} (x : HP S A) (y : HP S B) : Prop :=
  ∃ (s : Stage) (α β γ : Sample → Type)
    (xv : ∀ k, Port (α k) (β k)) (yv : ∀ k, Port (α k) (γ k)),
    S.token = g s α ∧ A.token = g s β ∧ B.token = g s γ ∧
    payload x = pay s xv ∧ payload y = pay s yv ∧
    ∀ᶠ k in base s, (xv k).Orth (yv k)

end Pas

/-! ## Vertical Finite Places (ShaFiniteness.Op.VPlace) -/

open Conjectures.Bsd.ShaAvCoarseV1

def VPlace (K : Type) [Field K] (p : Nat.Primes) :=
  Quotient (Setoid.ker fun v : FinEmb K p =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    fun x => ‖v x‖)

namespace VPlace
variable {K : Type} [Field K] {p : Nat.Primes}

def mk (v : FinEmb K p) : VPlace K p := Quotient.mk _ v

end VPlace

/-! ## Bits, Readings, Gates, and Registers (ShaFiniteness.Flags) -/

abbrev TapeBits := ℕ → Bool

def Agree (I : Set ℕ) (x y : TapeBits) : Prop := ∀ i ∈ I, x i = y i

structure Based (f : TapeBits → TapeBits) (I : Set ℕ) : Prop where
  out (w) {i} : i ∉ I → f w i = w i
  agree ⦃x y⦄ : Agree I x y → Agree I (f x) (f y)

lemma Based.mono {I J : Set ℕ} {f : TapeBits → TapeBits} (h : Based f I) (hij : I ⊆ J) : Based f J where
  out w _ hi := h.out w (fun hi' => hi (hij hi'))
  agree _ _ e i hi := by
    by_cases hm : i ∈ I
    · exact h.agree (fun _ hj => e _ (hij hj)) _ hm
    · rw [h.out _ hm, h.out _ hm]; exact e i hi

lemma Based.id (I : Set ℕ) : Based id I where
  out _ _ _ := rfl
  agree _ _ h := h

lemma Based.comp {I : Set ℕ} {f g : TapeBits → TapeBits} (h : Based f I) (k : Based g I) :
    Based (f ∘ g) I where
  out w _ hi := (h.out _ hi).trans (k.out w hi)
  agree _ _ e := h.agree (k.agree e)

lemma Based.symm {I : Set ℕ} {f : Equiv.Perm TapeBits} (h : Based f I) : Based f.symm I where
  out w i hi := by simpa using (h.out (f.symm w) hi).symm
  agree x y e := by
    classical
    let z : TapeBits := fun i => if i ∈ I then f.symm x i else y i
    have zx : Agree I z (f.symm x) := fun _ hi => if_pos hi
    have fy : f z = y := by
      funext i
      by_cases hi : i ∈ I
      · rw [h.agree zx i hi, f.apply_symm_apply, e i hi]
      · rw [h.out z hi]
        exact if_neg hi
    rw [← fy, f.symm_apply_apply]
    exact fun _ hi => (zx _ hi).symm

/-- Permutation local to some finite set. -/
structure Gate where
  perm : Equiv.Perm TapeBits
  finite : ∃ I : Finset ℕ, Based perm I

namespace Gate

instance : CoeFun Gate (fun _ => TapeBits → TapeBits) := ⟨fun g => g.perm⟩

theorem ext {g h : Gate} (e : ∀ w, g w = h w) : g = h := by
  cases g; cases h; congr; exact Equiv.ext e

instance : One Gate := ⟨⟨1, ∅, Based.id _⟩⟩

instance : Mul Gate where
  mul g h := ⟨g.perm * h.perm, by
    obtain ⟨A, ha⟩ := g.finite
    obtain ⟨B, hb⟩ := h.finite
    refine ⟨A ∪ B, ?_⟩
    rw [Finset.coe_union]
    exact (ha.mono Set.subset_union_left).comp (hb.mono Set.subset_union_right)⟩

instance : Inv Gate where
  inv g := ⟨g.perm⁻¹, by obtain ⟨I, h⟩ := g.finite; exact ⟨I, h.symm⟩⟩

instance : Group Gate where
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel g := ext fun w => g.perm.symm_apply_apply w

theorem mul_apply (g h : Gate) (w : TapeBits) : (g * h) w = g (h w) := rfl

end Gate

/-- Register with alphabet α. -/
structure Reg (α : Type*) where
  bits : Finset ℕ
  code : (bits → Bool) ≃ α

namespace Reg
variable {α β : Type*} (r : Reg α)

def apply (w : TapeBits) : α := r.code (fun i => w i)

instance : CoeFun (Reg α) (fun _ => TapeBits → α) := ⟨Reg.apply⟩

lemma dep : DependsOn r r.bits :=
  fun _ _ h => congrArg r.code (funext fun i => h i i.prop)

theorem eq_iff {x y : TapeBits} : r x = r y ↔ Agree r.bits x y :=
  ⟨fun e i hi => congrFun (r.code.injective e) ⟨i, hi⟩, fun h => r.dep h⟩

def put (w : TapeBits) (a : α) : TapeBits :=
  fun i => if h : i ∈ r.bits then r.code.symm a ⟨i, h⟩ else w i

theorem put_apply (w : TapeBits) (a : α) : r (r.put w a) = a := by
  apply r.code.eq_symm_apply.mp
  funext i
  exact dif_pos i.property

theorem put_out (w : TapeBits) (a : α) {i : ℕ} (hi : i ∉ r.bits) : r.put w a i = w i :=
  dif_neg hi

theorem eq_of_eq_and_out {x y : TapeBits} (e : r x = r y)
    (out : ∀ i ∉ r.bits, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ r.bits
  · exact r.eq_iff.mp e i hi
  · exact out i hi

theorem put_self (w : TapeBits) : r.put w (r w) = w :=
  r.eq_of_eq_and_out (r.put_apply ..) (fun _ h => r.put_out _ _ h)

theorem put_put (w : TapeBits) (a b : α) :
    r.put (r.put w a) b = r.put w b := by
  funext i; simp only [Reg.put]; split <;> rfl

theorem card_eq : Nat.card α = 2 ^ r.bits.card := by
  rw [← Nat.card_congr r.code, Nat.card_fun]
  simp

theorem based (f : α → α) : Based (fun w => r.put w (f (r w))) r.bits where
  out w _ hi := r.put_out w _ hi
  agree x y h := r.eq_iff.mp (by rw [put_apply, put_apply, r.eq_iff.mpr h])

def gate : Equiv.Perm α →* Gate where
  toFun g :=
    { perm :=
        { toFun := fun w => r.put w (g (r w))
          invFun := fun w => r.put w (g.symm (r w))
          left_inv := fun w => by dsimp only; simp only [r.put_apply, Equiv.symm_apply_apply, r.put_put, r.put_self]
          right_inv := fun w => by dsimp only; simp only [r.put_apply, Equiv.apply_symm_apply, r.put_put, r.put_self] }
      finite := ⟨_, r.based g⟩ }
  map_one' := Gate.ext fun w => r.put_self w
  map_mul' g h := Gate.ext fun w => by
    change _ = r.put (r.put w (h (r w))) (g (r (r.put w (h (r w)))))
    rw [put_put, put_apply]
    rfl

def prod (s : Reg β) (h : Disjoint r.bits s.bits) : Reg (α × β) :=
  let f : (r.bits ∪ s.bits : Finset ℕ) ≃ (r.bits ⊕ s.bits) :=
    (Set.equivOfEq (Finset.coe_union ..)).trans (Equiv.Set.union (Finset.disjoint_coe.mpr h))
  ⟨_, (Equiv.arrowCongr f (Equiv.refl Bool)).trans <|
      (Equiv.sumArrowEquivProdArrow ..).trans <|
      Equiv.prodCongr r.code s.code⟩

def raw (I : Finset ℕ) : Reg (I → Bool) := ⟨I, Equiv.refl _⟩

theorem exists_bits (I : Finset ℕ) (h : Nat.card α = 2 ^ I.card) :
    ∃ r : Reg α, r.bits = I := by
  have : 0 < Nat.card α := h.symm ▸ Nat.two_pow_pos _
  have := (Nat.card_pos_iff.mp this).2
  obtain ⟨e⟩ := Finite.card_eq.mp ((raw I).card_eq.trans h.symm)
  exact ⟨⟨I, e⟩, rfl⟩

theorem exists_subset {n : ℕ} (h : Nat.card α = 2 ^ n) {I : Set ℕ} (hI : I.Infinite) :
    ∃ r : Reg α, ↑r.bits ⊆ I := by
  obtain ⟨J, sub, rfl⟩ := hI.exists_subset_card_eq n
  obtain ⟨r, rfl⟩ := exists_bits J h
  exact ⟨r, sub⟩

theorem exists_disjoint {n : ℕ} (h : Nat.card α = 2 ^ n) (I : Finset ℕ) :
    ∃ r : Reg α, Disjoint r.bits I := by
  obtain ⟨r, hr⟩ := exists_subset h I.finite_toSet.infinite_compl
  exact ⟨r, Finset.disjoint_left.mpr (fun _ hi => hr hi)⟩

end Reg

/-! ## Archimedean Torus Grids (ShaAV.SF.Grid) -/

abbrev Xtor (dim : ℕ) := Fin (2 * dim) → UnitAddCircle

def gridV (dim d : ℕ) : AddSubgroup (Xtor dim) := (nsmulAddMonoidHom d).ker

abbrev GridV (dim d : ℕ) := ↥(gridV dim d)

lemma mem_gridV {dim n : ℕ} {x : Xtor dim} : x ∈ gridV dim n ↔ n • x = 0 := Iff.rfl

lemma gridV_mono {dim n m : ℕ} (h : n ∣ m) : gridV dim n ≤ gridV dim m := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  rw [mem_gridV, mul_comm n k, mul_smul, mem_gridV.mp hx, smul_zero]

namespace GridV

def inc {dim n m : ℕ} (h : n ∣ m) : GridV dim n →+ GridV dim m :=
  AddSubgroup.inclusion (gridV_mono h)

lemma val_killed {dim n : ℕ} (x : GridV dim n) : n • (x : Xtor dim) = 0 := x.property

def vec {dim n : ℕ} [NeZero n] : (Fin (2 * dim) → ZMod n) →+ GridV dim n where
  toFun v := ⟨fun i => ZMod.toAddCircle (v i), by
    rw [mem_gridV]
    funext i
    rw [Pi.smul_apply, ← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
    rfl⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add ZMod.toAddCircle _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero ZMod.toAddCircle)

lemma vec_bijective {dim n : ℕ} [NeZero n] : Function.Bijective (vec (dim := dim) (n := n)) := by
  constructor
  · intro v w h
    funext i
    exact ZMod.toAddCircle_injective n (congrFun (congrArg Subtype.val h) i)
  intro x
  have hx (i) : ∃ z : ZMod n, ZMod.toAddCircle z = x.val i := by
    have hxi : n • x.val i = 0 := congrFun x.val_killed i
    obtain ⟨k, -, e⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp hxi
    rw [mul_one] at e
    exact ⟨k, (ZMod.toAddCircle_natCast _).trans e⟩
  choose v hv using hx
  exact ⟨v, Subtype.ext (funext hv)⟩

def ofCoord {dim n : ℕ} [NeZero n] : (Fin (2 * dim) → ZMod n) ≃+ GridV dim n :=
  AddEquiv.ofBijective vec vec_bijective

instance {dim n : ℕ} [NeZero n] : Fintype (GridV dim n) := Fintype.ofEquiv _ ofCoord.toEquiv

end GridV

end Conjectures.Bsd.ShaAvArenaV2
