import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot

/-!
Pure-germ NSA types, standard part, HEquiv/HPerm, HIdx, and HMatrix ring
for Conjectures.Bsd.ClosureShaAvArenaV2.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2.NSA

universe u v w
open Filter ShelfModel Growth GermKit
open Classical

abbrev HNat : Obj.{0} := fixed ℕ
abbrev HInt : Obj.{0} := fixed ℤ
abbrev HReal : Obj.{0} := fixed ℝ
abbrev HComplex : Obj.{0} := fixed ℂ

def hnatToReal (n : Hy ℕ) : Hy ℝ := hyMap (fun k : ℕ => (k : ℝ)) n
def hnatToInt (n : Hy ℕ) : Hy ℤ := hyMap (fun k : ℕ => (k : ℤ)) n
def hintToReal (k : Hy ℤ) : Hy ℝ := hyMap (fun z : ℤ => (z : ℝ)) k
def hlog (x : Hy ℝ) : Hy ℝ := hyMap Real.log x
def hexp (x : Hy ℝ) : Hy ℝ := hyMap Real.exp x
def hsqrt (x : Hy ℝ) : Hy ℝ := hyMap Real.sqrt x
def hnceil (x : Hy ℝ) : Hy ℕ := hyMap Nat.ceil x

theorem std_strictMono : StrictMono (std : ℝ → Hy ℝ) := by
  intro a b hab
  rw [← germ_const Stage.first a, ← germ_const Stage.first b]
  exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun _ => hab)

theorem std_add (a b : ℝ) : std (a + b) = std a + std b := (hyMap₂_std (· + ·) a b).symm
theorem std_mul (a b : ℝ) : std (a * b) = std a * std b := (hyMap₂_std (· * ·) a b).symm

/-- Standard part interface (verbatim from NSA.StdPart). -/
class EmbedStd (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  up : ℝ → K
  mono : StrictMono up
  add (a b : ℝ) : up (a + b) = up a + up b
  mul (a b : ℝ) : up (a * b) = up a * up b
  zero : up 0 = 0
  one : up 1 = 1

instance : EmbedStd (Hy ℝ) where
  up := std
  mono := std_strictMono
  add := std_add
  mul := std_mul
  zero := rfl
  one := rfl

def HasSt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
    (x : K) (a : ℝ) : Prop := AlmostEq 2 x (EmbedStd.up a)

def sts {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
    (x : K) : ℝ := sSup {a | EmbedStd.up a ≤ x}

/-- Internal object constructors on Type 0. -/
def obj₂ (f : Type → Type → Type) (A B : Obj.{0}) : Obj.{0} :=
  Obj.ofToken (G.map₂ f A.token B.token)

def obj₁ (f : Type → Type) (A : Obj.{0}) : Obj.{0} :=
  Obj.ofToken (G.map f A.token)

def Arr (A B : Obj.{0}) : Obj.{0} := obj₂ (fun α β => α → β) A B
def ProdObj (A B : Obj.{0}) : Obj.{0} := obj₂ Prod A B
def HEquiv (A B : Obj.{0}) : Obj.{0} := obj₂ Equiv A B
abbrev HPerm (A : Obj.{0}) : Obj.{0} := HEquiv A A
def FintObj (I : Obj.{0}) : Obj.{0} := obj₁ Fintype I
def DecEqObj (I : Obj.{0}) : Obj.{0} := obj₁ DecidableEq I
def HMatrix (I J : Obj.{0}) (R : Type) : Obj.{0} := obj₂ (fun α β => Matrix α β R) I J

theorem obj_pair_tok (A B : Obj.{0}) :
    ∃ (j : Stage) (α β : Sample → Type), A.token = g j α ∧ B.token = g j β := by
  obtain ⟨j, α, β, hα, hβ⟩ := pair_surj A.token B.token
  exact ⟨j, α, β, hα.symm, hβ.symm⟩

theorem obj_single_tok (A : Obj.{0}) :
    ∃ (j : Stage) (α : Sample → Type), A.token = g j α := by
  obtain ⟨j, α, hα⟩ := g_surj Type A.token
  exact ⟨j, α, hα.symm⟩

def Truth (p : Hy Prop) : Prop := (germEquiv Prop p).1 = (gc Prop True).1
abbrev IPred (A : Obj.{0}) : Obj.{0} := Arr A (fixed Prop)

def hcard (A : Obj.{0}) : Hy ℕ :=
  (germEquiv ℕ).symm (G.map Nat.card A.token)

def IsHFinite (A : Obj.{0}) : Prop :=
  (G.map Finite A.token).1 = (gc Prop True).1

abbrev HFinite (A : Obj.{0}) := Fact (IsHFinite A)

def HFin (n : Hy ℕ) : Obj.{0} :=
  Obj.ofToken (G.map Fin (germEquiv ℕ n))

def hval {n : Hy ℕ} (x : HFin n) : Hy ℕ := by
  classical
  let s := g_surj ℕ (germEquiv ℕ n)
  let j := s.choose
  let ns := s.choose_spec.choose
  have htok : (HFin n).token = g j (fun i => Fin (ns i)) := by
    rw [HFin, Obj.token_ofToken, ← s.choose_spec.choose_spec]; rfl
  let px := exists_pay ((tok_payload x).trans htok)
  exact germ px.choose.stage (fun i => (px.choose_spec.choose i).val)

class HIdx (I : Obj.{0}) where
  idxFin : FintObj I
  idxDec : DecEqObj I

def ieval {A B : Obj.{0}} (f : Arr A B) (x : A) : B := by
  classical
  let pt := obj_pair_tok A B
  let j := pt.choose
  let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hA : A.token = g j α := pt.choose_spec.choose_spec.choose_spec.1
  have hB : B.token = g j β := pt.choose_spec.choose_spec.choose_spec.2
  have hF : (Arr A B).token = g j (fun i => α i → β i) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hB]; rfl
  let pf := exists_pay ((tok_payload f).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let px := exists_pay ((tok_payload x).trans (hA.trans (g_reidx rf α).symm))
  let rx := px.choose
  let xv := px.choose_spec.choose
  let d := pay rx.stage (fun i => fv (rx i) (xv i))
  have hd : tok d = B.token := (tok_pay rx.stage _).trans (by
    change g rx.stage (fun i => β (rf (rx i))) = B.token
    rw [g_reidx rx (fun i => β (rf i)), g_reidx rf β, hB])
  exact fromPayload B d hd

instance {A B : Obj.{0}} : CoeFun (Arr A B) (fun _ => A → B) := ⟨ieval⟩

def HMatrix.entry {I J : Obj.{0}} {R : Type} (M : HMatrix I J R) (i : I) (j : J) : Hy R := by
  classical
  let pt := obj_pair_tok I J
  let s := pt.choose
  let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hI : I.token = g s α := pt.choose_spec.choose_spec.choose_spec.1
  have hJ : J.token = g s β := pt.choose_spec.choose_spec.choose_spec.2
  have hM : (HMatrix I J R).token = g s (fun k => Matrix (α k) (β k) R) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hI, hJ]; rfl
  let pm := exists_pay ((tok_payload M).trans hM)
  let rm := pm.choose
  let mv := pm.choose_spec.choose
  let pi := exists_pay ((tok_payload i).trans (hI.trans (g_reidx rm α).symm))
  let ri := pi.choose
  let iv := pi.choose_spec.choose
  let pj := exists_pay ((tok_payload j).trans (hJ.trans (g_reidx (rm.comp ri) β).symm))
  let rj := pj.choose
  let jv := pj.choose_spec.choose
  exact germ rj.stage (fun k => mv (ri (rj k)) (iv (rj k)) (jv k))

instance {I J : Obj.{0}} {R : Type} : CoeFun (HMatrix I J R) (fun _ => I → J → Hy R) :=
  ⟨HMatrix.entry⟩

abbrev tokStage (I : Obj.{0}) : Stage := (obj_single_tok I).choose
abbrev tokRep (I : Obj.{0}) : Sample → Type := (obj_single_tok I).choose_spec.choose
theorem tok_eq (I : Obj.{0}) : I.token = g (tokStage I) (tokRep I) :=
  (obj_single_tok I).choose_spec.choose_spec

theorem hmat_tok (I : Obj.{0}) (R : Type) :
    (HMatrix I I R).token = G.map (fun α : Type => Matrix α α R) I.token := by
  rw [HMatrix, obj₂, Obj.token_ofToken]
  obtain ⟨j, α, hα⟩ := g_surj Type I.token
  rw [← hα]; rfl

def dToMat (α R : Type) [Zero R] (d : D.{0}) : Matrix α α R :=
  if h : d.type = Matrix α α R then cast h d.val else 0

theorem dToMat_mk {α R : Type} [Zero R] (v : Matrix α α R) :
    dToMat α R ⟨Matrix α α R, v⟩ = v := by
  unfold dToMat; exact dif_pos rfl

def G.map₃ {α β γ δ : Type u} (f : α → β → γ → δ) (a : G α) (b : G β) (c : G γ) : G δ :=
  ⟨Germ.map₂ (fun p z => f p.1 p.2 z) (Germ.map₂ Prod.mk a.1 b.1) c.1, by
    let j := (support a).joint ((support b).joint (support c))
    obtain ⟨xa, ha⟩ := support_le (d := a) (j := j) (Stage.le_joint_left ..)
    obtain ⟨xb, hb⟩ := support_le (d := b) (j := j) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
    obtain ⟨xc, hc⟩ := support_le (d := c) (j := j) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
    refine ⟨j, fun k => f (xa k) (xb k) (xc k), ?_⟩
    rw [← ha, ← hb, ← hc]; rfl⟩

theorem G.map₃_g {α β γ δ : Type u} (f : α → β → γ → δ) (j : Stage)
    (a : Sample → α) (b : Sample → β) (c : Sample → γ) :
    G.map₃ f (g j a) (g j b) (g j c) = g j (fun k => f (a k) (b k) (c k)) := rfl

def hidxTok (I : Obj.{0}) (hI : HIdx I) :
    G (Σ α : Type, Fintype α × DecidableEq α) :=
  G.map₃ (fun α f d =>
    if h : f.type = Fintype α ∧ d.type = DecidableEq α then
      ⟨α, cast h.1 f.val, cast h.2 d.val⟩
    else ⟨PUnit, inferInstance, inferInstance⟩)
    I.token (payload hI.idxFin) (payload hI.idxDec)

private def hmatZ {I : Obj.{0}} {R : Type} [Zero R] : HMatrix I I R :=
  let d := G.map (fun α : Type => (⟨Matrix α α R, (0 : Matrix α α R)⟩ : D.{0})) I.token
  have hd : tok d = (HMatrix I I R).token := by
    dsimp only [d]; rw [hmat_tok I R]
    obtain ⟨j, α, hα⟩ := g_surj Type I.token
    rw [← hα]; rfl
  fromPayload _ d hd

private def hmatOne {I : Obj.{0}} {R : Type} [Zero R] [One R] [hI : HIdx I] : HMatrix I I R :=
  let d := G.map₂ (fun (α : Type) (ed : D.{0}) =>
    if h : ed.type = DecidableEq α then
      letI := cast h ed.val
      (⟨Matrix α α R, (1 : Matrix α α R)⟩ : D.{0})
    else ⟨Matrix α α R, 0⟩) I.token (payload hI.idxDec)
  have hd : tok d = (HMatrix I I R).token := by
    have hmap : ∀ (α : Type) (ed : D.{0}), (if h : ed.type = DecidableEq α then
        (letI := cast h ed.val; (⟨Matrix α α R, (1 : Matrix α α R)⟩ : D.{0}))
      else ⟨Matrix α α R, 0⟩).type = Matrix α α R := fun α ed => by split <;> rfl
    dsimp only [d]; rw [hmat_tok I R]
    obtain ⟨j, α, d0, hα, hd0⟩ := pair_surj I.token (payload hI.idxDec)
    rw [← hα, ← hd0]
    apply Subtype.ext
    change (↑(fun w => (if h : (d0 (trim j w)).type = DecidableEq (α (trim j w)) then
        (letI := cast h (d0 (trim j w)).val; (⟨Matrix (α (trim j w)) (α (trim j w)) R, (1 : Matrix _ _ R)⟩ : D.{0}))
      else ⟨Matrix (α (trim j w)) (α (trim j w)) R, 0⟩).type) : Germ full Type) = _
    simp only [hmap]; rfl
  fromPayload _ d hd

private def hmatMap₁ {I : Obj.{0}} {R : Type} [Zero R]
    (op : ∀ {α : Type}, Matrix α α R → Matrix α α R)
    (A : HMatrix I I R) : HMatrix I I R :=
  let d := G.map₂ (fun (α : Type) (a : D.{0}) =>
    (⟨Matrix α α R, op (dToMat α R a)⟩ : D.{0})) I.token (payload A)
  have hd : tok d = (HMatrix I I R).token := by
    dsimp only [d]; rw [hmat_tok I R]
    obtain ⟨j, α, a0, hα, ha0⟩ := pair_surj I.token (payload A)
    rw [← hα, ← ha0]; rfl
  fromPayload _ d hd

private def hmatMap₂ {I : Obj.{0}} {R : Type} [Zero R]
    (op : ∀ {α : Type}, Matrix α α R → Matrix α α R → Matrix α α R)
    (A B : HMatrix I I R) : HMatrix I I R :=
  let d := G.map₃ (fun (α : Type) (a b : D.{0}) =>
    (⟨Matrix α α R, op (dToMat α R a) (dToMat α R b)⟩ : D.{0})) I.token (payload A) (payload B)
  have hd : tok d = (HMatrix I I R).token := by
    dsimp only [d]; rw [hmat_tok I R]
    let j := (support I.token).joint ((support (payload A)).joint (support (payload B)))
    obtain ⟨α, hα⟩ := support_le (d := I.token) (j := j) (Stage.le_joint_left ..)
    obtain ⟨a0, ha⟩ := support_le (d := payload A) (j := j) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
    obtain ⟨b0, hb⟩ := support_le (d := payload B) (j := j) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
    rw [← hα, ← ha, ← hb]; rfl
  fromPayload _ d hd

private def hmatMul {I : Obj.{0}} {R : Type} [Semiring R] [hI : HIdx I]
    (A B : HMatrix I I R) : HMatrix I I R :=
  let d := G.map₂ (fun (p : Σ α : Type, Fintype α × DecidableEq α) (ab : D.{0} × D.{0}) =>
    letI := p.2.1; letI := p.2.2
    (⟨Matrix p.1 p.1 R, dToMat p.1 R ab.1 * dToMat p.1 R ab.2⟩ : D.{0}))
    (hidxTok I hI) (G.map₂ Prod.mk (payload A) (payload B))
  have hd : tok d = (HMatrix I I R).token := by
    dsimp only [d, hidxTok]; rw [hmat_tok I R]
    let j := (support I.token).joint ((support (payload hI.idxFin)).joint
      ((support (payload hI.idxDec)).joint ((support (payload A)).joint (support (payload B)))))
    obtain ⟨α, hα⟩ := support_le (d := I.token) (j := j) (Stage.le_joint_left ..)
    obtain ⟨f0, hf⟩ := support_le (d := payload hI.idxFin) (j := j)
      ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
    obtain ⟨d0, hd0⟩ := support_le (d := payload hI.idxDec) (j := j)
      ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))
    obtain ⟨a0, ha⟩ := support_le (d := payload A) (j := j)
      ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))))
    obtain ⟨b0, hb⟩ := support_le (d := payload B) (j := j)
      ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))))
    have hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k) := by
      have := (tok_payload hI.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, ← hα])
      rw [← hf] at this; exact geq.mp this
    have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
      have := (tok_payload hI.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, ← hα])
      rw [← hd0] at this; exact geq.mp this
    rw [← hα, ← hf, ← hd0, ← ha, ← hb]
    simp only [tok, G.map_g, G.map₂_g, G.map₃_g]
    apply geq.mpr
    refine (hF'.and hD').mono fun k hfd => ?_
    dsimp only; rw [dite_eq_left hfd]
  fromPayload _ d hd

instance {I : Obj.{0}} {R : Type} [Zero R] : Zero (HMatrix I I R) := ⟨hmatZ⟩
instance {I : Obj.{0}} {R : Type} [Zero R] [Add R] : Add (HMatrix I I R) := ⟨hmatMap₂ (· + ·)⟩
instance {I : Obj.{0}} {R : Type} [Zero R] [Neg R] : Neg (HMatrix I I R) := ⟨hmatMap₁ Neg.neg⟩
instance {I : Obj.{0}} {R : Type} [Zero R] [Sub R] : Sub (HMatrix I I R) := ⟨hmatMap₂ (· - ·)⟩
instance {I : Obj.{0}} {R : Type} [Zero R] [One R] [HIdx I] : One (HMatrix I I R) := ⟨hmatOne⟩
instance {I : Obj.{0}} {R : Type} [Semiring R] [HIdx I] : Mul (HMatrix I I R) := ⟨hmatMul⟩

private theorem payload_fromPayload' {I : Obj.{0}} (d : G D.{0}) (hd : tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private theorem hmat_repack {I : Obj.{0}} {R : Type} [Zero R] (A : HMatrix I I R)
    {j : Stage} {α : Sample → Type} {a : Sample → D.{0}}
    (hα : I.token = g j α) (ha : payload A = g j a) :
    ∀ᶠ k in base j, (⟨Matrix (α k) (α k) R, dToMat (α k) R (a k)⟩ : D.{0}) = a k := by
  have ht : ∀ᶠ k in base j, (a k).type = Matrix (α k) (α k) R := by
    have := (tok_payload A).trans ((hmat_tok I R).trans (by rw [hα]))
    rw [ha] at this; exact geq.mp this
  refine ht.mono fun k hk => ?_
  rcases h : a k with ⟨t, v⟩
  simp only [h] at hk ⊢
  subst hk
  simp [dToMat]

private theorem hmat_idx_stage {I : Obj.{0}} (hI : HIdx I) (j0 : Stage) :
    ∃ (j : Stage), j0 ≤ j ∧
      ∃ (α : Sample → Type) (f0 d0 : Sample → D.{0}),
        I.token = g j α ∧ payload hI.idxFin = g j f0 ∧ payload hI.idxDec = g j d0 ∧
        (∀ᶠ k in base j, (f0 k).type = Fintype (α k)) ∧
        (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) := by
  let j := j0.joint ((support I.token).joint ((support (payload hI.idxFin)).joint (support (payload hI.idxDec))))
  obtain ⟨α, hα⟩ := support_le (d := I.token) (j := j)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  obtain ⟨f0, hf⟩ := support_le (d := payload hI.idxFin) (j := j)
    ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))
  obtain ⟨d0, hd0⟩ := support_le (d := payload hI.idxDec) (j := j)
    ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))
  have hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k) := by
    have := (tok_payload hI.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, ← hα])
    rw [← hf] at this; exact geq.mp this
  have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
    have := (tok_payload hI.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, ← hα])
    rw [← hd0] at this; exact geq.mp this
  exact ⟨j, Stage.le_joint_left .., α, f0, d0, hα.symm, hf.symm, hd0.symm, hF', hD'⟩

private theorem hmat_triple_stage {I : Obj.{0}} {R : Type} (hI : HIdx I)
    (A B C : HMatrix I I R) :
    ∃ (j : Stage) (α : Sample → Type) (f0 d0 a0 b0 c0 : Sample → D.{0}),
      I.token = g j α ∧ payload hI.idxFin = g j f0 ∧ payload hI.idxDec = g j d0 ∧
      payload A = g j a0 ∧ payload B = g j b0 ∧ payload C = g j c0 ∧
      (∀ᶠ k in base j, (f0 k).type = Fintype (α k)) ∧
      (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) := by
  let j0 := (support (payload A)).joint ((support (payload B)).joint (support (payload C)))
  obtain ⟨j, hj, α, f0, d0, hα, hf, hd0, hF', hD'⟩ := hmat_idx_stage hI j0
  obtain ⟨a0, ha⟩ := support_le (d := payload A) (j := j) ((Stage.le_joint_left ..).trans hj)
  obtain ⟨b0, hb⟩ := support_le (d := payload B) (j := j) (((Stage.le_joint_left ..).trans (Stage.le_joint_right ..)).trans hj)
  obtain ⟨c0, hc⟩ := support_le (d := payload C) (j := j) (((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)).trans hj)
  exact ⟨j, α, f0, d0, a0, b0, c0, hα, hf, hd0, ha.symm, hb.symm, hc.symm, hF', hD'⟩

instance {I : Obj.{0}} {R : Type} [Ring R] [hI : HIdx I] : Ring (HMatrix I I R) :=
  { add_assoc := fun A B C => by
      obtain ⟨j, α, _, _, a0, b0, c0, hα, _, _, ha, hb, hc, _, _⟩ := hmat_triple_stage hI A B C
      apply payload_inj; change payload (hmatMap₂ (· + ·) (hmatMap₂ (· + ·) A B) C) = payload (hmatMap₂ (· + ·) A (hmatMap₂ (· + ·) B C))
      simp only [hmatMap₂, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha, hb, hc]
      apply geq.mpr; refine Eventually.of_forall fun k => ?_
      change (⟨Matrix (α k) (α k) R, dToMat (α k) R ⟨Matrix (α k) (α k) R, dToMat (α k) R (a0 k) + dToMat (α k) R (b0 k)⟩ + dToMat (α k) R (c0 k)⟩ : D.{0}) =
        ⟨Matrix (α k) (α k) R, dToMat (α k) R (a0 k) + dToMat (α k) R ⟨Matrix (α k) (α k) R, dToMat (α k) R (b0 k) + dToMat (α k) R (c0 k)⟩⟩
      simp only [dToMat_mk, add_assoc],
    zero_add := fun A => by
      obtain ⟨j, α, _, _, a0, _, _, hα, _, _, ha, _, _, _, _⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMap₂ (· + ·) hmatZ A) = payload A
      simp only [hmatMap₂, hmatZ, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha]
      exact geq.mpr ((hmat_repack A hα ha).mono fun k hk => by
        change (⟨Matrix (α k) (α k) R, dToMat (α k) R ⟨Matrix (α k) (α k) R, 0⟩ + dToMat (α k) R (a0 k)⟩ : D.{0}) = a0 k
        simp only [dToMat_mk, zero_add, hk]), add_zero := fun A => by
      obtain ⟨j, α, _, _, a0, _, _, hα, _, _, ha, _, _, _, _⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMap₂ (· + ·) A hmatZ) = payload A
      simp only [hmatMap₂, hmatZ, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha]
      exact geq.mpr ((hmat_repack A hα ha).mono fun k hk => by
        change (⟨Matrix (α k) (α k) R, dToMat (α k) R (a0 k) + dToMat (α k) R ⟨Matrix (α k) (α k) R, 0⟩⟩ : D.{0}) = a0 k
        simp only [dToMat_mk, add_zero, hk]), add_comm := fun A B => by
      obtain ⟨j, α, _, _, a0, b0, _, hα, _, _, ha, hb, _, _, _⟩ := hmat_triple_stage hI A B A
      apply payload_inj; change payload (hmatMap₂ (· + ·) A B) = payload (hmatMap₂ (· + ·) B A)
      simp only [hmatMap₂, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha, hb]
      exact geq.mpr (Eventually.of_forall fun k => by
        change (⟨Matrix (α k) (α k) R, dToMat (α k) R (a0 k) + dToMat (α k) R (b0 k)⟩ : D.{0}) =
          ⟨Matrix (α k) (α k) R, dToMat (α k) R (b0 k) + dToMat (α k) R (a0 k)⟩
        rw [add_comm]),
    neg_add_cancel := fun A => by
      obtain ⟨j, α, _, _, a0, _, _, hα, _, _, ha, _, _, _, _⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMap₂ (· + ·) (hmatMap₁ Neg.neg A) A) = payload hmatZ
      simp only [hmatMap₂, hmatMap₁, hmatZ, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha]
      exact geq.mpr (Eventually.of_forall fun k => by
        change (⟨Matrix (α k) (α k) R, dToMat (α k) R ⟨Matrix (α k) (α k) R, -dToMat (α k) R (a0 k)⟩ + dToMat (α k) R (a0 k)⟩ : D.{0}) =
          ⟨Matrix (α k) (α k) R, 0⟩
        simp only [dToMat_mk, neg_add_cancel]),
    sub := (· - ·),
    sub_eq_add_neg := fun A B => by
      obtain ⟨j, α, _, _, a0, b0, _, hα, _, _, ha, hb, _, _, _⟩ := hmat_triple_stage hI A B A
      apply payload_inj; change payload (hmatMap₂ (· - ·) A B) = payload (hmatMap₂ (· + ·) A (hmatMap₁ Neg.neg B))
      simp only [hmatMap₂, hmatMap₁, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha, hb]
      exact geq.mpr (Eventually.of_forall fun k => by
        change (⟨Matrix (α k) (α k) R, dToMat (α k) R (a0 k) - dToMat (α k) R (b0 k)⟩ : D.{0}) =
          ⟨Matrix (α k) (α k) R, dToMat (α k) R (a0 k) + dToMat (α k) R ⟨Matrix (α k) (α k) R, -dToMat (α k) R (b0 k)⟩⟩
        simp only [dToMat_mk, sub_eq_add_neg]),
    nsmul := fun n A => hmatMap₁ (fun M => n • M) A,
    nsmul_zero := fun A => by
      obtain ⟨j, α, _, _, a0, _, _, hα, _, _, ha, _, _, _, _⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMap₁ (fun M => (0 : ℕ) • M) A) = payload hmatZ
      simp only [hmatMap₁, hmatZ, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha]
      exact geq.mpr (Eventually.of_forall fun k => by
        change (⟨Matrix (α k) (α k) R, (0 : ℕ) • dToMat (α k) R (a0 k)⟩ : D.{0}) = ⟨Matrix (α k) (α k) R, 0⟩
        simp only [zero_nsmul]),
    nsmul_succ := fun n A => by
      obtain ⟨j, α, _, _, a0, _, _, hα, _, _, ha, _, _, _, _⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMap₁ (fun M => (n + 1) • M) A) = payload (hmatMap₂ (· + ·) (hmatMap₁ (fun M => n • M) A) A)
      simp only [hmatMap₁, hmatMap₂, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha]
      exact geq.mpr (Eventually.of_forall fun k => by
        change (⟨Matrix (α k) (α k) R, (n + 1) • dToMat (α k) R (a0 k)⟩ : D.{0}) =
          ⟨Matrix (α k) (α k) R, dToMat (α k) R ⟨Matrix (α k) (α k) R, n • dToMat (α k) R (a0 k)⟩ + dToMat (α k) R (a0 k)⟩
        simp only [dToMat_mk, succ_nsmul]),
    zsmul := fun z A => hmatMap₁ (fun M => z • M) A,
    zsmul_zero' := fun A => by
      obtain ⟨j, α, _, _, a0, _, _, hα, _, _, ha, _, _, _, _⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMap₁ (fun M => (0 : ℤ) • M) A) = payload hmatZ
      simp only [hmatMap₁, hmatZ, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha]
      exact geq.mpr (Eventually.of_forall fun k => by
        change (⟨Matrix (α k) (α k) R, (0 : ℤ) • dToMat (α k) R (a0 k)⟩ : D.{0}) = ⟨Matrix (α k) (α k) R, 0⟩
        simp only [zero_zsmul]),
    zsmul_succ' := fun n A => by
      obtain ⟨j, α, _, _, a0, _, _, hα, _, _, ha, _, _, _, _⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMap₁ (fun M => (Int.ofNat n.succ) • M) A) = payload (hmatMap₂ (· + ·) (hmatMap₁ (fun M => (Int.ofNat n) • M) A) A)
      simp only [hmatMap₁, hmatMap₂, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha]
      exact geq.mpr (Eventually.of_forall fun k => by
        change (⟨Matrix (α k) (α k) R, (Int.ofNat n.succ) • dToMat (α k) R (a0 k)⟩ : D.{0}) =
          ⟨Matrix (α k) (α k) R, dToMat (α k) R ⟨Matrix (α k) (α k) R, (Int.ofNat n) • dToMat (α k) R (a0 k)⟩ + dToMat (α k) R (a0 k)⟩
        simp only [dToMat_mk, SubNegMonoid.zsmul_succ', Int.ofNat_eq_natCast]),
    zsmul_neg' := fun n A => by
      obtain ⟨j, α, _, _, a0, _, _, hα, _, _, ha, _, _, _, _⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMap₁ (fun M => (Int.negSucc n) • M) A) = payload (hmatMap₁ Neg.neg (hmatMap₁ (fun M => ((n.succ : ℕ) : ℤ) • M) A))
      simp only [hmatMap₁, payload_fromPayload', G.map_g, G.map₂_g, G.map₃_g, hα, ha]
      exact geq.mpr (Eventually.of_forall fun k => by
        change (⟨Matrix (α k) (α k) R, (Int.negSucc n) • dToMat (α k) R (a0 k)⟩ : D.{0}) =
          ⟨Matrix (α k) (α k) R, -dToMat (α k) R ⟨Matrix (α k) (α k) R, ((n.succ : ℕ) : ℤ) • dToMat (α k) R (a0 k)⟩⟩
        simp only [dToMat_mk, SubNegMonoid.zsmul_neg']),
    mul_assoc := fun A B C => by
      obtain ⟨j, α, f0, d0, a0, b0, c0, hα, hf, hd0, ha, hb, hc, hF', hD'⟩ := hmat_triple_stage hI A B C
      apply payload_inj; change payload (hmatMul (hmatMul A B) C) = payload (hmatMul A (hmatMul B C))
      simp only [hmatMul, hidxTok, payload_fromPayload', hα, hf, hd0, G.map_g, G.map₂_g, G.map₃_g, ha, hb, hc]
      exact geq.mpr ((hF'.and hD').mono fun k hfd => by
        dsimp only; rw [dite_eq_left hfd]; simp only [dToMat_mk, Matrix.mul_assoc]),
    one_mul := fun A => by
      obtain ⟨j, α, f0, d0, a0, _, _, hα, hf, hd0, ha, _, _, hF', hD'⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMul hmatOne A) = payload A
      simp only [hmatMul, hmatOne, hidxTok, payload_fromPayload', hα, hf, hd0, G.map_g, G.map₂_g, G.map₃_g, ha]
      exact geq.mpr (((hF'.and hD').and (hmat_repack A hα ha)).mono fun k ⟨hfd, hpk⟩ => by
        dsimp only; rw [dite_eq_left hfd, dite_eq_left hfd.2]; simp only [dToMat_mk, Matrix.one_mul, hpk]),
    mul_one := fun A => by
      obtain ⟨j, α, f0, d0, a0, _, _, hα, hf, hd0, ha, _, _, hF', hD'⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMul A hmatOne) = payload A
      simp only [hmatMul, hmatOne, hidxTok, payload_fromPayload', hα, hf, hd0, G.map_g, G.map₂_g, G.map₃_g, ha]
      exact geq.mpr (((hF'.and hD').and (hmat_repack A hα ha)).mono fun k ⟨hfd, hpk⟩ => by
        dsimp only; rw [dite_eq_left hfd, dite_eq_left hfd.2]; simp only [dToMat_mk, Matrix.mul_one, hpk]),
    left_distrib := fun A B C => by
      obtain ⟨j, α, f0, d0, a0, b0, c0, hα, hf, hd0, ha, hb, hc, hF', hD'⟩ := hmat_triple_stage hI A B C
      apply payload_inj; change payload (hmatMul A (hmatMap₂ (· + ·) B C)) = payload (hmatMap₂ (· + ·) (hmatMul A B) (hmatMul A C))
      simp only [hmatMul, hmatMap₂, hidxTok, payload_fromPayload', hα, hf, hd0, G.map_g, G.map₂_g, G.map₃_g, ha, hb, hc]
      exact geq.mpr ((hF'.and hD').mono fun k hfd => by
        dsimp only; rw [dite_eq_left hfd]; simp only [dToMat_mk, Matrix.mul_add]),
    right_distrib := fun A B C => by
      obtain ⟨j, α, f0, d0, a0, b0, c0, hα, hf, hd0, ha, hb, hc, hF', hD'⟩ := hmat_triple_stage hI A B C
      apply payload_inj; change payload (hmatMul (hmatMap₂ (· + ·) A B) C) = payload (hmatMap₂ (· + ·) (hmatMul A C) (hmatMul B C))
      simp only [hmatMul, hmatMap₂, hidxTok, payload_fromPayload', hα, hf, hd0, G.map_g, G.map₂_g, G.map₃_g, ha, hb, hc]
      exact geq.mpr ((hF'.and hD').mono fun k hfd => by
        dsimp only; rw [dite_eq_left hfd]; simp only [dToMat_mk, Matrix.add_mul]),
    zero_mul := fun A => by
      obtain ⟨j, α, f0, d0, a0, _, _, hα, hf, hd0, ha, _, _, hF', hD'⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMul hmatZ A) = payload hmatZ
      simp only [hmatMul, hmatZ, hidxTok, payload_fromPayload', hα, hf, hd0, G.map_g, G.map₂_g, G.map₃_g, ha]
      exact geq.mpr ((hF'.and hD').mono fun k hfd => by
        dsimp only; rw [dite_eq_left hfd]; simp only [dToMat_mk, Matrix.zero_mul]),
    mul_zero := fun A => by
      obtain ⟨j, α, f0, d0, a0, _, _, hα, hf, hd0, ha, _, _, hF', hD'⟩ := hmat_triple_stage hI A A A
      apply payload_inj; change payload (hmatMul A hmatZ) = payload hmatZ
      simp only [hmatMul, hmatZ, hidxTok, payload_fromPayload', hα, hf, hd0, G.map_g, G.map₂_g, G.map₃_g, ha]
      exact geq.mpr ((hF'.and hD').mono fun k hfd => by
        dsimp only; rw [dite_eq_left hfd]; simp only [dToMat_mk, Matrix.mul_zero]) }

end Conjectures.Bsd.ShaAvArenaV2.NSA
