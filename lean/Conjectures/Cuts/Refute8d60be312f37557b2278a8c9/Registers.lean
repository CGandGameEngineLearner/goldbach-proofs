import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.G.Frame -/
noncomputable section FromHWGFrame

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

structure Frame where
  Reg : Type 1
  box : Reg → Reg → Reg
  unit : Reg
  Gate : Reg → Reg → Type 1
  Ω : Type 1
  [axes : Nonempty Ω]
  L : Reg → Ω → Type 1
  [ne (A ω) : Nonempty (L A ω)]
  [sub (ω) : Subsingleton (L unit ω)]
  pack : ∀ {A B ω}, L A ω × L B ω ≃ L (box A B) ω
  eval : ∀ {A B}, Gate A B → ∀ ω, L A ω ≃ L B ω
  faithful {A B} {g h : Gate A B} (eq : ∀ ω x, eval g ω x = eval h ω x) : g = h
  id : (A : Reg) → Gate A A
  inv : ∀ {A B}, Gate A B → Gate B A
  seq : ∀ {A B C}, Gate A B → Gate B C → Gate A C
  par : ∀ {A B C D}, Gate A B → Gate C D → Gate (box A C) (box B D)
  swap : (A B : Reg) → Gate (box A B) (box B A)
  assoc : (A B C : Reg) → Gate (box (box A B) C) (box A (box B C))
  unitor : (A : Reg) → Gate (box A unit) A
  eval_id (A ω x) : eval (id A) ω x = x
  eval_inv {A B} (g : Gate A B) (ω) : eval (inv g) ω = (eval g ω).symm
  eval_seq {A B C} (g : Gate A B) (h : Gate B C) (ω x) :
    eval (seq g h) ω x = eval h ω (eval g ω x)
  eval_par {A B C D} (g : Gate A B) (h : Gate C D) (ω a c) :
    eval (par g h) ω (pack (a, c)) = pack (eval g ω a, eval h ω c)
  eval_swap (A B ω a b) : eval (swap A B) ω (pack (a, b)) = pack (b, a)
  eval_assoc (A B C ω a b c) :
    eval (assoc A B C) ω (pack (pack (a, b), c)) = pack (a, pack (b, c))
  eval_unitor (A ω a u) : eval (unitor A) ω (pack (a, u)) = a

instance frameAxes (F : Frame) : Nonempty F.Ω := F.axes
instance frameLabels (F : Frame) (A ω) : Nonempty (F.L A ω) := F.ne A ω
instance frameUnit (F : Frame) (ω) : Subsingleton (F.L F.unit ω) := F.sub ω

instance : CoeSort Frame (Type 1) := ⟨Frame.Reg⟩

@[simp] alias Frame_eval_id_rule := Frame.eval_id
@[simp] alias Frame_eval_seq_rule := Frame.eval_seq
@[simp] alias Frame_eval_par_rule := Frame.eval_par
@[simp] alias Frame_eval_swap_rule := Frame.eval_swap
@[simp] alias Frame_eval_assoc_rule := Frame.eval_assoc
@[simp] alias Frame_eval_unitor_rule := Frame.eval_unitor

namespace Frame

variable {F : Frame} {A B C D E G : F}

theorem forall_pack {ω : F.Ω} (p : F.L ((Frame.box _ A B)) ω → Prop) :
    (∀ x, p x) ↔ ∀ a b, p (F.pack (a, b)) := by
  refine ⟨fun h a b => h _, fun h x => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := F.pack.surjective x
  exact h a b

@[simp] theorem id_seq (g : (Frame.Gate _ A B)) : (Frame.seq _ (F.id A) g) = g :=
  F.faithful (by simp)

@[simp] theorem seq_id (g : (Frame.Gate _ A B)) : (Frame.seq _ g (F.id B)) = g :=
  F.faithful (by simp)

theorem seq_seq (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ B C)) (i : (Frame.Gate _ C D)) :
    (Frame.seq _ (((Frame.seq _ g h))) i) = (Frame.seq _ g (Frame.seq _ h i)) :=
  F.faithful (by simp)

@[simp] theorem seq_inv (g : (Frame.Gate _ A B)) : (Frame.seq _ g (Frame.inv _ g)) = F.id A :=
  F.faithful (by simp [eval_inv])

@[simp] theorem inv_seq_self (g : (Frame.Gate _ A B)) : (Frame.seq _ (Frame.inv _ g) g) = F.id B :=
  F.faithful (by simp [eval_inv])

theorem eq_inv_of_seq (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ B A)) (e : (Frame.seq _ g h) = F.id A) :
    h = (Frame.inv _ g) := by
  rw [← seq_id (Frame.inv _ g), ← e, ← seq_seq, inv_seq_self, id_seq]

@[simp] theorem inv_inv (g : (Frame.Gate _ A B)) : (Frame.inv _ (Frame.inv _ g)) = g :=
  (eq_inv_of_seq _ _ (inv_seq_self g)).symm

@[simp] theorem inv_id (A : F) : (Frame.inv _ (F.id A)) = F.id A :=
  (eq_inv_of_seq _ _ (id_seq _)).symm

@[simp] theorem inv_seq (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ B C)) :
    (Frame.inv _ (((Frame.seq _ g h)))) = (Frame.seq _ (Frame.inv _ h) (Frame.inv _ g)) :=
  (eq_inv_of_seq _ _ (F.faithful (by simp [eval_inv]))).symm

@[simp] theorem par_id (A B : F) : (Frame.par _ (F.id A) (F.id B)) = F.id ((Frame.box _ A B)) :=
  F.faithful (by simp [forall_pack])

theorem par_seq (g : (Frame.Gate _ A B)) (g' : (Frame.Gate _ B C)) (h : (Frame.Gate _ D E)) (h' : (Frame.Gate _ E G)) :
    (Frame.par _ (((Frame.seq _ g g'))) (((Frame.seq _ h h')))) = (Frame.seq _ (Frame.par _ g h) (Frame.par _ g' h')) :=
  F.faithful (by simp [forall_pack])

@[simp] theorem inv_par (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ C D)) :
    (Frame.inv _ (((Frame.par _ g h)))) = (Frame.par _ (Frame.inv _ g) (Frame.inv _ h)) :=
  (eq_inv_of_seq _ _ (by rw [← par_seq, seq_inv, seq_inv, par_id])).symm

@[simp] theorem inv_swap (A B : F) : (Frame.inv _ (F.swap A B)) = F.swap B A :=
  (eq_inv_of_seq _ _ (F.faithful (by simp [forall_pack]))).symm

@[simp] theorem eval_after_inv (g : (Frame.Gate _ A B)) (ω b) :
    F.eval g ω (F.eval (Frame.inv _ g) ω b) = b := by simp [eval_inv]

@[simp] theorem eval_inv_after (g : (Frame.Gate _ A B)) (ω a) :
    F.eval (Frame.inv _ g) ω (F.eval g ω a) = a := by simp [eval_inv]

theorem eval_inv_of (g : (Frame.Gate _ A B)) {ω} {a b} (e : F.eval g ω a = b) :
    F.eval (Frame.inv _ g) ω b = a := by rw [← e, eval_inv_after]

@[simp] theorem eval_inv_assoc (A B C : F) (ω a b c) :
    F.eval (Frame.inv _ (F.assoc A B C)) ω (F.pack (a, F.pack (b, c))) =
      F.pack (F.pack (a, b), c) := eval_inv_of _ (F.eval_assoc ..)

def dot (F : Frame) (ω : F.Ω) : F.L F.unit ω := Classical.choice inferInstance

theorem forall_dot {ω : F.Ω} (p : F.L F.unit ω → Prop) :
    (∀ x, p x) ↔ p (F.dot ω) :=
  ⟨fun h => h _, fun h x => Subsingleton.elim (F.dot ω) x ▸ h⟩

@[simp] theorem eval_inv_unitor (A : F) (ω a) :
    F.eval (Frame.inv _ (F.unitor A)) ω a = F.pack (a, F.dot ω) :=
  eval_inv_of _ (F.eval_unitor ..)

def shuffle (F : Frame) (A B C D : F) :
    (Frame.Gate _ (Frame.box _ (((Frame.box _ A B))) (Frame.box _ C D)) (Frame.box _ (((Frame.box _ A C))) (Frame.box _ B D))) :=
  (Frame.seq _ (F.assoc A B _)
  (Frame.seq _ (Frame.par _ (F.id A) (((Frame.seq _ (Frame.inv _ (F.assoc B C D)) (Frame.seq _ (Frame.par _ (F.swap B C) (F.id D)) (F.assoc C B D))))))
  (Frame.inv _ (F.assoc A C _))))

@[simp] theorem eval_shuffle (A B C D : F) (ω a b c d) :
    F.eval (F.shuffle A B C D) ω (F.pack (F.pack (a, b), F.pack (c, d))) =
      F.pack (F.pack (a, c), F.pack (b, d)) := by simp [shuffle]

@[simp] theorem inv_shuffle (A B C D : F) :
    (Frame.inv _ (F.shuffle A B C D)) = F.shuffle A C B D :=
  (eq_inv_of_seq _ _ (F.faithful (by simp [forall_pack]))).symm

end Frame

structure Recode (F G : Frame) where
  obj : F → G
  map : ∀ {A B}, ((Frame.Gate _ A B)) → ((Frame.Gate _ (obj A) (obj B)))
  zip (A B) : (Frame.Gate _ (Frame.box _ (obj A) (obj B)) (obj ((Frame.box _ A B))))
  start : (Frame.Gate _ G.unit (obj F.unit))
  map_id (A) : map (F.id A) = G.id (obj A)
  map_seq {A B C} (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ B C)) : map ((Frame.seq _ g h)) = (Frame.seq _ (map g) (map h))
  zip_par {A B C D} (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ C D)) :
    (Frame.seq _ (zip A C) (map ((Frame.par _ g h)))) = (Frame.seq _ (Frame.par _ (map g) (map h)) (zip B D))
  zip_swap (A B) :
    (Frame.seq _ (zip A B) (map (F.swap A B))) = (Frame.seq _ (G.swap _ _) (zip B A))
  zip_assoc (A B C) :
    (Frame.seq _ (Frame.par _ (zip A B) (G.id _)) (Frame.seq _ (zip _ C) (map (F.assoc A B C)))) =
      (Frame.seq _ (G.assoc _ _ _) (Frame.seq _ (Frame.par _ (G.id _) (zip B C)) (zip A _)))
  zip_unitor (A) :
    (Frame.seq _ (Frame.par _ (G.id _) start) (Frame.seq _ (zip A _) (map (F.unitor A)))) = G.unitor (obj A)

namespace Recode

variable {F G : Frame}
instance : CoeFun (Recode F G) (fun _ => F → G) := ⟨obj⟩

abbrev refl (F : Frame) : Recode F F where
  obj A := A
  map g := g
  zip A B := F.id _
  start := F.id _
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par _ _ := by simp
  zip_swap _ _ := by simp
  zip_assoc _ _ _ := by simp
  zip_unitor _ := by simp

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Recode

end
end
end FromHWGFrame

/- HW.G.Web -/
noncomputable section FromHWGWeb

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure Web (F : Frame) where
  Pt : F → Type 1
  [zero : ∀ A, Zero (Pt A)]
  [metric : ∀ A, MetricSpace (Pt A)]
  act : ∀ {A B}, ((Frame.Gate _ A B)) → Pt A → Pt B
  ten : ∀ {A B}, Pt A → Pt B → Pt ((Frame.box _ A B))
  act_id {A} (x : Pt A) : act (F.id A) x = x
  act_seq {A B C : F} (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ B C)) (x : Pt A) :
    act ((Frame.seq _ g h)) x = act h (act g x)
  act_par {A B C D : F} (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ C D)) (x : Pt A) (y : Pt C) :
    act ((Frame.par _ g h)) (ten x y) = ten (act g x) (act h y)
  act_swap {A B} (x : Pt A) (y : Pt B) : act (F.swap A B) (ten x y) = ten y x
  act_assoc {A B C} (x : Pt A) (y : Pt B) (z : Pt C) :
    act (F.assoc A B C) (ten (ten x y) z) = ten x (ten y z)
  act_unitor {A} (x : Pt A) : act (F.unitor A) (ten x 0) = x
  act_zero {A B : F} (g : (Frame.Gate _ A B)) : act g 0 = 0
  dist_act {A B : F} (g : (Frame.Gate _ A B)) (x y : Pt A) :
    dist (act g x) (act g y) = dist x y
  ten_zero (A B) : ten (0 : Pt A) (0 : Pt B) = 0
  dist_ten_r {A B} (x x' : Pt A) (y : Pt B) :
    dist (ten x y) (ten x' y) = dist x x'

instance webZero {F : Frame} (W : Web F) (A) : Zero (W.Pt A) := W.zero A
instance webMetric {F : Frame} (W : Web F) (A) : MetricSpace (W.Pt A) := W.metric A

variable {F : Frame}

instance : CoeFun (Web F) (fun _ => F → Type 1) := ⟨Web.Pt⟩

variable {A B : F} {W : Web F}

abbrev Web.o (W : Web F) (A : F) : W A := 0

def Center (x : W A) : Prop := size ((Web.ten _ x x)) ^ 2 = 2 * size x ^ 2

class Curved (W : Web F) : Prop where
  ambient (A : F) : ∃ (X : Type 1) (_ : Cat X) (f : W A → X), Isometry f

class CompleteCat (W : Web F) : Prop where
  comparison (A : F) : Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.Space (W A)
  complete (A : F) : CompleteSpace (W A)

instance [CompleteCat W] : Cat (W A) where
  comparison := CompleteCat.comparison A
  complete := CompleteCat.complete A

instance [CompleteCat W] : Curved W where
  ambient _ := ⟨_, inferInstance, id, isometry_id⟩

structure LatKit (X : Type*) (c : Cat X) where
  data : WBT X
  eq : data.toCat = c

abbrev LatKit.of (X : Type*) [w : WBT X] : LatKit X inferInstance := ⟨w, rfl⟩

abbrev LatKit.wbt {X : Type*} {c : Cat X} (k : LatKit X c) : WBT X :=
  { k.data with
    toCat := c
    len_zero := by obtain ⟨w, rfl⟩ := k; exact w.len_zero
    dist_sq_shift := by obtain ⟨w, rfl⟩ := k; exact w.dist_sq_shift
    dist_sq_sort := by obtain ⟨w, rfl⟩ := k; exact w.dist_sq_sort }

class LatData (W : Web F) extends CompleteCat W where
  kit (A : F) : LatKit (W A) inferInstance

instance [LatData W] : WBT (W A) := (LatData.kit A).wbt

class Lat (W : Web F) extends LatData W where
  rate_one (A : F) : Axis.rate (W A) = 1
  act_inf {A B : F} (g : (Frame.Gate _ A B)) (x y : W A) : (Web.act _ g (x ⊓ y)) = (Web.act _ g x) ⊓ (Web.act _ g y)
  act_shift {A B : F} (g : (Frame.Gate _ A B)) (x : W A) (s) :
    (Web.act _ g (shift x s)) = shift ((Web.act _ g x)) s
  inf_ten {A B : F} (x y : W A) (z : W B) : (Web.ten _ (x ⊓ y) z) = (Web.ten _ x z) ⊓ (Web.ten _ y z)
  sup_ten {A B : F} (x y : W A) (z : W B) : (Web.ten _ (x ⊔ y) z) = (Web.ten _ x z) ⊔ (Web.ten _ y z)
  shift_ten {A B : F} (x : W A) (s) (y : W B) :
    (Web.ten _ (shift x s) y) = shift ((Web.ten _ x y)) s

structure ConeKit (X : Type*) (w : WBT X) where
  data : WBTCone X
  eq : data.toWBT = w

abbrev ConeKit.of (X : Type*) [c : WBTCone X] : ConeKit X inferInstance := ⟨c, rfl⟩

abbrev ConeKit.cone {X : Type*} {w : WBT X} (k : ConeKit X w) : WBTCone X :=
  { k.data with
    toWBT := w
    dil_nonpos := by obtain ⟨c, rfl⟩ := k; exact c.dil_nonpos
    dist_dil := by obtain ⟨c, rfl⟩ := k; exact c.dist_dil
    dist_dil_self := by obtain ⟨c, rfl⟩ := k; exact c.dist_dil_self
    dil_mono := by obtain ⟨c, rfl⟩ := k; exact c.dil_mono }

class Conic (W : Web F) [Lat W] where
  cone (A : F) : ConeKit (W A) inferInstance

instance [Lat W] [Conic W] : WBTCone (W A) := (Conic.cone A).cone

class AllTight (W : Web F) [Lat W] : Prop where
  tight {A : F} (x : W A) : Tight x

instance [Lat W] [AllTight W] : BT (W A) where
  tight := AllTight.tight

instance [Lat W] [AllTight W] [Conic W] : BTCone (W A) where

instance [Lat W] [AllTight W] [Conic W] [RecognitionAPI.{1}] : Flags (W A) :=
  recognized _

class TrivialCenter (W : Web F) [Lat W] : Prop where
  center {A : F} (x : W A) (h : len x = 0) : Center x

@[simp] alias Web_act_id_rule := Web.act_id
@[simp] alias Web_act_seq_rule := Web.act_seq
@[simp] alias Web_act_par_rule := Web.act_par
@[simp] alias Web_act_swap_rule := Web.act_swap
@[simp] alias Web_act_assoc_rule := Web.act_assoc
@[simp] alias Web_act_unitor_rule := Web.act_unitor
@[simp] alias Web_act_zero_rule := Web.act_zero
@[simp] alias Web_dist_act_rule := Web.dist_act
@[simp] alias Web_ten_zero_rule := Web.ten_zero
@[simp] alias Web_dist_ten_r_rule := Web.dist_ten_r

abbrev Web.pull {E : Frame} (W : Web F) (r : Recode E F) : Web E where
  Pt A := W (r A)
  act g x := (Web.act _ (r.map g) x)
  ten {A B} x y := (Web.act _ (r.zip A B) (((Web.ten _ x y))))
  act_id := by intros; rw [r.map_id, act_id]
  act_seq := by intros; rw [r.map_seq, act_seq]
  act_par := by intros; rw [← act_seq, r.zip_par, act_seq, act_par]
  act_swap := by intros; rw [← act_seq, r.zip_swap, act_seq, act_swap]
  act_assoc := by
    intro A B C x y z
    simpa using congrArg (fun g => (Web.act _ g (((Web.ten _ (((Web.ten _ x y))) z))))) (r.zip_assoc A B C)
  act_unitor := by
    intro A x
    simpa using congrArg (fun g => (Web.act _ g (((Web.ten _ x (W.o F.unit)))))) (r.zip_unitor A)
  act_zero := by intros; rw [act_zero]
  dist_act := by intros; rw [dist_act]
  ten_zero := by intros; rw [ten_zero, act_zero]
  dist_ten_r := by intros; rw [dist_act, dist_ten_r]

@[simp] theorem Web.inv_act (g : (Frame.Gate _ A B)) (x : W A) : (Web.act _ (Frame.inv _ g) (Web.act _ g x)) = x := by
  rw [← act_seq, F.seq_inv, act_id]

@[simp] theorem Web.act_inv (g : (Frame.Gate _ A B)) (x : W B) : (Web.act _ g (Web.act _ (Frame.inv _ g) x)) = x := by
  rw [← act_seq, F.inv_seq_self, act_id]

def Web.ord [Lat W] (g : (Frame.Gate _ A B)) : W A ≃o W B where
  toFun x := (Web.act _ g x)
  invFun y := (Web.act _ (Frame.inv _ g) y)
  left_inv := inv_act _
  right_inv := act_inv _
  map_rel_iff' := by
    intro x y
    change (Web.act _ g x) ≤ (Web.act _ g y) ↔ _
    rw [← inf_eq_left, ← Lat.act_inf, ← inf_eq_left (a := x)]
    exact (Function.LeftInverse.injective (inv_act (W := W) g)).eq_iff

theorem Lat.act_sup [Lat W] (g : (Frame.Gate _ A B)) (x y : W A) :
    (Web.act _ g (x ⊔ y)) = (Web.act _ g x) ⊔ (Web.act _ g y) :=
  map_sup (Web.ord g) x y

variable {E : Frame} (W) (r : Recode E F)

instance [Curved W] : Curved (W.pull r) where
  ambient A := Curved.ambient (W := W) (r A)

instance [CompleteCat W] : CompleteCat (W.pull r) where
  comparison A := CompleteCat.comparison (W := W) (r A)
  complete A := CompleteCat.complete (W := W) (r A)

instance [Lat W] : Lat (W.pull r) where
  kit A := LatKit.of (W (r A))
  rate_one A := Lat.rate_one (W := W) (r A)
  act_inf g := Lat.act_inf (r.map g)
  act_shift g := Lat.act_shift (r.map g)
  inf_ten := by
    intro A B x y z
    exact (congrArg (W.act _) (Lat.inf_ten (W := W) x y z)).trans (Lat.act_inf ..)
  sup_ten := by
    intro A B x y z
    exact (congrArg (W.act _) (Lat.sup_ten (W := W) x y z)).trans (Lat.act_sup ..)
  shift_ten := by
    intro A B x y z
    exact (congrArg (W.act _) (Lat.shift_ten (W := W) x y z)).trans (Lat.act_shift ..)

instance [Lat W] [Conic W] : Conic (W.pull r) where
  cone A := ConeKit.of (W (r A))

instance [Lat W] [AllTight W] : AllTight (W.pull r) where
  tight x := AllTight.tight (W := W) x

@[simp] theorem Web.size_act (g : (Frame.Gate _ A B)) (x : W A) : size ((Web.act _ g x)) = size x := by
  unfold size
  rw [← W.act_zero g, dist_act]

theorem center_pull {A : E} (x : W.pull r A) : Center x ↔ Center (W := W) x := by
  change size ((Web.act _ (r.zip A A) (W.ten x x))) ^ 2 = _ ↔ _
  rw [Web.size_act]
  rfl

instance [Lat W] [TrivialCenter W] : TrivialCenter (W.pull r) where
  center x hx := (center_pull W r x).mpr (TrivialCenter.center _ hx)

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGWeb

/- HW.G.Copies -/
noncomputable section FromHWGCopies

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure Slots where
  idx : Type
  [fin : Fintype idx]
  [ne : Nonempty idx]

instance slotsFinite (I : Slots) : Fintype I.idx := I.fin
instance slotsNonempty (I : Slots) : Nonempty I.idx := I.ne
instance : CoeSort Slots Type := ⟨Slots.idx⟩

namespace Slots

abbrev of (I : Type) [Fintype I] [Nonempty I] : Slots := ⟨I⟩
abbrev prod (I J : Slots) := of (I × J)
abbrev two := of Bool

abbrev GLQ (I : Slots) := (I → ℚ) ≃ₗ[ℚ] (I → ℚ)

def boolShear : two.GLQ where
  toFun x
    | false => x false
    | true => x false + x true
  invFun x
    | false => x false
    | true => x true - x false
  left_inv x := by funext b; cases b <;> simp
  right_inv x := by funext b; cases b <;> simp
  map_add' x y := by funext b; cases b <;> simp; ring
  map_smul' c x := by funext b; cases b <;> simp [mul_add]

end Slots

class Copies (F : Frame) where
  copy : Slots → F
  write (I : Slots) (ω : F.Ω) : I ≃ F.L (copy I) ω

  perm (I J : Slots) (e : I ≃ J) : (Frame.Gate _ (copy I) (copy J))
  eval_perm (I J : Slots) (e : I ≃ J) (ω i) :
    F.eval (perm I J e) ω (write I ω i) = write J ω (e i)

  fuse (I J : Slots) : (Frame.Gate _ (Frame.box _ (copy I) (copy J)) (copy (I.prod J)))
  eval_fuse (I J : Slots) (ω i j) :
    F.eval (fuse I J) ω (F.pack (write I ω i, write J ω j)) =
      write (I.prod J) ω (i, j)

  ctrl (I : Slots) {A B : F} (g : I → ((Frame.Gate _ A B))) :
    (Frame.Gate _ (Frame.box _ (copy I) A) (Frame.box _ (copy I) B))
  eval_ctrl (I : Slots) {A B : F} (g : I → ((Frame.Gate _ A B))) (ω i a) :
    F.eval (ctrl I g) ω (F.pack (write I ω i, a)) =
      F.pack (write I ω i, F.eval (g i) ω a)

namespace Frame
export Conjectures.Bsd.SeedC03.HeckeWeil.G.Copies (copy write perm fuse ctrl eval_perm eval_fuse eval_ctrl)
end Frame

@[simp] alias Copies_eval_perm_rule := Copies.eval_perm
@[simp] alias Copies_eval_fuse_rule := Copies.eval_fuse
@[simp] alias Copies_eval_ctrl_rule := Copies.eval_ctrl

variable {F : Frame} [Copies F]

def Slots.only (I : Slots) {X : Sort*} (i : I) (x u : X) : I → X := by
  classical
  exact fun j => if j = i then x else u

def Slots.Single (I : Slots) (g : I.GLQ) (i j : I) : Prop :=
  ∃ c : ℚ, g (I.only i 1 0) = I.only j c 0

class BlockData (W : Web F) where
  stack (I : Slots) {A : F} : (I → W A) → W ((Frame.box _ (F.copy I) A))
  mix (I : Slots) {A : F} : I.GLQ → W ((Frame.box _ (F.copy I) A)) → W ((Frame.box _ (F.copy I) A))

export BlockData (stack mix)

section
variable {W : Web F} [BlockData W] {A : F}

abbrev pairStack (x y : W A) : W ((Frame.box _ (F.copy Slots.two) A)) :=
  stack .two fun | false => x | true => y

abbrev shear (x y : W A) : W ((Frame.box _ (F.copy Slots.two) A)) :=
  mix .two Slots.boolShear ((pairStack x y))
end

class Blocks (W : Web F) [Lat W] extends BlockData W where
  stack_inf (I : Slots) {A : F} (x y : I → W A) :
    stack I (fun i => x i ⊓ y i) = stack I x ⊓ stack I y
  stack_sup (I : Slots) {A : F} (x y : I → W A) :
    stack I (fun i => x i ⊔ y i) = stack I x ⊔ stack I y
  stack_shift (I : Slots) {A : F} (x : I → W A) (s : ℝ) :
    stack I (fun i => shift (x i) s) = shift (stack I x) s
  dist_stack (I : Slots) {A : F} (x y : I → W A) :
    dist (stack I x) (stack I y) ^ 2 = (∑ i, dist (x i) (y i) ^ 2) / Fintype.card I
  stack_const (I : Slots) {A : F} (x : W A) :
    stack I (fun _ => x) = (Web.ten _ 0 x)
  stack_ten (I : Slots) {A B : F} (x : I → W A) (y : W B) :
    (Web.act _ (F.assoc _ _ _) (((Web.ten _ (stack I x) y)))) = stack I (fun i => (Web.ten _ (x i) y))
  ctrl_stack (I : Slots) {A B : F} (g : I → ((Frame.Gate _ A B))) (x : I → W A) :
    (Web.act _ (F.ctrl I g) (stack I x)) = stack I (fun i => (Web.act _ (g i) (x i)))
  perm_stack (I J : Slots) {A : F} (e : I ≃ J) (x : I → W A) :
    (Web.act _ (((Frame.par _ (F.perm I J e) (F.id A)))) (stack I x)) = stack J (fun j => x (e.symm j))
  fuse_stack (I J : Slots) {A : F} (x : I → J → W A) :
    (Web.act _ (((Frame.seq _ (Frame.inv _ (F.assoc _ _ _)) (Frame.par _ (F.fuse I J) (F.id A))))) (stack I (fun i => stack J (x i)))) =
      stack (I.prod J) (fun ij => x ij.1 ij.2)

  mix_id (I : Slots) {A : F} (x : W ((Frame.box _ (F.copy I) A))) :
    mix I (.refl ..) x = x
  mix_trans (I : Slots) {A : F} (g h : I.GLQ) (x : W ((Frame.box _ (F.copy I) A))) :
    mix I (g.trans h) x = mix I h (mix I g x)
  mix_inf (I : Slots) {A : F} (g : I.GLQ) (x y : W ((Frame.box _ (F.copy I) A))) :
    mix I g (x ⊓ y) = mix I g x ⊓ mix I g y
  mix_shift (I : Slots) {A : F} (g : I.GLQ) (x : W ((Frame.box _ (F.copy I) A))) (s : ℝ) :
    mix I g (shift x s) = shift (mix I g x) s
  dist_mix (I : Slots) {A : F} (g : I.GLQ) (x y : W ((Frame.box _ (F.copy I) A))) :
    dist (mix I g x) (mix I g y) = dist x y
  mix_act (I : Slots) {A B : F} (g : I.GLQ) (e : (Frame.Gate _ A B)) (x : W ((Frame.box _ (F.copy I) A))) :
    mix I g ((Web.act _ (((Frame.par _ (F.id _) e))) x)) = (Web.act _ (((Frame.par _ (F.id _) e))) (mix I g x))
  mix_ten (I : Slots) {A B : F} (g : I.GLQ) (x : W ((Frame.box _ (F.copy I) A))) (y : W B) :
    mix I g ((Web.act _ (F.assoc _ _ _) (((Web.ten _ x y))))) =
      (Web.act _ (F.assoc _ _ _) (((Web.ten _ (mix I g x) y))))
  mix_const (I : Slots) {A : F} (g : I.GLQ) (x : W A) :
    mix I g (stack I (fun _ => x)) = stack I (fun _ => x)
  mix_only (I : Slots) {A : F} (g : I.GLQ) (i j : I) (hg : I.Single g i j)
      (x u : W A) (h : u ≤ x) :
    mix I g (stack I (I.only i x u)) = stack I (I.only j x u)

  shear_elim {A : F} (x y u v : W A) (h₁ : u ≤ x) (h₂ : u ≤ y)
      (h₃ : x ≤ v) (h₄ : y ≤ v) :
    shear x y ⊓ ((pairStack v u)) = ((pairStack (x ⊓ y) u)) ∧
    shear x y ⊔ ((pairStack v u)) = ((pairStack v (x ⊔ y)))

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGCopies
