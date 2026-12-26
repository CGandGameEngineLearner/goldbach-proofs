import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Pricing2

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Print.Deck -/
noncomputable section FromC02PrintDeck

namespace Conjectures.Bsd.BookModel.Stamp.Decor
open scoped Classical
variable {I : Type 1} {τ : Type}
abbrev alphabet (D : Decor τ) (I : Type 1) (L : Layout τ) : Rows I :=
  Rows.const I (D.Let L)
end Conjectures.Bsd.BookModel.Stamp.Decor

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print.Printer
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Conjectures.Bsd.SeedC03.HeckeWeil.G Stamp Filter Layout
open scoped Classical

variable {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
    {S : Setup K I} {D : Decor τ} (F : Printer S D) [F.Ink]
    {A B C C' : Rows I}

theorem le_of_before {x y : Slip K A} (h : Before S x y) : F.deck A x ≤ F.deck A y :=
  F.table.le_of_before h

theorem deck_iso {x y : Slip K A} (hx : Near S.u x)
    (h : ∀ᶠ i in S.u, ∃ e, (x i).Iso (y i) e) :
    F.deck A x = F.deck A y :=
  F.table.deck_iso hx h

theorem deck_eq_of_eventually {x y : Slip K A} (hx : Near S.u x)
    (h : ∀ᶠ i in S.u, x i = y i) : F.deck A x = F.deck A y :=
  F.table.deck_eq_of_eventually hx h

theorem perm_refl (x : F.X A) : F.perm (.refl A) x = x :=
  F.table.perm_refl x

theorem perm_trans (g : A.Gate B) (h : B.Gate C) (x : F.X A) :
    F.perm (g.trans h) x = F.perm h (F.perm g x) :=
  F.table.perm_trans g h x

theorem perm_cancel (g : A.Gate B) (x : F.X A) :
    F.perm g.symm (F.perm g x) = x :=
  F.table.perm_cancel g x

theorem perm_cancel' (g : A.Gate B) (x : F.X B) :
    F.perm g (F.perm g.symm x) = x :=
  F.table.perm_cancel' g x

theorem perm_of_eventually {g h : A.Gate B} (he : ∀ᶠ i in S.u, g i = h i) (x : F.X A) :
    F.perm g x = F.perm h x :=
  F.table.perm_of_eventually he x

theorem perm_o (g : A.Gate B) : F.perm g (F.X A).o = (F.X B).o :=
  F.table.perm_o g

theorem perm_lift (g : A.Gate B) (x : F.X A) (r : ℝ) :
    F.perm g ((F.X A).lift x r) = (F.X B).lift (F.perm g x) r :=
  F.table.perm_lift g x r

theorem perm_sup (g : A.Gate B) (x y : F.X A) :
    F.perm g (x ⊔ y) = F.perm g x ⊔ F.perm g y :=
  F.table.perm_sup g x y

theorem perm_mono (g : A.Gate B) : Monotone (F.perm g) :=
  F.table.perm_mono g

theorem prod_o :
    F.prod (F.X A).o (F.X B).o = (F.X (A.prod B)).o :=
  F.table.prod_o

theorem prod_perm (g : A.Gate C) (h : B.Gate C') (x : F.X A) (y : F.X B) :
    F.prod (F.perm g x) (F.perm h y) = F.perm (g.prod h) (F.prod x y) :=
  F.table.prod_perm g h x y

theorem prod_swap (x : F.X A) (y : F.X B) :
    F.perm (.swap A B) (F.prod x y) = F.prod y x :=
  F.table.prod_swap x y

theorem prod_assoc (x : F.X A) (y : F.X B) (z : F.X C) :
    F.perm (.assoc A B C) (F.prod (F.prod x y) z) = F.prod x (F.prod y z) :=
  F.table.prod_assoc x y z

theorem prod_runit (x : F.X A) : F.perm (.runit A) (F.prod x (F.X _).o) = x :=
  F.table.prod_runit x

theorem prod_exchange (x : F.X A) (y : F.X B) (z : F.X C) (w : F.X C') :
    F.perm (fun _ => Equiv.prodProdProdComm ..) (F.prod (F.prod x y) (F.prod z w)) =
      F.prod (F.prod x z) (F.prod y w) :=
  F.table.prod_exchange x y z w

theorem lift_prod (x : F.X A) (y : F.X B) (r : ℝ) :
    F.prod ((F.X A).lift x r) y = (F.X _).lift (F.prod x y) r :=
  F.table.lift_prod x y r

theorem prod_lift (x : F.X A) (y : F.X B) (r : ℝ) :
    F.prod x ((F.X B).lift y r) = (F.X _).lift (F.prod x y) r :=
  F.table.prod_lift x y r

theorem sup_prod (x x' : F.X A) (y : F.X B) :
    F.prod (x ⊔ x') y = F.prod x y ⊔ F.prod x' y :=
  F.table.sup_prod x x' y

theorem prod_sup (x : F.X A) (y y' : F.X B) :
    F.prod x (y ⊔ y') = F.prod x y ⊔ F.prod x y' :=
  F.table.prod_sup x y y'

theorem prod_mono {x x' : F.X A} {y y' : F.X B} (hx : x ≤ x') (hy : y ≤ y') :
    F.prod x y ≤ F.prod x' y' :=
  F.table.prod_mono hx hy

theorem mix_o (P : Slots) (g : P.GLQ) :
    F.mix P g (F.X (copies P A)).o = (F.X (copies P A)).o :=
  F.table.mix_o P g

theorem stk_o (P : Slots) :
    F.stk P (fun _ => (F.X A).o) = (F.X (copies P A)).o :=
  F.table.stk_o P

theorem stk_prod (P : Slots) (x : P → F.X A) (y : F.X B) :
    F.perm (.assoc _ _ _) (F.prod (F.stk P x) y) =
      F.stk P (fun j => F.prod (x j) y) :=
  F.table.stk_prod P x y

theorem mix_prod (P : Slots) (g : P.GLQ) (x : F.X (copies P A)) (y : F.X B) :
    F.perm (.assoc _ _ _) (F.prod (F.mix P g x) y) =
      F.mix P g (F.perm (.assoc _ _ _) (F.prod x y)) :=
  F.table.mix_prod P g x y

section

variable {x y : Slip K A} {r : ℝ}

theorem le_lift_of_gets (h : ∀ c : ℝ, r < c →
    ∀ᶠ a in pouch S.u, Gen.Gets (S.C a.1) 1 a.2 c (x a.1) (y a.1)) :
    F.deck A x ≤ (F.X A).lift (F.deck A y) r :=
  F.table.le_lift_of_gets h

theorem le_lift_of_pushes
    (h : ∀ c : ℝ, r < c → ∀ᶠ i in S.u, Gen.Pushes (S.C i) (y i) (x i) c) :
    F.deck A x ≤ (F.X A).lift (F.deck A y) r :=
  F.table.le_lift_of_pushes h

theorem close_deck (h : SeqClose S x y r) :
    F.deck A x ≤ (F.X A).lift (F.deck A y) r ∧ F.deck A y ≤ (F.X A).lift (F.deck A x) r :=
  F.table.close_deck h

theorem deck_scale (hx : Near S.u x) {a : I → K}
    (h : ∀ c : ℝ, r < c → ∀ᶠ i in S.u, (S.C i).scalar (a i) ≤ ↑c) :
    F.deck A (fun i => (x i).set (a i • (x i).T)) ≤
      (F.X A).lift (F.deck A x) r :=
  F.table.deck_scale hx h

theorem deck_copy (hx : Near S.u x) (hy : Near S.u y)
    (h : ∀ᶠ i in S.u, Copy (x i) (y i)) : F.deck A x = F.deck A y :=
  F.table.deck_copy hx hy h

end

variable {L M : Layout τ}

omit [F.Ink] in
theorem pad_def (L : Layout τ) (x : F.X A) :
    F.pad L x = F.prod x (F.X (D.alphabet I L)).o := rfl

theorem deck_stkY (P : Slots) (x : P → Slip K (D.rows A L)) (hx : ∀ j, Near S.u (x j)) :
    F.deck (D.rows (copies P A) L) (fun i => stackGenY P (fun j => x j i)) =
      F.stkY P (fun j => F.deck _ (x j)) := by
  rw [stkY, ← Ink.deck_stack P x hx]
  exact Ink.deck_perm (F := F) (shuffle D P A L) (.stack hx)

theorem deck_mixY (P : Slots) (g : P.GLQ) {x : Slip K (D.rows (copies P A) L)}
    (hx : Near S.u x) :
    F.deck (D.rows (copies P A) L) (fun i => mixGenY P g (x i)) =
      F.mixY P g (F.deck _ x) := by
  have h := hx.rows (fun i => ((shuffle D P A L).symm i).symm)
  rw [mixY, ← Ink.deck_perm _ hx, ← Ink.deck_mix P g h]
  exact Ink.deck_perm (F := F) (shuffle D P A L) (.mix g h)

theorem pad_o (L : Layout τ) : F.pad L (F.X A).o = (F.Y A L).o :=
  F.prod_o

theorem pad_deck (L : Layout τ) {x : Slip K A} (hx : Near S.u x) :
    F.pad L (F.deck A x) = F.deck _ (fun i => (x i).prod (Gen.wire K _ 0)) := by
  rw [pad, ← Ink.deck_wire, ← Ink.deck_prod hx .wire]

theorem pad_lift (L : Layout τ) (x : F.X A) (r : ℝ) :
    F.pad L ((F.X A).lift x r) = (F.Y A L).lift (F.pad L x) r :=
  F.lift_prod ..

theorem pad_sup (L : Layout τ) (x y : F.X A) :
    F.pad L (x ⊔ y) = F.pad L x ⊔ F.pad L y :=
  F.sup_prod ..

theorem pad_mono (L : Layout τ) : Monotone (F.pad (A := A) L) :=
  fun _ _ h => F.prod_mono h le_rfl

theorem pad_perm (g : A.Gate B) (h : Hom L M) (x : F.X A) :
    F.pad M (F.perm g x) = F.permY g h (F.pad L x) := by
  let e : (Rows.const I (D.Let L)).Gate (.const I (D.Let M)) := fun _ => h.relabel _
  rw [pad, ← F.perm_o e, F.prod_perm]
  rfl

theorem pad_stk (L : Layout τ) (P : Slots) (x : P → F.X A) :
    F.pad L (F.stk P x) = F.stkY P (fun j => F.pad L (x j)) := by
  unfold stkY pad
  rw [← F.stk_prod]
  exact (F.perm_cancel ..).symm

theorem pad_mix (L : Layout τ) (P : Slots) (g : P.GLQ) (x : F.X (copies P A)) :
    F.pad L (F.mix P g x) = F.mixY P g (F.pad L x) := by
  apply F.table.perm_injective (shuffle D P A L).symm
  change F.perm _ _ = F.perm _ _
  rw [mixY, F.perm_cancel]
  exact F.mix_prod ..

theorem pad_prod (L M : Layout τ) (x : F.X A) (y : F.X B) :
    F.pad ((Layout.append L M)) (F.prod x y) = F.prodY (F.pad L x) (F.pad M y) := by
  let C := Rows.const I (D.Let L)
  let C' := Rows.const I (D.Let M)
  let e : (C.prod C').Gate (D.alphabet I ((Layout.append L M))) := fun _ => pack ..
  let g : ((A.prod C).prod (B.prod C')).Gate ((A.prod B).prod (C.prod C')) :=
    fun _ => Equiv.prodProdProdComm ..
  have ez : zip D A B L M = g.trans ((Rows.Gate.refl _).prod e) := rfl
  have h : F.perm g (F.prod (F.pad L x) (F.pad M y)) =
      F.prod (F.prod x y) (F.prod (F.X C).o (F.X C').o) :=
    F.prod_exchange x (F.X C).o y (F.X C').o
  rw [prodY, ez, F.perm_trans, h, F.prod_o]
  have h' := F.prod_perm (.refl _) e (F.prod x y) (F.X _).o
  rw [F.perm_refl, F.perm_o] at h'
  exact h'

end Conjectures.Bsd.BookModel.Print.Printer

end
end
end FromC02PrintDeck

/- C02.Print.EA -/
noncomputable section FromC02PrintEA

section
noncomputable section
namespace Conjectures.Bsd.BookModel.Print

open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Conjectures.Bsd.SeedC03.HeckeWeil.G Stamp Layout
open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)

variable {I : Type 1}

def ctrl {A B : Rows I} (p : ∀ i, A i → (B i ≃ B i)) : (A.prod B).Gate (A.prod B) :=
  fun i => {
    toFun := fun (a, b) => (a, p i a b)
    invFun := fun (a, b) => (a, (p i a).symm b)
    left_inv := fun _ => Prod.ext rfl ((p i _).symm_apply_apply _)
    right_inv := fun _ => Prod.ext rfl ((p i _).apply_symm_apply _)
  }

abbrev record (K R : Type) [Field K] [Finite R] (v : Plane) (s : ℝ) : Gen K R :=
  ((Gen.wire K R 0).append (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View.atom v _)).shift s

def Shows {K R : Type} [Field K] (g : Gen K R) : Prop :=
  ∀ a b x y, g.T a x ≠ 0 → g.T b y ≠ 0 → g.view.rel 0 x y → a = b

namespace Printer

open Filter Topology

variable [Nonempty I] {K τ : Type} [Field K] [CharZero K] {S : Setup K I} {D : Decor τ}
variable (F : Printer S D)

class Congruent (F : Printer S D) : Prop where
  act_eq {A B : Rows I} {L M} (g g' : A.Gate B) (e : Hom L M)
      (h : ∀ᶠ i in S.u, g i = g' i) (x : F.W (shelf A L)) :
    F.W.act (A := shelf A L) (B := shelf B M) (g, e) x =
      F.W.act (A := shelf A L) (B := shelf B M) (g', e) x

def tape (A : Rows I) (v : I → Plane) (s : I → ℝ) : F.X A :=
  F.deck A (fun i => record K _ (v i) (s i))

abbrev Lit {A : Rows I} (x : F.X A) := (F.bare A).rev.Gen x

def delta {A B : Rows I} {L} (x : F.W (shelf A L)) (b : F.X B) (p : ∀ i, A i → (B i ≃ B i)) :
    ℝ :=
  let z := F.W.ten x (show F.W (shelf B empty) from F.point b)
  dist z (F.W.act (A := shelf (A.prod B) (Layout.append L empty))
    (B := shelf (A.prod B) (Layout.append L empty)) (ctrl (A := A) (B := B) p, .refl _) z)

class EA (F : Printer S D) : Prop where
  control {A B C : Rows I} [∀ i, AddCommGroup (B i)] {L}
      (x : F.W (shelf A L))
      (f : ∀ i, A i → B i)
      (p : ∀ i, B i → (C i ≃ C i))
      {v : I → Plane} (hv : Tendsto v S.u (𝓝 0)) {s t : I → ℝ}
      (hb : F.Lit (F.tape B v s)) (hc : F.Lit (F.tape C v t)) :
    F.delta x (F.tape C v t) (fun i a => p i (f i a)) ≤
      16 * F.delta x (F.tape B v s) (fun i a => Equiv.addRight (f i a))

end Printer
end Conjectures.Bsd.BookModel.Print

end
end
end FromC02PrintEA

/- C02.Print.Bare -/
noncomputable section FromC02PrintBare

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print.Printer
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.G Moment Layout Stamp
open scoped Classical

variable {I : Type 1} [Nonempty I] {τ K : Type} [Field K] [CharZero K]
  {S : Setup K I} {D : Decor τ} (F : Printer S D) [F.Ink] {A B : Rows I}

def tiny (D : Decor τ) (I : Type 1) : (D.alphabet I empty).Gate (Rows.unit I) :=
  fun _ => ⟨fun _ => (), fun _ i => i.elim, fun _ => funext fun i => i.elim, fun _ => rfl⟩

def unpadGate (D : Decor τ) (A : Rows I) : (D.rows A empty).Gate A :=
  ((Rows.Gate.refl A).prod (tiny D I)).trans (.runit A)

theorem unpad_pad (x : F.X A) : F.perm (unpadGate D A) (F.pad empty x) = x := by
  change F.perm (((Rows.Gate.refl A).prod (tiny D I)).trans (.runit A)) _ = _
  rw [F.perm_trans, F.pad_def, ← F.prod_perm, F.perm_o, F.perm_refl, F.prod_runit]

theorem pad_empty_surjective : Function.Surjective (F.pad (A := A) empty) :=
  fun _ => ⟨_, F.table.perm_injective (unpadGate D A) (F.unpad_pad _)⟩

theorem pad_empty_le {x y : F.X A} : F.pad empty x ≤ F.pad empty y ↔ x ≤ y :=
  ⟨fun h => by simpa only [F.unpad_pad] using F.perm_mono (unpadGate D A) h, fun h => F.pad_mono _ h⟩

variable [F.Core]

instance bareLaws (A : Rows I) : (F.bare A).Laws where
  origin hJ := by simpa only [bare, F.pad_o] using Desk.Laws.origin (D := F.desk A empty) hJ
  lift_left hJ x y s := Desk.Laws.lift_left (D := F.desk A empty) hJ x (F.pad _ y) s
  lift_right hJ x y s := by
    simp only [bare, F.pad_lift, Desk.Laws.lift_right hJ]
  anti hJ hJJ' := Desk.Laws.anti (D := F.desk A empty) hJ hJJ'
  half hJ x y := by
    simpa only [bare, F.pad_o] using Desk.Laws.half (D := F.desk A empty) hJ x (F.pad _ y)
  mono hJ _ _ _ _ hx hy := Desk.Laws.mono (D := F.desk A empty) hJ hx (F.pad_mono _ hy)
  sub_left hJ x x' y := Desk.Laws.sub_left (D := F.desk A empty) hJ x x' (F.pad _ y)
  sub_right hJ x y y' := by
    simp only [bare, F.pad_sup]
    exact Desk.Laws.sub_right hJ x _ _
  dim_left hJ _ _ hx a y := Desk.Laws.dim_left (D := F.desk A empty) hJ hx a (F.pad _ y)
  dim_right hJ x _ _ hy _ := by
    simp only [bare, F.pad_sup]
    exact Desk.Laws.dim_right hJ x (F.pad_mono _ hy) _
  super hJ _ _ _ _ hx hy := Desk.Laws.super (D := F.desk A empty) hJ hx (F.pad_mono _ hy)

omit [F.Ink] in
theorem Q_pad (L : Layout τ) (x y : F.X A) :
    (F.desk A L).Q x (F.pad L y) = (F.bare A).Q x y :=
  funext (Core.Q_pad x y L)

theorem v_desk (L : Layout τ) (x : F.X A) :
    (F.desk A L).v x = (F.bare A).v x := by
  unfold Desk.v Desk.T Desk.R
  rw [← F.pad_o, F.Q_pad]

omit [F.Ink] in
theorem v_pad (L : Layout τ) (y : F.X A) :
    (F.desk A L).rev.v (F.pad L y) = (F.bare A).rev.v y := by
  unfold Desk.v Desk.T Desk.R
  rw [Desk.rev_Q, Desk.rev_Q, F.Q_pad]

theorem err_pad (L : Layout τ) (x y : F.X A) :
    (F.desk A L).rev.err (F.pad L y) x = (F.bare A).rev.err y x := by
  rw [Desk.rev_err, Desk.rev_err]
  funext J
  simp only [Desk.err, F.v_desk, F.v_pad, Desk.T, Desk.R, F.Q_pad]

theorem fair_desk (L : Layout τ) (x : F.X A) :
    (F.desk A L).Fair x ↔ (F.bare A).Fair x := by
  unfold Desk.Fair
  rw [← F.pad_o, F.Q_pad]

omit [F.Ink] in
theorem fair_pad (L : Layout τ) (y : F.X A) :
    (F.desk A L).rev.Fair (F.pad L y) ↔ (F.bare A).rev.Fair y := by
  simp only [Desk.Fair, Desk.rev_Q, F.Q_pad]

theorem align_pad (L : Layout τ) {x y : F.X A} :
    (F.desk A L).Align x (F.pad L y) ↔ (F.bare A).Align x y := by
  constructor
  · intro h
    exact ⟨(F.fair_desk ..).mp h.left, (F.fair_pad ..).mp h.right,
      fun _ hJ => by rw [← F.Q_pad L]; exact h.eq_one hJ⟩
  · intro h
    exact ⟨(F.fair_desk ..).mpr h.left, (F.fair_pad ..).mpr h.right,
      fun _ hJ => by rw [F.Q_pad]; exact h.eq_one hJ⟩

theorem hot_pad (L : Layout τ) {y : F.X A} (hy : F.Lit y) :
    F.Hot (F.pad L y) := by
  obtain ⟨z, x, hzy, h⟩ := hy.lower
  refine ⟨⟨(F.fair_pad ..).mpr hy.fair, F.pad L z, x, F.pad_mono _ hzy,
    ((F.align_pad L).mpr h.rev).rev⟩, ?_⟩
  simpa only [F.err_pad] using hy.bounded

theorem hot_pad_empty {y : F.X A} : F.Hot (F.pad empty y) ↔ F.Lit y := by
  refine ⟨fun hy => ?_, fun h => F.hot_pad _ h⟩
  obtain ⟨z, x, hzy, h⟩ := hy.lower
  obtain ⟨z, rfl⟩ := F.pad_empty_surjective z
  exact ⟨⟨(F.fair_pad ..).mp hy.fair, z, x, F.pad_empty_le.mp hzy,
    ((F.align_pad _).mp h.rev).rev⟩, by simpa only [F.err_pad] using hy.bounded⟩

theorem bare_match (A : Rows I) : (F.bare A).rev.Match F.point where
  mgf p ha _ hJ :=
    (Core.moments A empty).mgf ((F.align_pad _).mpr p.rev).rev (F.hot_pad _ ha) hJ
  lower p ha _ hb := by
    simpa only [F.err_pad] using
      (Core.moments A empty).lower ((F.align_pad _).mpr p.rev).rev (F.hot_pad _ ha) hb
  upper p ha _ hb := by
    simpa only [F.err_pad] using
      (Core.moments A empty).upper ((F.align_pad _).mpr p.rev).rev (F.hot_pad _ ha) hb
  exact p p' := by
    simpa only [F.err_pad] using!
      (Core.moments A empty).exact ((F.align_pad _).mpr p.rev).rev ((F.align_pad _).mpr p'.rev).rev

theorem point_o (A : Rows I) : F.point (F.X A).o = 0 := by
  rw [point, F.pad_o, Core.pt_o]

theorem len_point {y : F.X A} (hy : F.Lit y) :
    len (F.point y) = (F.bare A).rev.v y :=
  (Core.len_pt (F.hot_pad empty hy)).trans (F.v_pad ..)

theorem point_shift {y : F.X A} (hy : F.Lit y) (r : ℝ) :
    F.point ((F.X A).lift y r) = shift (F.point y) r := by
  rw [point, F.pad_lift]
  exact Core.pt_shift (F.hot_pad _ hy) r

theorem point_mono {y z : F.X A} (hy : F.Lit y) (hz : F.Lit z) (h : y ≤ z) :
    F.point y ≤ F.point z :=
  Core.pt_mono (F.hot_pad empty hy) (F.hot_pad _ hz) (F.pad_mono _ h)

theorem point_perm (g : A.Gate B) {y : F.X A} (hy : F.Lit y) :
    F.point (F.perm g y) = (Mark.base F.W).act g (F.point y) := by
  rw [point, F.pad_perm g (.refl empty)]
  exact Core.pt_perm _ _ (F.hot_pad _ hy)

theorem lit_perm (g : A.Gate B) {y : F.X A} (hy : F.Lit y) :
    F.Lit (F.perm g y) := by
  rw [← F.hot_pad_empty, F.pad_perm g (.refl empty)]
  exact Core.hot_perm _ _ (F.hot_pad _ hy)

theorem point_stk (P : Slots) (y : P → F.X A) (hy : ∀ j, F.Lit (y j)) :
    F.point (F.stk P y) = stack P (fun j => F.point (y j)) := by
  rw [point, F.pad_stk]
  exact Core.pt_stk P _ (fun j => F.hot_pad _ (hy j))

theorem lit_stk (P : Slots) (y : P → F.X A) (hy : ∀ j, F.Lit (y j)) :
    F.Lit (F.stk P y) := by
  rw [← F.hot_pad_empty, F.pad_stk]
  exact Core.hot_stk P _ (fun j => F.hot_pad _ (hy j))

theorem point_mix (P : Slots) (g : P.GLQ) {y : F.X (copies P A)} (hy : F.Lit y) :
    F.point (F.mix P g y) = Conjectures.Bsd.SeedC03.HeckeWeil.G.mix (W := Mark.base F.W) P (A := A) g (F.point (A := copies P A) y) := by
  rw [point, F.pad_mix]
  exact Core.pt_mix _ _ (F.hot_pad _ hy)

theorem lit_mix (P : Slots) (g : P.GLQ) {y : F.X (copies P A)} (hy : F.Lit y) :
    F.Lit (F.mix P g y) := by
  rw [← F.hot_pad_empty, F.pad_mix]
  exact Core.hot_mix _ _ (F.hot_pad _ hy)

omit [F.Core] in
theorem pad_prod' {L M N : Layout τ} (h : Hom ((Layout.append L M)) N) (x : F.X A) (y : F.X B) :
    F.pad N (F.prod x y) =
      F.permY (.refl _) h (F.prodY (F.pad L x) (F.pad M y)) := by
  rw [← F.pad_prod, ← F.pad_perm, F.perm_refl]

theorem lit_prod {x : F.X A} {y : F.X B} (hx : F.Lit x) (hy : F.Lit y) :
    F.Lit (F.prod x y) := by
  rw [← F.hot_pad_empty, F.pad_prod' (.left _)]
  exact Core.hot_perm _ _ (Core.hot_prod (F.hot_pad _ hx) (F.hot_pad _ hy))

theorem point_prod {x : F.X A} {y : F.X B} (hx : F.Lit x) (hy : F.Lit y) :
    F.point (F.prod x y) = (Web.ten _ (F.point x) (F.point y)) := by
  have h1 := F.hot_pad empty hx
  have h2 := F.hot_pad empty hy
  rw [point, F.pad_prod' (.left _), Core.pt_perm _ _ (Core.hot_prod h1 h2),
    Core.pt_prod h1 h2]
  rfl

theorem bare_align_perm (g : A.Gate B) {x y} (h : (F.bare A).Align x y) :
    (F.bare B).Align (F.perm g x) (F.perm g y) := by
  rw [← F.align_pad empty, F.pad_perm g (.refl _)]
  exact Core.align_perm _ _ ((F.align_pad _).mpr h)

theorem bare_align_prod {x y x' y'} (h : (F.bare A).Align x y) (h' : (F.bare B).Align x' y') :
    (F.bare _).Align (F.prod x x') (F.prod y y') := by
  rw [← F.align_pad ((Layout.append empty empty)), F.pad_prod]
  exact Core.align_prod ((F.align_pad _).mpr h) ((F.align_pad _).mpr h')

theorem bare_align_stk (P : Slots) (x y : P → F.X A)
    (h : ∀ j, (F.bare A).Align (x j) (y j)) :
    (F.bare _).Align (F.stk P x) (F.stk P y) := by
  rw [← F.align_pad empty, F.pad_stk]
  exact Core.align_stk _ _ _ (fun j => (F.align_pad _).mpr (h j))

open Filter Topology

private theorem gen_o {X Y : Plate} (d : Desk X Y) [d.Laws] : d.Gen X.o := by
  have ht {J} (h : 0 < J) : d.T X.o Y.o J = 0 := by simp [Desk.T, Desk.R, Desk.Laws.origin h]
  have hv : d.v X.o = 0 := Tendsto.limUnder_eq
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (ht h).symm))
  refine ⟨d.good_o, 0, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with J h
  simp [Desk.err, ht h, hv, show d.rev.v Y.o = 0 from hv]

theorem lit_o (A : Rows I) : F.Lit (F.X A).o := gen_o _

omit [F.Ink] in
theorem hot_o (A : Rows I) (L : Layout τ) : F.Hot (F.Y A L).o := gen_o _

theorem pt_pad (L : Layout τ) {x : F.X A} (hx : F.Lit x) :
    F.pt A L (F.pad L x) =
      F.W.act (A := shelf (A.prod (.unit I)) L) (B := shelf A L) (Rows.Gate.runit A, .refl L)
        (F.W.act (A := shelf (A.prod (.unit I)) ((Layout.append empty L)))
          (B := shelf (A.prod (.unit I)) L) (Rows.Gate.refl _, .left L)
          ((Web.ten _ ((show F.W (shelf A empty) from F.point x))
            ((0 : F.W (shelf (Rows.unit I) L)))))) := by
  have h1 := F.hot_pad empty hx
  have h2 := F.hot_o (.unit _) L
  have h3 := Core.hot_prod h1 h2
  calc
    _ = F.pt A L (F.pad L (F.perm (.runit A) (F.prod x (F.X _).o))) := by
      rw [F.prod_runit]
    _ = _ := by
      rw [F.pad_perm _ (.refl L), F.pad_prod' (.left _), F.pad_o,
        Core.pt_perm _ _ (Core.hot_perm (.refl _) (.left L) h3), Core.pt_perm _ _ h3,
        Core.pt_prod h1 h2, Core.pt_o]
      rfl

end Conjectures.Bsd.BookModel.Print.Printer

end
end
end FromC02PrintBare

/- C02.Print.Record -/
noncomputable section FromC02PrintRecord

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Stamp Layout Filter
open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology Classical

variable {K : Type} [Field K] {I : Type 1} {u : Ultrafilter I}

theorem record_rel {R : Type} [Finite R] (v : Plane) (s : ℝ) (p : Plane) (x y : R) :
    (record K R v s).view.rel p x y ↔ (p = 0 ∨ p = v → x = y) :=
  or_imp.symm

theorem record_T {R : Type} [Finite R] [d : DecidableEq R] (v : Plane) (s : ℝ) (x y : R) :
    (record K R v s).T x y = if x = y then 1 else 0 := by
  cases Subsingleton.elim d (Classical.typeDecidableEq R)
  exact Matrix.one_apply

theorem Near.record {A : I → Type} [∀ i, Finite (A i)]
    {v : I → Plane} (hv : Tendsto v u (𝓝 0)) (s : I → ℝ) :
    Near u (fun i => Print.record K (A i) (v i) (s i)) := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with i hi p ⟨x, y, h⟩
  erw [record_rel] at h
  rcases (Classical.not_imp.mp h).1 with rfl | rfl
  · simpa using hε.le
  · simpa using hi.le

theorem record_shows {R : Type} [Finite R] (v : Plane) (s : ℝ) :
    Shows (record K R v s) := by
  intro a b x y hx hy h
  erw [record_rel] at h
  erw [record_T] at hx hy
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx hy
  exact hx.trans ((h (.inl rfl)).trans hy.symm)

theorem Shows.copy_wire {R B : Type} [Finite B] {x : Gen K R}
    (hx : Shows x) (f : R → (B ≃ B)) :
    Copy ((x.prod (Gen.wire K B 0)).rows (fun (a, b) => (a, (f a).symm b)))
      (x.prod (Gen.wire K B 0)) := by
  refine ⟨{z : R × x.X // x.T z.1 z.2 ≠ 0} × B,
      fun (z,b) => (z.1.2,b), fun (z,b) => (z.1.2, f z.1.1 b), ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro p ⟨⟨⟨r, u⟩, h⟩, b⟩ ⟨⟨⟨r', u'⟩, h'⟩, b'⟩
    change x.view.rel p u u' ∧ (p = 0 → b = b') ↔
      x.view.rel p u u' ∧ (p = 0 → f r b = f r' b')
    refine and_congr_right fun hrel => imp_congr_right ?_
    rintro rfl
    rw [hx r r' _ _ h h' hrel, EmbeddingLike.apply_eq_iff_eq]
  · rintro ⟨r, b⟩ ⟨⟨⟨r', u⟩, h'⟩, b'⟩
    change x.T r u * (1 : Matrix B B K) ((f r).symm b) b' =
      x.T r u * (1 : Matrix B B K) b (f r' b')
    by_cases h : x.T r u = 0
    · simp [h]
    · rw [hx r r' _ _ h h' (x.view.refl ..)]
      simp only [Matrix.one_apply, Equiv.symm_apply_eq]
  · rintro ⟨r, b⟩ ⟨u, b'⟩ h
    change x.T r u * _ ≠ 0 at h
    exact ⟨(⟨(r, u), left_ne_zero_of_mul h⟩, b'), rfl⟩
  · rintro ⟨r, b⟩ ⟨u, b'⟩ h
    change x.T r u * _ ≠ 0 at h
    exact ⟨(⟨(r, u), left_ne_zero_of_mul h⟩, (f r).symm b'),
      Prod.ext rfl ((f r).apply_symm_apply b')⟩

namespace Printer

variable [Nonempty I] {τ : Type} [CharZero K] {S : Setup K I} {D : Decor τ}
variable (F : Printer S D) [F.Ink] {A B : Rows I}

theorem perm_ctrl_o (p : ∀ i, A i → (B i ≃ B i))
    {x : Slip K A} (hx : Near S.u x) (h : ∀ᶠ i in S.u, Shows (x i)) :
    F.perm (ctrl (A := A) (B := B) p) (F.prod (F.deck A x) (F.X B).o) =
      F.prod (F.deck A x) (F.X B).o := by
  rw [← Ink.deck_wire, ← Ink.deck_prod hx .wire,
    ← Ink.deck_perm _ (hx.prod .wire)]
  exact F.deck_copy ((hx.prod .wire).rows _) (hx.prod .wire)
    (h.mono fun _ hi => hi.copy_wire _)

variable {v : I → Plane}

theorem perm_tape (hv : Tendsto v S.u (𝓝 0)) (s) (g : A.Gate B) :
    F.perm g (F.tape A v s) = F.tape B v s := by
  unfold tape
  rw [← Ink.deck_perm _ (.record hv _)]
  symm
  refine F.deck_iso (.record hv _) (.of_forall fun i =>
    ⟨(g i).symm, ?_, fun _ => rfl, ?_⟩)
  · intro z x y
    change _ ↔ (record K (A i) (v i) (s i)).view.rel _ _ _
    erw [record_rel, record_rel]
    exact imp_congr_right fun _ => (g i).symm.injective.eq_iff.symm
  · intro x y
    change _ = (record K (A i) _ _).T _ _
    erw [record_T, record_T]
    exact if_congr (g i).symm.injective.eq_iff.symm rfl rfl

theorem prod_tape (hv : Tendsto v S.u (𝓝 0)) (s t) :
    F.prod (F.tape A v s) (F.tape B v t) = F.tape (A.prod B) v (s + t) := by
  unfold tape
  rw [← Ink.deck_prod (.record hv _) (.record hv _)]
  symm
  refine F.deck_iso (.record hv _) (.of_forall fun i =>
    ⟨Equiv.refl _, ?_, fun _ => ?_, ?_⟩)
  · rintro p ⟨a, b⟩ ⟨c, d⟩
    change _ ↔ (record K _ (v i) (s i)).view.rel p a c ∧
      (record K _ (v i) (t i)).view.rel p b d
    rw [record_rel, record_rel, record_rel, Prod.mk.injEq, imp_and]
  · change 0 + (s i + t i) = (0 + s i) + (0 + t i)
    simp
  · rintro ⟨a, b⟩ ⟨c, d⟩
    change _ = (record K _ _ _).T a c * (record K _ _ _).T b d
    simp [record_T, ite_and]
    split_ifs <;> rfl

theorem tape_zero (A : Rows I) : F.tape A 0 0 = (F.X A).o := by
  unfold tape
  rw [← Ink.deck_wire]
  symm
  refine F.deck_iso .wire (.of_forall fun i =>
    ⟨Equiv.refl _, ?_, fun _ => (add_zero _).symm, fun _ _ => rfl⟩)
  intro p x y
  erw [record_rel]
  exact imp_congr (or_self _).symm.to_iff .rfl

open Conjectures.Bsd.SeedC03.HeckeWeil.G
variable [F.Core]

theorem act_ctrl_zero (p : ∀ i, A i → (B i ≃ B i)) {x : Slip K A}
    (hx : Near S.u x) (h : ∀ᶠ i in S.u, Shows (x i)) (lit : F.Lit (F.deck A x)) :
    (Mark.base F.W).act (ctrl (A := A) (B := B) p) ((Web.ten _ (F.point (F.deck A x)) 0)) =
      (Web.ten _ (F.point (F.deck A x)) 0) := by
  have he := (F.point_perm _ (F.lit_prod lit (F.lit_o B))).symm.trans
    (congrArg F.point (F.perm_ctrl_o p hx h))
  rwa [F.point_prod lit (F.lit_o B), F.point_o] at he

theorem act_tapes (hv : Tendsto v S.u (𝓝 0)) {s t} (hx : F.Lit (F.tape A v s))
    (hy : F.Lit (F.tape B v t)) (g : (A.prod B).Gate (A.prod B)) :
    (Mark.base F.W).act g ((Web.ten _ (F.point (F.tape A v s)) (F.point (F.tape B v t)))) =
      (Web.ten _ (F.point (F.tape A v s)) (F.point (F.tape B v t))) := by
  rw [← F.point_prod hx hy, ← F.point_perm g (F.lit_prod hx hy),
    F.prod_tape hv, F.perm_tape hv]

end Printer
end Conjectures.Bsd.BookModel.Print

end
end
end FromC02PrintRecord
