import Mathlib
import Conjectures.Bsd.ClosureExportRadcomProviders2
import Conjectures.Bsd.ClosureExportRadcomC06Faithful

/-!
Faithful plain-term signature export for `divFilter`, `Ground`, `Bill`, `Budget`,
`Zone`, and `Mold` over `SeedC03.{NF, Ground, RP, Abs, Sector}` from `C03ext4`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C03/Lit/{DivFilter,Bill,Budget,Zone,Mold}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC04C06

open Filter
open Conjectures.Bsd.SeedC03
open scoped Kronecker BigOperators

/-! ## 1. Divisibility filter (`C03/Lit/DivFilter.lean`) -/

/-- Eventually for sufficiently divisible positive `D`. -/
def divFilter : Filter ℕ where
  sets := {s | ∃ n : ℕ, 0 < n ∧ ∀ D, 0 < D → n ∣ D → D ∈ s}
  univ_sets := ⟨1, Nat.zero_lt_one, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨n, hn, h⟩ hst
    exact ⟨n, hn, fun _ h₁ h₂ => hst (h _ h₁ h₂)⟩
  inter_sets := by
    rintro s t ⟨m, hm, h⟩ ⟨n, hn, g⟩
    exact ⟨m * n, Nat.mul_pos hm hn, fun D hD h' =>
      ⟨h D hD (Nat.dvd_trans (Nat.dvd_mul_right ..) h'),
       g D hD (Nat.dvd_trans (Nat.dvd_mul_left ..) h')⟩⟩

instance : divFilter.NeBot := by
  rw [neBot_iff]
  intro h
  have : ∀ᶠ _ in divFilter, False := by simp [h]
  obtain ⟨n, hn, h⟩ := this
  exact h n hn (Nat.dvd_refl _)

lemma divFilter_le_atTop : divFilter ≤ atTop := by
  intro s hs
  obtain ⟨n, h⟩ := mem_atTop_sets.mp hs
  exact ⟨n + 1, Nat.succ_pos _, fun D hD h' =>
    h D (Nat.le_trans (Nat.le_succ n) (Nat.le_of_dvd hD h'))⟩

/-! ## 2. Ground equality & Bills (`C03/Lit/Bill.lean`) -/

/-- Indistinguishable over a ground field (`C03/Lit/Bill.lean:51`). -/
def groundSame {r : RP} : Ground → Abs r → Abs r → Prop
  | ⊤, v, w => v = w
  | (F : NF), v, w => v.restr F = w.restr F

/-- A bill of allowances (real Arakelov divisor, `C03/Lit/Bill.lean:67`). -/
structure Bill where
  fn : (r : RP) → Abs r → ℝ
  cofinite : ∀ᶠ r in Filter.cofinite, ∀ v, fn r v = 0
  field : ∃ F : NF, ∀ ⦃r v w⦄, AV.restr v F = AV.restr w F → fn r v = fn r w

namespace Bill

instance : CoeFun Bill (fun _ => ∀ {r : RP}, Abs r → ℝ) := ⟨fun d {_} => d.fn _⟩

def Over (d : Bill) (g : Ground) : Prop :=
  ∀ ⦃r : RP⦄ ⦃v w : Abs r⦄, groundSame g v w → d v = d w

lemma fn_injective : Function.Injective fn := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {a b : Bill} (h : ∀ ⦃r : RP⦄ (v : Abs r), a v = b v) : a = b :=
  fn_injective <| by funext; apply h

lemma exists_over (a : Bill) : ∃ F : NF, a.Over F := a.field

lemma Over.mono {a : Bill} {g h : Ground} (ha : a.Over g) (le : g ≤ h) : a.Over h := by
  intro r v w p
  apply ha
  cases g with
  | none =>
    cases h with
    | none => exact p
    | some E => exact (WithTop.not_top_le_coe E le).elim
  | some F =>
    cases h with
    | none => exact congrArg (fun u => AV.restr u F) p
    | some E => exact AV.restr_mono (WithTop.coe_le_coe.mp le) p

lemma eventually_over (a : Bill) : ∀ᶠ (F : NF) in atTop, a.Over F := by
  obtain ⟨F, hF⟩ := a.exists_over
  exact (eventually_ge_atTop F).mono fun _ le => hF.mono (WithTop.coe_le_coe.mpr le)

instance : Zero Bill := ⟨⟨fun _ _ => 0, by simp, ⟨⊥, fun _ _ _ _ => rfl⟩⟩⟩

def zip (f : ℝ → ℝ → ℝ) (z : f 0 0 = 0) (a b : Bill) : Bill where
  fn _ v := f (a v) (b v)
  cofinite := by
    filter_upwards [a.cofinite, b.cofinite] with r ha hb v
    rw [ha, hb, z]
  field := by
    obtain ⟨F, h, k⟩ := (a.eventually_over.and b.eventually_over).exists
    exact ⟨F, fun _ _ _ e => congrArg₂ f (h e) (k e)⟩

instance : Add Bill := ⟨zip (· + ·) (by simp)⟩
instance : Sub Bill := ⟨zip (· - ·) (by simp)⟩
instance : Max Bill := ⟨zip (· ⊔ ·) (by simp)⟩
instance : Min Bill := ⟨zip (· ⊓ ·) (by simp)⟩
instance : Neg Bill := ⟨zip (fun _ x => -x) (by simp) 0⟩
instance : SMul ℕ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩
instance : SMul ℤ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩
instance : SMul ℝ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩

instance : AddCommGroup Bill :=
  fn_injective.addCommGroup _ rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

instance : Module ℝ Bill :=
  Function.Injective.module _ (AddMonoidHom.mk' fn fun _ _ => rfl)
    fn_injective (by intros; rfl)

instance : PartialOrder Bill where
  le a b := ∀ ⦃r : RP⦄ (v : Abs r), a v ≤ b v
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ v := le_trans (h v) (k v)
  le_antisymm _ _ h k := ext fun _ v => le_antisymm (h v) (k v)

instance : DistribLattice Bill :=
  fn_injective.distribLattice _ Iff.rfl Iff.rfl (by intros; rfl) (by intros; rfl)

/-- Indicator over a rational place (`C03/Lit/Bill.lean:216`). -/
def atRP (r : RP) : Bill where
  fn q _ := if q = r then 1 else 0
  cofinite := by
    filter_upwards [eventually_cofinite_ne r] with q h v
    simp [h]
  field := ⟨⊥, fun _ _ _ _ => rfl⟩

/-- Local degree at rational place `r` (`C03/Lit/Bill.lean:243`). -/
def localDeg (a : Bill) (r : RP) : ℝ :=
  ∑ s : Sector a.exists_over.choose r, s.weight * a s.lift

/-- Global Arakelov degree (`C03/Lit/Bill.lean:288`). -/
def deg (a : Bill) : ℝ := ∑' r : RP, a.localDeg r

end Bill

/-! ## 3. Budget predicates (`C03/Lit/Budget.lean`) -/

namespace Budget

def dsq (D : ℕ) : ℝ := (D : ℝ) ^ 2

def Based (g : Ground) (s : ℕ → Set KB) : Prop :=
  ∃ F : NF, ↑F ≤ g ∧ ∀ᶠ D in divFilter, s D ⊆ F

def Low {r : RP} (v : Abs r) (h : ℝ) (s : ℕ → Set KB) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter, ∀ x ∈ s D, v.abs x ≤ Real.exp (dsq D * (h + ε))

def Covers (b : Bill) (x : KB) : Prop :=
  ∀ ⦃r : RP⦄ (v : Abs r), v.abs x ≤ Real.exp (b v)

def Pays (d : Bill) (s : ℕ → Set KB) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter,
    ∃ e : Bill, 0 ≤ e ∧ e.deg ≤ ε ∧ ∀ x ∈ s D, Covers (dsq D • (d + e)) x

def entries {m n : ℕ → Type*} (A : ∀ D, Matrix (m D) (n D) KB) (D : ℕ) : Set KB :=
  {x | ∃ i j, A D i j = x}

end Budget

/-! ## 4. Zones (`C03/Lit/Zone.lean`) -/

/-- A zone at a rational place: finite union of sectors (`C03/Lit/Zone.lean:15`). -/
structure Zone (r : RP) where
  carrier : Set (Abs r)
  field : ∃ F : NF, ∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → (v ∈ carrier ↔ w ∈ carrier)

namespace Zone

variable {r : RP}

instance : SetLike (Zone r) (Abs r) :=
  ⟨carrier, by rintro ⟨⟩ ⟨⟩ e; cases e; rfl⟩

instance : PartialOrder (Zone r) := .lift _ SetLike.coe_injective

instance : IsConcreteLE (Zone r) (Abs r) := ⟨Iff.rfl⟩

def Over (S : Zone r) (g : Ground) : Prop :=
  ∀ ⦃v w : Abs r⦄, groundSame g v w → (v ∈ S ↔ w ∈ S)

lemma exists_over (S : Zone r) : ∃ F : NF, S.Over F := S.field

lemma Over.mono {S : Zone r} {g h : Ground} (hS : S.Over g) (le : g ≤ h) : S.Over h := by
  intro v w p
  apply hS
  cases g with
  | none =>
    cases h with
    | none => exact p
    | some E => exact (WithTop.not_top_le_coe E le).elim
  | some F =>
    cases h with
    | none => exact congrArg (fun u => AV.restr u F) p
    | some E => exact AV.restr_mono (WithTop.coe_le_coe.mp le) p

lemma eventually_over (S : Zone r) : ∀ᶠ (F : NF) in atTop, S.Over F := by
  obtain ⟨F, hF⟩ := S.exists_over
  exact (eventually_ge_atTop F).mono fun _ le => hF.mono (WithTop.coe_le_coe.mpr le)

def zip (f : Prop → Prop → Prop) (S T : Zone r) : Zone r where
  carrier := {v | f (v ∈ S) (v ∈ T)}
  field := by
    obtain ⟨F, h, k⟩ := (S.eventually_over.and T.eventually_over).exists
    exact ⟨F, fun _ _ e => iff_of_eq (congrArg₂ f (propext (h e)) (propext (k e)))⟩

instance : Top (Zone r) := ⟨⟨Set.univ, ⊥, fun _ _ _ => Iff.rfl⟩⟩
instance : Bot (Zone r) := ⟨⟨∅, ⊥, fun _ _ _ => Iff.rfl⟩⟩
instance : Max (Zone r) := ⟨zip Or⟩
instance : Min (Zone r) := ⟨zip And⟩
instance : Compl (Zone r) := ⟨zip (fun _ b => ¬b) ⊥⟩
instance : SDiff (Zone r) := ⟨zip (fun a b => a ∧ ¬b)⟩
instance : HImp (Zone r) := ⟨zip (fun a b => a → b)⟩

instance : BooleanAlgebra (Zone r) :=
  SetLike.coe_injective.booleanAlgebra _ Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Global predicate on all absolute values (`C03/Lit/Zone.lean:111`). -/
def Has (S : Zone r) {q : RP} (v : Abs q) : Prop :=
  ∃ e : q = r, (e ▸ v : Abs r) ∈ S

lemma Has.eq {S : Zone r} {q : RP} {u : Abs q} (h : S.Has u) : q = r := h.choose

lemma Over.has_iff {S : Zone r} {g : Ground} (hS : S.Over g) {q : RP} {u u' : Abs q}
    (h : groundSame g u u') : S.Has u ↔ S.Has u' := by
  by_cases eq : q = r
  · subst q
    exact iff_of_eq (congrArg (·) (propext (by
      have hu : S.Has u ↔ u ∈ S := ⟨fun ⟨e, he⟩ => by cases e; exact he, fun hu => ⟨rfl, hu⟩⟩
      have hu' : S.Has u' ↔ u' ∈ S := ⟨fun ⟨e, he⟩ => by cases e; exact he, fun hu' => ⟨rfl, hu'⟩⟩
      exact hu.trans ((hS h).trans hu'.symm))))
  · exact ⟨fun p => (eq p.eq).elim, fun p => (eq p.eq).elim⟩

/-- Indicator of a zone as a bill (`C03/Lit/Zone.lean:126`). -/
def bill (S : Zone r) : Bill where
  fn _ u :=
    letI := Classical.propDecidable
    if S.Has u then 1 else 0
  cofinite := by
    let := Classical.propDecidable
    filter_upwards [eventually_cofinite_ne r] with q h u
    exact ite_eq_right (fun p => h p.eq)
  field := by
    let := Classical.propDecidable
    obtain ⟨F, hF⟩ := S.exists_over
    exact ⟨F, fun _ _ _ e => if_congr (hF.has_iff e) rfl rfl⟩

def weight (S : Zone r) : ℝ := S.bill.deg

end Zone

/-! ## 5. Molds (`C03/Lit/Mold.lean`) -/

/-- Formal matrix molds for literal coordinates (`C03/Lit/Mold.lean:11`). -/
inductive Mold : Type
| one
| block
| atom (g : ℕ) (n : ℕ → ℕ) (e : (D : ℕ) → Matrix (Fin (n D)) (Fin (n D)) KB)
| add (X Y : Mold)
| mul (X Y : Mold)

namespace Mold

instance : One Mold := ⟨one⟩
instance : Add Mold := ⟨add⟩
instance : Mul Mold := ⟨mul⟩

def grade : Mold → ℕ :=
  Mold.rec 0 1 (fun g _ _ => g) (fun _ _ g _ => g) (fun _ _ g h => g + h)

def ix : Mold → ℕ → Type :=
  Mold.rec
    (fun _ => Unit)
    (fun D => Fin (D ^ 2))
    (fun _ n _ D => Fin (n D))
    (fun _ _ X Y D => X D ⊕ Y D)
    (fun _ _ X Y D => X D × Y D)

instance (X : Mold) (D : ℕ) : Fintype (X.ix D) :=
  Mold.rec (motive := fun Y => Fintype (Y.ix D))
    (inferInstanceAs (Fintype Unit))
    (inferInstanceAs (Fintype (Fin _)))
    (fun _ _ _ => inferInstanceAs (Fintype (Fin _)))
    (fun X Y ih1 ih2 => by
      letI := ih1
      letI := ih2
      exact inferInstanceAs (Fintype (X.ix D ⊕ Y.ix D)))
    (fun X Y ih1 ih2 => by
      letI := ih1
      letI := ih2
      exact inferInstanceAs (Fintype (X.ix D × Y.ix D))) X

instance (X : Mold) (D : ℕ) : DecidableEq (X.ix D) :=
  Mold.rec (motive := fun Y => DecidableEq (Y.ix D))
    (inferInstanceAs (DecidableEq Unit))
    (inferInstanceAs (DecidableEq (Fin _)))
    (fun _ _ _ => inferInstanceAs (DecidableEq (Fin _)))
    (fun X Y ih1 ih2 => by
      letI := ih1
      letI := ih2
      exact inferInstanceAs (DecidableEq (X.ix D ⊕ Y.ix D)))
    (fun X Y ih1 ih2 => by
      letI := ih1
      letI := ih2
      exact inferInstanceAs (DecidableEq (X.ix D × Y.ix D))) X

abbrev Mat (X Y : Mold) := (D : ℕ) → Matrix (Y.ix D) (X.ix D) KB

def id : (X : Mold) → X.Mat X :=
  Mold.rec (fun _ => 1) (fun _ => 1) (fun _ _ e => e)
    (fun _ _ e f D => Matrix.fromBlocks (e D) 0 0 (f D))
    (fun _ _ e f D => e D ⊗ₖ f D)

variable {X Y Z T : Mold}

namespace Mat

def comp (B : Y.Mat Z) (A : X.Mat Y) : X.Mat Z := fun D => B D * A D

def ten (A : X.Mat Y) (B : Z.Mat T) : (X * Z).Mat (Y * T) :=
  fun D => A D ⊗ₖ B D

def perm (e : (D : ℕ) → X.ix D ≃ Y.ix D) : X.Mat Y :=
  fun D => (X.id D).submatrix (e D).symm (fun x => x)

def rate (A : X.Mat Y) (D : ℕ) : ℝ :=
  ((A D).rank : ℝ) / Budget.dsq D ^ X.grade

end Mat

def fst (X Y : Mold) : (X + Y).Mat X := fun D => Matrix.fromCols (X.id D) 0
def snd (X Y : Mold) : (X + Y).Mat Y := fun D => Matrix.fromCols 0 (Y.id D)
def swap (X Y : Mold) : (X * Y).Mat (Y * X) := Mat.perm fun _ => Equiv.prodComm _ _
def lunit (X : Mold) : (1 * X).Mat X := Mat.perm fun _ => Equiv.punitProd _
def runit (X : Mold) : (X * 1).Mat X := Mat.perm fun _ => Equiv.prodPUnit _
def assoc (X Y Z : Mold) : (X * Y * Z).Mat (X * (Y * Z)) := Mat.perm fun _ => Equiv.prodAssoc _ _ _

def num (x : ℕ → KB) : Mat 1 1 := fun D => Matrix.of fun _ _ => x D

def plain (k : ℕ) (n : ℕ → ℕ) : Mold := atom k n (fun _ => 1)

def Fits (k : ℕ) (n : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ D in divFilter, n D ≤ C * (D ^ 2) ^ k

def Good (g : Ground) : Mold → Prop :=
  Mold.rec True True
    (fun k n e => Fits k n ∧ Budget.Based g (Budget.entries e) ∧
      Budget.Pays 0 (Budget.entries e) ∧ ∀ᶠ D in divFilter, e D * e D = e D)
    (fun X Y h k => h ∧ k ∧ X.grade = Y.grade)
    (fun _ _ h k => h ∧ k)

structure Mat.Good (g : Ground) (A : X.Mat Y) : Prop where
  src : X.Good g
  tgt : Y.Good g
  grade : X.grade = Y.grade
  based : Budget.Based g (Budget.entries A)
  left : ∀ᶠ D in divFilter, Y.id D * A D = A D
  right : ∀ᶠ D in divFilter, A D * X.id D = A D

structure Mat.Global (g : Ground) (A : X.Mat Y) : Prop extends A.Good g where
  paid : ∃ d : Bill, Budget.Pays d (Budget.entries A)

end Mold

end Conjectures.Bsd.RadcomMegaC04C06
