import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book083
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book086
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book090
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical

structure Code (n : ℕ) where
  pins : Type
  [finite : Fintype pins]
  write : B n ≃ (pins → Bool)

instance proofInstance091_1 : ProjectionType (@Code.finite) := @Code.finite

variable {m h d n : ℕ}

namespace Code

def format (c : Code n) : Format := ⟨B n, c.pins, c.write⟩
def std (n : ℕ) : Code n := ⟨(Format.addr n).pins, (Format.addr n).code⟩

theorem width (c : Code n) : Fintype.card c.pins = n := by
  have e := Fintype.card_congr c.write
  simp only [B, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at e
  exact Nat.pow_right_injective (by decide : 2 ≥ 2) e.symm

def recode (f : Format) (g : B n ≃ f.obj) : Code n := ⟨f.pins, g.trans f.code⟩

def numbered (f : Format) : Code f.width := recode f (Design.number f).symm

theorem number (f : Format) (x : f.obj) :
    (numbered f).write (Design.number f x) = f.code x :=
  congrArg f.code ((Design.number f).symm_apply_apply x)

end Code

abbrev Sites (m h : ℕ) := B m × B h
abbrev Source (Ω : Type*) (m h : ℕ) := Sites m h → Set (Ω → Bool)

variable {Ω : Type*} {src : Source Ω m h} {nav : B m → B d → B m} {a : Ω → Bool}

def Visible (src : Source Ω m h) (nav : B m → B d → B m) (r : ℕ) (p : Sites m h) (a : Ω → Bool) : Prop :=
  (∃ b, a = fun _ => b) ∨ ∃ y, Reach nav r p.1 y ∧ a ∈ src (y, p.2)

private theorem walk_add {x y z : B m} {r s : ℕ} (hx : Reach nav r x y) (hy : Reach nav s y z) :
    Reach nav (s + r) x z := by
  induction r generalizing x with
  | zero => subst y; exact hy
  | succ _ ih =>
    obtain ⟨i, hi, h⟩ := hx
    exact ⟨i, hi, ih h⟩

variable {x y : B m} {j : B h} {r s : ℕ}

theorem Visible.start (ha : a ∈ src (x, j)) : Visible src nav r (x, j) a :=
  .inr ⟨x, Reach.refl .., ha⟩

theorem Visible.move (ha : Visible src nav r (y, j) a) (h : Reach nav s x y) :
    Visible src nav (r + s) (x, j) a := by
  rcases ha with ha|⟨z, hz, ha⟩
  · exact .inl ha
  · exact .inr ⟨z, walk_add h hz, ha⟩

theorem Visible.mono (ha : Visible src nav r (x, j) a) (h : r ≤ s) :
    Visible src nav s (x, j) a := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ha.move (Reach.refl ..)

def Local (src : Source Ω m h) (nav : B m → B d → B m) (r : ℕ) (c : Code n)
    (f : Ω → B m → B h → B n) : Prop :=
  ∀ i j t, Visible src nav r (i, j) (fun w => c.write (f w i j) t)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical

variable {m h d r : ℕ} {Ω I : Type*} {nav : B m → B d → B m}

def Reciprocal (nav : B m → B d → B m) := ∀ i j, nav i j ≠ i → ∃ l, nav (nav i j) l = i

theorem Visible.weaken {src src' : Source Ω m h} {p f} (h : Visible src nav r p f)
    (hs : ∀ p, src p ⊆ src' p) : Visible src' nav r p f := by
  rcases h with h|⟨v, h, hv⟩
  · exact .inl h
  · exact .inr ⟨v, h, hs _ hv⟩

private theorem path_of_reach {x y : B m} (h : Reach nav r x y) :
    ∃ p : ℕ → B m, p 0 = x ∧ p r = y ∧
      ∀ t < r, p (t + 1) = p t ∨ ∃ i, nav (p t) i = p (t + 1) := by
  induction r generalizing x with
  | zero => exact ⟨fun _ => x, rfl, h, by simp⟩
  | succ r ih =>
    obtain ⟨z, hz, h⟩ := h
    obtain ⟨p, hp, hf, hs⟩ := ih h
    let f : ℕ → B m := fun n => Nat.casesOn n x p
    refine ⟨f, rfl, hf, ?_⟩
    rintro (_|t) ht
    · change p 0 = x ∨ ∃ i, nav x i = p 0
      rw [hp]; exact hz
    · exact hs t (by omega)

structure Plan (src : Source Ω m h) (nav : B m → B d → B m) (r : ℕ)
    (dest : I → Sites m h) (value : I → Ω → Bool) where
  station : I → ℕ → B m
  start : ∀ i, (∃ b, value i = fun _ => b) ∨ value i ∈ src (station i 0, (dest i).2)
  step : ∀ i t, t < r → station i (t + 1) = station i t ∨ ∃ j, nav (station i t) j = station i (t + 1)
  finish : ∀ i, station i r = (dest i).1

variable {src : Source Ω m h} {dest : I → Sites m h} {value : I → Ω → Bool}

def plan (sym : Reciprocal nav) (hw : ∀ i, Visible src nav r (dest i) (value i)) :
    Plan src nav r dest value := by
  have exists_route (i : I) : ∃ a : ℕ → B m,
      ((∃ b, value i = fun _ => b) ∨ value i ∈ src (a 0, (dest i).2)) ∧
      (∀ t < r, a (t + 1) = a t ∨ ∃ j, nav (a t) j = a (t + 1)) ∧ a r = (dest i).1 := by
    rcases hw i with hg|⟨v, hv, h⟩
    · exact ⟨fun _ => (dest i).1, .inl hg, fun _ _ => .inl rfl, rfl⟩
    obtain ⟨f, hi, hf, hs⟩ := path_of_reach (hv.symm sym)
    exact ⟨f, .inr (hi.symm ▸ h), hs, hf⟩
  choose p hi hs hf using exists_route
  exact ⟨p, hi, hs, hf⟩

namespace Plan
variable (p : Plan src nav r dest value)

def register (a : Ω) (i : I) : ℕ → Bool
  | 0 => value i a
  | k + 1 => register a i k

theorem regValue_eq (a : Ω) (i : I) (t : ℕ) : register (value:=value) a i t = value i a := by
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

def loc (i : I) (t : ℕ) : Sites m h := (p.station i t, (dest i).2)

theorem reaches (i : I) (t : Fin (r + 1)) : Reach nav r (p.station i t) (dest i).1 := by
  have h (k : ℕ) : Reach nav k (p.station i t) (p.station i (min (t.val + k) r)) := by
    induction k with
    | zero => rw [Nat.add_zero t.val, min_eq_left (Nat.le_of_lt_succ t.isLt)]; rfl
    | succ k ih =>
      apply ih.tail
      by_cases hk : t.val + k < r
      · rw [min_eq_left hk.le, min_eq_left (by omega : t.val + (k + 1) ≤ r), ← Nat.add_assoc]
        exact p.step i _ hk
      · rw [min_eq_right (by omega : r ≤ t.val + k), min_eq_right (by omega : r ≤ t.val + (k + 1))]
        exact .inl rfl
  simpa only [min_eq_right (Nat.le_add_left r t.val), p.finish] using h r

end Plan
end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical

namespace Plan
variable {m h d r : ℕ} {Ω I J : Type*} [Fintype I] [Fintype J]
    {nav : B m → B d → B m} {src : Source Ω m h} {dest : I → Sites m h} {value : I → Ω → Bool}
    (p : Plan src nav r dest value)

abbrev Event (_ : Plan src nav r dest value) := Fin (r + 1) × I

def site (t : p.Event) := p.loc t.2 t.1

def Sends (t : p.Event) := t.1.val < r ∧ p.loc t.2 (t.1.val + 1) ≠ p.site t

theorem copies : Fintype.card p.Event = (r + 1) * Fintype.card I := by
  change Fintype.card (Fin (r + 1) × I) = _
  rw [Fintype.card_prod, Fintype.card_fin]

theorem transmissions : Fintype.card {t : p.Event // p.Sends t} ≤ r * Fintype.card I := by
  let f (t : {t : p.Event // p.Sends t}) : Fin r × I := (⟨t.val.1, t.property.1⟩, t.val.2)
  have hi : Function.Injective f := by
    intro a b e
    obtain ⟨h, h'⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun x : Fin r => x.val) h)) h')
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem congestion (slot : I → J) (inj : Function.Injective (fun i => (dest i, slot i))) (v : Sites m h) :
    Fintype.card {t : p.Event // p.site t = v} ≤ (r + 1) * 2 ^ ((d + 1) * r) * Fintype.card J := by
  let A := {t : p.Event // p.site t = v}
  have reach (t : A) : Reach nav r v.1 (dest t.val.2).1 := by
    have h := p.reaches t.val.2 t.val.1
    have eq : p.station t.val.2 t.val.1 = v.1 := congrArg Prod.fst t.property
    rw [eq] at h
    exact h
  choose idx atIdx using fun t : A => mem.mpr (reach t)
  let f (t : A) := ((t.val.1, idx t), slot t.val.2)
  have hi : Function.Injective f := by
    intro a b e
    obtain ⟨he, hj⟩ := Prod.mk.inj e
    obtain ⟨ht, hs⟩ := Prod.mk.inj he
    have left : (dest a.val.2).1 = (dest b.val.2).1 := by rw [← atIdx a, ← atIdx b, hs]
    have right : (dest a.val.2).2 = (dest b.val.2).2 := by
      have hh := congrArg Prod.snd (a.property.trans b.property.symm)
      exact hh
    exact Subtype.ext (Prod.ext ht (inj (Prod.ext (Prod.ext left right) hj)))
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hi

end Plan
end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical
variable {m h d e k : ℕ}

def Code.wave (c : Code e) (d r t k : ℕ) : Code (Fmt.wave d r t (.addr e) (.addr k)).width :=
  Code.recode (Fmt.wave d r t c.format (.addr k)) (Design.number (Fmt.wave d r t (.addr e) (.addr k))).symm

theorem Code.wave_at (c : Code e) (d r t k : ℕ) (x : (Fmt.wave d r t (.addr e) (.addr k)).obj) :
    (c.wave d r t k).write (Design.number _ x) = (Fmt.wave d r t c.format (.addr k)).code x :=
  congrArg (Fmt.wave d r t c.format (.addr k)).code ((Design.number _).symm_apply_apply x)

variable {Ω : Type*} {src : Source Ω m h} {nav : B m → B d → B m}
    {rows : Ω → (Fmt.rows m d h (.addr e)).obj} {sel : Ω → B m → B h → B k}
    (hnav : ∀ a i, (rows a i).1 = nav i)
    {s : ℕ} {c : Code e}

def windows (r t : ℕ) (x : (Fmt.rows m d h (.addr e)).obj) (y : B m → B h → B k) :=
  fun i j => Design.number _ ((Fmt.around r t (show (Fmt.waveIn m d h (.addr e) (.addr k)).obj
    from (x, y)) i).2 j)

include hnav in
theorem Local.wave (hx : Local src nav s c (fun a i => (rows a i).2))
    (hy : Local src nav 0 (Code.std k) sel) (r t : ℕ) :
    Local src nav (s + r + t) (c.wave d r t k) (fun a => windows r t (rows a) (sel a)) := by
  rintro i j ⟨v, l, b⟩
  let x := expand t nav i v
  let y := expand r nav x l
  have hu : Reach nav t i x := mem.mp ⟨v, rfl⟩
  have hv : Reach nav r x y := mem.mp ⟨l, rfl⟩
  have he (a : Ω) : (c.wave d r t k).write (windows r t (rows a) (sel a) i j) (v, l, b) =
      (Format.pair c.format (.addr k)).code ((rows a y).2 j, sel a y j) b := by
    unfold windows
    rw [Code.wave_at]
    change (Format.pair c.format (.addr k)).code _ b = _
    apply congrArg (fun p => (Format.pair c.format (.addr k)).code p b)
    unfold Fmt.around Fmt.expand Fmt.zip y x
    simp only [hnav]
    rfl
  simp_rw [he]
  cases b with
  | inl b => exact ((hx y j b).move hv).move hu
  | inr b => exact (((hy y j b).mono (Nat.zero_le s)).move hv).move hu

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical
variable {F K N : Type} {m d h ℓ M r t q D k n u j z : ℕ}
  (U : Print.Printer F K N m d h ℓ M r t q D k n u j z)

def Code.advance (c : Code ℓ) : Code U.labelBits :=
  Code.recode ((c.wave d 1 1 U.digits).format.pair (.addr U.childBits))
    (Match.rowIndex U.window.width U.childBits)

variable [Field F] [Finite K] {Ω : Type*} {src : Source Ω m h} {nav : B m → B d → B m}
    {rows : Ω → U.rows.obj} {sel : Ω → U.selectors.obj} {s : ℕ} {c : Code ℓ}

theorem Local.advance (hnav : ∀ a i, (rows a i).1 = nav i)
    (hx : Local src nav s c (fun a i => (rows a i).2))
    (hy : Local src nav 0 (Code.std U.digits) sel) (status : Ω → (Print.Children.Header m d).obj)
    (i : B (m + U.childBits)) (l : B h) (b : (Code.advance U c).pins) :
    Visible src nav (s + 2) ((U.split i).1, l)
      (fun a => (Code.advance U c).write (((U.advance (rows a) (status a) (sel a)).1 i).2 l) b) := by
  let C := (c.wave d 1 1 U.digits).format.pair (.addr U.childBits)
  have eq (a : Ω) :
      (Code.advance U c).write (((U.advance (rows a) (status a) (sel a)).1 i).2 l) b =
      C.code (windows 1 1 (rows a) (sel a) (U.split i).1 l, (U.split i).2) b :=
    congrArg (fun p => C.code p b) (Print.Children.label_at (U.update (rows a) (status a) (sel a)) i l)
  simp_rw [eq]
  cases b with
  | inl b => exact Local.wave hnav hx hy 1 1 _ l b
  | inr b => exact .inl ⟨_, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical
variable {Ω : Type*} {e k : ℕ} (a : Design) (c : Code e)

def Code.path (k : ℕ) : (i : ℕ) → Code (a.widthAt e k i)
  | 0 => c
  | i + 1 => (path k i).wave a.d a.U (a.U + 1) k

theorem path_nav (r : (a.port e).obj) (i : ℕ) (x : Fin i → (a.selectors k).obj) (j : B a.m) :
    (a.path r i x j).1 = (r j).1 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih (Fin.init x)

variable {a c} {nav : B a.m → B a.d → B a.m} {src : Source Ω a.m a.h}
    {r : Ω → (a.port e).obj} {s : ℕ} (hnav : ∀ w j, (r w j).1 = nav j)

include hnav in
theorem Local.path (hx : Local src nav s c (fun w i => (r w i).2)) (i : ℕ)
    (x : Ω → Fin i → (a.selectors k).obj)
    (hy : ∀ j, Local src nav 0 (Code.std k) (fun w => x w j)) :
    Local src nav (s + i * (2 * a.U + 1)) (Code.path a c k i) (fun w j => (a.path (r w) i (x w) j).2) := by
  induction i with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact hx
  | succ i ih =>
    let z w := a.path (r w) i (Fin.init (x w))
    have vz (w j) : (z w j).1 = nav j := (path_nav ..).trans (hnav w j)
    have hz := ih (fun w => Fin.init (x w)) (fun j => hy j.castSucc)
    have h := Local.wave (rows:=z) vz hz (hy (Fin.last i)) a.U (a.U + 1)
    rw [show s + (i + 1) * (2 * a.U + 1) = s + i * (2 * a.U + 1) + a.U + (a.U + 1) by ring]
    exact h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical
variable {n m : ℕ}

def Code.pair (a : Code n) (b : Code m) : Code (n + m) :=
  Code.recode (a.format.pair b.format) (Match.rowIndex n m)

theorem Code.pack (a : Code n) (b : Code m) (x : B n) (y : B m) :
    (a.pair b).write ((Match.rowIndex _ _).symm (x, y)) = Sum.elim (a.write x) (b.write y) :=
  congrArg (a.format.pair b.format).code ((Match.rowIndex _ _).apply_symm_apply (x, y))

variable {F Z : Type} (S : Scheme F)
    {d e M r t q D k n u j z : ℕ} (U : Print.Printer F Z (B S.k) S.m d S.h e M r t q D k n u j z)

def Code.revised (x : Code S.ℓ) (y : Code U.labelBits) : Code (U.addressBits S) :=
  x.pair (y.pair (Code.std (U.planBits S)))

theorem revised_write (x : Code S.ℓ) (y : Code U.labelBits) (a : U.Ticket S) :
    (Code.revised S U x y).write (U.ticket S a) =
      Sum.elim (x.write a.1) (Sum.elim (y.write a.2.1)
        ((Format.addr (U.planBits S)).code (Print.indexCode (U.Outline S) a.2.2))) := by
  rcases a with ⟨b, c, f⟩
  change (x.pair (y.pair (.std _))).write ((Match.rowIndex _ _).symm
    (b, (Match.rowIndex _ _).symm (c, Print.indexCode _ f))) = _
  rw [Code.pack, Code.pack]
  rfl

variable {Ω : Type*} {V : Type} {g σ p : ℕ} (loc : V ↪ Sites S.m S.h)
    (a : Ω → V → U.Tag S g σ p)

def tagSource : Source Ω S.m S.h := fun i =>
  {f | ∃ v, loc v = i ∧ ∃ b, f = fun y => U.tagCode S g σ p (a y v) b}

theorem outline_visible {nav : B S.m → B S.d → B S.m} {R : ℕ}
    (i : Sites S.m S.h) (j : U.bluePins S) :
    Visible (tagSource S U loc a) nav R i (fun w => U.blueCode S
      (U.complete S loc (fun x => (a w x).1) i.1 i.2) j) := by
  by_cases hi : i ∈ Set.range loc
  · obtain ⟨v, rfl⟩ := hi
    refine .inr ⟨_, Reach.refl .., v, rfl, .inl j, funext fun w => ?_⟩
    rw [U.complete_here]
    rfl
  · refine .inl ⟨U.blueCode S (fun _ => Geometry.Outline.empty) j, funext fun w => ?_⟩
    rw [U.complete_vacant _ _ _ hi]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical
variable {Ω : Type*} {m h d e k : ℕ} {src : Source Ω m h} {nav : B m → B d → B m}
    {rows : Ω → (Fmt.rows m d h (.addr e)).obj} {sel : Ω → B m → B h → B k}
    (hnav : ∀ a i, (rows a i).1 = nav i)

def boot (r t : ℕ) (x : (Fmt.rows m d h (.addr e)).obj) (y : B m → B h → B k) :=
  fun i j => Design.number _ ((Boot.around r t (show (Boot.source m d h e k).obj from (x, y)) i).2 j)

include hnav in
theorem Local.boot (hx : Local src nav 0 (Code.std e) (fun a i => (rows a i).2))
    (hy : Local src nav 0 (Code.std k) sel) (r t : ℕ) :
    Local src nav 1 (Code.numbered (Boot.query d r t e k)) (fun a => boot r t (rows a) (sel a)) := by
  intro i j
  let own (a : Ω) (x : B m) := ((rows a x).2 j, tone nav r x, tone nav t x, sel a x j)
  have one (x : B m) (hs : Reach nav 1 i x) (b : (Boot.own d r t e k).pins) :
      Visible src nav 1 (i, j) (fun a => (Boot.own d r t e k).code (own a x) b) := by
    rcases b with b|b|b|b
    · exact (hx x j b).move hs
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact (hy x j b).move hs
  have he (a : Ω) : (Code.numbered (Boot.query d r t e k)).write (Copy.boot r t (rows a) (sel a) i j) =
      (Boot.query d r t e k).code (own a i, fun l => own a (nav i l)) := by
    unfold Copy.boot
    rw [Code.number]
    unfold Boot.around Boot.colored own
    simp only [hnav]
    rfl
  intro b
  simp_rw [he]
  rcases b with b|⟨l, b⟩
  · exact one _ (Reach.refl ..) b
  · exact one _ ⟨_, .inr ⟨l, rfl⟩, rfl⟩ b

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical
variable {Ω : Type*} {V : Type} {m h d l k w f : ℕ}

abbrev TicketPins (k w f : ℕ) := slots (word k) ⊕ (Fin w × slots (word k)) ⊕ slots (word f)

def ticket (x : B k × (Fin w → B k) × B f) : TicketPins k w f → Bool
  | .inl t => (Format.addr k).code x.1 t
  | .inr (.inl (i, t)) => (Format.addr k).code (x.2.1 i) t
  | .inr (.inr t) => (Format.addr f).code x.2.2 t

variable (x : Ω → (Fmt.rows m d h (.addr l)).obj) (loc : V ↪ Sites m h) (c : Ω → Journal V k w f)

def source : Source Ω m h := fun i =>
  {a | (∃ t, a = fun y => (Format.addr l).code ((x y i.1).2 i.2) t) ∨
       ∃ v, loc v = i ∧ ∃ t, a = fun y => ticket (c y v) t}

variable (nav : B m → B d → B m)

theorem initial : Local (source x loc c) nav 0 (.std l) (fun a i => (x a i).2) :=
  fun _ _ t => Visible.start (.inl ⟨t, rfl⟩)

private theorem packed {n : ℕ} (pad : B n) (s : Ω → V → B n)
    (hs : ∀ (v : V) (b : slots (word n)), ∃ t, ∀ y, (Format.addr n).code (s y v) b = ticket (c y v) t) :
    Local (source x loc c) nav 0 (.std n) (fun y => Sparse.pack loc pad (s y)) := by
  intro i j b
  by_cases hv : (i, j) ∈ Set.range loc
  · obtain ⟨v, hv⟩ := hv
    obtain ⟨t, ht⟩ := hs v b
    refine Visible.start (.inr ⟨v, hv, t, funext fun y => ?_⟩)
    dsimp only [Sparse.pack]
    rw [← hv, loc.injective.extend_apply]
    exact ht y
  · exact .inl ⟨(Format.addr n).code pad b, funext fun y =>
      congrArg (fun z => (Format.addr n).code z b) (Sparse.pack_supported loc pad (s y) (i, j) hv)⟩

theorem opening : Local (source x loc c) nav 0 (.std k) (fun y => (c y).opening loc) :=
  packed x loc c nav 0 _ (fun _ b => ⟨.inl b, fun _ => rfl⟩)

theorem moves (j : Fin w) : Local (source x loc c) nav 0 (.std k) (fun y => (c y).moves loc j) :=
  packed x loc c nav 0 _ (fun _ b => ⟨.inr (.inl (j, b)), fun _ => rfl⟩)

theorem close (pad : B f) : Local (source x loc c) nav 0 (.std f) (fun y => (c y).close loc pad) :=
  packed x loc c nav pad _ (fun _ b => ⟨.inr (.inr b), fun _ => rfl⟩)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical
open Rounds Rounds.Input

variable {F : Type} (S : Scheme F) (g ℓ D b d p l k : ℕ)

abbrev Code.lastPage : Code (endWidth S g ℓ D b d p l k) :=
  Code.path (design S g ℓ D b d p l) (Code.numbered (panelQuery S g ℓ D b d p l k)) k ((design S g ℓ D b d p l)).waves

def radius (a : Design) := (a.waves + 1) * (2 * a.U + 4)

variable {g ℓ D b d p l k} {T f : ℕ} {V : Type} {Ω : Type*}
    (sc : SphereScale.Scales g ℓ D T (p ^ l) b d) (x : Ω → S.format.obj)
    (loc : V ↪ Sites S.m S.h) (c : Ω → Journal V k (Input.design S g ℓ D b d p l).waves f)
    {nav : B S.m → B S.d → B S.m} (hnav : ∀ w i, (x w i).1 = nav i)

include hnav in
theorem lastPage_nav (w : Ω) (i : B S.m) :
    (Input.lastPage S sc (x w) loc (c w) i).1 = nav i :=
  (path_nav (design S g ℓ D b d p l) ..).trans (hnav w i)

include hnav in
theorem local_page :
    Local (source x loc c) nav (1 + ((design S g ℓ D b d p l)).waves * (2 * ((design S g ℓ D b d p l)).U + 1)) (Code.lastPage S g ℓ D b d p l k)
      (fun w i => (Input.lastPage S sc (x w) loc (c w) i).2) := by
  let start w := panelTape S sc (x w) ((c w).opening loc)
  have first : Local (source x loc c) nav 1 (Code.numbered (panelQuery S g ℓ D b d p l k)) (fun w i => (start w i).2) :=
    Local.boot hnav (initial x loc c nav) (opening x loc c nav) _ _
  exact Local.path (a:=(design S g ℓ D b d p l)) (r:=start) hnav first ((design S g ℓ D b d p l)).waves
    (fun w => Scenario.before ((c w).moves loc) le_rfl) (fun i => moves x loc c nav i)

variable [Field F] {r t n u a : ℕ} (U : LocalPrinter S g ℓ D b d p l k r t n u a)
    (C : Ω → Journal V k (Input.design S g ℓ D b d p l).waves U.digits)

abbrev Code.final := Code.advance U (Code.lastPage S g ℓ D b d p l k)

include hnav in
theorem local_advance (status : Ω → (Print.Children.Header S.m S.d).obj) (pad : B U.digits)
    (i : B (S.m + U.childBits)) (z : B S.h) (j : (Code.final S U).pins) :
    Visible (source x loc C) nav (radius (design S g ℓ D b d p l)) ((U.split i).1, z)
      (fun w => (Code.final S U).write
        (((U.advance (Input.lastPage S sc (x w) loc (C w)) (status w) ((C w).close loc pad)).1 i).2 z) j) := by
  have hw := Local.advance U (lastPage_nav S sc x loc C hnav) (local_page S sc x loc C hnav)
    (close x loc C nav pad) status i z j
  refine hw.mono ?_
  unfold radius
  rw [add_mul, one_mul, mul_add, mul_add, mul_one]
  omega

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical

variable {V : Type} {Ω : Type*} {m h d w e r : ℕ}
    {src : Source Ω m h} {nav : B m → B d → B m}
    (loc : V ↪ Sites m h) (C : Code e) (f : Ω → B (m + w) → B h → B e)

abbrev Request (V : Type) (w : ℕ) (C : Code e) := V × B w × C.pins

def destination (i : Request V w C) := loc i.1

def requested (i : Request V w C) (a : Ω) :=
  C.write (f a ((Match.rowIndex m w).symm ((loc i.1).1, i.2.1)) (loc i.1).2) i.2.2

abbrev Delivery (src : Source Ω m h) (nav : B m → B d → B m) (r : ℕ) :=
  Plan src nav r (destination loc C) (requested loc C f)

def deliver (sym : Reciprocal nav)
    (vis : ∀ i j t, Visible src nav r ((Match.rowIndex m w i).1, j) (fun a => C.write (f a i j) t)) :
    Delivery loc C f src nav r := by
  apply plan sym
  rintro ⟨i, j, t⟩
  have h := vis ((Match.rowIndex m w).symm ((loc i).1, j)) (loc i).2 t
  rw [Equiv.apply_symm_apply] at h
  exact h

variable {loc C f} [Fintype V]

theorem Delivery.bounds (p : Delivery loc C f src nav r) :
    Fintype.card p.Event = (r + 1) * (Fintype.card V * (2 ^ w * e)) ∧
    Fintype.card {t : p.Event // p.Sends t} ≤ r * (Fintype.card V * (2 ^ w * e)) ∧
    ∀ x, Fintype.card {t : p.Event // p.site t = x} ≤ (r + 1) * 2 ^ ((d + 1) * r) * (2 ^ w * e) := by
  have sz : Fintype.card (B w × C.pins) = 2 ^ w * e := by
    rw [Fintype.card_prod, Fintype.card_fin, C.width]
  have card : Fintype.card (Request V w C) = Fintype.card V * (2 ^ w * e) := by
    change Fintype.card (V × B w × C.pins) = _
    rw [Fintype.card_prod, sz]
  have inj : Function.Injective (fun i : Request V w C => (destination loc C i, i.2)) :=
    fun _ _ h => Prod.ext (loc.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  refine ⟨by rw [p.copies, card], by simpa only [card] using p.transmissions, fun x => ?_⟩
  simpa only [sz] using p.congestion Prod.snd inj x

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical

variable {m d h r : ℕ} {V : Type} (host : V ↪ B m) (adj : V → Finset V)
  (nav : B m → B d → B m)

def Suitable := ∀ v j, ∃ w ∈ insert v (adj v), host w = nav (host v) j

variable {nav}

private theorem reaches_host (ok : Suitable host adj nav) {v : V} {z : B m}
    (hx : Reach nav r (host v) z) : z ∈ Set.range host := by
  induction r generalizing v with
  | zero => exact ⟨v, hx⟩
  | succ r ih =>
    obtain ⟨y, h, hy⟩ := hx
    rcases h with rfl|⟨j, rfl⟩
    · exact ih hy
    · obtain ⟨w, _, hw⟩ := ok v j
      rw [← hw] at hy
      exact ih hy

variable {Ω I : Type*} {src : Source Ω m h} {dest : I → Sites m h} {value : I → Ω → Bool}

def Plan.On (p : Plan src nav r dest value) : Prop :=
  ∃ v : I → Fin (r + 1) → V,
    (∀ i t, host (v i t) = p.station i t) ∧
    ∀ i (t : Fin r), v i t.succ ∈ insert (v i t.castSucc) (adj (v i t.castSucc))

theorem Plan.on_host (p : Plan src nav r dest value) (hr : Reciprocal nav) (hs : Suitable host adj nav)
    (he : ∀ i, (dest i).1 ∈ Set.range host) : p.On host adj := by
  have occurs (i : I) (t : Fin (r + 1)) : ∃ v, host v = p.station i t := by
    obtain ⟨x, hx⟩ := he i
    have h := (p.reaches i t).symm hr
    rw [← hx] at h
    exact reaches_host host adj hs h
  choose f hf using occurs
  refine ⟨f, hf, fun i t => ?_⟩
  have h₁ : host (f i t.succ) = p.station i (t.val + 1) := hf _ _
  have h₂ : host (f i t.castSucc) = p.station i t := hf _ _
  have step := p.step i t.val t.isLt
  rw [← h₁, ← h₂] at step
  rcases step with h|⟨j, hj⟩
  · exact Finset.mem_insert.mpr (.inl (host.injective h))
  · obtain ⟨w, hw, he⟩ := hs _ j
    exact host.injective (he.trans hj) ▸ hw

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
open Assembly Coloring Sphere SphereScale Surface Surface.Local
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}

variable {h : P.ReadyPanel A hK hF mobility k U status pres} {sc : Scales g ℓ D T (p ^ l) b d}

variable (h sc)

def NoExtras (A : P.HostChart S z) (status : (Print.Children.Header S.m S.d).obj) : Prop :=
  ∀ v j, A.graph (A.host v) j ≠ A.host v → (status (A.host v)).2 j = true

include h in
theorem nav_suitable (hx : NoExtras A status) : Copy.Suitable A.host P.adj A.graph := by
  intro v j
  obtain ⟨w, hw⟩ := h.parents.closed v j
  refine ⟨w, ?_, hw⟩
  by_cases he : v = w
  · exact Finset.mem_insert.mpr (.inl he.symm)
  exact Finset.mem_insert_of_mem ((h.parents.edge v w he).mpr
    ⟨j, hw.symm, hx v j (fun eq => he (A.host.injective (hw.trans eq)).symm)⟩)

include h in
theorem deliveries (hx : NoExtras A status) {Ω : Type*} {e a R : ℕ}
    {src : Copy.Source Ω S.m S.h} {C : Copy.Code e} {f : Ω → B (S.m + a) → B S.h → B e}
    (p : Copy.Delivery A.coord C f src A.graph R) : p.On A.host P.adj :=
  p.on_host A.host P.adj A.sym (h.nav_suitable hx) (fun i => ⟨i.1.val.1, rfl⟩)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
open Coloring Assembly Assembly.Neighborhood Surface.Local
open scoped Classical
open Rounds Rounds.Input
variable {F V : Type} [Field F] {Ω : Type*} (S : Scheme F)
    {g ℓ D b d p l k r t n u f T : ℕ} (U : LocalPrinter S g ℓ D b d p l k r t n u f)
    (sc : SphereScale.Scales g ℓ D T (p ^ l) b d) (x : Ω → S.format.obj)
    (loc : V ↪ Sites S.m S.h) (c : Ω → Journal V k (Input.design S g ℓ D b d p l).waves U.digits)
    (status : Ω → (Print.Children.Header S.m S.d).obj) (pad : B U.digits)
    {nav : B S.m → B S.d → B S.m} (hnav : ∀ w i, (x w i).1 = nav i) (sym : Reciprocal nav)

def printed (a : Ω) := U.advance (Input.lastPage S sc (x a) loc (c a)) (status a) ((c a).close loc pad)

def rawDelivery : Delivery loc (Code.final S U)
    (fun a i => (((printed S U sc x loc c status pad) a).1 i).2) (source x loc c) nav (radius (design S g ℓ D b d p l)) :=
  deliver _ _ _ sym (local_advance S sc x loc hnav U c status pad)

variable {g' σ w : ℕ} (tag : Ω → V → U.Tag S g' σ w)

def sources : Source Ω S.m S.h := fun i => source x loc c i ∪ tagSource S U loc tag i

abbrev Code.overlay := Code.revised S U (.std S.ℓ) (Code.final S U)

def revised (a : Ω) := U.overlay S (x a) ((printed S U sc x loc c status pad) a) (U.complete S loc fun v => (tag a v).1)

include hnav in
theorem local_overlay (i : B (S.m + U.childBits)) (j : B S.h) (z : (Code.overlay S U).pins) :
    Visible (sources S U x loc c tag) nav (radius (design S g ℓ D b d p l)) ((U.split i).1, j) (fun a => (Code.overlay S U).write ((((revised S U sc x loc c status pad tag) a).1 i).2 j) z) := by
  have hx (a : Ω) : (Code.overlay S U).write ((((revised S U sc x loc c status pad tag) a).1 i).2 j) z =
      Sum.elim ((Code.std S.ℓ).write ((x a (U.split i).1).2 j))
        (Sum.elim ((Code.final S U).write ((((printed S U sc x loc c status pad) a).1 i).2 j)) (fun b =>
          U.blueCode S (U.complete S loc (fun v => (tag a v).1) (U.split i).1 j) ((U.split i).2, b))) z :=
    congrFun (revised_write S U (.std _) (Code.final S U) _) z
  simp_rw [hx]
  rcases z with z|z|z
  · exact ((initial x loc c nav _ _ z).mono (Nat.zero_le _)).weaken (fun _ => Set.subset_union_left)
  · exact (local_advance S sc x loc hnav U c status pad i j z).weaken (fun _ => Set.subset_union_left)
  · exact (outline_visible S U loc tag ((U.split i).1, j) ((U.split i).2, z)).weaken
      (fun _ => Set.subset_union_right)

def overlayDelivery : Delivery loc (Code.overlay S U)
    (fun a i => (((revised S U sc x loc c status pad tag) a).1 i).2) (sources S U x loc c tag) nav (radius (design S g ℓ D b d p l)) :=
  deliver _ _ _ sym (local_overlay S U sc x loc c status pad hnav tag)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Copy
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
open Coloring Geometry Rounds
open scoped Classical

variable {F N A : Type} [Field F] [Fintype F] {x y : Wire} {a : Design} [ExpChar F a.p]
  {w : Scenario F N A a x y} {hF : a.M * (2 * a.D + 1) < Fintype.card F}
  {e k g ℓ D : ℕ} {menu : a.Menu F N A e} {start : w.Code 0 menu}
  {c : w.History k a.waves} {q : w.AtCode hF menu k a.waves le_rfl}

theorem Certified.check (hc : w.Certified hF menu k start a.waves c q.frame)
    (written : q.tape = a.path start.tape a.waves (w.tapes c))
    (hu : 0 < a.chart * a.H) {E M : w.V → ℕ}
    (initial : ∀ v, clip a.waves (a.chart * a.H) (start.frame.stage.energyCre a.chart a.H a.g v) ≤ E v ∧
      start.frame.stage.timeCre a.chart a.H a.U v ≤ M v)
    (bound : ∀ (i : ℕ) (u : w.At i) (v : w.V),
      clip a.waves (a.chart * a.H) (u.stage.energyCre a.chart a.H a.g v) ≤ Input.energyLimit g D a.waves ∧
      u.stage.timeCre a.chart a.H a.U v ≤ Input.timeLimit g ℓ D) :
    let z := fun v : w.V => a.credits hF menu k g ℓ D ((q.tape (w.atlas.coord v).1).2 (w.atlas.coord v).2)
    Credits.Check w.loc z E M ∧ ∀ v,
      (z v).power (Fin.last a.waves) = clip a.waves (a.chart * a.H) (q.frame.stage.energyCre a.chart a.H a.g v) ∧
      (z v).time (Fin.last a.waves) = q.frame.stage.timeCre a.chart a.H a.U v := by
  let row (v : w.V) := a.historyRow hF menu k a.waves le_rfl ((q.tape (w.atlas.coord v).1).2 (w.atlas.coord v).2)
  let f v i := Metadata.energyCre (row v i) a.chart a.H a.g
  let t v i := Metadata.timeCre (row v i) a.chart a.H a.U
  have read (i : Fin (a.waves + 1)) (u : w.AtCode hF menu k i.val (Nat.le_of_lt_succ i.isLt))
      (ht : u.tape = a.path start.tape i.val (w.tapes (before c (Nat.le_of_lt_succ i.isLt)))) :
      (fun v => f v i) = u.frame.stage.energyCre a.chart a.H a.g ∧
      (fun v => t v i) = u.frame.stage.timeCre a.chart a.H a.U := by
    have eq (v : w.V) : row v i = (w.stored u.frame (w.atlas.coord v)).2 := by
      unfold row
      rw [written, Design.historyRow_path, ← u.read, ht]
      rfl
    exact ⟨funext fun v => by simp only [f, eq, w.stored_energyCre],
      funext fun v => by simp only [t, eq, w.stored_timeCre]⟩
  have first := read 0 start rfl
  have last := read (Fin.last a.waves) q written
  have step (j : Fin a.waves) :
      Geometry.Balanced (w.loc j) 0 (fun v => f v j.castSucc) (fun v => f v j.succ) ∧
      Geometry.Balanced (w.loc j) 0 (fun v => t v j.castSucc) (fun v => t v j.succ) := by
    obtain ⟨u, u', hp, hq, hb⟩ := hc j j.isLt
    obtain ⟨h₁, h₂⟩ := read j.castSucc u hp
    obtain ⟨h₃, h₄⟩ := read j.succ u' hq
    rw [h₁, h₂, h₃, h₄]
    exact ⟨hb.energy, hb.time⟩
  have lim (v : w.V) (i : Fin (a.waves + 1)) :
      clip a.waves (a.chart * a.H) (f v i) ≤ Input.energyLimit g D a.waves ∧ t v i ≤ Input.timeLimit g ℓ D := by
    induction i using Fin.lastCases with
    | last =>
      rw [congrFun last.1 v, congrFun last.2 v]
      exact bound _ q.frame v
    | cast j =>
      obtain ⟨u, _, hp, _⟩ := hc j j.isLt
      obtain ⟨h₁, h₂⟩ := read j.castSucc u hp
      rw [congrFun h₁ v, congrFun h₂ v]
      exact bound _ u.frame v
  refine ⟨Credits.check_issue (a := f) (b := t) _ hu ?_ (fun j => (step j).1) (fun j => (step j).2) lim, fun v => ?_⟩
  · intro v
    rw [congrFun first.1 v, congrFun first.2 v]
    exact initial v
  · obtain ⟨hl, ht⟩ := lim v (Fin.last a.waves)
    exact ⟨(Credits.issue_power _ _ _ _ hl).trans (congrArg _ (congrFun last.1 v)),
      (Credits.issue_time _ _ _ _ ht).trans (congrFun last.2 v)⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
open Finset
open scoped Classical
variable {F T V E X : Type} {r t : ℕ} [Fintype V] (s : Stage F r t T V E X)

theorem collectors_timeCre (P H U : ℕ) (v : V) :
    U * Fintype.card {i : Fin (s.scene.cell v).stations.length //
      (Sphere.Layout.item s.scene.cell ⟨v, i⟩).label.role = .collector} ≤ s.timeCre P H U v := by
  have eq (r : Role) : (if r = .collector then 1 else 0) = r.collected 1 := by
    cases r <;> simp [Role.collected]
  refine le_trans (Nat.mul_le_mul_left U (le_of_eq ?_))
    ((Nat.le_add_right (U * s.tally P collectorUnit v) _).trans (Nat.le_add_right ..))
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter]
  let l := (s.scene.cell v).stations
  let f := fun a : s.St => a.label.role.collected 1
  trans ∑ i : Fin l.length, f (l.get i)
  · exact sum_congr rfl fun i _ => eq _
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = (l.map f).sum
  rw [← List.map_ofFn, List.ofFn_get]

theorem collected_energyCre (P H g : ℕ) (v : V) :
    s.tally P Role.collected v ≤ s.energyCre P H g v := Nat.le_add_left ..

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local Geometry
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
  {x y : Wire} {g ℓ D T b d p l : ℕ} [ExpChar F p] {W : ℝ}

section
variable (S : Scheme F)

abbrev credits (hK : Ready K ℓ D g (p ^ l) b d)
    (hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F)
    (mobility : B S.ℓ → B S.k → Bool) (k : ℕ)
    (raw : B (((design S g ℓ D b d p l)).widthAt (panelQuery S g ℓ D b d p l k).width k ((design S g ℓ D b d p l)).waves)) :=
  ((design S g ℓ D b d p l)).credits hF (localMenu S hK mobility k) k g ℓ D raw
end

variable {S : Scheme F} (P : Input F x y S.h D T (d * b) g W) {z : S.format.obj}
  (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)

omit [Fintype F] [ExpChar F p] in
theorem loc_eq (s t : P.Occupied → Shape (probes ℓ D) b d) :
    (P.localWorld A sc hK s).loc = (P.localWorld A sc hK t).loc := rfl

variable {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
  {mobility : B S.ℓ → B S.k → Bool} {k : ℕ} {pres : S.Presentation z P.diagram}
  {placed : P.Placed pres A.coord (fun i => (A.tone (2 * D ^ 5 + 2) i).val)
    (fun v => mobility ((z v.1).2 v.2.1) v.2.2)}
  {ranks : P.LocalRanks} {init : initialChoices ℓ D b d ≤ 2 ^ k}

theorem check_motion (s : P.Occupied → Shape (probes ℓ D) b d)
    (motion : (P.localWorld A sc hK s).CompleteRun hF (localMenu S hK mobility k) k
      (P.localCode A sc hK s placed ranks init)) (i : motion.I)
    {E M : P.Occupied → ℕ}
    (initial : ∀ v, clip ((design S g ℓ D b d p l)).waves (p ^ l * (SphereScale.energy ℓ D (d * b))) ((P.plant (P.kit sc hK) s).energyCre (p ^ l) (SphereScale.energy ℓ D (d * b)) (2 * g) v) ≤ E v ∧
      (P.plant (P.kit sc hK) s).timeCre (p ^ l) (SphereScale.energy ℓ D (d * b)) (D ^ 5) v ≤ M v) :
    let q := motion.code i
    let vtx := fun v => credits S hK hF mobility k ((q.tape (A.coord v).1).2 (A.coord v).2)
    Credits.Check (P.localWorld A sc hK s).loc vtx E M ∧ ∀ v,
      (vtx v).power (Fin.last ((design S g ℓ D b d p l)).waves) = clip ((design S g ℓ D b d p l)).waves (p ^ l * (SphereScale.energy ℓ D (d * b))) (q.frame.stage.energyCre (p ^ l) (SphereScale.energy ℓ D (d * b)) (2 * g) v) ∧
      (vtx v).time (Fin.last ((design S g ℓ D b d p l)).waves) = q.frame.stage.timeCre (p ^ l) (SphereScale.energy ℓ D (d * b)) (D ^ 5) v :=
  Scenario.Certified.check (motion.good i) (motion.written i)
    (Nat.mul_pos sc.pos sc.Hpos) initial fun _ a v =>
      P.credit_limits (P.kit sc hK) s sc a.reach a.valid ((design S g ℓ D b d p l)).waves v

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
open Assembly Coloring Sphere SphereScale Surface Surface.Local Geometry
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}

abbrev Book (_h : (P.ReadyPanel A hK hF mobility k U status pres)) := Journal P.Occupied k ((design S g ℓ D b d p l)).waves U.digits
abbrev Guess (_h : (P.ReadyPanel A hK hF mobility k U status pres)) := U.Tag S g ℓ ((design S g ℓ D b d p l)).waves
def zeroShape (_h : (P.ReadyPanel A hK hF mobility k U status pres)) : P.InitialShapes ℓ := fun _ => (fun _ => 0, fun _ => 0)

variable (h : P.ReadyPanel A hK hF mobility k U status pres) (sc : Scales g ℓ D T (p ^ l) b d)

abbrev printing (c : h.Book) := U.advance (lastPage S sc z A.coord c) status (c.close A.coord U.pad)

abbrev partition := (P.localWorld A sc hK h.zeroShape).loc

def admissible (c : h.Book) (a : P.Occupied → h.Guess) :=
  U.passes S A.coord (h.partition sc) (P.initialEnergyTokens ℓ (p ^ l) ((design S g ℓ D b d p l)).waves) P.initialTimeTokens
    (T / u) z (h.printing sc c) a

abbrev Paths := Candidate (h.admissible sc)

def actual (c : h.Book) (v : P.Occupied) : h.Guess :=
  let i := A.coord v
  (U.canonical S z (h.printing sc c) i.1 i.2,
    Input.credits S hK hF mobility k (((lastPage S sc z A.coord c) i.1).2 i.2))

abbrev geometry (c : h.Paths sc) := U.complete S A.coord (fun i => (c.2.val i).1)
abbrev data (c : h.Paths sc) := U.overlay S z (h.printing sc c.1) (h.geometry sc c)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
open Assembly Coloring Sphere SphereScale Surface Surface.Local Geometry
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}

variable {h : P.ReadyPanel A hK hF mobility k U status pres} {sc : Scales g ℓ D T (p ^ l) b d}
variable (E : Expansion sc h) (i : E.I)

def creditAt (v : P.Occupied) :=
  Input.credits S hK hF mobility k (((((E.motion i.1).code i.2.1).tape (A.coord v).1).2 (A.coord v).2))

abbrev CertifiedTerm := U.Checked pres ℓ A.coord (creditAt E i) (E.record i) (E.term i) (E.shows i)

theorem actual_eq : h.actual sc (E.select.write i) = fun v =>
    (U.canonical S z (E.record i) (A.coord v).1 (A.coord v).2, creditAt E i v) := by
  funext v
  unfold actual printing
  rw [←E.record_eq, E.written]
  rfl

theorem accepted (M : CertifiedTerm E i) :
    h.admissible sc (E.select.write i) (h.actual sc (E.select.write i)) := by
  have eq := U.complete_of_vacant S A.coord (U.canonical S z (E.record i)) M.away
  let init := P.initialEnergyTokens ℓ (p ^ l) ((design S g ℓ D b d p l)).waves
  have hl := (P.check_motion A sc hK i.1 (E.motion i.1) i.2.1 (E := init) (M := P.initialTimeTokens)
    (fun v => ⟨P.initial_energy_fits (P.kit sc hK) i.1 _ v, P.initial_time_fits (P.kit sc hK) i.1 sc v⟩)).1
  rw [P.loc_eq A sc hK i.1 h.zeroShape] at hl
  unfold admissible printing
  rw [← E.record_eq, actual_eq E i]
  refine ⟨?_, hl, M.quota⟩
  change U.Valid S z (E.record i) (U.complete S A.coord (fun v =>
    U.canonical S z (E.record i) (A.coord v).1 (A.coord v).2))
  rw [eq]
  exact M.valid

variable (h sc)

def weight (c : h.Book) (v : P.Occupied) := journalWeight S z sc hK hF mobility U A.coord c (A.coord v)

def factor (c : h.Paths sc) := Geometry.factor (h.actual sc) (h.admissible sc) (h.weight sc) c

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
open Assembly Coloring Sphere SphereScale Surface Surface.Local Geometry
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}

variable {h : P.ReadyPanel A hK hF mobility k U status pres} {sc : Scales g ℓ D T (p ^ l) b d}

variable (h sc)

theorem sameGraph (c : h.Book) (i : B S.m) : (lastPage S sc z A.coord c i).1 = A.graph i :=
  Copy.path_nav (design S g ℓ D b d p l) (panelTape S sc z (c.opening A.coord)) _ _ i

include sc in
theorem ports_fit : g ≤ D ^ Layout.Sharing.allocation g ℓ := by
  have hpos : 0 < Layout.Sharing.allocation g ℓ := by unfold Layout.Sharing.allocation; omega
  exact ((Nat.le_mul_of_pos_left g (by decide)).trans sc.degree).trans (Nat.le_self_pow hpos.ne' _)

abbrev hostGraph (c : h.Book) :=
  U.graph h.parents (h.sameGraph sc c) (ports_fit sc) (c.close A.coord U.pad)

def board (c : h.Paths sc) : Geometry.Board (U.revised S) (h.data sc c) x y u :=
  U.admitted S z (h.printing sc c.1) (h.geometry sc c) c.2.property.1 (h.hostGraph sc c.1) pres h.directed

abbrev term (c : h.Paths sc) := (h.board sc c).term
abbrev shows (c : h.Paths sc) := (h.board sc c).shows

theorem retains (c : h.Paths sc) : Payload.Retains pres (h.shows sc c).pres U.split U.outer :=
  U.admitted_retains S z (h.printing sc c.1) (h.geometry sc c) c.2.property.1 (h.hostGraph sc c.1) pres h.directed

theorem destination (c : h.Paths sc) (i : slots x ⊕ slots y) :
    ((h.shows sc c).pres.boundary i).val.1.1 =
      U.destination S (h.geometry sc c) (pres.boundary i).val.1.1 :=
  U.admitted_address S z (h.printing sc c.1) (h.geometry sc c) c.2.property.1 (h.hostGraph sc c.1) pres h.directed i

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
open Assembly Coloring Rounds
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Sharing Trie)
open scoped Classical
variable {F K : Type} [Field F] [Finite K] {S : Scheme F}
  {d ℓ M r t q D k n u j z T R g : ℕ} {x y : Wire} {W : ℝ} {P : Input F x y S.h D T R g W}
  (U : Printer F K (B S.k) S.m d S.h ℓ M r t q D k n u j z)
  {old : P.V ↪ B S.m} {data : U.rows.obj} {status : (Children.Header S.m d).obj}
  {nav : B S.m → B d → B S.m} (A : Children.Shows P.adj old (nav, status))
  (hdata : ∀ i, (data i).1 = nav i) (hg : g ≤ D ^ k) (c : U.selectors.obj)

theorem graph_neighbors {v w : Host P.V M D k n}
    (hw : w ∈ (U.graph A hdata hg c).adj v) : (root w).1 ∈ insert (root v).1 (P.adj (root v).1) :=
  (Finset.mem_product.mp (Children.adj_near (U.graphTree A hg) (fun _ => Finset.mem_product.mpr
    ⟨Finset.mem_insert_self .., Finset.mem_univ _⟩) hw)).1

private theorem dest_parent (mat : U.Matrix S) (v : S.Vtx) :
    ((U.split (U.destination S mat v).1).1, (U.destination S mat v).2.1) = (v.1, v.2.1) := by
  simp only [destination, centerAt, Equiv.apply_symm_apply]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Printer
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
open Assembly Coloring Sphere SphereScale Surface Surface.Local Geometry
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}

variable {h : P.ReadyPanel A hK hF mobility k U status pres} {sc : Scales g ℓ D T (p ^ l) b d}

variable (h sc)

def parent (c : h.Paths sc) (v : (h.term sc c).V) : P.V := (Print.root (show (Print.Host P.V (chunks ℓ D) D (Layout.Sharing.allocation g ℓ) n) from v)).1

theorem parent_mem (c : h.Paths sc) {v w : (h.term sc c).V} (hw : w ∈ (h.term sc c).frame.N v) :
    h.parent sc c w ∈ insert (h.parent sc c v) (P.adj (h.parent sc c v)) :=
  U.graph_neighbors h.parents (h.sameGraph sc c.1) (ports_fit sc) (c.1.close A.coord U.pad) hw

theorem common (c : h.Paths sc) : (h.term sc c).V = (Print.Host P.V (chunks ℓ D) D (Layout.Sharing.allocation g ℓ) n) ∧
    (h.term sc c).frame.N = (U.graphTree h.parents (ports_fit sc)).adj ∧
    (h.term sc c).frame.frozen = (U.graphTree h.parents (ports_fit sc)).fixed :=
  ⟨rfl, rfl, rfl⟩

include h sc in
theorem per_parent : Fintype.card (Print.Children.Part (chunks ℓ D) D (Layout.Sharing.allocation g ℓ) n) ≤ D ^ (terminalExponent g ℓ) := by
  have he := Fintype.card_congr (Print.Children.parts P.V (chunks ℓ D) D (Layout.Sharing.allocation g ℓ) n)
  rw [Fintype.card_prod] at he
  have hk := U.graph_cells h.parents (ports_fit sc) (σ:=ℓ) rfl
  rw [he, mul_comm (Fintype.card P.V)] at hk
  exact Nat.le_of_mul_le_mul_right hk (Fintype.card_pos_iff.mpr h.populated)

set_option maxHeartbeats 400000 in
theorem parent_ext (c : h.Paths sc) (i : slots x ⊕ slots y) :
    let v := (h.term sc c).frame.place (Packing.portEnd (h.term sc c).diagram i)
    (h.parent sc c v.1, v.2) = P.place (Packing.portEnd P.diagram i) := by
  intro v
  let v₀ := Packing.portEnd P.diagram i
  have h₁ := (congrArg (fun w : U.Actors S => ((U.split w.1).1, w.2.1))
    (h.destination sc c i)).trans (U.dest_parent (h.geometry sc c) _)
  rw [Payload.owner, Payload.owner, (h.shows sc c).vertex] at h₁
  have hs := congrArg Prod.fst (Print.Children.host_split A.host U.slot v.1)
  have he' : (A.host (h.parent sc c v.1), cellIndex S.h v.2) =
      ((pres.vertex v₀).1, (pres.vertex v₀).2.1) :=
    (congrArg (fun i => (i, cellIndex S.h v.2)) hs.symm).trans h₁
  have h₀ := h.placed.location (Packing.portEnd P.diagram i)
  rw [h.location] at h₀
  have eq := he'.trans h₀
  exact Prod.ext (A.host.injective (Prod.mk.inj eq).1) ((cellIndex S.h).injective (Prod.mk.inj eq).2)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
open Assembly Coloring Sphere SphereScale Surface Surface.Local Geometry
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}

variable {h : P.ReadyPanel A hK hF mobility k U status pres} {sc : Scales g ℓ D T (p ^ l) b d}
variable (h sc)

set_option maxHeartbeats 400000 in
theorem concentrated (c : h.Paths sc) :
    Concentrated P (h.term sc c) (Geometry.overhead g (terminalExponent g ℓ)) n ℓ := by
  have he := P.initial_energy_total sc ((design S g ℓ D b d p l)).waves
  have ht := P.initial_time_total (P.kit sc hK) h.zeroShape sc
  rw [Nat.cast_sum] at he ht
  exact U.approved_term (P := P) h.parents (h.sameGraph sc c.1) (ports_fit sc) (c.1.close A.coord U.pad)
    pres h.directed c.2.val c.2.property rfl he ht

theorem trivalent (c : h.Paths sc) (i : (h.term sc c).V) : ((h.term sc c).frame.C i).card ≤ 3 :=
  U.graph_coreDegree h.parents (h.sameGraph sc c.1) (ports_fit sc) (c.1.close A.coord U.pad) i

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
open Assembly Coloring Sphere SphereScale Surface Surface.Local Geometry
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}

variable (h : P.ReadyPanel A hK hF mobility k U status pres)

theorem admissible_eq (sc : Scales g ℓ D T (p ^ l) b d) (c c' : h.Book)
    (a : P.Occupied → h.Guess) : h.admissible sc c a ↔ h.admissible sc c' a := by
  have nav (t : h.Book) (i : B S.m) : (lastPage S sc z A.coord t i).1 = (z i).1 :=
    Copy.path_nav (design S g ℓ D b d p l) ..
  exact U.passes_advance S A.coord _ _ _ _ z a status _ _ (fun i => (nav c i).trans (nav c' i).symm)

include h in
theorem vacantHeld : Print.Printer.vacantHeld S A.coord z := by
  intro i b hb l
  have no := mt (h.placed.live_iff (i, b)).mp hb
  have : IsEmpty ((S.decode ((z i).2 b)).Pin l) := ⟨fun j => no ⟨l, ⟨j⟩⟩⟩
  simp [Print.Printer.held, Scheme.extWidth]

theorem query_near (sc : Scales g ℓ D T (p ^ l) b d) (c : h.Book) (v u' : P.Occupied)
    (i : U.Queries S (P.localWorld A sc hK h.zeroShape) v)
    (hi : U.query S (P.localWorld A sc hK h.zeroShape) A.coord (h.printing sc c) v i = some u') :
    (A.coord v).2 = (A.coord u').2 ∧
      Neighborhood.Reach A.graph (((design S g ℓ D b d p l)).U + 1) (A.coord v).1 (A.coord u').1 := by
  rcases i with _ | i | i
  · have he : v = u' := Option.some.inj hi
    subst u'
    exact ⟨rfl, .refl ..⟩
  · let y := U.targetCell S A.coord (h.printing sc c) v i
    change Function.extend A.coord some (fun _ => none) y = some u' at hi
    have he : A.coord u' = y := by
      by_cases hv : y ∈ Set.range A.coord
      · obtain ⟨j, hj⟩ := hv
        rw [← hj, A.coord.injective.extend_apply] at hi
        exact (Option.some.inj hi) ▸ hj
      · rw [Function.extend_apply' _ _ _ hv] at hi
        cases hi
    rw [he]
    refine ⟨rfl, ?_⟩
    have nav : (fun j => (lastPage S sc z A.coord c j).1) = A.graph :=
      funext fun _ => Copy.path_nav (design S g ℓ D b d p l) ..
    have hn := U.nav_reach S (lastPage S sc z A.coord c) status (c.close A.coord U.pad)
      (U.split.symm ((A.coord v).1, i.1)) i.2
    rw [Equiv.apply_symm_apply, nav] at hn
    exact (Neighborhood.Reach.refl A.graph ((design S g ℓ D b d p l)).U (A.coord v).1).join hn
  · have he : i.val = u' := Option.some.inj hi
    subst u'
    exact (Finset.mem_filter.mp i.property).2

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
open Assembly Coloring Sphere SphereScale Surface Surface.Local Geometry
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}

variable (h : P.ReadyPanel A hK hF mobility k U status pres)
  (sc : Scales g ℓ D T (p ^ l) b d)

abbrev checkPins (v : P.Occupied) := U.checkPins S (P.localWorld A sc hK h.zeroShape) g ℓ v

abbrev checkInputs (c : h.Book) (a : P.Occupied → h.Guess) (v : P.Occupied) :
    h.checkPins sc v → Bool :=
  U.checkInputs S (P.localWorld A sc hK h.zeroShape) A.coord (h.printing sc c) (P.initialEnergyTokens ℓ (p ^ l) ((design S g ℓ D b d p l)).waves)
    P.initialTimeTokens z a v

theorem admissible_binary (c₀ : h.Book) :
    let b' := U.checkWidth S g ℓ (design S g ℓ D b d p l)
    ∃ test : ∀ v, BitFormula (h.checkPins sc v),
      (∀ v, (test v).cost ≤ (3 * b' + 2) * 2 ^ b' + 1) ∧
      ∀ (c : h.Book) (a : P.Occupied → h.Guess),
        h.admissible sc c a ↔ ∀ v, (test v).eval (h.checkInputs sc c₀ a v) = true := by
  obtain ⟨test, small, works⟩ :=
    U.passes_binary S (P.localWorld A sc hK h.zeroShape) (g := g) (σ := ℓ) A.coord (h.printing sc c₀) (T / u)
  exact ⟨test, small, fun c a => (h.admissible_eq sc c c₀ a).trans (works _ _ _ h.vacantHeld a)⟩

abbrev requests := Σ v, h.checkPins sc v

private theorem requests_card {V : Type} [Fintype V] (Q : V → Type) [∀ v, Fintype (Q v)]
    (n : ℕ) (hn : ∀ v, Nat.card (Q v) ≤ n) :
    Fintype.card (Σ v, Q v) ≤ Fintype.card V * n := by
  simp only [Nat.card_eq_fintype_card] at hn
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hn v).trans_eq (by simp)

theorem requests_bound :
    Fintype.card (h.requests sc) ≤ Fintype.card P.Occupied * U.checkWidth S g ℓ (design S g ℓ D b d p l) := by
  refine requests_card (h.checkPins sc) _ fun v => ?_
  have hh := U.check_size S (P.localWorld A sc hK h.zeroShape) g ℓ v
  rw [← Nat.card_eq_fintype_card] at hh
  exact hh

def checkPlan (c₀ : h.Book) {Ω : Type*} {src : Copy.Source Ω S.m S.h}
    (a : Ω → P.Occupied → h.Guess)
    (ha : ∀ v i, (fun s => U.tagCode S g ℓ ((design S g ℓ D b d p l)).waves (a s v) i) ∈ src (A.coord v)) :
    Copy.Plan src A.graph (((design S g ℓ D b d p l)).U + 1) (fun i : h.requests sc => A.coord i.1)
      (fun i s => h.checkInputs sc c₀ (a s) i.1 i.2) := by
  apply Copy.plan A.sym
  rintro ⟨v, i|i|⟨r', i⟩⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  change Copy.Visible src A.graph (((design S g ℓ D b d p l)).U + 1) (A.coord v)
    (fun s => U.tagCode S g ℓ ((design S g ℓ D b d p l)).waves
      ((U.query S (P.localWorld A sc hK h.zeroShape) A.coord (h.printing sc c₀) v r').elim (U.blankTag S g ℓ ((design S g ℓ D b d p l)).waves) (a s)) i)
  cases he : U.query S (P.localWorld A sc hK h.zeroShape) A.coord (h.printing sc c₀) v r' with
  | none => exact .inl ⟨U.tagCode S g ℓ ((design S g ℓ D b d p l)).waves (U.blankTag S g ℓ ((design S g ℓ D b d p l)).waves) i, rfl⟩
  | some u' =>
    obtain ⟨hb, hr⟩ := h.query_near sc c₀ v u' r' he
    refine .inr ⟨(A.coord u').1, hr, ?_⟩
    rw [hb]
    exact ha u' i

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.ReadyPanel
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local Finset Transcript
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F]
    {x y : Wire} {g ℓ D T b d p l k r t n u f : ℕ} [ExpChar F p] {W : ℝ}
    {S : Scheme F} {P : Input F x y S.h D T (d * b) g W} {z : S.format.obj}
    {A : P.HostChart S z} (sc : Scales g ℓ D T (p ^ l) b d) {hK : Ready K ℓ D g (p ^ l) b d}
    {hF : room ℓ D g * (2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F}
    {mobility : B S.ℓ → B S.k → Bool} {U : LocalPrinter S g ℓ D b d p l k r t n u f}
    {status : (Print.Children.Header S.m S.d).obj} {pres : S.Presentation z P.diagram}
    (h : P.ReadyPanel A hK hF mobility k U status pres)

abbrev ReadyPanel.credit (s : P.InitialShapes ℓ) (q : h.Motion sc s) (i : q.I) (v : P.Occupied) :=
  credits S hK hF mobility k ((((q.code i).tape (A.coord v).1).2 (A.coord v).2))

private def ReadyPanel.measuredCode (s : P.InitialShapes ℓ) (q : h.Motion sc s) (i : q.I) :
    U.MeasuredRelease pres (q.code i).tape status
      ((P.localWorld A sc hK s).eval (q.code i).frame) ℓ A.coord (h.credit sc s q i) := by
  let c := q.code i
  let init := P.plant (P.kit sc hK) s
  let E v := Geometry.clip ((design S g ℓ D b d p l)).waves (p ^ l * (SphereScale.energy ℓ D (d * b))) (init.energyCre (p ^ l) (SphereScale.energy ℓ D (d * b)) (2 * g) v)
  let M v := init.timeCre (p ^ l) (SphereScale.energy ℓ D (d * b)) (D ^ 5) v
  have last := (P.check_motion A sc hK s q i (E := E) (M := M) (fun _ => ⟨le_rfl, le_rfl⟩)).2
  have sig := P.printSignal A sc hK s pres h.placed h.directed c U h.first h.second h.menu
    status h.location h.parents
  have bd := P.panelBounds A sc hK s c.frame
  have keep := P.namedKeeps (P.kit sc hK) s c.frame.reach h.placed c.frame.match'
  refine sig.1.measuredRelease keep h.populated bd sc h.first h.second rfl rfl rfl rfl h.units h.cap h.digits
    h.directed (h.credit sc s q i) ?_ ?_
  · intro v
    exact (c.frame.stage.collectors_timeCre (p ^ l) (SphereScale.energy ℓ D (d * b)) (D ^ 5) v).trans_eq (last v).2.symm
  · intro v
    exact (Geometry.clip_mono ((design S g ℓ D b d p l)).waves (p ^ l * (SphereScale.energy ℓ D (d * b)))
      (c.frame.stage.collected_energyCre (p ^ l) (SphereScale.energy ℓ D (d * b)) (2 * g) v)).trans_eq (last v).1.symm

structure Measured extends Expansion sc h where
  checked : ∀ i : toExpansion.I, U.Checked pres ℓ A.coord (h.credit sc i.1 (motion i.1) i.2.1)
    (toExpansion.record i) (toExpansion.term i) (toExpansion.shows i)

def ReadyPanel.measured : Measured sc h := by
  let motion := (h.expand sc).motion
  let out s i := h.measuredCode sc s (motion s) i
  exact { motion := motion
          release := fun s i => (out s i).toNamedRelease
          checked := fun i => (out i.1 i.2.1).checked i.2.2 }

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
open Assembly Sphere Surface.Local

abbrev groupedDegree := (4 * 5) ^ 300
abbrev allot := Layout.Sharing.allocation groupedDegree 10
def cap (s : Plan) := s.C * s.D * s.M

def slope (A D M : ℕ) := (2 * A + 2) * ((D ^ 5 + 1) * (M + 1))

theorem selector_width (A D M T Q f : ℕ) (hT : T ≤ 2 ^ f) (hQ : Q ≤ 2 ^ f) :
    selectorBits A D M T Q ≤ slope A D M * (1 + f) := by
  have h (X : ℕ) (hx : X ≤ 2 ^ f) : Nat.clog 2 (X + 1) ≤ f + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ]
    have := Nat.two_pow_pos f
    omega
  unfold selectorBits slope
  rw [mul_right_comm (2 * A + 2)]
  apply Nat.mul_le_mul_right
  refine (Nat.add_le_add (Nat.mul_le_mul_left A (Nat.add_le_add_left (h _ hT) _))
    (Nat.mul_le_mul_right 2 (h _ hQ))).trans ?_
  ring_nf
  omega

structure Reserve where
  deg : ℕ
  steps : ℕ
  waves : ℕ
  inflation : ℕ
  slope : ℕ
  digits : ℕ
  child : ℕ
  span : ℕ

namespace Reserve
variable (r : Reserve)

def motion := r.inflation * (1 + r.slope)
def window := 2 ^ (r.deg + 1) * (2 ^ (r.deg + 1) * (r.motion + r.digits))
def label := r.window + r.child
def degree := Print.Children.degree r.deg r.child
def overhead := 10001 + 2 ^ (r.deg + 1) + 2 ^ r.child + 2 ^ r.degree + 2 ^ (1 + 2 ^ r.deg + 12 * (2 ^ r.deg) ^ 3 + 2 ^ r.child)
def scale := r.overhead + 2 ^ r.span + 8 + 4 * r.waves + r.steps + 2 * r.child + r.motion + 2 * r.label +
  2 ^ r.child * r.label + 2 * r.span

end Reserve

def reserve (s : Plan) (A : ℕ) (a : Sphere.Surface.Local.Design) : Reserve :=
  let M := chunks 10 s.D
  let slot := Print.Children.Part M s.D allot s.d
  let lane := Print.Compass.FinalLane (Fin a.R) (Input.panelKeys a) M s.D allot s.d
  ⟨a.d, a.hops, a.waves, a.inflation, slope A s.D a.M, M * (a.R + 2 * (2 * s.D ^ allot)),
    Print.indexBits slot, Print.indexBits (Print.Band lane (cap s))⟩

private def skeleton (d : ℕ) : Scheme ℕ :=
  ⟨0, d, 0, 0, 0, 0, fun _ => ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩⟩

def profile (s : Plan) (A t : ℕ) :=
  (reserve s A (Input.design (skeleton t) groupedDegree 10 s.D 0 0 0 0)).scale

private theorem fixedShape {F : Type} (S : Scheme F) (s : Plan) (A b d p l : ℕ) :
    (reserve s A (Input.design S groupedDegree 10 s.D b d p l)).scale = profile s A S.d := by
  unfold profile
  congr 1

def upper (s : Plan) (A : ℕ) := (Finset.range (s.D ^ 10 + 1)).sup (profile s A)

theorem reserve_le {F : Type} (S : Scheme F) (s : Plan) (A b d p l : ℕ) (h : 2 ^ (S.d + 1) ≤ s.D ^ 10) :
    (reserve s A (Input.design S groupedDegree 10 s.D b d p l)).scale ≤ upper s A := by
  rw [fixedShape]
  have hh := (Nat.lt_two_pow_self (n := S.d + 1)).trans_le h
  exact Finset.le_sup (Finset.mem_range.mpr (by omega))

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Reserve
variable (r : Reserve)

structure Fits (J : ℕ) : Prop where
  common : 10001 + 4 * r.waves + 2 ^ r.deg ≤ J
  hops : r.steps ≤ J
  child : 2 * r.child + 2 ≤ J
  parent : 2 ^ r.deg ≤ J
  contacts : 2 ^ r.child ≤ J
  degree : 2 ^ r.degree ≤ J
  span : 2 ^ r.span ≤ J
  motion : r.motion ≤ J
  labels : r.motion + 2 * r.label ≤ J
  price : r.overhead + 2 * r.label ≤ J
  station : r.motion + 2 ^ r.child * r.label + 2 * r.span + 2 * r.child + 4 ≤ J

theorem fits {J : ℕ} (h : r.scale ≤ J) : r.Fits J := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ r.deg)
  unfold scale overhead at h
  constructor <;> (try unfold overhead)
    <;> generalize 2 ^ (1 + 2 ^ r.deg + 12 * (2 ^ r.deg) ^ 3 + 2 ^ r.child) = c at *
    <;> generalize 2 ^ r.degree = y, 2 ^ r.span = x, 2 ^ r.child = t, 2 ^ (r.deg + 1) = i, 2 ^ r.deg = j at *
    <;> omega

theorem motion_bound {k e f : ℕ} (hk : k ≤ r.slope * (1 + f)) :
    r.inflation * (1 + e + k) ≤ r.motion * (1 + e + f) := by
  rw [motion, mul_assoc]
  gcongr
  rw [add_mul, one_mul]
  have h := hk.trans (Nat.mul_le_mul_left _ (by omega : 1 + f ≤ 1 + e + f))
  omega

theorem window_bound {w x f : ℕ} (hw : w ≤ r.motion * x) (hf : f ≤ x) :
    2 ^ (r.deg + 1) * (2 ^ (r.deg + 1) * (w + f * r.digits)) ≤ r.window * x := by
  unfold window
  rw [mul_assoc, mul_assoc, add_mul, mul_comm f]
  gcongr

variable {J i j x h e w : ℕ}

theorem Fits.priced {r : Reserve} (hr : r.Fits J) (hx : 0 < x)
    (hi : i ≤ r.motion * x) (hj : j ≤ r.window * x) :
    i + 2 * (j + r.child) ≤ J * x ∧ r.overhead + j + (j + r.child) ≤ J * x := by
  have h₁ := Nat.le_mul_of_pos_right r.child hx
  have h₂ := Nat.le_mul_of_pos_right r.overhead hx
  have h₃ := Nat.mul_le_mul_right x hr.labels
  have h₄ := Nat.mul_le_mul_right x hr.price
  unfold label at h₃ h₄
  rw [add_mul, mul_assoc, add_mul] at h₃ h₄
  omega

theorem Fits.transferred {r : Reserve} (hr : r.Fits J) (hx : 0 < x)
    (hi : i ≤ r.motion * x) (hj : j ≤ r.window * x) :
    i + 2 ^ r.child * (j + r.child) + 2 * (h + (r.span + e)) + 1 + 2 * r.child + (w + 1) ≤ J * (x + h + e + w) := by
  have hc : j + r.child ≤ r.label * x := by
    unfold label
    rw [add_mul]
    exact Nat.add_le_add hj (Nat.le_mul_of_pos_right _ hx)
  have hm := Nat.mul_le_mul_left (2 ^ r.child) hc
  have he := Nat.le_mul_of_pos_right (2 * r.span + 2 * r.child + 4) hx
  have hd := Nat.mul_le_mul_right x hr.station
  have hh := Nat.mul_le_mul_right (h + e + w) (show 2 ≤ J by have := hr.child; omega)
  generalize 2 ^ r.child = c at *
  simp only [mul_add, add_mul, mul_assoc] at hm he hd hh ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Reserve
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Protocol (Near)
open scoped Classical Pointwise

variable {G K J : Type} [Group G] [Field K] {U : J → Subgroup G} {g : G}

namespace Parameters
variable (p : Parameters K U g)

abbrev Token := Σ b : Board p.core p.radius, b.Site

def Token.back (j : p.Token) : G := (j.1.word j.2)⁻¹

def boards (x : Root G) := Board.choose p.core p.radius p.unit g p.reach x

def Present (x : Root G) (t : p.Token) : Prop := p.boards (x.shift (t.back p)) = t.1

theorem local_present : Root.Local p.Present :=
  Root.local_pi fun t => ((Board.local_choose _ _ _ _ _).shift (t.back p)).map (· = t.1)

variable {I : Type} [MulAction G I] {i : I}

def token (j : Near (p.balls I) i) : p.Token := ⟨p.boards ⟨I, j.1⟩, j.2.1⟩

theorem back_eq (j : Near (p.balls I) i) : (p.token j).back p • i = j.1 := by
  have h : (p.token j).1.word (p.token j).2 • j.1 = i := j.2.property
  exact inv_smul_eq_iff.mpr h.symm

theorem token_present (j : Near (p.balls I) i) : p.Present ⟨I, i⟩ (p.token j) := by
  change p.boards ⟨I, (p.token j).back p • i⟩ = _
  rw [p.back_eq]
  rfl

theorem token_inj : Function.Injective (p.token (i := i)) := by
  intro x y h
  have hi : x.1 = y.1 := by rw [← p.back_eq x, ← p.back_eq y, h]
  rcases x with ⟨x, u⟩
  rcases y with ⟨y, v⟩
  change x = y at hi
  subst y
  have hv : u = v := Subtype.ext ((p.balls I).name x |>.injective (u.2.trans v.2.symm))
  rw [hv]

private theorem token_hit (x : I) (v : p.Token)
    (h : p.boards ⟨I, x⟩ = v.1) (he : v.1.word v.2 • x = i) :
    ∃ j : Near (p.balls I) i, p.token j = v := by
  rcases v with ⟨s, k⟩
  change p.boards ⟨I, x⟩ = s at h
  subst s
  exact ⟨⟨x, ⟨k, he⟩⟩, rfl⟩

def incident (i : I) : Near (p.balls I) i ≃ {t // p.Present ⟨I, i⟩ t} :=
  Equiv.ofBijective (fun j => ⟨p.token j, p.token_present j⟩) ⟨
    fun _ _ h => p.token_inj (congrArg Subtype.val h),
    fun ⟨t, h⟩ => by
      obtain ⟨j, hj⟩ := p.token_hit (t.back p • i) t h (smul_inv_smul _ _)
      exact ⟨j, Subtype.ext hj⟩⟩

variable {I' : Type} [MulAction G I'] {i' : I'}
  (he : p.Present ⟨I, i⟩ = p.Present ⟨I', i'⟩)

def sameNear : Near (p.balls I) i ≃ Near (p.balls I') i' :=
  (p.incident i).trans ((Equiv.subtypeEquivRight (fun x => iff_of_eq (congrFun he x))).trans
    (p.incident i').symm)

theorem sameNear_token (x : Near (p.balls I) i) : p.token x = p.token (p.sameNear he x) := by
  change _ = ((p.incident i') (p.sameNear he x)).val
  rw [sameNear, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

end Parameters
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {A B X Y : Type}

private theorem induce_surj (e : A ≃ B) (a : A → X) (b : B → Y)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (he : ∀ i j, a i = a j ↔ b (e i) = b (e j)) :
    ∃ f : X ≃ Y, ∀ i, f (a i) = b (e i) := by
  choose g hg using ha
  let u := b ∘ e ∘ g
  have hu (i : A) : u (a i) = b (e i) := (he _ _).mp (hg _)
  have hh : Function.Bijective u := by
    constructor
    · intro x y h
      exact (hg x).symm.trans (((he _ _).mpr h).trans (hg y))
    · intro y
      obtain ⟨i, rfl⟩ := hb y
      exact ⟨a (e.symm i), by rw [hu, e.apply_symm_apply]⟩
  exact ⟨Equiv.ofBijective u hh, hu⟩

theorem induced {P : A → Type} {Q : B → Type}
    (e : A ≃ B) (h : ∀ i, P i = Q (e i)) (a : ∀ i, P i → X) (b : ∀ i, Q i → Y)
    (ha : ∀ x, ∃ i j, a i j = x) (hb : ∀ y, ∃ i j, b i j = y)
    (same : ∀ i j u v u' v', HEq u u' → HEq v v' →
      (a i u = a j v ↔ b (e i) u' = b (e j) v')) :
    ∃ f : X ≃ Y, ∀ i u v, HEq u v → f (a i u) = b (e i) v := by
  let E := Equiv.sigmaCongr e fun i => Equiv.cast (h i)
  obtain ⟨f, hf⟩ := induce_surj E (fun p => a p.1 p.2) (fun p => b p.1 p.2) (by
    intro x
    obtain ⟨i, j, he⟩ := ha x
    exact ⟨⟨i, j⟩, he⟩) (by
    intro x
    obtain ⟨i, j, he⟩ := hb x
    exact ⟨⟨i, j⟩, he⟩) (by
    rintro ⟨i, u⟩ ⟨j, v⟩
    exact same i j u v _ _ (cast_heq (h i) u).symm (cast_heq (h j) v).symm)
  refine ⟨f, fun i u v he => (hf ⟨i, u⟩).trans ?_⟩
  exact congrArg _ (eq_of_heq ((cast_heq (h i) u).trans he))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
open Protocol (Near)
open scoped Classical Pointwise

variable {G K J : Type} [Group G] [Field K] {U : J → Subgroup G} {g : G}
  (p : Parameters K U g)

abbrev Ref := Σ u : p.Token, u.1.1.Req p.table

def equalRefs (x : Root G) (a b : p.Ref) : Prop :=
  match a.2, b.2 with
  | none, none => x.see (a.1.back p) (b.1.back p) = true
  | some (u, j), some (v, k) => j = k ∧ ∀ s,
    x.see (a.1.1.word (u s) * a.1.back p) (b.1.1.word (v s) * b.1.back p) = true
  | _, _ => False

theorem local_equalRefs : Root.Local p.equalRefs := by
  apply Root.local_pi
  rintro ⟨a, u⟩
  apply Root.local_pi
  rintro ⟨b, v⟩
  rcases u with _ | ⟨u, j⟩ <;> rcases v with _ | ⟨v, k⟩
  · exact (Root.local_see _ _).map (· = true)
  · exact ⟨∅, fun _ _ _ => rfl⟩
  · exact ⟨∅, fun _ _ _ => rfl⟩
  · have h : Root.Local (fun x : Root G => fun s =>
        x.see (a.1.word (u s) * a.back p) (b.1.word (v s) * b.back p)) :=
      Root.local_pi fun _ => Root.local_see _ _
    exact h.map fun f => j = k ∧ ∀ s, f s = true

variable {t : ℕ} (w : Fin (2 ^ t) → G)

def refKey (x : Root G) (a : p.Ref) (b : p.Token) :=
  x.index w (a.1.1.home p.table a.2 * a.1.back p) (b.back p)

theorem local_refKey : Root.Local (p.refKey w) :=
  Root.local_pi fun _ => Root.local_pi fun _ => Root.index_local _ _ _

variable {I : Type} [MulAction G I] {i : I}

def ref (j : Near (p.balls I) i) (x : ((p.balls I).code j.1).Req p.table) : p.Ref :=
  ⟨p.token j, x⟩

private theorem see_true (x : Root G) (a b : G) : x.see a b = true ↔ x.label a = x.label b := by
  simp only [Root.see, decide_eq_true_eq]

theorem ref_eq (j k : Near (p.balls I) i)
    (x : ((p.balls I).code j.1).Req p.table) (y : ((p.balls I).code k.1).Req p.table) :
    p.equalRefs ⟨I, i⟩ (p.ref j x) (p.ref k y) ↔
      (p.balls I).request p.table j.1 x = (p.balls I).request p.table k.1 y := by
  rw [Market.request_eq]
  rcases x with _ | ⟨x, a⟩ <;> rcases y with _ | ⟨y, b⟩
  · simp only [equalRefs, ref, see_true]
    change (p.token j).back p • i = (p.token k).back p • i ↔ j.1 = k.1
    rw [p.back_eq, p.back_eq]
  · rfl
  · rfl
  · simp only [equalRefs, ref, see_true]
    change (a = b ∧ ∀ s, ((p.token j).1.word (x s) * (p.token j).back p) • i =
      ((p.token k).1.word (y s) * (p.token k).back p) • i) ↔ _
    simp only [mul_smul, p.back_eq]
    rfl

variable [Fintype I] [DecidableEq I] (hw : Set.range w = offsets p.core p.radius)

theorem refKey_eq (j k : Near (p.balls I) i) (x : ((p.balls I).code j.1).Req p.table) :
    let b := p.balls I
    p.refKey w ⟨I, i⟩ (p.ref j x) (p.token k) =
      (marketPorts p.core p.radius p.unit g p.reach w hw).key
        (b.home p.table (b.request p.table j.1 x)) k.1 := by
  unfold refKey
  rw [index_eq p.core p.radius w p.unit g p.reach hw]
  simp only [ref, mul_smul, p.back_eq]
  rcases x with _ | ⟨x, v⟩
  · simp only [Board.home, one_smul]; rfl
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
open Protocol (Near)
open scoped Classical Pointwise

variable {G K J : Type} [Group G] [Field K] {U : J → Subgroup G} {g : G}
  (p : Parameters K U g) {t : ℕ} (w : Fin (2 ^ t) → G) (j₀ : Fin (2 ^ t))

def depotRef (x : Root G) (a : p.Ref) :=
  owns p.table p.core p.radius p.unit g p.reach w j₀ (x.shift (a.1.back p)) ⟨a.1.1.1, a.2⟩

theorem local_depotRef : Root.Local (p.depotRef w j₀) := by
  apply Root.local_pi
  intro a
  exact ((owns_local p.table p.core p.radius p.unit g p.reach w j₀).shift (a.1.back p)).map
    fun f => f ⟨a.1.1.1, a.2⟩

variable (hw : Set.range w = offsets p.core p.radius) (h₀ : w j₀ = 1)
  {I : Type} [MulAction G I] [Fintype I] [DecidableEq I] {i : I}

include h₀ in
theorem depotRef_iff (j : Near (p.balls I) i) (u : ((p.balls I).code j.1).Req p.table) :
    let b := p.balls I
    let a := marketPorts p.core p.radius p.unit g p.reach w hw
    p.depotRef w j₀ ⟨I, i⟩ (p.ref j u) = true ↔ (b.depot p.table a (b.request p.table j.1 u)).1 = j.1 := by
  let b := p.balls I
  let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
  have he : p.depotRef w j₀ ⟨I, i⟩ (p.ref j u) = b.here p.table a j.1 u := by
    change owns _ _ _ _ _ _ w j₀ ⟨I, (p.token j).back p • i⟩ ⟨b.code j.1, u⟩ = _
    rw [p.back_eq]
    exact owns_here p.table _ _ _ _ _ w j₀ hw h₀ _ _
  dsimp only
  rw [he, Market.here, decide_eq_true_eq]
  constructor
  · exact fun h => congrArg Sigma.fst h
  · intro h
    have h' := (b.depot_spec p.table a (b.request p.table j.1 u)).1
    change (b.depot p.table a (b.request p.table j.1 u)).1 = j.1 at h
    generalize b.depot p.table a (b.request p.table j.1 u) = v at h h' ⊢
    rcases v with ⟨v, k⟩
    change v = j.1 at h
    subst v
    exact congrArg (fun x => (⟨j.1, x⟩ : b.Source p.table)) (b.request_inj p.table _ h')

def signature (x : Root G) := (p.Present x, p.equalRefs x, p.refKey w x, p.depotRef w j₀ x)

theorem local_signature : Root.Local (p.signature w j₀) :=
  p.local_present.pair (p.local_equalRefs.pair ((p.local_refKey w).pair (p.local_depotRef w j₀)))

variable {p}
namespace Clock

def marks (c : p.Clock) (x : c.Input) (u : p.Token) := x.mark (x.label (u.back p))

theorem marks_local (c : p.Clock) : Decor.Local c.marks :=
  Decor.local_pi fun _ => Decor.local_mark _

def chartView (c : p.Clock) (x : c.Input) := (p.signature w j₀ x.toRoot, c.marks x)

theorem chartView_local (c : p.Clock) : Decor.Local (c.chartView w j₀) :=
  (Decor.local_root (p.local_signature w j₀)).pair c.marks_local

end Clock
end OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
open Protocol (Pin Near Match localRequest localEdge placeReq placeEdge)
open scoped Classical Pointwise

variable {G K J : Type} [Group G] [Field K] {U : J → Subgroup G} {g : G}
  (p : Parameters K U g)

abbrev ReqPin (u : p.Token) := Pin (localRequest u.1.1 p.table) u.2
abbrev CorePin (u : p.Token) := Pin (localEdge K u.1.1) u.2

theorem refPin_eq {u v : p.Token} (he : u = v) {x : p.ReqPin u} {y : p.ReqPin v} (h : HEq x y) :
    (⟨u, x.1⟩ : p.Ref) = ⟨v, y.1⟩ ∧ HEq x.2.val y.2.val := by
  subst v
  cases eq_of_heq h
  exact ⟨rfl, HEq.rfl⟩

variable {I V : Type} [MulAction G I] [MulAction G V] {i : I} {v : V}

theorem req_cover (x : Pin (Protocol.request (p.balls I) p.table) i) :
    ∃ j l, placeReq p.table j l = x := by
  obtain ⟨u, y, h⟩ := (p.balls I).request_surj p.table x.1
  obtain ⟨k, z, hz⟩ := Protocol.placeReq_surj x u y h
  exact ⟨⟨u, k⟩, ⟨y, z⟩, hz⟩

theorem edge_cover (x : Pin (Protocol.edge K (p.balls I)) i) :
    ∃ j l, placeEdge K j l = x := by
  obtain ⟨k, z, hz⟩ := Protocol.placeEdge_surj x x.1.1 x.1.2 rfl
  exact ⟨⟨x.1.1, k⟩, ⟨x.1.2, z⟩, hz⟩

private theorem same_heq {A B X Y : Type} {a : A} {b : B} {x : X} {y : Y}
    (h : HEq a x) (g : HEq b y) : HEq a b ↔ HEq x y :=
  ⟨fun e => h.symm.trans (e.trans g), fun e => h.trans (e.trans g.symm)⟩

theorem match_exists (he : p.Present ⟨I, i⟩ = p.Present ⟨V, v⟩)
    (hr : p.equalRefs ⟨I, i⟩ = p.equalRefs ⟨V, v⟩) :
    ∃ f : Match p.table (p.balls I) (p.balls V) i v, ∀ j, p.token j = p.token (f.near j) := by
  let e := p.sameNear he
  have ht (j) := p.sameNear_token he j
  have req (j) : p.ReqPin (p.token j) = p.ReqPin (p.token (e j)) := congrArg p.ReqPin (ht j)
  have core (j) : p.CorePin (p.token j) = p.CorePin (p.token (e j)) := congrArg p.CorePin (ht j)
  obtain ⟨rq, hq⟩ := induced e req (placeReq p.table) (placeReq p.table)
    (p.req_cover) (p.req_cover) (by
      intro j k x y x' y' hx hy
      obtain ⟨u, hu⟩ := p.refPin_eq (ht j) hx
      obtain ⟨z, hz⟩ := p.refPin_eq (ht k) hy
      refine (Protocol.placeReq_eq_iff _ _ _ _ _).trans
        ((and_congr ?_ (same_heq hu hz)).trans (Protocol.placeReq_eq_iff _ _ _ _ _).symm)
      exact (p.ref_eq j k _ _).symm.trans
        ((iff_of_eq (congrArg₂ _ u z |>.trans (congrFun (congrFun hr _) _))).trans
          (p.ref_eq (e j) (e k) _ _)))
  obtain ⟨re, hee⟩ := induced e core (placeEdge K) (placeEdge K)
    (p.edge_cover) (p.edge_cover) (by
      intro j k x y x' y' hx hy
      constructor
      · intro h
        have h' := Protocol.placeEdge_injective (a₁ := ⟨j, x⟩) (a₂ := ⟨k, y⟩) h
        have eq := Sigma.mk.inj h'
        cases eq.1
        rw [eq_of_heq ((same_heq hx hy).mp eq.2)]
      · intro h
        have h' := Protocol.placeEdge_injective (a₁ := ⟨e j, x'⟩) (a₂ := ⟨e k, y'⟩) h
        have eq := Sigma.mk.inj h'
        cases e.injective eq.1
        rw [eq_of_heq ((same_heq hx hy).mpr eq.2)])
  exact ⟨⟨rq, re, e, fun j => congrArg (fun x : p.Token => x.1.1) (ht j),
    fun j => congrArg (fun x : p.Token => x.2.val) (ht j), hq, hee⟩, ht⟩

variable [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {p} (c : p.Clock) {t : ℕ} (w : Fin (2 ^ t) → G) (j₀ : Fin (2 ^ t))
  (hw : Set.range w = offsets p.core p.radius) (h₀ : w j₀ = 1)

include h₀ in
theorem Clock.match_of_view (z : I → Fin (2 ^ c.bits)) (z' : V → Fin (2 ^ c.bits))
    (h : c.chartView w j₀ ⟨⟨I, i⟩, z⟩ = c.chartView w j₀ ⟨⟨V, v⟩, z'⟩) :
    let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
    let b := marketPorts (I := V) p.core p.radius p.unit g p.reach w hw
    ∃ f : Match p.table (p.balls I) (p.balls V) i v,
      (∀ j, p.token j = p.token (f.near j)) ∧ f.keys a b ∧ f.depots a b ∧
        ∀ j, z j.1 = z' (f.near j).1 := by
  have hp : p.Present ⟨I, i⟩ = p.Present ⟨V, v⟩ := congrArg (fun u => u.1.1) h
  have hr : p.equalRefs ⟨I, i⟩ = p.equalRefs ⟨V, v⟩ := congrArg (fun u => u.1.2.1) h
  have hk : p.refKey w ⟨I, i⟩ = p.refKey w ⟨V, v⟩ := congrArg (fun u => u.1.2.2.1) h
  have hd : p.depotRef w j₀ ⟨I, i⟩ = p.depotRef w j₀ ⟨V, v⟩ := congrArg (fun u => u.1.2.2.2) h
  have hm : c.marks ⟨⟨I, i⟩, z⟩ = c.marks ⟨⟨V, v⟩, z'⟩ := congrArg Prod.snd h
  obtain ⟨f, hf⟩ := p.match_exists hp hr
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro j x
    obtain ⟨k, l, rfl⟩ := p.req_cover x
    let l' := cast (congrArg p.ReqPin (hf k)) l
    have hl : HEq l l' := (cast_heq _ _).symm
    rw [f.req_eq k l l' hl]
    have he : p.ref k l.1 = p.ref (f.near k) l'.1 := (p.refPin_eq (hf k) hl).1
    exact (p.refKey_eq w hw k j l.1).symm.trans
      ((congrArg₂ _ he (hf j)).trans ((congrFun (congrFun hk _) _).trans
        (p.refKey_eq w hw (f.near k) (f.near j) l'.1)))
  · intro j x y he
    have hr : p.ref j x = p.ref (f.near j) y := Sigma.ext (hf j) he
    refine (p.depotRef_iff w j₀ hw h₀ j x).symm.trans ?_
    rw [hd, hr]
    exact p.depotRef_iff w j₀ hw h₀ (f.near j) y
  · intro j
    have he := (congrFun hm (p.token j)).trans (congrArg _ (hf j))
    change z ((p.token j).back p • i) = z' ((p.token (f.near j)).back p • v) at he
    rwa [p.back_eq, p.back_eq] at he

end OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
open Protocol (Pin Match Near placeReq placeEdge)
open scoped Classical Pointwise

variable {G K J : Type} [Group G] [Field K] {U : J → Subgroup G} {g : G}
  (p : Parameters K U g)

def generators (x : Root G) (u : p.Token) (a : Address p.core p.radius) :=
  a.generator p.unit (x.shift (u.back p))

theorem local_generators : Root.Local p.generators :=
  Root.local_pi fun u => Root.local_pi fun a => (a.local_generator p.unit).shift (u.back p)

variable {I V : Type} [MulAction G I] [MulAction G V] {i : I} {j : V}

def reqMark : Pin (Protocol.request (p.balls I) p.table) i → Option Bool
  | ⟨.inl _, x⟩ => some x.val
  | ⟨.inr _, _⟩ => none

private def localMark (u : p.Token) : p.ReqPin u → Option Bool
  | ⟨none, x⟩ => some x.val
  | ⟨some _, _⟩ => none

private theorem mark_place (u : Near (p.balls I) i) (x : p.ReqPin (p.token u)) :
    p.reqMark (placeReq p.table u x) = p.localMark (p.token u) x := by
  obtain ⟨_ | _, x⟩ := x <;> rfl

variable (r : Match p.table (p.balls I) (p.balls V) i j)
  (he : ∀ t, p.token t = p.token (r.near t))

include he in
theorem mark_match (x : Pin (Protocol.request (p.balls I) p.table) i) :
    p.reqMark x = p.reqMark (r.req x) := by
  obtain ⟨t, a, rfl⟩ := p.req_cover x
  let b := cast (congrArg p.ReqPin (he t)) a
  have hh : HEq a b := (cast_heq _ _).symm
  rw [r.req_eq t a b hh, mark_place p t a, mark_place p (r.near t) b]
  exact congrArg (fun x : Σ u, p.ReqPin u => p.localMark x.1 x.2)
    (show (⟨p.token t, a⟩ : Σ u, p.ReqPin u) = ⟨_, b⟩ from Sigma.ext (he t) hh)

private theorem copies_mark [Fintype I] [DecidableEq I] (k : ℕ)
    (x : Pin (Protocol.request (p.balls I) p.table) i) :
    Stock.copies ((p.balls I).payload p.table) k x.1 = if (p.reqMark x).isSome then k else 0 := by
  obtain ⟨x|x, y⟩ := x <;> simp [Stock.copies, Market.payload, reqMark, Option.isSome]

include he in
theorem copies_match [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] (k : ℕ) :
    Pin.Same r.req (Stock.copies ((p.balls I).payload p.table) k)
      (Stock.copies ((p.balls V).payload p.table) k) := by
  intro x
  rw [copies_mark p k x, copies_mark p k (r.req x), p.mark_match r he x]

def socket {R : ℕ} (x : Pin (Protocol.edge K (p.balls I)) i) (l : Fin R) :=
  (attach p.core p.unit p.radius g p.reach x.1 x.2.val l).2

private def localSocket {R : ℕ} (x : Root G) (l : Fin R) (a : Σ u, p.CorePin u) :
    Socket p.core p.radius R :=
  let q : Address p.core p.radius := ⟨a.1.1, a.2.1⟩
  (q, a.2.2.val, l, p.generators x a.1 q)

private theorem socket_place {R : ℕ} (t : Near (p.balls I) i) (a : p.CorePin (p.token t))
    (l : Fin R) : p.socket (placeEdge K t a) l = p.localSocket ⟨I, i⟩ l ⟨p.token t, a⟩ := by
  have hh : Root.shift ((p.token t).back p) ⟨I, i⟩ = (⟨I, t.1⟩ : Root G) := by
    change (⟨I, (p.token t).back p • i⟩ : Root G) = _
    rw [p.back_eq t]
  unfold localSocket generators
  rw [hh]
  rfl

include he in
theorem socket_match {R : ℕ} (hg : p.generators ⟨I, i⟩ = p.generators ⟨V, j⟩)
    (x : Pin (Protocol.edge K (p.balls I)) i) (l : Fin R) :
    p.socket x l = p.socket (r.core x) l := by
  obtain ⟨t, a, rfl⟩ := p.edge_cover x
  let b := cast (congrArg p.CorePin (he t)) a
  have hh : HEq a b := (cast_heq _ _).symm
  have h : (⟨p.token t, a⟩ : Σ u, p.CorePin u) = ⟨_, b⟩ := Sigma.ext (he t) hh
  rw [r.core_eq t a b hh, socket_place p t a l, socket_place p (r.near t) b l, h]
  simp only [localSocket, hg]

end OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Rig
open Protocol (Pin Frame Match)
open Transport Coloring
open scoped Classical

variable {G F J : Type} [Group G] [Field F] {U : J → Subgroup G} {g : G}
  {a : Parameters F U g} (s : Rig a)
variable {I V : Type} [Fintype I] [MulAction G I]
  [Fintype V] [MulAction G V]

private abbrev countReq (I : Type) [Fintype I] [MulAction G I] :=
  Stock.copies ((a.balls I).payload a.table) s.clock.width

private abbrev inBoard (I : Type) [Fintype I] [MulAction G I] :=
  Protocol.Board.orders (Protocol.request (a.balls I) a.table) (s.countReq I)

private abbrev outBoard (u : s.clock.path I) :=
  Protocol.Board.orders (Protocol.edge F (a.balls I)) (s.widthAt u)

private def inputPos (i : I) (x : (s.inBoard I).localPort i) :
    Fin s.clock.width ⊕ Fin s.clock.width :=
  let q := (Pin.slots _ i (s.countReq I)).symm x
  let j := q.2.castLE (show s.countReq I q.1.1 ≤ s.clock.width from by
    unfold countReq Stock.copies
    split <;> omega)
  if a.reqMark q.1 = some true then .inr j else .inl j

private def outputPos (u : s.clock.path I) (i : I) (x : (s.outBoard u).localPort i) : B s.p :=
  (s.endpoints u x.val).2

def unrenamed [Nonempty I] (u : s.clock.path I) (i : I) : Profile F s.p s.clock.width :=
  (s.execute.kernel u i).pull (s.inputPos i) (s.outputPos u i)

variable {u : s.clock.path I} {v : s.clock.path V} {i : I} {j : V}
  (r : Match a.table (a.balls I) (a.balls V) i j) (he : ∀ t, a.token t = a.token (r.near t))

include he in
private theorem input_eq (x : (s.inBoard I).localPort i) :
    s.inputPos i x = s.inputPos j (Pin.lift r.req (a.copies_match r he s.clock.width) x) := by
  obtain ⟨p, k, rfl⟩ := Pin.exists_atCopy x
  rw [Pin.lift_atCopy]
  unfold inputPos
  change (if a.reqMark p = some true then _ else _) = if a.reqMark (r.req p) = some true then _ else _
  rw [a.mark_match r he p]
  rfl

include he in
private theorem output_eq (hg : a.generators ⟨I, i⟩ = a.generators ⟨V, j⟩)
    (hw : Pin.Same r.core (s.widthAt u) (s.widthAt v)) (x : (s.outBoard u).localPort i) :
    s.outputPos u i x = s.outputPos v j (Pin.lift r.core hw x) := by
  obtain ⟨p, k, rfl⟩ := Pin.exists_atCopy x
  rw [Pin.lift_atCopy]
  exact congrArg s.bank (a.socket_match r he hg p (k.castLE (s.bounded u p.1)))

theorem unrenamed_eq [Nonempty I] [Nonempty V] (hg : a.generators ⟨I, i⟩ = a.generators ⟨V, j⟩)
    (hw : Pin.Same r.core (s.widthAt u) (s.widthAt v))
    (hk : Frame.Rel (Pin.lift r.req (a.copies_match r he s.clock.width)) (Pin.lift r.core hw)
      (s.execute.kernel u i) (s.execute.kernel v j)) : s.unrenamed u i = s.unrenamed v j := by
  have hh := hk.pull (a := .refl _) (b := .refl _) (s.input_eq r he) (s.output_eq r he hg hw)
  exact funext fun z => funext fun x => funext fun y => hh z x y

private def demandPos {h W : ℕ} (i : Protocol.End (fun _ : Site h => W)) : Fin W ⊕ Fin W :=
  if i.2 then .inr i.1.2 else .inl i.1.2

local instance {h : ℕ} : DecidableEq (Site h) := Classical.decEq _

private theorem side_eq {h : ℕ} [MulAction G (Site h)] (σ : Equiv.Perm (B h))
    (hc : ∀ i : Site h, (a.balls (Site h)).name i ((a.balls (Site h)).shape i).dst = inflate h σ i)
    (i : Site h) (x : (s.inBoard (Site h)).localPort i) :
    demandPos ((Protocol.demandRename (a.balls (Site h)) a.table σ s.clock.width hc).eqv x.val) =
      s.inputPos i x := by
  obtain ⟨p, l, rfl⟩ := Pin.exists_atCopy (T := Protocol.request (a.balls (Site h)) a.table)
    (z := s.countReq (Site h)) x
  obtain ⟨j|j, v⟩ := p
  · have hl : l.val < s.clock.width := by
      have := l.isLt
      simpa [countReq, Stock.copies, Market.payload] using this
    have he := Protocol.demandRename_apply (a.balls (Site h)) a.table σ s.clock.width hc j
      l ⟨l.val, hl⟩ rfl v.val
    refine (congrArg demandPos he).trans ?_
    let side : Bool := v.val
    let slot : Fin s.clock.width := ⟨l.val, hl⟩
    change (if side then (Sum.inr slot : Fin _ ⊕ Fin _) else Sum.inl slot) =
      if some side = some true then Sum.inr slot else Sum.inl slot
    simp only [Option.some.injEq]
  · have := l.isLt
    simp [countReq, Stock.copies, Market.payload] at this

private theorem side_def {m h : ℕ} (T : Routes F m) (s : Rig T.params)
    (σ : Equiv.Perm (B h)) (i : Site h) (x : (initial T s σ).localPort i) :
    side T s σ i x = demandPos x.val := by
  unfold side demandPos
  congr 1

theorem sample_eq {m : ℕ} (T : Routes F m) (s : Rig T.params) (x : Example T s) :
    sample T s x = letI := T.action x.h x.σ; s.unrenamed x.u x.i := by
  let _ := T.action x.h x.σ
  have eq := funext (s.side_eq x.σ (target_at T x.σ) x.i)
  refine congrArg (fun k => (s.execute.kernel x.u x.i).pull k (s.outputPos x.u x.i)) (Eq.trans ?_ eq)
  exact funext fun j => side_def T s x.σ x.i _

end OAI.LinearAlgebra.MatrixExponent.Routing.Rig
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open Protocol (Near Match)
open scoped Classical Pointwise

variable {K S I V : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}
  (a : Atlas N A M ρ) (μ d m R : ℕ)

omit [Nonempty S] in
private theorem start_eq {k : ℕ} {s t : Shape N} {u : a.Timeline m R s k} {v : a.Timeline m R t k}
    (h : (⟨s, u⟩ : a.Film m R k) = ⟨t, v⟩) {x : s.Req A} {y : t.Req A} (he : HEq x y) :
    a.start m R s k u x = a.start m R t k v y := by
  cases (Sigma.mk.inj h).1
  rw [eq_of_heq (Sigma.mk.inj h).2, eq_of_heq he]

omit [Nonempty S] in
private theorem record_eq {k : ℕ} {s t : Shape N}
    {u : a.Timeline m R s (k + 1)} {v : a.Timeline m R t (k + 1)}
    (h : (⟨s, u⟩ : a.Film m R (k + 1)) = ⟨t, v⟩) : HEq u.2.1 v.2.1 := by
  cases (Sigma.mk.inj h).1
  rw [eq_of_heq (Sigma.mk.inj h).2]

namespace Market

variable (b : Market I N)

omit [Nonempty S] in
private theorem stock_eq {k : ℕ} {z : b.Request A → ℕ} (hz : ∀ i, z i + k * rateBound a m ≤ R)
    (u : b.Path a μ d m k z) (i : I) (x : (b.code i).Req A) :
    (a.start m R _ k (b.encodeLog a μ d m R k z u i) x).val = z (b.request A i x) := by
  have h : z (b.request A i x) ≤ R := (Nat.le_add_right _ _).trans (hz _)
  cases k <;> exact min_eq_left h

variable {b} {c : Market V N} {i : I} {v : V} (f : Match A b c i v)

theorem replay (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M)
    (k : ℕ) (z : b.Request A → ℕ) (y : c.Request A → ℕ)
    (hz : ∀ i, z i + k * rateBound a m ≤ R) (hy : ∀ i, y i + k * rateBound a m ≤ R)
    (u : b.Path a μ d m k z) (w : c.Path a μ d m k y)
    (hh : ∀ j : Near b i, b.film a m R (b.encodeLog a μ d m R k z u) j.1 =
      c.film a m R (c.encodeLog a μ d m R k y w) (f.near j).1) : f.Replay a μ d m k z y u w := by
  have step (I : Type) [Fintype I] [DecidableEq I] (b : Market I N) k z
      (u : (b.decision a μ d m z).choice) (hz : ∀ i, z i + (k + 1) * rateBound a m ≤ R) (x) :
      b.after a μ d m z u x + k * rateBound a m ≤ R := by
    have h := b.after_bound a μ d m room hm hd z u x
    have h' := hz x
    rw [Nat.succ_mul] at h'
    unfold rateBound at h' ⊢
    omega
  induction k generalizing z y with
  | zero =>
    intro j x y' he
    refine (b.stock_eq a μ d m R hz u j.1 x).symm.trans ?_
    exact (congrArg Fin.val (start_eq a m R (hh j) he)).trans
      (c.stock_eq a μ d m R hy w (f.near j).1 y')
  | succ k ih =>
    refine ⟨fun j x y' he => ?_, fun j => record_eq a m R (hh j),
      ih _ _ (step _ _ _ _ u.1 hz) (step _ _ _ _ w.1 hy) u.2 w.2 ?_⟩
    · refine (b.stock_eq a μ d m R hz u j.1 x).symm.trans ?_
      exact (congrArg Fin.val (start_eq a m R (hh j) he)).trans
        (c.stock_eq a μ d m R hy w (f.near j).1 y')
    · exact fun j => congrArg (a.tail m R) (hh j)

end Market

namespace Parameters.Clock

variable {G J : Type} [Group G] {U : J → Subgroup G} {g : G} {p : Parameters K U g}
  (c : p.Clock) {t : ℕ} (w : Fin (2 ^ t) → G) (j₀ : Fin (2 ^ t))
  (hw : Set.range w = offsets p.core p.radius) (h₀ : w j₀ = 1)

include h₀ in
theorem replay_of_view {X Y : Type} [MulAction G X] [MulAction G Y] [Fintype X] [Fintype Y]
    {i : X} {v : Y} (x : c.path X) (y : c.path Y)
    (h : c.chartView w j₀ ⟨⟨X, i⟩, c.selector x⟩ = c.chartView w j₀ ⟨⟨Y, v⟩, c.selector y⟩) :
    let a := marketPorts (I := X) p.core p.radius p.unit g p.reach w hw
    let b := marketPorts (I := Y) p.core p.radius p.unit g p.reach w hw
    ∃ f : Match p.table (p.balls X) (p.balls Y) i v,
      (∀ j, p.token j = p.token (f.near j)) ∧ f.keys a b ∧ f.depots a b ∧
        f.Replay p.offers c.μ p.path c.batch c.width 0 0 x y := by
  obtain ⟨f, hu, hk, hd, hh⟩ := c.match_of_view w j₀ hw h₀ _ _ h
  refine ⟨f, hu, hk, hd, Market.replay p.offers c.μ p.path c.batch c.bound f c.room
    (p.path_pos.trans_le p.pay) p.pay c.width 0 0 (fun _ => by simp [bound])
    (fun _ => by simp [bound]) x y ?_⟩
  exact fun j => (p.offers.write c.batch c.bound).injective (hh j)

end Parameters.Clock
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Rig
open scoped Classical

variable {K G J : Type} [Field K] [Group G] {U : J → Subgroup G} {g : G}
  {a : Parameters K U g} (s : Rig a)
  {I V : Type} [Fintype I] [MulAction G I] [Nonempty I]
  [Fintype V] [MulAction G V] [Nonempty V] {i : I} {j : V}

private abbrev ports (I : Type) [Fintype I] [MulAction G I] :=
  marketPorts (I := I) a.core a.radius a.unit g a.reach s.w s.hw

private theorem local_match (x : s.clock.path I) (y : s.clock.path V)
    (hh : s.clock.chartView s.w s.j₀ ⟨⟨I, i⟩, s.clock.selector x⟩ =
      s.clock.chartView s.w s.j₀ ⟨⟨V, j⟩, s.clock.selector y⟩)
    (hg : a.generators ⟨I, i⟩ = a.generators ⟨V, j⟩) :
    s.unrenamed x i = s.unrenamed y j := by
  obtain ⟨f, he, hk, hd, hr⟩ := s.clock.replay_of_view s.w s.j₀ s.hw s.h₀ x y hh
  have hv := f.replay_rel a.offers (s.ports I) (s.ports V) s.clock.height a.nz s.clock.room
    s.clock.μ a.path hk hd (a.ready I) (a.ready V) a.local_supply hr
  obtain ⟨hw, heq⟩ := Protocol.execute_start_rel (s.clock.runs I) (s.clock.runs V)
    (a.copies_match f he) hv
  exact s.unrenamed_eq f he hg hw heq

variable {F : Type} [Field F] {m : ℕ} (T : Routes F m) (s : Rig T.params)

theorem compatible : Compatible T s := by
  have ht := (s.clock.chartView_local s.w s.j₀).pair (Decor.local_root T.params.local_generators)
  obtain ⟨E, hE⟩ := ht
  refine ⟨E, fun x y hx hy => ?_⟩
  obtain ⟨he, hg⟩ := Prod.mk.inj (hE (observed T s x) (observed T s y) hx hy)
  let _ := T.action x.h x.σ
  let _ := T.action y.h y.σ
  exact (sample_eq T s x).trans ((s.local_match x.u y.u he hg).trans
    (sample_eq T s y).symm)

end OAI.LinearAlgebra.MatrixExponent.Routing.Rig
end
end
