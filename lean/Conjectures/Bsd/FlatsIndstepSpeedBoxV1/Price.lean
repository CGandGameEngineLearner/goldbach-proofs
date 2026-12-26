import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.WidthBook
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Hide

/- Adapted from openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Price.lean
   Uses the Goldbach interfaces and explicit inequalities. -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp Radix RadixWire
open scoped Classical

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
def pos (s : g.Vertex) : PointV3 c.k := g.F.mark s.2

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma pos_rail (j : g.Rung) (a : Dir c.k) (t : Bool) :
    g.pos (g.rail j a t) = g.layout.contact (!t, a.2) := by
  cases t <;> ext <;>
    simp [rail, pos, g.F.mark_plus, g.F.mark_minus, layout, Layout.contact, poleV3,
      PiLp.single_apply, mul_ite]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
def rollView : EViewV3 (PointV3 c.k) (g.Rolls f) :=
  EViewV3.pi fun _ => EViewV3.pi fun a => EViewV3.pi fun t => EViewV3.atom (g.pos (g.ends a t)) _

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma hide : Hide (g.rollView f) 0 :=
  Hide.piZero fun _ => Hide.piZero fun _ => Hide.piZero fun _ => Hide.atom ..

section Panel
variable {X : Type} [Finite X] (V : EViewV3 (PointV3 c.k) X)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma product_free {I : Type} [Fintype I] {u : I → X → ℚ}
    (h : ∀ i, PaidV3 V (u i) 0) : PaidV3 V (fun x => ∏ i, u i x) 0 := by
  simpa using PaidV3.prod h

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma all_price {I : Type} [Fintype I] {P : I → X → Prop} {w : I → ℝ}
    (h : ∀ i, PaidV3 V (fun x => check (P i x)) (w i)) :
    PaidV3 V (fun x => check (∀ i, P i x)) (∑ i, w i) := by
  simpa only [← cast_sign_prod, check_prod] using PaidV3.prod h

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma all_free {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, PaidV3 V (fun x => check (P i x)) 0) :
    PaidV3 V (fun x => check (∀ i, P i x)) 0 := by
  cases nonempty_fintype I
  simpa using all_price V h

variable {b : ℕ} (K : g.Keys f b)
    (Y : X → g.Rolls f)
    (hy : ∀ i a t, V.Has (g.pos (g.ends a t)) (fun x => Y x i a t))
include hy

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma tie_price (i : Slot f) (a : g.Edge) :
    PaidV3 V (fun x => check (Tied (K i) (Y x i) a))
      (((K i).width a).val * dist (g.pos (g.ends a false)) (g.pos (g.ends a true))) := by
  let w := ((K i).width a).val
  let word (t : Bool) (x : X) : Bits w :=
    fun j => Y x i a t ⟨j.val, by omega⟩
  have r (t) : V.Has (g.pos (g.ends a t)) (word t) := by
    intro x y e
    unfold word
    funext j; exact congrFun (hy i a t e) _
  have charge := paidEq _ _ (r false) (r true)
  rw [show Nat.clog 2 (Nat.card (Bits w)) = w by
    rw [Bits, Nat.card_fun, Nat.card_fin, show Nat.card Bool = 2 by simp,
      Nat.clog_pow _ _ (by decide : 1 < 2)], mul_comm] at charge
  refine charge.congr fun x => ?_
  have eq : word false x = word true x ↔ Tied (K i) (Y x i) a :=
    ⟨fun e j h => congrFun e ⟨_, h⟩, fun h => funext fun j => h _ j.isLt⟩
  simp only [check_cast, eq]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma frames_price :
    PaidV3 V (fun x => check (g.Frames f K (Y x))) (∑ i, g.movement (K i)) := by
  apply all_price
  intro i
  apply all_price
  intro a
  apply (tie_price g f V K Y hy i _).mono
  gcongr
  exact g.fare_mark ..

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma links_free :
    PaidV3 V (fun x => check (∀ t, g.Links f K (Y x) t)) 0 := by
  apply all_free
  intro t
  apply all_free
  intro i
  apply all_free
  intro a
  apply (tie_price g f V K Y hy i _).mono
  rw [show g.pos (g.ends (g.link t a) false) = g.pos (g.ends (g.link t a) true) from rfl,
    dist_self, mul_zero]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma panel_price {D : Type} (l : g.Layer f D b)
    (z : X → l.Assign) (hz : ∀ i a t,
      V.Has (g.pos ((l.r i).edge a t)) (fun x => z x i a t)) :
    PaidV3 V (fun x => l.panel (z x) K (Y x)) (∑ i, g.movement (K i)) := by
  simp only [Layer.panel, SignType.coe_mul, cast_sign_prod]
  rw [← zero_add (∑ i, g.movement (K i)), ← add_zero (0 + _)]
  refine PaidV3.mul (PaidV3.mul ?_ (frames_price g f V K Y hy)) (links_free g f V K Y hy)
  apply PaidV3.mul_left
  apply product_free
  intro s
  apply product_free
  intro i
  apply PaidV3.here (g.pos s)
  intro x x' r
  apply congrArg (fun z : SignType => (z : ℚ))
  apply signet_local
  · rintro a t rfl; exact hz _ _ _ r
  · rintro a t rfl; exact hy _ _ _ r

end Panel

variable (π : Perm f)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma see₁ (i : Slot f) (a : Demand₁ c.k) (t : Bool) :
    (boxView g.layout f).Has (g.pos ((g.order₁ f).edge a t))
      (fun x => g.pins₁ f x π i a t) := by
  intro x y r
  cases a with
  | inl a =>
    have eq : x.1 = y.1 := r.1 g.F.mark_center
    cases t
    · exact congrArg (fun c => c.src i) eq
    · exact congrArg (fun c => c.tgt (π i)) eq
  | inr a =>
    have eq : x.2 (!t, a.2) = y.2 (!t, a.2) := r.2 _ (g.pos_rail g.first a t)
    funext j
    exact congrFun eq _

variable (K : g.Book₁ f) (H : g.Book₂ f)

/- Phase 2 pins local. In particular a diagonal endpoint
coincides with the bridge endpoint used. -/
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma see₂ (i : Slot f) (a : g.Demand₂) (t : Bool) :
    ((boxView g.layout f).prod (g.rollView f)).Has
      (g.pos (((g.inner f K).r i).edge a t))
      (fun x => g.pins₂ f x.1 π K x.2 i a t) := by
  intro x y r
  rcases a with ⟨a, j⟩ | ⟨j, a⟩
  · let u := (g.step f π K ^ j.val) i
    have eq : x.2 u (g.bridge a) t = y.2 u (g.bridge a) t := r.2 _ _ _ rfl
    funext b
    exact congrArg (fun z => g.frag f (K u) a j z b.val) eq
  · have eq : x.1.2 (!t, a.2) = y.1.2 (!t, a.2) := r.1.2 _ (g.pos_rail j a t)
    funext b
    exact congrFun eq _

/- Sum over endpoint guesses already with both phases, paying movement. -/
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma raw_price : PaidV3 (boxView g.layout f)
    (fun x => g.raw f x π K H) (g.moves f K H) := by
  have p : PaidV3 (((boxView g.layout f).prod (g.rollView f)).prod (g.rollView f))
      (fun x => g.ink f x.1.1 π K H x.1.2 x.2) (g.moves f K H) := by
    simp only [ink, moves, SignType.coe_mul]
    apply PaidV3.mul
    · refine panel_price g f _ K _ ?_ _ _ ?_
      · exact fun _ _ _ _ _ r => r.1.2 _ _ _ rfl
      · exact fun i a t _ _ r => see₁ g f π i a t r.1.1
    · refine panel_price g f _ H _ ?_ _ _ ?_
      · exact fun _ _ _ _ _ r => r.2 _ _ _ rfl
      · exact fun i a t _ _ r => see₂ g f π K i a t r.1
  exact (g.hide f).free ((g.hide f).free p)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma raw_zero (inv : ¬ (g.Valid₁ f K ∧ g.Valid₂ f K H)) (x) :
    g.raw f x π K H = 0 := by
  rcases not_and_or.mp inv with i | i
  · simp [raw, ink, fun z Y => (g.outer f).panel_zero z K Y i]
  · simp [raw, ink, fun z Z => (g.inner f K).panel_zero z H Z i]

/- Insert permutation and score tests. Enforcing the score allows
pricing at the target purse bound. -/
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma insert_price (s : BoxScore f) : PaidV3 (boxView g.layout f)
    (fun x => if g.Matches f x π ∧ s = g.score f K H then g.raw f x π K H else 0)
    (g.purse f s) := by
  by_cases v : g.Valid₁ f K ∧ g.Valid₂ f K H
  · by_cases eq : s = g.score f K H
    · subst s
      have t : PaidV3 (boxView g.layout f) (fun x => if g.Matches f x π then 1 else 0) 0 := by
        apply PaidV3.here 0
        intro x y r
        simp [Matches, show x.1 = y.1 from r.1 rfl]
        split <;> simp_all
      apply PaidV3.mono _ (g.moves_le f K H v.1 v.2)
      simpa [ite_mul] using t.mul (g.raw_price f π K H)
    · simp [eq, PaidV3.zero]
  · simp [g.raw_zero f π K H v, PaidV3.zero]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma rad (q) (h : q ∈ (boxView g.layout f).supp) :
    dist q 0 ≤ g.layout.M := by
  rw [dist_zero_right]
  obtain ⟨x, y, r⟩ := h
  by_contra! far
  apply r
  constructor
  · rintro rfl
    rw [norm_zero] at far
    exact False.elim ((not_lt_of_ge (by positivity)) far)
  · rintro t rfl
    rw [Layout.contact, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at far
    rcases t with ⟨b, j⟩
    have h : ‖poleV3 (b,j)‖ = 1 := by cases b <;> simp [poleV3]
    rw [h, mul_one] at far
    exact False.elim (lt_irrefl _ far)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma tax : (8 * (c.k : ℝ) * g.layout.M) *
    Nat.clog 2 (Nat.card (Perm f × g.Book₁ f × g.Book₂ f)) ≤ f.hop := by
  have pi : Nat.card (Perm f) ≤ 2 ^ width (Slot f → Slot f) :=
    (Nat.card_le_card_of_injective (fun π : Perm f => (π : Slot f → Slot f))
      DFunLike.coe_injective).trans (Bus.card _)
  have kS := g.P_k.trans (g.P_upper.trans (r0_S c))
  have mS := g.layout.M_le.trans (r0_S c)
  have hs : 1024 ≤ c.S := (r0_large c).trans (r0_S c)
  have ds' : 0 < c.S := by omega
  have sd : c.S ≤ f.d := by
    refine le_trans ?_ f.d_low
    rw [c.s_eq]
    exact Nat.lt_two_pow_self.le
  have hd : 1 ≤ f.d := by omega
  have ha : width (Slot f → Slot f) = f.b * f.d := by
    change width (Fin f.b → Fin f.b) = f.b * f.d
    rw [width_fun, Nat.card_fin, width_fin, f.b_eq, Nat.clog_pow _ _ (by decide : 1 < 2)]
  have hlog : Nat.clog 2 (Nat.card (Perm f × g.Book₁ f × g.Book₂ f)) ≤
      f.b * f.d + (f.b * c.S ^ 30 + f.b * c.S ^ 30) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.card_prod, Nat.card_prod, pow_add, pow_add, ← ha]
    exact Nat.mul_le_mul pi (Nat.mul_le_mul
      ((Bus.card _).trans (expLe (g.width_book₁ f)))
      ((Bus.card _).trans (expLe (g.width_book₂ f))))
  have hcost : f.b * f.d + (f.b * c.S ^ 30 + f.b * c.S ^ 30) ≤
      3 * f.b * f.d * c.S ^ 30 := by
    have a := Nat.le_mul_of_pos_right (f.b * f.d) (pow_pos ds' 30)
    have b := Nat.mul_le_mul_right (c.S ^ 30) (Nat.le_mul_of_pos_right f.b hd)
    rw [mul_assoc 3, mul_assoc 3]
    omega
  norm_cast
  calc
    _ ≤ (8 * c.S * c.S) * (3 * f.b * f.d * c.S ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ kS) mS) (hlog.trans hcost)
    _ = f.b * (f.d * (24 * c.S ^ 32)) := by ring
    _ ≤ f.b * (f.d * (c.S * c.S ^ 32)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    _ ≤ f.hop := by
      rw [Focus.hop, f.w_eq, ← pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (show c.S ≤ c.s by rw [c.s_eq]; exact Nat.lt_two_pow_self.le) _).trans
          (Nat.pow_le_pow_right c.s_pos (by rw [shield_eq]; decide))))

-- Mix over the two books and permutation.
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem price (s : BoxScore f) :
    PaidV3 (boxView g.layout f) (g.coeff f s)
      (2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f + 128 * f.hop +
        toll c * (ticks s.meter : ℝ) - s.room.val * (f.hop : ℝ)) := by
  have h := PaidV3.mix _
    (fun p : Perm f × g.Book₁ f × g.Book₂ f =>
      g.insert_price f p.1 p.2.1 p.2.2 s)
    0 _ (by positivity) (rad g f)
  simp only [Fintype.sum_prod_type] at h
  apply h.mono
  unfold purse
  linarith [tax g f]

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
