import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

open Conjectures.Bsd.RcBalletMega.Cash

namespace CashSound
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma dual (ρ : ℕ → K) (hyps : List Proof.Fact) (weights : List ℚ)
    (hw : ∀ w ∈ weights, 0 ≤ w) (hf : ∀ f ∈ hyps, Proof.Fact.HoldsAt ρ f) :
    0 ≤ (List.zipWith (fun w f => (w : K) * Proof.Vec.eval ρ f.vec) weights hyps).sum := by
  induction weights generalizing hyps with
  | nil => simp
  | cons w ws ih =>
    cases hyps with
    | nil => simp
    | cons f fs =>
      have hp := hf f (by simp)
      have hv : 0 ≤ f.vec.eval ρ := by
        unfold Proof.Fact.HoldsAt at hp
        cases h : f.kind <;> simp [h,Proof.Holds] at hp
        · exact hp.ge
        · exact hp.le
        · exact hp
      exact add_nonneg (mul_nonneg (show (0 : K) ≤ (w : K) by exact_mod_cast hw w (by simp)) hv)
        (ih fs (fun x hx => hw x (by simp [hx])) (fun x hx => hf x (by simp [hx])))

variable [DecidableLT K]

lemma table (x y : K) :
    ((L.Product.left.obs x &&& L.Product.right.obs y) &&& L.Product.out.obs (x*y)) ≠ 0 := by
  rcases lt_trichotomy 0 x with hx|hx|hx <;>
    rcases lt_trichotomy 0 y with hy|hy|hy <;>
    simp only [L.Row.obs] <;> split_ifs <;> first | decide | nlinarith

lemma obs {x : K} {a : ℕ} (r : L.Row) (h : L.D x a) (i : ℕ)
    (hi : (r.obs x).testBit i = true) : (r.casesFor a).testBit i = true := by
  unfold L.D L.sn at h
  unfold L.Row.obs at hi
  unfold L.Row.casesFor
  split_ifs at h hi <;> simp only [h, if_true, Nat.testBit_lor] <;>
    simp [hi]

lemma feasible {x y t : K} (ht : Proof.MulOK x y t) (a b c : ℕ)
    (ha : L.D x a) (hb : L.D y b) (hc : L.D t c)
    (hz : (((L.Product.left.casesFor a &&& L.Product.right.casesFor b) &&&
        L.Product.out.casesFor c) == 0) = true) : False := by
  unfold Proof.MulOK at ht
  subst t
  apply table x y
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun n : ℕ => n.testBit i) (beq_iff_eq.mp hz)
  simp only [Nat.testBit_land] at h ⊢
  by_contra he
  have ta : (L.Product.left.obs x).testBit i = true := by grind
  have tb : (L.Product.right.obs y).testBit i = true := by grind
  have tc : (L.Product.out.obs (x*y)).testBit i = true := by grind
  rw [obs _ ha i ta,obs _ hb i tb,obs _ hc i tc] at h
  simp at h

end CashSound

theorem Conjectures.Bsd.RcBalletMegaCashLogMaskLp : (
Conjectures.Bsd.RcBalletMega.Targets.CashLogMaskBoxSoundness
) := by
  refine ⟨?_,?_,?_⟩
  · intro K _ _ _ _ _
    refine ⟨L.Law.zero,L.Law.one,?_,?_,?_,?_,?_⟩
    · intro x y l hl e
      unfold Proof.AddOK at e
      have : y = -x := by linear_combination e
      rw [this]
      exact (L.Law.neg x).trans hl
    · intro x l m d hl hm hd
      change d = 0
      have he : l = m := Eq.trans (Eq.symm hl) hm
      exact add_right_cancel (b := m) (show d+m = 0+m by rw [zero_add]; exact Eq.trans hd he)
    · intro x y t l m n s d hx hy ht hxy hls hnd
      change t = 0 ∨ d = 0
      by_cases ht' : t = 0
      · exact Or.inl ht'
      right
      change x*y = t at hxy
      subst t
      obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp ht'
      change d+s = n at hnd
      have e : n = s := (Eq.symm ht).trans ((L.Law.prod _ _ h1 h2).trans
        ((congrArg₂ (· + ·) hx hy).trans hls))
      exact add_right_cancel (show d+s = 0+s by rw [zero_add]; exact hnd.trans e)
    · intro x t l n s d hx ht hxt hls hnd
      change d = 0
      change d+s = n at hnd
      change x*x = t at hxt
      subst t
      have e : L.Law.log (x*x) = L.Law.log x + L.Law.log x := by
        by_cases h : x = 0
        · simp [h,L.Law.zero]
        · exact L.Law.prod _ _ h h
      have en : n = s := (Eq.symm ht).trans (e.trans ((congrArg₂ (· + ·) hx hx).trans hls))
      exact add_right_cancel (show d+s = 0+s by rw [zero_add]; exact hnd.trans en)
    · intro x l h hd hl
      have hz : x = 0 := by
        unfold L.D L.sn at hd
        split_ifs at hd <;> first | contradiction | linarith
      subst x
      have : l = 0 := (Eq.symm h).trans L.Law.zero
      rw [this] at hl
      simp [L.D,L.sn] at hl
      contradiction
  · intro K _ _ _ _
    refine ⟨?_,?_,?_,?_,?_,CashSound.table,?_,?_⟩
    · intro x
      unfold L.D L.sn
      split_ifs <;> decide
    · intro x
      simp [L.D]
    · intro x a b h h1
      have e := congrArg (fun c : ℕ => c.testBit (L.sn x)) (beq_iff_eq.mp h)
      unfold L.D at *
      simp [Nat.testBit_land,h1] at e
      exact e
    · intro x a b ha hb
      unfold L.D at *
      simp [Nat.testBit_land,ha,hb]
    · intro k x
      rcases lt_trichotomy 0 x with hp|he|hn
      · cases k <;> simp [Proof.Holds,L.D,L.maskOf,L.sn,hp,hp.le,hp.ne'] <;> decide
      · subst x
        cases k <;> simp [Proof.Holds,L.D,L.maskOf,L.sn] <;> decide
      · cases k <;> simp [Proof.Holds,L.D,L.maskOf,L.sn,hn,hn.not_gt,hn.not_ge,hn.ne] <;> decide
    · intro x y t h
      exact CashSound.feasible h
    · intro ρ fs w h hf
      exact h.2.2.not_ge (CashSound.dual ρ fs w h.2.1 hf)
  · exact ⟨fun _ _ hx hy => Real.log_le_log hx hy,
      by linarith [Real.log_two_gt_d9],by linarith [Real.log_two_lt_d9],
      fun n => Real.log_pow _ _⟩
