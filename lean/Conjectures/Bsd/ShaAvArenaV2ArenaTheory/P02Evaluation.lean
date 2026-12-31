import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P01Law
import Conjectures.Bsd.ShaAvJetsComplete.M10cOpCoeff
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P014
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ArenaTransport
open Filter

abbrev Mat (T K G : Type) [Field K] := Matrix T T (MonoidAlgebra K G)

namespace L

open Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel Pas
open GermKit hiding G
variable {I : Type} {x : LG I} {S A : Obj.{0}} {T U : I → Type}

theorem Typed.obj₁ (h : Typed x S T) (f : Type → Type) :
    Typed x (NSA.obj₁ f S) (fun i => f (T i)) := by
  unfold Typed NSA.obj₁
  rw [Obj.token_ofToken, show S.token = _ from h, map_comp]

theorem Typed.obj₂ (h : Typed x S T) (k : Typed x A U) (f : Type → Type → Type) :
    Typed x (NSA.obj₂ f S A) (fun i => f (T i) (U i)) := by
  unfold Typed NSA.obj₂
  rw [Obj.token_ofToken, show S.token = _ from h, show A.token = _ from k, map₂_comp]

theorem Typed.hp (h : Typed x S T) (k : Typed x A U) :
    Typed x (HP S A) (fun i => Port (T i) (U i)) := h.obj₂ k Port

theorem Typed.prod (h : Typed x S T) (k : Typed x A U) :
    Typed x (ProdObj S A) (fun i => T i × U i) := h.obj₂ k Prod

theorem Typed.arr (h : Typed x S T) (k : Typed x A U) :
    Typed x (Arr S A) (fun i => T i → U i) := h.obj₂ k fun α β => α → β

theorem Typed.idxF (h : Typed x S T) [hS : HIdx S] [∀ i, Fintype (T i)] :
    Val x hS.idxFin (T := fun i => Fintype (T i)) (fun _ => inferInstance) :=
  (h.obj₁ Fintype).onlyVal _ _

theorem Typed.idxD (h : Typed x S T) [hS : HIdx S] [∀ i, DecidableEq (T i)] :
    Val x hS.idxDec (T := fun i => DecidableEq (T i)) (fun _ => inferInstance) :=
  (h.obj₁ DecidableEq).onlyVal _ _

theorem Typed.card (h : Typed x S T) : Scalar x (hcard S) (fun i => Nat.card (T i)) := by
  unfold Scalar hcard
  rw [Equiv.apply_symm_apply, show S.token = _ from h, map_comp]

theorem Scalar.fin {n : Hy ℕ} {v : I → ℕ} (hn : Scalar x n v) :
    Typed x (HFin n) (fun i => Fin (v i)) := by
  unfold Typed HFin
  rw [Obj.token_ofToken, show germEquiv _ n = _ from hn, map_comp]

theorem Typed.op (h : Typed x S T) (K G : Type) [Field K] :
    Typed x (opObj S K G) (fun i => Mat (T i) K G) :=
  h.obj₂ h (fun a b => Matrix a b (MonoidAlgebra K G))

abbrev MV (x : LG I) (T : I → Type) {K G : Type} [Field K]
    (M : Op S K G) (v : ∀ i, Mat (T i) K G) :=
  Val x M (T := fun i => Mat (T i) K G) v

theorem Scalar.map {α β : Type} {a : Hy α} {v : I → α} (h : Scalar x a v) (f : α → β) :
    Scalar x (hyMap f a) (fun i => f (v i)) := by
  unfold Scalar hyMap
  rw [Equiv.apply_symm_apply, show germEquiv _ a = _ from h, map_comp]

theorem Scalar.map₂ {α β γ : Type} {a : Hy α} {v : I → α} {b : Hy β} {w : I → β}
    (h : Scalar x a v) (k : Scalar x b w) (f : α → β → γ) :
    Scalar x (hyMap₂ f a b) (fun i => f (v i) (w i)) := by
  unfold Scalar hyMap₂
  rw [Equiv.apply_symm_apply, show germEquiv _ a = _ from h, show germEquiv _ b = _ from k, map₂_comp]

end L
end ArenaTransport

end

noncomputable section
namespace ArenaTransport.R
open Filter OAI.NumberTheory.RankCircuits NSA ShelfModel
open GermKit hiding G
variable {I : Type} {x : RG I} {S A : Obj.{0}} {T U : I → Type}
variable {j : Stage} {f : Sample → I}

theorem Typed.rep (h : Typed (g j f) S T) : Rep j S (fun t => T (f t)) :=
  rep_obj.mpr h.germ

theorem Val.rep {a : S} {v : ∀ i, T i} (h : Val (g j f) a v) :
    Rep j a (α := fun t => T (f t)) (fun t => v (f t)) := h.pay

theorem Scalar.rep {α : Type} {a : Hy α} {v : I → α} (h : Scalar (g j f) a v) :
    Rep j a (fun t => v (f t)) := rep_hy.mpr h.germ

theorem Typed.of_rep (h : Rep j S (fun t => T (f t))) : Typed (g j f) S T :=
  rep_obj.mp h

theorem Val.of_rep {a : S} {v : ∀ i, T i}
    (h : Rep j a (α := fun t => T (f t)) (fun t => v (f t))) : Val (g j f) a v := h

theorem Scalar.of_rep {α : Type} {a : Hy α} {v : I → α}
    (h : Rep j a (fun t => v (f t))) : Scalar (g j f) a v := rep_hy.mp h

theorem of_tr {P : Prop} {q : I → Prop} (h : Transfer.Tr j P (fun t => q (f t))) :
    P ↔ ∀ᶠ i in (law (g j f) : Filter I), q i := h

theorem Typed.prod (h : Typed x S T) (k : Typed x A U) :
    Typed x (ProdObj S A) (fun i => T i × U i) := by
  obtain ⟨s,a,rfl⟩ := g_surj _ x
  apply Typed.of_rep
  exact rep_prod h.rep k.rep

theorem Typed.arr (h : Typed x S T) (k : Typed x A U) :
    Typed x (Arr S A) (fun i => T i → U i) := by
  obtain ⟨s,a,rfl⟩ := g_surj _ x
  apply Typed.of_rep
  exact rep_arr h.rep k.rep

theorem Typed.fint (h : Typed x S T) :
    Typed x (FintObj S) (fun i => Fintype (T i)) := by
  obtain ⟨s,a,rfl⟩ := g_surj _ x
  apply Typed.of_rep
  exact rep_FintObj h.rep

theorem Typed.decEq (h : Typed x S T) :
    Typed x (DecEqObj S) (fun i => DecidableEq (T i)) := by
  obtain ⟨s,a,rfl⟩ := g_surj _ x
  apply Typed.of_rep
  exact rep_DecEqObj h.rep

theorem Typed.idxF (h : Typed x S T) [hS : HIdx S] [∀ i, Fintype (T i)] :
    Val x hS.idxFin (T := fun i => Fintype (T i)) (fun _ => inferInstance) :=
  h.fint.onlyVal _ _

theorem Typed.idxD (h : Typed x S T) [hS : HIdx S] [∀ i, DecidableEq (T i)] :
    Val x hS.idxDec (T := fun i => DecidableEq (T i)) (fun _ => inferInstance) :=
  h.decEq.onlyVal _ _

theorem Typed.card (h : Typed x S T) : Scalar x (hcard S) (fun i => Nat.card (T i)) := by
  obtain ⟨s,a,rfl⟩ := g_surj _ x
  apply Scalar.of_rep
  exact rep_hcard h.rep

theorem Scalar.fin {n : Hy ℕ} {v : I → ℕ} (hn : Scalar x n v) :
    Typed x (HFin n) (fun i => Fin (v i)) := by
  obtain ⟨s,a,rfl⟩ := g_surj _ x
  apply Typed.of_rep
  exact rep_hfin hn.rep

theorem Val.hval {n : Hy ℕ} {v : I → ℕ} {r : HFin n} {w : ∀ i, Fin (v i)}
    (hn : Scalar x n v) (h : Val x r (T := fun i => Fin (v i)) w) :
    Scalar x (NSA.hval r) (fun i => (w i).val) := by
  obtain ⟨s,a,rfl⟩ := g_surj _ x
  apply Scalar.of_rep
  exact rep_hval hn.rep h.rep

end ArenaTransport.R

end

noncomputable section
namespace ArenaTransport
open Filter

namespace L
open Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel
open GermKit hiding G
variable {I : Type} {x : LG I}

theorem Scalar.le {α : Type} [LE α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    a ≤ b ↔ ∀ᶠ i in (law x : Filter I), v i ≤ w i := by
  obtain ⟨j,t,rfl⟩ := g_surj _ x
  have ha : a = NSA.germ j (fun s => v (t s)) := (germEquiv α).eq_symm_apply.mpr h.germ
  have hb : b = NSA.germ j (fun s => w (t s)) := (germEquiv α).eq_symm_apply.mpr k.germ
  subst a b
  exact hyPred₂_iff (· ≤ ·) (j := j) (x := fun s => v (t s)) (y := fun s => w (t s))

theorem Scalar.lt {α : Type} [LT α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    a < b ↔ ∀ᶠ i in (law x : Filter I), v i < w i := by
  obtain ⟨j,t,rfl⟩ := g_surj _ x
  have ha : a = NSA.germ j (fun s => v (t s)) := (germEquiv α).eq_symm_apply.mpr h.germ
  have hb : b = NSA.germ j (fun s => w (t s)) := (germEquiv α).eq_symm_apply.mpr k.germ
  subst a b
  exact hyPred₂_iff (· < ·) (j := j) (x := fun s => v (t s)) (y := fun s => w (t s))

theorem Scalar.add {α : Type} [Add α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    Scalar x (a + b) (fun i => v i + w i) := h.map₂ k (· + ·)

theorem Scalar.sub {α : Type} [Sub α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    Scalar x (a - b) (fun i => v i - w i) := h.map₂ k (· - ·)

theorem Scalar.mul {α : Type} [Mul α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    Scalar x (a * b) (fun i => v i * w i) := h.map₂ k (· * ·)

theorem Scalar.div {α : Type} [Div α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    Scalar x (a / b) (fun i => v i / w i) := h.map₂ k (· / ·)

theorem Scalar.pow {α : Type} [CommSemiring α] {a : Hy α} {v : I → α}
    (h : Scalar x a v) (n : ℕ) : Scalar x (a ^ n) (fun i => v i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Scalar.fixed x (1 : α)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem Scalar.abs {a : Hy ℝ} {v : I → ℝ} (h : Scalar x a v) :
    Scalar x |a| (fun i => |v i|) := by
  simp only [abs_eq_max_neg]
  exact h.map₂ (h.map Neg.neg) max

theorem Scalar.nreal {a : Hy ℕ} {v : I → ℕ} (h : Scalar x a v) :
    Scalar x (hnatToReal a) (fun i => (v i : ℝ)) := h.map (fun n : ℕ => (n : ℝ))

theorem Scalar.ireal {a : Hy ℤ} {v : I → ℤ} (h : Scalar x a v) :
    Scalar x (hintToReal a) (fun i => (v i : ℝ)) := h.map (fun n : ℤ => (n : ℝ))

theorem Scalar.log {a : Hy ℝ} {v : I → ℝ} (h : Scalar x a v) :
    Scalar x (hlog a) (fun i => Real.log (v i)) := h.map Real.log

theorem Scalar.testGrow {a b : Hy ℝ} {v w : I → ℝ} (ha : Scalar x a v) (hb : Scalar x b w)
    (n : ℕ) :
    |a| ≤ (max 2 |(2 : Hy ℝ)|) ^ n * |b| ↔
    ∀ᶠ i in (law x : Filter I), |v i| ≤ max 2 |(2 : ℝ)| ^ n * |w i| := by
  have ht : Scalar x (2 : Hy ℝ) (fun _ => (2 : ℝ)) := Scalar.fixed x (2 : ℝ)
  exact ha.abs.le (((ht.map₂ ht.abs max).pow n).mul hb.abs)

theorem Scalar.grow {a b : Hy ℝ} {v w : I → ℝ} (ha : Scalar x a v) (hb : Scalar x b w) :
    Growth.Grow 2 a b ↔
    ∃ n : ℕ, ∀ᶠ i in (law x : Filter I), |v i| ≤ max 2 |(2 : ℝ)| ^ n * |w i| :=
  exists_congr fun n => ha.testGrow hb n

theorem Scalar.much {a b : Hy ℝ} {v w : I → ℝ} (ha : Scalar x a v) (hb : Scalar x b w) :
    Growth.Much 2 a b ↔
    ∀ n : ℕ, ∀ᶠ i in (law x : Filter I), ¬ |w i| ≤ max 2 |(2 : ℝ)| ^ n * |v i| := by
  rw [Growth.Much, hb.grow ha, not_exists]
  exact forall_congr' fun _ => by
    exact Filter.not_eventually.trans Ultrafilter.frequently_iff_eventually

theorem Scalar.hasSt {a : Hy ℝ} {v : I → ℝ} (ha : Scalar x a v) (r : ℝ) :
    HasSt a r ↔ ∀ n : ℕ, ∀ᶠ i in (law x : Filter I),
       ¬ |(1 : ℝ)| ≤ max 2 |(2 : ℝ)| ^ n * |v i - r| :=
  (ha.sub (Scalar.fixed x r)).much (Scalar.fixed x (1 : ℝ))

end L

namespace R
open OAI.NumberTheory.RankCircuits NSA ShelfModel
open GermKit hiding G
variable {I : Type} {x : RG I}
theorem Scalar.map {α β : Type} {a : Hy α} {v : I → α} (h : Scalar x a v) (f : α → β) :
    Scalar x (Lift.map f a) (fun i => f (v i)) := by
  unfold Scalar Lift.map
  rw [Equiv.apply_symm_apply, show germEquiv _ a = _ from h, map_comp]

theorem Scalar.map₂ {α β γ : Type} {a : Hy α} {v : I → α} {b : Hy β} {w : I → β}
    (h : Scalar x a v) (k : Scalar x b w) (f : α → β → γ) :
    Scalar x (Lift.map₂ f a b) (fun i => f (v i) (w i)) := by
  unfold Scalar Lift.map₂
  rw [Equiv.apply_symm_apply, show germEquiv _ a = _ from h, show germEquiv _ b = _ from k, map₂_comp]


theorem Scalar.le {α : Type} [LE α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    a ≤ b ↔ ∀ᶠ i in (law x : Filter I), v i ≤ w i := by
  obtain ⟨j,t,rfl⟩ := g_surj _ x
  exact rep_truth (Lift.rep_map₂ (· ≤ ·) h.rep k.rep)

theorem Scalar.lt {α : Type} [LT α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    a < b ↔ ∀ᶠ i in (law x : Filter I), v i < w i := by
  obtain ⟨j,t,rfl⟩ := g_surj _ x
  exact rep_truth (Lift.rep_map₂ (· < ·) h.rep k.rep)

theorem Scalar.add {α : Type} [Add α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    Scalar x (a + b) (fun i => v i + w i) := h.map₂ k (· + ·)

theorem Scalar.sub {α : Type} [Sub α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    Scalar x (a - b) (fun i => v i - w i) := h.map₂ k (· - ·)

theorem Scalar.mul {α : Type} [Mul α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    Scalar x (a * b) (fun i => v i * w i) := h.map₂ k (· * ·)

theorem Scalar.div {α : Type} [Div α] {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    Scalar x (a / b) (fun i => v i / w i) := h.map₂ k (· / ·)

theorem Scalar.pow {α : Type} [CommSemiring α] {a : Hy α} {v : I → α}
    (h : Scalar x a v) (n : ℕ) : Scalar x (a ^ n) (fun i => v i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Scalar.fixed x (1 : α)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem Scalar.abs {a : Hy ℝ} {v : I → ℝ} (h : Scalar x a v) :
    Scalar x |a| (fun i => |v i|) := by
  simp only [abs_eq_max_neg]
  exact h.map₂ (h.map Neg.neg) max

theorem Scalar.nreal {a : Hy ℕ} {v : I → ℕ} (h : Scalar x a v) :
    Scalar x (hnatCast (α := ℝ) a) (fun i => (v i : ℝ)) := h.map (fun n : ℕ => (n : ℝ))

theorem Scalar.ireal {a : Hy ℤ} {v : I → ℤ} (h : Scalar x a v) :
    Scalar x (hintCast (α := ℝ) a) (fun i => (v i : ℝ)) := h.map (fun n : ℤ => (n : ℝ))

theorem Scalar.log {a : Hy ℝ} {v : I → ℝ} (h : Scalar x a v) :
    Scalar x (hlog a) (fun i => Real.log (v i)) := h.map Real.log

theorem Scalar.testGrow {a b : Hy ℝ} {v w : I → ℝ} (ha : Scalar x a v) (hb : Scalar x b w)
    (n : ℕ) :
    |a| ≤ (max 2 |(2 : Hy ℝ)|) ^ n * |b| ↔
    ∀ᶠ i in (law x : Filter I), |v i| ≤ max 2 |(2 : ℝ)| ^ n * |w i| := by
  have ht : Scalar x (2 : Hy ℝ) (fun _ => (2 : ℝ)) := Scalar.fixed x (2 : ℝ)
  exact ha.abs.le (((ht.map₂ ht.abs max).pow n).mul hb.abs)

theorem Scalar.grow {a b : Hy ℝ} {v w : I → ℝ} (ha : Scalar x a v) (hb : Scalar x b w) :
    Growth.Grow 2 a b ↔
    ∃ n : ℕ, ∀ᶠ i in (law x : Filter I), |v i| ≤ max 2 |(2 : ℝ)| ^ n * |w i| :=
  exists_congr fun n => ha.testGrow hb n

theorem Scalar.much {a b : Hy ℝ} {v w : I → ℝ} (ha : Scalar x a v) (hb : Scalar x b w) :
    Growth.Much 2 a b ↔
    ∀ n : ℕ, ∀ᶠ i in (law x : Filter I), ¬ |w i| ≤ max 2 |(2 : ℝ)| ^ n * |v i| := by
  rw [Growth.Much, hb.grow ha, not_exists]
  exact forall_congr' fun _ => by
    exact Filter.not_eventually.trans Ultrafilter.frequently_iff_eventually

theorem Scalar.hasSt {a : Hy ℝ} {v : I → ℝ} (ha : Scalar x a v) (r : ℝ) :
    HasSt a r ↔ ∀ n : ℕ, ∀ᶠ i in (law x : Filter I),
       ¬ |(1 : ℝ)| ≤ max 2 |(2 : ℝ)| ^ n * |v i - r| :=
  (ha.sub (Scalar.fixed x r)).much (Scalar.fixed x (1 : ℝ))

end R

end ArenaTransport

end

noncomputable section
namespace ArenaTransport
open Filter OAI.NumberTheory.RankCircuits
abbrev LH := Conjectures.Bsd.ShaAvArenaV2.NSA.Hy
abbrev RH := OAI.NumberTheory.RankCircuits.NSA.Hy

namespace Push
variable {I α : Type} {x : LG I}

theorem tests {A : Type*} [Countable A] {q : A → I → Prop}
    (h : ∀ a, ∀ᶠ i in (L.law x : Filter I), q a i) :
    Push x (fun y => ∀ a, ∀ᶠ i in (R.law y : Filter I), q a i) :=
  Push.all (x := x) (A := A) (U := fun a (y : RG I) => ∀ᶠ i in (R.law y : Filter I), q a i) fun a => test (h a)

theorem scalar_eq {a b : LH α} {v w : I → α} (ha : L.Scalar x a v)
    (hb : L.Scalar x b w) (e : a = b) :
    Push x (fun y => ∀ c d : RH α, R.Scalar y c v → R.Scalar y d w → c = d) :=
  (test ((ha.eq hb).mp e)).mono fun _ h _ _ hc hd => (hc.eq hd).mpr h

theorem scalar_ne {a b : LH α} {v w : I → α} (ha : L.Scalar x a v)
    (hb : L.Scalar x b w) (e : a ≠ b) :
    Push x (fun y => ∀ c d : RH α, R.Scalar y c v → R.Scalar y d w → c ≠ d) := by
  have ne : ∀ᶠ i in (L.law x : Filter I), v i ≠ w i :=
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp (mt (ha.eq hb).mpr e))
  exact (test ne).mono fun _ h _ _ hc hd e' =>
    ((h.and ((hc.eq hd).mp e')).exists.elim fun _ k => k.1 k.2)

theorem scalar_le [LE α] {a b : LH α} {v w : I → α} (ha : L.Scalar x a v)
    (hb : L.Scalar x b w) (e : a ≤ b) :
    Push x (fun y => ∀ c d : RH α, R.Scalar y c v → R.Scalar y d w → c ≤ d) :=
  (test ((ha.le hb).mp e)).mono fun _ h _ _ hc hd => (hc.le hd).mpr h

theorem grow {a b : LH ℝ} {v w : I → ℝ} (ha : L.Scalar x a v) (hb : L.Scalar x b w)
    (e : Conjectures.Bsd.ShaAvArenaV2.Growth.Grow 2 a b) :
    Push x (fun y => ∀ c d : RH ℝ, R.Scalar y c v → R.Scalar y d w → Growth.Grow 2 c d) := by
  obtain ⟨n,hn⟩ := (ha.grow hb).mp e
  exact (test hn).mono fun _ h _ _ hc hd => (hc.grow hd).mpr ⟨n,h⟩

theorem much {a b : LH ℝ} {v w : I → ℝ} (ha : L.Scalar x a v) (hb : L.Scalar x b w)
    (e : Conjectures.Bsd.ShaAvArenaV2.Growth.Much 2 a b) :
    Push x (fun y => ∀ c d : RH ℝ, R.Scalar y c v → R.Scalar y d w → Growth.Much 2 c d) :=
  (tests ((ha.much hb).mp e)).mono fun _ h _ _ hc hd => (hc.much hd).mpr h

theorem st {a : LH ℝ} {v : I → ℝ} {r : ℝ} (ha : L.Scalar x a v)
    (e : Conjectures.Bsd.ShaAvArenaV2.NSA.HasSt a r) :
    Push x (fun y => ∀ c : RH ℝ, R.Scalar y c v → NSA.HasSt c r) :=
  (tests ((ha.hasSt r).mp e)).mono fun _ h _ hc => (hc.hasSt r).mpr h

theorem st_eq {a : LH ℝ} {v : I → ℝ} {r : ℝ} (ha : L.Scalar x a v)
    (e : Conjectures.Bsd.ShaAvArenaV2.NSA.HasSt a r) :
    Push x (fun y => ∀ c : RH ℝ, R.Scalar y c v → NSA.sts c = r) :=
  (st ha e).mono fun _ h c hc => (h c hc).sts_eq

end Push
end ArenaTransport

end

noncomputable section
namespace ArenaTransport.L
open Filter Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel Pas
open Conjectures.Bsd.ShaAvJetsComplete
open GermKit hiding G
variable {I K G : Type} [Field K] [Group G] {x : LG I} {S A : Obj.{0}} {T U : I → Type}
variable {M N : Op S K G} {v w : ∀ i, Mat (T i) K G}

theorem MV.inflate {p : HP A S} {q : ∀ i, Port (U i) (T i)}
    (hs : Typed x S T) (ha : Typed x A U) (hp : Val x p (T := fun i => Port (U i) (T i)) q)
    (h : MV x T M v) : MV x U (Op.inflate p M) (fun i => (q i).infM (v i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.inflate_pay ha.germ hs.germ hp.pay h.pay

theorem MV.ofMatrix {P : HMatrix S S K} {f : ∀ i, Matrix (T i) (T i) K}
    (hs : Typed x S T) (hp : Val x P (T := fun i => Matrix (T i) (T i) K) f) :
    MV x T (Op.ofMatrix (G := G) P) (fun i => (f i).map (MonoidAlgebra.single (1 : G))) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.ofMatrix_pay hs.germ hp.pay

omit [Group G] in
theorem MV.coeff {a b : S} {t : Hy G} {r s : ∀ i, T i} {u : I → G}
    (hs : Typed x S T) (h : MV x T M v) (ha : Val x a r) (hb : Val x b s)
    (ht : Scalar x t u) : Scalar x (M.coeff a b t) (fun i => (v i (r i) (s i)).coeff (u i)) := by
  obtain ⟨j,f,rfl⟩ := g_surj _ x
  apply Scalar.of_germ
  exact OpAlg.coeff_eq_pay hs.germ h.pay ha.pay hb.pay ht.germ

variable [HIdx S]

theorem MV.zero (hs : Typed x S T) :
    MV x T (0 : Op S K G) (fun _ => 0) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.zero_pay hs.germ

theorem MV.add (hs : Typed x S T) (h : MV x T M v) (k : MV x T N w) :
    MV x T (M + N) (fun i => v i + w i) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.add_pay hs.germ h.pay k.pay

theorem MV.sub (hs : Typed x S T) (h : MV x T M v) (k : MV x T N w) :
    MV x T (M - N) (fun i => v i - w i) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.sub_pay hs.germ h.pay k.pay

variable [∀ i, DecidableEq (T i)]

theorem MV.one (hs : Typed x S T) :
    MV x T (1 : Op S K G) (fun _ => 1) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.one_pay hs.germ hs.idxD.pay

theorem MV.gate (hs : Typed x S T) (b : G) :
    MV x T (Op.gate (S := S) (K := K) b)
      (fun i => Matrix.diagonal (fun _ : T i => MonoidAlgebra.single b (1 : K))) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.gate_pay hs.germ hs.idxD.pay b

theorem MV.scalar {t : Hy K} {u : I → K} (hs : Typed x S T) (ht : Scalar x t u) :
    MV x T (Op.scalar (S := S) (G := G) t)
      (fun i => Matrix.diagonal (fun _ : T i => MonoidAlgebra.single (1 : G) (u i))) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.scalar_pay hs.germ hs.idxD.pay ht.germ

theorem MV.control {p : Arr S (fixed G)} {q : ∀ i, T i → G}
    (hs : Typed x S T) (hp : Val x p (T := fun i => T i → G) q) :
    MV x T (Op.control (K := K) p)
      (fun i => Matrix.diagonal (fun r : T i => MonoidAlgebra.single (q i r) (1 : K))) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.control_pay hs.germ hs.idxD.pay hp.pay

open Classical in
theorem MV.mask {p : IPred S} {q : ∀ i, T i → Prop}
    (hs : Typed x S T) (hp : Val x p (T := fun i => T i → Prop) q) :
    MV x T (Op.mask (K := K) (G := G) p)
      (fun i => Matrix.diagonal (fun r : T i => if q i r then 1 else 0)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.mask_pay hs.germ hs.idxD.pay hp.pay

variable [∀ i, Fintype (T i)]

theorem MV.mul (hs : Typed x S T) (h : MV x T M v) (k : MV x T N w) :
    MV x T (M * N) (fun i => v i * w i) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.mul_pay (M₁ := M) (M₂ := N) (j := j)
    (α := fun k => T (a k)) (mv₁ := fun k => v (a k)) (mv₂ := fun k => w (a k))
    (fv := fun k => inferInstance) (dv := fun k => inferInstance)
    hs.germ hs.idxF.pay hs.idxD.pay h.pay k.pay

end ArenaTransport.L

end

noncomputable section
namespace ArenaTransport
open Filter Conjectures.Bsd.ShaAvCoarseV1

def house {T K G : Type} [Field K] [NumberField K] (v : Mat T K G) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (w : Arch K), ‖w ((v i j).coeff g)‖ ≤ Real.exp c}

namespace L
open Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel Pas
open Conjectures.Bsd.ShaAvJetsComplete
open GermKit hiding G
variable {I K G : Type} [Field K] [Group G] {x : LG I} {S : Obj.{0}} {T : I → Type}
variable {M : Op S K G} {v : ∀ i, Mat (T i) K G}

theorem MV.integral (hs : Typed x S T) (h : MV x T M v) :
    M.Integral ↔ ∀ᶠ i in (law x : Filter I), ∀ r s g, IsIntegral ℤ ((v i r s).coeff g) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.integral_iff_pay (M := M) (α := fun k => T (a k)) (mv := fun k => v (a k)) hs.germ h.pay

theorem MV.integralAt {p : Nat.Primes} (w : FinEmb K p) (hs : Typed x S T) (h : MV x T M v) :
    let _ : Fact p.val.Prime := ⟨p.property⟩
    M.IntegralAt w ↔ ∀ᶠ i in (law x : Filter I), ∀ r s g, ‖w ((v i r s).coeff g)‖ ≤ 1 := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.integralAt_iff_pay (M := M) (α := fun k => T (a k)) (mv := fun k => v (a k)) w hs.germ h.pay

theorem MV.supported (t : Set G) (hs : Typed x S T) (h : MV x T M v) :
    M.Supported t ↔ ∀ᶠ i in (law x : Filter I), ∀ r s g, (v i r s).coeff g ≠ 0 → g ∈ t := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpExt.supported_iff_pay (M := M) (α := fun k => T (a k)) (mv := fun k => v (a k)) t hs.germ h.pay

theorem MV.house [NumberField K] (hs : Typed x S T) (h : MV x T M v) :
    Scalar x M.logHouse (fun i => ArenaTransport.house (v i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Scalar.of_germ
  exact OpExt.logHouse_eq_pay (M := M) (α := fun k => T (a k)) (mv := fun k => v (a k)) hs.germ h.pay

theorem MV.rawRank [HIdx S] [∀ i, Fintype (T i)] (hs : Typed x S T) (h : MV x T M v) :
    Scalar x M.rawRank (fun i => ((v i).map (fun a => a.coeff 1)).rank) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Scalar.of_germ
  exact OpExt.rawRank_eq_pay (M := M) (α := fun k => T (a k)) (mv := fun k => v (a k)) hs.germ hs.idxF.pay h.pay

end L
end ArenaTransport

end
