import Conjectures.TriangleLogSaving.Eg05.Lattice
import Conjectures.TriangleLogSaving.Eg05.Frequency
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

abbrev Core := ℕ × ℕ
abbrev Twin := Core × Core
abbrev Vec := ℕ × ℕ × ℕ

def prod2 (p : Core) := p.1*p.2
def prod3 (p : Core × ℕ) := prod2 p.1 * p.2
def wt (n : ℕ) : ℂ := Real.log n
def wt2 (p : Core) := wt p.1 * wt p.2
def wt3 (p : Core × ℕ) := wt2 p.1 * wt p.2
def wtv (v : Vec) := wt v.1 * wt v.2.1 * wt v.2.2
def wtx (p : Twin) := wt2 p.1 * wt2 p.2

structure Band where
  D : Finset ℕ
  G : Finset ℕ
  F : Finset ℕ

def Band.base (U : Band) := U.D ×ˢ U.G
def Band.terms (U : Band) := U.base ×ˢ U.F

structure Side where
  B : Finset ℕ
  U : Band
  V : Band

def Side.twins (A : Side) := A.U.base ×ˢ A.V.base
def Side.vecs (A : Side) := A.B ×ˢ A.U.F ×ˢ A.V.F
def Side.ds (A : Side) := A.U.D ∪ A.V.D
def Side.gs (A : Side) := A.U.G ∪ A.V.G
def Side.fs (A : Side) := A.U.F ∪ A.V.F
def Side.bs (A : Side) := A.B ∪ A.fs

def base2 (x : Twin) : ℕ × ℕ := (x.1.1,x.2.1)
def drift (α β : ℕ) (x : Twin) : ℤ := ((α*prod2 x.1:ℕ):ℤ) - ((β*prod2 x.2:ℕ):ℤ)
def line (α β : ℕ) (x : Twin) (v : Vec) (h : ℤ) : ℤ :=
  ((α*prod2 x.1:ℕ):ℤ) * v.2.1 - ((β*prod2 x.2:ℕ):ℤ) * v.2.2 - h*v.1

structure Span (M W : ℕ) : Prop where
  wide : 100 ≤ W
  large : W^10 ≤ M
  small_log : Real.log M ≤ W
  tau : ∀ n : ℕ, 0 < n → n ≤ M^6 → n.divisors.card ≤ W

structure Sized (M W p : ℕ) : Prop where
  prime : p.Prime
  lo : M < W*p
  hi : p < M

structure Valid (A : Side) (M W : ℕ) : Prop where
  d : ∀ p ∈ A.ds, Sized M W p
  g : ∀ p ∈ A.gs, Sized M W p
  b : ∀ p ∈ A.bs, Sized M W p
  db : ∀ p ∈ A.ds, ∀ q ∈ A.bs, p ≠ q
  gb : ∀ p ∈ A.gs, ∀ q ∈ A.bs, p ≠ q
  dg : ∀ p ∈ A.ds, ∀ q ∈ A.gs, p ≠ q
  bf : ∀ p ∈ A.B, ∀ q ∈ A.fs, p ≠ q
  narrow : ∃ B ≤ M, ∀ p ∈ A.bs, B < 2*p ∧ p ≤ B

structure Fit (U : Band) (M W : ℕ) : Prop where
  d : ∀ p ∈ U.D, Sized M W p
  g : ∀ p ∈ U.G, Sized M W p
  f : ∀ p ∈ U.F, Sized M W p
  df : ∀ p ∈ U.D, ∀ q ∈ U.F, p ≠ q
  gf : ∀ p ∈ U.G, ∀ q ∈ U.F, p ≠ q
  dg : ∀ p ∈ U.D, ∀ q ∈ U.G, p ≠ q

variable {M W p q : ℕ} {A : Side} {U : Band}

lemma Span.pos (h : Span M W) : 0 < W := by have := h.wide; omega
lemma Span.wm (h : Span M W) : W ≤ M := (Nat.le_self_pow (by decide) W).trans h.large
lemma Span.mpos (h : Span M W) : 0 < M := h.pos.trans_le h.wm

lemma Sized.big (hp : Sized M W p) (h : Span M W) : W < p := by
  have h1 : W*W ≤ M := by
    rw [← sq]
    exact (Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 10)).trans h.large
  exact Nat.lt_of_mul_lt_mul_left (h1.trans_lt hp.lo)

lemma Sized.mass (hp : Sized M W p) (h : Span M W) : ‖wt p‖ ≤ W := by
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.prime.pos
  rw [wt,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_log (by linarith) (Nat.cast_le.mpr hp.hi.le)).trans h.small_log

lemma Sized.coprime (hp : Sized M W p) (h : Span M W)
    (hq : 0 < q) (hle : q ≤ W) : p.Coprime q :=
  hp.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (hle.trans_lt (hp.big h)))

lemma Sized.card {D : Finset ℕ} (h : ∀ p ∈ D, Sized M W p) : D.card ≤ M := by
  rw [← card_range M]
  exact card_le_card fun p hp => mem_range.mpr (h _ hp).hi

namespace Valid

variable (h : Valid A M W)
include h

lemma left : Fit A.U M W := by
  constructor
  · exact fun p hp => h.d p (mem_union_left _ hp)
  · exact fun p hp => h.g p (mem_union_left _ hp)
  · exact fun p hp => h.b p (mem_union_right _ (mem_union_left _ hp))
  · exact fun p hp q hq => h.db p (mem_union_left _ hp) q
      (mem_union_right _ (mem_union_left _ hq))
  · exact fun p hp q hq => h.gb p (mem_union_left _ hp) q
      (mem_union_right _ (mem_union_left _ hq))
  · exact fun p hp q hq => h.dg p (mem_union_left _ hp) q (mem_union_left _ hq)

lemma right : Fit A.V M W := by
  constructor
  · exact fun p hp => h.d p (mem_union_right _ hp)
  · exact fun p hp => h.g p (mem_union_right _ hp)
  · exact fun p hp => h.b p (mem_union_right _ (mem_union_right _ hp))
  · exact fun p hp q hq => h.db p (mem_union_right _ hp) q
      (mem_union_right _ (mem_union_right _ hq))
  · exact fun p hp q hq => h.gb p (mem_union_right _ hp) q
      (mem_union_right _ (mem_union_right _ hq))
  · exact fun p hp q hq => h.dg p (mem_union_right _ hp) q (mem_union_right _ hq)

lemma anchor (p) (hp : p ∈ A.B) : Sized M W p := h.b _ (mem_union_left _ hp)

end Valid

namespace Fit

variable (h : Fit U M W)
include h

lemma baseCard : U.base.card ≤ M^2 := by
  rw [Band.base,card_product,sq]
  exact Nat.mul_le_mul (Sized.card h.d) (Sized.card h.g)

lemma termCard : U.terms.card ≤ M^3 := by
  rw [Band.terms,card_product,pow_succ]
  exact Nat.mul_le_mul h.baseCard (Sized.card h.f)

lemma baseD {p : Core} (hp : p ∈ U.base) : Sized M W p.1 := h.d _ (mem_product.mp hp).1
lemma baseG {p : Core} (hp : p ∈ U.base) : Sized M W p.2 := h.g _ (mem_product.mp hp).2
lemma prod2_pos {p} (hp : p ∈ U.base) : 0 < prod2 p :=
  Nat.mul_pos (h.baseD hp).prime.pos (h.baseG hp).prime.pos

lemma prod2_lt {p} (hp : p ∈ U.base) : prod2 p < M^2 := by
  rw [sq]
  exact Nat.mul_lt_mul_of_lt_of_lt (h.baseD hp).hi (h.baseG hp).hi

lemma prod2_low {p} (hp : p ∈ U.base) : M^2 ≤ W^2*prod2 p := by
  rw [show W^2*prod2 p = W*p.1*(W*p.2) by unfold prod2; ring,sq]
  exact Nat.mul_le_mul (h.baseD hp).lo.le (h.baseG hp).lo.le

lemma prod3_pos {p} (hp : p ∈ U.terms) : 0 < prod3 p :=
  Nat.mul_pos (h.prod2_pos (mem_product.mp hp).1) (h.f _ (mem_product.mp hp).2).prime.pos

lemma prod3_lt {p} (hp : p ∈ U.terms) : prod3 p < M^3 := by
  rw [pow_succ]
  exact Nat.mul_lt_mul_of_lt_of_lt (h.prod2_lt (mem_product.mp hp).1)
    (h.f _ (mem_product.mp hp).2).hi

lemma prod2_inj : Set.InjOn prod2 ↑U.base := by
  intro p hp q hq he
  have hd : p.1 ∣ prod2 q := he ▸ (show p.1 ∣ prod2 p from dvd_mul_right _ _)
  have hn : p.1.Coprime q.2 := (Nat.coprime_primes (h.baseD hp).prime (h.baseG hq).prime).mpr
    (h.dg _ (mem_product.mp hp).1 _ (mem_product.mp hq).2)
  have e := (Nat.prime_dvd_prime_iff_eq (h.baseD hp).prime (h.baseD hq).prime).mp
    (hn.dvd_of_dvd_mul_right hd)
  unfold prod2 at he
  rw [e] at he
  exact Prod.ext e (Nat.eq_of_mul_eq_mul_left (h.baseD hq).prime.pos he)

lemma prod3_inj : Set.InjOn prod3 ↑U.terms := by
  intro p hp q hq he
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  obtain ⟨h3,h4⟩ := mem_product.mp hq
  have hd : p.2 ∣ prod3 q := he ▸ (show p.2 ∣ prod3 p from dvd_mul_left _ _)
  have hfp := (h.f p.2 h2).prime
  have hn : p.2.Coprime (prod2 q.1) :=
    (((Nat.coprime_primes (h.baseD h3).prime hfp).mpr (h.df _ (mem_product.mp h3).1 _ h2)).symm).mul_right
      (((Nat.coprime_primes (h.baseG h3).prime hfp).mpr (h.gf _ (mem_product.mp h3).2 _ h2)).symm)
  have e := (Nat.prime_dvd_prime_iff_eq hfp (h.f q.2 h4).prime).mp (hn.dvd_of_dvd_mul_left hd)
  unfold prod3 at he
  rw [e] at he
  exact Prod.ext (h.prod2_inj h1 h3 (Nat.eq_of_mul_eq_mul_right (h.f q.2 h4).prime.pos he)) e

end Fit
end EG05
end
