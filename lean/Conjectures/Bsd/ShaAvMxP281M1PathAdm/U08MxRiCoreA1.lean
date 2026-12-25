import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U07StdNn
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U01TaylorPure
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/Short.lean -/
/-!
# A uniform height bound for interpolation coefficients

The invariant `Short K S a x` records that `x` is rational over `K`,
integral outside a prescribed set `S` of finite residue characteristics,
and has absolute value everywhere at most `exp a`.

We use `Short` only where uniform house bounds are adequate, notably
for coefficients of a right inverse to origin packet evaluation and
coefficients of a perturbation preserving the right inverse equation.
-/

section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open OAI.NumberTheory.RankCircuits 

/-- Uniform additive cost `a` and integrality outside `S`. -/
structure Short (K : OAI.NumberTheory.ShaFiniteness.Amb) (S : Set Nat.Primes) (a : ℝ) (x : ℂ) : Prop where
  mem : x ∈ K
  integral {p : Nat.Primes} (e : ℂ ≃+* Cp p) : p ∉ S → (World.fin e).v x ≤ 1
  bound (w : World) : w.v x ≤ Real.exp a

namespace Short

variable {K L : OAI.NumberTheory.ShaFiniteness.Amb} {S T : Set Nat.Primes} {a b : ℝ} {x y : ℂ} {ι : Type*}

lemma mono (hx : Short K S a x) (h : a ≤ b) : Short K S b x :=
  ⟨hx.mem, hx.integral, fun w ↦ (hx.bound w).trans (Real.exp_le_exp.mpr h)⟩

lemma scale (hx : Short K S a x) (hK : K ≤ L) (hS : S ⊆ T) : Short L T a x :=
  ⟨hK hx.mem, fun e hp ↦ hx.integral e fun hp' ↦ hp (hS hp'), hx.bound⟩

lemma zero : Short K S a 0 :=
  ⟨K.zero_mem, fun _ _ ↦ by simp, fun _ ↦ by simp [Real.exp_nonneg]⟩

lemma one : Short K S 0 1 :=
  ⟨K.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

lemma neg (hx : Short K S a x) : Short K S a (-x) := by
  refine ⟨K.neg_mem hx.mem, fun e h ↦ ?_, fun w ↦ ?_⟩
  · simpa using hx.integral e h
  · simpa using hx.bound w

lemma mul (hx : Short K S a x) (hy : Short K S b y) : Short K S (a+b) (x*y) := by
  refine ⟨K.mul_mem hx.mem hy.mem, fun e h ↦ ?_, fun w ↦ ?_⟩
  · rw [map_mul]
    exact mul_le_one₀ (hx.integral e h) ((World.fin e).v.nonneg _) (hy.integral e h)
  · rw [map_mul, Real.exp_add]
    exact mul_le_mul (hx.bound w) (hy.bound w) (w.v.nonneg _) (Real.exp_nonneg _)

lemma pow (hx : Short K S a x) (n : ℕ) : Short K S (n * a) (x^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul hx

lemma prod' {s : Finset ι} {f : ι → ℂ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Short K S (c i) (f i)) :
    Short K S (∑ i ∈ s, c i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact hf.1.mul (ih hf.2)

lemma prod {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, Short K S a (f i)) :
    Short K S (s.card * a) (∏ i ∈ s, f i) := by
  simpa using prod' (c := fun _ ↦ a) hf

lemma add (hx : Short K S a x) (hy : Short K S a y) : Short K S (a+1) (x+y) := by
  refine ⟨K.add_mem hx.mem hy.mem, fun e h ↦ ?_, fun w ↦ ?_⟩
  · exact (Ultra.na x y).trans (max_le (hx.integral e h) (hy.integral e h))
  · apply le_trans ((w.v.add_le x y).trans (add_le_add (hx.bound w) (hy.bound w)))
    rw [Real.exp_add, ← mul_one (Real.exp a)]
    rw [mul_assoc, one_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_nonneg _)

lemma sub (hx : Short K S a x) (hy : Short K S a y) : Short K S (a+1) (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma sum' {s : Finset ι} {f : ι → ℂ} (c : ι → ℝ)
    (hc : ∑ i ∈ s, Real.exp (c i) ≤ Real.exp a)
    (hf : ∀ i ∈ s, Short K S (c i) (f i)) :
    Short K S a (∑ i ∈ s, f i) := by
  refine ⟨K.sum_mem fun i hi ↦ (hf i hi).mem, fun e h ↦ ?_, fun w ↦ ?_⟩
  · simpa [World.loss] using W.v_sum (World.fin e) s f zero_le_one fun i hi ↦ (hf i hi).integral e h
  · exact (w.v.sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ (hf i hi).bound w).trans hc)

lemma sum {s : Finset ι} {f : ι → ℂ}
    (hc : (s.card : ℝ) ≤ Real.exp b) (hf : ∀ i ∈ s, Short K S a (f i)) :
    Short K S (a+b) (∑ i ∈ s, f i) := by
  refine sum' (fun _ ↦ a) ?_ hf
  rw [Finset.sum_const, nsmul_eq_mul, add_comm, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)

lemma sum_univ [Fintype ι] {f : ι → ℂ}
    (hc : (Fintype.card ι : ℝ) ≤ Real.exp b) (hf : ∀ i, Short K S a (f i)) :
    Short K S (a+b) (∑ i, f i) :=
  sum hc (fun i _ ↦ hf i)

end Short

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/HasRI.lean -/
/-!
# A predicate for surjectivity with controlled right inverse
-/

section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

variable {R α β : Type*} [Semiring R] [DecidableEq α] [Fintype β]

/-- There is a right inverse to `A` whose entries satisfy `P`. -/
def HasRI (P : R → Prop) (A : Matrix α β R) : Prop :=
  ∃ D : Matrix β α R, A * D = 1 ∧ ∀ i j, P (D i j)

namespace HasRI

variable {P Q : R → Prop} {A : Matrix α β R}

lemma mono (h : HasRI P A) (hPQ : ∀ x, P x → Q x) : HasRI Q A := by
  obtain ⟨D,hD,hP⟩ := h
  exact ⟨D, hD, fun i j ↦ hPQ _ (hP i j)⟩

lemma of_columns (h : ∀ j : α, ∃ c : β → R, (∀ k, P (c k)) ∧
    ∀ i, ∑ k, A i k * c k = if i = j then 1 else 0) : HasRI P A := by
  choose c hc h using h
  refine ⟨Matrix.of (fun k j ↦ c j k), ?_, fun k j ↦ hc j k⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact h j i

end HasRI

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/Words.lean -/
/-!
# Words for monomials

We use the redundant indexing by words rather than multiindices for
homogeneous forms. It suits the coefficient bound in the right inverse:
a product corresponds to concatenation, requiring **no sum** in the
expression for each coefficient.
-/

section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open MvPolynomial

variable {ι R : Type*} [CommSemiring R] {n : ℕ}

/-- Associate some word to a monomial. -/
lemma exists_word (R : Type*) [CommSemiring R] {d : ι →₀ ℕ} (hd : d.degree = n) :
    ∃ w : Fin n → ι, monomial d (1 : R) = ∏ i, X (w i) := by
  classical
  let e : Fin n ≃ (Σ j : d.support, Fin (d j)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_coe_sort]
      simpa [Finsupp.degree_apply] using hd.symm)
  refine ⟨fun i ↦ (e i).1, ?_⟩
  rw [monomial_eq, map_one, one_mul]
  symm
  refine (e.prod_comp (fun j ↦ X (j.1 : ι))).trans ?_
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort d.support (fun j ↦ X j ^ d j)

/-- Write a homogeneous polynomial using words, without cost in the coefficients. -/
lemma exists_words [Fintype ι] {f : MvPolynomial ι R}
    (P : R → Prop) (h0 : P 0) (h : f.IsHomogeneous n) (hc : ∀ d, P (f.coeff d)) :
    ∃ c : (Fin n → ι) → R, (∀ w, P (c w)) ∧ f = ∑ w, c w • ∏ i, X (w i) := by
  classical
  cases subsingleton_or_nontrivial R
  · exact ⟨fun _ ↦ 0, fun _ ↦ h0, Subsingleton.elim _ _⟩
  have hd (d : f.support) : Finsupp.degree d.1 = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp d.2)
  choose W hW using fun d ↦ exists_word R (hd d)
  have hi : Function.Injective W := by
    intro d d' h
    refine Subtype.ext (monomial_left_injective (one_ne_zero (α := R)) ?_)
    dsimp only
    rw [hW, hW, h]
  let c := Function.extend W (fun d ↦ f.coeff d) (fun _ ↦ 0)
  have cW (d) : c (W d) = f.coeff d := hi.extend_apply _ _ _
  have cz w (hw : w ∉ Set.range W) : c w = 0 := Function.extend_apply' _ _ _ hw
  refine ⟨c, fun w ↦ ?_, f.as_sum.trans ?_⟩
  · by_cases hw : w ∈ Set.range W
    · obtain ⟨d, rfl⟩ := hw
      rw [cW]; exact hc _
    · rw [cz w hw]; exact h0
  · rw [← Finset.sum_coe_sort]
    refine Fintype.sum_of_injective W hi _ _ (fun w hw ↦ ?_) (fun d ↦ ?_)
    · rw [cz w hw, zero_smul]
    · rw [cW, ← hW, ← map_smul, smul_eq_mul, mul_one]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/Matrix.lean -/
/-!
# Matrix estimates for packet interpolation
-/

section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Matrix

variable {K : Amb} {S : Set Nat.Primes} {a b c : ℝ}
variable {ι κ τ : Type*}

def Affordable (K : Amb) (S : Set Nat.Primes) (a : ℝ) (A : Matrix ι κ ℂ) : Prop :=
  ∀ i j, Short K S a (A i j)

namespace Affordable

variable {A B : Matrix ι κ ℂ}

lemma mono (h : Affordable K S a A) (hab : a ≤ b) : Affordable K S b A :=
  fun i j ↦ (h i j).mono hab

lemma scale {L : Amb} {T : Set Nat.Primes}
    (h : Affordable K S a A) (hK : K ≤ L) (hS : S ⊆ T) :
    Affordable L T a A :=
  fun i j ↦ (h i j).scale hK hS

lemma add (ha : Affordable K S a A) (hb : Affordable K S a B) :
    Affordable K S (a+1) (A+B) :=
  fun i j ↦ (ha i j).add (hb i j)

lemma sub (ha : Affordable K S a A) (hb : Affordable K S a B) :
    Affordable K S (a+1) (A-B) :=
  fun i j ↦ (ha i j).sub (hb i j)

lemma smul (ha : Affordable K S a A) {x : ℂ} (hx : Short K S b x) :
    Affordable K S (b+a) (x • A) :=
  fun i j ↦ hx.mul (ha i j)

lemma mul [Fintype κ] {D : Matrix κ τ ℂ}
    (ha : Affordable K S a A) (hd : Affordable K S b D)
    (hc : (Fintype.card κ : ℝ) ≤ Real.exp c) :
    Affordable K S (a+b+c) (A * D) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Short.sum_univ hc fun k ↦ (ha i k).mul (hd k j)

lemma one [DecidableEq ι] : Affordable K S 0 (1 : Matrix ι ι ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact Short.one
  · exact Short.zero

variable [DecidableEq ι] [Fintype ι] {M : Matrix ι ι ℂ}

lemma det (h : Affordable K S a M) (hn : (Fintype.card ι : ℝ) ≤ a) :
    Short K S (2*a^2) M.det := by
  have ha : 0 ≤ a := le_trans (by positivity) hn
  have hn' : (Fintype.card (Equiv.Perm ι) : ℝ) ≤ Real.exp (Fintype.card ι * a) := by
    rw [Fintype.card_perm, Real.exp_nat_mul]
    apply le_trans (Nat.cast_le.mpr (Nat.factorial_le_pow _))
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (hn.trans (by linarith [Real.add_one_le_exp a])) _
  rw [Matrix.det_apply']
  refine (Short.sum_univ (a := Fintype.card ι * a) hn' ?_).mono ?_
  · intro σ
    have hs : Short K S (Fintype.card ι * a) (∏ i, M (σ i) i) :=
      Short.prod (s := Finset.univ) fun i _ ↦ h (σ i) i
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hp|hp
    · simpa [hp] using hs
    · simpa [hp] using hs.neg
  · nlinarith

lemma adjugate (h : Affordable K S a M) (hn : (Fintype.card ι : ℝ) ≤ a) :
    Affordable K S (2*a^2) M.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  refine det ?_ hn
  intro x y
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  · exact Short.one.mono (le_trans (by positivity) hn)
  · exact Short.zero
  · exact h x y

end Affordable

/-- Integral matrix at a world. -/
def IntAt (w : World) (A : Matrix ι κ ℂ) : Prop := ∀ i j, w.v (A i j) ≤ 1

lemma Affordable.intAt {A : Matrix ι κ ℂ} (h : Affordable K S a A)
    {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : p ∉ S) : IntAt (.fin e) A :=
  fun i j ↦ (h i j).integral e hp

namespace IntAt

variable {A B : Matrix ι κ ℂ} {w : World}

lemma smul (ha : IntAt w A) {x : ℂ} (hx : w.v x ≤ 1) : IntAt w (x • A) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_one₀ hx (w.v.nonneg _) (ha i j)

variable [Ultra w.v]

lemma add (ha : IntAt w A) (hb : IntAt w B) : IntAt w (A+B) :=
  fun i j ↦ (Ultra.na ..).trans (max_le (ha i j) (hb i j))

lemma mul [Fintype κ] {D : Matrix κ τ ℂ} (ha : IntAt w A) (hd : IntAt w D) :
    IntAt w (A * D) := by
  intro i j
  rw [Matrix.mul_apply]
  apply le_trans (W.v_sum w _ _ zero_le_one ?_)
  · cases w with
    | inf g => exfalso; have := Ultra.na (v := (World.inf g).v) 1 1; simp [W.v_inf] at this; norm_num at this
    | fin _ => simp [World.loss]
  intro k _
  rw [map_mul]
  exact mul_le_one₀ (ha i k) (w.v.nonneg _) (hd k j)

end IntAt

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/Alphabet.lean -/
/-!
# Series represented by words with short coefficients

We use words zero-based and truncate jets inclusively, as in `Conjectures.Bsd.ShaAvCoarseV1.SAV.Taylor`.
Products of represented series allow a cost estimate with **no**
combinatorial loss: coefficients are indexed by words, so in the
product (concatenation) there is no summation for each coefficient.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI

open MvPowerSeries

variable {ι σ τ : Type} [Fintype ι]

/-- Data for arithmetic combinations of coordinate series. -/
structure Alphabet (ι σ : Type) where
  K : OAI.NumberTheory.ShaFiniteness.Amb
  S : Set Nat.Primes
  y : ι → MvPowerSeries σ ℂ

namespace Alphabet

/-- Series represented by words of length `n` at cost `c`. -/
def Spells (A : Alphabet ι σ) (n : ℕ) (c : ℝ) (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ q : (Fin n → ι) → ℂ,
    (∀ W, Short A.K A.S c (q W)) ∧ f = ∑ W, q W • ∏ i, A.y (W i)

/-- Representation through weight `m`. -/
def Jet (A : Alphabet ι σ) (n : ℕ) (c : ℝ) (w : σ → ℕ) (m : ℕ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ g, A.Spells n c g ∧ Taylor.cut w m g = Taylor.cut w m f

variable {A : Alphabet ι σ} {n r : ℕ} {c c' : ℝ} {f g : MvPowerSeries σ ℂ} {x : ℂ}

namespace Spells

lemma mono (h : A.Spells n c f) (hc : c ≤ c') : A.Spells n c' f := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q, fun W ↦ (hq W).mono hc, rfl⟩

lemma jet (h : A.Spells n c f) (w : σ → ℕ) (m : ℕ) : A.Jet n c w m f :=
  ⟨f,h,rfl⟩

lemma sub (hf : A.Spells n c f) (hg : A.Spells n c g) : A.Spells n (c + 1) (f - g) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨fun W ↦ p W - q W, fun W ↦ (hp W).sub (hq W),
    by rw [← Finset.sum_sub_distrib]; simp only [sub_smul]⟩

lemma smul (hf : A.Spells n c f) (hx : Short A.K A.S c' x) :
    A.Spells n (c' + c) (x • f) := by
  obtain ⟨p,hp,rfl⟩ := hf
  exact ⟨fun W ↦ x * p W, fun W ↦ hx.mul (hp W),
    by simp only [Finset.smul_sum, mul_smul]⟩

lemma sum [Fintype τ] {f : τ → MvPowerSeries σ ℂ} (d : τ → ℝ)
    (hc : ∑ i, Real.exp (d i) ≤ Real.exp c)
    (hf : ∀ i, A.Spells n (d i) (f i)) :
    A.Spells n c (∑ i, f i) := by
  choose p hp h using hf
  refine ⟨fun W ↦ ∑ i, p i W, fun W ↦ Short.sum' d hc (fun i _ ↦ hp i W), ?_⟩
  simp_rw [h, Finset.sum_smul]
  exact Finset.sum_comm

lemma zero : A.Spells n c 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ Short.zero, by simp⟩

lemma one : A.Spells 0 0 1 :=
  ⟨fun _ ↦ 1, fun _ ↦ Short.one, by simp⟩

lemma linear {b : ι → ℂ} (hb : ∀ i, Short A.K A.S c (b i)) :
    A.Spells 1 c (∑ i, C (b i) * A.y i) := by
  refine ⟨fun W ↦ b (W 0), fun W ↦ hb (W 0), ?_⟩
  rw [← (Equiv.funUnique (Fin 1) ι).sum_comp]
  apply Finset.sum_congr rfl
  intro W _
  rw [Fin.prod_univ_one, Algebra.smul_def]
  rfl

lemma mul (hf : A.Spells n c f) (hg : A.Spells r c' g) :
    A.Spells (n+r) (c+c') (f*g) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  let e := Fin.appendEquiv (α := ι) n r
  refine ⟨fun W ↦ p (e.symm W).1 * q (e.symm W).2, fun W ↦ (hp _).mul (hq _), ?_⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [e.symm_apply_apply, Finset.mul_sum, smul_mul_smul_comm]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Fin.prod_univ_add]
  simp [e, Fin.appendEquiv]

lemma pow (hf : A.Spells 1 c f) (n : ℕ) : A.Spells n (c*n) (f^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, Nat.cast_succ, mul_add, mul_one]; exact ih.mul hf

end Spells

variable {w : σ → ℕ} {m : ℕ}

namespace Jet

lemma mono (h : A.Jet n c w m f) (hc : c ≤ c') : A.Jet n c' w m f := by
  obtain ⟨_,hf,he⟩ := h
  exact ⟨_,hf.mono hc,he⟩

lemma congr (h : A.Jet n c w m f) (he : Taylor.cut w m f = Taylor.cut w m g) :
    A.Jet n c w m g := by
  obtain ⟨_,hf,h⟩ := h
  exact ⟨_,hf,h.trans he⟩

lemma zero : A.Jet n c w m 0 := Spells.zero.jet w m

lemma sub (hf : A.Jet n c w m f) (hg : A.Jet n c w m g) :
    A.Jet n (c + 1) w m (f - g) := by
  obtain ⟨_,hf,hf'⟩ := hf
  obtain ⟨_,hg,hg'⟩ := hg
  exact ⟨_,hf.sub hg, by rw [map_sub, map_sub, hf', hg']⟩

lemma smul (hf : A.Jet n c w m f) (hx : Short A.K A.S c' x) :
    A.Jet n (c' + c) w m (x • f) := by
  obtain ⟨_,hf,hf'⟩ := hf
  exact ⟨_,hf.smul hx, by rw [map_smul, map_smul, hf']⟩

lemma sum [Fintype τ] {f : τ → MvPowerSeries σ ℂ} (d : τ → ℝ)
    (hc : ∑ i, Real.exp (d i) ≤ Real.exp c)
    (hf : ∀ i, A.Jet n (d i) w m (f i)) :
    A.Jet n c w m (∑ i, f i) := by
  choose _ hf he using hf
  exact ⟨_,Spells.sum d hc hf, by simp only [map_sum, he]⟩

lemma mul {k : ℕ} (hf : A.Jet n c w m f) (hg : A.Spells r c' g)
    (hz : ∀ d, Finsupp.weight w d < k → coeff d g = 0) :
    A.Jet (n+r) (c+c') w (m+k) (f*g) := by
  classical
  obtain ⟨f',hf,h⟩ := hf
  rw [Taylor.cut_eq_cut_iff] at h
  refine ⟨_,hf.mul hg, ?_⟩
  rw [Taylor.cut_eq_cut_iff]
  intro d hd
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hab' : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [← hab', map_add] at hd
  by_cases hb : b.weight w < k
  · simp [hz b hb]
  · simp [h a (by omega)]

end Jet

/-- Coefficient bound on words. Includes a cardinality charge
so that the constant `C` works directly for combinations. -/
structure Growth (A : Alphabet ι σ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  words : ∀ (n : ℕ) (W : Fin n → ι) (d : σ →₀ ℕ),
    Short A.K A.S (C * (n + d.degree) - Fintype.card ι * (n : ℝ)) (coeff d (∏ i, A.y (W i)))

/-- Monomials available as words at unit rate. -/
structure Basis (A : Alphabet ι σ) (C : ℝ) : Prop extends A.Growth C where
  one : A.Spells 1 C 1
  vars : ∀ i, A.Spells 1 C (X i)

variable {C : ℝ}

lemma card_words (ι : Type) [Fintype ι] (n : ℕ) :
    (Fintype.card (Fin n → ι) : ℝ) ≤ Real.exp (Fintype.card ι * (n : ℝ)) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm, Real.exp_nat_mul]
  gcongr
  linarith [Real.add_one_le_exp (Fintype.card ι)]

lemma Growth.coeff (h : A.Growth C) (hf : A.Spells n c f) (d : σ →₀ ℕ) :
    Short A.K A.S (c + C * (n + d.degree)) (coeff d f) := by
  obtain ⟨q,hq,rfl⟩ := hf
  simp only [map_sum, map_smul, smul_eq_mul]
  exact (Short.sum_univ (card_words ι n)
    (fun W ↦ (hq W).mul (h.words n W d))).mono (by linarith)

private lemma monomialAux (h : A.Basis C) (d : σ →₀ ℕ) :
    A.Spells d.degree (C * d.degree) (monomial d 1) := by
  induction d using Finsupp.induction_linear with
  | zero => simpa using Spells.one
  | add d e hd he =>
    simpa [monomial_mul_monomial, mul_add] using hd.mul he
  | single i n =>
    simpa [X_pow_eq] using (h.vars i).pow n

lemma Basis.monomial (h : A.Basis C) {d : σ →₀ ℕ} (hn : d.degree ≤ n) :
    A.Spells n (C * n) (monomial d 1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [mul_add] using (monomialAux h d).mul (h.one.pow k)

section

variable {K : OAI.NumberTheory.ShaFiniteness.Amb}

def enlarge (A : Alphabet ι σ) (K : OAI.NumberTheory.ShaFiniteness.Amb) := { A with K }

lemma Jet.enlarge (h : A.Jet n c w m f) (hK : A.K ≤ K) :
    (A.enlarge K).Jet n c w m f := by
  obtain ⟨g,⟨q,hq,rfl⟩,hg⟩ := h
  exact ⟨_,⟨q,fun W ↦ (hq W).scale hK (Set.Subset.refl _),rfl⟩,hg⟩

lemma Growth.enlarge (h : A.Growth C) (hK : A.K ≤ K) : (A.enlarge K).Growth C :=
  ⟨h.nonneg,fun n W d ↦ (h.words n W d).scale hK (Set.Subset.refl _)⟩

end

end Alphabet

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI
end
end

