import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U01
import Conjectures.Goldbach.LinnikThreeUnconditional.Mertens
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger002 for the common LinnikFiveUnconditional environment.

/- MomentExplicit -/
section
namespace Linnik2.Sieve
open Finset
open scoped BigOperators
noncomputable section

open Model
variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)] [Fintype P] [LinearOrder P]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} [NeZero n] {H r m : ℕ}
variable {a : ι → ZMod n} {η : ℝ} {c : P → ℝ}

def estimate (n H j m r : ℕ) (C t η : ℝ) :=
  let k := m * 4
  (2:ℝ)^k * (((C * (k + (1+k : ℝ)*t))^k) * (((k+1 : ℝ)*η)^m) +
    2^k * (C^k * ((2*(H:ℝ)^r/n) * (j+1 : ℝ)^r + tail (k*t) r)))

omit [NeZero n] [LinearOrder P] in
lemma bound_eq (q : P → ℕ) [∀ p, NeZero (q p)] (c : P → ℝ) (n H m r : ℕ) (η : ℝ) :
    bound q c n H m r η = estimate n H (Fintype.card P) m r (∏ p, c p) (∑ p, (q p : ℝ)⁻¹) η := by
  simp only [bound,ceilingBound,volume,errorTerm,overhead,rounding,cut,cost,tax,Chart,Rings,
    rate,Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    ZMod.card,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,←mul_sum,estimate]

theorem model_bound
    (h : Pairwise fun i j => (q i).Coprime (q j))
    (hH : 1 ≤ H) (hq : ∀ p, q p ≤ H) (ha : ∀ i j, (a i).val+(a j).val < n)
    (hn : 0 ≤ η) (hb : η ≤ 1)
    (hr : ∀ p, root (Rings q p) ≤ η^3) (hd : ∀ p, Diffuse (reduce q a p) (η^3))
    (hc : ∀ p, 1 ≤ c p) (he : ∀ p, c p*(1-rate (Rings q p))=1)
    (m r : ℕ) {δ R : ℝ} {f : ZMod n → ℝ} (hδ : 0 < δ) (hf : f ∈ Cube (ZMod n) R) :
    (𝔼 z, rough q c z * (shift a f z)^2) ≤
    size (shift a f) + δ*size f + (δ*R^2/(δ^4)^(m+1))*
      estimate n H (Fintype.card P) (m+1) r (∏ p, c p) (∑ p, (q p : ℝ)⁻¹) η := by
  apply (higher a (rough q c) hδ hf m).trans
  rw [←bound_eq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (middle h hH hq ha hn hb hr hd hc he _ _) (by positivity)) _


end
end Linnik2.Sieve

end

/- ShellLocal -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def col (c : ℝ) (s x : Ω) := c*cent s x

variable {c : ℝ}

lemma col_off (c : ℝ) {x s : Ω} (h : x ≠ s) : col c s x = c*rate Ω := by
  simp [col,cent,hit,h]

lemma col_hit (hc : c*(1-rate Ω) = 1) (s : Ω) : col c s s = -1 := by
  simp only [col,cent,hit,↓reduceIte]
  linarith

lemma col_top (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2) (s x : Ω) :
    |col c s x| ≤ 1 := by
  by_cases h : x=s
  · rw [h,col_hit hc]; norm_num
  rw [col_off c h]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma col_l1 (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2) (s x : Ω) :
    |col c s x| ≤ 2*rate Ω + hit s x := by
  have rn := rate_nn (Ω:=Ω)
  by_cases h : x=s
  · simp only [h,col_hit hc,abs_neg,abs_one,hit,↓reduceIte]
    linarith
  rw [col_off c h,abs_of_nonneg (mul_nonneg (zero_le_one.trans hn) rn)]
  simpa [hit,h] using mul_le_mul_of_nonneg_right hb rn

lemma col_mean (c : ℝ) (s : Ω) : (𝔼 x, col c s x) = 0 := by
  simp only [col,←mul_expect,cent_mean,mul_zero]

lemma col_second [Nonempty Ω] (hc : c*(1-rate Ω)=1) (s : Ω) : (𝔼 x, col c s x ^ 2) = c*rate Ω := by
  have eq (x : Ω) : col c s x ^ 2 = (c*rate Ω-1) * col c s x + c*rate Ω := by
    by_cases h : x=s
    · rw [h,col_hit hc];ring
    rw [col_off c h];ring
  simp_rw [eq]
  rw [expect_add_distrib,←mul_expect,col_mean,expect_const univ_nonempty,mul_zero,zero_add]


end
end Linnik2.Sieve.Shell

end

/- ShellPair -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
variable {c : ℝ}

lemma first (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2) (s : Ω) :
    (𝔼 x, |col c s x|) ≤ 4*rate Ω := by
  apply (expect_le_expect (s:=univ) fun x _ => col_l1 hc hn hb s x).trans
  rw [expect_add_distrib,expect_const univ_nonempty,hit_mean]
  linarith [rate_nn (Ω:=Ω)]

omit [Nonempty Ω] [Fintype Ω] in
lemma hit_product (s t x : Ω) : hit s x * hit t x = hit t s * hit s x := by
  by_cases h : x=s
  · simp [h,hit]
  simp [hit,h]

lemma second (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2) (s t : Ω) :
    (𝔼 x, |col c s x| * |col c t x|) ≤ 8*rate Ω ^2 + hit t s * rate Ω := by
  have j (x : Ω) : |col c s x| * |col c t x| ≤
      4*rate Ω^2 + 2*rate Ω*hit t x + 2*rate Ω*hit s x + hit t s*hit s x := by
    apply (mul_le_mul (col_l1 hc hn hb s x) (col_l1 hc hn hb t x)
      (abs_nonneg _) ((abs_nonneg _).trans (col_l1 hc hn hb s x))).trans
    rw [←hit_product]
    exact le_of_eq (by ring)
  apply (expect_le_expect (s:=univ) fun x _ => j x).trans
  simp only [expect_add_distrib,←mul_expect,expect_const univ_nonempty,hit_mean]
  exact le_of_eq (by ring)


end
end Linnik2.Sieve.Shell

end

/- ShellMarginal -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]

lemma single (i : I) (f : Ω → ℝ) :
    (𝔼 x : I → Ω, f (x i)) = 𝔼 z, f z := by
  simpa only [prod_singleton] using independent_sub ({i} : Finset I) (fun _ => f)

lemma pair {i j : I} (e : i ≠ j) (f g : Ω → ℝ) :
    (𝔼 x : I → Ω, f (x i)*g (x j)) = (𝔼 z, f z)*(𝔼 z, g z) := by
  let p (a : I) := if a=i then f else g
  have a := independent_sub ({i,j} : Finset I) p
  simpa only [prod_insert (show i ∉ ({j} : Finset I) by simpa using e),prod_singleton,p,
    e.symm,↓reduceIte] using a


end
end Linnik2.Sieve.Shell

end

/- ShellCore -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω] {c : ℝ}

abbrev Slot (I : Type*) := I × Bool

def core (c : ℝ) (s : I → Ω) (S : Finset (Slot I)) (x : I → Ω) :=
  ∏ i ∈ S, col c (s i.1) (x i.1)

def line (c : ℝ) (s : I → Ω) (S : Finset (Slot I)) (x : Ω) :=
  core c s S (fun _ => x)

lemma core_unit (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2)
    (s : I → Ω) (S : Finset (Slot I)) (x : I → Ω) :
    |core c s S x| ≤ 1 := by
  rw [core,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => col_top hc hn hb _ _

variable {S : Finset (Slot I)} {i j : Slot I}

lemma core_one (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2)
    (s : I → Ω) (hi : i ∈ S) (x : I → Ω) :
    |core c s S x| ≤ |col c (s i.1) (x i.1)| := by
  classical
  rw [core,←mul_prod_erase _ _ hi,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (core_unit hc hn hb s _ x)

lemma core_two (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2)
    (s : I → Ω) (hi : i ∈ S) (hj : j ∈ S) (h : i.1 ≠ j.1) (x : I → Ω) :
    |core c s S x| ≤ |col c (s i.1) (x i.1)| * |col c (s j.1) (x j.1)| := by
  classical
  rw [core,←mul_prod_erase _ _ hi,abs_mul]
  exact mul_le_mul_of_nonneg_left (core_one hc hn hb s (mem_erase.mpr
    ⟨fun e => h (congrArg Prod.fst e.symm),hj⟩) x) (abs_nonneg _)


end
end Linnik2.Sieve.Shell

end

/- ShellFloor -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω] {c : ℝ} [Nonempty Ω] [Fintype I] [DecidableEq I]
variable {S : Finset (Slot I)} {i j : Slot I}

def baseline (Ω : Type*) [Fintype Ω] (S : Finset (Slot I)) : ℝ :=
  if S.Nonempty then 4*rate Ω else 1

omit [DecidableEq Ω] [Fintype I] [DecidableEq I] in
lemma base_pos : 0 < baseline Ω S := by
  have h : 0 < rate Ω := by
    unfold rate
    positivity
  unfold baseline
  split <;> positivity

omit [Fintype I] [DecidableEq I] in
lemma line_abs (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2) (s : I → Ω) (S : Finset (Slot I)) :
    (𝔼 z, |line c s S z|) ≤ baseline Ω S := by
  unfold baseline
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    exact (expect_le_expect (s:=univ) fun z _ =>
      core_one hc hn hb s hi (fun _ => z)).trans (first hc hn hb _)
  next h =>
    simp only [not_nonempty_iff_eq_empty.mp h,line,core,prod_empty,abs_one,expect_const univ_nonempty,
      le_refl]

lemma core_abs (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2) (s : I → Ω) (S : Finset (Slot I)) :
    (𝔼 z, |core c s S z|) ≤ baseline Ω S := by
  unfold baseline
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    apply (expect_le_expect (s:=univ) fun z _ => core_one hc hn hb s hi z).trans
    rw [single i.1 (fun z => |col c (s i.1) z|)]
    exact first hc hn hb _
  next h =>
    simp only [not_nonempty_iff_eq_empty.mp h,core,prod_empty,abs_one,expect_const univ_nonempty,
      le_refl]


end
end Linnik2.Sieve.Shell

end

/- ShellDiff -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω] {c : ℝ} [Nonempty Ω] [Fintype I] [DecidableEq I]
variable {S : Finset (Slot I)} {i j : Slot I}

lemma fold_unique (c : ℝ) (s : I → Ω) (i : I) (h : ∀ j ∈ S, j.1 = i) :
    (𝔼 z, core c s S z) = 𝔼 z, line c s S z := by
  rw [←single i (line c s S)]
  exact expect_congr rfl fun x _ => prod_congr rfl fun j hj => by rw [h j hj]

lemma spread (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2) (s : I → Ω)
    (hi : i ∈ S) (hj : j ∈ S) (e : i.1 ≠ j.1) :
    (𝔼 z, |core c s S z|) ≤ 16*rate Ω^2 := by
  apply (expect_le_expect (s:=univ) fun z _ => core_two hc hn hb s hi hj e z).trans
  rw [pair e (fun x => |col c (s i.1) x|) (fun x => |col c (s j.1) x|)]
  apply (mul_le_mul (first hc hn hb _) (first hc hn hb _)
    (expect_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (by norm_num) rate_nn)).trans
  exact le_of_eq (by ring)

lemma local_error (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2) (s : I → Ω)
    (S : Finset (Slot I)) {d : ℝ} (hd : 0 ≤ d)
    (collision : ∀ i j, i ≠ j → s i = s j → 1 ≤ d) :
    |(𝔼 z, line c s S z) - 𝔼 z, core c s S z| ≤ 24*rate Ω^2 + d*rate Ω := by
  have g := rate_nn (Ω:=Ω)
  rcases eq_empty_or_nonempty S with rfl|⟨i,hi⟩
  · simp only [line,core,prod_empty,expect_const univ_nonempty,sub_self,abs_zero]
    positivity
  by_cases u : ∀ j ∈ S, j.1 = i.1
  · rw [fold_unique c s i.1 u,sub_self,abs_zero]
    positivity
  push Not at u
  obtain ⟨j,hj,e⟩ := u
  apply (abs_sub ..).trans
  have t := (expect_le_expect (s:=univ) fun z _ =>
    core_two hc hn hb s hj hi e (fun _ => z)).trans (second hc hn hb _ _)
  have w : hit (s i.1) (s j.1) ≤ d := by
    unfold hit;split
    · exact collision _ _ e ‹_›
    exact hd
  have a := (abs_expect_le _ _).trans (spread hc hn hb s hj hi e)
  have b : |𝔼 z, line c s S z| ≤ _ := (abs_expect_le _ _).trans t
  linarith only [b,a,mul_le_mul_of_nonneg_right w g]


end
end Linnik2.Sieve.Shell

end

/- ShellTensor -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P A : Type*} [DecidableEq P]

lemma cross (f g b e : P → ℝ) (hf : ∀ p, |f p| ≤ b p)
    (hg : ∀ p, |g p| ≤ b p) (he : ∀ p, |f p-g p| ≤ e p) (S : Finset P) :
    |(∏ p ∈ S, f p) - ∏ p ∈ S, g p| ≤
    ∑ i ∈ S, ∏ p ∈ S, if i=p then e p else b p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have a : (∏ p ∈ insert i S, if i=p then e p else b p) = e i * ∏ p ∈ S, b p := by
      rw [prod_insert hi,ite_eq_left rfl]
      exact congrArg (e i * ·) (prod_congr rfl fun p hp =>
        ite_eq_right (fun (eq : i=p) => hi (eq.symm ▸ hp)))
    have w (j) (hj : j ∈ S) :
        (∏ p ∈ insert i S, if j=p then e p else b p) =
        b i*∏ p ∈ S, if j=p then e p else b p := by
      rw [prod_insert hi,ite_eq_right (fun (eq : j=i) => hi (eq ▸ hj))]
    rw [a,sum_congr rfl w,←mul_sum]
    generalize hF : (∏ p ∈ S, f p) = F at *
    generalize hG : (∏ p ∈ S, g p) = G at *
    have v : |F| ≤ ∏ p ∈ S, b p := by
      rw [←hF,abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hf _
    rw [show f i*F-g i*G = (f i-g i)*F + g i*(F-G) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (he i) v (abs_nonneg _) ((abs_nonneg _).trans (he i)))
      (mul_le_mul (hg i) ih (abs_nonneg _) ((abs_nonneg _).trans (hg i)))


end
end Linnik2.Sieve.Shell

end

/- ShellWeight -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P A : Type*} [DecidableEq P] [Fintype P] [Fintype A]

lemma factor_bound (b : P → A → ℝ) (e : P → ℝ) (hb : ∀ p, 1 ≤ ∑ v, b p v)
    (he : ∀ p, 0 ≤ e p) (i : P) :
    (∑ x : P → A, ∏ p, if i=p then e p else b p (x p)) ≤
    (Fintype.card A * e i) * ∏ p, ∑ v, b p v := by
  rw [←Fintype.prod_sum (fun p v => if i=p then e p else b p v)]
  have t : (∏ p ∈ univ.erase i, ∑ v : A, if i=p then e p else b p v) =
      ∏ p ∈ univ.erase i, ∑ v, b p v := by
    apply prod_congr rfl
    intro p hp
    simp only [(mem_erase.mp hp).1.symm,↓reduceIte]
  rw [←mul_prod_erase _ _ (mem_univ i),t]
  simp only [↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (he i))
  rw [←mul_prod_erase _ (fun p => ∑ v, b p v) (mem_univ i)]
  exact le_mul_of_one_le_left (prod_nonneg fun _ _ => zero_le_one.trans (hb _)) (hb i)

lemma tensor (f g b : P → A → ℝ) (e : P → ℝ)
    (hf : ∀ p a, |f p a| ≤ b p a) (hg : ∀ p a, |g p a| ≤ b p a)
    (hb : ∀ p, 1 ≤ ∑ v, b p v) (he : ∀ p, 0 ≤ e p)
    (hd : ∀ p a, |f p a-g p a| ≤ e p) :
    (∑ x : P → A, |(∏ p, f p (x p)) - ∏ p, g p (x p)|) ≤
    (Fintype.card A * ∑ p, e p) * ∏ p, ∑ v, b p v := by
  apply (sum_le_sum (s:=univ) fun x _ => cross (fun p => f p (x p)) (fun p => g p (x p))
    (fun p => b p (x p)) e (fun _ => hf _ _) (fun _ => hg _ _) (fun _ => hd _ _) univ).trans
  rw [sum_comm,mul_sum,sum_mul]
  exact sum_le_sum fun _ _ => factor_bound b e hb he _


end
end Linnik2.Sieve.Shell

end

/- ShellGrid -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P J : Type*} [DecidableEq P] [DecidableEq J] [Fintype P] [Fintype J]

def grid (P J : Type*) [DecidableEq P] [DecidableEq J] [Fintype P] [Fintype J] :
    (J → Finset P) ≃ (P → Finset J) where
  toFun x p := univ.filter fun j => p ∈ x j
  invFun y j := univ.filter fun p => j ∈ y p
  left_inv x := by ext; simp
  right_inv x := by ext; simp

lemma grid_mem (f : J → Finset P) (p : P) (j : J) :
    j ∈ grid P J f p ↔ p ∈ f j := by simp [grid]

def family (J : Type*) [DecidableEq J] [Fintype J] (D : Finset (Finset P)) :=
  Fintype.piFinset (fun _ : J => D)

lemma family_sum (D : Finset (Finset P)) (a : P → Finset J → ℝ)
    (ha : ∀ p v, 0 ≤ a p v) :
    (∑ f ∈ family J D, ∏ p, a p (grid P J f p)) ≤ ∏ p, ∑ v, a p v := by
  rw [Fintype.prod_sum]
  apply le_trans _ (Equiv.sum_comp (grid P J) (fun x => ∏ p, a p (x p))).le
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prod_nonneg fun _ _ => ha _ _)

lemma family_diff (D : Finset (Finset P)) (a b : P → Finset J → ℝ) :
    (∑ f ∈ family J D,
      |(∏ p, a p (grid P J f p)) - ∏ p, b p (grid P J f p)|) ≤
    ∑ x : P → Finset J, |(∏ p, a p (x p)) - ∏ p, b p (x p)| := by
  apply le_trans _ (Equiv.sum_comp (grid P J)
    (fun x => |(∏ p, a p (x p)) - ∏ p, b p (x p)|)).le
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _


end
end Linnik2.Sieve.Shell

end

/- ShellScale -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [DecidableEq P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)]

def price (I : Type*) [Fintype I] [DecidableEq I] := (Fintype.card (Finset (Slot I)) : ℝ)
def scale (I : Type*) [Fintype I] [DecidableEq I] (Ω : P → Type*) [∀ p, Fintype (Ω p)] :=
  Real.exp (price I * 4 * ∑ p, rate (Ω p))

omit [DecidableEq P] [Fintype P] [DecidableEq I] in
lemma norm_lower (p : P) : 1 ≤ ∑ S : Finset (Slot I), baseline (Ω p) S := by
  have b := single_le_sum (s:=univ) (f:=baseline (Ω p))
    (fun _ _ => base_pos.le) (mem_univ (∅ : Finset (Slot I)))
  simpa only [show baseline (Ω p) (∅ : Finset (Slot I)) = 1 by simp [baseline] ] using b

omit [DecidableEq P] [Fintype P] [∀ p, Nonempty (Ω p)] in
lemma norm_upper (p : P) :
    (∑ S : Finset (Slot I), baseline (Ω p) S) ≤ Real.exp (price I * 4 * rate (Ω p)) := by
  apply le_trans _ (Real.add_one_le_exp _)
  have r := rate_nn (Ω:=Ω p)
  calc
    _ ≤ ∑ S : Finset (Slot I), (4*rate (Ω p) + (if S=∅ then 1 else 0)) := by
      apply sum_le_sum
      intro S _
      rcases eq_empty_or_nonempty S with rfl|h
      · simp [baseline,r]
      simp [baseline,h,h.ne_empty]
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
      simp [price,mul_assoc]

omit [DecidableEq P] in
lemma global_scale :
    (∏ p, ∑ S : Finset (Slot I), baseline (Ω p) S) ≤ scale I Ω := by
  unfold scale
  rw [mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => zero_le_one.trans (norm_lower _)) (fun _ _ => norm_upper _)

def allowance (Ω : P → Type*) [∀ p, Fintype (Ω p)] (f : Slot I → Finset P) :=
  ∏ p, baseline (Ω p) (grid P (Slot I) f p)

lemma sum_allowance (D : Finset (Finset P)) :
    (∑ f ∈ family (Slot I) D, allowance Ω f) ≤ scale I Ω :=
  (family_sum D (fun p => baseline (Ω p)) (fun _ _ => base_pos.le)).trans global_scale


end
end Linnik2.Sieve.Shell

end

/- ShellSeparate -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [DecidableEq P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c d : P → ℝ}

structure Law (Ω : P → Type*) [∀ p, Fintype (Ω p)] (c : P → ℝ) : Prop where
  form : ∀ p, c p*(1-rate (Ω p)) = 1
  lo : ∀ p, 1 ≤ c p
  hi : ∀ p, c p ≤ 2

def tied (s : Sites I Ω) (c : P → ℝ) (p : P) (T : Finset (Slot I)) :=
  𝔼 x, line (c p) (s p) T x

def splitMean (s : Sites I Ω) (c : P → ℝ) (p : P) (T : Finset (Slot I)) :=
  𝔼 x, core (c p) (s p) T x

def term (v : P → Finset (Slot I) → ℝ) (f : Slot I → Finset P) :=
  ∏ p, v p (grid P (Slot I) f p)

def toll (Ω : P → Type*) [∀ p, Fintype (Ω p)] (d : P → ℝ) (p : P) :=
  24*rate (Ω p)^2 + d p*rate (Ω p)

def Collision (s : Sites I Ω) (d : P → ℝ) :=
  (∀ p, 0 ≤ d p) ∧ ∀ p i j, i ≠ j → s p i = s p j → 1 ≤ d p

theorem separate (D : Finset (Finset P)) (h : Law Ω c) (g : Collision s d) :
    (∑ f ∈ family (Slot I) D, |term (tied s c) f - term (splitMean s c) f|) ≤
    (price I * ∑ p, toll Ω d p) * scale I Ω := by
  have hn (p : P) : 0 ≤ toll Ω d p := add_nonneg (by positivity) (mul_nonneg (g.1 _) rate_nn)
  apply (family_diff D (tied s c) (splitMean s c)).trans
  apply (tensor _ _ (fun p => baseline (Ω p)) (toll Ω d) ?_ ?_ norm_lower hn ?_).trans
  · exact mul_le_mul_of_nonneg_left global_scale
      (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => hn _))
  · intro p v
    exact (abs_expect_le _ _).trans (line_abs (h.form p) (h.lo p) (h.hi p) _ _)
  · intro p v
    exact (abs_expect_le _ _).trans (core_abs (h.form p) (h.lo p) (h.hi p) _ _)
  intro p v
  exact local_error (h.form p) (h.lo p) (h.hi p) _ _ (g.1 p) (g.2 p)


end
end Linnik2.Sieve.Shell

end

/- ShellCoeff -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [DecidableEq P] [DecidableEq I] [Fintype I]
variable {D : Finset (Finset P)} {C : ℝ}

def coeff (C : ℝ) (f : Bool → Finset P) := (1-(if f = (fun _ => ∅) then C else 0))/C

lemma coeff_small (h : 1 ≤ C) (f : Bool → Finset P) : |coeff C f| ≤ 1 := by
  unfold coeff
  have hc : 0 < C := by linarith
  rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
  split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

def α (C : ℝ) (f : Slot I → Finset P) := ∏ i, coeff C (fun b => f (i,b))

omit [DecidableEq I] in
lemma α_small (h : 1 ≤ C) (f : Slot I → Finset P) : |α C f| ≤ 1 := by
  rw [α,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => coeff_small h _

lemma two_expand (hD : ∅ ∈ D) (hC : 1 ≤ C) (v : Finset P → ℝ) (hv : v ∅ = 1) :
    (∑ S ∈ D, v S)^2 / C - 1 =
      ∑ f ∈ family Bool D, coeff C f * ∏ b, v (f b) := by
  have hm : (fun _ : Bool => (∅ : Finset P)) ∈ family Bool D := Fintype.mem_piFinset.mpr fun _ => hD
  have he : (∑ S ∈ D, v S)^2 = ∑ f ∈ family Bool D, ∏ b, v (f b) := by
    unfold family
    rw [sum_prod_piFinset D (fun _ : Bool => v),prod_const,card_univ,Fintype.card_bool]
  have hp : C ≠ 0 := by linarith
  rw [he]
  simp only [coeff,div_mul_eq_mul_div,sub_mul,one_mul,ite_mul,zero_mul,
    ←sum_div,sum_sub_distrib,sum_ite_eq',hm,↓reduceIte,hv,prod_const_one,mul_one,sub_div,div_self hp]


end
end Linnik2.Sieve.Shell

end

/- ShellLabels -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [DecidableEq P] [DecidableEq I] [Fintype I]
variable {D : Finset (Finset P)} {C : ℝ}

def labels (f : I → Bool → Finset P) (r : Slot I) := f r.1 r.2

omit [DecidableEq P] in
lemma pack (D : Finset (Finset P)) (v : I → (Bool → Finset P) → ℝ) :
    (∏ i, ∑ f ∈ family Bool D, v i f) =
      ∑ g ∈ family (Slot I) D, ∏ i, v i (fun b => g (i,b)) := by
  rw [prod_univ_sum]
  refine sum_bij (fun f _ => labels f) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro f hf
    refine Fintype.mem_piFinset.mpr fun ⟨i,b⟩ => ?_
    exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hf i) b
  · intro f _ g _ h
    exact funext fun i => funext fun b => congrFun h (i,b)
  intro g hg
  exact ⟨fun i b => g (i,b),Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr
    fun b => Fintype.mem_piFinset.mp hg (i,b),rfl⟩

lemma expansion (hD : ∅ ∈ D) (hC : 1 ≤ C) (v : I → Finset P → ℝ) (hv : ∀ i, v i ∅ = 1) :
    (∏ i, ((∑ S ∈ D, v i S)^2 / C - 1)) =
    ∑ f ∈ family (Slot I) D, α C f * ∏ j, v j.1 (f j) := by
  simp_rw [two_expand hD hC _ (hv _)]
  rw [pack]
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib,Fintype.prod_prod_type]
  rfl


end
end Linnik2.Sieve.Shell

end

/- ShellBasis -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [LinearOrder P] {Ω : P → Type*}
variable [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {c : P → ℝ} {D : Finset (Finset P)}

def basis (c : P → ℝ) (s z : Space Ω) (A : Finset P) := ∏ p ∈ A, col (c p) (s p) (z p)

def diag (Ω : P → Type*) [∀ p, Fintype (Ω p)] (c : P → ℝ) (A : Finset P) :=
  ∏ p ∈ A, c p * rate (Ω p)

def mass (Ω : P → Type*) [∀ p, Fintype (Ω p)] (c : P → ℝ) (D : Finset (Finset P)) :=
  ∑ A ∈ D, diag Ω c A

def poly (c : P → ℝ) (D : Finset (Finset P)) (s z : Space Ω) :=
  ∑ A ∈ D, basis c s z A

def centered (c : P → ℝ) (D : Finset (Finset P)) (s z : Space Ω) :=
  poly c D s z ^ 2 / mass Ω c D - 1

omit [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)] [Fintype P] [LinearOrder P] in
lemma mass_lower (h : Law Ω c) (hD : ∅ ∈ D) : 1 ≤ mass Ω c D := by
  have w (A : Finset P) (_ : A ∈ D) : 0 ≤ diag Ω c A :=
    prod_nonneg fun p _ => mul_nonneg (zero_le_one.trans (h.lo p)) rate_nn
  exact (show (1:ℝ) = diag Ω c ∅ by simp [diag]).le.trans (single_le_sum w hD)

lemma basis_norm (h : Law Ω c) (s : Space Ω) (A : Finset P) :
    (𝔼 z, basis c s z A * basis c s z A) = diag Ω c A := by
  simp only [basis,←prod_mul_distrib]
  rw [subind A (fun p x => col (c p) (s p) x * col (c p) (s p) x)]
  exact prod_congr rfl fun p _ => by simpa only [sq] using col_second (h.form p) (s p)


end
end Linnik2.Sieve.Shell

end

/- ShellOrthogonal -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [LinearOrder P] {Ω : P → Type*}
variable [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {c : P → ℝ} {D : Finset (Finset P)}

omit [∀ p, Nonempty (Ω p)] in
lemma complete (c : P → ℝ) (s z : Space Ω) (A : Finset P) :
    basis c s z A = ∏ p, if p ∈ A then col (c p) (s p) (z p) else 1 := by
  rw [←prod_filter,filter_mem_eq_inter,univ_inter]
  rfl

omit [∀ p, Nonempty (Ω p)] in
lemma orthogonal (c : P → ℝ) (s : Space Ω) {A B : Finset P} (e : A ≠ B) :
    (𝔼 z, basis c s z A * basis c s z B) = 0 := by
  have w : ¬∀ p, p ∈ A ↔ p ∈ B := fun h => e (ext h)
  push Not at w
  obtain ⟨p,h⟩ := w
  let f (p : P) (x : Ω p) := (if p ∈ A then col (c p) (s p) x else 1) *
    (if p ∈ B then col (c p) (s p) x else 1)
  simp only [complete,←prod_mul_distrib]
  rw [independent f]
  refine prod_eq_zero (mem_univ p) ?_
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · simpa only [f,a,b,↓reduceIte,mul_one] using col_mean (c p) (s p)
  simpa only [f,a,b,↓reduceIte,one_mul] using col_mean (c p) (s p)

lemma square (h : Law Ω c) (s : Space Ω) (D : Finset (Finset P)) :
    (𝔼 z, poly c D s z ^ 2) = mass Ω c D := by
  simp only [poly,sq,sum_mul_sum,partial_sum]
  apply sum_congr rfl
  intro A hA
  rw [sum_eq_single_of_mem A hA]
  · exact basis_norm h _ _
  intro B _ e
  exact orthogonal c s e.symm

lemma zero (h : Law Ω c) (s : Space Ω) (hD : ∅ ∈ D) :
    (𝔼 z, centered c D s z) = 0 := by
  have hp : mass Ω c D ≠ 0 := (zero_lt_one.trans_le (mass_lower h hD)).ne'
  simp only [centered,expect_sub_distrib,expect_const univ_nonempty,div_eq_mul_inv,←expect_mul,
    square h,mul_inv_cancel₀ hp,sub_self]


end
end Linnik2.Sieve.Shell

end

/- ShellReorder -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [LinearOrder P] {Ω : P → Type*}
variable [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {c : P → ℝ} {D : Finset (Finset P)}
variable {I : Type*} [Fintype I] [DecidableEq I]

def oneSite (s : Sites I Ω) (i : I) : Space Ω := fun p => s p i
def byPrime (Ω : P → Type*) (I : Type*) : (I → Space Ω) ≃ ((p : P) → I → Ω p) where
  toFun y p i := y i p
  invFun z i p := z p i
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ p, Nonempty (Ω p)] in
lemma reorder (s : Sites I Ω) (c : P → ℝ) (f : Slot I → Finset P) (y : I → Space Ω) :
    (∏ j, basis c (oneSite s j.1) (y j.1) (f j)) =
      ∏ p, core (c p) (s p) (grid P (Slot I) f p) (fun i => y i p) := by
  simp_rw [complete]
  rw [prod_comm]
  apply prod_congr rfl
  intro p _
  simp only [core,grid,Equiv.coe_fn_mk,prod_filter,oneSite]

omit [∀ p, Nonempty (Ω p)] in
lemma independent_term (s : Sites I Ω) (c : P → ℝ) (f : Slot I → Finset P) :
    (𝔼 y : I → Space Ω, ∏ j, basis c (oneSite s j.1) (y j.1) (f j)) =
    term (splitMean s c) f := by
  let F (p : P) := core (c p) (s p) (grid P (Slot I) f p)
  apply Eq.trans _ (independent F)
  exact Fintype.expect_equiv (byPrime Ω I) _ _ fun y => reorder s c f y


end
end Linnik2.Sieve.Shell

end

/- ShellCenter -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [LinearOrder P] {Ω : P → Type*}
variable [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {c : P → ℝ} {D : Finset (Finset P)}
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [∀ p, Nonempty (Ω p)] in
lemma expand_at (h : Law Ω c) (hD : ∅ ∈ D) (s : Sites I Ω) (y : I → Space Ω) :
    (∏ i, centered c D (oneSite s i) (y i)) =
    ∑ f ∈ family (Slot I) D, α (mass Ω c D) f *
      ∏ p, core (c p) (s p) (grid P (Slot I) f p) (fun i => y i p) := by
  simp_rw [←reorder]
  exact expansion hD (mass_lower h hD) (fun i => basis c (oneSite s i) (y i))
    fun _ => prod_empty

lemma free_total [Nonempty I] (h : Law Ω c) (hD : ∅ ∈ D) (s : Sites I Ω) :
    ∑ f ∈ family (Slot I) D, α (mass Ω c D) f * term (splitMean s c) f = 0 := by
  have y := independent (Ω:=fun _ : I => Space Ω) (fun i => centered c D (oneSite s i))
  simp_rw [zero h _ hD,expand_at h hD s,←reorder s c,partial_sum,←mul_expect,independent_term s c] at y
  exact y.trans (prod_eq_zero (mem_univ (Classical.arbitrary I)) (by rfl))

omit [∀ p, Nonempty (Ω p)] in
lemma tied_total (h : Law Ω c) (hD : ∅ ∈ D) (s : Sites I Ω) :
    (𝔼 z, ∏ i, centered c D (oneSite s i) z) =
    ∑ f ∈ family (Slot I) D, α (mass Ω c D) f * term (tied s c) f := by
  have e (z : Space Ω) := expand_at h hD s (fun _ => z)
  simp_rw [e,partial_sum,←mul_expect]
  exact sum_congr rfl fun f _ => congrArg (α (mass Ω c D) f * ·)
    (independent fun p => line (c p) (s p) (grid P (Slot I) f p))


end
end Linnik2.Sieve.Shell

end

/- ShellModel -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [LinearOrder P] {Ω : P → Type*}
variable [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {c : P → ℝ} {D : Finset (Finset P)}
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def penalty (I : Type*) [Fintype I] [DecidableEq I] (Ω : P → Type*) [∀ p, Fintype (Ω p)]
    (d : P → ℝ) := (price I * ∑ p, toll Ω d p) * scale I Ω

theorem prime_model (h : Law Ω c) (hD : ∅ ∈ D) {s : Sites I Ω} {d : P → ℝ}
    (g : Collision s d) :
    |𝔼 z, ∏ i, centered c D (oneSite s i) z| ≤ penalty I Ω d := by
  rw [tied_total h hD,←sub_zero (∑ f ∈ family (Slot I) D,
    α (mass Ω c D) f * term (tied s c) f),←free_total h hD s,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (separate D h g)
  refine sum_le_sum fun f _ => ?_
  rw [←mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (α_small (mass_lower h hD) _)


end
end Linnik2.Sieve.Shell

end

/- FineLocal -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
variable {c : ℝ}

lemma core_nn (s : I → Ω) (S : Finset (Slot I)) : 0 ≤ 𝔼 x, core c s S x := by
  let g (i : I) (z : Ω) := (if (i,true) ∈ S then col c (s i) z else 1) *
    (if (i,false) ∈ S then col c (s i) z else 1)
  have a (x : I → Ω) : core c s S x = ∏ i, g i (x i) := by
    have e : core c s S x =
        ∏ j : Slot I, if j ∈ S then col c (s j.1) (x j.1) else 1 := by
      rw [←prod_filter,filter_mem_eq_inter,univ_inter]; rfl
    simp only [e,Fintype.prod_prod_type,Fintype.prod_bool,g]
  simp_rw [a]
  rw [independent (Ω:=fun _ : I => Ω) g]
  refine prod_nonneg fun i _ => ?_
  by_cases h : (i,true) ∈ S <;> by_cases k : (i,false) ∈ S <;>
    simp only [g,h,k,↓reduceIte,mul_one,one_mul,col_mean,expect_const univ_nonempty]
  · exact expect_nonneg fun _ _ => mul_self_nonneg _
  all_goals first | exact le_rfl | exact zero_le_one

omit [Fintype I] [DecidableEq I] in
lemma local_square (hc : c*(1-rate Ω)=1) (s : Ω) :
    (𝔼 x, (1+col c s x)^2) = c := by
  simp only [add_sq,expect_add_distrib,expect_const univ_nonempty,←mul_expect,col_mean,
    col_second hc,one_pow,mul_zero,add_zero]
  linarith


end
end Linnik2.Sieve.Shell

end

/- FineMass -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
variable {c : ℝ}

lemma core_mass (hc : c*(1-rate Ω)=1) (s : I → Ω) :
    (∑ S : Finset (Slot I), 𝔼 x, core c s S x) = c^Fintype.card I := by
  rw [←joint_sum]
  have e (x : I → Ω) : (∑ S : Finset (Slot I), core c s S x) =
      ∏ i, (1+col c (s i) (x i))^2 := by
    have f : (univ : Finset (Slot I)).powerset = univ := by ext; simp
    have h : (∏ j : Slot I, (1+col c (s j.1) (x j.1))) =
        ∑ S ∈ (univ : Finset (Slot I)).powerset, core c s S x := by
      unfold core
      rw [prod_one_add]
    rw [f,Fintype.prod_prod_type] at h
    simpa only [core,Fintype.prod_bool,sq] using h.symm
  simp_rw [e]
  rw [independent (Ω:=fun _ : I => Ω) (fun i x => (1+col c (s i) x)^2)]
  simp only [local_square hc,prod_const,card_univ]


end
end Linnik2.Sieve.Shell

end

/- FineEnvelope -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [DecidableEq P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c d : P → ℝ}

def envelope (s : Sites I Ω) (c d : P → ℝ) (p : P) (S : Finset (Slot I)) :=
  splitMean s c p S + toll Ω d p

omit [DecidableEq P] [Fintype P] [Fintype I] [DecidableEq I] [∀ p, Nonempty (Ω p)]
    [∀ p, DecidableEq (Ω p)] in
lemma toll_nn (g : ∀ p, 0 ≤ d p) (p : P) : 0 ≤ toll Ω d p := add_nonneg (by positivity) (mul_nonneg (g p) rate_nn)

omit [DecidableEq P] [Fintype P] in
lemma env_sum (h : Law Ω c) (s : Sites I Ω) (d : P → ℝ) (p : P) :
    (∑ S, envelope s c d p S) = (c p)^Fintype.card I + price I * toll Ω d p := by
  simp only [envelope,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,price]
  rw [show (∑ S, splitMean s c p S) = _ from core_mass (h.form p) (s p)]

omit [DecidableEq P] [Fintype P] in
lemma env_one (h : Law Ω c) (g : Collision s d) (p : P) :
    1 ≤ ∑ S, envelope s c d p S := by
  rw [env_sum h]
  exact le_add_of_le_of_nonneg (one_le_pow₀ (h.lo _))
    (mul_nonneg (Nat.cast_nonneg _) (toll_nn g.1 p))

omit [DecidableEq P] [Fintype P] in
lemma env_le (h : Law Ω c) (g : Collision s d) (p : P) :
    (∑ S, envelope s c d p S) ≤ (c p)^Fintype.card I * Real.exp (price I * toll Ω d p) := by
  rw [env_sum h]
  have hn : 0 ≤ price I * toll Ω d p := mul_nonneg (Nat.cast_nonneg _) (toll_nn g.1 p)
  have hc : 1 ≤ (c p)^Fintype.card I := one_le_pow₀ (h.lo _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (zero_le_one.trans hc))
  rw [mul_add,mul_one,add_comm]
  exact add_le_add (le_mul_of_one_le_left hn hc) le_rfl


end
end Linnik2.Sieve.Shell

end

/- FineTensor -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [DecidableEq P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c d : P → ℝ}

def friction (I : Type*) [Fintype I] [DecidableEq I] (Ω : P → Type*) [∀ p, Fintype (Ω p)]
    (d : P → ℝ) := price I * ∑ p, toll Ω d p

omit [DecidableEq P] in
lemma env_full (h : Law Ω c) (g : Collision s d) :
    (∏ p, ∑ S, envelope s c d p S) ≤
      (∏ p, c p)^Fintype.card I * Real.exp (friction I Ω d) := by
  simp only [friction,mul_sum,Real.exp_sum,←prod_pow,←prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => zero_le_one.trans (env_one h g _)) fun _ _ => env_le h g _

theorem fine_separate (D : Finset (Finset P)) (h : Law Ω c) (g : Collision s d) :
    (∑ f ∈ family (Slot I) D, |term (tied s c) f - term (splitMean s c) f|) ≤
    friction I Ω d * ((∏ p, c p)^Fintype.card I * Real.exp (friction I Ω d)) := by
  have t (p : P) (v : Finset (Slot I)) : |tied s c p v - splitMean s c p v| ≤ toll Ω d p :=
    local_error (h.form p) (h.lo p) (h.hi p) _ _ (g.1 p) (g.2 p)
  apply (family_diff D (tied s c) (splitMean s c)).trans
  apply (tensor _ _ (envelope s c d) (toll Ω d) ?_ ?_ (env_one h g) (toll_nn g.1) t).trans
  · exact mul_le_mul_of_nonneg_left (env_full h g)
      (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => toll_nn g.1 _))
  · intro p v
    have b : 0 ≤ splitMean s c p v := core_nn _ _
    rw [←sub_add_cancel (tied s c p v) (splitMean s c p v)]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg b,add_comm]
    exact add_le_add le_rfl (t p v)
  intro p v
  have b : 0 ≤ splitMean s c p v := core_nn _ _
  rw [abs_of_nonneg b]
  exact le_add_of_nonneg_right (toll_nn g.1 _)


end
end Linnik2.Sieve.Shell

end

/- FineExpand -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [LinearOrder P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c d : P → ℝ}
variable {D : Finset (Finset P)}

omit [∀ p, Nonempty (Ω p)] [LinearOrder P] [Fintype P] in
lemma plain (s : Sites I Ω) (c : P → ℝ) (D : Finset (Finset P)) (y : I → Space Ω) :
    (∏ i, poly c D (oneSite s i) (y i)^2) =
    ∑ f ∈ family (Slot I) D, ∏ j, basis c (oneSite s j.1) (y j.1) (f j) := by
  unfold family
  rw [sum_prod_piFinset D (fun j : Slot I => basis c (oneSite s j.1) (y j.1)),
    Fintype.prod_prod_type]
  simp only [prod_const,card_univ,Fintype.card_bool,poly]

omit [∀ p, Nonempty (Ω p)] in
lemma plain_tied (s : Sites I Ω) (c : P → ℝ) (D : Finset (Finset P)) :
    (𝔼 x, ∏ i, poly c D (oneSite s i) x ^ 2) =
    ∑ f ∈ family (Slot I) D, term (tied s c) f := by
  have e (x : Space Ω) := plain s c D (fun _ => x)
  simp_rw [e,partial_sum]
  refine sum_congr rfl fun f _ => ?_
  apply Eq.trans _ (independent fun p => line (c p) (s p) (grid P (Slot I) f p))
  exact expect_congr rfl fun x _ => reorder s c f (fun _ => x)

omit [∀ p, Nonempty (Ω p)] in
lemma plain_free (s : Sites I Ω) (c : P → ℝ) (D : Finset (Finset P)) :
    (𝔼 y : I → Space Ω, ∏ i, poly c D (oneSite s i) (y i)^2) =
    ∑ f ∈ family (Slot I) D, term (splitMean s c) f := by
  simp_rw [plain,partial_sum,independent_term s c]


end
end Linnik2.Sieve.Shell

end

/- BinFiber -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P J K : Type*} [Fintype P] [Fintype J] [Fintype K]
variable [DecidableEq P] [DecidableEq J] [DecidableEq K]

abbrev Part (b : P → J) (j : J) := {p // b p = j}

def gather (b : P → J) (A : Type*) : (P → A) ≃ ((j : J) → Part b j → A) where
  toFun x _ p := x p.val
  invFun x p := x (b p) ⟨p,rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext j p
    obtain ⟨p,rfl⟩ := p
    rfl

def load (b : P → J) (j : J) (S : Finset P) :=
  (univ.filter fun p : Part b j => p.val ∈ S).card

def sheet (b : P → J) (k : J → ℕ) : Finset (Finset P) :=
  univ.filter fun S : Finset P => ∀ j, load b j S ≤ k j

def admissible (l : ℕ) (z : P → Finset K) :=
  ∀ i, (univ.filter fun p => i ∈ z p).card ≤ l

omit [DecidableEq P] [Fintype K] in
lemma admissible_of_small (l : ℕ) (z : P → Finset K)
    (h : (univ.filter fun p => z p ≠ ∅).card ≤ l) :
    admissible l z := by
  intro i
  apply le_trans _ h
  apply card_le_card
  exact fun p hp => mem_filter.mpr ⟨mem_univ _,ne_empty_of_mem (mem_filter.mp hp).2⟩

lemma in_sheet {b : P → J} {k : J → ℕ} {S : Finset P} :
    S ∈ sheet b k ↔ ∀ j, load b j S ≤ k j :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma family_iff (b : P → J) (k : J → ℕ) (f : K → Finset P) :
    f ∈ family K (sheet b k) ↔ ∀ j, admissible (k j) (gather b _ (grid P K f) j) := by
  simp only [family,Fintype.mem_piFinset,in_sheet,load,admissible,
    gather,Equiv.coe_fn_mk,grid_mem]
  exact forall_comm


end
end Linnik2.Sieve.Shell.Bins

end

/- BinFactor -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P J K : Type*} [Fintype P] [Fintype J] [Fintype K]
variable [DecidableEq P] [DecidableEq J] [DecidableEq K]

open scoped Classical

def kept (l : ℕ) (v : P → Finset K → ℝ) :=
  ∑ z : P → Finset K, if admissible l z then ∏ p, v p (z p) else 0

lemma complete (b : P → J) (k : J → ℕ) (v : P → Finset K → ℝ) :
    ∑ f ∈ family K (sheet b k), ∏ p, v p (grid P K f p) =
      ∏ j, kept (k j) (fun p : Part b j => v p.val) := by
  unfold kept
  rw [Fintype.prod_sum,←Equiv.sum_comp (gather b (Finset K)),
    ←Equiv.sum_comp (grid P K)]
  have r : family K (sheet b k) = univ.filter fun f : K → Finset P =>
      f ∈ family K (sheet b k) := by ext; simp
  rw [r,sum_filter]
  refine sum_congr rfl fun f _ => ?_
  simp only [prod_ite_zero,mem_univ,true_implies,family_iff]
  split
  · exact (Fintype.prod_fiberwise b (fun p => v p (grid P K f p))).symm
  rfl


end
end Linnik2.Sieve.Shell.Bins

end

/- BinError -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P J K : Type*} [Fintype P] [Fintype J] [Fintype K]
variable [DecidableEq P] [DecidableEq J] [DecidableEq K]

open scoped Classical
def boost (S : Finset K) : ℝ := if S ≠ ∅ then 2 else 1

omit [DecidableEq P] [Fintype K] in
lemma boost_id (x : P → Finset K) :
    (∏ p, boost (x p)) = (2:ℝ) ^ (univ.filter fun p => x p ≠ ∅).card := by
  unfold boost
  rw [prod_ite,prod_const_one,mul_one,prod_const]

theorem discard (v : P → Finset K → ℝ) (l : ℕ) :
    |kept l v - (∏ p, ∑ S, v p S)| * 2^l ≤ ∏ p, ∑ S, boost S * |v p S| := by
  unfold kept
  rw [Fintype.prod_sum,←sum_sub_distrib,Fintype.prod_sum]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ)≤2^l)).trans
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [prod_mul_distrib,boost_id,←abs_prod]
  split
  · rw [sub_self,abs_zero,zero_mul]
    positivity
  next h =>
    rw [zero_sub,abs_neg,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge (mt (admissible_of_small l x) h)))
      (abs_nonneg _)


end
end Linnik2.Sieve.Shell.Bins

end

/- BinBoost -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq Ω] {c : ℝ}

lemma local_boost (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (hb : c ≤ 2) (s : I → Ω) :
    (∑ S : Finset (Slot I), boost S * |𝔼 x, line c s S x|) ≤
      Real.exp (price I * 8 * rate Ω) := by
  apply le_trans _ (Real.add_one_le_exp _)
  have r := rate_nn (Ω:=Ω)
  calc
    _ ≤ ∑ S : Finset (Slot I), (8*rate Ω + (if S=∅ then 1 else 0)) := by
      apply sum_le_sum
      intro S _
      have h := (abs_expect_le _ _).trans (line_abs hc hn hb s S)
      rcases eq_empty_or_nonempty S with rfl|u
      · simpa [baseline,boost] using h.trans (le_add_of_nonneg_left
          (by positivity : 0 ≤ 8*rate Ω))
      rw [boost,ite_eq_left u.ne_empty,ite_eq_right u.ne_empty,add_zero]
      rw [baseline,ite_eq_left u] at h
      linarith only [h]
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
      simp [price,mul_assoc]


end
end Linnik2.Sieve.Shell.Bins

end

/- BinDistance -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c : P → ℝ} {k : ℕ}
open Real

def localError (I : Type*) [Fintype I] [DecidableEq I] (A : ℝ) (k : ℕ) :=
  exp (price I * 8 * A) / 2^k

lemma localError_nn (I : Type*) [Fintype I] [DecidableEq I] (A : ℝ) (k : ℕ) :
    0 ≤ localError I A k := by unfold localError; positivity

lemma distance (h : Law Ω c) (s : Sites I Ω) {A : ℝ} (g : (∑ p, rate (Ω p)) ≤ A) :
    |kept k (tied s c) - ∏ p, ∑ S, tied s c p S| ≤ localError I A k := by
  rw [localError,le_div_iff₀ (by positivity)]
  apply (discard _ _).trans
  apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left g
    (by unfold price; positivity)))
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod₀
  · intro p _
    apply sum_nonneg
    intro S _
    exact mul_nonneg (by unfold boost; split <;> norm_num) (abs_nonneg _)
  exact fun p _ => local_boost (h.form p) (h.lo p) (h.hi p) (s p)


end
end Linnik2.Sieve.Shell.Bins

end

/- BinOne -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq Ω] {c : ℝ}

omit [DecidableEq I] [Nonempty Ω] in
lemma line_expand (s : I → Ω) (x : Ω) :
    (∑ S : Finset (Slot I), line c s S x) = ∏ i, (1+col c (s i) x)^2 := by
  have f : (univ : Finset (Slot I)).powerset = univ := by ext; simp
  have h : (∏ j : Slot I, (1+col c (s j.1) x)) =
      ∑ S ∈ (univ : Finset (Slot I)).powerset, line c s S x := by
    unfold line core
    rw [prod_one_add]
  rw [f,Fintype.prod_prod_type] at h
  simpa only [Fintype.prod_bool,sq] using h.symm

omit [Nonempty Ω] [DecidableEq I] in
lemma line_mass (hc : c*(1-rate Ω)=1) (s : I → Ω) (x : Ω) :
    (∏ i, (1+col c (s i) x)^2) =
      if x ∈ univ.image s then 0 else c^(2*Fintype.card I) := by
  split
  next h =>
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact prod_eq_zero (mem_univ i) (by rw [col_hit hc];norm_num)
  next h =>
    have e (i : I) : x ≠ s i := fun t => h (mem_image.mpr ⟨i,mem_univ _,t.symm⟩)
    have d (i : I) : 1+col c (s i) x = c := by rw [col_off c (e i)];linarith
    simp only [d,prod_const,card_univ,pow_mul]


end
end Linnik2.Sieve.Shell.Bins

end

/- BinTotal -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq Ω] {c : ℝ}

omit [DecidableEq I] in
lemma mean_away (S : Finset Ω) (z : ℝ) :
    (𝔼 x : Ω, if x ∈ S then 0 else z) = z*(1-(S.card:ℝ)*rate Ω) := by
  have v (x : Ω) : (if x ∈ S then 0 else z) = z*(1 - if x ∈ S then 1 else 0) := by
    split <;> ring
  simp only [v,←mul_expect,expect_sub_distrib,expect_const univ_nonempty]
  rw [expect_eq_sum_div_card,sum_boole,card_univ]
  have w : univ.filter (fun x => x ∈ S) = S := by ext; simp
  rw [w,rate,div_eq_mul_inv]

omit [DecidableEq I] in
theorem line_total (hc : c*(1-rate Ω)=1) (s : I → Ω) :
    (∑ S : Finset (Slot I), 𝔼 x, line c s S x) =
      c^(2*Fintype.card I) * (1-((univ.image s).card:ℝ)*rate Ω) := by
  rw [←joint_sum]
  simp_rw [line_expand,line_mass hc]
  exact mean_away _ _



end
end Linnik2.Sieve.Shell.Bins

end

/- BinExact -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq Ω] {c : ℝ}

omit [DecidableEq I] [Nonempty Ω] in
lemma line_lower (hc : c*(1-rate Ω)=1) (s : I → Ω) :
    0 ≤ ∑ S : Finset (Slot I), 𝔼 x, line c s S x := by
  rw [←joint_sum]
  apply expect_nonneg
  intro x _
  simp only [line_expand,line_mass hc]
  split
  · exact le_rfl
  rw [pow_mul]
  positivity

omit [DecidableEq I] in
lemma line_upper (hc : c*(1-rate Ω)=1) (hn : 1 ≤ c) (s : I → Ω)
    {d : ℕ} (hd : d ≤ (univ.image s).card) :
    (∑ S : Finset (Slot I), 𝔼 x, line c s S x) ≤ c^(Fintype.card I) * c^(Fintype.card I - d) := by
  have h : d ≤ Fintype.card I := hd.trans (card_image_le.trans_eq card_univ)
  have hc' := zero_lt_one.trans_le hn
  have hr : rate Ω ≤ 1 := by
    have a : 0 < 1-rate Ω := pos_of_mul_pos_right (hc.trans_gt zero_lt_one) hc'.le
    exact (sub_pos.mp a).le
  have e : 1-((univ.image s).card:ℝ)*rate Ω ≤ (1-rate Ω)^d := by
    have j := one_add_mul_le_pow (by linarith only [hr] : -2 ≤ -rate Ω) d
    rw [mul_neg,←sub_eq_add_neg,←sub_eq_add_neg] at j
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) rate_nn) _).trans j
  rw [line_total hc]
  apply (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq
  have r : c^d*(1-rate Ω)^d = 1 := by rw [←mul_pow,hc,one_pow]
  rw [two_mul,pow_add,mul_assoc,←mul_one (c^(_-d)),←r,
    ←mul_assoc (c^(_-d)),←pow_add c (_-d),Nat.sub_add_cancel h,r]


end
end Linnik2.Sieve.Shell.Bins

end

/- BinRelative -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c : P → ℝ} {k : ℕ}
open Real

def localCost (I : Type*) [Fintype I] (c : ℝ) (d : ℕ) :=
  c^(Fintype.card I) * c^(Fintype.card I - d)

lemma cost_lower (I : Type*) [Fintype I] {c : ℝ} (h : 1 ≤ c) (d : ℕ) :
    1 ≤ localCost I c d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) (one_le_pow₀ h)

theorem relative (h : Law Ω c) {A : ℝ} (g : (∑ p, rate (Ω p)) ≤ A)
    {d : P → ℕ} (t : ∀ p, d p ≤ (univ.image (s p)).card) :
    |kept k (tied s c)| ≤ exp (localError I A k) * ∏ p, localCost I (c p) (d p) := by
  have a : 1 ≤ ∏ p, localCost I (c p) (d p) :=
    one_le_prod₀ fun p _ => cost_lower _ (h.lo p) _
  have e := (abs_sub_abs_le_abs_sub _ _).trans (distance (k:=k) h s g)
  have b : 0 ≤ ∏ p, ∑ S, tied s c p S := prod_nonneg fun p _ =>
    line_lower (h.form p) (s p)
  rw [abs_of_nonneg b] at e
  apply (sub_le_iff_le_add.mp e).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
    (zero_le_one.trans a))
  rw [add_mul,one_mul]
  apply add_le_add (le_mul_of_one_le_right (localError_nn _ _ _) a)
  exact prod_le_prod₀ (fun p _ => line_lower (h.form p) (s p))
    (fun p _ => line_upper (h.form p) (h.lo p) (s p) (t p))


end
end Linnik2.Sieve.Shell.Bins

end

/- BinRows -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [LinearOrder P] [Fintype I] [DecidableEq I]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c : P → ℝ} {k : ℕ}
open Real
variable {J : Type*} [DecidableEq J] [Fintype J] {b : P → J} {u : J → ℕ}

def light (Ω : P → Type*) [∀ p, Fintype (Ω p)] (b : P → J) (A : ℝ) :=
  ∀ j, (∑ p : Part b j, rate (Ω p.val)) ≤ A

omit [Fintype J] in
lemma row (h : Law Ω c) {A : ℝ} (g : light Ω b A)
    {d : P → ℕ} (t : ∀ p, d p ≤ (univ.image (s p)).card) (j : J) (k : ℕ) :
    |kept k (fun p : Part b j => tied s c p.val)| ≤
      exp (localError I A k) * ∏ p : Part b j, localCost I (c p.val) (d p.val) := by
  have hl : Law (fun p : Part b j => Ω p.val) (fun p => c p.val) :=
    ⟨fun p => h.form p.val,fun p => h.lo p.val,fun p => h.hi p.val⟩
  have v := relative (P:=Part b j) (I:=I) (Ω:=fun p => Ω p.val) (c:=fun p => c p.val)
    (k:=k) (A:=A) (s:=fun p => s p.val) hl (g j) (d:=fun p => d p.val) (fun p => t p.val)
  exact v

theorem binned (h : Law Ω c) {A : ℝ} (g : light Ω b A)
    {d : P → ℕ} (t : ∀ p, d p ≤ (univ.image (s p)).card) (u : J → ℕ) :
    |𝔼 x, ∏ i, poly c (sheet b u) (oneSite s i) x ^ 2| ≤
      exp (∑ j, localError I A (u j)) * ∏ p, localCost I (c p) (d p) := by
  rw [plain_tied]
  unfold term
  rw [complete,abs_prod,Real.exp_sum,←Fintype.prod_fiberwise b
    (fun p => localCost I (c p) (d p)),←prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => row h g t j _)


end
end Linnik2.Sieve.Shell.Bins

end

/- ShellCycle -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)] [LinearOrder P]
variable {n l a b : ℕ} [NeZero n] [NeZero l] {F : ℤ → ℝ}
variable {H r Z : ℕ}

lemma joint_cycle (e : ∀ i, l.Coprime (q i)) (h : Pairwise fun i j => (q i).Coprime (q j))
    (c : Cycle l F) (w : ∀ z, |F z| ≤ 1)
    (T : Finset P) (f : (p : P) → Rings q p → ℝ) (hf : ∀ p x, 0 ≤ f p x ∧ f p x ≤ 1)
    (u : ℕ) (a : ℤ) :
    |(∑ i ∈ range u, F (a+i) * together f T (a+i)) - u * (avg l F * ∏ p ∈ T, 𝔼 z, f p z)| ≤
      2*(↑(l*∏ p ∈ T, q p : ℕ):ℝ) := by
  let : NeZero (∏ j ∈ T, q j) := ⟨(prod_pos fun j _ => NeZero.pos (q j)).ne'⟩
  have g := cycle f T
  have cop : l.Coprime (∏ p ∈ T, q p) := Nat.coprime_prod_right_iff.mpr fun p _ => e p
  have cyc := (c.extend (dvd_mul_right l (∏ p ∈ T, q p))).mul (g.extend (dvd_mul_left _ _))
  rw [←joint_mean h f,←average_crt c g cop]
  apply (interval_error cyc u a).trans
  apply mul_le_of_le_one_right (by positivity)
  rw [←avg_one (l*∏ p ∈ T, q p)]
  apply avg_mono
  intro x
  rw [abs_mul,together,abs_prod]
  apply (mul_le_of_le_one_left (prod_nonneg (fun _ _ => abs_nonneg _)) (w x)).trans
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
  rw [abs_of_nonneg (hf _ _).1]
  exact (hf _ _).2


end
end Linnik2.Sieve.Shell

end

/- ShellTests -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)] [LinearOrder P]
variable {n l a b : ℕ} [NeZero n] [NeZero l] {F : ℤ → ℝ}
variable {H r Z : ℕ}

def cost (n H r Z : ℕ) := (2:ℝ)*(Z*H^r)/n

lemma periodic_tests (e : ∀ i, l.Coprime (q i)) (h : Pairwise fun i j => (q i).Coprime (q j))
    (c : Cycle l F) (w : ∀ z, |F z| ≤ 1) (hl : l ≤ Z)
    (hh : 1 ≤ H) (hq : ∀ p, q p ≤ H) (hb : b ≤ n) :
    Tests (sample (n:=n) q) (fun z => segment a b z * F z.val)
      ((↑(b-a:ℕ):ℝ)/n * avg l F) (cost n H r Z) r := by
  intro T hT f hf
  have k := joint_cycle e h c w T f hf (b-a) a
  have j : (𝔼 z : ZMod n, segment a b z * F z.val * ∏ p ∈ T, f p (sample q z p)) =
      (∑ i ∈ range (b-a), F (a+i) * together f T (a+i)) / n := by
    simpa only [sample,together,Int.cast_natCast,mul_assoc] using
      (segment_mean (a:=a) hb (fun x => F x * together f T x))
  unfold cost
  rw [j,mul_assoc ((↑(b-a:ℕ):ℝ)/n),div_mul_eq_mul_div,←sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply k.trans
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul hl (length_control hh hq hT))
    (by norm_num)


end
end Linnik2.Sieve.Shell

end

/- ShellNormalize -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I P α : Type*} {Ω : P → Type*} [∀ p, DecidableEq (Ω p)]
variable [Fintype P] [LinearOrder P] [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [Fintype α] [Fintype I]
variable {m : α → ℝ} {w ε A : ℝ} {r : ℕ} {a : α → Space Ω} {c : P → ℝ}

def cutA (I : Type*) [Fintype I] (Ω : P → Type*) [∀ p, Fintype (Ω p)] (ε A : ℝ) (r : ℕ) :=
  ε*(Fintype.card P+1 : ℝ)^r + A*tail (∑ p, (Fintype.card I : ℝ)*rate (Ω p)) r

lemma normalize (h : Tests a m w ε r) (hm : ∀ x, 0 ≤ m x) (hw : 0 ≤ w) (hw' : w ≤ A)
    (hA : 0 < A) (he : 0 ≤ ε) (s : Sites I Ω) (hc : ∀ p, 1 ≤ c p) :
    |fragment m (screen s c a) univ - fragment (fun _ => w) (screen s c id) univ| ≤
    (∏ p, c p)^Fintype.card I * cutA I Ω ε A r := by
  have t : Tests a (fun x => A⁻¹*m x) (A⁻¹*w) (A⁻¹*ε) r := by
    intro T hT f hf
    simp only [mul_assoc,←mul_expect,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hA)]
    exact mul_le_mul_of_nonneg_left (h T hT f hf) (by positivity)
  have g := t.part (fun x => mul_nonneg (by positivity) (hm x)) (by positivity)
    (by rwa [inv_mul_le_iff₀ hA,mul_one]) (by positivity) s univ hc
  simp only [fragment,mul_assoc,←mul_expect,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hA)] at g
  simp only [fragment,←mul_expect]
  apply ((inv_mul_le_iff₀ hA).mp g).trans_eq
  unfold cutA cut
  field_simp


end
end Linnik2.Sieve.Shell

end

/- ShellGap -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)] [LinearOrder P]
variable {n l a b : ℕ} [NeZero n] [NeZero l] {F : ℤ → ℝ}
variable {H r Z : ℕ} [Fintype P]
variable {I : Type*} [Fintype I] {c : P → ℝ} {A : ℝ}

def refValue (s : Sites I (Rings q)) (c : P → ℝ) := 𝔼 x, ∏ i, screen s c id x i

def gap (s : Sites I (Rings q)) (c : P → ℝ) (a b n l : ℕ) [NeZero n] (F : ℤ → ℝ) :=
  (𝔼 z : ZMod n, segment a b z * F z.val * ∏ i, screen s c (sample q) z i) -
    ((↑(b-a:ℕ):ℝ)/n * avg l F) * refValue s c

omit [NeZero l] in
lemma gap_sub (s : Sites I (Rings q)) (c : P → ℝ) (G : ℤ → ℝ) :
    gap s c a b n l (fun z => F z-G z) = gap s c a b n l F - gap s c a b n l G := by
  simp only [gap,avg,sum_sub_distrib,sub_div,mul_sub,sub_mul,expect_sub_distrib]
  ring

lemma positive_step (e : ∀ i, l.Coprime (q i)) (h : Pairwise fun i j => (q i).Coprime (q j))
    (d : Cycle l F) (w : ∀ z, |F z| ≤ 1) (hl : l ≤ Z)
    (hh : 1 ≤ H) (hq : ∀ p, q p ≤ H) (hb : b ≤ n)
    (f : ∀ z, 0 ≤ F z) (hL : avg l F ≤ A) (hA : 0 < A)
    (s : Sites I (Rings q)) (hc : ∀ p, 1 ≤ c p) (r : ℕ) :
    |gap s c a b n l F| ≤ (∏ p, c p)^Fintype.card I * cutA I (Rings q) (cost n H r Z) A r := by
  have x : (↑(b-a:ℕ):ℝ)/n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (Nat.sub_le b a).trans hb)
    (Nat.cast_nonneg _)
  have y := avg_nonneg l f
  have t := normalize (periodic_tests (a:=a) (r:=r) e h d w hl hh hq hb)
    (fun z => mul_nonneg (segment_nn _ _ _) (f _)) (by positivity)
    ((mul_le_of_le_one_left y x).trans hL) hA (by unfold cost;positivity) s hc
  simpa only [gap,refValue,fragment,←mul_expect] using t


end
end Linnik2.Sieve.Shell

end

/- ShellSigned -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P : Type*} {q : P → ℕ} [∀ p, NeZero (q p)] [LinearOrder P]
variable {n l a b : ℕ} [NeZero n] [NeZero l] {F : ℤ → ℝ}
variable {H r Z : ℕ} [Fintype P]
variable {I : Type*} [Fintype I] {c : P → ℝ} {A : ℝ}

lemma signed_step (e : ∀ i, l.Coprime (q i)) (h : Pairwise fun i j => (q i).Coprime (q j))
    (d : Cycle l F) (w : ∀ z, |F z| ≤ 1) (hl : l ≤ Z)
    (hh : 1 ≤ H) (hq : ∀ p, q p ≤ H) (hb : b ≤ n)
    (hL : avg l (fun z => |F z|) ≤ A) (hA : 0 < A)
    (s : Sites I (Rings q)) (hc : ∀ p, 1 ≤ c p) (r : ℕ) :
    |gap s c a b n l F| ≤ 2*(∏ p, c p)^Fintype.card I * cutA I (Rings q) (cost n H r Z) A r := by
  let u := fun z => max (F z) 0
  let v := fun z => max (-(F z)) 0
  have j : ∀ z, u z ≤ |F z| := fun z => max_le (le_abs_self _) (abs_nonneg _)
  have k : ∀ z, v z ≤ |F z| := fun z => max_le (neg_le_abs _) (abs_nonneg _)
  have hu : ∀ z, 0 ≤ u z := fun _ => le_max_right _ _
  have hv : ∀ z, 0 ≤ v z := fun _ => le_max_right _ _
  have p := positive_step (a:=a) (F:=u) e h (fun _ _ y => congrArg (max · 0) (d y))
    (fun z => by rw [abs_of_nonneg (hu z)]; exact (j z).trans (w z)) hl hh hq hb hu
    ((avg_mono _ j).trans hL) hA s hc r
  have m := positive_step (a:=a) (F:=v) e h (fun _ _ y => congrArg (fun i => max (-i) 0) (d y))
    (fun z => by rw [abs_of_nonneg (hv z)]; exact (k z).trans (w z)) hl hh hq hb hv
    ((avg_mono _ k).trans hL) hA s hc r
  have eq : F = fun z => u z - v z := by
    ext z
    dsimp only [u,v]
    rcases le_total (F z) 0 with t|t
    · rw [max_eq_right t,max_eq_left (neg_nonneg.mpr t),zero_sub,neg_neg]
    rw [max_eq_left t,max_eq_right (neg_nonpos.mpr t),sub_zero]
  rw [eq,gap_sub,mul_assoc (2:ℝ),two_mul]
  exact (abs_sub ..).trans (add_le_add p m)


end
end Linnik2.Sieve.Shell

end

/- ShellUnion -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P J : Type*} [DecidableEq P] [DecidableEq J] [Fintype P] [Fintype J]
variable {D : Finset (Finset P)} {z : ℕ} {q : P → ℕ}

omit [Fintype P] [Fintype J] in
lemma product_dvd (f : J → Finset P) (x : Finset J) :
    (∏ p ∈ x.biUnion f, q p) ∣ (∏ j ∈ x, ∏ p ∈ f j, q p) := by
  induction x using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    rw [biUnion_insert,prod_insert hj]
    apply dvd_trans _ (mul_dvd_mul_left (∏ p ∈ f j, q p) ih)
    rw [←prod_union_inter]
    exact dvd_mul_right _ _

omit [Fintype P] in
lemma period_limit [∀ p, NeZero (q p)]
    (hd : ∀ S ∈ D, (∏ p ∈ S, q p) ≤ z) {f : J → Finset P} (hf : f ∈ family J D) :
    (∏ p ∈ univ.biUnion f, q p) ≤ z^Fintype.card J := by
  apply (Nat.le_of_dvd (prod_pos fun _ _ => prod_pos fun _ _ => NeZero.pos _)
    (product_dvd (q:=q) f univ)).trans
  simp only [family,Fintype.mem_piFinset] at hf
  simpa only [prod_const,card_univ] using
    (prod_le_prod₀ (s:=univ) (f:=fun j => ∏ p ∈ f j, q p) (g:=fun _ => z) (fun _ _ => Nat.zero_le _)
      (fun j _ => hd _ (hf j)))

lemma inactive {f : J → Finset P} {p : P} (hp : p ∉ univ.biUnion f) : grid P J f p = ∅ := by
  ext j
  simp only [grid_mem,notMem_empty,iff_false]
  exact fun h => hp (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)


end
end Linnik2.Sieve.Shell

end

/- ShellSlice -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {Q : Type*} [Fintype Q] [LinearOrder Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {b : Q → ℝ}
variable {s : Sites I (Rings u)} {f : Slot I → Finset Q}

def period (u : Q → ℕ) (f : Slot I → Finset Q) := ∏ p ∈ univ.biUnion f, u p

def slice (s : Sites I (Rings u)) (b : Q → ℝ) (f : Slot I → Finset Q) (x : ℤ) :=
  ∏ p, line (b p) (s p) (grid Q (Slot I) f p) x

omit [∀ p, NeZero (u p)] [DecidableEq I] in
lemma restrict_slice {g : (p : Q) → Rings u p → ℝ}
    (h : ∀ p ∉ univ.biUnion f, ∀ y, g p y = 1) :
    together g univ = together g (univ.biUnion f) := by
  ext x
  exact (prod_subset (subset_univ _) (fun p _ hp => h p hp (x:Rings u p))).symm

lemma slice_cycle : Cycle (period u f) (slice s b f) := by
  unfold slice
  let g (p : Q) := line (b p) (s p) (grid Q (Slot I) f p)
  change Cycle _ (together g univ)
  rw [restrict_slice (f:=f) (by intro p hp z; simp [g,inactive hp,line,core])]
  exact cycle _ _

omit [DecidableEq I] in
lemma slice_general (h : Pairwise fun i j => (u i).Coprime (u j))
    {g : (p : Q) → Rings u p → ℝ} (hg : ∀ p ∉ univ.biUnion f, ∀ y, g p y = 1) :
    avg (period u f) (together g univ) = ∏ p, 𝔼 y, g p y := by
  rw [restrict_slice hg,period,joint_mean h]
  apply prod_subset (subset_univ _)
  intro p _ hp
  simp only [hg p hp,expect_const univ_nonempty]

lemma slice_mean (h : Pairwise fun i j => (u i).Coprime (u j)) :
    avg (period u f) (slice s b f) = term (tied s b) f :=
  slice_general (f:=f) h (g:=fun p => line (b p) (s p) (grid Q (Slot I) f p))
    (by intro p hp y; simp [inactive hp,line,core])


end
end Linnik2.Sieve.Shell

end

/- ShellAbsolute -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {Q : Type*} [Fintype Q] [LinearOrder Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {b : Q → ℝ}
variable {s : Sites I (Rings u)} {f : Slot I → Finset Q}

lemma slice_unit (h : Law (Rings u) b) (x : ℤ) : |slice s b f x| ≤ 1 := by
  rw [slice,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ =>
    core_unit (h.form p) (h.lo p) (h.hi p) _ _ _

lemma slice_bound (g : Pairwise fun i j => (u i).Coprime (u j)) (h : Law (Rings u) b) :
    avg (period u f) (fun x => |slice s b f x|) ≤ allowance (Rings u) f := by
  let y (p : Q) (z : Rings u p) := |line (b p) (s p) (grid Q (Slot I) f p) z|
  simp only [slice,abs_prod]
  change avg _ (together y univ) ≤ _
  rw [slice_general (f:=f) g (by intro p hp z; simp [y,inactive hp,line,core])]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg (fun _ _ => abs_nonneg _))
    fun p _ => line_abs (h.form p) (h.lo p) (h.hi p) _ _


end
end Linnik2.Sieve.Shell

end

/- ShellSetup -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

structure Setup (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (u p)] (c : P → ℝ) (v : Q → ℝ)
    (D : Finset (Finset Q)) (H z : ℕ) : Prop where
  small : Pairwise fun i j => (q i).Coprime (q j)
  big : Pairwise fun i j => (u i).Coprime (u j)
  cross : ∀ i j, (u i).Coprime (q j)
  pos : 1 ≤ H
  cutoff : ∀ p, q p ≤ H
  one : ∀ p, 1 ≤ c p
  law : Law (Rings u) v
  zero : ∅ ∈ D
  support : ∀ S ∈ D, (∏ p ∈ S, u p) ≤ z

def disc (I : Type*) [Fintype I] (n H r z : ℕ) := cost n H r (z^Fintype.card (Slot I))

lemma Setup.single (h : Setup q u c v D H z) (s : Sites I (Rings q)) (t : Sites I (Rings u))
    (hb : b ≤ n) {f : Slot I → Finset Q} (hf : f ∈ family (Slot I) D) (r a : ℕ) :
    |gap s c a b n (period u f) (slice t v f)| ≤
    2*(∏ p, c p)^Fintype.card I * cutA I (Rings q) (disc I n H r z) (allowance (Rings u) f) r := by
  let : NeZero (period u f) := ⟨(prod_pos fun _ _ => NeZero.pos _).ne'⟩
  have e : ∀ i, (period u f).Coprime (q i) := fun i =>
    Nat.coprime_prod_left_iff.mpr fun j _ => h.cross j i
  apply signed_step e h.small slice_cycle (slice_unit h.law) (period_limit h.support hf)
    h.pos h.cutoff hb (slice_bound h.big h.law) _ s h.one
  exact prod_pos fun _ _ => base_pos


end
end Linnik2.Sieve.Shell

end

/- ShellBlend -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

def blend (s : Sites I (Rings q)) (t : Sites I (Rings u)) (c : P → ℝ) (v : Q → ℝ)
    (D : Finset (Finset Q)) (x : ZMod n) :=
  (∏ i, centered v D (oneSite t i) (sample u x)) * ∏ i, screen s c (sample q) x i

omit [LinearOrder P] [∀ p, NeZero (q p)] [NeZero n] in
lemma divided (h : Law (Rings u) v) (hD : ∅ ∈ D)
    (s : Sites I (Rings q)) (t : Sites I (Rings u)) (c : P → ℝ) (x : ZMod n) :
    segment a b x * blend s t c v D x =
    ∑ f ∈ family (Slot I) D, α (mass (Rings u) v D) f *
      (segment a b x * slice t v f x.val * ∏ i, screen s c (sample q) x i) := by
  unfold blend
  rw [expand_at h hD t (fun _ => sample u x),sum_mul,mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [slice,line,sample,Int.cast_natCast]
  ring

lemma Setup.identity (h : Setup q u c v D H z)
    (s : Sites I (Rings q)) (t : Sites I (Rings u)) :
    (𝔼 x : ZMod n, segment a b x * blend s t c v D x) -
    ((↑(b-a:ℕ):ℝ)/n * (𝔼 y, ∏ i, centered v D (oneSite t i) y)) * refValue s c =
    ∑ f ∈ family (Slot I) D, α (mass (Rings u) v D) f *
      gap s c a b n (period u f) (slice t v f) := by
  simp_rw [divided h.law h.zero,partial_sum,←mul_expect]
  rw [tied_total h.law h.zero,mul_sum,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  rw [gap,slice_mean h.big]
  ring


end
end Linnik2.Sieve.Shell

end

/- ShellCuts -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

def spill (I : Type*) [Fintype I] [DecidableEq I] (q : P → ℕ) (u : Q → ℕ)
    [∀ p, NeZero (q p)] [∀ p, NeZero (u p)] (j : ℕ) (ε : ℝ) (r : ℕ) :=
  (j : ℝ)^Fintype.card (Slot I) * (ε*(Fintype.card P+1 : ℝ)^r) +
    scale I (Rings u) * tail (∑ p, (Fintype.card I : ℝ)*rate (Rings q p)) r

omit [LinearOrder P] in
lemma cuts (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
    (D : Finset (Finset Q)) (ε : ℝ) (r : ℕ) :
    (∑ f ∈ family (Slot I) D, cutA I (Rings q) ε (allowance (Rings u) f) r) ≤
      spill I q u D.card ε r := by
  simp only [cutA,sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,spill,family,
    Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]
  rw [mul_assoc _ ε]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right (sum_allowance D)
  unfold tail
  exact div_nonneg (pow_nonneg (sum_nonneg fun _ _ => mul_nonneg (by positivity) rate_nn) _) (by positivity)


end
end Linnik2.Sieve.Shell

end

/- ShellInterval -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

theorem Setup.interval (h : Setup q u c v D H z) (s : Sites I (Rings q)) (t : Sites I (Rings u))
    (hb : b ≤ n) (r a : ℕ) :
    |(𝔼 x : ZMod n, segment a b x * blend s t c v D x) -
      ((↑(b-a:ℕ):ℝ)/n * (𝔼 y, ∏ i, centered v D (oneSite t i) y)) * refValue s c| ≤
    2*(∏ p, c p)^Fintype.card I * spill I q u D.card (disc I n H r z) r := by
  rw [h.identity s t]
  apply (abs_sum_le_sum_abs _ _).trans
  have hn : 0 ≤ ∏ p, c p := prod_nonneg fun p _ => zero_le_one.trans (h.one p)
  apply le_trans _ (mul_le_mul_of_nonneg_left (cuts q u D (disc I n H r z) r) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun f hf => ?_
  rw [abs_mul]
  apply le_trans _ (h.single s t hb hf r a)
  exact mul_le_of_le_one_left (abs_nonneg _) (α_small (mass_lower h.law h.zero) _)


end
end Linnik2.Sieve.Shell

end

/- ShellWindow -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

omit [DecidableEq I] in
lemma ref_bound (s : Sites I (Rings q)) (hc : ∀ p, 1 ≤ c p) :
    |refValue s c| ≤ (∏ p, c p)^Fintype.card I := by
  apply (abs_expect_le _ _).trans
  apply le_trans _ (expect_const (univ_nonempty (α:=Space (Rings q))) _).le
  apply expect_le_expect
  intro x _
  rw [abs_prod,←card_univ,←prod_const]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [screen,abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
  have w := zero_le_one.trans (hc p)
  unfold avoid hit
  split <;> simp [abs_of_nonneg w,w]

theorem Setup.window [Nonempty I] (h : Setup q u c v D H z) (s : Sites I (Rings q))
    {t : Sites I (Rings u)} {d : Q → ℝ} (g : Collision t d) (hb : b ≤ n) (r a : ℕ) :
    |𝔼 x : ZMod n, segment a b x * blend s t c v D x| ≤
    (∏ p, c p)^Fintype.card I *
      (2*spill I q u D.card (disc I n H r z) r + penalty I (Rings u) d) := by
  have l := h.interval s t hb r a
  have k := prime_model h.law h.zero g
  have w : (↑(b-a:ℕ):ℝ)/n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (Nat.sub_le b a).trans hb)
    (Nat.cast_nonneg _)
  have j := (mul_le_of_le_one_left (abs_nonneg _) w).trans k
  have p := mul_le_mul j (ref_bound s h.one) (abs_nonneg _) ((abs_nonneg _).trans k)
  rw [←abs_of_nonneg (show 0 ≤ (↑(b-a:ℕ):ℝ)/n by positivity),←abs_mul,←abs_mul] at p
  have y := (abs_add_le _ _).trans (add_le_add l p)
  rw [sub_add_cancel] at y
  exact y.trans_eq (by ring)


end
end Linnik2.Sieve.Shell

end

/- ShellWrap -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

def shell (u : Q → ℕ) [∀ p, NeZero (u p)] (v : Q → ℝ) (D : Finset (Finset Q)) (x : ZMod n) :=
  centered v D (fun _ => 0) (sample u x)

def signal (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (u p)] (c : P → ℝ) (v : Q → ℝ)
    (D : Finset (Finset Q)) (x : ZMod n) := shell u v D x * rough q c x

lemma col_eq (x y : ZMod n) (m : ℕ) (c : ℝ) {k : Bool} [NeZero m]
    (e : decide (x.val < y.val) = k) :
    col c 0 (↑(x-y).val : ZMod m) = col c (bump n m k + ↑y.val) (↑x.val : ZMod m) := by
  have h := unit_eq x y m e
  unfold avoid at h
  rw [col,cent,col,cent,sub_right_inj.mp h]

omit [LinearOrder Q] [Fintype Q] [Fintype I] [DecidableEq I] in
lemma shell_eq (x : ZMod n) (y : I → ZMod n) (k : I → Bool)
    (e : wrap (fun i => (y i).val) x = k) (i : I) :
    shell u v D (x-y i) = centered v D (oneSite (points u y k) i) (sample u x) := by
  unfold shell centered poly
  congr 3
  exact sum_congr rfl fun S _ => prod_congr rfl fun p _ => col_eq x (y i) (u p) (v p) (congrFun e i)


end
end Linnik2.Sieve.Shell

end

/- ShellBridge -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

omit [LinearOrder P] [∀ p, NeZero (q p)] [LinearOrder Q] [Fintype Q] [DecidableEq I] in
lemma zone_bridge (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (u p)] (c : P → ℝ)
    (v : Q → ℝ) (D : Finset (Finset Q)) (x : ZMod n) (y : I → ZMod n) (k : I → Bool) :
    zone (fun i => (y i).val) k x * (∏ i, signal q u c v D (x-y i)) =
    zone (fun i => (y i).val) k x * blend (points q y k) (points u y k) c v D x := by
  by_cases e : wrap (fun i => (y i).val) x = k
  · unfold signal blend
    rw [prod_mul_distrib]
    simp_rw [shell_eq x y k e]
    refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun i _ => ?_))
    exact prod_congr rfl fun p _ => congrArg (c p * ·)
      (unit_eq x (y i) (q p) (k:=k i) (congrFun e i))
  simp [zone,e]


end
end Linnik2.Sieve.Shell

end

/- ShellWrapped -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

theorem Setup.wrapped [Nonempty I] (h : Setup q u c v D H z) (y : I → ZMod n)
    {d : (I → Bool) → Q → ℝ} (g : ∀ k, Collision (points u y k) (d k)) (r : ℕ) :
    |𝔼 x : ZMod n, ∏ i, signal q u c v D (x-y i)| ≤
    ∑ k, (∏ p, c p)^Fintype.card I *
      (2*spill I q u D.card (disc I n H r z) r + penalty I (Rings u) (d k)) := by
  let w (i : I) := (y i).val
  have j (x : ZMod n) : (∏ i, signal q u c v D (x-y i)) =
      ∑ k, zone w k x * blend (points q y k) (points u y k) c v D x := by
    dsimp only [w]
    simp_rw [←zone_bridge,←sum_mul,zone_sum,one_mul]
  simp_rw [j,partial_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  obtain ⟨a,b,hb,e⟩ := zone_segment (n:=n) w k
  rw [e]
  exact h.window _ (g k) hb r a


end
end Linnik2.Sieve.Shell

end

/- ShellSix -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup G] [DecidableEq G]
variable {a : ι → G} {ρ : ℝ}

def six (w : Fin 4 → G) :=
  hit (w 1) (w 0) + hit (w 2) (w 0) + hit (w 3) (w 0) +
  hit (w 2) (w 1) + hit (w 3) (w 1) + hit (w 3) (w 2)

omit [AddCommGroup G] in
lemma nonneg (w x : G) : 0 ≤ hit w x := by unfold hit; split <;> norm_num

omit [AddCommGroup G] in
lemma six_nn (w : Fin 4 → G) : 0 ≤ six w := by
  unfold six
  repeat' first | apply add_nonneg | apply nonneg

omit [AddCommGroup G] in
lemma six_one (w : Fin 4 → G) (i j : Fin 4) (ne : i ≠ j) (e : w i = w j) : 1 ≤ six w := by
  by_contra! h
  have y : ∀ a b : G, hit a b < 1 → a ≠ b := fun a b s t => by simp [hit,t] at s
  have x (i j : Fin 4) := nonneg (w i) (w j)
  unfold six at h
  have p : w 1 ≠ w 0 := y _ _ (by linarith only [h,x 2 0,x 3 0,x 2 1,x 3 1,x 3 2])
  have q : w 2 ≠ w 0 := y _ _ (by linarith only [h,x 1 0,x 3 0,x 2 1,x 3 1,x 3 2])
  have r : w 3 ≠ w 0 := y _ _ (by linarith only [h,x 1 0,x 2 0,x 2 1,x 3 1,x 3 2])
  have s : w 2 ≠ w 1 := y _ _ (by linarith only [h,x 1 0,x 2 0,x 3 0,x 3 1,x 3 2])
  have t : w 3 ≠ w 1 := y _ _ (by linarith only [h,x 1 0,x 2 0,x 3 0,x 2 1,x 3 2])
  have u : w 3 ≠ w 2 := y _ _ (by linarith only [h,x 1 0,x 2 0,x 3 0,x 2 1,x 3 1])
  fin_cases i <;> fin_cases j <;> first | contradiction | exact p e.symm | exact q e.symm | exact r e.symm | exact s e.symm | exact t e.symm | exact u e.symm


end
end Linnik2.Sieve.Shell

end

/- ShellFlips -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup G] [DecidableEq G]
variable {a : ι → G} {ρ : ℝ}

def firstSwap (ι : Type*) : Quad ι ≃ Quad ι where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def lastSwap (ι : Type*) : Quad ι ≃ Quad ι where
  toFun x := (x.1,x.2.1,x.2.2.2,x.2.2.1)
  invFun x := (x.1,x.2.1,x.2.2.2,x.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma average_six (h : Diffuse a ρ) (o : Fin 4 → G) :
    (𝔼 x, six (fun i => loc a o i x)) ≤ 6*ρ := by
  have b : (𝔼 x, hit (loc a o 2 x) (loc a o 1 x)) ≤ ρ := by
    apply le_trans _ (h.pin ![o 1,o 0,o 3,o 2] 3 (by decide))
    apply le_of_eq
    exact Fintype.expect_equiv (firstSwap ι) _ _ fun _ => rfl
  have c : (𝔼 x, hit (loc a o 3 x) (loc a o 1 x)) ≤ ρ := by
    apply le_trans _ (h.pin ![o 1,o 0,o 3,o 2] 2 (by decide))
    apply le_of_eq
    exact Fintype.expect_equiv (firstSwap ι) _ _ fun _ => rfl
  have d : (𝔼 x, hit (loc a o 3 x) (loc a o 2 x)) ≤ ρ := by
    apply le_trans _ (h.pin ![o 2,o 3,o 0,o 1] 1 (by decide))
    apply le_of_eq
    exact Fintype.expect_equiv (lastSwap ι) _ _ fun _ => rfl
  simp only [six,expect_add_distrib]
  linarith only [h.pin o 1 (by decide),h.pin o 2 (by decide),h.pin o 3 (by decide),b,c,d]


end
end Linnik2.Sieve.Shell

end

/- ShellCount -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {l : ι → ZMod n} {ρ : Q → ℝ}

def count (u : Q → ℕ) (l : ι → ZMod n) (k : Fin 4 → Bool) (x : Quad ι) (p : Q) :=
  six (points u (onsite l x) k p)

omit [LinearOrder Q] [Fintype Q] [∀ p, NeZero (u p)] [Nonempty ι] [Fintype ι] [NeZero n] in
lemma costs (u : Q → ℕ) (l : ι → ZMod n) (k : Fin 4 → Bool) (x : Quad ι) :
    Collision (points u (onsite l x) k) (count u l k x) := by
  exact ⟨fun _ => six_nn _,fun _ i j => six_one _ i j⟩

omit [LinearOrder Q] [Fintype Q] [∀ p, NeZero (u p)] [NeZero n] in
lemma count_avg (ha : ∀ i j, (l i).val + (l j).val < n)
    (hd : ∀ p, Diffuse (reduce u l p) (ρ p)) (k : Fin 4 → Bool) (p : Q) :
    (𝔼 x, count u l k x p) ≤ 6*ρ p := by
  have e (x : Quad ι) :
      points u (onsite l x) k p =
        fun d => loc (reduce u l p) (fun j => bump n (u p) (k j)) d x := by
    ext d
    simp only [loc,reduce,sample,points,onsite,ZMod.val_add_of_lt (ha _ _),Nat.cast_add]
  simp_rw [count,e]
  exact average_six (hd p) _


end
end Linnik2.Sieve.Shell

end

/- ShellPenalty -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {l : ι → ZMod n} {ρ : Q → ℝ}

omit [LinearOrder Q] [NeZero n] in
lemma avg_penalty (ha : ∀ i j, (l i).val + (l j).val < n)
    (hd : ∀ p, Diffuse (reduce u l p) (ρ p)) (k : Fin 4 → Bool) :
    (𝔼 x, penalty (Fin 4) (Rings u) (count u l k x)) ≤
    penalty (Fin 4) (Rings u) (fun p => 6*ρ p) := by
  simp only [penalty,←expect_mul,←mul_expect,partial_sum,toll,expect_add_distrib,
    expect_const univ_nonempty]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (count_avg ha hd k p) rate_nn)


end
end Linnik2.Sieve.Shell

end

/- ShellBox -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {l : ι → ZMod n} {ρ : Q → ℝ}
open Model

def ceiling (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
    (c : P → ℝ) (j n H r z : ℕ) (ρ : Q → ℝ) :=
  (Fintype.card (Fin 4 → Bool):ℝ) * ((∏ p, c p)^Fintype.card (Fin 4) *
    (2*spill (Fin 4) q u j (disc (Fin 4) n H r z) r +
      penalty (Fin 4) (Rings u) (fun p => 6*ρ p)))

theorem Setup.four (h : Setup q u c v D H z) (ha : ∀ i j, (l i).val + (l j).val < n)
    (hd : ∀ p, Diffuse (reduce u l p) (ρ p)) (r : ℕ) :
    avgBox l (signal q u c v D) ≤ ceiling q u c D.card n H r z ρ := by
  simp only [avgBox,expand4]
  rw [expect_comm]
  apply (expect_le_expect (s:=univ) fun x _ => (le_abs_self _).trans
    (h.wrapped (onsite l x) (d:=fun k => count u l k x) (fun k => costs u l k x) r)).trans
  rw [partial_sum]
  unfold ceiling
  rw [←card_univ (α:=Fin 4 → Bool),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro k _
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  have hn : 0 ≤ ∏ p, c p := prod_nonneg fun p _ => zero_le_one.trans (h.one p)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (avg_penalty ha hd k)) (by positivity)


end
end Linnik2.Sieve.Shell

end

/- ShellExplicit -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {l : ι → ZMod n} {ρ : Q → ℝ}
open Model

def loss (n H r z j k : ℕ) (C small big spikes : ℝ) :=
  16*(C^4*(2*((j : ℝ)^8 * ((2*((z : ℝ)^8*(H : ℝ)^r)/n)*((k : ℝ)+1)^r) +
    Real.exp (1024*big) * tail (4*small) r) + (256*spikes)*Real.exp (1024*big)))

def spikes (u : Q → ℕ) (ρ : Q → ℝ) :=
  ∑ p, (24*((u p : ℝ)⁻¹)^2 + 6*ρ p*(u p : ℝ)⁻¹)

omit [LinearOrder Q] [LinearOrder P] [NeZero n] in
lemma ceiling_eq (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
    (c : P → ℝ) (j n H r z : ℕ) (ρ : Q → ℝ) : ceiling q u c j n H r z ρ =
    loss n H r z j (Fintype.card P) (∏ p, c p) (∑ p, (q p : ℝ)⁻¹) (∑ p, (u p : ℝ)⁻¹)
      (spikes u ρ) := by
  norm_num [ceiling,spill,disc,cost,penalty,price,scale,Slot,toll,rate,Rings,ZMod.card,
    loss,spikes,Fintype.card_fun,Fintype.card_finset,←mul_sum]

theorem Setup.shell_bound (h : Setup q u c v D H z) (ha : ∀ i j, (l i).val + (l j).val < n)
    (hd : ∀ p, Diffuse (reduce u l p) (ρ p)) (r : ℕ) {R : ℝ} {f : ZMod n → ℝ}
    (hf : f ∈ Cube (ZMod n) R) :
    (𝔼 x, signal q u c v D x * (shift l f x)^2)^4 ≤
    R^8 * loss n H r z D.card (Fintype.card P) (∏ p, c p)
      (∑ p, (q p : ℝ)⁻¹) (∑ p, (u p : ℝ)⁻¹) (spikes u ρ) := by
  apply (fourth l _ hf).trans
  rw [←ceiling_eq]
  exact mul_le_mul_of_nonneg_left (h.four ha hd r) (by positivity)


end
end Linnik2.Sieve.Shell

end

/- ShellTransfer -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {l : ι → ZMod n} {ρ : Q → ℝ}
open Model

def weight (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (u p)] (c : P → ℝ) (v : Q → ℝ)
    (D : Finset (Finset Q)) (x : ZMod n) :=
  (poly v D (fun _ => 0) (sample u x)^2 / mass (Rings u) v D) * rough q c x

omit [LinearOrder P] [LinearOrder Q] [∀ p, NeZero (q p)] [Fintype Q] [NeZero n] in
lemma split_weight (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (u p)] (c : P → ℝ) (v : Q → ℝ)
    (D : Finset (Finset Q)) (x : ZMod n) :
    weight q u c v D x = rough q c x + signal q u c v D x := by
  unfold weight signal shell centered
  ring

theorem Setup.transfer (h : Setup q u c v D H z) (ha : ∀ i j, (l i).val + (l j).val < n)
    (hd : ∀ p, Diffuse (reduce u l p) (ρ p)) {η : ℝ} (hn : 0 ≤ η) (hb : η ≤ 1)
    (hr : ∀ p, root (Rings q p) ≤ η^3) (hs : ∀ p, Diffuse (reduce q l p) (η^3))
    (he : ∀ p, c p*(1-rate (Rings q p))=1) (m r k : ℕ) {δ R ε : ℝ} {f : ZMod n → ℝ}
    (hδ : 0 < δ) (hf : f ∈ Cube (ZMod n) R) (hε : 0 ≤ ε)
    (hj : R^8 * loss n H r z D.card (Fintype.card P) (∏ p, c p)
      (∑ p, (q p : ℝ)⁻¹) (∑ p, (u p : ℝ)⁻¹) (spikes u ρ) ≤ ε^4) :
    (𝔼 x, weight q u c v D x * (shift l f x)^2) ≤ size (shift l f) + δ*size f +
      (δ*R^2/(δ^4)^(m+1))*estimate n H (Fintype.card P) (m+1) k
        (∏ p, c p) (∑ p, (q p : ℝ)⁻¹) η + ε := by
  simp only [split_weight,add_mul,expect_add_distrib]
  apply add_le_add (model_bound h.small h.pos h.cutoff ha hn hb hr hs h.one he m k hδ hf)
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hε ((h.shell_bound ha hd r hf).trans hj)


end
end Linnik2.Sieve.Shell

end

/- ShellDistinct -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q] {u : Q → ℕ} {n : ℕ}
variable {w : Q → ℝ} {B : ℝ}

omit [Fintype Q] in
lemma cop_mult (h : Pairwise fun i j => (u i).Coprime (u j)) (S : Finset Q)
    {m : ℕ} (hs : ∀ p ∈ S, u p ∣ m) : (∏ p ∈ S, u p) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hs i (mem_insert_self _ _))
      (ih fun p hp => hs p (mem_insert_of_mem hp))
    exact Nat.coprime_prod_right_iff.mpr fun p hp => h (fun e => hi (e.symm ▸ hp))

omit [Fintype Q] in
lemma agree (h : Pairwise fun i j => (u i).Coprime (u j)) (lo : ∀ p, 2 ≤ u p)
    {x y : ℕ} (hx : x < n) (hy : y < n) (ne : x ≠ y) (S : Finset Q)
    (hs : ∀ p ∈ S, (x : ZMod (u p)) = y) : S.card ≤ Nat.log 2 n := by
  have k : (∏ p ∈ S, u p) ∣ (y-x)+(x-y) := by
    refine cop_mult h S fun p hp => ?_
    have m := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hs p hp)
    exact dvd_add m.dvd' m.symm.dvd'
  apply Nat.le_log_of_pow_le (by decide)
  apply le_trans _ ((Nat.le_of_dvd (by omega) k).trans (by omega : (y-x)+(x-y) ≤ n))
  rw [←prod_const]
  exact prod_le_prod₀ (fun _ _ => by decide) fun _ _ => lo _


end
end Linnik2.Sieve.Shell

end

/- ShellPairCost -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q] {u : Q → ℕ} {n : ℕ}
variable {w : Q → ℝ} {B : ℝ} [NeZero n]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {l : ι → ZMod n}

omit [Fintype ι] [Nonempty ι] in
lemma pair_cost [DecidableEq ι] (h : Pairwise fun i j => (u i).Coprime (u j)) (lo : ∀ p, 2 ≤ u p)
    (hl : Function.Injective l) (hw : ∀ p, w p ≤ B) (hb : 0 ≤ B) (i j : ι) :
    (∑ p, hit (reduce u l p i) (reduce u l p j)*w p) ≤
      (Nat.log 2 n:ℝ)*B + hit i j * ∑ p, w p := by
  by_cases e : i=j
  · subst j
    simp only [hit,↓reduceIte,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have ne : (l j).val ≠ (l i).val := fun t => e (hl (ZMod.val_injective _ t.symm))
  have t := agree h lo (l j).val_lt (l i).val_lt ne (univ.filter fun p => reduce u l p j = reduce u l p i)
    (fun _ hp => (mem_filter.mp hp).2)
  simp only [hit,Ne.symm e,↓reduceIte,ite_mul,one_mul,zero_mul,add_zero,←sum_filter]
  apply le_trans (sum_le_sum (fun p _ => hw p))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast t) hb


end
end Linnik2.Sieve.Shell

end

/- ShellDensity -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q] {u : Q → ℕ} {n : ℕ}
variable {w : Q → ℝ} {B : ℝ} [NeZero n]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {l : ι → ZMod n}
variable {G : Type*} [DecidableEq G] {a : ι → G}

def agreement (a : ι → G) := 𝔼 i, 𝔼 j, hit (a i) (a j)

omit [Nonempty ι] in
lemma agree_nn (a : ι → G) : 0 ≤ agreement a :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => nonneg _ _

omit [Nonempty ι] in
lemma atom (a : ι → G) (x : G) : (𝔼 i, hit x (a i))^2 ≤ agreement a := by
  rw [sq,mul_expect]
  refine expect_le_expect fun i _ => ?_
  rw [expect_mul]
  refine expect_le_expect fun j _ => ?_
  by_cases p : a i = x
  · simp [hit,p]
  rw [show hit x (a i)=0 by simp [hit,p],mul_zero]
  exact nonneg _ _

theorem agreements (h : Pairwise fun i j => (u i).Coprime (u j)) (lo : ∀ p, 2 ≤ u p)
    (hl : Function.Injective l) (hw : ∀ p, w p ≤ B) (hb : 0 ≤ B) :
    (∑ p, agreement (reduce u l p)*w p) ≤
      (Nat.log 2 n:ℝ)*B + rate ι * ∑ p, w p := by
  classical
  have y := expect_le_expect (s:=univ) fun i _ =>
    expect_le_expect (s:=univ) fun j _ => pair_cost h lo hl hw hb i j
  simpa only [agreement,joint_sum,←expect_mul,expect_add_distrib,hit_mean,
    expect_const univ_nonempty] using y


end
end Linnik2.Sieve.Shell

end

/- ShellAtoms -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q] {u : Q → ℕ} {n : ℕ}
variable {w : Q → ℝ} {B : ℝ} [NeZero n]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {l : ι → ZMod n}
variable {G : Type*} [DecidableEq G] {α : ℝ}

def buffer (a : ι → G) (α : ℝ) := α + agreement a/α

omit [Nonempty ι] in
lemma diffuse_buffer (a : ι → G) (h : 0 < α) : Diffuse a (buffer a α) := by
  intro x
  unfold buffer
  rw [←sub_le_iff_le_add',le_div_iff₀ h]
  nlinarith [atom a x,sq_nonneg ((𝔼 i, hit x (a i))-α/2)]

omit [Nonempty ι] in
lemma diffuse_of_agree (a : ι → G) (h : 0 ≤ α) (g : agreement a ≤ α^2) : Diffuse a α :=
  fun x => le_of_sq_le_sq ((atom a x).trans g) h

theorem buffer_sum (h : Pairwise fun i j => (u i).Coprime (u j)) (lo : ∀ p, 2 ≤ u p)
    (hl : Function.Injective l) (hw : ∀ p, w p ≤ B) (hb : 0 ≤ B) (ha : 0 < α) :
    (∑ p, buffer (reduce u l p) α*w p) ≤
      α*(∑ p, w p) + ((Nat.log 2 n:ℝ)*B + rate ι * ∑ p, w p)/α := by
  simp only [buffer,add_mul,sum_add_distrib,div_mul_eq_mul_div,←sum_div,←mul_sum]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (agreements h lo hl hw hb) ha.le)


end
end Linnik2.Sieve.Shell

end

/- ShellSpikes -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q] {u : Q → ℕ} {n : ℕ}
variable {w : Q → ℝ} {B : ℝ} [NeZero n]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {l : ι → ZMod n}

def spikeLimit (n : ℕ) (T B α A : ℝ) :=
  24*(T*B) + 6*(α*T + ((Nat.log 2 n:ℝ)*B + A*T)/α)

theorem spike_limit (h : Pairwise fun i j => (u i).Coprime (u j)) (lo : ∀ p, 2 ≤ u p)
    (hl : Function.Injective l) (hw : ∀ p, (u p : ℝ)⁻¹ ≤ B) (hb : 0 ≤ B) {α : ℝ} (ha : 0 < α) :
    spikes u (fun p => buffer (reduce u l p) α) ≤
    spikeLimit n (∑ p, (u p : ℝ)⁻¹) B α (rate ι) := by
  unfold spikes spikeLimit
  simp only [sum_add_distrib,mul_assoc (6:ℝ),←mul_sum]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (buffer_sum h lo hl hw hb ha) (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_mul]
  exact sum_le_sum fun p _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hw _) (by positivity)

theorem sparse_bad (h : Pairwise fun i j => (u i).Coprime (u j)) (lo : ∀ p, 2 ≤ u p)
    (hl : Function.Injective l) (α : ℝ) :
    (↑(univ.filter fun p => α^2 < agreement (reduce u l p)).card:ℝ)*α^2 ≤
      (Nat.log 2 n:ℝ) + rate ι * Fintype.card Q := by
  have g := agreements h lo hl (w:=fun _ => 1) (fun _ => le_rfl) (by norm_num)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at g
  apply le_trans _ g
  rw [←nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.filter fun p => α^2 < agreement (reduce u l p))) (fun p _ _ => agree_nn _))
  exact sum_le_sum fun _ hp => le_of_lt (mem_filter.mp hp).2


end
end Linnik2.Sieve.Shell

end

/- ShellEuler -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {Ω : Q → Type*} [∀ p, Fintype (Ω p)] {v : Q → ℝ}

omit [Fintype Q] [DecidableEq Q] in
lemma full_mass (h : Law Ω v) (S : Finset Q) :
    (∑ A ∈ S.powerset, diag Ω v A) = ∏ p ∈ S, v p := by
  simp only [diag,←prod_one_add]
  exact prod_congr rfl fun p _ => by linarith only [h.form p]

omit [Fintype Q] in
lemma marked_mass (h : Law Ω v) {S : Finset Q} (p : Q) (hp : p ∈ S) :
    (∑ A ∈ S.powerset, if p ∈ A then diag Ω v A else 0) =
      rate (Ω p)*(∏ j ∈ S, v j) := by
  rw [←insert_erase hp,sum_powerset_insert (notMem_erase p S),prod_insert (notMem_erase p S)]
  have t : ∀ A ∈ (S.erase p).powerset, p ∉ A :=
    fun A hA => notMem_mono (mem_powerset.mp hA) (notMem_erase _ _)
  rw [sum_eq_zero (fun A hA => ite_eq_right (t A hA)),zero_add,←full_mass h (S.erase p),
    mul_sum,mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [ite_eq_left (mem_insert_self p A),diag,prod_insert (t A hA),diag]
  ring


end
end Linnik2.Sieve.Shell

end

/- BinBill -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c : P → ℝ} {k : ℕ}
open Real
variable {J : Type*} [DecidableEq J] [Fintype J] {b : P → J} {u : J → ℕ}

omit [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)] [Fintype J] in
lemma bill (h : Law Ω c) (b : P → J) (j : J) :
    (∑ S ∈ (univ : Finset P).powerset, (load b j S:ℝ) * diag Ω c S) =
      (∑ p : Part b j, rate (Ω p.val)) * ∏ p, c p := by
  have t (S : Finset P) : (load b j S:ℝ) * diag Ω c S =
      ∑ p : Part b j, if p.val ∈ S then diag Ω c S else 0 := by
    rw [load,←sum_filter,sum_const,nsmul_eq_mul]
  simp_rw [t]
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun p _ => marked_mass h p.val (mem_univ _)


end
end Linnik2.Sieve.Shell.Bins

end

/- BinRetain -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P J : Type*} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] {c : P → ℝ}
variable {b : P → J} {u : J → ℕ}

lemma charge (h : Law Ω c) (b : P → J) (u : J → ℕ) (hp : ∀ j, 0 < u j) (S : Finset P) :
    diag Ω c S ≤ (if ∀ j, load b j S ≤ u j then diag Ω c S else 0) +
      ∑ j, (load b j S:ℝ)*diag Ω c S / u j := by
  have g : 0 ≤ diag Ω c S := prod_nonneg fun p _ =>
    mul_nonneg (zero_le_one.trans (h.lo p)) rate_nn
  have t (j : J) (_ : j ∈ univ) : 0 ≤ (load b j S:ℝ)*diag Ω c S / u j :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) g) (Nat.cast_nonneg _)
  split
  · exact le_add_of_nonneg_right (sum_nonneg t)
  next e =>
    obtain ⟨j,hj⟩ := not_forall.mp e
    rw [zero_add]
    apply le_trans _ (single_le_sum t (mem_univ j))
    rw [le_div_iff₀ (Nat.cast_pos.mpr (hp j)),mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hj)) g

lemma keep (h : Law Ω c) (b : P → J) (u : J → ℕ) (hp : ∀ j, 0 < u j) :
    (∏ p, c p) ≤ mass Ω c (sheet b u) +
      (∑ j, (∑ p : Part b j, rate (Ω p.val)) / u j) * ∏ p, c p := by
  have r := sum_le_sum (s:=(univ : Finset P).powerset) fun S _ => charge h b u hp S
  rw [full_mass h,sum_add_distrib,sum_comm (f:=fun S j =>
    (load b j S:ℝ)*diag Ω c S / u j)] at r
  apply r.trans
  apply add_le_add
  · have e : (univ : Finset P).powerset = univ := by ext; simp
    rw [e,←sum_filter]
    exact le_rfl
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [←sum_div,bill h,div_mul_eq_mul_div]


end
end Linnik2.Sieve.Shell.Bins

end

/- BinLevels -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {L K : ℕ}
open Real
def width (K j : ℕ) := K*(j+1)*(j+2)
def limits (K : ℕ) (j : Fin L) := width K j.val

lemma limits_pos (h : 0 < K) (j : Fin L) : 0 < limits K j := by unfold limits width; positivity

def bank (j : ℕ) := ((j:ℝ)+1)⁻¹

lemma bank_step (h : 0 < K) (j : ℕ) :
    (K:ℝ)/width K j = bank j - bank (j+1) := by
  unfold width bank
  push_cast
  have e : (0:ℝ)<K := by exact_mod_cast h
  field_simp
  ring

theorem budget (h : 0 < K) (L : ℕ) : (∑ j : Fin L, (K:ℝ)/limits K j) ≤ 1 := by
  unfold limits
  rw [Fin.sum_univ_eq_sum_range (fun j => (K:ℝ)/width K j) L]
  simp_rw [bank_step h]
  rw [sum_range_sub']
  unfold bank
  simp only [Nat.cast_zero,zero_add,inv_one]
  exact sub_le_self _ (by positivity)

def carry (j : ℕ) : ℝ := 2*((j:ℝ)^2 + 5*j + 8) / 2^j

lemma carry_step (K j : ℕ) :
    (width K j:ℝ)/2^j = (K:ℝ)*(carry j-carry (j+1)) := by
  unfold width carry
  rw [pow_succ]
  push_cast
  field_simp
  ring

theorem total (K L : ℕ) : (∑ j : Fin L, (limits K j:ℝ)/2^j.val) ≤ 16*K := by
  unfold limits
  rw [Fin.sum_univ_eq_sum_range (fun j => (width K j:ℝ)/2^j) L]
  simp_rw [carry_step]
  rw [←mul_sum,sum_range_sub',mul_comm 16]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by unfold carry; positivity)).trans_eq
    (by norm_num [carry])) (Nat.cast_nonneg _)


end
end Linnik2.Sieve.Shell.Bins

end

/- BinHalf -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] {c : P → ℝ}
variable {L K : ℕ} {b : P → Fin L}
open Real

omit [DecidableEq P] in
lemma fraction (h : 0 < K) (g : light Ω b (K/2:ℝ)) :
    (∑ j, (∑ p : Part b j, rate (Ω p.val)) / limits K j) ≤ 1/2 := by
  have t (j : Fin L) : (∑ p : Part b j, rate (Ω p.val)) / limits K j ≤
      ((K:ℝ) / limits K j)/2 :=
    (div_le_div_of_nonneg_right (g j) (Nat.cast_nonneg _)).trans_eq (div_right_comm ..)
  exact (sum_le_sum (s:=univ) fun j _ => t j).trans (by
    rw [←sum_div]
    exact div_le_div_of_nonneg_right (budget h L) (by norm_num))

lemma retained (h : Law Ω c) (hk : 0 < K) (g : light Ω b (K/2:ℝ)) :
    (∏ p, c p) ≤ 2*mass Ω c (sheet b (limits K)) := by
  have a := keep h b (limits K) (limits_pos hk)
  have d := mul_le_mul_of_nonneg_right (fraction hk g)
    (prod_nonneg (s:=univ) (fun p _ => zero_le_one.trans (h.lo p)))
  linarith only [a,d]

lemma empty_in (b : P → Fin L) (u : Fin L → ℕ) : ∅ ∈ sheet b u := by
  apply in_sheet.mpr
  intro j
  simp [load]


end
end Linnik2.Sieve.Shell.Bins

end

/- BinErrorSum -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {K L : ℕ}
open Real

lemma pay (hk : 0 < K) (j : ℕ) :
    (1:ℝ)/2^(width K j) ≤ 1/2^j - 1/2^(j+1) := by
  have h : j+1 ≤ width K j := (Nat.le_mul_of_pos_left _ hk).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  apply (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)).trans_eq
  rw [pow_succ]
  field_simp
  ring

lemma allowance (I : Type*) [Fintype I] [DecidableEq I] (hk : 0 < K) (L : ℕ) (A : ℝ) :
    (∑ j : Fin L, localError I A (limits K j)) ≤ exp (price I*8*A) := by
  unfold limits
  rw [Fin.sum_univ_eq_sum_range (fun j => localError I A (width K j)) L]
  have h := sum_le_sum (s:=range L) fun j _ => pay hk j
  rw [sum_range_sub' (fun i => (1:ℝ)/2^i)] at h
  have e : (∑ j ∈ range L, (1:ℝ)/2^(width K j)) ≤ 1 :=
    h.trans (by simp)
  unfold localError
  simpa only [mul_one,mul_sum,←mul_div_assoc] using
    mul_le_mul_of_nonneg_left e (exp_pos (price I*8*A)).le


end
end Linnik2.Sieve.Shell.Bins

end

/- ShellBill -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {Ω : Q → Type*} [∀ p, Fintype (Ω p)] {v : Q → ℝ}

lemma mean_bill (h : Law (Rings u) v) :
    (∑ A ∈ (univ : Finset Q).powerset, Real.log (↑(∏ p ∈ A, u p):ℝ)*diag (Rings u) v A) =
    (∑ p, Real.log (u p)/(u p : ℝ)) * ∏ p, v p := by
  have t (A : Finset Q) :
      Real.log (↑(∏ p ∈ A, u p):ℝ) * diag (Rings u) v A =
      ∑ p, Real.log (u p)*(if p ∈ A then diag (Rings u) v A else 0) := by
    rw [Nat.cast_prod,Real.log_prod (fun p _ => Nat.cast_ne_zero.mpr (NeZero.ne _)),sum_mul]
    simp only [mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [t]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [←mul_sum,marked_mass h p hp,rate]
  simp only [Rings,ZMod.card,div_eq_mul_inv,mul_assoc]


end
end Linnik2.Sieve.Shell

end

/- ShellRetain -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {Ω : Q → Type*} [∀ p, Fintype (Ω p)] {v : Q → ℝ}

def divisors (u : Q → ℕ) (z : ℕ) :=
  (univ : Finset Q).powerset.filter fun A => (∏ p ∈ A, u p) ≤ z

omit [DecidableEq Q] in
lemma discard (h : Law (Rings u) v) {z : ℕ} (hz : 1 < z) :
    Real.log z * (∏ p, v p) ≤ Real.log z * mass (Rings u) v (divisors u z) +
    ∑ A ∈ (univ : Finset Q).powerset, Real.log (↑(∏ p ∈ A, u p):ℝ)*diag (Rings u) v A := by
  rw [←full_mass h univ,mass,divisors,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro A _
  have s : 0 ≤ diag (Rings u) v A :=
    prod_nonneg fun p _ => mul_nonneg (zero_le_one.trans (h.lo _)) rate_nn
  have t : 0 < ∏ p ∈ A, u p := prod_pos fun p _ => NeZero.pos _
  split
  · exact le_add_of_nonneg_right
      (mul_nonneg (Real.log_nonneg (by exact_mod_cast t)) s)
  next ne =>
    rw [mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast (lt_of_not_ge ne).le)) s

theorem retain (h : Law (Rings u) v) {z : ℕ} (hz : 1 < z)
    (a : (∑ p, Real.log (u p)/(u p : ℝ)) ≤ Real.log z / 2) :
    (∏ p, v p)/2 ≤ mass (Rings u) v (divisors u z) := by
  have y := discard h hz
  rw [mean_bill h] at y
  apply le_of_mul_le_mul_left _ (Real.log_pos (by exact_mod_cast hz : (1:ℝ) < z))
  linarith only [y,mul_le_mul_of_nonneg_right a (prod_nonneg (s:=univ)
    fun p _ => zero_le_one.trans (h.lo p))]


end
end Linnik2.Sieve.Shell

end

/- ShellDivisors -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {u : Q → ℕ} [∀ p, NeZero (u p)]
variable {Ω : Q → Type*} [∀ p, Fintype (Ω p)] {v : Q → ℝ}

omit [DecidableEq Q] [Fintype Q] [∀ p, NeZero (u p)] in
lemma prod_mem (h : Pairwise fun i j => (u i).Coprime (u j)) (lo : ∀ p, 2 ≤ u p)
    (p : Q) (A : Finset Q) : u p ∣ (∏ i ∈ A, u i) ↔ p ∈ A := by
  refine ⟨fun g => ?_,dvd_prod_of_mem u⟩
  by_contra no
  have j : (u p).Coprime (∏ i ∈ A, u i) := Nat.coprime_prod_right_iff.mpr
    fun _ hi => h (fun e => no (e.symm ▸ hi))
  have e := Nat.eq_one_of_dvd_coprimes j (dvd_refl _) g
  have := lo p
  omega

omit [DecidableEq Q] in
lemma card_divisors (h : Pairwise fun i j => (u i).Coprime (u j))
    (lo : ∀ p, 2 ≤ u p) (z : ℕ) : (divisors u z).card ≤ z := by
  classical
  let f := fun A : Finset Q => ∏ p ∈ A, u p
  have inj : Function.Injective f := by
    intro A B e
    ext p
    rw [←prod_mem h lo,←prod_mem h lo,show (∏ p ∈ A, u p) = ∏ p ∈ B, u p from e]
  have sb : (divisors u z).image f ⊆ Ioc 0 z := by
    intro d hd
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hd
    exact mem_Ioc.mpr ⟨prod_pos fun _ _ => NeZero.pos _,(mem_filter.mp hA).2⟩
  simpa only [card_image_of_injective _ inj,Nat.card_Ioc,Nat.sub_zero] using card_le_card sb


end
end Linnik2.Sieve.Shell

end

/- ShellPrimes -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

omit [LinearOrder Q] [LinearOrder P] [∀ p, NeZero (q p)] [NeZero n] [Fintype Q] in
lemma weight_nonneg (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (u p)]
    (h : Law (Rings u) v) (hc : ∀ p, 1 ≤ c p) (hD : ∅ ∈ D) (x : ZMod n) :
    0 ≤ weight q u c v D x := by
  unfold weight
  apply mul_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans (mass_lower h hD)))
  refine prod_nonneg fun p _ => mul_nonneg (zero_le_one.trans (hc p)) ?_
  unfold avoid hit
  split <;> norm_num

omit [LinearOrder Q] [LinearOrder P] [∀ p, NeZero (q p)] [NeZero n] [Fintype Q] in
lemma weight_at (q : P → ℕ) (u : Q → ℕ) [∀ p, NeZero (u p)] (c : P → ℝ) (v : Q → ℝ)
    (D : Finset (Finset Q)) {x : ZMod n} (hx : x.val.Prime)
    (h : ∀ i, 2 ≤ q i ∧ q i < x.val) (g : ∀ i, 2 ≤ u i ∧ u i < x.val) :
    weight q u c v D x = mass (Rings u) v D * ∏ p, c p := by
  have off (m : ℕ) (t : 2 ≤ m ∧ m < x.val) : (↑x.val:ZMod m) ≠ 0 :=
    fun j => by have := hx.eq_one_or_self_of_dvd m ((ZMod.natCast_eq_zero_iff _ _).mp j); omega
  have t : poly v D (fun _ => 0) (sample u x) = mass (Rings u) v D := by
    exact sum_congr rfl fun _ _ => prod_congr rfl fun p _ => col_off (v p) (off _ (g p))
  have y : rough q c x = ∏ p, c p := by
    refine prod_congr rfl fun p _ => ?_
    simp [avoid,hit,sample,off _ (h p)]
  rw [weight,t,y,sq,mul_self_div_self]


end
end Linnik2.Sieve.Shell

end

/- ShellPrimeSet -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Filter Real
open scoped Topology
variable {x : ℝ} {m : ℕ}

def primes (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter Nat.Prime

def factor (p : ℕ) := (1-1/(p:ℝ))⁻¹
def euler (S : Finset ℕ) := ∏ p ∈ S, factor p

lemma in_primes : m ∈ primes x ↔ m.Prime ∧ (m:ℝ) ≤ x := by
  simp only [primes,mem_filter,mem_Ioc]
  exact ⟨fun ⟨⟨hm,t⟩,p⟩ => ⟨p,(Nat.le_floor_iff' hm.ne').mp t⟩,
    fun ⟨p,t⟩ => ⟨⟨p.pos,Nat.le_floor t⟩,p⟩⟩

lemma factor_bounds {p : ℕ} (h : 2 ≤ p) :
    1 ≤ factor p ∧ factor p ≤ 2 ∧ factor p*(1-1/(p:ℝ))=1 := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast h
  have w := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) a
  have b : 0 < 1-1/(p:ℝ) := by linarith
  unfold factor
  refine ⟨(one_le_inv₀ b).mpr (by linarith [show (0:ℝ) ≤ 1/(p:ℝ) by positivity]),
    (inv_le_iff_one_le_mul₀ b).mpr (by linarith),inv_mul_cancel₀ b.ne'⟩

lemma log_sum (hx : 1 ≤ x) :
    (∑ p ∈ primes x, log p/(p:ℝ)) ≤ log x + (log 4 + 4) := by
  rw [primes,Mertens.sum_log_prime_div_eq]
  exact add_le_add le_rfl (Mertens.E₁p.le hx)


end
end Linnik2.Sieve.Shell

end

/- ShellMertens -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Filter Real
open scoped Topology
variable {x : ℝ} {m : ℕ}

lemma euler_exact (hx : 1 < x) :
    euler (primes x) = exp (eulerMascheroniConstant-Mertens.E₃ x)*log x := by
  simp only [euler,primes,factor,prod_inv_distrib,Mertens.prod_one_minus_div_prime_eq hx]
  rw [inv_div,exp_sub,exp_neg]
  field_simp

lemma euler_range :
    ∀ᶠ x : ℝ in atTop, exp (eulerMascheroniConstant-1)*log x ≤ euler (primes x) ∧
      euler (primes x) ≤ exp (eulerMascheroniConstant+1)*log x := by
  have a := (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  filter_upwards [eventually_gt_atTop (1:ℝ),a.eventually (Ioo_mem_nhds
    (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))] with x hx hy
  have hl := log_nonneg hx.le
  rw [euler_exact hx]
  exact ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hy.2])) hl,
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hy.1])) hl⟩

lemma reciprocal_range :
    ∃ C : ℝ, ∀ x ≥ (2:ℝ), (∑ p ∈ primes x, (p:ℝ)⁻¹) ≤ log (log x) + C := by
  obtain ⟨C,h⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨C,fun x hx => ?_⟩
  simpa only [primes,one_div,add_comm] using sub_le_iff_le_add.mp (abs_le.mp (h x hx)).2


end
end Linnik2.Sieve.Shell

end

/- ShellBand -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

structure Band where
  support : Finset ℕ
  valid : ∀ p ∈ support, p.Prime

namespace Band
variable (S : Band)

abbrev Idx (S : Band) := ↥S.support
def num (p : Idx S) := p.val
def muler (p : Idx S) := factor p.val

lemma prime (p : Idx S) : (S.num p).Prime := S.valid p.val p.property
lemma two (p : Idx S) : 2 ≤ S.num p := (S.prime p).two_le
instance (p : Idx S) : NeZero (S.num p) := ⟨(S.prime p).ne_zero⟩

lemma law : Law (Rings S.num) S.muler := by
  constructor
  · intro p
    rw [rate,show Fintype.card (Rings S.num p) = S.num p from ZMod.card _,←one_div]
    exact (factor_bounds (S.two p)).2.2
  · exact fun p => (factor_bounds (S.two p)).1
  exact fun p => (factor_bounds (S.two p)).2.1

lemma pair : Pairwise fun i j => (S.num i).Coprime (S.num j) :=
  fun i j hij => (Nat.coprime_primes (S.prime i) (S.prime j)).mpr fun e => hij (Subtype.ext e)

lemma euler_id : (∏ p, S.muler p) = euler S.support := prod_coe_sort _ _

lemma rates_id : (∑ p, (S.num p : ℝ)⁻¹) = ∑ p ∈ S.support, (p:ℝ)⁻¹ :=
  sum_coe_sort S.support (fun p => (p:ℝ)⁻¹)

lemma bill_id : (∑ p, Real.log (S.num p)/(S.num p : ℝ)) =
    ∑ p ∈ S.support, Real.log p/(p:ℝ) := sum_coe_sort S.support (fun p => Real.log p/(p:ℝ))

end Band


end
end Linnik2.Sieve.Shell

end

/- BinTier -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {p y L K : ℕ} {S : Band}

def place (y p : ℕ) : Fin (y+1) :=
  ⟨Nat.log 2 (Nat.log p y),Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans (Nat.log_le_self _ _))⟩

lemma inside (hp : 1 < p) (h : p ≤ y) :
    p^(2^(place y p).val) ≤ y ∧ y < p^(2^((place y p).val+1)) := by
  have t := Nat.log_pos hp h
  refine ⟨Nat.pow_le_of_le_log ((zero_lt_one.trans hp).trans_le h).ne'
    (Nat.pow_log_le_self 2 t.ne'),?_⟩
  exact (Nat.lt_pow_succ_log_self hp _).trans_le
    (Nat.pow_le_pow_right (zero_lt_one.trans hp)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log p y)))

def stage (y j : ℕ) := log y / 2^j

lemma stage_le (hp : 1 < p) (h : p ≤ y) :
    log p ≤ stage y (place y p).val := by
  have hp' : (0:ℝ)<p := by exact_mod_cast zero_lt_one.trans hp
  have a := log_le_log (by positivity : 0 < (p:ℝ)^(2^(place y p).val))
    (by exact_mod_cast (inside hp h).1 : (p:ℝ)^(2^(place y p).val) ≤ y)
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat] at a
  exact (le_div_iff₀' (by positivity : (0:ℝ)<2^(place y p).val)).mpr a

lemma stage_lt (hp : 1 < p) (h : p ≤ y) :
    stage y (place y p).val < 2*log p := by
  have h' : (0:ℝ)<y := by exact_mod_cast (zero_lt_one.trans hp).trans_le h
  have a := log_lt_log h' (by exact_mod_cast (inside hp h).2 :
    (y:ℝ)<(p:ℝ)^(2^((place y p).val+1)))
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_assoc] at a
  exact (div_lt_iff₀' (by positivity : (0:ℝ)<2^(place y p).val)).mpr a

def partition (S : Band) (y : ℕ) (p : S.Idx) := place y (S.num p)


end
end Linnik2.Sieve.Shell.Bins

end

/- BinSegment -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {p y L K : ℕ} {S : Band}

lemma segment {P : Type*} [Fintype P] (v : P → ℕ) (hv : ∀ p, (v p).Prime)
    (hi : Function.Injective v) {d : ℝ} (h₁ : ∀ p, log (v p) ≤ d)
    (h₂ : ∀ p, d ≤ 2*log (v p)) :
    (∑ p, (v p:ℝ)⁻¹) ≤ 20 := by
  by_cases t : Nonempty P
  · have hm := h₁ (Classical.choice t)
    have ht : log 2 ≤ d := (log_le_log (by norm_num) (by exact_mod_cast
      (hv (Classical.choice t)).two_le : (2:ℝ) ≤ v (Classical.choice t))).trans hm
    have hd : 0 < d := by linarith only [ht,log_two_gt_d9]
    have sub : univ.image v ⊆ primes (exp d) := by
      intro x hx
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      exact in_primes.mpr ⟨hv _, (log_le_iff_le_exp (Nat.cast_pos.mpr (hv p).pos)).mp (h₁ p)⟩
    have a := (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ =>
      div_nonneg (log_natCast_nonneg q) (by positivity))).trans (log_sum (one_le_exp hd.le))
    rw [sum_image hi.injOn,log_exp] at a
    have h (p : P) (_ : p ∈ univ) : d*(v p:ℝ)⁻¹ ≤ 2*(log (v p)/(v p:ℝ)) := by
      rw [div_eq_mul_inv,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (h₂ p) (by positivity)
    have r := sum_le_sum h
    rw [←mul_sum,←mul_sum] at r
    have j : log 4 = 2*log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
    apply le_of_mul_le_mul_left _ hd
    linarith only [r,a,ht,log_two_gt_d9,j]
  have : IsEmpty P := not_nonempty_iff.mp t
  simp [univ_eq_empty (α:=P)]


end
end Linnik2.Sieve.Shell.Bins

end

/- BinDegree -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {p y L K : ℕ} {S : Band}

lemma group_estimate (h : ∀ p, S.num p ≤ y) (A : Finset S.Idx) (j : Fin (y+1)) :
    (∑ p : Part (partition S y) j, if p.val ∈ A then log (S.num p.val) else 0) ≤
      (load (partition S y) j A:ℝ) * stage y j.val := by
  rw [load,←nsmul_eq_mul,←sum_const,←sum_filter]
  apply sum_le_sum
  intro p _
  have e : place y (S.num p.val) = j := p.property
  exact (stage_le (S.prime p.val).one_lt (h _)).trans_eq (by rw [e])

lemma log_degree (h : ∀ p, S.num p ≤ y) {A : Finset S.Idx}
    (ha : A ∈ sheet (partition S y) (limits K)) :
    ∑ p ∈ A, log (S.num p) ≤ (16*K:ℝ) * log y := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (total K (y+1)) (log_natCast_nonneg _))
  have e : (∑ p ∈ A, log (S.num p)) =
      ∑ p, if p ∈ A then log (S.num p) else 0 := by rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [e,←Fintype.sum_fiberwise (partition S y),sum_mul]
  apply sum_le_sum
  intro j _
  apply (group_estimate h A j).trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (in_sheet.mp ha j))
    (div_nonneg (log_natCast_nonneg _) (by positivity))


end
end Linnik2.Sieve.Shell.Bins

end

/- BinApply -/
section
namespace Linnik2.Sieve.Shell.Bins
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {p y L K : ℕ} {S : Band}

def cut (S : Band) (y : ℕ) := sheet (partition S y) (limits 40)

lemma grouped (h : ∀ p, S.num p ≤ y) :
    light (Rings S.num) (partition S y) ((↑(40:ℕ):ℝ)/2) := by
  intro j
  let v : Part (partition S y) j → ℕ := fun p => S.num p.val
  have hi : Function.Injective v := fun _ _ e => Subtype.ext (Subtype.ext e)
  have hv (p : Part (partition S y) j) : place y (v p) = j := p.property
  have h₁ (p : Part (partition S y) j) : log (v p) ≤ stage y j.val :=
    (stage_le (S.prime p.val).one_lt (h _)).trans_eq (congrArg (fun j : Fin (y+1) => stage y j.val) (hv p))
  have h₂ (p : Part (partition S y) j) : stage y j.val ≤ 2*log (v p) := by
    exact (congrArg (fun j : Fin (y+1) => stage y j.val) (hv p).symm).le.trans
      (stage_lt (S.prime p.val).one_lt (h _)).le
  simp only [rate,Rings,ZMod.card]
  exact (segment v (fun p => S.prime p.val) hi h₁ h₂).trans (by norm_num)

theorem cutoff_mass (h : ∀ p, S.num p ≤ y) :
    (∏ p, S.muler p) ≤ 2 * mass (Rings S.num) S.muler (cut S y) :=
  retained (b:=partition S y) S.law (by decide : 0 < 40) (grouped h)

theorem cutoff_bound (hy : 0 < y) (h : ∀ p, S.num p ≤ y) {A : Finset S.Idx}
    (ha : A ∈ cut S y) : ∏ p ∈ A, S.num p ≤ y^640 := by
  have c : 0 < (↑(∏ p ∈ A, S.num p):ℝ) := Nat.cast_pos.mpr (prod_pos fun p _ => (S.prime p).pos)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  apply (log_le_log_iff c (by positivity)).mp
  rw [Nat.cast_prod,log_prod (fun p _ => Nat.cast_ne_zero.mpr (S.prime p).ne_zero),log_pow]
  simpa only [Nat.cast_ofNat,show (640:ℝ) = 16*40 by norm_num] using
    (log_degree h (K:=40) ha)


end
end Linnik2.Sieve.Shell.Bins

end

/- FineNormalize -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [LinearOrder P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c d : P → ℝ}
variable {D : Finset (Finset P)}

def squareWeight (c : P → ℝ) (D : Finset (Finset P)) (y z : Space Ω) :=
  poly c D y z ^ 2 / mass Ω c D

lemma unscaled (D : Finset (Finset P)) (h : Law Ω c) (g : Collision s d) :
    |(𝔼 x, ∏ i, poly c D (oneSite s i) x ^ 2) -
      (𝔼 y : I → Space Ω, ∏ i, poly c D (oneSite s i) (y i) ^ 2)| ≤
    friction I Ω d * ((∏ p, c p)^Fintype.card I * Real.exp (friction I Ω d)) := by
  rw [plain_tied,plain_free,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (fine_separate D h g)

lemma normalized (hD : ∅ ∈ D) (h : Law Ω c) (g : Collision s d) :
    |(𝔼 x, ∏ i, squareWeight c D (oneSite s i) x) -
      (𝔼 y : I → Space Ω, ∏ i, squareWeight c D (oneSite s i) (y i))| ≤
    friction I Ω d * (((∏ p, c p)/mass Ω c D)^Fintype.card I * Real.exp (friction I Ω d)) := by
  have e := zero_le_one.trans (mass_lower h hD)
  simp only [squareWeight,prod_div_distrib,prod_const,card_univ,div_pow]
  simp only [div_eq_mul_inv,
    ←expect_mul,←sub_mul,abs_mul,abs_inv,abs_of_nonneg (pow_nonneg e (Fintype.card I))]
  apply (mul_le_mul_of_nonneg_right (unscaled D h g)
    (inv_nonneg.mpr (pow_nonneg e (Fintype.card I)))).trans
  exact le_of_eq (by ring)


end
end Linnik2.Sieve.Shell

end

/- HySplit -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {L t j k K y z : ℕ}
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] {c : P → ℝ}
variable {u : P → ℕ} {b : P → Fin L} {A : Finset P}

def front (b : P → Fin L) (j : ℕ) (A : Finset P) :=
  A.filter (fun p => (b p).val < j)

def back (b : P → Fin L) (j : ℕ) (A : Finset P) :=
  A.filter (fun p => j ≤ (b p).val)

def cutset (u : P → ℕ) (b : P → Fin L) (k y K : ℕ) :=
  (sheet b (limits K)).filter (fun A => ∏ p ∈ front b k A, u p ≤ y)

def short (u : P → ℕ) (b : P → Fin L) (k y K j : ℕ) :=
  (cutset u b k y K).filter (fun A => ∀ p ∈ A, (b p).val < j)

def tail (b : P → Fin L) (K j : ℕ) :=
  (sheet b (limits K)).filter (fun A => ∀ p ∈ A, j ≤ (b p).val)

omit [Fintype P] [DecidableEq P] in
lemma separate (b : P → Fin L) (j : ℕ) (A : Finset P) :
    Disjoint (front b j A) (back b j A) :=
  disjoint_left.mpr fun _ hp hq => not_lt.mpr (mem_filter.mp hq).2 (mem_filter.mp hp).2

omit [Fintype P] in
lemma join (b : P → Fin L) (j : ℕ) (A : Finset P) :
    front b j A ∪ back b j A = A := by
  ext p
  simp only [front,back,mem_union,mem_filter]
  grind

lemma load_sub {B : Finset P} (h : A ⊆ B) (b : P → Fin L) (i : Fin L) :
    load b i A ≤ load b i B :=
  card_le_card fun _ hp => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hp).2⟩

lemma split {j : ℕ} (hkj : k ≤ j) (ha : A ∈ cutset u b k y K) :
    front b j A ∈ short u b k y K j ∧ back b j A ∈ tail b K j := by
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  have e : front b k (front b j A) = front b k A := by
    ext x
    simp only [front,mem_filter]
    grind
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨in_sheet.mpr fun i =>
    (load_sub (filter_subset _ _) _ i).trans (in_sheet.mp ha i),by rw [e];exact hc⟩,
      fun _ hp => (mem_filter.mp hp).2⟩,
    mem_filter.mpr ⟨in_sheet.mpr fun i => (load_sub (filter_subset _ _) _ i).trans
      (in_sheet.mp ha i),fun _ hp => (mem_filter.mp hp).2⟩⟩


end
end Linnik2.Sieve.Shell.Hybrid

end
