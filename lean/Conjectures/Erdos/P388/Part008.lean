import Conjectures.Erdos.P388.Part000
import Conjectures.Erdos.P388.Part007
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.RatioPair
section FileRatioPair
section
namespace Consecutive.Ratio

open Finset Real UniqueFactorizationMonoid

variable {u v n : ℕ}

noncomputable def defect (n : ℕ) : ℝ := log n - log ↑(radical n : ℕ)

theorem defect_nonneg (n : ℕ) : 0 ≤ defect n := sub_nonneg.mpr (log_radical_le n)
theorem defect_le (n : ℕ) : defect n ≤ log n := sub_le_self _ (log_nat_nonneg _)

theorem log_radical_mul_le (u v : ℕ) :
    log ↑(radical (u * v) : ℕ) ≤ log ↑(radical u : ℕ) + log ↑(radical v : ℕ) := by
  rw [← log_nat_mul (Nat.radical_pos _) (Nat.radical_pos _)]
  exact log_mono_nat (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
    radical_mul_dvd)

theorem defect_mul_ge (hu : 0 < u) (hv : 0 < v) :
    defect u + defect v ≤ defect (u * v) := by
  unfold defect
  rw [log_nat_mul hu hv]
  linarith [log_radical_mul_le u v]

theorem defect_mono (h : u ∣ v) (hv : 0 < v) : defect u ≤ defect v := by
  obtain ⟨w, rfl⟩ := h
  have hu : 0 < u := Nat.pos_of_ne_zero (left_ne_zero_of_mul hv.ne')
  have hw : 0 < w := Nat.pos_of_ne_zero (right_ne_zero_of_mul hv.ne')
  exact (le_add_of_nonneg_right (defect_nonneg w)).trans (defect_mul_ge hu hw)

theorem defect_extra (hu : 0 < u) (hv : 0 < v) (h : radical v ∣ u) :
    defect (u * v) = defect u + log v := by
  have huv : radical (u * v) = radical u := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
      Nat.primeFactors_mul hu.ne' hv.ne']
    have hs : v.primeFactors ⊆ u.primeFactors := (Nat.radical_dvd_iff hu.ne').mp h
    rw [union_eq_left.mpr hs]
  unfold defect
  rw [huv, log_nat_mul hu hv]
  ring

private theorem pairwise_nat {a b : ℕ} (h : a.Coprime b) :
    ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
  have h₁ := Nat.coprime_self_add_right.mpr h
  have h₂ := Nat.coprime_add_self_right.mpr h.symm
  intro i hi j hj hij
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact False.elim (hij rfl) | assumption | exact h.symm | exact h₁.symm | exact h₂.symm

private theorem abc_log {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      log ↑(a+b) ≤ C + (1+δ) * log ↑(radical (a*b*(a+b)) : ℕ) := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul δ hδ
  refine ⟨log K, ?_⟩
  intro a b ha hb h
  have h₁ := hK a b (a+b) ha hb (by omega) (pairwise_nat h) rfl
  rw [OAI.NumberTheory.ABC.radical, show (a*b*(a+b)).primeFactors.prod id =
      radical (a*b*(a+b)) from (Nat.radical_eq_prod_primeFactors).symm] at h₁
  have hc : (0 : ℝ) < ↑(a+b : ℕ) := by positivity
  have hr : (0 : ℝ) < ↑(radical (a*b*(a+b)) : ℕ) := by positivity
  have hp := Real.rpow_pos_of_pos hr (1+δ)
  have hk := pos_of_mul_pos_left (hc.trans h₁) hp.le
  have h₂ := log_le_log hc h₁.le
  rwa [log_mul hk.ne' hp.ne', log_rpow hr] at h₂

theorem abc_gap (d : ℕ) (hd : 0 < d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ u : ℕ, 0 < u →
      log ↑(u+d) ≤ C + (1+δ) * log ↑(radical (u*(u+d)) : ℕ) := by
  obtain ⟨B, hB⟩ := abc_log hδ
  refine ⟨log d + B + (1+δ) * log d, ?_⟩
  intro u hu
  let g := u.gcd d
  let a := u / g
  let b := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have ha : 0 < a := Nat.div_gcd_pos_of_pos_left _ hu
  have hb : 0 < b := Nat.div_gcd_pos_of_pos_right _ hd
  have h₁ := hB a b ha hb (Nat.coprime_div_gcd_div_gcd hg)
  have ea : g * a = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u d)
  have eb : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right u d)
  have ec : g * (a+b) = u+d := by rw [mul_add, ea, eb]
  have e : a*b*(a+b) ∣ d * (u*(u+d)) := by
    rw [mul_comm a, mul_assoc b]
    exact mul_dvd_mul (eb ▸ dvd_mul_left _ _)
      (mul_dvd_mul (ea ▸ dvd_mul_left _ _) (ec ▸ dvd_mul_left _ _))
  have h₂ : log ↑(radical (a*b*(a+b)) : ℕ) ≤ log d + log ↑(radical (u*(u+d)) : ℕ) :=
    calc
      _ ≤ log ↑(radical (d*(u*(u+d))) : ℕ) :=
        log_mono_nat (Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical e (by positivity)))
      _ ≤ _ := (log_radical_mul_le _ _).trans (add_le_add (log_radical_le d) le_rfl)
  have h₃ : log g ≤ log d := log_mono_nat (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _))
  have h₄ : log ↑(u+d) = log g + log ↑(a+b) := by
    rw [← ec, log_nat_mul hg (by omega)]
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+δ by linarith)]

def shifted (S : Finset ℕ) (n : ℕ) : ℕ := ∏ s ∈ S, (n - s)

theorem shifted_pos {S : Finset ℕ} (h : ∀ s ∈ S, s < n) : 0 < shifted S n :=
  prod_pos fun s hs => Nat.sub_pos_of_lt (h s hs)

theorem defect_pair (m M : ℕ) (hmM : m < M) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, M < n →
      defect (shifted {m,M} n) ≤ (1+ε) * log n + C := by
  obtain ⟨C, hC⟩ := abc_gap (M-m) (by omega) (ε/2) (by positivity)
  refine ⟨C, ?_⟩
  intro n hn
  have h := hC (n-M) (by omega)
  rw [show n - M + (M - m) = n - m by omega] at h
  have h₁ := log_mono_nat (Nat.sub_le n m)
  have h₂ := log_mono_nat (Nat.sub_le n M)
  have h₃ := log_radical_le ((n-M)*(n-m))
  rw [log_nat_mul (by omega) (by omega)] at h₃
  rw [shifted, prod_pair hmM.ne, mul_comm, defect, log_nat_mul (by omega) (by omega)]
  linarith [mul_le_mul_of_nonneg_left
    (show log ↑(radical ((n-M)*(n-m)) : ℕ) ≤ 2 * log n by linarith) hε.le]

end Consecutive.Ratio
end
end FileRatioPair

-- Runs.RatioCover
section FileRatioCover
section
namespace Consecutive.Ratio.Cover

open Polynomial Finset Real UniqueFactorizationMonoid

variable {S T : Finset ℕ} {m t M a b n : ℕ}

def extra (m t M a b n : ℕ) : ℕ :=
  (n-m)^(a-1) * (n-M)^(b-1) * (n-t)

theorem eval_rootsPoly_eq (h : ∀ i ∈ S, i < n) :
    (rootsPoly S).eval (n : ℤ) = (shifted S n : ℤ) := by
  simp only [rootsPoly, shifted, eval_prod, eval_sub, eval_X, eval_C, Nat.cast_prod]
  exact prod_congr rfl fun i hi => (Int.natCast_sub (h i hi).le).symm

theorem eval_extraPoly_eq (hm : m < n) (ht : t < n) (hM : M < n) :
    (extraPoly m t M a b).eval (n : ℤ) = (extra m t M a b n : ℤ) := by
  simp only [extraPoly, extra, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    Nat.cast_mul, Nat.cast_pow, Int.natCast_sub hm.le, Int.natCast_sub ht.le,
    Int.natCast_sub hM.le]

theorem value_dvd (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t) (h₂ : t < M)
    (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) (hT : T = S.image (imagePoint m M a b))
    (hn : ∀ i ∈ S, i < n) (hf : ∀ i ∈ T, i < imagePoint m M a b n) :
    shifted S n * extra m t M a b n ∣ shifted T (imagePoint m M a b n) := by
  have h := eval_dvd (x := (n : ℤ)) (poly_dvd hm ht hM h₁ h₂ ha hb hT)
  have hv := cast_imagePoint (m := m) (M := M) (show Even a from ⟨t-m, by omega⟩)
    (show Even b from ⟨M-t, by omega⟩) n
  rw [eval_mul, eval_rootsPoly_eq hn, eval_extraPoly_eq (hn m hm) (hn t ht) (hn M hM),
    eval_comp, ← hv, eval_rootsPoly_eq hf, ← Nat.cast_mul] at h
  exact_mod_cast h

theorem radical_extra_dvd (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t)
    (h₂ : t < M) : radical (extra m t M a b n) ∣ shifted S n := by
  have hM' : M ∈ S.erase m := mem_erase.mpr ⟨by omega, hM⟩
  have ht' : t ∈ (S.erase m).erase M := mem_erase.mpr ⟨h₂.ne, mem_erase.mpr ⟨h₁.ne', ht⟩⟩
  have h : (n-m) * (n-M) * (n-t) ∣ shifted S n := by
    rw [shifted, ← mul_prod_erase _ _ hm, ← mul_prod_erase _ _ hM', mul_assoc]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (dvd_prod_of_mem _ ht'))
  refine dvd_trans ?_ h
  unfold extra
  refine radical_mul_dvd.trans (mul_dvd_mul ?_ radical_dvd_self)
  exact radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
    (radical_pow_dvd.trans radical_dvd_self))

theorem extra_pos (h₁ : m < t) (h₂ : t < M) (hn : M < n) : 0 < extra m t M a b n :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (by omega)

theorem log_extra_ge (h₁ : m < t) (h₂ : t < M) (hn : M < n) (ha : 0 < a) (hb : 0 < b) :
    ((a : ℝ)+b-1) * log ↑(n-M) ≤ log (extra m t M a b n) := by
  rw [extra, log_nat_mul (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (by omega),
    log_nat_mul (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)), log_nat_pow, log_nat_pow]
  have hm := log_mono_nat (show n-M ≤ n-m by omega)
  have ht := log_mono_nat (show n-M ≤ n-t by omega)
  have he : ((a : ℝ)+b-1) = ((a-1 : ℕ) : ℝ) + ((b-1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_one]
    ring
  rw [he, add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) le_rfl) ht

theorem defect_transfer (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t) (h₂ : t < M)
    (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) (hT : T = S.image (imagePoint m M a b))
    (hn : ∀ i ∈ S, i < n) (hf : ∀ i ∈ T, i < imagePoint m M a b n) :
    defect (shifted S n) + ((a : ℝ)+b-1) * log ↑(n-M) ≤
      defect (shifted T (imagePoint m M a b n)) := by
  have h := defect_mono (value_dvd hm ht hM h₁ h₂ ha hb hT hn hf) (shifted_pos hf)
  rw [defect_extra (shifted_pos hn) (extra_pos h₁ h₂ (hn M hM))
    (radical_extra_dvd hm ht hM h₁ h₂)] at h
  exact (add_le_add le_rfl (log_extra_ge h₁ h₂ (hn M hM) (by omega) (by omega))).trans h

end Consecutive.Ratio.Cover
end
end FileRatioCover

-- Runs.RatioABC
section FileRatioABC
section
namespace Consecutive.Ratio

open Finset Real UniqueFactorizationMonoid

variable {S T : Finset ℕ} {m t M a b n : ℕ}

theorem shifted_le (S : Finset ℕ) (n : ℕ) : shifted S n ≤ n ^ #S := by
  rw [shifted, ← prod_const]
  exact prod_le_prod fun i _ => Nat.sub_le n i

private theorem ordered_triple (h : 2 < #S) :
    ∃ m t M : ℕ, m ∈ S ∧ t ∈ S ∧ M ∈ S ∧ m < t ∧ t < M := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
  have ho : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
  rcases ho with h' | h' | h' | h' | h' | h'
  · exact ⟨x,y,z,hx,hy,hz,h'⟩
  · exact ⟨x,z,y,hx,hz,hy,h'⟩
  · exact ⟨y,x,z,hy,hx,hz,h'⟩
  · exact ⟨y,z,x,hy,hz,hx,h'⟩
  · exact ⟨z,x,y,hz,hx,hy,h'⟩
  · exact ⟨z,y,x,hz,hy,hx,h'⟩

private theorem defect_two (m M : ℕ) (hmM : m < M) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, defect (shifted {m,M} n) ≤ (1+ε) * log n + C := by
  obtain ⟨C,hC⟩ := defect_pair m M hmM ε hε
  refine ⟨max 0 C, fun n => ?_⟩
  by_cases h : M < n
  · exact (hC n h).trans (add_le_add le_rfl (le_max_right _ _))
  · refine (defect_le _).trans ?_
    rw [shifted, prod_pair hmM.ne, Nat.sub_eq_zero_of_le (le_of_not_gt h)]
    simp only [mul_zero, Nat.cast_zero, log_zero]
    exact add_nonneg (mul_nonneg (by positivity) (log_nat_nonneg n)) (le_max_left _ _)

open Cover in
private theorem defect_step (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t) (h₂ : t < M)
    (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) (hT : T = S.image (imagePoint m M a b))
    (ε : ℝ) (hε : 0 < ε)
    (ih : ∃ C : ℝ, ∀ n : ℕ, defect (shifted T n) ≤ (1+ε/((a : ℝ)+b)) * log n + C) :
    ∃ C : ℝ, ∀ n : ℕ, defect (shifted S n) ≤ (1+ε) * log n + C := by
  obtain ⟨C,hC⟩ := ih
  let d := (a : ℝ) + b
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ (a : ℝ) + b
    exact_mod_cast (show 1 ≤ a + b by omega)
  have hd' : 0 < d := by linarith
  let N := S.sup id + T.sup id + 2*M
  refine ⟨max (C + (d-1)*log 2) (#S * log N), fun n => ?_⟩
  by_cases h : N < n
  · have hM' : M < n := by unfold N at h; omega
    obtain ⟨hlo,hhi⟩ := imagePoint_bounds (b := b) (h₁.trans h₂) ha' hM'
    have hn : ∀ i ∈ S, i < n := by
      intro i hi
      have : i ≤ S.sup id := le_sup (f := id) hi
      unfold N at h
      omega
    have hf : ∀ i ∈ T, i < imagePoint m M a b n := by
      intro i hi
      have : i ≤ T.sup id := le_sup (f := id) hi
      unfold N at h
      omega
    have hlog : log n ≤ log 2 + log ↑(n-M) := by
      have he := log_mono_nat (show n ≤ 2*(n-M) by unfold N at h; omega)
      rwa [log_nat_mul (by decide) (by omega), Nat.cast_ofNat] at he
    have hdiv := defect_transfer hm ht hM h₁ h₂ ha hb hT hn hf
    have hupper : log (imagePoint m M a b n) ≤ d * log n := by
      simpa only [log_nat_pow, Nat.cast_add, d] using log_mono_nat hhi
    have htotal := hdiv.trans ((hC _).trans
      (add_le_add (mul_le_mul_of_nonneg_left hupper
        (show 0 ≤ 1 + ε/d by positivity)) le_rfl))
    have ee : (1+ε/d) * (d * log n) = (d+ε) * log n := by
      rw [← mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd'.ne']
    change defect (shifted S n) + (d-1)*log ↑(n-M) ≤ (1+ε/d) * (d * log n) + C at htotal
    rw [ee] at htotal
    refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
    linarith [mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hd)]
  · have h₀ := log_mono_nat ((shifted_le S n).trans
      (Nat.pow_le_pow_left (le_of_not_gt h) #S))
    rw [log_nat_pow] at h₀
    exact (defect_le _).trans (h₀.trans ((le_max_right _ _).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (log_nat_nonneg _)))))

theorem defect_shifted_le (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, defect (shifted S n) ≤ (1+ε) * log n + C := by
  induction hcard : #S using Nat.strong_induction_on generalizing S ε with
  | ind r ih =>
    by_cases hr : r ≤ 1
    · refine ⟨0, fun n => ?_⟩
      have hs := log_mono_nat (shifted_le S n)
      rw [log_nat_pow, hcard] at hs
      rw [add_zero]
      exact (defect_le _).trans (hs.trans (mul_le_mul_of_nonneg_right
        ((Nat.cast_le_one.mpr hr).trans (by linarith)) (log_nat_nonneg _)))
    by_cases hr' : r = 2
    · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (hcard.trans hr')
      rcases lt_or_gt_of_ne hij with h | h
      · exact defect_two i j h ε hε
      · rw [Finset.pair_comm]
        exact defect_two j i h ε hε
    obtain ⟨m,t,M,hm,ht,hM,h₁,h₂⟩ := ordered_triple (S := S) (by omega)
    let a := 2*(t-m)
    let b := 2*(M-t)
    let T := S.image (Cover.imagePoint m M a b)
    have ha : 0 < a := by unfold a; omega
    have hb : 0 < b := by unfold b; omega
    have hl : #T < r := (Cover.card_image_lt hm hM (h₁.trans h₂) ha hb).trans_eq hcard
    apply defect_step hm ht hM h₁ h₂ (a := a) (b := b) (T := T) rfl rfl rfl ε hε
    exact ih _ hl T _ (by positivity) rfl

theorem P_eq_shifted (y l : ℕ) : P y l = shifted (range l) (y+l) := by
  rw [P_eq_ascFactorial, ← Nat.add_descFactorial_eq_ascFactorial,
    Nat.descFactorial_eq_prod_range, shifted]

theorem log_add_le (y l : ℕ) (hy : 0 < y) : log ↑(y+l) ≤ log y + log ↑(l+1) := by
  rw [← log_nat_mul hy (by omega)]
  apply log_mono_nat
  rw [mul_add, mul_one, add_comm]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left l hy) _

theorem defect_P_le (l : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ y : ℕ, 0 < y → defect (P y l) ≤ (1+ε)*log y + C := by
  obtain ⟨C,hC⟩ := defect_shifted_le (range l) ε hε
  refine ⟨(1+ε)*log ↑(l+1) + C, fun y hy => ?_⟩
  rw [P_eq_shifted]
  have h := mul_le_mul_of_nonneg_left (log_add_le y l hy) (show 0 ≤ 1+ε by positivity)
  linarith [hC (y+l)]

theorem radical_P_lower (l : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ y : ℕ, 0 < y →
      ((l : ℝ)-1-ε) * log y ≤ log ↑(radical (P y l) : ℕ) + C := by
  obtain ⟨C,hC⟩ := defect_P_le l ε hε
  refine ⟨C, fun y hy => ?_⟩
  have h := hC y hy
  rw [defect] at h
  have h' := (mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ y))
    (Nat.cast_nonneg l : (0 : ℝ) ≤ l)).trans (le_log_P y l)
  linarith

end Consecutive.Ratio
end
end FileRatioABC

-- Runs.RatioLower
section FileRatioLower
section
namespace Consecutive.Ratio

open Filter Real UniqueFactorizationMonoid

variable {a b x k y l : ℕ}

theorem log_k_tendsto : Tendsto (fun k : ℕ => log k) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem absorb_error (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ z : ℝ,
      d*k*log k ≤ (1+δ)*z + k*C → (d-ε)*k*log k < z := by
  let δ := (ε/2)/d
  have hδ : 0 < δ := by unfold δ; positivity
  have hδd : δ*d = ε/2 := div_mul_cancel₀ _ hd.ne'
  have hcoef : (1+δ)*(d-ε) ≤ d-ε/2 := by nlinarith
  refine ⟨δ, hδ, fun C => ?_⟩
  filter_upwards [eventually_gt_atTop 0, log_k_tendsto.eventually
    (eventually_gt_atTop (C/(ε/2)))] with k hk hk'
  intro z hz
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h₁ := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : (0 : ℝ) < ε/2)).mp hk') hkr
  have h₂ := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hkr.le (log_nat_nonneg k))
  by_contra! hh
  have h₃ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+δ by positivity)
  linarith only [hz, h₁, h₂, h₃]

theorem factorial_vs_log_y (ha : 0 < a) (hb : 0 < b) (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x k y : ℕ, 0 < k → 0 < y → a * P x k = b * P y l →
      k * log k ≤ (1+δ) * log y + k*C := by
  obtain ⟨C,hC⟩ := defect_P_le l δ hδ
  refine ⟨1 + log 4 + |C + log b|, fun x k y hk hy eq => ?_⟩
  have h₁ := hC y hy
  rw [defect] at h₁
  have h₂ : C + log b ≤ k * |C + log b| :=
    (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hk))
  linarith [log_radical_budget ha hb eq]

theorem eventually_log_y_lower (ha : 0 < a) (hb : 0 < b) (l : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y : ℕ, x+k ≤ y → a * P x k = b * P y l →
      1-ε < log y / (k * log k) := by
  obtain ⟨δ,hδ,h⟩ := absorb_error 1 ε zero_lt_one hε
  obtain ⟨C,hC⟩ := factorial_vs_log_y ha hb l δ hδ
  filter_upwards [h C, eventually_gt_atTop 1] with k hk hk'
  intro x y hxy eq
  have hp : (0 : ℝ) < k := by positivity
  have hl := log_pos (Nat.one_lt_cast.mpr hk' : (1 : ℝ) < k)
  rw [lt_div_iff₀ (mul_pos hp hl), ← mul_assoc]
  apply hk
  rw [one_mul]
  exact hC x k y (by omega) (by omega) eq

theorem log_add_le_max (x k : ℕ) (hk : 0 < k) :
    log ↑(x+k) ≤ max (log x) (log k) + log 2 := by
  have h : x+k ≤ max x k * 2 := by omega
  have h' := log_mono_nat h
  rw [log_nat_mul (by omega) (by decide), Nat.cast_ofNat] at h'
  rcases le_total x k with h₁ | h₁
  · rw [max_eq_right h₁] at h'
    exact h'.trans (add_le_add (le_max_right _ _) le_rfl)
  · rw [max_eq_left h₁] at h'
    exact h'.trans (add_le_add (le_max_left _ _) le_rfl)

theorem log_y_vs_log_x (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    l * log y ≤ k * log ↑(x+k) + log a := by
  have hy := (mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ y))
    (Nat.cast_nonneg l : (0 : ℝ) ≤ l)).trans (le_log_P y l)
  linarith [log_P_gap ha hb eq, log_nat_nonneg b, log_P_le x k]

theorem factorial_vs_log_x (ha : 0 < a) (hb : 0 < b) (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x k y : ℕ, 0 < k → 0 < y → a * P x k = b * P y l →
      (l : ℝ)*k*log k ≤ (1+δ)*(k * max (log x) (log k)) + k*C := by
  obtain ⟨C,hC⟩ := factorial_vs_log_y ha hb l δ hδ
  refine ⟨l*C + (1+δ)*(log 2 + log a), fun x k y hk hy eq => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (hC x k y hk hy eq) (Nat.cast_nonneg l)
  have h₂ : l * log y ≤ k * (max (log x) (log k) + log 2) + k * log a :=
    (log_y_vs_log_x ha hb eq).trans (add_le_add
      (mul_le_mul_of_nonneg_left (log_add_le_max x k hk) (Nat.cast_nonneg _))
      (le_mul_of_one_le_left (log_nat_nonneg a) (Nat.one_le_cast.mpr hk)))
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+δ by positivity)]

theorem eventually_log_x_lower (ha : 0 < a) (hb : 0 < b) (hl : 2 < l)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y : ℕ, x+k ≤ y → a * P x k = b * P y l →
      k < x ∧ (l : ℝ)-ε < log x / log k := by
  have hl' : (2 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨δ,hδ,h⟩ := absorb_error l (min ε 1) (by linarith) (by positivity)
  obtain ⟨C,hC⟩ := factorial_vs_log_x ha hb l δ hδ
  filter_upwards [h C, eventually_gt_atTop 1] with k hk hk'
  intro x y hxy eq
  have hp : (0 : ℝ) < k := by positivity
  have hlog := log_pos (Nat.one_lt_cast.mpr hk' : (1 : ℝ) < k)
  have h₁ := hk _ (hC x k y (by omega) (by omega) eq)
  rw [mul_comm _ (k : ℝ), mul_assoc, mul_lt_mul_iff_right₀ hp] at h₁
  have h₂ : log k ≤ ((l : ℝ) - min ε 1) * log k :=
    le_mul_of_one_le_left hlog.le (by linarith [min_le_right ε (1 : ℝ)])
  have hkx : k < x := by
    by_contra! hx
    rw [max_eq_right (log_mono_nat hx)] at h₁
    exact h₁.not_ge h₂
  rw [max_eq_left (log_mono_nat hkx.le)] at h₁
  refine ⟨hkx, (lt_div_iff₀ hlog).mpr ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_left ε 1) l) hlog.le) h₁

end Consecutive.Ratio
end
end FileRatioLower

-- Runs.RatioWeights
section FileRatioWeights
section
namespace Consecutive.Ratio

open Finset Real UniqueFactorizationMonoid

variable {p x k y l m n : ℕ}

theorem P_eq_Ioc (y l : ℕ) : P y l = ∏ i ∈ Ioc y (y+l), i := by
  induction l with
  | zero => simp [P]
  | succ l ih =>
    rw [P, prod_Icc_succ_top (by omega), ← P, ih, Nat.add_succ, prod_Ioc_succ_top (by omega)]

theorem hit_count_le (y l p : ℕ) :
    #{i ∈ Ioc y (y+l) | p ∣ i} ≤ l / p + 1 := by
  have h : (Ioc 0 (y+l)).filter (fun i => p ∣ i) =
      (Ioc 0 y).filter (fun i => p ∣ i) ∪ (Ioc y (y+l)).filter (fun i => p ∣ i) := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by omega) (by omega)]
  have hd : Disjoint ((Ioc 0 y).filter (fun i => p ∣ i))
      ((Ioc y (y+l)).filter (fun i => p ∣ i)) := by
    refine disjoint_left.mpr ?_
    intro i h₁ h₂
    exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2
  have hc := congrArg Finset.card h
  rw [card_union_of_disjoint hd, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div] at hc
  have := Nat.add_div_le_div_add_div_add_one y l p
  omega

theorem div_le_factorization_factorial (l : ℕ) (hp : p.Prime) :
    l / p ≤ l.factorial.factorization p := by
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial (Nat.mul_div_le l p)) p
  rw [Nat.factorization_factorial_mul hp] at h
  omega

noncomputable def termRadicals (y l : ℕ) : ℕ := ∏ i ∈ Ioc y (y+l), radical i

theorem termRadicals_pos (y l : ℕ) : 0 < termRadicals y l :=
  prod_pos fun _ _ => Nat.radical_pos _

theorem factorization_radical (hn : 0 < n) (hp : p.Prime) :
    (radical n).factorization p = if p ∣ n then 1 else 0 := by
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    have hr : p ∈ (radical n).primeFactors := by
      rw [Nat.primeFactors_radical]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
    exact Nat.factorization_eq_one_of_squarefree squarefree_radical hp
      (Nat.dvd_of_mem_primeFactors hr)
  · rw [ite_eq_right hd]
    exact Nat.factorization_eq_zero_of_not_dvd fun h => hd (h.trans radical_dvd_self)

theorem factorization_termRadicals (y l : ℕ) (hp : p.Prime) :
    (termRadicals y l).factorization p = #{i ∈ Ioc y (y+l) | p ∣ i} := by
  rw [termRadicals, Nat.factorization_prod_apply (fun _ _ => (Nat.radical_pos _).ne')]
  calc
    _ = ∑ i ∈ Ioc y (y+l), if p ∣ i then 1 else 0 := by
      refine sum_congr rfl ?_
      intro i hi
      exact factorization_radical (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1) hp
    _ = _ := by simp

theorem termRadicals_dvd (y l : ℕ) :
    termRadicals y l ∣ l.factorial * radical (P y l) := by
  refine (Nat.factorization_prime_le_iff_dvd (termRadicals_pos y l).ne'
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.radical_pos _)).ne').mp ?_
  intro p hp
  rw [factorization_termRadicals y l hp, Nat.factorization_mul
    (Nat.factorial_ne_zero _) (Nat.radical_pos _).ne', Finsupp.add_apply,
    factorization_radical (P_pos y l) hp]
  split_ifs with hd
  · exact (hit_count_le y l p).trans (Nat.add_le_add_right (div_le_factorization_factorial l hp) _)
  · have he : (Ioc y (y+l)).filter (fun i => p ∣ i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi h
      apply hd
      rw [P_eq_Ioc]
      exact h.trans (dvd_prod_of_mem (fun i => i) hi)
    simp [he]

theorem radical_P_dvd_termRadicals (y l : ℕ) : radical (P y l) ∣ termRadicals y l := by
  rw [P_eq_Ioc]
  exact radical_prod_dvd

noncomputable def sumDefect (y l : ℕ) : ℝ := ∑ i ∈ Ioc y (y+l), defect i

theorem sumDefect_eq (y l : ℕ) :
    sumDefect y l = log (P y l) - log (termRadicals y l) := by
  have hi (i : ℕ) (h : i ∈ Ioc y (y+l)) : (i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp h).1).ne'
  have hr (i : ℕ) (_ : i ∈ Ioc y (y+l)) : (↑(radical i : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.radical_pos _).ne'
  rw [sumDefect, P_eq_Ioc, termRadicals, Nat.cast_prod, Nat.cast_prod, log_prod hi, log_prod hr,
    ← sum_sub_distrib]
  rfl

theorem sumDefect_le (y l : ℕ) : sumDefect y l ≤ defect (P y l) := by
  rw [sumDefect_eq, defect]
  exact sub_le_sub_left (log_mono_nat (Nat.le_of_dvd (termRadicals_pos _ _)
    (radical_P_dvd_termRadicals _ _))) _

theorem defect_le_sumDefect (y l : ℕ) :
    defect (P y l) ≤ sumDefect y l + log l.factorial := by
  have h := log_mono_nat (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (Nat.radical_pos _))
    (termRadicals_dvd y l))
  rw [log_nat_mul (Nat.factorial_pos _) (Nat.radical_pos _)] at h
  rw [defect, sumDefect_eq]
  linarith

theorem sumDefect_add (y m n : ℕ) :
    sumDefect y (m+n) = sumDefect y m + sumDefect (y+m) n := by
  unfold sumDefect
  rw [← add_assoc, sum_Ioc_consecutive _ (show y ≤ y+m by omega) (show y+m ≤ y+m+n by omega)]

theorem smallWeight_termRadicals (y l k : ℕ) :
    smallWeight k (termRadicals y l) ≤ log l.factorial + k * log 4 := by
  have h := smallWeight_mono k (termRadicals_pos _ _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.radical_pos _)) (termRadicals_dvd y l)
  rw [smallWeight_mul k (Nat.factorial_pos _) (Nat.radical_pos _)] at h
  refine h.trans (add_le_add (smallWeight_le _ _) ?_)
  have h₁ : smallWeight k (radical (P y l)) ≤ ∑ p ∈ Nat.primesLE k, log p := by
    apply sum_le_sum
    intro p hp
    have hv : ((radical (P y l)).factorization p : ℝ) ≤ 1 :=
      Nat.cast_le_one.mpr (squarefree_radical.natFactorization_le_one _)
    exact mul_le_of_le_one_left (log_nat_nonneg _) hv
  rw [← primeFactors_primorial, ← log_radical_eq] at h₁
  have h₂ := log_mono_nat (primorial_le_four_pow k)
  rw [log_nat_pow, Nat.cast_ofNat] at h₂
  exact h₁.trans ((log_radical_le _).trans h₂)

noncomputable def repeatWeight (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors with 2 ≤ n.factorization p, (n.factorization p : ℝ) * log p

theorem repeatWeight_le (n : ℕ) : repeatWeight n ≤ 2 * defect n := by
  have he : log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p :=
    log_nat_eq_sum_factorization n
  rw [repeatWeight, sum_filter, defect, he, log_radical_eq, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum ?_
  intro p hp
  have hlog := log_nat_nonneg p
  obtain ⟨hpp, hpn, hn⟩ := Nat.mem_primeFactors.mp hp
  have hv : 1 ≤ (n.factorization p : ℝ) :=
    Nat.one_le_cast.mpr ((hpp.dvd_iff_one_le_factorization hn).mp hpn)
  split_ifs with h
  · have hv' : 2 ≤ (n.factorization p : ℝ) := by exact_mod_cast h
    nlinarith
  · nlinarith

theorem sum_repeatWeight_le (y l : ℕ) :
    (∑ i ∈ Ioc y (y+l), repeatWeight i) ≤ 2 * sumDefect y l := by
  rw [sumDefect, mul_sum]
  exact sum_le_sum fun i _ => repeatWeight_le i

end Consecutive.Ratio
end
end FileRatioWeights

-- Runs.RatioLong
section FileRatioLong
section
namespace Consecutive.Ratio

open Finset Filter Real

private theorem chunks (d : ℕ) (hd : 0 < d) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ y, sumDefect y d ≤ 2 * log ↑(y+d) + C) (y l : ℕ) :
    (d : ℝ) * sumDefect y l ≤ l * (2 * log ↑(y+l) + C) + (d : ℝ)^2 * log ↑(y+l) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    have hl := log_nat_nonneg (y+l)
    by_cases hdl : d ≤ l
    · let m := l-d
      have hml : m < l := by unfold m; omega
      have he : l = m+d := by unfold m; omega
      have hi := ih m hml
      have hlog := log_mono_nat (show y+m ≤ y+l by omega)
      have h₁ := h (y+m)
      rw [Nat.add_assoc, ← he] at h₁
      have h₂ : sumDefect y l = sumDefect y m + sumDefect (y+m) d :=
        he ▸ sumDefect_add y m d
      rw [h₂]
      have h₃ : (l : ℝ) = m + (d : ℝ) := by exact_mod_cast he
      rw [h₃]
      linarith only [hi, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m),
        mul_le_mul_of_nonneg_left hlog (sq_nonneg (d : ℝ))]
    · have h₁ := (sumDefect_le y l).trans ((defect_le _).trans (log_P_le y l))
      have hld : (l : ℝ) ≤ d := Nat.cast_le.mpr (by omega)
      have h₂ : (d : ℝ) * l ≤ (d : ℝ)^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hld (Nat.cast_nonneg _)
      have h₃ : 0 ≤ (l : ℝ) * (2 * log ↑(y+l) + C) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
        mul_le_mul_of_nonneg_right h₂ hl, h₃]

theorem sumDefect_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, ∀ y l : ℕ,
      (d : ℝ) * sumDefect y l ≤ l * (2 * log ↑(y+l) + C) + (d : ℝ)^2 * log ↑(y+l) := by
  obtain ⟨C,hC⟩ := defect_shifted_le (range d) 1 zero_lt_one
  refine ⟨max 0 C, chunks d hd _ (le_max_left _ _) ?_⟩
  intro y
  refine (sumDefect_le _ _).trans ?_
  rw [P_eq_shifted]
  have := hC (y+d)
  rw [one_add_one_eq_two] at this
  exact this.trans (add_le_add le_rfl (le_max_right _ _))

theorem eventually_sumDefect_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ y : ℕ, sumDefect y l ≤ ε * l * log ↑(y+l) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (4/ε)
  have hd' : (0 : ℝ) < d := (by positivity : (0 : ℝ) < 4/ε).trans hd
  have h₀ : (4 : ℝ) ≤ d * ε := ((div_lt_iff₀ hε).mp hd).le
  obtain ⟨C,hC⟩ := sumDefect_bound d (Nat.cast_pos.mp hd')
  filter_upwards [eventually_ge_atTop (d^2), log_k_tendsto.eventually
    (eventually_ge_atTop C)] with l hl hlog
  intro y
  have h₁ : (d : ℝ)^2 ≤ l := by exact_mod_cast hl
  have h₂ := hlog.trans (log_mono_nat (Nat.le_add_left l y))
  have h₃ := log_nat_nonneg (y+l)
  apply le_of_mul_le_mul_left _ hd'
  linarith only [hC y l, mul_le_mul_of_nonneg_right h₁ h₃,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg l),
    mul_le_mul_of_nonneg_right h₀ (mul_nonneg (Nat.cast_nonneg l) h₃)]

theorem eventually_sum_repeatWeight_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ y : ℕ,
      (∑ i ∈ Ioc y (y+l), repeatWeight i) ≤ ε * l * log ↑(y+l) := by
  filter_upwards [eventually_sumDefect_le (ε/2) (by positivity)] with l hl
  intro y
  linarith [sum_repeatWeight_le y l, hl y]

theorem log_factorial_le (l : ℕ) : log l.factorial ≤ l * log l := by
  simpa only [log_nat_pow] using log_mono_nat (Nat.factorial_le_pow l)

theorem eventually_defect_P_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ y : ℕ,
      defect (P y l) ≤ ε*l*log ↑(y+l) + l*log l := by
  filter_upwards [eventually_sumDefect_le ε hε] with l hl
  intro y
  exact (defect_le_sumDefect y l).trans (add_le_add (hl y) (log_factorial_le l))

variable {a b : ℕ}

theorem eventually_factorial_balance (ha : 0 < a) (hb : 0 < b) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ, l ≤ k → a * P x k = b * P y l →
      (k : ℝ)*log k ≤ δ*k*log ↑(x+k) + l*log l + k*C := by
  refine ⟨1 + log 4 + log b + δ*(1 + log a), ?_⟩
  filter_upwards [eventually_defect_P_le δ hδ, eventually_gt_atTop 0] with l hl hl'
  intro x k y hlk eq
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have h₁ := hl y
  rw [defect] at h₁
  have h₂ := (log_P_compare ha hb eq).2
  have h₃ : (l : ℝ) + log a ≤ k + (k : ℝ) * log a := add_le_add (Nat.cast_le.mpr hlk) (le_mul_of_one_le_left (log_nat_nonneg a) hk)
  have h₄ := le_mul_of_one_le_left (log_nat_nonneg b) hk
  linarith only [log_radical_budget ha hb eq, h₁, h₄,
    mul_le_mul_of_nonneg_left (h₂.trans h₃) hδ.le]

theorem eventually_lengths_close (ha : 0 < a) (hb : 0 < b) (B : ℝ) (hB : 0 < B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ, l ≤ k → log ↑(x+k) ≤ B*log k →
      a * P x k = b * P y l → (1-ε) * k < l := by
  let δ := (ε/2)/B
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ*B = ε/2 := div_mul_cancel₀ _ hB.ne'
  obtain ⟨C,hC⟩ := eventually_factorial_balance ha hb δ hδ
  filter_upwards [hC, eventually_gt_atTop 1, log_k_tendsto.eventually
    (eventually_gt_atTop (C/(ε/2)))] with l hl hl' hlog
  intro x k y hlk hB' eq
  have hkl : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpos := log_pos (Nat.one_lt_cast.mpr (show 1 < k by omega) : (1 : ℝ) < k)
  have h₁ := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : (0 : ℝ) < ε/2)).mp
    (hlog.trans_le (log_mono_nat hlk))) hkl
  have h₂ : δ*k*log ↑(x+k) ≤ ε/2 * k * log k := by
    rw [← hd]
    have h := mul_le_mul_of_nonneg_left hB' (show 0 ≤ δ * (k : ℝ) by positivity)
    linarith only [h]
  have h₃ := mul_le_mul_of_nonneg_left (log_mono_nat hlk) (Nat.cast_nonneg l)
  apply lt_of_mul_lt_mul_right _ hpos.le
  linarith only [h₁,h₂,h₃,hl x k y hlk eq]

theorem eventually_log_y_upper (ha : 0 < a) (hb : 0 < b) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ, l ≤ k → log ↑(x+k) ≤ B*log k →
      a * P x k = b * P y l → log ↑(y+l) ≤ (2*B+2)*log k := by
  filter_upwards [eventually_lengths_close ha hb B hB (1/2) (by norm_num),
    log_k_tendsto.eventually (eventually_ge_atTop (max 1 (log a))),
    eventually_gt_atTop 0] with l hl hlog hl'
  intro x k y hlk hB' eq
  have hlp : (0 : ℝ) < l := Nat.cast_pos.mpr hl'
  have h₁ : (k : ℝ) ≤ 2*l := by linarith [hl x k y hlk hB' eq]
  have h₂ := hlog.trans (log_mono_nat hlk)
  have h₃ := (le_max_left _ _).trans h₂
  have h₄ := (le_max_right _ _).trans h₂
  have h₅ : log a ≤ l * log k := h₄.trans
    (le_mul_of_one_le_left (log_nat_nonneg k) (Nat.one_le_cast.mpr hl'))
  have h₆ := mul_le_mul_of_nonneg_left h₃ hlp.le
  have h₇ := mul_le_mul_of_nonneg_left hB' (Nat.cast_nonneg k)
  have h₈ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hB.le (log_nat_nonneg k))
  apply le_of_mul_le_mul_left _ hlp
  linarith only [(log_P_compare ha hb eq).2,h₅,h₆,h₇,h₈]

end Consecutive.Ratio
end
end FileRatioLong

-- Runs.RatioIntegral
section FileRatioIntegral
section
namespace Consecutive.Ratio.Transfer

open Polynomial
open scoped nonZeroDivisors

noncomputable section

def clear (P : ℚ[X]) : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ P

def value (P : ℤ[X]) (x : ℕ) : ℕ := (P.eval (x : ℤ)).natAbs

theorem clear_spec (P : ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ (clear P).map (algebraMap ℤ ℚ) = C (d : ℚ) * P := by
  obtain ⟨d,hd,h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [clear, h, ← IsScalarTower.algebraMap_smul ℚ d P, Polynomial.smul_eq_C_mul]
  rfl

theorem clear_ne_zero {P : ℚ[X]} (hp : P ≠ 0) : clear P ≠ 0 :=
  fun h => hp (IsFractionRing.integerNormalization_eq_zero_iff.mp h)

theorem clear_degree (P : ℚ[X]) : (clear P).natDegree = P.natDegree := by
  obtain ⟨d,hd,h⟩ := clear_spec P
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) (clear P), h,
    natDegree_C_mul (by exact_mod_cast hd : (d : ℚ) ≠ 0)]

theorem clear_associated (P : ℚ[X]) :
    Associated ((clear P).map (algebraMap ℤ ℚ)) P := by
  obtain ⟨d,hd,h⟩ := clear_spec P
  rw [h, mul_comm]
  exact associated_mul_unit_left _ _ ((isUnit_iff_ne_zero.mpr
    (by exact_mod_cast hd : (d : ℚ) ≠ 0)).map C)

theorem value_mul (P Q : ℤ[X]) (x : ℕ) : value (P*Q) x = value P x * value Q x := by
  rw [value, eval_mul, Int.natAbs_mul, value, value]

theorem value_pow (P : ℤ[X]) (x e : ℕ) : value (P^e) x = value P x ^ e := by
  rw [value, eval_pow, Int.natAbs_pow, value]

theorem rational_eval (P : ℤ[X]) (x : ℕ) :
    (P.map (algebraMap ℤ ℚ)).eval (x : ℚ) = (↑(P.eval (x : ℤ)) : ℚ) := by
  rw [eval_natCast_map]
  rfl

variable {P Q : ℤ[X]} {f g : ℚ[X]}

theorem values_dvd_of_comp
    (h : P.map (algebraMap ℤ ℚ) ∣ (Q.map (algebraMap ℤ ℚ)).comp f) :
    ∃ d : ℕ, 0 < d ∧ ∀ x z : ℕ, f.eval (x : ℚ) = z → value P x ∣ d * value Q z := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨d,hd,he⟩ := clear_spec R
  have heq : C (d : ℚ) * (Q.map (algebraMap ℤ ℚ)).comp f =
      P.map (algebraMap ℤ ℚ) * (clear R).map (algebraMap ℤ ℚ) := by
    rw [he, hR]
    ring
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, fun x z hx => ?_⟩
  have hv := congrArg (Polynomial.eval (x : ℚ)) heq
  rw [eval_mul, eval_C, eval_comp, hx, rational_eval, eval_mul, rational_eval, rational_eval] at hv
  have hZ : d * Q.eval (z : ℤ) = P.eval (x : ℤ) * (clear R).eval (x : ℤ) := by
    exact_mod_cast hv
  rw [value, value, ← Int.natAbs_mul, Int.natAbs_dvd_natAbs, hZ]
  exact dvd_mul_right _ _

theorem values_coprime_of_comp
    (h : IsCoprime (P.map (algebraMap ℤ ℚ)) ((Q.map (algebraMap ℤ ℚ)).comp f)) :
    ∃ d : ℕ, 0 < d ∧ ∀ x z : ℕ, f.eval (x : ℚ) = z → Nat.gcd (value P x) (value Q z) ∣ d := by
  obtain ⟨L,R,hLR⟩ := h
  obtain ⟨d,hd,he⟩ := clear_spec L
  obtain ⟨e,he',he₁⟩ := clear_spec R
  have heq : (C (e : ℚ) * (clear L).map (algebraMap ℤ ℚ)) * P.map (algebraMap ℤ ℚ) +
      (C (d : ℚ) * (clear R).map (algebraMap ℤ ℚ)) * (Q.map (algebraMap ℤ ℚ)).comp f =
      C (d : ℚ) * C (e : ℚ) := by
    rw [he, he₁]
    calc
      _ = C (d : ℚ) * C (e : ℚ) *
          (L * P.map (algebraMap ℤ ℚ) + R * (Q.map (algebraMap ℤ ℚ)).comp f) := by ring
      _ = _ := by rw [hLR, mul_one]
  refine ⟨(d*e).natAbs, Int.natAbs_pos.mpr (mul_ne_zero hd he'), fun x z hx => ?_⟩
  have hv := congrArg (Polynomial.eval (x : ℚ)) heq
  simp only [eval_add, eval_mul, eval_C, eval_comp, hx, rational_eval] at hv
  have hZ : e * (clear L).eval (x : ℤ) * P.eval (x : ℤ) +
      d * (clear R).eval (x : ℤ) * Q.eval (z : ℤ) = d*e := by exact_mod_cast hv
  let v := Nat.gcd (value P x) (value Q z)
  have hp : (v : ℤ) ∣ P.eval (x : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.gcd_dvd_left _ _
  have hq : (v : ℤ) ∣ Q.eval (z : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.gcd_dvd_right _ _
  have h₀ : (v : ℤ) ∣ d*e := by
    rw [← hZ]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h₀

theorem values_gcd_bound {A B T : ℤ[X]}
    (hc : IsCoprime (A.map (algebraMap ℤ ℚ)) ((T.map (algebraMap ℤ ℚ)).comp f))
    (hd : B.map (algebraMap ℤ ℚ) ∣ (T.map (algebraMap ℤ ℚ)).comp g) :
    ∃ D : ℕ, 0 < D ∧ ∀ x y z : ℕ, f.eval (x : ℚ) = z → g.eval (y : ℚ) = z →
      Nat.gcd (value A x) (value B y) ≤ D := by
  obtain ⟨c,hc',hc₁⟩ := values_coprime_of_comp hc
  obtain ⟨d,hd',hd₁⟩ := values_dvd_of_comp hd
  refine ⟨d*c, Nat.mul_pos hd' hc', fun x y z hx hy => ?_⟩
  apply Nat.le_of_dvd (Nat.mul_pos hd' hc')
  refine dvd_trans ?_ (mul_dvd_mul_left d (hc₁ x z hx))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    ((Nat.gcd_dvd_right _ _).trans (hd₁ y z hy))

end

end Consecutive.Ratio.Transfer
end
end FileRatioIntegral

-- Runs.RatioGrowth
section FileRatioGrowth
section
namespace Consecutive.Ratio.Transfer

open Polynomial Filter Real UniqueFactorizationMonoid
open scoped Topology

theorem real_value (P : ℤ[X]) (x : ℕ) :
    (value P x : ℝ) = |(P.map (algebraMap ℤ ℝ)).eval (x : ℝ)| := by
  rw [value, Nat.cast_natAbs, Int.cast_abs, eval_natCast_map]
  rfl

theorem value_tendsto {P : ℤ[X]} (h : 0 < P.natDegree) :
    Tendsto (fun n : ℕ => (value P n : ℝ)) atTop atTop := by
  have hd : 0 < (P.map (algebraMap ℤ ℝ)).degree := by
    rw [← natDegree_pos_iff_degree_pos,
      natDegree_map_eq_of_injective (algebraMap ℤ ℝ).injective_int]
    exact h
  simp_rw [real_value]
  exact (abs_tendsto_atTop hd).comp tendsto_natCast_atTop_atTop

theorem log_value_bounds {P : ℤ[X]} (hp : P ≠ 0) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, 0 < value P n ∧
      P.natDegree * log n - K ≤ log (value P n) ∧
      log (value P n) ≤ P.natDegree * log n + K := by
  let F := P.map (algebraMap ℤ ℝ)
  have h₁ : F.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℝ).injective_int P
  have h₂ : F.leadingCoeff ≠ 0 := by
    rw [show F = _ from rfl, leadingCoeff_map_of_injective (algebraMap ℤ ℝ).injective_int]
    exact (map_ne_zero_iff _ (algebraMap ℤ ℝ).injective_int).mpr (leadingCoeff_ne_zero.mpr hp)
  have h₃ : F.degree = ((X : ℝ[X]) ^ P.natDegree).degree := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp h₂), h₁, degree_X_pow]
  have ht : Tendsto (fun n : ℕ => F.eval (n : ℝ) / (n : ℝ) ^ P.natDegree)
      atTop (𝓝 F.leadingCoeff) := by
    simpa only [Function.comp_def, leadingCoeff_X_pow, div_one, eval_pow, eval_X] using
      (div_tendsto_atTop_leadingCoeff_div_of_degree_eq h₃).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  let K := |log F.leadingCoeff| + 1
  have hlow : -K < log F.leadingCoeff := by unfold K; linarith [neg_abs_le (log F.leadingCoeff)]
  have hhigh : log F.leadingCoeff < K := by unfold K; linarith [le_abs_self (log F.leadingCoeff)]
  refine ⟨K, ?_⟩
  filter_upwards [ht.eventually_ne h₂, (ht.log h₂).eventually_const_lt hlow,
    (ht.log h₂).eventually_lt_const hhigh, eventually_gt_atTop 0] with n hn hl hu hn'
  have he : F.eval (n : ℝ) ≠ 0 := fun h => hn (by rw [h, zero_div])
  have hd : (n : ℝ) ^ P.natDegree ≠ 0 := by positivity
  rw [log_div he hd, log_pow] at hl hu
  have he' : log (value P n) = log (F.eval (n : ℝ)) := by rw [real_value, log_abs]
  have hpos : 0 < value P n := Nat.cast_pos.mp (by rw [real_value]; exact abs_pos.mpr he)
  exact ⟨hpos, by linarith, by linarith⟩

private theorem lcm_sq_dvd {u v z : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < z)
    (h₁ : u^2 ∣ z) (h₂ : v^2 ∣ z) : (Nat.lcm u v)^2 ∣ z := by
  have hu' := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hu.ne') hz.ne').mpr h₁
  have hv' := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hv.ne') hz.ne').mpr h₂
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Nat.lcm_pos hu hv).ne') hz.ne').mp
  intro p
  specialize hu' p
  specialize hv' p
  rw [Nat.factorization_pow, Finsupp.smul_apply] at hu' hv' ⊢
  rw [Nat.factorization_lcm hu.ne' hv.ne', Finsupp.sup_apply]
  rcases le_total (u.factorization p) (v.factorization p) with h | h
  · rw [sup_eq_right.mpr h]
    exact hv'
  · rw [sup_eq_left.mpr h]
    exact hu'

theorem square_defect_lower {u v z c d D : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < z)
    (hc : 0 < c) (hd : 0 < d) (h₁ : u^2 ∣ c*z) (h₂ : v^2 ∣ d*z) (hg : Nat.gcd u v ≤ D) :
    log u + log v ≤ defect z + log c + log d + log D := by
  have hn := Nat.mul_pos (Nat.mul_pos hc hd) hz
  have hl := Nat.lcm_pos hu hv
  have hl₂ := lcm_sq_dvd hu hv hn
    (h₁.trans (by rw [mul_comm c d, mul_assoc]; exact dvd_mul_left (c*z) d))
    (h₂.trans (by rw [mul_assoc]; exact dvd_mul_left (d*z) c))
  have h₃ := defect_mono hl₂ hn
  have h₄ : log (Nat.lcm u v) ≤ defect ((Nat.lcm u v)^2) := by
    rw [defect, log_nat_pow, radical_pow _ (by decide : (2:ℕ) ≠ 0), Nat.cast_ofNat]
    linarith [log_radical_le (Nat.lcm u v)]
  have h₅ := log_mono_nat (Nat.le_of_dvd (Nat.radical_pos _)
    (radical_dvd_radical (dvd_mul_left z (c*d)) hn.ne'))
  have h₆ := congrArg (fun n : ℕ => log n) (Nat.gcd_mul_lcm u v)
  change log ↑(u.gcd v * u.lcm v) = log ↑(u*v) at h₆
  rw [log_nat_mul (Nat.gcd_pos_of_pos_left _ hu) hl, log_nat_mul hu hv] at h₆
  unfold defect at h₃ h₄ ⊢
  rw [log_nat_mul (Nat.mul_pos hc hd) hz, log_nat_mul hc hd] at h₃
  linarith [log_mono_nat hg]

end Consecutive.Ratio.Transfer
end
end FileRatioGrowth
