import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

/-!
Port of the Pas/Mahler interpolation, twin Newton triangularization and
Archimedean bounds.  Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), OAI/NumberTheory/RankCircuits/Pas/Mahler/{Core,Matrix,Bounds,Twin,Newton}.lean,
restated for the definitions in Conjectures.Bsd.ClosureExportRcSqVfMega.M03PasMahler.
-/

section
namespace Conjectures.Bsd.RcSqVfMega.Pas
open fwdDiff Function

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {m n : ℕ} {f g : ℤ → A}

lemma isMahler_zero_iff : IsMahler 0 f ↔ f = 0 := Iff.rfl

lemma isMahler_succ_iff : IsMahler (m+1) f ↔ IsMahler m (fwdDiff (1 : ℤ) f) := Iff.rfl

lemma diff_zero : fwdDiff (1 : ℤ) (0 : ℤ → A) = 0 :=
  fwdDiff_const 1 0

lemma diff_iter_map {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (p : F) (m : ℕ) (f : ℤ → A) (x : ℤ) :
    (fwdDiff (1 : ℤ))^[m] (fun z => p (f z)) x = p ((fwdDiff (1 : ℤ))^[m] f x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', fwdDiff, fwdDiff, ih, ih, map_sub]

namespace IsMahler

lemma mono (hf : IsMahler m f) (h : m ≤ n) : IsMahler n f := by
  induction n, h using Nat.le_induction with
  | base => assumption
  | succ n _ ih => rw [IsMahler, iterate_succ_apply', ih, diff_zero]

lemma zero : IsMahler m (fun _ => (0 : A)) :=
  (isMahler_zero_iff.mpr rfl).mono (Nat.zero_le m)

lemma const (a : A) : IsMahler 1 (fun _ => a) :=
  fwdDiff_const 1 a

lemma congr (hf : IsMahler m f) (h : ∀ x, f x = g x) : IsMahler m g := funext h ▸ hf

lemma add (hf : IsMahler m f) (hg : IsMahler m g) : IsMahler m (fun x => f x + g x) := by
  show (fwdDiff (1 : ℤ))^[m] (f+g) = 0
  rw [fwdDiff_iter_add, hf, hg, add_zero]

lemma map (hf : IsMahler m f) {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (p : F) : IsMahler m (fun x => p (f x)) := by
  funext x
  rw [diff_iter_map, hf, Pi.zero_apply, map_zero]
  rfl

lemma post (hf : IsMahler m f) (p : A → B) (h : ∀ a b, p (a+b) = p a + p b) :
    IsMahler m (fun x => p (f x)) :=
  hf.map (AddMonoidHom.mk' p h)

lemma neg (hf : IsMahler m f) : IsMahler m (fun x => -f x) :=
  hf.post _ (fun _ _ => neg_add _ _)

lemma sub (hf : IsMahler m f) (hg : IsMahler m g) : IsMahler m (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {ι : Type*} (s : Finset ι) {g : ι → ℤ → A}
    (h : ∀ i ∈ s, IsMahler m (g i)) : IsMahler m (fun x => ∑ i ∈ s, g i x) := by
  have hm : IsMahler m (∑ i ∈ s, g i) := by
    rw [IsMahler, fwdDiff_iter_finsetSum, Finset.sum_eq_zero h]
  exact hm.congr (fun _ => Finset.sum_apply _ _ _)

lemma shift (hf : IsMahler m f) (a : ℤ) : IsMahler m (fun x => f (x+a)) := by
  funext x
  rw [fwdDiff_iter_comp_add, hf]
  rfl

lemma diff (hf : IsMahler (m+1) f) : IsMahler m (fwdDiff (1 : ℤ) f) := hf

lemma diff_any (hf : IsMahler (m+1) f) (a : ℤ) : IsMahler m (fwdDiff a f) := by
  induction a using Int.induction_on with
  | zero => exact zero.congr (fun _ => by simp [fwdDiff])
  | succ i ih =>
    refine ((hf.diff.shift (i:ℤ)).add ih).congr (fun x => ?_)
    simp [fwdDiff, add_assoc]
  | pred i ih =>
    refine (ih.sub (hf.diff.shift (-↑i - 1))).congr (fun x => ?_)
    simp only [fwdDiff, add_assoc, sub_add_cancel]
    abel

lemma affine (hf : IsMahler m f) (a b : ℤ) : IsMahler m (fun x => f (a*x+b)) := by
  induction m generalizing f with
  | zero => rw [isMahler_zero_iff.mp hf]; exact zero
  | succ m ih =>
    rw [isMahler_succ_iff]
    refine (ih (hf.diff_any a)).congr (fun x => ?_)
    rw [fwdDiff, fwdDiff, mul_add, mul_one, add_right_comm _ b a]

lemma eq_const_of_diff_zero (h : fwdDiff (1 : ℤ) f = 0) (x : ℤ) : f x = f 0 := by
  have H (i : ℤ) : f (i+1) = f i := sub_eq_zero.mp (congrFun h i)
  induction x using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [H, ih]
  | pred i ih => rw [← H, sub_add_cancel, ih]

lemma eq_zero (hf : IsMahler m f) (h : ∀ i : Fin m, f i = 0) : f = 0 := by
  induction m generalizing f with
  | zero => exact hf
  | succ m ih =>
    have hd := ih hf.diff (fun i => by
      have h0 : f i = 0 := h i.castSucc
      have h1 : f (i+1) = 0 := by simpa using h i.succ
      rw [fwdDiff, h0, h1, sub_self])
    funext x
    rw [eq_const_of_diff_zero hd x]
    simpa using h 0

lemma ext (hf : IsMahler m f) (hg : IsMahler m g)
    (h : ∀ i : Fin m, f i = g i) : f = g :=
  sub_eq_zero.mp ((hf.sub hg).eq_zero (fun i => sub_eq_zero.mpr (h i)))

variable {C : Type*} [AddCommGroup C]

lemma bi {g : ℤ → B} (hf : IsMahler m f) (hg : IsMahler n g)
    (p : A → B → C) (hl : ∀ a a' b, p (a+a') b = p a b + p a' b)
    (hr : ∀ a b b', p a (b+b') = p a b + p a b') :
    IsMahler (m+n-1) (fun x => p (f x) (g x)) := by
  let L (b : B) := AddMonoidHom.mk' (fun a => p a b) (fun a a' => hl a a' b)
  let R (a : A) := AddMonoidHom.mk' (p a) (hr a)
  induction m generalizing f g n with
  | zero =>
    rw [isMahler_zero_iff.mp hf]
    exact zero.congr (fun x => (map_zero (L (g x))).symm)
  | succ m ihm =>
    induction n generalizing f g with
    | zero =>
      rw [isMahler_zero_iff.mp hg]
      exact zero.congr (fun x => (map_zero (R (f x))).symm)
    | succ n ihn =>
      rw [show m+1+(n+1)-1 = (m+n)+1 by omega, isMahler_succ_iff]
      refine (((ihm hf.diff (hg.shift 1)).mono (by omega)).add ((ihn hf hg.diff).mono
        (by omega))).congr (fun x => ?_)
      show L (g (x+1)) (f (x+1)-f x) + R (f x) (g (x+1)-g x) = _
      rw [map_sub, map_sub]
      exact sub_add_sub_cancel (p _ _) (p _ _) (p _ _)

variable {R : Type*} [Ring R]

lemma smul [Module R A] {f : ℤ → R} {g : ℤ → A}
    (hf : IsMahler m f) (hg : IsMahler n g) :
    IsMahler (m+n-1) (fun x => f x • g x) :=
  hf.bi hg _ add_smul smul_add

lemma mul {f g : ℤ → R} (hf : IsMahler m f) (hg : IsMahler n g) :
    IsMahler (m+n-1) (fun x => f x * g x) :=
  hf.smul hg

lemma smul_const [Module R A] {f : ℤ → R} (hf : IsMahler m f) (a : A) :
    IsMahler m (fun x => f x • a) :=
  hf.post (· • a) (fun _ _ => add_smul _ _ _)

lemma cast {f : ℤ → ℤ} (hf : IsMahler m f) (R : Type*) [Ring R] :
    IsMahler m (fun x => (f x : R)) :=
  hf.map (Int.castRingHom R)

end IsMahler

lemma diff_choose (j : ℕ) :
    fwdDiff (1 : ℤ) (fun x : ℤ => Ring.choose x (j+1)) = fun x => Ring.choose x j := by
  funext x
  rw [fwdDiff, Ring.choose_succ_succ, add_sub_cancel_right]

lemma isMahler_choose (j : ℕ) : IsMahler (j+1) (fun x => Ring.choose x j) := by
  induction j with
  | zero => simp only [Ring.choose_zero_right]; exact .const _
  | succ j ih => rw [isMahler_succ_iff, diff_choose]; exact ih

lemma isMahler_eval (a : Fin m → A) :
    IsMahler m (fun x => ∑ j : Fin m, Ring.choose x j • a j) :=
  .sum _ (fun j _ => ((isMahler_choose j).smul_const (a j)).mono j.isLt)

lemma IsMahler.coeff_eq_zero (hf : IsMahler m f) {j : ℕ} (h : m ≤ j) :
    mcoeff f j = 0 :=
  congrFun (hf.mono h) 0

lemma newton_nat (f : ℤ → A) (i : Fin m) :
    f i = ∑ j : Fin m, Ring.choose (i : ℤ) j • mcoeff f j := by
  have h := shift_eq_sum_fwdDiff_iter 1 f i 0
  rw [zero_add, nsmul_one] at h
  simp only [h, Ring.choose_natCast, natCast_zsmul]
  rw [Fin.sum_univ_eq_sum_range (fun j => i.val.choose j • mcoeff f j)]
  refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  rw [Nat.choose_eq_zero_of_lt hj, zero_smul]

lemma IsMahler.newton (hf : IsMahler m f) (x : ℤ) :
    f x = ∑ j : Fin m, Ring.choose x j • mcoeff f j :=
  congrFun (hf.ext (isMahler_eval (fun j : Fin m => mcoeff f j)) (newton_nat f)) x

lemma mcoeff_eq_sum (f : ℤ → A) (i : Fin m) :
    mcoeff f i = ∑ j : Fin m, ((-1 : ℤ) ^ (i.val-j.val) * i.val.choose j) • f j := by
  let g (j : ℕ) := ((-1 : ℤ) ^ (i.val-j) * i.val.choose j) • f j
  rw [mcoeff, fwdDiff_iter_eq_sum_shift]
  simp_rw [zero_add, nsmul_one]
  show ∑ j ∈ Finset.range (i.val+1), g j = ∑ j : Fin m, g j
  rw [Fin.sum_univ_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  simp [g, Nat.choose_eq_zero_of_lt hj]

lemma isMahler_periodic_one {p : ℕ} (hp : p.Prime)
    (h : ∀ x, f (x+p) = f x) (ht : p • f = 0) : IsMahler p f := by
  funext x
  have H := shift_eq_sum_fwdDiff_iter 1 f p x
  rw [nsmul_one, h, Finset.sum_range_succ, Nat.choose_self, one_smul,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos) ?_, Nat.choose_zero_right,
    one_smul, iterate_zero_apply] at H
  · simpa using H.symm
  intro j hj hj0
  obtain ⟨d, hd⟩ := hp.dvd_choose_self hj0 (Finset.mem_range.mp hj)
  have H' : p • (fwdDiff (1 : ℤ))^[j] f = 0 := by
    rw [← fwdDiff_iter_const_smul, ht]
    exact IsMahler.zero
  rw [hd, mul_comm, mul_smul, show p • (fwdDiff (1 : ℤ))^[j] f x = 0 from congrFun H' x, smul_zero]

lemma isMahler_periodic {p e : ℕ} (hp : p.Prime)
    (h : ∀ x, f (x+p) = f x) (ht : p^e • f = 0) : IsMahler (p*e) f := by
  induction e generalizing f with
  | zero =>
    rw [pow_zero, one_smul] at ht
    rw [ht]; exact .zero
  | succ e ih =>
    rw [Nat.mul_succ, add_comm, IsMahler, iterate_add_apply]
    apply isMahler_periodic_one hp
    · intro x; rw [← fwdDiff_iter_comp_add, funext h]
    rw [← fwdDiff_iter_const_smul]
    apply ih
    · simp only [Pi.smul_apply, h, implies_true]
    simpa only [pow_succ, mul_smul] using ht

end Conjectures.Bsd.RcSqVfMega.Pas
end

section
namespace Conjectures.Bsd.RcSqVfMega.Pas
open Matrix

variable {ι κ : Type*} {m : ℕ}

lemma icast_apply (R : Type*) [Ring R] (P : Matrix ι κ ℤ) (i : ι) (j : κ) :
    icast R P i j = (P i j : R) := rfl

lemma icast_mul (R : Type*) [Ring R] (P : Matrix ι κ ℤ) {α : Type*} [Fintype κ]
    (B : Matrix κ α ℤ) :
    icast R (P * B) = icast R P * icast R B := Matrix.map_mul (f := Int.castRingHom R)

lemma icast_one (R : Type*) [Ring R] [DecidableEq ι] :
    icast R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [icast_apply, Matrix.one_apply]

lemma icast_zsmul (R : Type*) [Ring R] (P : Matrix ι κ ℤ) (d : ℤ) :
    icast R (d • P) = d • icast R P := by
  ext i j; simp [icast_apply, Matrix.smul_apply, zsmul_eq_mul]

lemma icast_int (P : Matrix ι κ ℤ) : icast ℤ P = P := by
  ext i j; simp [icast_apply]

lemma binM_apply (z : ι → ℤ) (i : ι) (j : Fin m) :
    binM m z i j = Ring.choose (z i) j := rfl

lemma pasM_apply (i j : Fin m) : pasM m i j = i.val.choose j :=
  Ring.choose_natCast ..

lemma diffM_apply (i j : Fin m) : diffM m i j = (-1)^(i.val-j.val) * i.val.choose j := rfl

lemma interpM_apply (z : ι → ℤ) (i : ι) (j : Fin m) :
    interpM m z i j = cardPoly j (z i) := rfl

lemma shiftM_apply (t : ℤ) (i j : Fin m) :
    shiftM m t i j = cardPoly j (i+t) := rfl

lemma isMahler_cardPoly (j : Fin m) : IsMahler m (cardPoly j) :=
  .sum _ (fun i _ => ((isMahler_choose i).post (· * diffM m i j)
    (fun _ _ => add_mul ..)).mono i.isLt)

section
variable {A : Type*} [AddCommGroup A]

lemma cardPoly_eval (f : ℤ → A) (x : ℤ) :
    ∑ j : Fin m, cardPoly j x • f j =
      ∑ j : Fin m, Ring.choose x j • mcoeff f j := by
  simp only [cardPoly, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mcoeff_eq_sum f i, Finset.smul_sum]
  rfl

lemma IsMahler.interp {f : ℤ → A} (hf : IsMahler m f) (x : ℤ) :
    ∑ j : Fin m, cardPoly j x • f j = f x := by
  rw [cardPoly_eval, ← hf.newton]

end

lemma cardPoly_nat (j i : Fin m) : cardPoly j i = if i = j then 1 else 0 := by
  let f (x : ℤ) := if x = j then (1 : ℤ) else 0
  have h := cardPoly_eval (m := m) f i
  rw [← newton_nat] at h
  simpa [f, Fin.val_inj] using h

lemma pasM_mul_diffM (m : ℕ) : pasM m * diffM m = 1 := by
  ext i j; exact cardPoly_nat j i

lemma diffM_mul_pasM (m : ℕ) : diffM m * pasM m = 1 :=
  mul_eq_one_comm.mp (pasM_mul_diffM m)

lemma interpM_mul_pasM (z : ι → ℤ) :
    interpM m z * pasM m = binM m z := by
  rw [interpM, Matrix.mul_assoc, diffM_mul_pasM, Matrix.mul_one]

section
variable {R : Type*} [Ring R] {f : ℤ → R}

lemma IsMahler.interp_mul (hf : IsMahler m f) (x : ℤ) :
    ∑ j : Fin m, (cardPoly j x : R) * f j = f x := by
  simpa only [zsmul_eq_mul] using hf.interp x

lemma IsMahler.interp_vec (hf : IsMahler m f) (z : ι → ℤ) :
    icast R (interpM m z) *ᵥ (fun j => f j) = fun i => f (z i) := by
  funext i
  exact hf.interp_mul _

lemma IsMahler.shift_vec (hf : IsMahler m f) (t : ℤ) :
    icast R (shiftM m t) *ᵥ (fun j => f j) = fun i : Fin m => f (i+t) :=
  hf.interp_vec (fun i : Fin m => i+t)

lemma IsMahler.interp_int {f : ℤ → ℤ} (hf : IsMahler m f) (x : ℤ) :
    ∑ j : Fin m, cardPoly j x * f j = f x := by
  simpa using hf.interp_mul x

end

lemma interpM_mul_shiftM (z : ι → ℤ) (t : ℤ) :
    interpM m z * shiftM m t = interpM m (fun i => z i + t) := by
  ext i j
  exact ((isMahler_cardPoly j).shift t).interp_int _

lemma shiftM_add (s t : ℤ) :
    shiftM m (s+t) = shiftM m s * shiftM m t := by
  simpa [shiftM, add_assoc] using (interpM_mul_shiftM (m := m) (fun i : Fin m => i+s) t).symm

lemma shiftM_zero (m : ℕ) : shiftM m 0 = 1 := by
  ext i j; rw [shiftM_apply, add_zero, cardPoly_nat, Matrix.one_apply]

open fwdDiff

lemma isMahler_matrix {A : Type*} [AddCommGroup A] (f : ℤ → Matrix ι κ A) :
    IsMahler m f ↔ ∀ i j, IsMahler m (fun x => f x i j) := by
  refine ⟨fun h i j => h.map (entryAddMonoidHom A i j), fun h => ?_⟩
  funext x; ext i j
  exact (diff_iter_map (entryAddMonoidHom A i j) m f x).symm.trans (congrFun (h i j) x)

lemma isMahler_shiftM (m : ℕ) : IsMahler m (shiftM m) := by
  rw [isMahler_matrix]
  intro i j
  exact ((isMahler_cardPoly j).shift i).congr (fun t => by rw [shiftM_apply, add_comm])

lemma IsMahler.icast {f : ℤ → Matrix ι κ ℤ} (h : IsMahler m f) (R : Type*) [Ring R] :
    IsMahler m (fun x => icast R (f x)) :=
  h.post _ (fun _ _ => by ext; simp [icast_apply])

end Conjectures.Bsd.RcSqVfMega.Pas
end

section
namespace Conjectures.Bsd.RcSqVfMega.Pas
open Chebyshev

variable {m : ℕ}

lemma denom_pos (r : ℕ) : 0 < denom r := by
  unfold denom
  exact Int.natCast_pos.mpr (Nat.lcmUpto_pos r)

lemma natAbs_choose (x : ℤ) (j : ℕ) :
    ∃ n ≤ x.natAbs + j, (x < 0 ∨ (j : ℤ) ≤ x → j ≤ n) ∧
      (Ring.choose x j).natAbs = n.choose j := by
  rcases lt_or_ge x 0 with hx | hx
  · let n := (-x + j - 1).toNat
    refine ⟨n, by omega, by omega, ?_⟩
    rw [show x = - -x by simp, Ring.choose_neg, show -x + j - 1 = n by omega,
      Ring.choose_natCast, Units.smul_def, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs,
      one_mul, Int.natAbs_natCast]
  · let n := x.toNat
    refine ⟨n, by omega, by omega, ?_⟩
    rw [show x = n by omega, Ring.choose_natCast, Int.natAbs_natCast]

lemma choose_dvd_denom {x : ℤ} {r : ℕ} (hx : x < 0 ∨ (m : ℤ) ≤ x)
    (h : x.natAbs + m ≤ r) :
    Ring.choose x m ∣ denom r := by
  obtain ⟨n, hn, hmn, hc⟩ := natAbs_choose x m
  rw [← Int.natAbs_dvd_natAbs, hc, denom, Int.natAbs_natCast]
  exact (choose_dvd_lcmUpto (hmn hx)).trans (Finset.lcm_mono
    (Finset.Icc_subset_Icc_right (hn.trans h)))

open Real

lemma choose_exp_aux (n j : ℕ) (s : ℝ) :
    (n.choose j : ℝ) ≤ exp (n * exp (-s) + j*s) := by
  by_cases hj : j ≤ n
  · rw [exp_add, ← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg, ← mul_neg,
      exp_nat_mul, exp_nat_mul, mul_comm]
    calc
      _ ≤ (exp (-s) + 1)^n := by
        rw [add_pow]
        simp only [one_pow, mul_one]
        exact Finset.single_le_sum (f := fun i => exp (-s)^i * n.choose i)
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp [exp_nonneg]

variable {s : ℝ}

lemma abs_bin_le (hs : 0 ≤ s) {x : ℤ} (hx : |(x : ℝ)| ≤ m * exp s)
    {j : ℕ} (hj : j ≤ m) :
    |((Ring.choose x j : ℤ) : ℝ)| ≤ exp (m*(2+s)) := by
  obtain ⟨n, hn, -, hc⟩ := natAbs_choose x j
  have hn' : (n : ℝ) ≤ 2*m * exp s := calc
    _ ≤ (x.natAbs : ℝ) + j := by exact_mod_cast hn
    _ ≤ m * exp s + m * exp s := by
      simp only [Nat.cast_natAbs, Int.cast_abs]
      gcongr
      exact le_trans (by exact_mod_cast hj : (j : ℝ) ≤ m)
        (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr hs))
    _ = _ := by ring
  rw [← Int.cast_abs, ← Nat.cast_natAbs, hc]
  apply (choose_exp_aux n j s).trans
  rw [exp_le_exp, mul_add, mul_comm (m : ℝ) 2]
  apply add_le_add
  · rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact hn'
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs

lemma abs_binM_le (hs : 0 ≤ s) {ι : Type*} (z : ι → ℤ) (i : ι)
    (hx : |(z i : ℝ)| ≤ m * exp s) (j : Fin m) :
    |(binM m z i j : ℝ)| ≤ exp (m*(2+s)) :=
  abs_bin_le hs hx j.isLt.le

lemma abs_diffM_le (i j : Fin m) :
    |(diffM m i j : ℝ)| ≤ exp m := by
  simp only [diffM_apply, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast]
  calc
    _ ≤ (2:ℝ)^i.val := by exact_mod_cast Nat.choose_le_two_pow _ _
    _ ≤ exp 1 ^ m := by
      apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) i.isLt.le).trans
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp 1]) _
    _ = _ := by rw [← exp_nat_mul, mul_one]

lemma abs_cardPoly_le (hs : 0 ≤ s) {x : ℤ} (hx : |(x : ℝ)| ≤ m * exp s)
    (j : Fin m) : |(cardPoly j x : ℝ)| ≤ exp (m*(4+s)) := by
  simp only [cardPoly, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, exp (m*(2+s)) * exp m := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (abs_bin_le hs hx i.isLt.le) (abs_diffM_le ..) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp m * (exp (m*(2+s)) * exp m) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp m]) (by positivity)
    _ = _ := by rw [← exp_add, ← exp_add]; ring_nf

lemma abs_interpM_le (hs : 0 ≤ s) {ι : Type*} (z : ι → ℤ) (i : ι)
    (hx : |(z i : ℝ)| ≤ m * exp s) (j : Fin m) :
    |(interpM m z i j : ℝ)| ≤ exp (m*(4+s)) :=
  abs_cardPoly_le hs hx j

end Conjectures.Bsd.RcSqVfMega.Pas
end

section
namespace Conjectures.Bsd.RcSqVfMega.Pas
open Matrix

variable {m : ℕ}

lemma val_fstRow (i : Fin m) : (fstRow i).val = i.val := by
  show i.val + m*0 = _
  simp

lemma val_sndRow (i : Fin m) : (sndRow i).val = m + i.val := by
  show i.val + m*1 = _
  simp [add_comm]

lemma twinCases {P : Fin (2*m) → Prop} (h₁ : ∀ i, P (fstRow i))
    (h₂ : ∀ i, P (sndRow i)) (j : Fin (2*m)) : P j := by
  obtain ⟨⟨b, i⟩, rfl⟩ := (twinEquiv m).surjective j
  cases b
  · exact h₁ i
  · exact h₂ i

lemma sum_twin {A : Type*} [AddCommMonoid A] (f : Fin (2*m) → A) :
    ∑ i, f i = ∑ i, f (fstRow i) + ∑ i, f (sndRow i) := by
  rw [← (twinEquiv m).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

lemma twinOrder_first (b : Bool) (rev : Bool → Bool) (i : Fin m) :
    twinOrder b rev (fstRow i) = (b, orient (rev b) i) := by
  rw [fstRow, twinOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases b <;> rfl

lemma twinOrder_second (b : Bool) (rev : Bool → Bool) (i : Fin m) :
    twinOrder b rev (sndRow i) = ((!b), orient (rev (!b)) i) := by
  rw [sndRow, twinOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases b <;> rfl

lemma graphM_false (x : ℤ) (i j : Fin m) :
    graphM m x (false, i) j = if i = j then 1 else 0 := by
  simp [graphM, interpM_apply, twinNode, cardPoly_nat]

lemma graphM_true (x : ℤ) (i j : Fin m) :
    graphM m x (true, i) j = shiftM m x i j := rfl

theorem graphM_factor (m : ℕ) (t : Bool → ℤ) :
    ∃ Q : Matrix (Fin (2*m)) (Fin m) ℤ,
      binM (2*m) (twinNode t) * Q = graphM m (t true - t false) ∧
      (∀ i j, m ≤ i.val → Q i j = 0) := by
  let f (j : Fin m) (x : ℤ) := cardPoly j (x + -t false)
  have hf (j) : IsMahler m (f j) := (isMahler_cardPoly j).shift _
  refine ⟨of (fun i j => mcoeff (f j) i), ?_, fun i j h => (hf j).coeff_eq_zero h⟩
  ext ⟨b, i⟩ j
  have he : graphM m (t true - t false) (b,i) j = f j (twinNode t (b,i)) := by
    cases b <;> simp [graphM, interpM_apply, f, twinNode, sub_eq_add_neg, add_assoc]
  rw [he]
  simpa only [zsmul_eq_mul, Int.cast_id, Matrix.mul_apply, binM_apply, of_apply] using
    (((hf j).mono (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)).newton (twinNode t (b,i))).symm

end Conjectures.Bsd.RcSqVfMega.Pas
end

section
namespace Conjectures.Bsd.RcSqVfMega.Pas
open Matrix

variable {m : ℕ}

lemma reverse_scaled_inverse {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {d : ℤ} (hd : d ≠ 0)
    {A : Matrix ι κ ℤ} {B : Matrix κ ι ℤ} (h : A * B = d • 1) :
    B * A = d • 1 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hb : (d : ℚ)⁻¹ • icast ℚ B * icast ℚ A = 1 := by
    apply (Matrix.mul_eq_one_comm_of_equiv e).mp
    rw [Matrix.mul_smul, ← icast_mul, h, icast_zsmul, icast_one,
      ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hdq]
  rw [Matrix.smul_mul, ← icast_mul, inv_smul_eq_iff₀ hdq, Int.cast_smul_eq_zsmul] at hb
  rw [← icast_one, ← icast_zsmul] at hb
  ext i j
  exact (Int.cast_injective (α := ℚ)) (congrFun (congrFun hb i) j)

lemma twinJoin_first {α : Type*} (a b : Fin m → α) (i : Fin m) :
    twinJoin a b (fstRow i) = a i := by simp [twinJoin, fstRow]

lemma twinJoin_second {α : Type*} (a b : Fin m → α) (i : Fin m) :
    twinJoin a b (sndRow i) = b i := by simp [twinJoin, sndRow]

private lemma pas_surj (u : Fin m → ℤ) :
    ∃ v : Fin m → ℤ, ∀ i, ∑ j, pasM m i j * v j = u i := by
  refine ⟨diffM m *ᵥ u, fun i => ?_⟩
  show (pasM m *ᵥ diffM m *ᵥ u) i = _
  rw [mulVec_mulVec, pasM_mul_diffM, one_mulVec]

private lemma block_inv {ι : Type*} [DecidableEq ι]
    (e : Fin (2*m) ≃ ι) (N : Matrix ι (Fin (2*m)) ℤ)
    {d : ℤ} (g : Fin m → ℤ) (hg : ∀ i, g i ∣ d)
    (h11 : ∀ i j, N (e (fstRow i)) (fstRow j) = pasM m i j)
    (h12 : ∀ i j, N (e (fstRow i)) (sndRow j) = 0)
    (h22 : ∀ i j, N (e (sndRow i)) (sndRow j) = g i * pasM m i j) :
    ∃ B : Matrix (Fin (2*m)) ι ℤ, N * B = d • 1 := by
  choose c hc using hg
  have H (u : ι → ℤ) : ∃ v : Fin (2*m) → ℤ, ∀ i, ∑ j, N i j * v j = u i * d := by
    obtain ⟨a, ha⟩ := pas_surj (fun i => u (e (fstRow i)))
    let loss (i) := ∑ j, N (e (sndRow i)) (fstRow j) * a j
    obtain ⟨b, hb⟩ := pas_surj (fun i => c i * (u (e (sndRow i)) - loss i))
    refine ⟨twinJoin (fun j => a j * d) b, fun i => ?_⟩
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [sum_twin]
    simp only [twinJoin_first, twinJoin_second, ← mul_assoc, ← Finset.sum_mul]
    induction k using twinCases with
    | h₁ i => simp [h11, h12, ha]
    | h₂ i =>
      simp_rw [h22, mul_assoc (g i), ← Finset.mul_sum, hb, ← mul_assoc, ← hc]
      show loss i * d + d * (u (e (sndRow i)) - loss i) = _
      ring
  choose b hb using fun j : ι => H (fun i => (1 : Matrix ι ι ℤ) i j)
  refine ⟨of (fun i j => b j i), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm d]
  exact hb j i

private lemma block_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℤ) (e : Fin (2*m) ≃ ι) {d : ℤ} (hd : d ≠ 0)
    (g : Fin m → ℤ) (hg : ∀ i, g i ∣ d)
    (f : Fin (2*m) → ℤ → ℤ) (hf : ∀ j, IsMahler (j.val + 1) (f j))
    (h11 : ∀ i j, f (fstRow j) (z (e (fstRow i))) = pasM m i j)
    (h12 : ∀ i j, f (sndRow j) (z (e (fstRow i))) = 0)
    (h22 : ∀ i j, f (sndRow j) (z (e (sndRow i))) = g i * pasM m i j) :
    Nonempty (NewtonData (binM (2*m) z) e d) := by
  let U : Matrix (Fin (2*m)) (Fin (2*m)) ℤ := of (fun i j => mcoeff (f j) i)
  let N := of (fun i j => f j (z i))
  obtain ⟨B, hB⟩ := block_inv e N g hg h11 h12 h22
  refine ⟨⟨U, N, B, fun i j h => (hf j).coeff_eq_zero h, ?_, ?_, hB,
    reverse_scaled_inverse e.symm hd hB⟩⟩
  · intro i j hij
    change f j (z (e i)) = 0
    induction i using twinCases <;> induction j using twinCases <;>
      simp only [Fin.lt_def, val_fstRow, val_sndRow] at hij
    · rw [h11, pasM_apply, Nat.choose_eq_zero_of_lt hij, Nat.cast_zero]
    · rw [h12]
    · omega
    · rw [h22, pasM_apply, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · ext i j
    simpa only [N, U, Matrix.mul_apply, binM_apply, of_apply, smul_eq_mul] using
      (((hf j).mono j.isLt).newton (z i)).symm

private def pos (m : ℕ) (t : ℤ) (r : Bool) (x : ℤ) : ℤ :=
  if r then m - 1 + t - x else x - t

private lemma pos_index (t : ℤ) (r : Bool) (i : Fin m) :
    pos m t r ((orient r i : ℤ) + t) = i := by
  cases r
  · simp [pos, orient]
  · change (m : ℤ) - 1 + t - (i.rev + t) = _
    have := Fin.val_rev i
    omega

private lemma pos_mahler (m j : ℕ) (t : ℤ) (r : Bool) :
    IsMahler (j+1) (fun x => Ring.choose (pos m t r x) j) := by
  cases r
  · exact (isMahler_choose j).shift (-t)
  · refine ((isMahler_choose j).affine (-1) (m-1+t)).congr (fun x => ?_)
    congr 1
    simp [pos]; omega

private lemma g_dvd {t u : ℤ} {k : ℕ} (h : m ≤ (t-u).natAbs)
    (hk : (t-u).natAbs + 2*m ≤ k) (r : Bool) (i : Fin m) :
    Ring.choose (pos m t r (i+u)) m ∣ denom k := by
  cases r <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] <;>
    apply choose_dvd_denom <;> omega

theorem twin_newton (t : Bool → ℤ) (h : m ≤ (t true - t false).natAbs)
    {k : ℕ} (hk : (t true - t false).natAbs + 2*m ≤ k)
    (b : Bool) (rev : Bool → Bool) :
    Nonempty (NewtonData (binM (2*m) (twinNode t)) (twinOrder b rev) (denom k)) := by
  let p (b) := pos m (t b) (rev b)
  let G (x) := Ring.choose (p b x) m
  let g (i : Fin m) := G (orient (rev (!b)) i + t (!b))
  let f : Fin (2*m) → ℤ → ℤ := twinJoin (fun j x => Ring.choose (p b x) j)
    (fun j x => G x * Ring.choose (p (!b) x) j)
  have he : (t b - t (!b)).natAbs = (t true - t false).natAbs := by
    cases b <;> simp
    omega
  refine block_data _ _ (denom_pos k).ne' g (fun i =>
    g_dvd (t := t b) (u := t (!b)) (he.symm ▸ h) (by rw [he]; exact hk) _ _) f ?_ ?_ ?_ ?_
  · intro j
    induction j using twinCases with
    | h₁ j => rw [val_fstRow]; unfold f; rw [twinJoin_first]; exact pos_mahler ..
    | h₂ j =>
      rw [val_sndRow]
      unfold f; rw [twinJoin_second]
      exact ((pos_mahler m m (t b) (rev b)).mul
        (pos_mahler m j (t (!b)) (rev (!b)))).mono (by omega)
  · simp only [f, twinJoin_first, twinOrder_first, twinNode, p, pos_index, pasM_apply,
      Ring.choose_natCast, implies_true]
  · intro i j
    simp only [f, twinJoin_second, twinOrder_first, twinNode, G, p, pos_index,
      Ring.choose_natCast, Nat.choose_eq_zero_of_lt i.isLt, Nat.cast_zero, zero_mul]
  · simp only [f, twinJoin_second, twinOrder_second, twinNode, p, pos_index, g, pasM_apply,
      Ring.choose_natCast, implies_true]

theorem twin_inverse (t : Bool → ℤ) (h : m ≤ (t true - t false).natAbs)
    {k : ℕ} (hk : (t true - t false).natAbs + 2*m ≤ k) :
    ∃ B : Matrix (Fin (2*m)) (Twin m) ℤ,
      binM (2*m) (twinNode (m := m) t) * B = denom k • 1 ∧
      B * binM (2*m) (twinNode (m := m) t) = denom k • 1 := by
  obtain ⟨D⟩ := twin_newton t h hk false (fun _ => false)
  have hB : binM (2*m) (twinNode (m := m) t) * (D.U * D.B) = denom k • 1 := by
    rw [← Matrix.mul_assoc, D.factor, D.right]
  exact ⟨_, hB, reverse_scaled_inverse (twinEquiv m) (denom_pos k).ne' hB⟩

end Conjectures.Bsd.RcSqVfMega.Pas
end

theorem Conjectures.Bsd.ClosureRcPasMahlerNewton : (Conjectures.Bsd.RcSqVfMega.Targets.PasMahlerNewtonTheory) := by
  unfold Conjectures.Bsd.RcSqVfMega.Targets.PasMahlerNewtonTheory
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ m f hf x
    exact hf.newton x
  · intro p e A _ f hp h ht
    exact Conjectures.Bsd.RcSqVfMega.Pas.isMahler_periodic hp h ht
  · intro m t
    exact Conjectures.Bsd.RcSqVfMega.Pas.graphM_factor m t
  · intro m k t h hk b rev
    exact Conjectures.Bsd.RcSqVfMega.Pas.twin_newton t h hk b rev
  · intro m k t h hk
    exact Conjectures.Bsd.RcSqVfMega.Pas.twin_inverse t h hk
  · intro m s hs ι z i hz j
    exact Conjectures.Bsd.RcSqVfMega.Pas.abs_interpM_le hs z i hz j
