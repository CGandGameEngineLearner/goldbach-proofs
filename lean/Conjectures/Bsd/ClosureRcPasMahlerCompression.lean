import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega.Pas

open Matrix fwdDiff Function

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {m n : ℕ} {f g₂ : ℤ → A}

lemma isMahler_zero_iff : IsMahler 0 f ↔ f = 0 := Iff.rfl

lemma isMahler_succ_iff : IsMahler (m+1) f ↔ IsMahler m (fwdDiff (1:ℤ) f) := by
  rw [IsMahler, IsMahler, iterate_succ_apply]

lemma diff_zero : fwdDiff (1:ℤ) (0 : ℤ → A) = 0 :=
  fwdDiff_const 1 0

lemma diff_iter_map {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (p : F) (m : ℕ) (f : ℤ → A) (x : ℤ) :
    (fwdDiff (1:ℤ))^[m] (fun z => p (f z)) x = p ((fwdDiff (1:ℤ))^[m] f x) := by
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

lemma congr (hf : IsMahler m f) (h : ∀ x, f x = g₂ x) : IsMahler m g₂ := funext h ▸ hf

lemma add (hf : IsMahler m f) (hg : IsMahler m g₂) : IsMahler m (fun x => f x + g₂ x) := by
  show (fwdDiff (1:ℤ))^[m] (f + g₂) = 0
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

lemma sub (hf : IsMahler m f) (hg : IsMahler m g₂) : IsMahler m (fun x => f x - g₂ x) := by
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

lemma diff (hf : IsMahler (m+1) f) : IsMahler m (fwdDiff (1:ℤ) f) := hf

lemma eq_const_of_diff_zero (h : fwdDiff (1:ℤ) f = 0) (x : ℤ) : f x = f 0 := by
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

lemma ext (hf : IsMahler m f) (hg : IsMahler m g₂)
    (h : ∀ i : Fin m, f i = g₂ i) : f = g₂ :=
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
    fwdDiff (1:ℤ) (fun x : ℤ => Ring.choose x (j+1)) = fun x => Ring.choose x j := by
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

variable {ι κ : Type*} {m : ℕ}

lemma binM_apply (z : ι → ℤ) (i : ι) (j : Fin m) :
    binM m z i j = Ring.choose (z i) j := rfl

lemma diffM_apply (i j : Fin m) : diffM m i j = (-1)^(i.val-j.val) * i.val.choose j := rfl

lemma interpM_apply (z : ι → ℤ) (i : ι) (j : Fin m) :
    interpM m z i j = cardPoly j (z i) := rfl

lemma shiftM_apply (t : ℤ) (i j : Fin m) :
    shiftM m t i j = cardPoly j (i+t) := rfl

section icast
variable (R : Type*) [Ring R] (P Q : Matrix ι κ ℤ) {α : Type*}

lemma icast_apply (i : ι) (j : κ) : icast R P i j = (P i j : R) := rfl

lemma icast_mul [Fintype κ] (B : Matrix κ α ℤ) :
    icast R (P * B) = icast R P * icast R B := Matrix.map_mul (f := Int.castRingHom R)

lemma icast_one [DecidableEq ι] : icast R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [icast_apply, Matrix.one_apply]

lemma icast_zsmul (d : ℤ) : icast R (d • P) = d • icast R P := by
  ext i j; simp [icast_apply, Matrix.smul_apply, zsmul_eq_mul]

lemma icast_int : icast ℤ P = P := by
  ext i j; simp [icast_apply]

end icast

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

section
variable {R : Type*} [Ring R] {f : ℤ → R}

lemma IsMahler.interp_mul (hf : IsMahler m f) (x : ℤ) :
    ∑ j : Fin m, (cardPoly j x : R) * f j = f x := by
  simpa only [zsmul_eq_mul] using hf.interp x

lemma IsMahler.interp_int {f : ℤ → ℤ} (hf : IsMahler m f) (x : ℤ) :
    ∑ j : Fin m, cardPoly j x * f j = f x := by
  simpa using hf.interp_mul x

end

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
  exact (Chebyshev.choose_dvd_lcmUpto (hmn hx)).trans (Nat.lcmUpto_dvd_lcmUpto (hn.trans h))

namespace Compression

variable {R : Type*} [Ring R] {m : ℕ}

lemma low_snd (i j : Fin m) : low m (sndRow i) j = if i = j then 1 else 0 := by
  rw [low, interpM_apply, val_sndRow, Nat.cast_add, add_sub_cancel_left, cardPoly_nat]

lemma g_snd (i : Fin m) : g m (sndRow i) = 0 := by
  rw [g, val_sndRow, Nat.cast_add, add_sub_cancel_left, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt i.isLt, Nat.cast_zero]

lemma g_dvd (i : Fin m) : g m i ∣ denom (2*m) :=
  choose_dvd_denom (.inl (by omega)) (by omega)

lemma high_fst (i j : Fin m) :
    high m (fstRow i) j = if i = j then g m j else 0 := by
  simp [high, fstRow]

lemma high_snd (i j : Fin m) : high m (sndRow i) j = 0 := by
  simp [high, sndRow, fstRow]

lemma span (m : ℕ) :
    ∃ S T : Matrix (Fin m) (Fin (2*m)) ℤ,
      low m * S + high m * T = denom (2*m) • 1 := by
  let S : Matrix (Fin m) (Fin (2*m)) ℤ :=
    of (fun i j => (1 : Matrix (Fin (2*m)) _ ℤ) (sndRow i) j)
  let A := 1 - low m * S
  have ha (i j) : A (sndRow i) j = 0 := by
    simp [A, Matrix.mul_apply, low_snd, S]
  choose q hq using fun i : Fin m => g_dvd i
  let T := of fun i j => q i * A (fstRow i) j
  have ht : high m * T = denom (2*m) • A := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    induction i using twinCases with
    | h₁ i => simp [high_fst, T, ← mul_assoc, ← hq]
    | h₂ i => simp [high_snd, ha]
  refine ⟨denom (2*m) • S, T, ?_⟩
  rw [ht, Matrix.mul_smul, ← smul_add]
  simp [A]

variable {L M : ℤ → R}

lemma defect_low (hL : IsMahler (m+1) L) (hinv : ∀ x, M x * L x = 1) (t : ℤ) :
    twistDefect (2*m) L M t * icast R (low m) = 0 := by
  rw [twistDefect, Matrix.sub_mul, sub_eq_zero, Matrix.mul_assoc, Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp only [diagonal_mul, icast_apply, shiftM_apply]
  let f (x : ℤ) : R := cardPoly j (x - (m : ℤ))
  have hf : IsMahler m f := ((isMahler_cardPoly j).shift (-(m:ℤ))).cast R
  have hLf : IsMahler (2*m) (fun x => L x * f x) := (hL.mul hf).mono (by omega)
  change M (i+t) * (∑ k : Fin (2*m), (cardPoly k (i+t) : R) * (L k * f k))
    = ∑ k : Fin (2*m), (cardPoly k (i+t) : R) * f k
  rw [hLf.interp_mul, (hf.mono (show m ≤ 2*m by omega)).interp_mul,
    ← mul_assoc, hinv, one_mul]

lemma card_weight (j : Fin m) (y : ℤ) :
    cardPoly (fstRow j) y * g m j = g m y * cardPoly j y := by
  have hg : IsMahler (m+1) (g m) := (isMahler_choose m).shift (-(m:ℤ))
  have h : IsMahler (2*m) (fun x => g m x * cardPoly j x) :=
    (hg.mul (isMahler_cardPoly j)).mono (by omega)
  rw [← h.interp_int y, sum_twin]
  simp [val_fstRow, cardPoly_nat, g_snd]

lemma defect_apply (t : ℤ) (i j : Fin m) :
    twistDefect m L M t i j = defectCol L M j (i+t) := by
  rw [twistDefect, Matrix.sub_apply, mul_diagonal, diagonal_mul, icast_apply, shiftM_apply,
    defectCol, mul_sub, mul_one, ← (Int.cast_commute _ (M (i+t))).eq, mul_assoc]

lemma defectCol_interp (hM : IsMahler (m+1) M) (hinv : ∀ x, M x * L x = 1)
    (j : Fin m) (y : ℤ) :
    defectCol L M j y =
      ∑ k : Fin m, (cardPoly (sndRow k) y : R) * twistDefect m L M m k j := by
  have h : IsMahler (m+1) (fun x => M x * L j - 1) :=
    (hM.post (· * L j) (fun _ _ => add_mul ..)).sub ((IsMahler.const 1).mono (by omega))
  have hc : IsMahler (2*m) (defectCol L M j) :=
    (((isMahler_cardPoly j).cast R).mul h).mono (by omega)
  have hz (k : Fin m) : defectCol L M j (fstRow k) = 0 := by
    rw [defectCol, val_fstRow, cardPoly_nat]
    split
    · subst k; rw [hinv, sub_self, mul_zero]
    · simp
  rw [← hc.interp_mul y, sum_twin]
  simp [hz, defect_apply, val_sndRow, add_comm]

lemma defectCol_high (j : Fin m) (y : ℤ) :
    defectCol L M (fstRow j) y * (g m j : R) =
      (g m y : R) * defectCol L M j y := by
  rw [← (Int.cast_commute (g m j) _).eq, defectCol, defectCol, val_fstRow,
    ← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul,
    mul_comm (g m (j : ℤ)), card_weight]

lemma defect_high (hM : IsMahler (m+1) M) (hinv : ∀ x, M x * L x = 1) (t : ℤ) :
    twistDefect (2*m) L M t * icast R (high m) =
      icast R (scatter m t) * twistDefect m L M m := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [icast_apply, high, of_apply, apply_ite ((↑) : ℤ → R), Int.cast_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [defect_apply, defectCol_high, defectCol_interp hM hinv]
  simp [Finset.mul_sum, scatter, mul_assoc]

end Compression

open Compression

theorem twistDefect_compression (m : ℕ) :
    ∃ B : Matrix (Fin m) (Fin (2*m)) ℤ,
    ∀ t : ℤ, ∃ A : Matrix (Fin (2*m)) (Fin m) ℤ,
    ∀ {R : Type} [Ring R] {L M : ℤ → R},
      IsMahler (m+1) L → IsMahler (m+1) M → (∀ x, M x * L x = 1) →
        denom (2*m) • twistDefect (2*m) L M t =
          icast R A * twistDefect m L M m * icast R B := by
  obtain ⟨S, B, h⟩ := span m
  refine ⟨B, fun t => ⟨scatter m t, ?_⟩⟩
  intro R _ L M hL hM hinv
  have cast_add (P Q : Matrix (Fin (2*m)) (Fin (2*m)) ℤ) :
      icast R (P + Q) = icast R P + icast R Q := by
    ext; simp [icast_apply]
  rw [← Matrix.mul_one (twistDefect (2*m) L M t), ← Matrix.mul_smul,
    ← icast_one R, ← icast_zsmul, ← h, cast_add, icast_mul, icast_mul,
    Matrix.mul_add, ← Matrix.mul_assoc, defect_low hL hinv, Matrix.zero_mul, zero_add,
    ← Matrix.mul_assoc, defect_high hM hinv]

end Conjectures.Bsd.RcSqVfMega.Pas

theorem Conjectures.Bsd.ClosureRcPasMahlerCompression : (Conjectures.Bsd.RcSqVfMega.Targets.PasMahlerCompressionTheory) := by
  exact ⟨fun m => Conjectures.Bsd.RcSqVfMega.Pas.Compression.span m,
    fun m => Conjectures.Bsd.RcSqVfMega.Pas.twistDefect_compression m⟩
