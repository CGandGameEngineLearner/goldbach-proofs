import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.QuotientAction

/-!
# Exact cancellation at multiple roots

At a double zero every mixed minor vanishes. On a finite invariant set of
nonzero double roots the sum of first jets gives a left null vector for
the alternating determinant, even if some of the multiplicities exceed two.
-/

noncomputable section
open scoped Classical BigOperators
open Matrix Finset Polynomial

namespace RootTransfer

variable {K : Type} [Field K] {n m : ℕ}

def doubleAt (g : K[X]) (a : K) : Prop := g.eval a = 0 ∧ g.derivative.eval a = 0

theorem doubleAt.mono {g P : K[X]} {a : K} (hg : doubleAt g a) (hP : g ∣ P) :
    doubleAt P a := by
  obtain ⟨w,rfl⟩ := hP
  simp [doubleAt,derivative_mul,hg.1,hg.2]

theorem doubleAt.sq {g : K[X]} {a : K} (h : g.eval a = 0) :
    doubleAt (g^2) a := by
  simp [doubleAt,pow_two,derivative_mul,h]

theorem doubleAt.rem {g : K[X]} {a : K} (hg : doubleAt g a) (P : K[X]) :
    (P %ₘ g).eval a = P.eval a ∧ (P %ₘ g).derivative.eval a = P.derivative.eval a := by
  simpa [doubleAt,sub_eq_zero] using hg.mono (dvd_modByMonic_sub P g)

theorem step_zero {g : K[X]} (h0 : doubleAt g 0) (hn : 2 ≤ n) (hm : 3 ≤ m) (k : ℕ) :
    step n k g m = 0 := by
  have hcoeff (P : K[X]) : (P %ₘ g).coeff 1 = P.derivative.eval 0 := by
    rw [← (h0.rem P).2,← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  let i : Fin n := ⟨1, by omega⟩
  have hu (j : Fin n) : powerMap n g m i j = 0 := by
    change (1 * (X^m)^j.val %ₘ g).coeff 1 = 0
    rw [hcoeff,one_mul,derivative_pow,derivative_X_pow]
    simp [zero_pow (show m-1 ≠ 0 by omega)]
  have hd (j : Fin n) : diffMap n g m i j = 0 := by
    change ((dPower m * (X^1)^j.val) %ₘ g).coeff 1 = 0
    rw [hcoeff,dPower,derivative_mul,derivative_mul,derivative_X_pow]
    simp [zero_pow (show m-1 ≠ 0 by omega),zero_pow (show m-1-1 ≠ 0 by omega)]
  ext s t
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp [swapColumns,hu,hd]

def jet (m : ℕ) (a : K) (h : K[X]) : K :=
  h.derivative.eval a / ((m:K) * a^(m-1)) - h.eval a / a^m

theorem jet_rem {g : K[X]} {a : K} (hg : doubleAt g a) (h : K[X]) :
    jet m a (h %ₘ g) = jet m a h := by
  rw [jet,jet,(hg.rem h).1,(hg.rem h).2]

variable [CharZero K]

theorem jet_shift (hm : 3 ≤ m) {a : K} (ha : a ≠ 0) (h : K[X]) :
    jet m a (h.comp (X^m) - dPower m * h) =
      (h.derivative.eval (a^m) - h.eval (a^m) / a^m) -
      (h.derivative.eval a - h.eval a / a) := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+2 := ⟨m-2,by omega⟩
  have hr : (r:K)+2 ≠ 0 := by exact_mod_cast show r+2 ≠ 0 by omega
  simp only [jet,dPower,map_sub,derivative_comp,derivative_X_pow,derivative_mul,derivative_C,
    zero_mul,zero_add,eval_sub,eval_add,eval_mul,eval_comp,eval_C,eval_pow,eval_X,
    Nat.add_sub_cancel,show r+2-1=r+1 by omega,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]
  simp only [pow_succ]
  field_simp
  ring

theorem jets_vanish {g : K[X]} (hm : 3 ≤ m) {S : Finset K}
    (hS : ∀ a ∈ S, a ≠ 0 ∧ doubleAt g a) (hfix : S.image (· ^ m) = S) (h : K[X]) :
    (∑ a ∈ S, jet m a ((h.comp (X^m) - dPower m * h) %ₘ g)) = 0 := by
  let f (a : K) := h.derivative.eval a - h.eval a / a
  have hi : Set.InjOn (fun a : K => a ^ m) S :=
    Finset.card_image_iff.mp (congrArg Finset.card hfix)
  calc
    _ = ∑ a ∈ S, (f (a ^ m) - f a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [jet_rem (hS a ha).2,jet_shift hm (hS a ha).1]
    _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.sum_image hi,hfix,sub_self]

theorem jets_nonzero (hm : 3 ≤ m) {S : Finset K} {a : K} (ha : a ∈ S) (ha0 : a ≠ 0) :
    ∃ h : K[X], (∑ b ∈ S, jet m b h) ≠ 0 := by
  let R : K[X] := ∏ b ∈ S.erase a, (X - C b)
  have hr : R.eval a ≠ 0 := by
    unfold R
    rw [eval_prod,Finset.prod_ne_zero_iff]
    intro b hb
    simp [sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm]
  have hm0 : (m:K) ≠ 0 := by exact_mod_cast show m ≠ 0 by omega
  refine ⟨(X-C a)*R^2,?_⟩
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [jet,derivative_mul,hr,ha0,hm0]
  · intro b hb hba
    have hrb : R.eval b = 0 := by
      unfold R
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba,hb⟩) (by simp)
    have hd := (doubleAt.sq hrb).mono (dvd_mul_left (R^2) (X-C a))
    rw [jet,hd.1,hd.2,zero_div,zero_div,sub_zero]

theorem det_sub_zero {g : K[X]} (hg : g.IsMonicOfDegree n) (hm : 3 ≤ m)
    {S : Finset K} (hne : S.Nonempty)
    (hS : ∀ a ∈ S, a ≠ 0 ∧ doubleAt g a) (hfix : S.image (· ^ m) = S) :
    (powerMap n g m - diffMap n g m).det = 0 := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨h,hh⟩ := jets_nonzero hm ha (hS a ha).1
  let M := powerMap n g m - diffMap n g m
  by_contra hne
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
  let x := M⁻¹ *ᵥ vecOf n (h %ₘ g)
  have he : M *ᵥ x = vecOf n (h %ₘ g) := by
    unfold x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu,Matrix.one_mulVec]
  replace he := congrArg vecPoly he
  unfold M at he
  rw [Matrix.sub_mulVec,vecPoly_sub,powerMap_apply hg,diffMap_apply hg,← sub_modByMonic,
    rem_low hg] at he
  apply hh
  calc
    _ = ∑ b ∈ S, jet m b (h %ₘ g) :=
      Finset.sum_congr rfl fun b hb => (jet_rem (hS b hb).2 h).symm
    _ = 0 := by rw [← he]; exact jets_vanish hm hS hfix _

end RootTransfer
