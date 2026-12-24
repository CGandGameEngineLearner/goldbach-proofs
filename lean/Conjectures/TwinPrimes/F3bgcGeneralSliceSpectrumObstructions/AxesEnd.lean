import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Hayes
-- SPDX-License-Identifier: Apache-2.0
section
/-
SPDX-License-Identifier: Apache-2.0
Quadratic characters on the zero axis.  We only need a row count for
the principal characters in the column Gram matrix.
-/

open Polynomial Finset EEJ FlatThree
open scoped Classical
noncomputable section
namespace GenThree

variable {a b x y z p s v t d : R} {m k : ℕ}

theorem crt (h : IsCoprime a b) (x y : R) :
    ∃ u : R, a ∣ u-x ∧ b ∣ u-y := by
  obtain ⟨c,e,hce⟩ := h
  refine ⟨x+a*(c*(y-x)),⟨c*(y-x),by ring⟩,⟨e*(x-y),?_⟩⟩
  linear_combination (y-x)*hce

theorem cop_shift (h : IsCoprime x a) (hd : a ∣ y-x) : IsCoprime y a := by
  obtain ⟨c,hc⟩ := hd
  rw [show y = x+a*c by rw [← hc,add_sub_cancel]]
  exact h.add_mul_left_left _

theorem nonresidue (hp : p.Monic) (hi : Irreducible p) :
    ∃ x : R, IsCoprime x p ∧ Jc x p = -1 := by
  let : Fact (Irreducible p) := ⟨hi⟩
  let : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ (FullMoment.vecAdjoin p hp)
  let : CharP (AdjoinRoot p) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot p)).injective 3
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one
    (show ringChar (AdjoinRoot p) ≠ 2 by rw [ringChar.eq _ 3]; decide)
  obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective a
  refine ⟨x,(hi.coprime_iff_not_dvd.mpr ?_).symm,?_⟩
  · intro hd
    rw [AdjoinRoot.mk_eq_zero.mpr hd,quadraticChar_zero] at ha
    norm_num at ha
  · rwa [← jc_eq x p hp.ne_zero,FullMoment.jacobi_prime _ _ hp]

theorem avoid_extra (hp : p.Monic) (hi : Irreducible p) (ha : a ≠ 0)
    (hb : IsCoprime p b) :
    ∃ x : R, IsCoprime x (a^2*(p*b)) ∧ Jc x p = -1 ∧ b ∣ x-1 := by
  obtain ⟨f,hf,hn⟩ := (hi.prime.finiteMultiplicity_iff_ne_zero.mpr ha).exists_eq_pow_mul_and_not_dvd
  obtain ⟨y,hy,hj⟩ := nonresidue hp hi
  obtain ⟨x,hx,hb'⟩ := crt (hb.mul_right (hi.coprime_iff_not_dvd.mpr hn)) y 1
  have xp := cop_shift hy hx
  have xb : IsCoprime x (b*f) := cop_shift (isCoprime_one_left) hb'
  refine ⟨x,?_,(jc_mod hp.ne_zero hx).trans hj,(dvd_mul_right b f).trans hb'⟩
  rw [hf]
  exact (xp.pow_right.mul_right xb.of_mul_right_right).pow_right.mul_right
    (xp.mul_right xb.of_mul_right_left)

def trivialJ (d : R) := ∀ x : R, IsCoprime x d → Jc x d = 1

theorem odd_obstruction (hp : p.Monic) (hi : Irreducible p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : IsCoprime p b) : ¬trivialJ (a^2*(p*b)) := by
  obtain ⟨x,hx,hj,hd⟩ := avoid_extra hp hi ha hc
  intro H
  have h := H x hx
  have hxa : IsCoprime x a := hx.of_isCoprime_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  rw [J_mul_right (pow_ne_zero _ ha) (mul_ne_zero hp.ne_zero hb),
    J_mul_right hp.ne_zero hb, pow_two,J_mul_right ha ha,
    J_sq ha hxa,
    hj,jc_mod hb hd,J_one hb] at h
  norm_num at h

theorem principal_dvd (hv : Squarefree v) (hy : y ≠ 0) (ha : a ≠ 0)
    (ht : trivialJ (a^2*(v*y))) : v ∣ y := by
  let g := GCDMonoid.gcd v y
  have hgy : g ∣ y := gcd_dvd_right _ _
  obtain ⟨q,hq⟩ : g ∣ v := gcd_dvd_left _ _
  by_contra hn
  have hnu : ¬ IsUnit q := by
    intro h
    rw [hq] at hn
    obtain ⟨u,eh⟩ : q ∣ 1 := h.dvd
    exact hn ((show g*q ∣ g from ⟨u,by rw [mul_assoc,← eh,mul_one]⟩).trans hgy)
  obtain ⟨p,hp,hi,hd⟩ := exists_monic_irreducible_factor q hnu
  have hdv := hd.trans (show q ∣ v by rw [hq]; exact dvd_mul_left _ _)
  have hpy : IsCoprime p y := hi.coprime_iff_not_dvd.mpr fun h =>
    hi.not_isUnit ((squarefree_mul_iff.mp (show Squarefree (g*q) from hq ▸ hv)).1
      (dvd_gcd hdv h) hd)
  obtain ⟨b,hb⟩ := hdv
  have hpb := squarefree_mul_iff.mp (show Squarefree (p*b) from hb ▸ hv)
  rw [hb,mul_assoc p] at ht
  exact odd_obstruction hp hi ha (mul_ne_zero hpb.2.2.ne_zero hy)
    (hpb.1.isCoprime.mul_right hpy) ht

def exceptional (m : ℕ) (y : R) :=
  (V m).filter fun z => z ≠ 0 ∧ trivialJ (X^2*(y*z))

theorem exceptional_card (hs : Small m k) (hy : y ∈ V m) (hyn : y ≠ 0) :
    (exceptional m y).card ≤ 3^(m/2+k+2) := by
  let T := divs y ×ˢ (V (m/2+1) ×ˢ V 1)
  let f := fun u : R × R × R => u.2.1 ^ 2 * (u.2.2 * u.1)
  have hsub : exceptional m y ⊆ T.image f := by
    intro z hz
    obtain ⟨hm,hn,ht⟩ := mem_filter.mp hz
    obtain ⟨s,v,hs',hv,he⟩ := square_part hn
    have hd : v ∣ y := principal_dvd hv hyn (mul_ne_zero X_ne_zero hs'.ne_zero)
      (by rwa [show (X*s)^2*(v*y) = X^2*(y*z) by rw [he]; ring])
    have hl := vLt hm hn
    rw [he,natDegree_mul (pow_ne_zero _ hs'.ne_zero) hv.ne_zero,natDegree_pow] at hl
    have hnm : nm v ∣ v := ⟨C v.leadingCoeff,(eq_C_nm hv.ne_zero).trans (mul_comm _ _)⟩
    refine mem_image.mpr ⟨(nm v,s,C v.leadingCoeff),
      mem_product.mpr ⟨(div_mem hyn).mpr ⟨nm_monic hv.ne_zero,hnm.trans hd⟩,
        mem_product.mpr ⟨vIff.mpr (.inr (by dsimp; omega)),vIff.mpr (.inr (by simp))⟩⟩,?_⟩
    change s^2*(C v.leadingCoeff*nm v) = z
    rw [← eq_C_nm hv.ne_zero,← he]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  unfold T
  rw [card_product,card_product,vCard,vCard]
  refine (Nat.mul_le_mul_right _ (hs.div _ hyn (by have := vLe hy;omega))).trans ?_
  rw [← pow_add, ← pow_add]
  exact nPow (by omega)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Pellet on the (0,2)-plane and a direct Gram row estimate.
-/

open Polynomial Finset EEJ FlatThree SliceShift
open scoped Classical ComplexConjugate
noncomputable section
namespace GenThree

variable {m k n : ℕ} {x y z w d : R}

def axis (x w y : R) := x^3 + X*w^3 + X^2*y^3

theorem axis_mem (hx : x ∈ M m) (hw : w ∈ V m) (hy : y ∈ V m) :
    axis x w y ∈ M (3*m) := by
  refine mAdd (mAdd (mMem.mpr ⟨(mMem.mp hx).1.pow 3,?_⟩) ?_) ?_
  · rw [natDegree_pow,(mMem.mp hx).2,mul_comm]
  · rcases vIff.mp hw with rfl | ht
    · simpa using vZero (3*m)
    exact vIff.mpr (.inr (natDegree_mul_le.trans_lt (by rw [natDegree_X,natDegree_pow]; omega)))
  · rcases vIff.mp hy with rfl | ht
    · simpa using vZero (3*m)
    exact vIff.mpr (.inr (natDegree_mul_le.trans_lt (by rw [natDegree_X_pow,natDegree_pow]; omega)))

theorem axis_deriv (x w y : R) :
    derivative (axis x w y) = w^3 - X*y^3 := by
  have h3 : (3:R) = 0 := by simpa using CharP.cast_eq_zero R 3
  rw [axis,derivative_add,derivative_add,deriv_cube,derivative_mul,derivative_X,deriv_cube,
    pow_two,derivative_mul,deriv_cube,derivative_mul,derivative_X]
  linear_combination X*y^3*h3

theorem plain_pellet (hm : x.Monic) :
    mu x = (((-1:ℤ)^x.natDegree * chi (FqtPellet.eps (ZMod 3) x.natDegree) *
      Jc (derivative x) x : ℤ) : ℝ) := by
  rw [mu_int hm,FqtPellet.pellet odd_three _ hm,chi_eq,FqtPellet.discr_res hm,
    chi_mul,Jc,nm_eq_self hm,mul_assoc]

def matrix (x y : R) := mu (axis x 0 y)

theorem zero_col (hm : 0 < m) (hx : x ∈ M m) : matrix x 0 = 0 := by
  have hz : ¬Squarefree (x^3) := by
    intro h
    have hu : IsUnit x := h x ⟨x,by ring⟩
    have he := (mMem.mp hx).1.isUnit_iff.mp hu
    have hh := (mMem.mp hx).2
    rw [he,natDegree_one] at hh
    omega
  simp [matrix,axis,mu_sf,hz]

theorem j_axis (hf : axis x 0 y ∈ M n) (hy : y ≠ 0) :
    Jc (derivative (axis x 0 y)) (axis x 0 y) =
      chi (-1) ^ n * (rho (axis x 0 y) (X*y) * Jc x (X*y)) := by
  have hn := (mMem.mp hf).1.ne_zero
  have hy' := mul_ne_zero (X_ne_zero (R := ZMod 3)) hy
  have hd : derivative (axis x 0 y) = C (-1) * (X*y^3) := by
    rw [axis_deriv]; simp
  have he : Jc (axis x 0 y) (X*y) = Jc x (X*y) := by
    rw [show axis x 0 y = x^3 + (X*y)*(X*y^2) by simp [axis]; ring, J_add_mul hy', Jcube hy']
  rw [hd,J_mul_left hn,J_C hn,(mMem.mp hf).2,J_mul_left hn,Jcube hn,← J_mul_left hn,
    J_recip hy' hn,he]

def col (m : ℕ) (y : R) : ℝ :=
  if y = 0 then 0 else (pelletCoeff (X^(3*m)) (X*y) : ℝ) * ((chi (-1):ℝ)^(3*m))

theorem col_le (m : ℕ) (y : R) : |col m y| ≤ 1 := by
  unfold col
  split
  · simp
  exact prod_small (pellet_le _ _) (by rw [chi_neg_one,Int.cast_neg,Int.cast_one,abs_pow]; simp)

theorem matrix_eq (hm : 0 < m) (hx : x ∈ M m) (hy : y ∈ V m) :
    matrix x y = col m y * (Jc x (X*y) : ℝ) := by
  by_cases hn : y = 0
  · rw [hn,zero_col hm hx]; simp [col]
  have hf := axis_mem hx (vZero m) hy
  have hcoe := pellet_same (same_monic hf (mMem.mpr ⟨monic_X_pow _,natDegree_X_pow _⟩))
    (show sameTop (X*y) (X*y) from ⟨rfl,rfl⟩)
  rw [matrix,plain_pellet (mMem.mp hf).1,j_axis hf hn,col,ite_eq_right hn,← hcoe,pelletCoeff]
  push_cast
  ring

def gram (S : Finset R) (A : R → R → ℝ) (y z : R) : ℝ :=
  ∑ x ∈ S, A x y * A x z

theorem gram_eq (hm : 0 < m) (hy : y ∈ V m) (hz : z ∈ V m) (hny : y ≠ 0) (hnz : z ≠ 0) :
    gram (M m) matrix y z = col m y * col m z *
      ∑ x ∈ M m, (Jc x (X^2*(y*z)) : ℝ) := by
  rw [gram,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [matrix_eq hm hx hy,matrix_eq hm hx hz,
    show (X:R)^2*(y*z) = (X*y)*(X*z) by ring,
    J_mul_right (mul_ne_zero X_ne_zero hny) (mul_ne_zero X_ne_zero hnz),Int.cast_mul]
  ring

theorem gram_small (m : ℕ) (y z : R) : |gram (M m) matrix y z| ≤ (3:ℝ)^m := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 (fun _ _ => prod_small (mu_le _) (mu_le _))).trans ?_
  simp [mCard]

theorem gram_swap (S : Finset R) (A : R → R → ℝ) (y z : R) :
    gram S A y z = gram S A z y := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

def action (T : Finset R) (A : R → R → ℝ) (v : R → ℂ) (x : R) :=
  ∑ y ∈ T, (A x y : ℂ) * v y

variable {S T : Finset R} {A : R → R → ℝ} {B : ℝ}

theorem gram_expand (S T : Finset R) (A : R → R → ℝ) (v : R → ℂ) :
    ((∑ x ∈ S, ‖action T A v x‖^2 : ℝ) : ℂ) =
      ∑ y ∈ T, ∑ z ∈ T, (gram S A y z : ℂ) * (v y * conj (v z)) := by
  have hh (x : R) : ((‖action T A v x‖^2 : ℝ) : ℂ) =
      ∑ y ∈ T, ∑ z ∈ T, ((A x y * A x z : ℝ) : ℂ) * (v y * conj (v z)) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',action,map_sum,sum_mul]
    refine sum_congr rfl (fun y _ => ?_)
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by rw [gram,Complex.ofReal_sum, sum_mul]

theorem gram_bilinear (hb : ∀ y ∈ T, ∑ z ∈ T, |gram S A y z| ≤ B^2)
    (v : R → ℂ) :
    ∑ x ∈ S, ‖action T A v x‖^2 ≤ B^2 * ∑ y ∈ T, ‖v y‖^2 := by
  let g := fun y z => |gram S A y z|
  let q := fun y => ‖v y‖^2
  have h₁ : ∑ x ∈ S, ‖action T A v x‖^2 ≤
      ∑ y ∈ T, ∑ z ∈ T, (g y z * q y + g z y * q z)/2 := by
    have hpos : 0 ≤ ∑ x ∈ S, ‖action T A v x‖^2 := by positivity
    rw [← abs_of_nonneg hpos,← Real.norm_eq_abs,← Complex.norm_real,gram_expand]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun y _ => ?_))
    refine (norm_sum_le _ _).trans (sum_le_sum (fun z _ => ?_))
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,RCLike.norm_conj]
    unfold g q
    rw [gram_swap S A z y]
    nlinarith [mul_nonneg (abs_nonneg (gram S A y z)) (sq_nonneg (‖v y‖-‖v z‖))]
  simp_rw [← sum_div, sum_add_distrib] at h₁
  have h₂ : (∑ y ∈ T, ∑ z ∈ T, g y z * q y) ≤ B^2 * ∑ y ∈ T, q y := by
    rw [mul_sum]
    exact sum_le_sum fun y hy => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hb _ hy) (sq_nonneg _)
  rw [sum_comm (f := fun y z => g z y * q z)] at h₁
  change _ ≤ B^2 * ∑ y ∈ T, q y
  linarith only [h₁,h₂]

theorem op_bound (hB : 0 ≤ B) (hb : ∀ y ∈ T, ∑ z ∈ T, |gram S A y z| ≤ B^2)
    (u v : R → ℂ) :
    ‖∑ x ∈ S, ∑ y ∈ T, star (u x) * (A x y : ℂ) * v y‖ ≤
      B * Real.sqrt (∑ x ∈ S, ‖u x‖^2) * Real.sqrt (∑ y ∈ T, ‖v y‖^2) := by
  have he (x : R) : (∑ y ∈ T, star (u x) * (A x y : ℂ) * v y) =
      star (u x) * action T A v x := by simp only [action,mul_sum,mul_assoc]
  simp_rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_star]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  rw [mul_comm B, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have h := Real.sqrt_le_sqrt (gram_bilinear hb v)
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hB] at h

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Nonzero test vectors for the lower bound. Restricting the row vector to
irreducibles avoids all common factors and costs only a polynomial loss.
-/
open Polynomial Finset EEJ FlatThree SliceShift
open scoped Classical ComplexConjugate
noncomputable section
namespace GenThree

variable {m l k : ℕ} {x y : R} {B : ℝ}

theorem col_sq (m : ℕ) (hy : y ≠ 0) : col m y * col m y = 1 := by
  have he : FqtPellet.eps (ZMod 3) (X^(3*m) : R).natDegree ≠ 0 := by
    unfold FqtPellet.eps
    exact pow_ne_zero _ (by decide)
  have ha : pelletCoeff (X^(3*m)) (X*y) * pelletCoeff (X^(3*m)) (X*y) = 1 := by
    rw [pelletCoeff,mul_mul_mul_comm, rho_sq (pow_ne_zero _ X_ne_zero)
      (mul_ne_zero X_ne_zero hy),mul_one,mul_mul_mul_comm,chi_sq he,mul_one,
      ← mul_pow]
    norm_num
  rw [col,ite_eq_right hy,mul_mul_mul_comm,← Int.cast_mul,ha,Int.cast_one,one_mul,
    chi_neg_one,← mul_pow]
  norm_num

def squares (l : ℕ) := (M l).image fun z => z^2

theorem squares_size (l : ℕ) : (squares l).card = 3^l := by
  rw [squares,card_image_of_injOn,mCard]
  intro a ha b hb he
  rcases eq_or_eq_neg_of_sq_eq_sq a b he with h|h
  · exact h
  have hh := (mMem.mp ha).1.leadingCoeff
  rw [h,leadingCoeff_neg,(mMem.mp hb).1.leadingCoeff] at hh
  exact False.elim ((by decide : (-1:ZMod 3) ≠ 1) hh)

theorem square_mem (hl : 2*l < m) (hy : y ∈ squares l) : y ≠ 0 ∧ y ∈ V m := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact ⟨pow_ne_zero _ (mMem.mp hz).1.ne_zero,
    vIff.mpr (.inr (by rw [natDegree_pow,(mMem.mp hz).2]; omega))⟩

theorem test_val (hl : 2*l < m) (hx : x ∈ aux m X) (hy : y ∈ squares l) :
    (Jc x X : ℝ) * matrix x y * col m y = 1 := by
  obtain ⟨hm,hi,hc⟩ := aux_mem X_ne_zero hx
  obtain ⟨hn,hv⟩ := square_mem hl hy
  have hs : Jc x y = 1 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hzn := (mMem.mp hz).1.ne_zero
    rw [pow_two,J_mul_right hzn hzn]
    apply J_sq hzn
    apply hi.coprime_iff_not_dvd.mpr
    intro hd
    have h := natDegree_le_of_dvd hd hzn
    rw [(mMem.mp hm).2,(mMem.mp hz).2] at h
    omega
  have hj : (Jc x X:ℝ)*(Jc x X:ℝ) = 1 := by exact_mod_cast J_sq X_ne_zero hc
  rw [matrix_eq (by omega) hm hv,J_mul_right X_ne_zero hn,hs,mul_one]
  calc
    _ = ((Jc x X:ℝ)*(Jc x X:ℝ))*(col m y*col m y) := by ring
    _ = 1 := by rw [hj,col_sq _ hn,mul_one]

def test (S : Finset R) (f : R → ℝ) (x : R) : ℂ := if x ∈ S then (f x : ℂ) else 0

theorem test_norm {S T : Finset R} {f : R → ℝ} (h : S ⊆ T)
    (hf : ∀ x ∈ S, f x * f x = 1) :
    ∑ x ∈ T, ‖test S f x‖^2 = (S.card:ℝ) := by
  have he (x : R) : ‖test S f x‖^2 = if x ∈ S then (1:ℝ) else 0 := by
    unfold test
    split
    · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two,hf _ ‹_›]
    · simp
  simp_rw [he]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
  simp

theorem test_pair {S T U V : Finset R} {f g : R → ℝ}
    (hs : S ⊆ U) (ht : T ⊆ V)
    (hv : ∀ x ∈ S, ∀ y ∈ T, f x * matrix x y * g y = 1) :
    ‖∑ x ∈ U, ∑ y ∈ V, star (test S f x) * (matrix x y : ℂ) * test T g y‖ =
      (S.card:ℝ)*T.card := by
  have he (x y : R) : star (test S f x) * (matrix x y : ℂ) * test T g y =
      if x ∈ S then if y ∈ T then (1:ℂ) else 0 else 0 := by
    unfold test
    split_ifs with hx hy
    · rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,
        hv x hx y hy,Complex.ofReal_one]
    · simp
    · simp
    · simp
  simp_rw [he,sum_ite_irrel,sum_const_zero,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr hs,filter_mem_eq_inter,inter_eq_right.mpr ht]
  simp

/-- Both norms in the spectral lower estimate are strictly positive.
The column norm is the square root of the number of monic squares
used in the test. The row norm uses the prime count in the slice. -/
theorem test_exists (hs : Small m k) (hm : 100000*k ≤ m) (hl : 2*l < m)
    (hb : B^2 ≤ (3:ℝ)^(m-2*k+l)) :
    ∃ u v : R → ℂ,
      0 < Real.sqrt (∑ x ∈ M m, ‖u x‖^2) ∧
      0 < Real.sqrt (∑ y ∈ V m, ‖v y‖^2) ∧
      ‖∑ x ∈ M m, ∑ y ∈ V m, star (u x) * (matrix x y : ℂ) * v y‖ ≥
        B * Real.sqrt (∑ x ∈ M m, ‖u x‖^2) * Real.sqrt (∑ y ∈ V m, ‖v y‖^2) := by
  have hp : aux m X ⊆ M m := fun _ hx => (aux_mem X_ne_zero hx).1
  have hq : squares l ⊆ V m := fun _ hy => (square_mem hl hy).2
  refine ⟨test (aux m X) (fun x => Jc x X),test (squares l) (col m),?_⟩
  have hj (x : R) (hx : x ∈ aux m X) : (Jc x X:ℝ)*(Jc x X:ℝ) = 1 :=
    by exact_mod_cast J_sq X_ne_zero (aux_mem X_ne_zero hx).2.2
  have h := aux_lower hs hm le_rfl X_ne_zero
    (by rw [natDegree_X]; have := hs.pos; omega)
  refine ⟨?_,?_,?_⟩
  · rw [test_norm hp hj]
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) h)
  · rw [test_norm hq (fun _ hy => col_sq m (square_mem hl hy).1),squares_size]
    positivity
  rw [test_pair hp hq (fun _ hx _ hy => test_val hl hx hy),
    test_norm hp hj,test_norm hq (fun _ hy => col_sq m (square_mem hl hy).1),squares_size]
  push_cast
  rw [mul_assoc,← Real.sqrt_mul (by positivity)]
  have he : B^2 ≤ ((aux m X).card:ℝ) * 3^l := by
    rw [pow_add] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right h (by positivity))
  have hr := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq_eq_abs] at hr
  exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hr)
    (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt (by positivity)).le

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
A coefficient estimate uniform in the conductor. Take absolute values in
the logarithmic derivative recurrence and split at a fixed initial segment.
-/
open Polynomial Finset EEJ FlatThree SliceShift
open scoped Classical
noncomputable section
namespace GenThree

variable {k n r : ℕ} {B : ℝ}

theorem sqrt_pow (n : ℕ) : Real.sqrt ((3:ℝ)^n) = Real.sqrt 3 ^ n := by
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 3 ^ n by positivity),← pow_mul,mul_comm n,
    pow_mul,Real.sq_sqrt (by norm_num)]

theorem log_mass (r : ℕ) (hB : Real.sqrt 3 < B) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n : ℕ), K ≤ n → ∀ f : ℕ → ℂ,
      (∀ i, 0 < i → ‖f i‖ ≤ 3^i) →
      (∀ i, 0 < i → ‖f i‖ ≤ (n:ℝ)*r * Real.sqrt (3^i)) →
      ∑ i ∈ Icc 1 n, ‖f i‖ / B^i ≤ (n:ℝ) := by
  have hb := lt_of_le_of_lt (Real.sqrt_nonneg 3) hB
  let a := fun i : ℕ => (r:ℝ) * (Real.sqrt 3 / B)^i
  have hs : Summable a :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hb).mpr hB)).mul_left _
  obtain ⟨s,hs⟩ := cauchySeq_finset_iff_sum_vanishing.mp hs.hasSum.cauchySeq
    (Set.Iio ((1:ℝ)/2)) (Iio_mem_nhds (by norm_num))
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * ∑ i ∈ s, (3:ℝ)^i/B^i)
  refine ⟨K+1,by omega,fun n hn f hf hg => ?_⟩
  let T := Icc 1 n
  have h₁ : (∑ i ∈ T ∩ s, ‖f i‖/B^i) ≤ (n:ℝ)/2 := by
    calc
      _ ≤ ∑ i ∈ T ∩ s, (3:ℝ)^i/B^i := sum_le_sum fun i hi =>
        div_le_div_of_nonneg_right (hf i (mem_Icc.mp (mem_inter.mp hi).1).1) (by positivity)
      _ ≤ ∑ i ∈ s, (3:ℝ)^i/B^i := sum_le_sum_of_subset_of_nonneg inter_subset_right
        (by intros; positivity)
      _ ≤ (n:ℝ)/2 := by linarith [show (K:ℝ) < n by exact_mod_cast hn]
  have h₂ : (∑ i ∈ T \ s, ‖f i‖/B^i) ≤ (n:ℝ)/2 := by
    have h₃ : ∑ i ∈ T \ s, a i < (1:ℝ)/2 := hs _ sdiff_disjoint
    calc
      _ ≤ ∑ i ∈ T \ s, (n:ℝ)*a i := by
        apply sum_le_sum
        intro i hi
        refine (div_le_div_of_nonneg_right (hg i (mem_Icc.mp (mem_sdiff.mp hi).1).1)
          (by positivity : 0 ≤ B^i)).trans ?_
        rw [sqrt_pow]
        unfold a
        rw [div_pow]
        exact le_of_eq (by ring)
      _ ≤ (n:ℝ)/2 := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left h₃.le (by positivity : 0 ≤ (n:ℝ))).trans (by linarith)
  change ∑ i ∈ T, ‖f i‖ / B^i ≤ (n:ℝ)
  rw [← sum_inter_add_sum_sdiff _ s]
  linarith only [h₁,h₂]

theorem seq_bound (r : ℕ) (hB : Real.sqrt 3 < B) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ f g : ℕ → ℂ,
      (∀ i, 0 < i → ‖f i‖ ≤ 3^i) →
      (∀ i, 0 < i → ‖f i‖ ≤ (k:ℝ)*r * Real.sqrt (3^i)) →
      (∀ i, ‖g i‖ ≤ 3^i) →
      (∀ n : ℕ, (n:ℂ)*g n = ∑ i ∈ Icc 1 n, f i * g (n-i)) →
      ∀ n, ‖g n‖ ≤ 3^k * B^n := by
  obtain ⟨K,hK,ht⟩ := log_mass r hB
  refine ⟨K,fun k hk f g hf hf' hg hr n => ?_⟩
  have hb : 1 ≤ B := le_trans (by norm_num : (1:ℝ) ≤ Real.sqrt 3) hB.le
  have hp := lt_of_lt_of_le zero_lt_one hb
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · exact (hg n).trans ((rPow hn.le).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)))
    have hkn := le_of_not_gt hn
    have hm := ht n (hk.trans hkn) f hf (fun i hi => (hf' i hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hkn : (k:ℝ) ≤ n) (by positivity)) (by positivity)))
    apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ) by exact_mod_cast hK.trans (hk.trans hkn))).mp
    rw [← Complex.norm_natCast n,← norm_mul,hr]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Icc 1 n, (‖f i‖ / B^i) * (3^k * B^n) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi,hin⟩ := mem_Icc.mp hi
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (ih (n-i) (by omega)) (norm_nonneg _)).trans ?_
        have he : B^n = B^i * B^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hin]
        rw [he]
        exact le_of_eq (by field_simp)
      _ ≤ _ := by rw [← sum_mul,Complex.norm_natCast]; exact mul_le_mul_of_nonneg_right hm (by positivity)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Apply the actual Hayes estimate to a Jacobi symbol.  The argument uses
the logarithmic derivative for all degrees of a fixed character.
-/
open Polynomial Finset EEJ FlatThree SliceShift GenRay
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
open scoped Classical
noncomputable section
namespace GenThree

variable {k n r l : ℕ} {B : ℝ} {d x : R} {g : Modulus}

def rv (χ : GenRay.Char g l) (i : ℕ) :=
  ∑ x ∈ M i, (polyMangoldt Base x : ℂ)*ray χ x

def rc (χ : GenRay.Char g l) (i : ℕ) := ∑ x ∈ M i, ray χ x

theorem rv_triv (χ : GenRay.Char g l) {i : ℕ} (hi : 0 < i) :
    ‖rv χ i‖ ≤ 3^i := by
  have h := monic_mangoldt_mass Base i hi
  rw [md_eq,Nat.card_eq_fintype_card,show Fintype.card Base = 3 from ZMod.card 3] at h
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ x ∈ M i, (polyMangoldt Base x : ℝ)) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (norm_ray χ (mMem.mp hx).1)
  · exact_mod_cast h.le

theorem rv_nontriv {χ : GenRay.Char g l} (hc : χ ≠ 1) {i : ℕ} (hi : 0 < i) :
    ‖rv χ i‖ ≤ ((g.val.natDegree : ℝ) + l) * Real.sqrt (3^i) := by
  simpa only [rv] using prime_sqrt hc hi

theorem rc_triv (χ : GenRay.Char g l) (i : ℕ) : ‖rc χ i‖ ≤ 3^i := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1
    (fun _ hx => norm_ray χ (mMem.mp hx).1)).trans ?_)
  simp [mCard]

theorem rc_rec (χ : GenRay.Char g l) (n : ℕ) :
    (n:ℂ)*rc χ n = ∑ i ∈ Icc 1 n, rv χ i * rc χ (n-i) := by
  have hh := convolution_exact Base (ray χ) (fun _ _ => ray_mul χ) n
  simp only [md_eq] at hh
  exact hh.symm

theorem rc_bound (r : ℕ) (hB : Real.sqrt 3 < B) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (g : Modulus) (l : ℕ), g.val.natDegree + l ≤ k*r →
      ∀ χ : GenRay.Char g l, χ ≠ 1 → ∀ n : ℕ, ‖rc χ n‖ ≤ 3^k*B^n := by
  obtain ⟨K,hK⟩ := seq_bound r hB
  refine ⟨K,fun k hk g l hl χ hχ => hK k hk (rv χ) (rc χ) (fun _ => rv_triv χ)
    ?_ (rc_triv χ) (rc_rec χ)⟩
  exact fun i hi => (rv_nontriv hχ hi).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Real.sqrt_nonneg _))

def reprMod (d : R) (u : AdjoinRoot d) : R := (AdjoinRoot.mk_surjective u).choose

theorem rep_mk (d : R) (u : AdjoinRoot d) : AdjoinRoot.mk d (reprMod d u) = u :=
  (AdjoinRoot.mk_surjective u).choose_spec

theorem symb_mk (hd : d ≠ 0) (x : R) :
    Jc (reprMod d (AdjoinRoot.mk d x)) d = Jc x d :=
  jc_mod hd (AdjoinRoot.mk_eq_mk.mp (rep_mk d _))

def symb (g : Modulus) : AdjoinRoot g.val →* ℂ where
  toFun u := (Jc (reprMod g.val u) g.val : ℂ)
  map_one' := by
    rw [← map_one (AdjoinRoot.mk g.val),symb_mk g.property.ne_zero,J_one g.property.ne_zero,
      Int.cast_one]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨y,rfl⟩ := AdjoinRoot.mk_surjective b
    simp only [← map_mul,symb_mk g.property.ne_zero,J_mul_left g.property.ne_zero,Int.cast_mul]

def quadratic (g : Modulus) : GenRay.Char g 0 :=
  (Units.map (symb g)).comp (MonoidHom.fst _ _)

theorem quadratic_eval (g : Modulus) (hc : IsCoprime x g.val) (a : U 0) :
    (quadratic g (residueUnit Base x g.val hc,a) : ℂ) = Jc x g.val := by
  change symb g (residueUnit Base x g.val hc : AdjoinRoot g.val) = _
  rw [residueUnit_val]
  exact congrArg Int.cast (symb_mk g.property.ne_zero x)

theorem quadratic_ray (g : Modulus) (hx : x.Monic) : ray (quadratic g) x = Jc x g.val := by
  by_cases hc : IsCoprime x g.val
  · rw [ray_monic _ hx hc]
    exact quadratic_eval g hc _
  rw [ray_bad _ hc,jac_ncop g.property.ne_zero (by
    change ¬ IsCoprime x (nm g.val)
    rwa [nm_eq_self g.property]), Int.cast_zero]

def modulus (d : R) (hd : d ≠ 0) : Modulus := ⟨nm d,nm_monic hd⟩

theorem to_nm (hd : d ≠ 0) (x : R) : Jc x (nm d) = Jc x d := by
  rw [Jc,nm_eq_self (nm_monic hd)]; rfl

theorem quadratic_nontriv (hd : d ≠ 0) (hh : ¬trivialJ d) :
    quadratic (modulus d hd) ≠ 1 := by
  intro h
  apply hh
  intro x hx
  have hc : IsCoprime x (modulus d hd).val :=
    hx.of_isCoprime_of_dvd_right ⟨C d.leadingCoeff,(eq_C_nm hd).trans (mul_comm _ _)⟩
  have he := quadratic_eval (modulus d hd) hc 1
  rw [h,MonoidHom.one_apply,Units.val_one] at he
  rw [← to_nm hd]
  exact_mod_cast he.symm

theorem jacobi_bound (r : ℕ) (hB : Real.sqrt 3 < B) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ d : R, d ≠ 0 → d.natDegree ≤ k*r → ¬trivialJ d →
      ∀ n : ℕ, |∑ x ∈ M n, (Jc x d : ℝ)| ≤ 3^k*B^n := by
  obtain ⟨K,hK⟩ := rc_bound r hB
  refine ⟨K,fun k hk d hd hl hh n => ?_⟩
  have he : rc (quadratic (modulus d hd)) n = ((∑ x ∈ M n, (Jc x d : ℝ) : ℝ) : ℂ) := by
    rw [rc,Complex.ofReal_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [quadratic_ray _ (mMem.mp hx).1,Complex.ofReal_intCast]
    exact congrArg Int.cast (to_nm hd x)
  have h := hK k hk (modulus d hd) 0 (by simpa [modulus,nm_natDegree hd]) _
    (quadratic_nontriv hd hh) n
  rwa [he,Complex.norm_real,Real.norm_eq_abs] at h

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
The zero-axis spectrum with matching exponential order.
-/

open Polynomial Finset EEJ FlatThree SliceShift
open scoped Classical
noncomputable section
namespace GenThree

variable {m k r : ℕ} {x y z : R} {B ε : ℝ}

def spec (ε : ℝ) (m : ℕ) :=
  (∃ u v : R → ℂ,
    0 < Real.sqrt (∑ x ∈ M m, ‖u x‖^2) ∧
    0 < Real.sqrt (∑ y ∈ V m, ‖v y‖^2) ∧
    ‖∑ x ∈ M m, ∑ y ∈ V m, star (u x) * (matrix x y : ℂ) * v y‖ ≥
      1 * (3:ℝ)^(3*(m:ℝ)/4-ε*m) *
      Real.sqrt (∑ x ∈ M m, ‖u x‖^2) * Real.sqrt (∑ y ∈ V m, ‖v y‖^2)) ∧
  (∀ u v : R → ℂ,
    ‖∑ x ∈ M m, ∑ y ∈ V m, star (u x) * (matrix x y : ℂ) * v y‖ ≤
      4 * (3:ℝ)^(3*(m:ℝ)/4+ε*m) *
      Real.sqrt (∑ x ∈ M m, ‖u x‖^2) * Real.sqrt (∑ y ∈ V m, ‖v y‖^2))

def JacEst (m k : ℕ) (B : ℝ) :=
  ∀ d : R, d ≠ 0 → d.natDegree ≤ 4*m → ¬trivialJ d →
    |∑ x ∈ M m, (Jc x d : ℝ)| ≤ 3^k*B^m

theorem gram_normal (hb : 0 ≤ B) (hm : 0 < m) (hj : JacEst m k B)
    (hy : y ∈ V m) (hz : z ∈ V m) (he : z ∉ exceptional m y) :
    |gram (M m) matrix y z| ≤ 3^k*B^m := by
  by_cases hny : y = 0
  · rw [hny,gram,sum_eq_zero fun _ hx => by rw [zero_col hm hx,zero_mul],abs_zero]
    positivity
  by_cases hnz : z = 0
  · rw [hnz,gram,sum_eq_zero fun _ hx => by rw [zero_col hm hx,mul_zero],abs_zero]
    positivity
  have hd : (X^2*(y*z)).natDegree ≤ 4*m :=
    natDegree_mul_le.trans (by
      rw [natDegree_X_pow]
      have := natDegree_mul_le (p := y) (q := z)
      have := vLe hy
      have := vLe hz
      omega)
  have h := hj _ (mul_ne_zero (pow_ne_zero _ X_ne_zero) (mul_ne_zero hny hnz)) hd
    (fun ht => he (mem_filter.mpr ⟨hz,hnz,ht⟩))
  rw [gram_eq hm hy hz hny hnz,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (prod_small (col_le _ _) (col_le _ _))).trans h

theorem gram_sum (hs : Small m k) (hb : 0 ≤ B) (hj : JacEst m k B)
    (hy : y ∈ V m) :
    ∑ z ∈ V m, |gram (M m) matrix y z| ≤
      (3:ℝ)^(m/2+k+2) * 3^m + 3^m * (3^k*B^m) := by
  by_cases hny : y = 0
  · rw [hny,sum_eq_zero fun z _ => by
      rw [gram,sum_eq_zero fun _ hx => by rw [zero_col hs.pos hx,zero_mul],abs_zero]]
    positivity
  have hs' : exceptional m y ⊆ V m := filter_subset _ _
  rw [← sum_inter_add_sum_sdiff _ (exceptional m y),inter_eq_right.mpr hs']
  apply add_le_add
  · refine (sum_le_card_nsmul _ _ _ (fun _ _ => gram_small m _ _)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (real_pow (exceptional_card hs hy hny)) (by positivity)
  · refine (sum_le_card_nsmul _ _ _ (fun z hz =>
      gram_normal hb hs.pos hj hy (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (real_pow ((card_le_card sdiff_subset).trans_eq (vCard m)))
      (by positivity)

theorem gram_target (_hε : 0 < ε) (he : 2*(k:ℝ) ≤ ε*m) :
    (3:ℝ)^(m/2+k+2) * 3^m + 3^m * (3^k*((3:ℝ)^(1/2+ε))^m) ≤
    (4 * (3:ℝ)^(3*(m:ℝ)/4+ε*m))^2 := by
  let t := 3*(m:ℝ)/4+ε*m
  have ht : (0:ℝ) < 3 := by norm_num
  have h₁ : (3:ℝ)^(m/2+k+2) * 3^m ≤ 3^2 * ((3:ℝ)^t)^2 := by
    rw [pow_add _ _ 2,mul_comm _ ((3:ℝ)^2),mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast,← Real.rpow_mul_natCast ht.le]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh : 2*((m/2:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.mul_div_le m 2
    unfold t
    push_cast
    linarith
  have h₂ : (3:ℝ)^m * (3^k*((3:ℝ)^(1/2+ε))^m) ≤ ((3:ℝ)^t)^2 := by
    rw [← mul_assoc,← pow_add,← Real.rpow_natCast,← Real.rpow_mul_natCast ht.le,
      ← Real.rpow_add ht,← Real.rpow_mul_natCast ht.le]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold t
    push_cast
    linarith
  change _ ≤ (4 * (3:ℝ)^t)^2
  nlinarith only [h₁,h₂,sq_nonneg ((3:ℝ)^t)]

theorem spec_at (hs : Small m k) (hm : 100000*k ≤ m) (hε : 0 < ε) (he : 2*(k:ℝ) ≤ ε*m)
    (hj : JacEst m k (3^(1/2+ε))) : spec ε m := by
  have hh := hs.big
  refine ⟨test_exists (l := (m-1)/2) hs hm (by omega) ?_,
    op_bound (by positivity) (fun _ hy =>
      (gram_sum hs (by positivity) hj hy).trans (gram_target hε he))⟩
  rw [one_mul,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ : 3*(m:ℝ) ≤ 2*((m-2*k+(m-1)/2:ℕ):ℝ)+4*k+2 := by
    exact_mod_cast (show 3*m ≤ 2*(m-2*k+(m-1)/2)+4*k+2 by omega)
  have h₂ : (10:ℝ) ≤ k := by exact_mod_cast hh
  norm_num at h₁ ⊢
  linarith

theorem spectrum (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m ≥ m₀, spec ε m := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 100000 (2/ε))
  have hr' : 100000 ≤ r := by exact_mod_cast (le_max_left _ _).trans hr.le
  have hε' := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hr.le)
  have hrp : 0 < r := by omega
  have hb : Real.sqrt 3 < (3:ℝ)^(1/2+ε) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_of_pos_right _ hε)
  obtain ⟨K,hK⟩ := jacobi_bound (8*r) hb
  obtain ⟨L,hL⟩ := uniform_params 1 r hrp
  refine ⟨(K+L+1)*r,fun m hm => ?_⟩
  let k := m/r
  have hk : K+L+1 ≤ k := (Nat.le_div_iff_mul_le hrp).mpr hm
  have hl : r*k ≤ m := Nat.mul_div_le _ _
  have hu : m < r*(k+1) := Nat.lt_mul_div_succ m hrp
  have h₁ : 100000*k ≤ m := (Nat.mul_le_mul_right k hr').trans hl
  have h₂ : 4*m ≤ k*(8*r) := by
    have hh : k+1 ≤ 2*k := by omega
    exact le_trans (Nat.mul_le_mul_left 4 (hu.le.trans (Nat.mul_le_mul_left _ hh))) (by
      exact le_of_eq (by ring))
  have he : 2*(k:ℝ) ≤ ε*m := by
    have hh : (r:ℝ)*k ≤ m := by exact_mod_cast hl
    nlinarith [mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hh hε.le]
  refine spec_at (hL m k (by omega) (by omega) hu).1 h₁ hε he ?_
  exact fun d hd h hn => hK _ (by omega : K ≤ k) _ hd (h.trans h₂) hn m

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Single-modulus peaks for arbitrary bounded twists. The singleton
estimate from the flat slice controls the absolute expansion.
-/
open Polynomial Finset EEJ FlatThree SliceShift
open scoped Classical
noncomputable section
namespace GenThree

variable {n m h k r : ℕ} {Q z : R}

theorem few_abs (hl : FixedHyp n k r h) (Q : R) (hq : Q.natDegree ≤ 2*(n/3)) :
    ∑ b ∈ univ.filter (fun b : Word r h => (univ.image b).card ≤ r),
      |FullMoment.symSum (val b) Q| ≤ (3:ℝ)^(h*(2*r)+(n/3+5*(r*k))) := by
  let S := univ.filter (fun b : Word r h => (univ.image b).card ≤ r)
  have hc : S.card ≤ 3^(k+h*r) := by
    have he := Chowla02.moment_support_card (Letter h) r
    rw [Fintype.card_coe,vCard,← pow_mul] at he
    rw [pow_add]
    exact he.trans (Nat.mul_le_mul_right _ hl.tables)
  refine (sum_le_card_nsmul _ _ ((3:ℝ)^Q.natDegree)
    (fun b _ => FullMoment.symSum_triv (val b) Q)).trans ?_
  rw [nsmul_eq_mul]
  have hc' : (S.card:ℝ) ≤ 3^(k+h*r) := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
  rw [← pow_add,show h*(2*r) = 2*(h*r) by ring]
  exact rPow (by have := hl.len; have := Nat.le_mul_of_pos_left k hl.pos; omega)

theorem many_abs (hl : FixedHyp n k r h) (hQ : Q.Monic)
    (hsq : Squarefree Q) (hq : Q.natDegree ≤ 2*(n/3)) :
    ∑ b ∈ univ.filter (fun b : Word r h => ¬ (univ.image b).card ≤ r),
      |FullMoment.symSum (val b) Q| ≤ (3:ℝ)^(h*(2*r)+(n/3+5*(r*k))) := by
  have hc := hl.distinct Q hQ.ne_zero (by omega)
  have hsum : ∑ b : Word r h, ∑ i, ∑ u, pivotWeight Q b i u ≤
      (3:ℝ)^(k+(k+h)*(2*r)) := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ (fun i _ =>
      pivotWeight_sum (h := h) hl.small hQ (by omega) hl.pos i)).trans ?_
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl.indices) (by positivity)
  have hnon (b : Word r h) : 0 ≤ ∑ i, ∑ u, pivotWeight Q b i u :=
    sum_nonneg fun i _ => sum_nonneg fun u _ => pivotWeight_nn _ _ _ _
  refine (sum_le_sum fun b hb => 
    (pivotWeight_bound hl.pos hQ hsq hc hq b (lt_of_not_ge (mem_filter.mp hb).2))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun b _ _ => hnon b)).trans hsum) (by positivity)).trans ?_
  rw [← pow_add,add_mul k h,show k*(2*r) = 2*(r*k) by ring]
  exact rPow (by have := Nat.le_mul_of_pos_left k hl.pos; omega)

def twisted (h : ℕ) (Q : R) (α : R → ℂ) (z : R) :=
  ∑ b ∈ V h, α b * ((Jc (z+b) Q : ℝ) : ℂ)

theorem weighted_expansion (r h : ℕ) (hQ : Q.Monic)
    {α : R → ℂ} (ha : ∀ b ∈ V h, ‖α b‖ ≤ 1) :
    ∑ z ∈ V Q.natDegree, ‖twisted h Q α z‖^(2*r) ≤
      ∑ b : Word r h, |FullMoment.symSum (val b) Q| := by
  let χ (x b : R) : ℝ := Jc (x+b) Q
  have hh : 0 ≤ FullMoment.moment (V h) (V Q.natDegree) r α χ := by
    unfold FullMoment.moment; positivity
  change FullMoment.moment (V h) (V Q.natDegree) r α χ ≤ _
  rw [← abs_of_nonneg hh,← Real.norm_eq_abs,← Complex.norm_real,FullMoment.exact_moment]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro b _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (FullMoment.phase_bound _ _ _ ha b)).trans ?_
  unfold FullMoment.symSum FullMoment.corr
  simp only [χ, SliceShift.val, jc_eq _ _ hQ.ne_zero]
  exact le_rfl

def highTwist (h k : ℕ) (Q : R) (α : R → ℂ) :=
  (V Q.natDegree).filter fun z => (3:ℝ)^h < (3:ℝ)^(20*k)*‖twisted h Q α z‖

theorem highTwist_card (hl : FixedHyp n k r h) (hQ : Q.Monic)
    (hsq : Squarefree Q) (hq : Q.natDegree ≤ 2*(n/3))
    {α : R → ℂ} (ha : ∀ b ∈ V h, ‖α b‖ ≤ 1) :
    (highTwist h k Q α).card ≤ 3^(n/3+46*(r*k)) := by
  have hm : ∑ z ∈ V Q.natDegree, ‖twisted h Q α z‖^(2*r) ≤
      (3:ℝ)^(h*(2*r)+(n/3+6*(r*k))) := by
    refine (weighted_expansion _ _ hQ ha).trans ?_
    rw [← sum_filter_add_sum_filter_not univ (fun b : Word r h => (univ.image b).card ≤ r)]
    refine (add_le_add (few_abs hl Q hq) (many_abs hl hQ hsq hq)).trans ?_
    exact double_rPow (by have := Nat.le_mul_of_pos_left k hl.pos; have := hl.small.big; omega)
  have he (z : R) (hz : z ∈ highTwist h k Q α) :
      (3:ℝ)^(h*(2*r)) ≤ (3:ℝ)^(40*(r*k)) * ‖twisted h Q α z‖^(2*r) := by
    rw [show 40*(r*k) = 20*k*(2*r) by ring,pow_mul _ h,pow_mul _ (20*k),← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hz).2.le _
  have ht := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,← mul_sum] at ht
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans hm) (by positivity))
  rw [← pow_add,show 40*(r*k)+(h*(2*r)+(n/3+6*(r*k))) = n/3+46*(r*k)+h*(2*r) by omega,
    pow_add _ _ (h*(2*r))] at hh
  exact_mod_cast (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 3^(h*(2*r)))).mp hh

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Burgess multiplicities by differencing the numerator and denominator.
For fixed differences the determinant lifts uniquely. The losses from
their common factor cancel upon summing over the second difference.
-/

open Polynomial EEJ FlatThree SliceShift
open Finset hiding normalize_gcd
open scoped Classical
noncomputable section
namespace GenThree

variable {n k H A i j : ℕ} {Q t d x y a b : R}

theorem bound_image {Y : Type} {s : Finset Y} (f : Y → R) (h : ∀ y ∈ s, f y ∈ V H)
    (hi : ∀ y ∈ s, ∀ y' ∈ s, f y - f y' ∈ V i → y = y') :
    s.card ≤ 3^(H-i) := by
  have he : Set.InjOn f (s : Set Y) := fun y hy z hz he =>
    hi _ hy _ hz (by rw [he,sub_self]; exact vZero _)
  rw [← card_image_of_injOn he]
  apply packV (image_subset_iff.mpr h)
  intro x hx y hy hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hy
  exact congrArg f (hi _ hu _ hv' hv)

theorem count_class {s : Finset R} (h : s ⊆ V H)
    (hc : ∀ x ∈ s, ∀ y ∈ s, d ∣ x-y) : s.card ≤ 3^(H-d.natDegree) := by
  apply packV h
  intro x hx y hy hv
  have he := sub_smol (by simpa using hc _ hx _ hy : d ∣ x-y-0) hv (vZero _)
  exact sub_eq_zero.mp he

theorem sub_high (_ha : a ≠ 0) (hd : d ≠ 0) (hc : a ∣ d*(x-y))
    (hv : x-y ∈ V (a.natDegree-d.natDegree)) : x = y := by
  by_contra hn
  have h := natDegree_le_of_dvd hc (mul_ne_zero hd (sub_ne_zero.mpr hn))
  rw [natDegree_mul hd (sub_ne_zero.mpr hn)] at h
  have := vLt hv (sub_ne_zero.mpr hn)
  omega

def muls (A : ℕ) (Q : R) := (M A).filter fun a => IsCoprime Q a
def sample (A H : ℕ) (Q : R) := muls A Q ×ˢ V H
def mark (Q t : R) (w : Pt) : R :=
  if h : ∃ z ∈ V Q.natDegree, Q ∣ w.2+t-w.1*z then h.choose else 0

theorem sample_info {w : Pt} (hw : w ∈ sample A H Q) :
    w.1 ∈ M A ∧ w.2 ∈ V H ∧ IsCoprime Q w.1 := by
  obtain ⟨ha,hx⟩ := mem_product.mp hw
  exact ⟨(mem_filter.mp ha).1,hx,(mem_filter.mp ha).2⟩

theorem mark_ok (hm : Q.Monic) (t : R) {w : Pt} (hw : w ∈ sample A H Q) :
    mark Q t w ∈ V Q.natDegree ∧ Q ∣ w.2+t-w.1*mark Q t w := by
  have h := residue_inverse hm (sample_info hw).2.2 (w.2+t)
  rw [mark,dite_eq_left h]
  exact h.choose_spec

theorem sample_card (A H : ℕ) (Q : R) : (sample A H Q).card = (muls A Q).card * 3^H := by
  rw [sample,card_product,vCard]

theorem muls_le (A : ℕ) (Q : R) : (muls A Q).card ≤ 3^A :=
  (card_filter_le _ _).trans_eq (mCard _)

theorem sample_le (A H : ℕ) (Q : R) : (sample A H Q).card ≤ 3^(A+H) := by
  rw [sample_card,pow_add]
  exact Nat.mul_le_mul_right _ (muls_le _ _)

theorem sample_ge (hs : Small n k) (ha : A = 0 ∨ 100000*k ≤ A) (hA : A ≤ n)
    (hQ : Q ≠ 0) (hq : Q.natDegree ≤ 20*n) :
    (3:ℝ)^(A-2*k+H) ≤ (sample A H Q).card := by
  rw [sample_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rcases ha with rfl | h
  · have he : (1:R) ∈ muls 0 Q := mem_filter.mpr
      ⟨mMem.mpr ⟨monic_one,natDegree_one⟩,isCoprime_one_right⟩
    rw [Nat.zero_sub,pow_zero]
    exact_mod_cast card_pos.mpr ⟨_,he⟩
  refine (aux_lower hs h hA hQ hq).trans ?_
  apply Nat.cast_le.mpr
  exact card_le_card fun x hx =>
    mem_filter.mpr ⟨(aux_mem hQ hx).1,(aux_mem hQ hx).2.2.symm⟩

abbrev Duet := Pt × Pt
def da (p : Duet) := p.1.1-p.2.1
def dx (p : Duet) := p.1.2-p.2.2

structure Hit (A H : ℕ) (Q t : R) (p : Duet) : Prop where
  fst : p.1 ∈ sample A H Q
  snd : p.2 ∈ sample A H Q
  eq : mark Q t p.1 = mark Q t p.2

variable {p q : Duet} {s : Finset Duet}

theorem Hit.da_mem (h : Hit A H Q t p) : da p ∈ V A :=
  mSub (sample_info h.fst).1 (sample_info h.snd).1

theorem Hit.dx_mem (h : Hit A H Q t p) : dx p ∈ V H :=
  vSub (sample_info h.fst).2.1 (sample_info h.snd).2.1

theorem Hit.det (h : Hit A H Q t p) (hm : Q.Monic) :
    Q ∣ da p*p.1.2 - p.1.1*dx p + da p*t := by
  obtain ⟨u,hu⟩ := (mark_ok hm t h.fst).2
  obtain ⟨v,hv⟩ := (mark_ok hm t h.snd).2
  rw [h.eq] at hu
  refine ⟨p.1.1*v-p.2.1*u,?_⟩
  unfold da dx
  linear_combination p.1.1*hv-p.2.1*hu

theorem hit_lift (hm : Q.Monic) (hq : A+H ≤ Q.natDegree)
    (hp : Hit A H Q t p) (hq' : Hit A H Q t q) (ha : da p = da q) (hb : dx p = dx q) :
    da p*(p.1.2-q.1.2) = dx p*(p.1.1-q.1.1) := by
  have he : ∀ u : Duet, Hit A H Q t u → da u*u.1.2-u.1.1*dx u ∈ V Q.natDegree := by
    intro u hu
    exact vSub (vMul (vLe hu.da_mem) (sample_info hu.fst).2.1 hq)
      (vMul (mMem.mp (sample_info hu.fst).1).2.le hu.dx_mem hq)
  have hd := dvd_sub (hp.det hm) (hq'.det hm)
  rw [show da p*t = da q*t by rw [ha],add_sub_add_right_eq_sub] at hd
  have hl := sub_smol hd (he _ hp) (he _ hq')
  rw [← ha,← hb] at hl
  linear_combination hl

theorem duet_ext (ha : da p = da q) (hb : dx p = dx q) (he : p.1 = q.1) : p = q := by
  unfold da at ha
  unfold dx at hb
  rw [he] at ha hb
  exact Prod.ext he (Prod.ext (sub_right_injective ha) (sub_right_injective hb))

theorem fixed_step (hm : Q.Monic) (hq : A+H ≤ Q.natDegree) (ha : a ≠ 0)
    (hd : GCDMonoid.gcd a b = d)
    (hp : ∀ p ∈ s, Hit A H Q t p ∧ da p = a ∧ dx p = b) :
    s.card ≤ 3^(A+1-(a.natDegree-d.natDegree)) := by
  have hdn : d ≠ 0 := hd ▸ gcd_ne_zero_of_left (b := b) ha
  refine bound_image (fun p => p.1.1) (fun p h =>
    vOfLe (mMem.mp (sample_info (hp p h).1.fst).1).2.le) ?_
  intro p h q h' hv
  obtain ⟨h₁,h₂,h₃⟩ := hp p h
  obtain ⟨h₄,h₅,h₆⟩ := hp q h'
  have he := h₂.trans h₅.symm
  have hf := h₃.trans h₆.symm
  have hl := hit_lift hm hq h₁ h₄ he hf
  rw [h₂,h₃] at hl
  have hdiv : a ∣ b*(p.1.1-q.1.1) := ⟨_,hl.symm⟩
  have hh := dvd_gcd_mul_of_dvd_mul hdiv
  rw [hd] at hh
  have hfst := sub_high ha hdn hh hv
  rw [hfst,sub_self,mul_zero] at hl
  exact duet_ext he hf (Prod.ext hfst (sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left ha)))

theorem fixed_gcd (hm : Q.Monic) (hq : A+H ≤ Q.natDegree) (ha : a ≠ 0)
    (hA : a.natDegree ≤ A) (hH : A ≤ H) (hd : d ∣ a)
    (hp : ∀ p ∈ s, Hit A H Q t p ∧ da p = a ∧ GCDMonoid.gcd a (dx p) = d) :
    s.card ≤ 3^(A+H+1-a.natDegree) := by
  have hdiv (p : Duet) (h : p ∈ s) : d ∣ dx p := by
    rw [← (hp p h).2.2]; exact gcd_dvd_right _ _
  have hb : (s.image dx).card ≤ 3^(H-d.natDegree) := by
    refine count_class ?_ ?_
    · exact image_subset_iff.mpr (fun p h => (hp p h).1.dx_mem)
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact dvd_sub (hdiv _ hp) (hdiv _ hq)
  refine packStep (j := A+1-(a.natDegree-d.natDegree)) dx (fun _ h => mem_image_of_mem _ h)
    hb ?_ (by have := natDegree_le_of_dvd hd ha; omega)
  intro b hv u hu
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hv
  exact fixed_step hm hq ha (hp p hp').2.2 fun q hh =>
    ⟨(hp _ (hu q hh).1).1,(hp _ (hu q hh).1).2.1,(hu q hh).2⟩

theorem fixed_da (hs : Small n k) (hm : Q.Monic) (hq : A+H ≤ Q.natDegree) (ha : a ≠ 0)
    (hA : a.natDegree ≤ A) (hH : A ≤ H) (hn : A ≤ n)
    (hp : ∀ p ∈ s, Hit A H Q t p ∧ da p = a) :
    s.card ≤ 3^(k+(A+H+1-a.natDegree)) := by
  have hg (p : Duet) (_ : p ∈ s) : GCDMonoid.gcd a (dx p) ∈ divs a := by
    refine (div_mem ha).mpr ⟨?_,gcd_dvd_left _ _⟩
    simpa only [normalize_gcd] using monic_normalize (gcd_ne_zero_of_left (b := dx p) ha)
  refine packStep (fun p => GCDMonoid.gcd a (dx p)) hg (hs.div a ha (by omega))
    ?_ le_rfl
  intro d hd u hu
  exact fixed_gcd hm hq ha hA hH ((div_mem ha).mp hd).2
    (fun p h => ⟨(hp p (hu p h).1).1,(hp p (hu p h).1).2,(hu p h).2⟩)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Cardinality bounds for amplified exceptional sets.
-/

open Polynomial Finset EEJ FlatThree SliceShift
open scoped Classical
noncomputable section
namespace GenThree

variable {n k H A i j e : ℕ} {Q t : R} {s : Finset Duet}

theorem fixed_len (hs : Small n k) (hm : Q.Monic) (hq : A+H ≤ Q.natDegree)
    (hH : A ≤ H) (hn : A ≤ n) (hj : j ≤ A)
    (hp : ∀ p ∈ s, Hit A H Q t p ∧ da p ≠ 0 ∧ (da p).natDegree = j) :
    s.card ≤ 3^(A+H+2+k) := by
  have he (p : Duet) (h : p ∈ s) : da p ∈ V (j+1) :=
    vOfLe (hp p h).2.2.le
  refine packStep (j := k+(A+H+1-j)) da he (vCard _).le ?_ ?_
  · intro a _ u hu
    rcases u.eq_empty_or_nonempty with hz|⟨p,h⟩
    · simp [hz]
    have h₀ := hp p (hu p h).1
    have hA := vLe h₀.1.da_mem
    have hv := (hu p h).2
    subst a
    rw [← h₀.2.2]
    exact fixed_da hs hm hq h₀.2.1 hA hH hn
      (fun q hh => ⟨(hp _ (hu q hh).1).1,(hu q hh).2⟩)
  · omega

theorem hit_count (hs : Small n k) (hm : Q.Monic) (hq : A+H ≤ Q.natDegree)
    (hH : A ≤ H) (hn : A ≤ n) (hp : ∀ p ∈ s, Hit A H Q t p) :
    s.card ≤ 3^(A+H+3+2*k) := by
  have h₁ : (s.filter fun p => da p = 0).card ≤ 3^(A+H) := by
    refine packRange Prod.fst (fun p h => (hp _ (mem_filter.mp h).1).fst)
      (sample_le A H Q) ?_
    have hd (p : Duet) (h : p ∈ s.filter fun p => da p = 0) : p.1 = p.2 := by
      obtain ⟨h,hz⟩ := mem_filter.mp h
      have ht := hp p h
      have ha := sub_eq_zero.mp hz
      have he := (mark_ok hm t ht.fst).2
      rw [ht.eq,ha] at he
      have hh := dvd_sub he (mark_ok hm t ht.snd).2
      rw [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at hh
      exact Prod.ext ha (sub_smol hh (vMono (sample_info ht.fst).2.1 (by omega))
        (vMono (sample_info ht.snd).2.1 (by omega)))
    exact fun p h q h' he => Prod.ext he ((hd _ h).symm.trans (he.trans (hd _ h')))
  have h₂ : (s.filter fun p => da p ≠ 0).card ≤ 3^(A+H+2+2*k) := by
    have hc : (range (A+1)).card ≤ 3^k :=
      (card_range _).le.trans ((Nat.succ_le_succ hn).trans hs.poly)
    refine packStep (j := A+H+2+k) (fun p => (da p).natDegree)
      (fun p h => mem_range.mpr (Nat.lt_succ_of_le (vLe (hp p (mem_filter.mp h).1).da_mem)))
      hc ?_ (by omega)
    intro j hj u hu
    exact fixed_len hs hm hq hH hn (by have := mem_range.mp hj; omega) (fun p h =>
      ⟨hp _ (mem_filter.mp (hu p h).1).1,(mem_filter.mp (hu p h).1).2,(hu p h).2⟩)
  rw [← card_filter_add_card_filter_not (s := s) (fun p => da p = 0)]
  exact (Nat.add_le_add h₁ h₂).trans (add_npow (by omega) (by omega))

theorem no_amp {s : Finset Pt} (hm : Q.Monic) (hp : ∀ p ∈ s, p ∈ sample 0 H Q)
    (z : R) (hf : ∀ p ∈ s, mark Q t p = z) :
    s.card ≤ 3^(H-Q.natDegree) := by
  have he (p : Pt) (h : p ∈ s) : p.1 = 1 :=
    (mMem.mp (sample_info (hp p h)).1).1.natDegree_eq_zero.mp
      (mMem.mp (sample_info (hp p h)).1).2
  refine bound_image Prod.snd (fun p h => (sample_info (hp p h)).2.1) ?_
  intro p h q h' hv
  have hd := dvd_sub (mark_ok hm t (hp _ h)).2 (mark_ok hm t (hp _ h')).2
  rw [hf _ h,hf _ h',he _ h,he _ h',sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at hd
  exact Prod.ext ((he _ h).trans (he _ h').symm)
    (sub_eq_zero.mp (sub_smol (by simpa using hd : Q ∣ p.2-q.2-0) hv (vZero _)))

theorem incidence {s : Finset Pt} {T : Finset R}
    (hs : Small n k) (hm : Q.Monic) (hq : A = 0 ∨ A+H ≤ Q.natDegree)
    (hH : A ≤ H) (hn : A ≤ n)
    (hp : ∀ p ∈ s, p ∈ sample A H Q ∧ mark Q t p ∈ T)
    (ht : T.card ≤ 3^i) (hi : i+3+2*k+2*e ≤ min (A+H) Q.natDegree) :
    s.card ≤ 3^(A+H-e) := by
  have he (p : Pt) (h : p ∈ s) : mark Q t p ∈ T := (hp p h).2
  rcases hq with rfl | hq
  · exact packStep (j := H-Q.natDegree) (mark Q t) he ht
      (fun z _ u hu => no_amp hm (fun p h => (hp p (hu p h).1).1) z
        (fun p h => (hu p h).2)) (by omega)
  have hh : (twins s (mark Q t)).card ≤ 3^(A+H+3+2*k) := by
    refine hit_count hs hm hq hH hn (t := t) (fun p h => ?_)
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact ⟨(hp _ h₁).1,(hp _ h₂).1,he⟩
  have h₁ := (cs_card s (mark Q t)).trans
    (Nat.mul_le_mul ((card_le_card (image_subset_iff.mpr he)).trans ht) hh)
  rw [← pow_add] at h₁
  have h₂ : s.card^2 ≤ (3^(A+H-e))^2 := h₁.trans (by rw [← pow_mul]; exact nPow (by omega))
  by_contra! hm'
  exact (Nat.pow_lt_pow_left hm' (by decide : 2 ≠ 0)).not_ge h₂

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
An explicit Fourier dictionary for the additive twists. Each restriction
to the short shift space is determined by its values on the powers of T.
-/
open Polynomial Finset EEJ FlatThree SliceShift
open scoped Classical
noncomputable section
namespace GenThree

abbrev Phase := R →+ ZMod 3
abbrev Digits (m : ℕ) := Fin m → ZMod 3

variable {m h k r n : ℕ} {x y z a Q : R}

def ph (f : Phase) (x : R) := ZMod.stdAddChar (f x)
theorem ph_norm (f : Phase) (x : R) : ‖ph f x‖ = 1 := AddChar.norm_apply _ _

theorem ph_add (f : Phase) (x y : R) : ph f (x+y) = ph f x * ph f y := by
  rw [ph, map_add,AddChar.map_add_eq_mul]; rfl

def dilation (a : R) (f : Phase) : Phase where
  toFun x := f (a*x)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

theorem ph_dilation (f : Phase) (a x : R) : ph (dilation a f) x = ph f (a*x) := rfl

def dot (v : Digits m) : Phase where
  toFun x := ∑ i : Fin m, v i * x.coeff i.val
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

def fourier (v : Digits m) (x : R) :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (((∑ j : Fin m, (v j).val * (x.coeff j.val).val : ℕ) : ℂ)) / 3)

theorem fourier_eq (v : Digits m) (x : R) : fourier v x = ph (dot v) x := by
  have he := ZMod.stdAddChar_coe (N := 3)
    (↑(∑ j : Fin m, (v j).val * (x.coeff j.val).val : ℕ))
  rw [fourier,ph]
  have hh : (((↑(∑ j : Fin m, (v j).val * (x.coeff j.val).val : ℕ) : ℤ) : ZMod 3)) =
      dot v x := by simp [dot]
  rw [hh,Int.cast_natCast,Nat.cast_ofNat] at he
  exact he.symm

theorem by_basis (f : Phase) (hx : x ∈ V h) :
    dot (fun i : Fin h => f (X^i.val)) x = f x := by
  rcases vIff.mp hx with rfl | ht
  · simp
  have he : x = ∑ i : Fin h, C (x.coeff i.val) * X^i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j => C (x.coeff j) * X^j)]
    exact x.as_sum_range_C_mul_X_pow' ht
  conv_rhs => rw [he,map_sum]
  change ∑ i : Fin h, f (X^i.val)*x.coeff i.val = _
  apply sum_congr rfl
  intro i _
  have hc (c : ZMod 3) : f (C c * X^i.val) = f (X^i.val)*c := by
    have hh : C c * X^i.val = c.val • (X^i.val : R) := by
      rw [nsmul_eq_mul,← map_natCast (C : ZMod 3 →+* R),ZMod.natCast_zmod_val]
    rw [hh,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
  exact (hc _).symm

def allTwists (h k : ℕ) (Q : R) :=
  univ.biUnion fun v : Digits h => highTwist h k Q (ph (dot v))

theorem allTwists_card (hl : FixedHyp n k r h) (hQ : Q.Monic)
    (hsq : Squarefree Q) (hq : Q.natDegree ≤ 2*(n/3)) :
    (allTwists h k Q).card ≤ 3^(h+(n/3+46*(r*k))) := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun v _ =>
    highTwist_card hl hQ hsq hq (α := ph (dot v)) (fun _ _ => (ph_norm _ _).le))).trans ?_
  rw [smul_eq_mul,pow_add _ h,card_univ]
  simp [Digits,ZMod.card]

theorem off_all (f : Phase) (hz : z ∈ V Q.natDegree)
    (hn : z ∉ allTwists h k Q) :
    (3:ℝ)^(20*k)*‖twisted h Q (ph f) z‖ ≤ 3^h := by
  by_contra! hh
  let v := fun i : Fin h => f (X^i.val)
  have he : twisted h Q (ph (dot v)) z = twisted h Q (ph f) z := by
    refine sum_congr rfl fun x hx => ?_
    rw [ph,by_basis f hx]; rfl
  apply hn
  exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨hz,by rwa [he]⟩⟩

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Shift averaging and the single-character estimate.
-/

open Polynomial Finset EEJ FlatThree SliceShift
open scoped Classical
noncomputable section
namespace GenThree

variable {n k H A h r i j e : ℕ} {Q t : R}

theorem norm_box {g : R → ℂ} (h : ∀ x ∈ V H, ‖g x‖ ≤ 1) :
    ‖∑ x ∈ V H, g x‖ ≤ (3:ℝ)^H := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  simp [vCard]

theorem power_sum {Y : Type} {s : Finset Y} {f : Y → ℝ}
    (hs : s.card ≤ 3^i) (hf : ∀ y ∈ s, f y ≤ 3^j) (he : i+j ≤ e) :
    ∑ y ∈ s, f y ≤ 3^e := by
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (real_pow hs)
    (by positivity)).trans ((pow_add _ _ _).symm.le.trans (rPow he))

def shortSum (f : R → ℂ) (h : ℕ) (w : Pt) :=
  ∑ b ∈ V h, f (w.2+w.1*b)

theorem shifted_mem (hw : A+h ≤ H) {w : Pt} (hx : w ∈ sample A H Q)
    {b : R} (hb : b ∈ V h) : w.2+w.1*b ∈ V H :=
  vAdd (sample_info hx).2.1 (vMul (mMem.mp (sample_info hx).1).2.le hb hw)

theorem amplify_eq (hw : A+h ≤ H) (Q : R) (f : R → ℂ) :
    (((sample A H Q).card:ℂ) * 3^h)*(∑ x ∈ V H, f x) =
      3^H*∑ w ∈ sample A H Q, shortSum f h w := by
  have he (a : R) (ha : a ∈ muls A Q) :
      ∑ x ∈ V H, shortSum f h (a,x) = (3:ℂ)^h * ∑ x ∈ V H, f x := by
    unfold shortSum
    rw [sum_comm]
    have ht (b : R) (hb : b ∈ V h) : ∑ x ∈ V H, f (x+a*b) = ∑ x ∈ V H, f x :=
      sum_translate _ _ _ (fun _ hx => vAdd hx (vMul (mMem.mp (mem_filter.mp ha).1).2.le hb hw))
    rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,vCard,Nat.cast_pow,Nat.cast_ofNat]
  rw [sample_card,sample,sum_product,sum_congr rfl he,sum_const,nsmul_eq_mul]
  push_cast
  ring

theorem amplify (hs : Small n k) (hw : A+h ≤ H) (ha : A = 0 ∨ 100000*k ≤ A)
    (hA : A ≤ n) (hQ : Q ≠ 0) (hq : Q.natDegree ≤ 20*n) {f : R → ℂ}
    (ht : (3:ℝ)^(20*k) * (∑ w ∈ sample A H Q, ‖shortSum f h w‖) ≤ 3^(A+H+h+1)) :
    (3:ℝ)^(16*k)*‖∑ x ∈ V H, f x‖ ≤ 3^H := by
  have hl := sample_ge (H := H) hs ha hA hQ hq
  have he := congrArg norm (amplify_eq hw Q f)
  simp only [norm_mul,norm_pow,Complex.norm_natCast,show ‖(3:ℂ)‖ = 3 by norm_num] at he
  have h₁ : (3:ℝ)^(A-2*k+H+h) * ‖∑ x ∈ V H, f x‖ ≤
      3^H*∑ w ∈ sample A H Q, ‖shortSum f h w‖ := by
    rw [pow_add _ _ h]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity))
      (norm_nonneg _)).trans (he.le.trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        (by positivity)))
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 3^(A+H+h+1) by positivity)).mp
  rw [← mul_assoc,← pow_add,mul_comm _ ((3:ℝ)^H)]
  calc
    _ ≤ 3^(20*k+(A-2*k+H+h)) * ‖∑ x ∈ V H, f x‖ :=
      mul_le_mul_of_nonneg_right (rPow (by have := hs.big; omega)) (norm_nonneg _)
    _ ≤ _ := by
      rw [pow_add _ (20*k),mul_assoc]
      refine (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 3^(20*k))).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem amplified_split {f : R → ℂ} (hw : A+h ≤ H) (hg : 20*k ≤ A+H)
    (hf : ∀ x ∈ V H, ‖f x‖ ≤ 1)
    (T : Finset R) (t : R)
    (ht : ((sample A H Q).filter fun w => mark Q t w ∈ T).card ≤ 3^(A+H-20*k))
    (hb : ∀ w ∈ sample A H Q, mark Q t w ∉ T →
      (3:ℝ)^(20*k)*‖shortSum f h w‖ ≤ 3^h) :
    (3:ℝ)^(20*k) * (∑ w ∈ sample A H Q, ‖shortSum f h w‖) ≤ 3^(A+H+h+1) := by
  rw [mul_sum,← sum_filter_add_sum_filter_not (sample A H Q) (fun w => mark Q t w ∈ T)]
  apply le_trans _ (double_rPow (i := A+H+h) le_rfl)
  apply add_le_add
  · apply power_sum (j := 20*k+h) ht _ (by omega)
    intro w hx
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (norm_box fun b he =>
      hf _ (shifted_mem hw (mem_filter.mp hx).1 he)) (by positivity)
  · exact power_sum ((card_filter_le _ _).trans (sample_le _ _ _))
      (fun w hx => hb w (mem_filter.mp hx).1 (mem_filter.mp hx).2) le_rfl

def charLine (f : Phase) (Q t x : R) := ph f x * ((Jc (x+t) Q : ℝ) : ℂ)

theorem charLine_le (f : Phase) (Q t x : R) : ‖charLine f Q t x‖ ≤ 1 := by
  rw [charLine,norm_mul,ph_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact Jc_small _ _

theorem shifted_line (f : Phase) (hm : Q.Monic) (h : ℕ) (t : R)
    {w : Pt} (hw : w ∈ sample A H Q) :
    ‖shortSum (charLine f Q t) h w‖ ≤
      ‖twisted h Q (ph (dilation w.1 f)) (mark Q t w)‖ := by
  have he : shortSum (charLine f Q t) h w =
      (ph f w.2 * ((Jc w.1 Q : ℝ) : ℂ)) *
        twisted h Q (ph (dilation w.1 f)) (mark Q t w) := by
    rw [shortSum,twisted,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have hd : Q ∣ w.2+w.1*b+t-w.1*(mark Q t w+b) := by
      rw [show w.2+w.1*b+t-w.1*(mark Q t w+b) = w.2+t-w.1*mark Q t w by ring]
      exact (mark_ok hm t hw).2
    rw [charLine,ph_add,jc_mod hm.ne_zero hd,J_mul_left hm.ne_zero,Int.cast_mul,
      Complex.ofReal_mul,ph_dilation]
    ring
  rw [he,norm_mul,norm_mul,ph_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Jc_small _ _)

theorem twist_bound (hl : FixedHyp n k r h) (hm : Q.Monic) (hsq : Squarefree Q)
    (hq : Q.natDegree ≤ 2*(n/3)) (hw : A+h ≤ H) (ha : 100000*k ≤ A) (hA : A ≤ n)
    (hd : A+H ≤ Q.natDegree) (hi : h+(n/3+46*(r*k))+3+2*k+2*(20*k) ≤ A+H)
    (f : Phase) (t : R) :
    (3:ℝ)^(16*k)*‖∑ x ∈ V H, charLine f Q t x‖ ≤ 3^H := by
  apply amplify hl.small hw (.inr ha) hA hm.ne_zero (by omega)
  refine amplified_split hw (by omega) (fun _ _ => charLine_le _ _ _ _)
    (allTwists h k Q) t ?_ ?_
  · exact GenThree.incidence hl.small hm (.inr hd) (by omega) hA
      (fun w hw => mem_filter.mp hw) (allTwists_card hl hm hsq hq) (by omega)
  intro w hx hv
  exact (mul_le_mul_of_nonneg_left (shifted_line f hm h t hx)
    (by positivity)).trans (off_all _ (mark_ok hm t hx).1 hv)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Primitive polynomial orbits with a varying cube.  The Wronskian controls
the full modulus and the phase is constant on the orbit.
-/

open Polynomial Finset EEJ FlatThree SliceShift
open scoped Classical
noncomputable section
namespace GenThree

variable {n m h k r : ℕ} {P N E Q F L W x y z d : R}

theorem wr_common (a x y : R) : wr (a*x) (a*y) = a^2 * wr x y := by
  unfold wr
  rw [derivative_mul,derivative_mul]
  ring

theorem wr_move (N P u : R) : wr N (P+N*u^3) = wr N P := by
  unfold wr
  rw [derivative_add,derivative_mul,deriv_cube]
  ring

theorem wr_pellet (hm : F.Monic) (hc : IsCoprime N F) (hw : wr N F ≠ 0) :
    mu F = (pelletCoeff F (wr N F) : ℝ) * (Jc N F : ℝ) * (Jc F (wr N F) : ℝ) := by
  have h : Jc (wr N F) F = Jc N F * Jc (derivative F) F := by
    rw [wr,show N*derivative F-derivative N*F = N*derivative F+F*(-derivative N) by ring,
      J_add_mul hm.ne_zero,J_mul_left hm.ne_zero]
  have he : Jc (derivative F) F = Jc N F * (rho F (wr N F) * Jc F (wr N F)) := by
    rw [← J_recip hw hm.ne_zero,h,← mul_assoc,J_sq hm.ne_zero hc,one_mul]
  rw [plain_pellet hm,he,pelletCoeff]
  push_cast
  ring

theorem wr_phase (hn : N ≠ 0) (hc : IsCoprime N F) (hw : wr N F ≠ 0)
    (hm : F ∈ M n) (u : R) (hu : F+N*u^3 ∈ M n) :
    mu (F+N*u^3) =
      ((pelletCoeff F (wr N F) : ℝ) * (Jc N F : ℝ)) * (Jc (F+N*u^3) (wr N F) : ℝ) := by
  have ht := same_monic hu hm
  have he : Jc N (F+N*u^3) = Jc N F := by
    rw [J_recip hn (mMem.mp hu).1.ne_zero,J_add_mul hn,ht.rho_left,
      J_recip hn (mMem.mp hm).1.ne_zero]
  rw [wr_pellet (mMem.mp hu).1 (hc.symm.add_mul_left_left _).symm (by rwa [wr_move]),
    wr_move,he,pellet_same ht (show sameTop (wr N F) (wr N F) from ⟨rfl,rfl⟩)]

theorem cube_residue (hm : Q.Monic) (hs : Squarefree Q) (y : R) :
    ∃ x : R, Q ∣ y-x^3 := by
  let s := V Q.natDegree
  let f (x : R) := x^3 % Q
  have hi : Set.InjOn f (s : Set R) := by
    intro u hu v hv he
    apply sub_smol _ hu hv
    apply hs.isRadical 3
    rw [sub_pow_char]
    exact eq_mod_iff.mp he
  have h : s.image f = s := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun _ _ => vMod hm _) (card_image_of_injOn hi).symm.le
  obtain ⟨x,_,hx⟩ := mem_image.mp (show y % Q ∈ s.image f from h.symm ▸ vMod hm y)
  exact ⟨x,eq_mod_iff.mp hx.symm⟩

theorem cube_shift (hm : Q.Monic) (hs : Squarefree Q) (hc : IsCoprime Q N) (P : R) :
    ∃ t : R, Q ∣ P-N*t^3 := by
  obtain ⟨u,_,hu⟩ := residue_inverse hm hc P
  obtain ⟨t,ht⟩ := cube_residue hm hs u
  refine ⟨t,?_⟩
  rw [show P-N*t^3 = (P-N*u)+N*(u-t^3) by ring]
  exact dvd_add hu (dvd_mul_of_dvd_right ht _)

theorem translated_symb (hn : Q ≠ 0) {t : R} (ht : Q ∣ P-N*t^3) (x : R) :
    Jc (P+N*x^3) Q = Jc N Q * Jc (x+t) Q := by
  rw [jc_mod (b := N*(x+t)^3) hn (by
    rw [add_pow_char,show P+N*x^3-N*(x^3+t^3) = P-N*t^3 by ring]; exact ht),
    J_mul_left hn,Jcube hn]

theorem symbol_orbit (hm : Q.Monic) (hs : Squarefree Q) (hc : IsCoprime Q (N*E))
    (he : E ≠ 0) (F b : R) :
    ∃ (w : ℝ) (t : R), |w| ≤ 1 ∧ ∀ x : R,
      (Jc (F+N*(b+E*x)^3) (Q*E) : ℝ) = w * (Jc (x+t) Q : ℝ) := by
  obtain ⟨t,ht⟩ := cube_shift hm hs
    (hc.of_mul_right_left.mul_right (hc.of_mul_right_right.pow_right (n := 3))) (F+N*b^3)
  refine ⟨(Jc (N*E^3) Q : ℝ) * (Jc (F+N*b^3) E : ℝ),t,
    prod_small (Jc_small _ _) (Jc_small _ _),fun x => ?_⟩
  have h₁ : F+N*(b+E*x)^3 = F+N*b^3+N*E^3*x^3 := by rw [add_pow_char,mul_pow]; ring
  have h₂ : E ∣ F+N*b^3+N*E^3*x^3-(F+N*b^3) := ⟨N*E^2*x^3,by ring⟩
  rw [h₁,J_mul_right hm.ne_zero he,translated_symb hm.ne_zero ht,jc_mod he h₂]
  push_cast
  ring

theorem orbit_form (hn : N ≠ 0) (hcop : IsCoprime N F)
    (hF : F ∈ M n) (hw : wr N F = Q*E)
    (hm : Q.Monic) (hs : Squarefree Q) (hc : IsCoprime Q (N*E))
    (he : E ≠ 0) (b : R) :
    ∃ (w : ℝ) (t : R), |w| ≤ 1 ∧ ∀ x : R, F+N*(b+E*x)^3 ∈ M n →
      mu (F+N*(b+E*x)^3) = w * (Jc (x+t) Q : ℝ) := by
  obtain ⟨u,t,hu,h⟩ := symbol_orbit hm hs hc he F b
  have hne : wr N F ≠ 0 := hw.symm ▸ mul_ne_zero hm.ne_zero he
  refine ⟨_,t,prod_small (prod_small (pellet_le F (wr N F)) (Jc_small N F)) hu,?_⟩
  intro x hx
  rw [wr_phase hn hcop hne hF _ hx,hw,h]
  simp only [mul_assoc]

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Squarefree extraction for the two finite axes and summation of the
short congruence classes.
-/

open Polynomial EEJ FlatThree SliceShift
open Finset hiding gcd_mul_left'
open scoped Classical
noncomputable section
namespace GenThree

variable {m n k r H : ℕ} {a b Q E N F W s : R}

def rootSize (m : ℕ) := 3*((3*m+2)/2)
abbrev AxisRates (m r k : ℕ) := Rates (rootSize m) r k

theorem axis_slack (h : AxisRates m r k) : 200000*(r*k) ≤ m ∧ 1000000*k ≤ r*k := by
  have h₁ := h.slack
  have h₂ := Nat.mul_le_mul_right k h.huge
  have h₃ := h.small.big
  unfold rootSize at h₁
  omega

theorem single_estimate (h : AxisRates m r k) (hm : Q.Monic) (hs : Squarefree Q)
    (hq : 3*m ≤ Q.natDegree + 6000*k) (hu : Q.natDegree ≤ 3*m+1)
    (h₁ : H ≤ m) (h₂ : m ≤ H + 5000*k) (f : Phase) (t : R) :
    (3:ℝ)^(16*k)*‖∑ x ∈ V H, charLine f Q t x‖ ≤ 3^H := by
  obtain ⟨ha,hb⟩ := axis_slack h
  have hk := h.small.big
  exact twist_bound (A := m-1000*(r*k)) h.fixed hm hs (by unfold rootSize; omega)
    (by omega) (by omega) (by unfold rootSize; omega) (by omega) (by unfold rootSize; omega) f t

theorem repeated_dvd (hs : s^2 ∣ X*(a^3-X*b^3)) :
    s ∣ X^2 * (GCDMonoid.gcd a b)^9 := by
  have hd := wr_dvd hs X
  have hh : wr X (X*(a^3-X*b^3)) = -(X^2*b^3) := by
    unfold wr
    rw [derivative_mul,derivative_X,derivative_sub,deriv_cube,derivative_mul,derivative_X,deriv_cube]
    ring
  rw [hh,dvd_neg] at hd
  have he : s ∣ X^2*a^3 := by
    have h₁ : s ∣ X*(a^3-X*b^3) := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs
    rw [show (X:R)^2*a^3 = X*(X*(a^3-X*b^3))+X*(X^2*b^3) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right hd _)
  refine (dvd_gcd he hd).trans ((gcd_mul_left' _ _ _).dvd.trans (mul_dvd_mul_left _ ?_))
  rw [show 9 = 3 * 3 by decide,pow_mul]
  exact gcd_pow_left_dvd_pow_gcd.trans (pow_dvd_pow_of_dvd gcd_pow_right_dvd_pow_gcd _)

theorem square_cost (hg : (GCDMonoid.gcd a b).natDegree ≤ 100*k) (ha : a ≠ 0)
    (hd : W ∣ X*(a^3-X*b^3)) (hs : s^2 ∣ W) (hk : 10 ≤ k) :
    s.natDegree ≤ 901*k := by
  have hh := natDegree_le_of_dvd (repeated_dvd (hs.trans hd)) (mul_ne_zero
    (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (gcd_ne_zero_of_left ha)))
  exact hh.trans (natDegree_mul_le.trans (by rw [natDegree_X_pow,natDegree_pow]; omega))

theorem square_cut (hg : (GCDMonoid.gcd a b).natDegree ≤ 100*k) (ha : a ≠ 0)
    (hd : W ∣ X*(a^3-X*b^3)) (hw : W ≠ 0) (hn : N ≠ 0) (hl : N.natDegree ≤ 2)
    (hk : 10 ≤ k) :
    ∃ Q E : R, W = Q*E ∧ Q.Monic ∧ Squarefree Q ∧ IsCoprime Q (N*E) ∧
      E ≠ 0 ∧ E.natDegree ≤ 5000*k := by
  obtain ⟨s,v,hs,hv,he⟩ := square_part hw
  have hh := square_cost hg ha hd (show s^2 ∣ W from ⟨v,he⟩) hk
  obtain ⟨Q,c,hQ,hq,h₀,h₁,h₂,h₃⟩ := strip_coprime hv (mul_ne_zero hn hs.ne_zero)
  have hn' : c ≠ 0 := right_ne_zero_of_mul (h₃ ▸ hv.ne_zero : Q*c ≠ 0)
  refine ⟨Q,s^2*c,by rw [he,h₃]; ring,hQ,hq,
    h₀.of_mul_right_left.mul_right (h₀.of_mul_right_right.pow_right.mul_right h₁),
    mul_ne_zero (pow_ne_zero _ hs.ne_zero) hn',?_⟩
  rw [natDegree_mul hn hs.ne_zero] at h₂
  exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)

theorem sum_lift_general {D : Type} [AddCommMonoid D] (hn : a ≠ 0) (ha : a.natDegree ≤ H) (F : R → D) :
    ∑ u ∈ V H, F u = ∑ b ∈ V a.natDegree, ∑ c ∈ V (H-a.natDegree), F (b+a*c) := by
  let U := V a.natDegree ×ˢ V (H-a.natDegree)
  let L := fun u : Pt => u.1 + a*u.2
  have hi : Set.InjOn L (U : Set Pt) := by
    intro u hu v hv he
    have hb : u.1 = v.1 := by
      apply sub_smol (d := a) _ (mem_product.mp hu).1 (mem_product.mp hv).1
      exact ⟨v.2-u.2,by unfold L at he; linear_combination he⟩
    unfold L at he
    rw [hb] at he
    exact Prod.ext hb (mul_left_cancel₀ hn (add_left_cancel he))
  have he : U.image L = V H := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
    · exact fun u hu => vLift (mem_product.mp hu).1 ha (mem_product.mp hu).2
    · rw [card_image_of_injOn hi]
      unfold U
      rw [card_product,vCard,vCard,vCard,← pow_add,Nat.add_sub_of_le ha]
  rw [← he,sum_image hi]
  unfold U L
  rw [sum_product]

def orb (F N : R) (f : Phase) (u : R) := ph f u * (mu (F+N*u^3) : ℂ)

theorem orbit_sum (h : AxisRates m r k) (hn : N ≠ 0) (hcop : IsCoprime N F)
    (hF : F ∈ M n) (hw : wr N F = Q*E)
    (hm : Q.Monic) (hs : Squarefree Q) (hc : IsCoprime Q (N*E))
    (he : E ≠ 0) (hl : E.natDegree ≤ 5000*k)
    (hq : 3*m ≤ Q.natDegree + 6000*k) (hu : Q.natDegree ≤ 3*m+1)
    (hv : ∀ u ∈ V m, F+N*u^3 ∈ M n) (f : Phase) :
    (3:ℝ)^(16*k)*‖∑ u ∈ V m, orb F N f u‖ ≤ 3^m := by
  obtain ⟨h₁,h₂⟩ := axis_slack h
  have ht : E.natDegree ≤ m := by omega
  rw [sum_lift_general he ht]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : (0:ℝ) ≤ 3^(16*k))).trans ?_
  rw [mul_sum]
  refine power_sum (j := m-E.natDegree) (vCard _).le ?_ (by omega)
  intro b hb
  obtain ⟨w,t,hw',he'⟩ := orbit_form hn hcop hF hw hm hs hc he b
  have heq : (∑ x ∈ V (m-E.natDegree), orb F N f (b+E*x)) =
      (ph f b * (w:ℂ)) * ∑ x ∈ V (m-E.natDegree), charLine (dilation E f) Q t x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [orb,ph_add,he' x (hv _ (vLift hb ht hx)),Complex.ofReal_mul,charLine,ph_dilation]
    ring
  rw [heq,norm_mul,norm_mul,ph_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hw')
    (by positivity)).trans (single_estimate h hm hs hq hu (Nat.sub_le _ _) (by omega) _ _)

theorem primitive_axis (h : AxisRates m r k) (hn : N ≠ 0) (hcop : IsCoprime N F)
    (hl : N.natDegree ≤ 2) (hF : F ∈ M n)
    (ha : a ≠ 0) (hg : (GCDMonoid.gcd a b).natDegree ≤ 100*k)
    (hd : wr N F ∣ X*(a^3-X*b^3))
    (hq : 3*m ≤ (wr N F).natDegree + 100*k) (hu : (wr N F).natDegree ≤ 3*m+1)
    (hv : ∀ u ∈ V m, F+N*u^3 ∈ M n) (f : Phase) :
    (3:ℝ)^(16*k)*‖∑ u ∈ V m, orb F N f u‖ ≤ 3^m := by
  obtain ⟨h₁,h₂⟩ := axis_slack h
  have hk := h.small.big
  have hw : wr N F ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hq
    omega
  obtain ⟨Q,E,h₀,hm,hs,hc,he,hE⟩ := square_cut hg ha hd hw hn hl hk
  rw [h₀,natDegree_mul hm.ne_zero he] at hq hu
  refine orbit_sum h hn hcop hF h₀ hm hs hc he hE (by omega) ?_ hv f
  omega

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Both nonzero-axis estimates, including the exceptional residue at T=0.
-/

open Polynomial EEJ FlatThree SliceShift Finset
open scoped Classical
noncomputable section
namespace GenThree

variable {m k r : ℕ} {x y w : R}

def alongX (m : ℕ) (w y : R) (v : Digits m) :=
  ‖∑ x ∈ M m, (mu (axis x w y) : ℂ)*fourier v (x-X^m)‖

def alongY (m : ℕ) (w x : R) (v : Digits m) :=
  ‖∑ y ∈ V m, (mu (axis x w y) : ℂ)*fourier v y‖

theorem X_triv (w y : R) (v : Digits m) : alongX m w y v ≤ (3:ℝ)^m := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 ?_).trans (by simp [mCard])
  intro u _
  rw [norm_mul,fourier_eq,ph_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact mu_le _

theorem Y_triv (w x : R) (v : Digits m) : alongY m w x v ≤ (3:ℝ)^m := by
  refine norm_box fun u _ => ?_
  rw [norm_mul,fourier_eq,ph_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact mu_le _

theorem monic_shift (m : ℕ) (f : R → ℂ) :
    ∑ x ∈ M m, f x = ∑ u ∈ V m, f (X^m+u) := by
  have hi : Function.Injective (fun u : R => X^m+u) := fun _ _ => add_left_cancel
  have he : (V m).image (fun u => X^m+u) = M m := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ hu =>
      mAdd (mMem.mpr ⟨monic_X_pow _,natDegree_X_pow _⟩) hu)) ?_
    rw [card_image_of_injective _ hi,vCard,mCard]
  rw [← he,sum_image hi.injOn]

theorem X_orbit (w y : R) (v : Digits m) : alongX m w y v =
    ‖∑ u ∈ V m, orb (axis (X^m) w y) 1 (dot v) u‖ := by
  rw [alongX,monic_shift]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [fourier_eq,add_sub_cancel_left,orb,one_mul,mul_comm]
  rw [show axis (X^m+u) w y = axis (X^m) w y + u^3 by unfold axis; rw [add_pow_char]; ring]

theorem Y_orbit (w x : R) (v : Digits m) : alongY m w x v =
    ‖∑ u ∈ V m, orb (x^3+X*w^3) (X^2) (dot v) u‖ := by
  rw [alongY]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [fourier_eq,mul_comm]; rfl

theorem W_degree (hw : w ∈ V m) (hy : y ∈ V m) (hn : y ≠ 0) :
    3*y.natDegree ≤ (w^3-X*y^3).natDegree ∧ (w^3-X*y^3).natDegree ≤ 3*m := by
  have hd : (X*y^3).natDegree = 1+3*y.natDegree := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero _ hn),natDegree_X,natDegree_pow,mul_comm]
  have hv : (w^3).natDegree = 3*w.natDegree := by rw [natDegree_pow,mul_comm]
  have := vLt hy hn
  have := vLe hw
  rcases lt_or_gt_of_ne (show (w^3).natDegree ≠ (X*y^3).natDegree by omega) with h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt h]; omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt h]; omega

theorem X_axis (h : AxisRates m r k) (hw : w ∈ V m) (hw' : w ≠ 0)
    (hy : y ∈ V m) (hd : y ∉ V (m-30*k))
    (hg : (GCDMonoid.gcd w y).natDegree ≤ 100*k) (v : Digits m) :
    3^(16*k)*alongX m w y v ≤ (3:ℝ)^m := by
  have hx : (X^m:R) ∈ M m := mMem.mpr ⟨monic_X_pow _,natDegree_X_pow _⟩
  have he : wr 1 (axis (X^m) w y) = w^3-X*y^3 := by rw [wr,axis_deriv,derivative_one]; ring
  have hn : y ≠ 0 := fun hh => hd (hh.symm ▸ vZero _)
  have h₁ := W_degree hw hy hn
  have h₂ : m-30*k ≤ y.natDegree := le_of_not_gt fun he => hd (vIff.mpr (.inr he))
  rw [X_orbit]
  refine primitive_axis h one_ne_zero isCoprime_one_left (by simp) (axis_mem hx hw hy) hw' hg
    (by rw [he]; exact dvd_mul_left _ _) (by rw [he]; omega) (by rw [he]; omega) ?_ (dot v)
  intro u hu
  rw [one_mul,show axis (X^m) w y + u^3 = axis (X^m+u) w y by unfold axis; rw [add_pow_char]; ring]
  exact axis_mem (mAdd hx hu) hw hy

theorem Y_center (hx : x ∈ M m) (hw : w ∈ V m) : x^3+X*w^3 ∈ M (3*m) := by
  simpa [axis] using axis_mem hx hw (vZero m)

theorem Y_wr (x w : R) : wr (X^2) (x^3+X*w^3) = X*(x^3-X*w^3) := by
  have h3 : (3:R) = 0 := by simpa using CharP.cast_eq_zero R 3
  rw [wr,derivative_add,deriv_cube,derivative_mul,derivative_X,deriv_cube,
    pow_two,derivative_mul,derivative_X]
  linear_combination -(X*x^3)*h3

theorem Y_wr_deg (hx : x ∈ M m) (hw : w ∈ V m) :
    (X*(x^3-X*w^3)).natDegree = 3*m+1 := by
  have hw' : -w ∈ V m := by simpa using vSub (vZero m) hw
  have ht : x^3-X*w^3 ∈ M (3*m) := by
    simpa [show (-w)^3 = -(w^3) by ring,sub_eq_add_neg] using Y_center hx hw'
  rw [natDegree_mul X_ne_zero (mMem.mp ht).1.ne_zero,natDegree_X,(mMem.mp ht).2,add_comm]

theorem Y_unit (h : AxisRates m r k) (hx : x ∈ M m) (hw : w ∈ V m)
    (hu : ¬ X ∣ x) (hg : (GCDMonoid.gcd x w).natDegree ≤ 100*k) (v : Digits m) :
    3^(16*k)*alongY m w x v ≤ (3:ℝ)^m := by
  have hc := (irreducible_X.coprime_iff_not_dvd.mpr hu).pow_right (n := 3)
  rw [Y_orbit]
  exact primitive_axis h (pow_ne_zero _ X_ne_zero) ((hc.add_mul_left_right _).pow_left)
    (by rw [natDegree_X_pow]) (Y_center hx hw) (mMem.mp hx).1.ne_zero hg
    (by rw [Y_wr]) (by rw [Y_wr,Y_wr_deg hx hw]; omega) (by rw [Y_wr,Y_wr_deg hx hw])
    (fun _ hy => axis_mem hx hw hy) _

theorem Y_zero (hu : X ∣ x) (hv : X ∣ w) (v : Digits m) : alongY m w x v = 0 := by
  have he (y : R) : mu (axis x w y) = 0 := by
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    have hd : (X:R)^2 ∣ axis x w y := ⟨X*a^3+X^2*b^3+y^3,by rw [axis,ha,hb]; ring⟩
    have hs : ¬Squarefree (axis x w y) := fun h => irreducible_X.not_isUnit
      (h X (by rw [← pow_two]; exact hd))
    rw [mu_sf,ite_eq_right hs]
  simp [alongY,he]

theorem Y_div (h : AxisRates m r k) (hx : x ∈ M m) (hw : w ∈ V m)
    (hu : X ∣ x) (hv : ¬ X ∣ w)
    (hg : (GCDMonoid.gcd x w).natDegree ≤ 100*k) (v : Digits m) :
    3^(16*k)*alongY m w x v ≤ (3:ℝ)^m := by
  obtain ⟨a,ha⟩ := hu
  let F := w^3 + X*(X*a^3)
  have hf : x^3+X*w^3 = X*F := by unfold F; rw [ha]; ring
  have hc : IsCoprime X F :=
    (irreducible_X.coprime_iff_not_dvd.mpr hv).pow_right.add_mul_left_right _
  have hm : (X:R) ∈ M 1 := mMem.mpr ⟨monic_X,natDegree_X⟩
  have step {y : R} (hy : X*y ∈ M (3*m)) : y ∈ M (3*m-1) := by
    have ht := mDiv hy hm (dvd_mul_right _ _)
    have hh : X*y / X = y := mul_left_cancel₀ X_ne_zero (EuclideanDomain.mul_div_cancel' X_ne_zero (dvd_mul_right _ _))
    rwa [hh] at ht
  have he : ∀ u ∈ V m, F+X*u^3 ∈ M (3*m-1) := by
    intro u hu
    apply step
    rw [mul_add,← hf,← mul_assoc,← pow_two]
    exact axis_mem hx hw hu
  have h₁ : X*(x^3-X*w^3) = X^2*wr X F := by
    rw [← Y_wr,hf]
    simpa only [pow_two] using wr_common X X F
  have hd := Y_wr_deg hx hw
  rw [h₁] at hd
  have hw' : wr X F ≠ 0 := by
    intro hz
    rw [hz,mul_zero,natDegree_zero] at hd
    omega
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hw',natDegree_X_pow] at hd
  have hh := primitive_axis h X_ne_zero hc (by rw [natDegree_X]; decide)
    (step (hf ▸ Y_center hx hw)) (mMem.mp hx).1.ne_zero hg (by rw [h₁]; exact dvd_mul_left _ _)
    (by have := h.small.big; omega) (by omega) he (dot v)
  have hp : (∑ u ∈ V m, orb (x^3+X*w^3) (X^2) (dot v) u) =
      -(∑ u ∈ V m, orb F X (dot v) u) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [orb,orb,hf,show X*F+X^2*u^3 = X*(F+X*u^3) by ring,mu_cop monic_X
      (mMem.mp (he _ hu)).1 (hc.add_mul_left_right _),mu_prime monic_X irreducible_X]
    push_cast
    ring
  rwa [Y_orbit,hp,norm_neg]

theorem Y_axis (h : AxisRates m r k) (hx : x ∈ M m) (hw : w ∈ V m)
    (hg : (GCDMonoid.gcd x w).natDegree ≤ 100*k) (v : Digits m) :
    3^(16*k)*alongY m w x v ≤ (3:ℝ)^m := by
  by_cases hu : X ∣ x
  · by_cases hv : X ∣ w
    · rw [Y_zero hu hv,mul_zero]; positivity
    exact Y_div h hx hw hu hv hg v
  exact Y_unit h hx hw hu hg v

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Summing the two sets of exceptional coordinates and choosing uniform rates.
-/

open Polynomial EEJ FlatThree SliceShift
open Finset
open scoped Classical
noncomputable section
namespace GenThree

variable {m k r : ℕ} {w : R} {S : Finset R} {ε : ℝ}

theorem axis_sum (h : AxisRates m r k) (hw : w ∈ V m) (hn : w ≠ 0)
    (hs : S ⊆ V (m+1)) (hc : S.card ≤ 3^m) (f : R → ℝ)
    (ht : ∀ u ∈ S, f u ≤ 3^m)
    (hg : ∀ u ∈ S, u ∉ V (m-30*k) → (GCDMonoid.gcd w u).natDegree ≤ 100*k →
      3^(16*k)*f u ≤ 3^m) : ∑ u ∈ S, f u ≤ 3^(2*m-15*k) := by
  have hk := h.small.big
  obtain ⟨h₁,h₂⟩ := axis_slack h
  let P := fun u => u ∈ V (m-30*k)
  let Q := fun u => 100*k < (GCDMonoid.gcd w u).natDegree
  have hp : (S.filter P).card ≤ 3^(m-30*k) :=
    (card_le_card (fun _ hx => (mem_filter.mp hx).2 : S.filter P ⊆ V (m-30*k))).trans_eq (vCard _)
  have hq : (S.filter Q).card ≤ 3^(m+1-99*k) :=
    big_gcd h.small hn (by have := vLe hw; unfold rootSize; omega) (by omega)
      ((filter_subset _ _).trans hs) (fun _ hh => (mem_filter.mp hh).2)
  have hbad := (count_or S P Q).trans
    ((Nat.add_le_add hp hq).trans (add_npow (t := m-20*k) (by omega) (by omega)))
  rw [← sum_filter_add_sum_filter_not S (fun u => P u ∨ Q u)]
  refine (add_le_add (power_sum (e := 2*m-16*k) hbad (fun u hu =>
    ht _ (mem_filter.mp hu).1) (by omega)) ?_).trans (double_rPow (by omega))
  apply power_sum (j := m-16*k) ((card_filter_le _ _).trans hc) _ (by omega)
  intro u hu
  obtain ⟨hs,hb⟩ := mem_filter.mp hu
  have hx := hg u hs (fun hp => hb (.inl hp)) (le_of_not_gt fun hq => hb (.inr hq))
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^(16*k))).mp
  rw [← pow_add,Nat.add_sub_of_le (show 16*k ≤ m by omega)]
  exact hx

def both (m : ℕ) (w : R) (u v : R → Digits m) :=
  (∑ y ∈ V m, alongX m w y (v y)) + (∑ x ∈ M m, alongY m w x (u x))

theorem both_at (h : AxisRates m r k) (hw : w ∈ V m) (hn : w ≠ 0)
    (u v : R → Digits m) : both m w u v ≤ 3^(2*m-10*k) := by
  have h₁ := h.small.big
  obtain ⟨h₂,h₃⟩ := axis_slack h
  have hX := axis_sum h hw hn (fun _ hx => vMono hx (Nat.le_succ _)) (vCard m).le
    (fun y => alongX m w y (v y)) (fun y _ => X_triv _ _ _)
    (fun _ hy hd hg => X_axis h hw hn hy hd hg _)
  have hY := axis_sum h hw hn (fun _ hx => vOfLe (mMem.mp hx).2.le) (mCard m).le
    (fun x => alongY m w x (u x)) (fun x _ => Y_triv _ _ _)
    (fun x hx _ hg => Y_axis h hx hw (by rwa [gcd_comm]) _)
  exact (add_le_add hX hY).trans (double_rPow (by omega))

theorem axes_result (he : 0 < ε) :
    ∃ (c : ℝ) (m₀ : ℕ), 0 < c ∧ ∀ m ≥ m₀, spec ε m ∧
      ∀ w ∈ V m, w ≠ 0 → ∀ u v : R → Digits m,
        both m w u v ≤ 1 * (3:ℝ)^((2-c)*(m:ℝ)) := by
  obtain ⟨K,hK⟩ := spectrum he
  obtain ⟨ν,L,hν,hL⟩ := rate_choice 1000000 le_rfl
  refine ⟨ν,K+L,hν,fun m hm => ⟨hK m (by omega),?_⟩⟩
  have hh : m ≤ rootSize m := by unfold rootSize; omega
  obtain ⟨k,hk,hr⟩ := hL (rootSize m) (by omega)
  intro w hw hn u v
  refine (both_at hk hw hn u v).trans ?_
  rw [one_mul,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  obtain ⟨h₂,h₃⟩ := axis_slack hk
  have h₄ := (mul_le_mul_of_nonneg_left
    (show (m:ℝ) ≤ rootSize m by exact_mod_cast hh) hν.le).trans hr
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

end GenThree
end
end
