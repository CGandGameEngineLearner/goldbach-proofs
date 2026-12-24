import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Fin.Basic

/- Antimagic labelling with an odd prime-power cycle factor.
   The graph theorem is due to Hefetz, Saluz and Tran (JGT, 2010).
   We first extract the multiplicity of the conjugation map over the
   integers. Only the resulting orbit sum is tested in characteristic p.
   The degree argument uses alternating determinants directly. -/


noncomputable section
namespace OddFactor
open Finset Equiv Matrix
def delta {n : ℕ} {R : Type} [CommRing R] (x : Fin n → R) := (Matrix.vandermonde x).det
def alternating {n : ℕ} {R : Type} [CommRing R] (s : Equiv.Perm (Fin n)) (x b : Fin n → R) :=
  ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : R) *
    delta (fun i => x (π i) + x (π (s i)) + b i)
def orbitSet {n : ℕ} (s : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.image fun π : Equiv.Perm (Fin n) => π * s * π⁻¹
def total {n : ℕ} {R : Type} [CommRing R] (s : Equiv.Perm (Fin n)) (x : Fin n → R) :=
  ∑ t ∈ orbitSet s, delta (fun i => x i + x (t i))

def Labels : Prop := ∀ (p k : ℕ) [Fact p.Prime], Odd p → 1 ≤ k →
  ∀ b : Fin (p ^ (k-1)) × Fin p → ℕ,
  ∃ f : (Fin (p ^ (k-1)) × Fin p) → ℕ,
    Set.BijOn f Set.univ (Set.Icc 1 (p ^ k)) ∧
    Function.Injective (fun i => f i + f (i.1, i.2 + 1) + b i)

lemma delta_perm {n : ℕ} {R : Type} [CommRing R] (x : Fin n → R) (π : Equiv.Perm (Fin n)) :
    delta (fun i => x (π i)) = ((Equiv.Perm.sign π : ℤ) : R) * delta x := by
  have h : vandermonde (fun i => x (π i)) = (vandermonde x).submatrix π id := rfl
  rw [delta,h,Matrix.det_permute,delta]
end OddFactor
end


noncomputable section
namespace OddFactor
open Equiv Matrix Finset
namespace Expansion
variable {n : ℕ} {R : Type} [CommRing R]

private def weight (a : Fin n → ℕ) := ∑ i, a i

/-- Distinct exponents with total degree no larger than the Vandermonde
degree must be a reordering of the Vandermonde exponents. -/
private lemma exponents {a : Fin n → ℕ} (ha : Function.Injective a)
    (le : weight a ≤ weight (@Fin.val n)) :
    weight a = weight (@Fin.val n) ∧ ∃ p : Perm (Fin n), ∀ i, a i = (p i).val := by
  let S := univ.image a
  have size : S.card = n := by
    rw [show S = univ.image a from rfl, card_image_of_injective _ ha, card_univ,
      Fintype.card_fin]
  let e := S.orderEmbOfFin size
  have inc (i : Fin n) : i.val ≤ e i := by
    obtain ⟨j,hj⟩ := i
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have low : j < n := by omega
      have h : e ⟨j,low⟩ < e ⟨j+1,hj⟩ := e.strictMono (show (⟨j,low⟩ : Fin n) < ⟨j+1,hj⟩ from Nat.lt_succ_self j)
      exact Nat.succ_le_of_lt ((ih low).trans_lt h)
  have image : univ.image e = S := S.image_orderEmbOfFin_univ size
  have same : weight a = weight e := by
    have one : (∑ j ∈ S, j) = weight a := sum_image ha.injOn
    have two : (∑ j ∈ univ.image e, j) = weight e := sum_image e.injective.injOn
    rw [image] at two
    exact one.symm.trans two
  have perfect (i : Fin n) : i.val = e i := by
    by_contra ne
    have strict : weight (@Fin.val n) < weight e :=
      sum_lt_sum (fun j _ => inc j) ⟨i,mem_univ _,lt_of_le_of_ne (inc i) ne⟩
    exact (not_lt_of_ge (same ▸ le)) strict
  have bound (i : Fin n) : a i < n := by
    have m : a i ∈ S := mem_image_of_mem a (mem_univ i)
    rw [← image] at m
    obtain ⟨j,_,h⟩ := mem_image.mp m
    rw [← h, ← perfect j]
    exact j.isLt
  let f : Fin n → Fin n := fun i => ⟨a i,bound i⟩
  have inj : Function.Injective f := fun _ _ h => ha (congrArg Fin.val h)
  exact ⟨le_antisymm le (same.symm ▸ (show weight (@Fin.val n) ≤ weight e from
    sum_le_sum (fun i _ => inc i))), Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun _ => rfl⟩

private def raiseAt (a : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  fun j => a j + if i = j then 1 else 0

private lemma wt_raise (a : Fin n → ℕ) (i : Fin n) :
    weight (raiseAt a i) = weight a + 1 := by
  unfold weight raiseAt
  rw [sum_add_distrib, Fintype.sum_ite_eq i (fun _ => (1:ℕ))]

private def powers (x : Fin n → R) (a : Fin n → ℕ) := ∏ j, x j ^ a j

private lemma powers_raise (x : Fin n → R) (a : Fin n → ℕ) (i : Fin n) :
    powers x (raiseAt a i) = powers x a * x i := by
  simp only [powers, raiseAt, pow_add, prod_mul_distrib]
  congr 1
  rw [← Fintype.prod_ite_eq i x]
  exact prod_congr rfl fun j _ => by split <;> simp_all

private def expansion (s t : Perm (Fin n)) (a q : Fin n → ℕ) (x b : Fin n → R) : R :=
  ∑ π : Perm (Fin n), ((Perm.sign π : ℤ) : R) * powers (fun i => x (π i)) a *
    powers (fun i => x (π (t i)) + x (π (s (t i))) + b (t i)) q

private lemma expansion_zero (s t : Perm (Fin n)) (a : Fin n → ℕ) (x b : Fin n → R) :
    expansion s t a 0 x b = (Matrix.of fun i j => x i ^ a j).det := by
  rw [det_apply']
  simp [expansion,powers]

private lemma expansion_raise (s t : Perm (Fin n)) (a q : Fin n → ℕ)
    (i : Fin n) (x b : Fin n → R) :
    expansion s t a (raiseAt q i) x b =
    expansion s t (raiseAt a (t i)) q x b + expansion s t (raiseAt a (s (t i))) q x b +
    b (t i) * expansion s t a q x b := by
  unfold expansion
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun π _ => ?_
  simp only [powers_raise]
  ring

/-- For a fixed permutation in the determinant expansion, separate the
powers of the original variables from the powers of affine forms. A
term of smaller total degree vanishes. In top degree the multiplier is
independent of both the variables and the constant terms. -/
private lemma expansion_degree (s t : Perm (Fin n)) (k : ℕ) (a q : Fin n → ℕ)
    (hk : weight q = k) (h : weight a + weight q ≤ weight (@Fin.val n)) :
    ∃ c : R, (weight a + weight q < weight (@Fin.val n) → c = 0) ∧
      ∀ x b : Fin n → R, expansion s t a q x b = c * delta x := by
  induction k generalizing a q with
  | zero =>
    have qz : q = 0 := funext fun i => (sum_eq_zero_iff.mp hk) i (mem_univ i)
    subst q
    by_cases inj : Function.Injective a
    · obtain ⟨he,p,hp⟩ := exponents inj (by omega)
      refine ⟨((Perm.sign p : ℤ) : R), fun _ => by omega, ?_⟩
      intro x b
      rw [expansion_zero,delta, ← det_permute' p]
      congr 1
      ext i j
      simp only [of_apply,submatrix_apply,vandermonde_apply,id_eq,hp]
    · unfold Function.Injective at inj
      push Not at inj
      obtain ⟨i,j,eq,ne⟩ := inj
      refine ⟨0,fun _ => rfl,?_⟩
      intro x b
      rw [zero_mul,expansion_zero]
      exact det_zero_of_column_eq ne (fun z => by simp only [of_apply,eq])
  | succ k ih =>
    obtain ⟨i,hi⟩ : ∃ i, q i ≠ 0 := by
      by_contra! no
      have : weight q = 0 := sum_eq_zero fun j _ => no j
      omega
    let r := fun j => q j - if i = j then 1 else 0
    have eq : q = raiseAt r i := by
      funext j
      simp only [r,raiseAt]
      split <;> subst_vars <;> omega
    rw [eq,wt_raise] at h hk ⊢
    have rk : weight r = k := by omega
    have one : weight (raiseAt a (t i)) + weight r ≤ weight (@Fin.val n) := by
      rw [wt_raise]; omega
    have two : weight (raiseAt a (s (t i))) + weight r ≤ weight (@Fin.val n) := by
      rw [wt_raise]; omega
    have three : weight a + weight r < weight (@Fin.val n) := by omega
    obtain ⟨c₁,low₁,eval₁⟩ := ih _ _ rk one
    obtain ⟨c₂,low₂,eval₂⟩ := ih _ _ rk two
    obtain ⟨c₃,low₃,eval₃⟩ := ih _ _ rk three.le
    refine ⟨c₁+c₂,?_,?_⟩
    · intro less
      rw [low₁ (by rw [wt_raise]; omega),low₂ (by rw [wt_raise]; omega),add_zero]
    · intro x b
      rw [expansion_raise,eval₁,eval₂,eval₃, low₃ three,zero_mul,mul_zero,add_zero,add_mul]

private lemma expanded (s : Perm (Fin n)) (x b : Fin n → R) :
    alternating s x b = ∑ t : Perm (Fin n), ((Perm.sign t : ℤ) : R) *
      expansion s t 0 Fin.val x b := by
  unfold alternating delta expansion
  simp only [det_apply', vandermonde_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun π _ => ?_
  simp only [powers,Pi.zero_apply,pow_zero,prod_const_one,mul_one]
  ring

end Expansion

open Expansion in
theorem altIdentity {n : ℕ} {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (s : Perm (Fin n)) (x y b : Fin n → R) :
    alternating s x b * delta y = alternating s y 0 * delta x := by
  rw [expanded,expanded,sum_mul,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨c,_,h⟩ := expansion_degree (R:=R) s t _ 0 Fin.val rfl (by simp [weight])
  rw [h,h]
  ring
end OddFactor
end


noncomputable section
namespace OddFactor
open Finset Equiv
open Matrix hiding mul_inv_rev
open scoped Classical
variable {n : ℕ} {K : Type} [Field K]

/-- The translations of the field, transported to the index set. -/
private def shift (e : Fin n ≃ K) (a : K) : Equiv.Perm (Fin n) :=
  (e.trans (Equiv.addRight a)).trans e.symm

private lemma shift_apply (e : Fin n ≃ K) (a : K) (i : Fin n) :
    e (shift e a i) = e i + a := by
  change e (e.symm (e i + a)) = _
  rw [e.apply_symm_apply]

private lemma shift_inj (e : Fin n ≃ K) : Function.Injective (shift e) := by
  intro a b h
  have H := congrArg (fun r : Equiv.Perm (Fin n) => e (r (e.symm 0))) h
  simpa only [shift_apply,e.apply_symm_apply,zero_add] using H

private lemma shift_zero (e : Fin n ≃ K) : shift e 0 = 1 := by
  apply Equiv.ext
  intro i
  exact e.injective (by rw [shift_apply,add_zero];rfl)

private lemma shift_add (e : Fin n ≃ K) (a b : K) :
    shift e (a+b) = shift e a * shift e b := by
  apply Equiv.ext
  intro i
  apply e.injective
  rw [Perm.mul_apply,shift_apply,shift_apply,shift_apply]
  ac_rfl

private def move (e : Fin n ≃ K) (a : K) (t : Equiv.Perm (Fin n)) :=
  shift e a * t * (shift e a)⁻¹

private lemma move_zero (e : Fin n ≃ K) (t : Equiv.Perm (Fin n)) : move e 0 t = t := by
  simp [move,shift_zero]

private lemma move_add (e : Fin n ≃ K) (a b : K) (t : Equiv.Perm (Fin n)) :
    move e (a+b) t = move e a (move e b t) := by
  simp only [move,shift_add,mul_inv_rev,mul_assoc]

private lemma move_shift (e : Fin n ≃ K) (a b : K) :
    move e a (shift e b) = shift e b := by
  rw [move,← shift_add,add_comm,shift_add,mul_assoc,mul_inv_cancel,mul_one]

private lemma move_apply (e : Fin n ≃ K) (a : K) (t : Equiv.Perm (Fin n)) (i : Fin n) :
    move e a t (shift e a i) = shift e a (t i) := by
  have eq : move e a t * shift e a = shift e a * t := by
    rw [move,mul_assoc,inv_mul_cancel,mul_one]
  exact congrArg (fun u : Equiv.Perm (Fin n) => u i) eq

private lemma move_mem {s t : Equiv.Perm (Fin n)} (h : t ∈ orbitSet s)
    (e : Fin n ≃ K) (a : K) : move e a t ∈ orbitSet s := by
  obtain ⟨r,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨shift e a * r,mem_univ _,by simp only [move,mul_inv_rev,mul_assoc]⟩

private def term (e : Fin n ≃ K) (t : Equiv.Perm (Fin n)) : K :=
  delta (fun i => e i + e (t i))

private lemma delta_add (x : Fin n → K) (a : K) :
    delta (fun i => x i + a) = delta x := Matrix.det_vandermonde_add x a

/-- Translation preserves the Vandermonde on the original labels. Its
nonvanishing forces the permutation sign in K to be one. -/
private lemma shift_sign (e : Fin n ≃ K) (a : K) :
    ((Perm.sign (shift e a) : ℤ) : K) = 1 := by
  have ne : delta e ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr e.injective
  apply mul_right_cancel₀ ne
  rw [← delta_perm,one_mul]
  simp only [shift_apply]
  exact delta_add e a

private lemma term_move (e : Fin n ≃ K) (a : K) (t : Equiv.Perm (Fin n)) :
    term e (move e a t) = term e t := by
  have h := delta_perm (fun i => e i + e (move e a t i)) (shift e a)
  rw [shift_sign,one_mul] at h
  have eq : (fun i => e (shift e a i) + e (move e a t (shift e a i))) =
      (fun i => e i + e (t i) + (a+a)) := by
    funext i
    rw [move_apply,shift_apply,shift_apply]
    ac_rfl
  rw [eq,delta_add (fun i => e i + e (t i))] at h
  exact h.symm

/-- Commuting with every translation determines the permutation from
its value at zero. -/
private lemma fixed_shift (e : Fin n ≃ K) {t : Equiv.Perm (Fin n)}
    (fixed : ∀ a, move e a t = t) : t = shift e (e (t (e.symm 0))) := by
  apply Equiv.ext
  intro i
  have spec := move_apply e (e i) t (e.symm 0)
  have step : shift e (e i) (e.symm 0) = i := by
    apply e.injective
    rw [shift_apply,e.apply_symm_apply,zero_add]
  rw [fixed,step] at spec
  apply e.injective
  rw [spec,shift_apply,shift_apply,add_comm]

private lemma orbit_ne_one (e : Fin n ≃ K) {s t : Equiv.Perm (Fin n)}
    (trans : ∀ i, e (s i) = e i + 1) (h : t ∈ orbitSet s) : t ≠ 1 := by
  obtain ⟨r,_,rfl⟩ := mem_image.mp h
  intro eq
  have one : s = 1 := by
    apply mul_left_cancel (a:=r)
    rw [mul_one]
    simpa using (mul_inv_eq_iff_eq_mul.mp eq)
  have bad := trans (e.symm 0)
  simp [one] at bad

private lemma shift_mem (e : Fin n ≃ K) {s : Equiv.Perm (Fin n)}
    (trans : ∀ i, e (s i) = e i + 1) {a : K} (ne : a ≠ 0) :
    shift e a ∈ orbitSet s := by
  let r : Equiv.Perm (Fin n) := (e.trans (Equiv.mulRight₀ a ne)).trans e.symm
  have hr (i : Fin n) : e (r i) = e i * a := e.apply_symm_apply _
  refine mem_image.mpr ⟨r,mem_univ _,?_⟩
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Equiv.ext
  intro i
  apply e.injective
  rw [Perm.mul_apply,Perm.mul_apply,hr,trans,shift_apply,hr,add_mul,one_mul]

variable {p k : ℕ} [Fact p.Prime] [Fintype K] [CharP K p]

/-- A translation-stable set without a common fixed point has cardinal
divisible by p. We use the action on the set itself. -/
private lemma cast_card_zero (e : Fin n ≃ K) (size : Fintype.card K = p ^ k)
    (S : Finset (Equiv.Perm (Fin n)))
    (stable : ∀ a, ∀ t ∈ S, move e a t ∈ S)
    (free : ∀ t ∈ S, ¬ ∀ a, move e a t = t) : (S.card : K) = 0 := by
  let stepAction : VAdd K (↥S) :=
    ⟨fun a t => ⟨move e a t.val,stable a _ t.property⟩⟩
  let compAction : AddSemigroupAction K (↥S) :=
    ⟨fun a b t => Subtype.ext (move_add e a b t.val)⟩
  let act : AddAction K (↥S) :=
    ⟨fun t => Subtype.ext (move_zero e t.val)⟩
  have pg : IsAddPGroup p K := IsAddPGroup.of_card (n:=k) (by
    rw [Nat.card_eq_fintype_card,size])
  apply (CharP.cast_eq_zero_iff K p _).mpr
  by_contra bad
  have nd : ¬ p ∣ Nat.card (↥S) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact bad
  obtain ⟨t,fix⟩ := pg.nonempty_fixed_point_of_prime_not_dvd_card (↥S) nd
  exact free t.val t.property (fun a => congrArg Subtype.val (AddAction.mem_fixedPoints.mp fix a))

private def translations (e : Fin n ≃ K) :=
  (univ.erase (0 : K)).image (shift e)

private lemma sum_others (e : Fin n ≃ K) (size : Fintype.card K = p ^ k)
    {s : Equiv.Perm (Fin n)} (trans : ∀ i, e (s i) = e i + 1) :
    ∑ t ∈ orbitSet s \ translations e, term e t = 0 := by
  let T := orbitSet s \ translations e
  have maps : ∀ t ∈ T, term e t ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to maps (term e)]
  apply sum_eq_zero
  intro u _
  let S := T.filter fun t => term e t = u
  have stable (a : K) (t) (ht : t ∈ S) : move e a t ∈ S := by
    obtain ⟨ht,eu⟩ := mem_filter.mp ht
    obtain ⟨os,nt⟩ := mem_sdiff.mp ht
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨move_mem os e a,?_⟩,(term_move e a t).trans eu⟩
    intro m
    obtain ⟨b,hb,eb⟩ := mem_image.mp m
    have eq := congrArg (move e (-a)) eb
    rw [move_shift,← move_add,neg_add_cancel,move_zero] at eq
    exact nt (mem_image.mpr ⟨b,hb,eq⟩)
  have free (t) (ht : t ∈ S) : ¬ ∀ a, move e a t = t := by
    intro fixed
    obtain ⟨os,nt⟩ := mem_sdiff.mp (mem_filter.mp ht).1
    have eq := fixed_shift e fixed
    have ne : e (t (e.symm 0)) ≠ 0 := by
      intro z
      rw [z,shift_zero] at eq
      exact orbit_ne_one e trans os eq
    exact nt (mem_image.mpr ⟨_,mem_erase.mpr ⟨ne,mem_univ _⟩,eq.symm⟩)
  have z := cast_card_zero e size S stable free
  calc
    _ = ∑ _t ∈ S, u := sum_congr rfl (fun _ h => (mem_filter.mp h).2)
    _ = 0 := by rw [sum_const,nsmul_eq_mul,z,zero_mul]

omit [Fintype K] in
private lemma term_shift (e : Fin n ≃ K) (a : K) :
    term e (shift e a) = delta (fun i => e i + e i) := by
  unfold term
  simp only [shift_apply,← add_assoc]
  exact delta_add (fun i => e i + e i) a

private lemma sum_translations (e : Fin n ≃ K) :
    ∑ t ∈ translations e, term e t =
      ((Fintype.card K - 1 : ℕ) : K) * delta (fun i => e i + e i) := by
  unfold translations
  rw [sum_image (shift_inj e).injOn]
  simp only [term_shift,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]

omit [Fact p.Prime] [Fintype K] in
private lemma translated_ne (odd : Odd p) (e : Fin n ≃ K) :
    delta (fun i => e i + e i) ≠ 0 := by
  have ne : p ≠ 2 := by
    obtain ⟨b,hb⟩ := odd
    omega
  have nt : (2 : K) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two ne
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  apply e.injective
  apply mul_left_cancel₀ nt
  rw [two_mul,two_mul]
  exact h

theorem total_nonzero {n p k : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p]
    (odd : Odd p) (size : Fintype.card K = p ^ k) (hk : 1 ≤ k)
    (s : Equiv.Perm (Fin n)) (e : Fin n ≃ K) (trans : ∀ i, e (s i) = e i + 1) :
    total s e ≠ 0 := by
  have sub : translations e ⊆ orbitSet s := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact shift_mem e trans (mem_erase.mp ha).1
  have cast : ((Fintype.card K - 1 : ℕ) : K) = -1 := by
    have pos : 1 ≤ Fintype.card K := Fintype.card_pos
    rw [Nat.cast_sub pos,size,Nat.cast_pow,CharP.cast_eq_zero K p,
      zero_pow (by omega : k ≠ 0),Nat.cast_one,zero_sub]
  change ∑ t ∈ orbitSet s, term e t ≠ 0
  rw [← sum_sdiff sub,sum_others e size trans,zero_add,sum_translations,cast]
  exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (translated_ne odd e)

end OddFactor
end


noncomputable section
namespace OddFactor
open Finset Equiv
open Matrix hiding mul_inv_rev
variable {n : ℕ} {R : Type} [CommRing R]

/-- The conjugates occur with identical multiplicities. -/
lemma orbitWeight (s t : Perm (Fin n)) (ht : t ∈ orbitSet s) :
    (univ.filter fun π : Perm (Fin n) => π * s * π⁻¹ = t).card =
    (univ.filter fun π : Perm (Fin n) => π * s * π⁻¹ = s).card := by
  obtain ⟨ρ,_,rfl⟩ := mem_image.mp ht
  apply card_bij' (fun π _ => ρ⁻¹ * π) (fun π _ => ρ * π)
  · intro π h
    have e := (mem_filter.mp h).2
    simp only [mem_filter,mem_univ,true_and,mul_inv_rev,inv_inv]
    calc
      _ = ρ⁻¹ * (π * s * π⁻¹) * ρ := by simp only [mul_assoc]
      _ = _ := by rw [e];simp [mul_assoc]
  · intro π h
    have e := (mem_filter.mp h).2
    simp only [mem_filter,mem_univ,true_and,mul_inv_rev]
    calc
      _ = ρ * (π * s * π⁻¹) * ρ⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [e]
  · intro π _; simp
  · intro π _; simp

lemma toOrbit (s : Perm (Fin n)) (x : Fin n → R) :
    alternating s x 0 =
      ((univ.filter fun π : Perm (Fin n) => π * s * π⁻¹ = s).card : R) * total s x := by
  let f := fun t : Perm (Fin n) => delta (fun i => x i + x (t i))
  let g := fun π : Perm (Fin n) => π * s * π⁻¹
  have eq : alternating s x 0 = ∑ π, f (g π) := by
    apply sum_congr rfl
    intro π _
    have e : ((Perm.sign π : ℤ) : R) * ((Perm.sign π : ℤ) : R) = 1 := by
      rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self]
      simp
    have step := delta_perm (fun i => x i + x (g π i)) π
    have e' (i) : g π (π i) = π (s i) := by simp [g]
    simp only [e'] at step
    simp only [Pi.zero_apply,add_zero]
    rw [step, ← mul_assoc,e,one_mul]
  have gt : ∀ π ∈ univ, g π ∈ orbitSet s := fun π h => mem_image_of_mem g h
  rw [eq,← sum_fiberwise_of_maps_to gt, total,mul_sum]
  apply sum_congr rfl
  intro t ht
  calc
    _ = ∑ _π ∈ univ.filter (fun π => g π = t), f t := by
      exact sum_congr rfl fun π h => congrArg f (mem_filter.mp h).2
    _ = _ := by rw [sum_const,nsmul_eq_mul];unfold g;rw [orbitWeight s t ht]

lemma total_map {K : Type} [CommRing K] (φ : R →+* K) (s : Perm (Fin n)) (x : Fin n → R) :
    φ (total s x) = total s (fun i => φ (x i)) := by
  rw [total,map_sum,total]
  apply sum_congr rfl
  intro t _
  unfold delta
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [vandermonde_apply]

/-- A nonzero finite-field orbit sum lifts to a nonzero alternating sum
before any common factor is reduced modulo the characteristic. -/
lemma genericNonzero {K : Type} [Field K] (s : Perm (Fin n)) (z : Fin n → K) (hz : total s z ≠ 0) :
    alternating s (fun i => MvPolynomial.X (R:=ℤ) i) 0 ≠ 0 := by
  let X := fun i : Fin n => MvPolynomial.X (R:=ℤ) i
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom K) z
  have nz : total s X ≠ 0 := by
    intro e
    apply hz
    have he := total_map φ s X
    simp only [e,map_zero,φ,X,MvPolynomial.eval₂Hom_X'] at he
    exact he.symm
  have pos : 0 < (univ.filter fun π : Perm (Fin n) => π * s * π⁻¹ = s).card :=
    card_pos.mpr ⟨1,by simp⟩
  rw [toOrbit]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') nz

end OddFactor
end


noncomputable section
namespace OddFactor
open Equiv
variable {p k : ℕ} [Fact p.Prime]

/-- In coordinates over the prime field, the cycle step adds the first
basis vector. A common rescaling makes that vector equal to one. -/
lemma fieldModel (hk : 1 ≤ k) :
    ∃ e : (Fin (p ^ (k-1)) × Fin p) ≃ GaloisField p k,
    ∀ a j, e (a,j+1) = e (a,j) + 1 := by
  classical
  cases k with
  | zero => omega
  | succ l =>
    let w : Fin (p^l) ≃ (Fin l → ZMod p) := Fintype.equivOfCardEq (by simp [ZMod.card])
    let L : (Fin (l+1) → ZMod p) ≃ₗ[ZMod p] GaloisField p (l+1) :=
      LinearEquiv.ofFinrankEq _ _ (by
        rw [Module.finrank_pi, Fintype.card_fin,GaloisField.finrank p (Nat.succ_ne_zero l)])
    let I := Fin.consEquiv (n:=l) (fun _ => ZMod p)
    let E : (Fin (p^l) × Fin p) ≃ (Fin (l+1) → ZMod p) :=
      ((prodComm _ _).trans (prodCongr (ZMod.finEquiv p).toEquiv w)).trans I
    let v : Fin (l+1) → ZMod p := I (1,0)
    have v0 : v ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      change (1 : ZMod p) = 0 at h0
      exact one_ne_zero h0
    have step (a : Fin (p^l)) (j : Fin p) : E (a,j+1) = E (a,j) + v := by
      ext i
      change Fin.cons (α:=fun _ => ZMod p) (ZMod.finEquiv p (j+1)) (w a) i =
        Fin.cons (α:=fun _ => ZMod p) (ZMod.finEquiv p j) (w a) i +
        Fin.cons (α:=fun _ => ZMod p) 1 0 i
      cases i using Fin.cases <;> simp
    have nz : L v ≠ 0 := by simpa using v0
    let scale := Equiv.mulLeft₀ ((L v)⁻¹) (inv_ne_zero nz)
    refine ⟨(E.trans L.toEquiv).trans scale,?_⟩
    intro a j
    change (L v)⁻¹ * L (E (a,j+1)) = (L v)⁻¹ * L (E (a,j)) + 1
    rw [step,map_add,mul_add,inv_mul_cancel₀ nz]

end OddFactor
end


noncomputable section
namespace OddFactor
open Finset Equiv Matrix

lemma choosePermutation {n : ℕ} {K : Type} [Field K] (s : Perm (Fin n))
    (e : Fin n → K) (hz : total s e ≠ 0) (b : Fin n → ℕ) :
    ∃ π : Perm (Fin n), Function.Injective (fun i =>
      ((π i).val + 1) + ((π (s i)).val + 1) + b i) := by
  classical
  let R := MvPolynomial (Fin n) ℤ
  let X : Fin n → R := fun i => MvPolynomial.X i
  let l : Fin n → R := fun i => ((i.val+1 : ℕ) : R)
  let w : Fin n → R := fun i => (b i : R)
  have hl : Function.Injective l := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R:=R) h))
  have hv : delta l ≠ 0 := det_vandermonde_ne_zero_iff.mpr hl
  have hn : alternating s l w ≠ 0 := by
    intro z
    have a := altIdentity s l X w
    rw [z,zero_mul] at a
    exact mul_ne_zero (genericNonzero s e hz) hv a.symm
  by_contra! fail
  apply hn
  apply sum_eq_zero
  intro π _
  apply mul_eq_zero_of_right
  by_contra h0
  have h := det_vandermonde_ne_zero_iff.mp h0
  apply fail π
  intro i j hij
  apply h
  simpa only [l,w,Nat.cast_add] using congrArg (fun a : ℕ => (a : R)) hij

theorem labelsResult : Labels := by
  classical
  intro p k hp odd hk b
  let A := Fin (p^(k-1)) × Fin p
  let K := GaloisField p k
  let : Fintype K := Fintype.ofFinite _
  have size : Fintype.card K = p^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k (by omega)
  obtain ⟨coord,hc⟩ := fieldModel (p:=p) hk
  let t : A ≃ Fin (p^k) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_congr coord,size])
  let e : Fin (p^k) ≃ K := t.symm.trans coord
  let s : Perm (Fin (p^k)) := (e.trans (Equiv.addRight 1)).trans e.symm
  have step (i : Fin (p^k)) : e (s i) = e i + 1 := by
    simp [s]
  have nextIndex (i : A) : s (t i) = t (i.1,i.2+1) := by
    apply e.injective
    rw [step]
    simp [e,hc]
  have nz := total_nonzero odd size hk s e step
  obtain ⟨π,H⟩ := choosePermutation s e nz (fun i => b (t.symm i))
  let E := t.trans π
  let f : A → ℕ := fun i => (E i).val + 1
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro i _
    exact ⟨Nat.le_add_left _ _,(E i).isLt⟩
  · intro i _ j _ h
    exact E.injective (Fin.ext (Nat.add_right_cancel h))
  · intro m hm
    obtain ⟨one,top⟩ := Set.mem_Icc.mp hm
    let i : Fin (p^k) := ⟨m-1,by omega⟩
    refine ⟨E.symm i,Set.mem_univ _,?_⟩
    show (E (E.symm i)).val + 1 = m
    rw [E.apply_symm_apply]
    exact Nat.sub_add_cancel one
  intro i j hij
  apply t.injective
  apply H
  simp only [nextIndex,t.symm_apply_apply]
  exact hij
end OddFactor
end


noncomputable section
namespace OddFactor
open Finset

lemma extendCycle {I E : Type} [Fintype I] [DecidableEq E] {S : Finset E} {n : ℕ}
    (L : I → E) (hinj : Function.Injective L) (edges : ∀ i, L i ∈ S)
    (size : Fintype.card I = n) :
    ∃ a : E → ℕ, ∀ c : I → ℕ, Set.BijOn c Set.univ (Set.Icc 1 n) →
    ∃ f : E → ℕ, Set.BijOn f (↑S) (Set.Icc 1 S.card) ∧ (∀ i, f (L i) = c i) ∧
      ∀ u, (∀ i, L i ≠ u) → f u = a u := by
  let R := univ.image L
  have sub : R ⊆ S := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact edges i
  have rs : R.card = n := (card_image_of_injective _ hinj).trans (card_univ.trans size)
  have sz := card_sdiff_add_card_eq_card sub
  have card : (↑(S \ R) : Set E).encard = (Set.Icc (n+1) S.card).encard := by
    rw [← coe_Icc,Set.encard_coe_eq_coe_finsetCard,Set.encard_coe_eq_coe_finsetCard,Nat.card_Icc]
    exact congrArg (fun m : ℕ => (m : ℕ∞)) (by omega)
  obtain ⟨a,ha⟩ := (S \ R).finite_toSet.exists_bijOn_of_encard_eq card
  refine ⟨a,?_⟩
  intro c hc
  let f := Function.extend L c a
  have inR (i : I) : f (L i) = c i := hinj.extend_apply c a i
  have offR (u : E) (ne : ∀ i, L i ≠ u) : f u = a u :=
    Function.extend_apply' c a u (fun ⟨i,e⟩ => ne i e)
  have inside : Set.BijOn f (↑R) (Set.Icc 1 n) := by
    refine ⟨?_,?_,?_⟩
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      rw [inR]
      exact hc.mapsTo (Set.mem_univ _)
    · intro u hu v hv e
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      rw [inR,inR] at e
      exact congrArg L (hc.injOn (Set.mem_univ _) (Set.mem_univ _) e)
    · intro z hz
      obtain ⟨i,_,eq⟩ := hc.surjOn hz
      exact ⟨L i,mem_image_of_mem L (mem_univ _), (inR i).trans eq⟩
  have outside : Set.BijOn f (↑(S \ R)) (Set.Icc (n+1) S.card) := by
    apply ha.congr
    intro u hu
    exact (offR u (fun i eq => (mem_sdiff.mp hu).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩))).symm
  have inj : Set.InjOn f (↑R ∪ ↑(S \ R)) := by
    intro u hu v hv he
    rcases hu with i|i <;> rcases hv with j|j
    · exact inside.injOn i j he
    · have hi := (inside.mapsTo i).2
      have hj := (outside.mapsTo j).1
      omega
    · have hi := (outside.mapsTo i).1
      have hj := (inside.mapsTo j).2
      omega
    · exact outside.injOn i j he
  have labels : Set.Icc 1 n ∪ Set.Icc (n+1) S.card = Set.Icc 1 S.card := by
    ext z
    simp only [Set.mem_union,Set.mem_Icc]
    omega
  refine ⟨f,?_,inR,offR⟩
  have h := inside.union outside inj
  rwa [← coe_union,union_sdiff_of_subset sub,labels] at h

lemma step_val {p : ℕ} [NeZero p] (h : 2 ≤ p) (j : Fin p) :
    (j+1).val = (j.val+1) % p := by
  rw [Fin.val_add, show (1 : Fin p).val = 1 % p from rfl,Nat.mod_eq_of_lt h]

lemma two_steps {p : ℕ} [NeZero p] (h : 3 ≤ p) (j : Fin p) :
    j+1+1 ≠ j := by
  intro e
  have w : (1 : Fin p) + 1 = 0 := by
    apply add_left_cancel (a := j)
    rw [← add_assoc,e,add_zero]
  have c := congrArg Fin.val w
  rw [step_val (by omega),show (1 : Fin p).val = 1 % p from rfl,Fin.val_zero,
    Nat.mod_eq_of_lt (show 1 < p by omega),Nat.mod_eq_of_lt (show 1+1 < p by omega)] at c
  omega

lemma liftLabels {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (e : I ≃ V) (step prev : I → I)
    (sp : ∀ i, step (prev i) = i) (ps : ∀ i, prev (step i) = i)
    (two : ∀ i, step (step i) ≠ i) (adj : ∀ i, G.Adj (e i) (e (step i)))
    (card : Fintype.card V = n)
    (assign : ∀ b : I → ℕ, ∃ c : I → ℕ, Set.BijOn c Set.univ (Set.Icc 1 n) ∧
      Function.Injective (fun i => c i + c (step i) + b i)) :
    ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ u ∈ G.incidenceFinset v, f u) := by
  let L (i : I) := s(e (prev i),e i)
  have ha (i : I) : G.Adj (e (prev i)) (e i) := by
    have h := adj (prev i)
    rwa [sp] at h
  have inj : Function.Injective L := by
    intro i j eq
    rcases Sym2.eq_iff.mp eq with h | ⟨u,v⟩
    · exact e.injective h.2
    · have ij : i = step j := by rw [← e.injective u,sp]
      have ji : j = step i := by rw [e.injective v,sp]
      exact (two i ((congrArg step ji.symm).trans ij.symm)).elim
  have edges (i : I) : L i ∈ G.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (ha i))
  have incident (i j : I) : L j ∈ G.incidenceFinset (e i) ↔ j = i ∨ j = step i := by
    rw [SimpleGraph.mem_incidenceFinset,G.mk'_mem_incidenceSet_iff, and_iff_right (ha j)]
    constructor
    · rintro (h|h)
      · exact Or.inr ((sp j).symm.trans (congrArg step (e.injective h).symm))
      · exact Or.inl (e.injective h).symm
    · rintro (rfl|rfl)
      · exact Or.inr rfl
      · exact Or.inl (congrArg e (ps i).symm)
  let core (i : I) : Finset (Sym2 V) := {L i,L (step i)}
  have sub (i : I) : core i ⊆ G.incidenceFinset (e i) := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact (incident i i).mpr (.inl rfl)
    obtain rfl := mem_singleton.mp hu
    exact (incident i (step i)).mpr (.inr rfl)
  have ne (i : I) : L i ≠ L (step i) := fun h => (adj i).ne (congrArg e (inj h))
  obtain ⟨a,extend⟩ := extendCycle L inj edges ((Fintype.card_congr e).trans card)
  let b (i : I) := ∑ u ∈ G.incidenceFinset (e i) \ core i, a u
  obtain ⟨c,hc,hw⟩ := assign b
  obtain ⟨f,hf,inside,outside⟩ := extend c hc
  let w (v : V) := ∑ u ∈ G.incidenceFinset v, f u
  have value (i : I) : w (e i) = c i + c (step i) + b i := by
    have out : ∑ u ∈ G.incidenceFinset (e i) \ core i, f u = b i := by
      refine sum_congr rfl ?_
      intro u hu
      apply outside u
      intro j eq
      subst u
      obtain ⟨h,k⟩ := mem_sdiff.mp hu
      rcases (incident i j).mp h with rfl|rfl <;> simp [core] at k
    have inner : ∑ u ∈ core i, f u = c i + c (step i) := by
      unfold core
      rw [sum_pair (ne i),inside,inside]
    unfold w
    rw [← sum_sdiff (sub i),out,inner,add_comm]
  refine ⟨f,by rwa [G.coe_edgeFinset] at hf,?_⟩
  intro u v eq
  obtain ⟨i,rfl⟩ := e.surjective u
  obtain ⟨j,rfl⟩ := e.surjective v
  apply congrArg e
  apply hw
  exact (value i).symm.trans (eq.trans (value j))

theorem graphConclusion (lab : Labels) : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsPrimePowerCycleFactor : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (p k : ℕ) (hp : Nat.Prime p),
        Odd p ∧ 1 ≤ k ∧ Fintype.card V = p ^ k ∧
        ∃ (e : (Fin (p ^ (k - 1)) × Fin p) ≃ V),
          ∀ (i : Fin (p ^ (k - 1))) (j : Fin p),
            G.Adj (e (i, j)) (e (i, ⟨(j.val + 1) % p, Nat.mod_lt _ hp.pos⟩))
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsPrimePowerCycleFactor G → IsAntimagic G) := by
  intro IsAntimagic IsPower V instV deq G adj
  rintro ⟨p,k,hp,odd,low,size,e,edges⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have three : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨t,ht⟩ := odd
    omega
  let step (i : Fin (p ^ (k-1)) × Fin p) := (i.1,i.2+1)
  let prev (i : Fin (p ^ (k-1)) × Fin p) := (i.1,i.2-1)
  refine liftLabels G e step prev ?_ ?_ ?_ ?_ size (lab p k odd low)
  · intro i
    simp [step,prev]
  · intro i
    simp [step,prev]
  · intro i h
    exact two_steps three i.2 (congrArg Prod.snd h)
  · rintro ⟨i,j⟩
    have z : j+1 = (⟨(j.val+1) % p,Nat.mod_lt _ hp.pos⟩ : Fin p) :=
      Fin.ext (step_val hp.two_le j)
    change G.Adj (e (i,j)) (e (i,j+1))
    rw [z]
    exact edges i j
end OddFactor
end


theorem Conjectures.AntimagicGraphs.CombinatorialNullstellensatzPrimePowerCycleFactor : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsPrimePowerCycleFactor : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (p k : ℕ) (hp : Nat.Prime p),
        Odd p ∧ 1 ≤ k ∧ Fintype.card V = p ^ k ∧
        ∃ (e : (Fin (p ^ (k - 1)) × Fin p) ≃ V),
          ∀ (i : Fin (p ^ (k - 1))) (j : Fin p),
            G.Adj (e (i, j)) (e (i, ⟨(j.val + 1) % p, Nat.mod_lt _ hp.pos⟩))
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsPrimePowerCycleFactor G → IsAntimagic G) := by
  exact OddFactor.graphConclusion OddFactor.labelsResult
