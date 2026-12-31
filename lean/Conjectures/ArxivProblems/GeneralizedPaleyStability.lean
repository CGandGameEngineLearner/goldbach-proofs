import Mathlib

/-!
# Pure fibers of curves from power constraints

A pair of lists having matching powers of all differences gives a
polynomial with prescribed pure fibers. We interpolate a second time,
now off the diagonal, to force a factorization under a size condition.
-/

noncomputable section

namespace PureFibers

open Polynomial Polynomial.Bivariate Finset Lagrange

variable {K : Type*} [Field K] {ι : Type*} {s : Finset ι}
variable {x y : ι → K} {a b : ℕ}

/-- Vertical restriction, leaving the second coordinate free. -/
def cut (t : K) : K[X][Y] →+* K[X] := mapRingHom (evalRingHom t)

lemma cut_swap (t : K) (f : K[X][Y]) :
    cut t (swap f) = eval (C t) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, eval_add, hf, hg]
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, swap_C, map_pow, swap_Y]
    have hi : (evalRingHom t).comp C = RingHom.id K := by ext a; simp
    simp [cut, Polynomial.map_map, hi]

lemma cut_at (t u : K) (f : K[X][Y]) :
    (cut t f).eval u = (cut u (swap f)).eval t := by
  rw [cut_swap]
  change (f.map (evalRingHom t)).eval u = _
  rw [eval_map]
  simpa only [coe_evalRingHom, eval_C] using eval₂_at_apply (p := f) (evalRingHom t) (C u)

lemma cut_deg (t : K) (f : K[X][Y]) : (cut t f).natDegree ≤ f.natDegree :=
  natDegree_map_le

lemma cut_C (t : K) (f : K[X]) : cut t (C f) = C (f.eval t) := map_C (evalRingHom t)

lemma cut_lift (t : K) (f : K[X]) : cut t (f.map C) = f := by
  rw [← swap_C, cut_swap, eval_C]

lemma deg_eq {u v : K[X]} (hx : Set.InjOn x ↑s)
    (hu : u.natDegree < s.card) (hv : v.natDegree < s.card)
    (he : ∀ i ∈ s, u.eval (x i) = v.eval (x i)) : u = v := by
  refine sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx.injective ?_ ?_)
  · intro i
    change eval (x i) _ = 0
    rw [eval_sub, he i i.property, sub_self]
  · simpa using (natDegree_sub_le u v).trans_lt (max_lt hu hv)

/-- Interpolate arbitrary mutually compatible row and column polynomials. -/
theorem grid (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s) (ha : a < s.card) (hb : b < s.card)
    (V H : ι → K[X]) (hv : ∀ i ∈ s, (V i).natDegree ≤ b)
    (hh : ∀ i ∈ s, (H i).natDegree ≤ a)
    (he : ∀ i ∈ s, ∀ j ∈ s, (V i).eval (y j) = (H j).eval (x i)) :
    ∃ f : K[X][Y], (swap f).natDegree ≤ a ∧ f.natDegree ≤ b ∧
      (∀ i ∈ s, cut (x i) f = V i) ∧ ∀ i ∈ s, cut (y i) (swap f) = H i := by
  classical
  obtain ⟨t, ht, hcard⟩ := exists_subset_card_eq (show a+1 ≤ s.card from ha)
  have hxt := hx.mono (show (t : Set ι) ⊆ ↑s from ht)
  let f := ∑ i ∈ t, C (Lagrange.basis t x i) * (V i).map C
  have hfd : f.natDegree ≤ b := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i hi => natDegree_mul_le.trans ?_)
    rw [natDegree_C, zero_add]
    exact natDegree_map_le.trans (hv i (ht hi))
  have hsd : (swap f).natDegree ≤ a := by
    unfold f
    rw [map_sum]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [map_mul, swap_C, swap_map_C]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    exact natDegree_map_le.trans (by rw [natDegree_basis hxt hi, hcard, Nat.add_sub_cancel])
  have hft (i : ι) (hi : i ∈ t) : cut (x i) f = V i := by
    unfold f
    rw [map_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [map_mul, cut_C, eval_basis_self hxt hi, C_1, one_mul, cut_lift]
    · intro j _ hji
      rw [map_mul, cut_C, eval_basis_of_ne hji hi, C_0, zero_mul]
  have hH (i : ι) (hi : i ∈ s) : cut (y i) (swap f) = H i := by
    apply deg_eq hxt ((cut_deg _ _).trans hsd |>.trans_lt (by omega)) ((hh i hi).trans_lt (by omega))
    intro j hj
    rw [← cut_at, hft j hj, he j (ht hj) i hi]
  refine ⟨f, hsd, hfd, ?_, hH⟩
  intro i hi
  apply deg_eq hy (((cut_deg _ _).trans hfd).trans_lt hb) ((hv i hi).trans_lt hb)
  intro j hj
  rw [cut_at, hH j hj, he i hi j hj]

/-- A missing diagonal in a degree-bounded rectangular agreement is forced.
Interpolate from columns avoiding the designated index. -/
lemma fill (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hn : a + b + 3 ≤ s.card)
    {V H : ι → K[X]} (hv : ∀ i ∈ s, (V i).natDegree ≤ b)
    (hh : ∀ i ∈ s, (H i).natDegree ≤ a)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (V i).eval (y j) = (H j).eval (x i)) :
    ∀ i ∈ s, (V i).eval (y i) = (H i).eval (x i) := by
  classical
  intro i hi
  obtain ⟨t,ht,htc⟩ := exists_subset_card_eq (show a+1 ≤ (s.erase i).card by
    rw [card_erase_of_mem hi]
    omega)
  let w := s.erase i \ t
  have hw : b < w.card := by
    rw [show w = s.erase i \ t from rfl, card_sdiff_of_subset ht, card_erase_of_mem hi]
    omega
  have hxt := hx.mono (show (t : Set ι) ⊆ ↑s from ht.trans (erase_subset _ _))
  let L := ∑ k ∈ t, C ((Lagrange.basis t x k).eval (x i)) * V k
  have hd : L.natDegree ≤ b := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (natDegree_C_mul_le _ _).trans (hv k (mem_erase.mp (ht hk)).2)
  have hl (j : ι) (hj : j ∈ s) (hnj : j ∉ t) : L.eval (y j) = (H j).eval (x i) := by
    have h := eq_interpolate (f := H j) hxt (by
      rw [Nat.cast_withBot]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ((hh j hj).trans_lt (by omega))))
    unfold L
    rw [h, interpolate_apply, eval_finsetSum, eval_finsetSum]
    exact sum_congr rfl fun k hk => by
      simp only [eval_mul, eval_C, he k (mem_erase.mp (ht hk)).2 j hj
        (by rintro rfl; contradiction), mul_comm]
  have heq : V i = L := by
    have hyw := hy.mono (show (w : Set ι) ⊆ ↑s from sdiff_subset.trans (erase_subset _ _))
    apply deg_eq hyw ((hv i hi).trans_lt hw) (hd.trans_lt hw)
    intro j hj
    obtain ⟨hj₀,hjt⟩ := mem_sdiff.mp hj
    obtain ⟨hne,hjs⟩ := mem_erase.mp hj₀
    rw [hl j hjs hjt, he i hi j hjs hne.symm]
  rw [heq, hl i hi (fun h => (mem_erase.mp (ht h)).1 rfl)]

/-- Detect the bivariate zero by a family of fibers, even over finite fields. -/
lemma eq_zero_of_cuts {f : K[X][Y]} (hx : Set.InjOn x ↑s)
    (hd : (swap f).natDegree < s.card) (he : ∀ i ∈ s, cut (x i) f = 0) : f = 0 := by
  have hz : swap f = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (show Function.Injective (fun i : s => C (x i)) from C_injective.comp hx.injective) ?_ ?_
    · intro i
      change eval (C (x i)) (swap f) = 0
      rw [← cut_swap, swap_swap_apply, he i i.property]
    · simpa
  simpa using hz

lemma coeff_swap (f : K[X][Y]) (i j : ℕ) :
    ((swap f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
  | monomial t q =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simp only [map_add, coeff_add, hq, hr]
    | monomial s a =>
      rw [swap_monomial_monomial]
      simp only [coeff_monomial, Finsupp.single_apply, apply_ite]
      split_ifs <;> simp_all

lemma coeff_x (f : K[X][Y]) (j : ℕ) : (f.coeff j).natDegree ≤ (swap f).natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

lemma cut_coeff (f : K[X][Y]) (j : ℕ) (t : K) :
    (cut t f).coeff j = (f.coeff j).eval t := coeff_map _ _

lemma cut_deriv (f : K[X][Y]) (t : K) : cut t (derivative f) = derivative (cut t f) :=
  (derivative_map _ _).symm

def Pure (s : Finset ι) (x y : ι → K) (f : K[X][Y]) (b : ℕ) (v : K) : Prop :=
  ∀ i ∈ s, cut (x i) f = C v * (X - C (y i)) ^ b

def dx (f : K[X][Y]) := swap (derivative (swap f))

lemma coeff_dx (f : K[X][Y]) (i : ℕ) : (dx f).coeff i = derivative (f.coeff i) := by
  ext j
  rw [dx, coeff_swap, coeff_derivative,
    show (j : K[X]) + 1 = C ((j:K) + 1) from by simp, coeff_mul_C, coeff_swap, coeff_derivative]

variable {f : K[X][Y]} {v : K}

lemma top_pure (hx : Set.InjOn x ↑s) (hs : (swap f).natDegree < s.card)
    (h : Pure s x y f b v) : f.coeff b = C v := by
  apply deg_eq hx ((coeff_x _ _).trans_lt hs) (by rw [natDegree_C]; omega)
  intro i hi
  rw [← cut_coeff, h i hi, coeff_C_mul, eval_C]
  have he : ((X - C (y i))^b).natDegree = b := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hh : ((X - C (y i))^b).coeff b = 1 := by
    simpa only [leadingCoeff, he] using ((monic_X_sub_C (y i)).pow b).leadingCoeff
  rw [hh, mul_one]

lemma pure_deg (hx : Set.InjOn x ↑s) (hs : (swap f).natDegree < s.card)
    (hb : f.natDegree ≤ b) (hv : v ≠ 0) (h : Pure s x y f b v) :
    f.natDegree = b ∧ f.leadingCoeff = C v := by
  have ht := top_pure hx hs h
  have he := le_antisymm hb (le_natDegree_of_ne_zero (ht ▸ C_ne_zero.mpr hv))
  exact ⟨he, by rw [leadingCoeff, he, ht]⟩

lemma pure_dx (hx : Set.InjOn x ↑s) (hs : (swap f).natDegree < s.card)
    (hb : f.natDegree ≤ b) (h : Pure s x y f b v) :
    (dx f).natDegree ≤ b-1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_dx]
  rcases eq_or_lt_of_le (show b ≤ i by omega) with he | he
  · rw [← he, top_pure hx hs h, derivative_C]
  rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt he), map_zero]

lemma pure_dy (hx : Set.InjOn x ↑s) (hs : (swap f).natDegree < s.card)
    (h : Pure s x y f b v) (hb : 0 < b) :
    (derivative f).coeff (b-1) = C (v * b) := by
  rw [coeff_derivative, Nat.sub_add_cancel hb, top_pure hx hs h, ← Nat.cast_succ,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hb, C_mul, map_natCast]

lemma dy_ne (hx : Set.InjOn x ↑s) (hs : (swap f).natDegree < s.card)
    (h : Pure s x y f b v) (hv : v ≠ 0) (hb : 0 < b) (hb' : (b:K) ≠ 0) :
    derivative f ≠ 0 := by
  intro he
  have hw := pure_dy hx hs h hb
  rw [he, coeff_zero] at hw
  exact C_ne_zero.mpr (mul_ne_zero hv hb') hw.symm

lemma dy_at {i : ι} (h : Pure s x y f b v) (hi : i ∈ s) :
    cut (x i) (derivative f) = C (v * b) * (X - C (y i))^(b-1) := by
  rw [cut_deriv, h i hi, derivative_C_mul, derivative_pow, derivative_X_sub_C,
    mul_one, C_mul, mul_assoc]

variable {u : K}

lemma dx_zero (hh : Pure s y x (swap f) a u) (ha : 2 ≤ a) {i : ι} (hi : i ∈ s) :
    (cut (x i) (dx f)).IsRoot (y i) := by
  rw [IsRoot, cut_at, dx, swap_swap_apply, dy_at hh hi]
  simp [show a - 1 ≠ 0 by omega]

/-- Value that the polar quotient should take on a vertical fiber. -/
def polar (f : K[X][Y]) (x y : ι → K) (b : ℕ) (i : ι) :=
  C (b:K) * (cut (x i) (dx f) /ₘ (X - C (y i)))

lemma polar_deg (hx : Set.InjOn x ↑s) (hs : (swap f).natDegree < s.card)
    (hb : f.natDegree ≤ b) (h : Pure s x y f b v) (i : ι) :
    (polar f x y b i).natDegree ≤ b-2 := by
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  exact Nat.sub_le_sub_right ((cut_deg _ _).trans (pure_dx hx hs hb h)) _

lemma polar_on (h : Pure s x y f b v) (hh : Pure s y x (swap f) a u)
    (ha : 2 ≤ a) (hb : 2 ≤ b) {i : ι} (hi : i ∈ s) :
    cut (x i) (dx f) * cut (x i) (derivative f) = cut (x i) f * polar f x y b i := by
  have hq := mul_divByMonic_eq_iff_isRoot.mpr (dx_zero hh ha hi)
  rw [polar, dy_at h hi, h i hi]
  conv_lhs => lhs; rw [← hq]
  have he : (X - C (y i))^b = (X - C (y i))^(b-1) * (X - C (y i)) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  rw [C_mul, he]
  ring

lemma mixed (f : K[X][Y]) : derivative (dx f) = dx (derivative f) := by
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro i
  rw [coeff_derivative, coeff_dx, coeff_dx, coeff_derivative,
    show (i : K[X]) + 1 = C ((i:K) + 1) from by simp, derivative_mul, derivative_C, mul_zero, add_zero]

lemma polar_diag (hh : Pure s y x (swap f) a u)
    (ha : 2 ≤ a) {i : ι} (hi : i ∈ s) :
    (polar f x y b i).eval (y i) = b * (cut (x i) (derivative (dx f))).eval (y i) := by
  have hq := congrArg derivative (mul_divByMonic_eq_iff_isRoot.mpr (dx_zero hh ha hi))
  rw [derivative_mul, derivative_X_sub_C, one_mul] at hq
  rw [polar, eval_mul, eval_C, cut_deriv, ← hq, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]

lemma polar_eq (h : Pure s x y f b v) (hh : Pure s y x (swap f) a u)
    (ha : 2 ≤ a) (hb : 2 ≤ b) {i : ι} (hi : i ∈ s) :
    cut (y i) (swap (dx f * derivative f)) =
      cut (y i) (swap f) * polar (swap f) y x a i := by
  have hh' : Pure s x y (swap (swap f)) b v := by rw [swap_swap_apply]; exact h
  rw [← polar_on hh hh' hb ha hi, map_mul, map_mul,
    show dx (swap f) = swap (derivative f) from by rw [dx, swap_swap_apply],
    dx, swap_swap_apply, mul_comm]

lemma polar_off (h : Pure s x y f b v) (hh : Pure s y x (swap f) a u)
    (hy : Set.InjOn y ↑s) (hv : v ≠ 0) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hne : i ≠ j) :
    (polar f x y b i).eval (y j) = (polar (swap f) y x a j).eval (x i) := by
  have ht : (cut (x i) f).eval (y j) ≠ 0 := by
    rw [h i hi, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C]
    exact mul_ne_zero hv (pow_ne_zero _ (sub_ne_zero.mpr (hy.ne hj hi hne.symm)))
  apply mul_left_cancel₀ ht
  rw [← eval_mul, ← polar_on h hh ha hb hi, ← map_mul, cut_at, polar_eq h hh ha hb hj, eval_mul,
    cut_at (x i) (y j) f]

lemma glue_polar (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : a < s.card) (ht : b < s.card)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : a = b ∨ a + b ≤ s.card + 1)
    (hf : (swap f).natDegree ≤ a) (hg : f.natDegree ≤ b)
    (hv : v ≠ 0) (h : Pure s x y f b v) (hh : Pure s y x (swap f) a u) :
    ∃ g : K[X][Y], (swap g).natDegree ≤ a-2 ∧ g.natDegree ≤ b-2 ∧
      (∀ i ∈ s, cut (x i) (dx f * derivative f - f*g) = 0) ∧
      ∀ i ∈ s, cut (y i) (swap (dx f * derivative f - f*g)) = 0 := by
  have hh' : Pure s x y (swap (swap f)) b v := by rw [swap_swap_apply]; exact h
  have h₁ (i : ι) (_ : i ∈ s) := polar_deg hx (hf.trans_lt hs) hg h i
  have h₂ (i : ι) (_ : i ∈ s) := polar_deg hy
    (by rw [swap_swap_apply]; exact hg.trans_lt ht) hf hh i
  have h₃ := polar_off h hh hy hv ha hb
  have hd (i : ι) (hi : i ∈ s) :
      (polar f x y b i).eval (y i) = (polar (swap f) y x a i).eval (x i) := by
    rcases hn with e | e
    · rw [polar_diag hh ha hi, polar_diag hh' hb hi, e, cut_at, mixed,
        dx, swap_swap_apply, dx, swap_swap_apply]
    exact fill hx hy (by omega : a-2+(b-2)+3 ≤ s.card) h₁ h₂ h₃ i hi
  obtain ⟨g, hga, hgb, hgv, hgh⟩ := grid hx hy (by omega : a-2 < s.card)
    (by omega : b-2 < s.card) _ _ h₁ h₂
    (fun i hi j hj => by
      rcases eq_or_ne i j with rfl | hne
      · exact hd i hi
      · exact h₃ i hi j hj hne)
  refine ⟨g,hga,hgb,?_,?_⟩
  · intro i hi
    rw [map_sub, map_mul, map_mul, polar_on h hh ha hb hi, hgv i hi, sub_self]
  intro i hi
  rw [map_sub, map_sub, polar_eq h hh ha hb hi, map_mul, map_mul, hgh i hi, sub_self]

/-- The last possible coefficient vanishes as well. This saves one node. -/
lemma polar_vanish (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : a < s.card) (hb : 2 ≤ b) (hn : 2*b ≤ s.card + 2)
    (hf : (swap f).natDegree ≤ a) (hg : f.natDegree ≤ b)
    (h : Pure s x y f b v)
    {g : K[X][Y]} (hga : (swap g).natDegree ≤ a-2) (hgb : g.natDegree ≤ b-2)
    (h₁ : ∀ i ∈ s, cut (x i) (dx f * derivative f - f*g) = 0)
    (h₂ : ∀ i ∈ s, cut (y i) (swap (dx f * derivative f - f*g)) = 0) :
    dx f * derivative f = f * g := by
  let L := dx f * derivative f - f * g
  have hxf := pure_dx hx (hf.trans_lt hs) hg h
  have hyf : (derivative f).natDegree ≤ b-1 := (natDegree_derivative_le _).trans
    (Nat.sub_le_sub_right hg 1)
  have hd : L.natDegree ≤ 2*b-2 := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
      (natDegree_mul_le.trans ?_)) <;> omega
  have ht : (L.coeff (2*b-2)).natDegree < s.card := by
    rw [show L = _ from rfl, coeff_sub,
      show 2*b-2 = b-1+(b-1) by omega, coeff_mul_add_eq_of_natDegree_le hxf hyf,
      show b-1+(b-1) = b+(b-2) by omega, coeff_mul_add_eq_of_natDegree_le hg hgb,
      top_pure hx (hf.trans_lt hs) h, pure_dy hx (hf.trans_lt hs) h (by omega)]
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (natDegree_mul_C_le _ _).trans_lt ((coeff_x (dx f) _).trans_lt ?_)
      rw [dx, swap_swap_apply]
      exact (natDegree_derivative_le _).trans_lt (by omega)
    exact (natDegree_C_mul_le _ _).trans_lt ((coeff_x g _).trans_lt (by omega))
  have hz : L.coeff (2*b-2) = 0 := by
    apply deg_eq hx ht (by rw [natDegree_zero]; omega)
    intro i hi
    rw [← cut_coeff, show cut (x i) L = 0 from h₁ i hi, coeff_zero, eval_zero]
  apply sub_eq_zero.mp
  apply swap.injective
  rw [map_zero]
  apply eq_zero_of_cuts hy _ h₂
  rw [swap_swap_apply]
  by_contra! e
  have hl : L.natDegree = 2*b-2 := by change s.card ≤ L.natDegree at e; omega
  rw [← hl, coeff_natDegree] at hz
  rw [leadingCoeff_eq_zero.mp hz, natDegree_zero] at hl
  omega

/-- A curve with too many simultaneous pure fibers must split. -/
lemma split_curve (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : a < s.card) (ht : b < s.card) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : a = b ∨ a + b ≤ s.card + 1) (hn' : 2 * b ≤ s.card + 2)
    (hfa : (swap f).natDegree ≤ a) (hfb : f.natDegree ≤ b)
    (hu : u ≠ 0) (hv : v ≠ 0) (ha' : (a : K) ≠ 0) (hb' : (b : K) ≠ 0)
    (h : Pure s x y f b v) (hh : Pure s y x (swap f) a u) :
    ¬ Irreducible f := by
  intro hirr
  obtain ⟨g,hga,hgb,h₁,h₂⟩ := glue_polar hx hy hs ht ha hb hn hfa hfb hv h hh
  have he := polar_vanish hx hy hs hb hn' hfa hfb h hga hgb h₁ h₂
  have hs' : (swap (swap f)).natDegree < s.card := by rw [swap_swap_apply]; omega
  rcases hirr.prime.dvd_or_dvd (show f ∣ dx f * derivative f from ⟨g,he⟩) with hd | hd
  · replace hd : swap f ∣ swap (dx f) := by
      obtain ⟨w,he⟩ := hd
      exact ⟨swap w, by rw [he, map_mul]⟩
    rw [dx, swap_swap_apply] at hd
    have hnz := dy_ne hy hs' hh hu (by omega) ha'
    have hdeg := (pure_deg hy hs' hfa hu hh).1
    have hle := (natDegree_le_of_dvd hd hnz).trans (natDegree_derivative_le _)
    omega
  have hnz := dy_ne hx (hfa.trans_lt hs) h hv (by omega) hb'
  have hdeg := (pure_deg hx (hfa.trans_lt hs) hfb hv h).1
  have hle := (natDegree_le_of_dvd hd hnz).trans (natDegree_derivative_le _)
  omega

end PureFibers

/-!
# A size theorem for arbitrary powered differences

Uses the pure-fiber factorization from Fibers.lean. Exponents need
not match and individual binomial coefficients are allowed to vanish.
-/

noncomputable section
namespace PureFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K] {ι : Type*} {s : Finset ι}
variable {x y : ι → K} {a b : ℕ}
variable {f g : K[X][Y]} {v u : K}

lemma pure_monic {w : K[X][Y]} (hw : w.Monic) (hf : Pure s x y f b v)
    (hv : v ≠ 0) (hd : w ∣ f) :
    Pure s x y w w.natDegree 1 := by
  intro i hi
  have hc := map_dvd (cut (x i)) hd
  rw [hf i hi] at hc
  have hv' : IsUnit (C v) := (isUnit_iff_ne_zero.mpr hv).map C
  obtain ⟨k,_,ha⟩ := (dvd_prime_pow (prime_X_sub_C (y i)) b).mp
    ((associated_unit_mul_left _ _ hv').dvd_iff_dvd_right.mp hc)
  have he := eq_of_monic_of_associated (hw.map (evalRingHom (x i)))
    ((monic_X_sub_C (y i)).pow k) ha
  have hk := congrArg natDegree he
  rw [hw.natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at hk
  rw [hk, C_1, one_mul]
  exact he

/-- Pure fibers pass to factors with one constant normalization. -/
lemma pure_part (hf : Pure s x y f b v) (hv : v ≠ 0)
    (hu : IsUnit f.leadingCoeff) (hd : g ∣ f) (hg : ¬ IsUnit g) :
    0 < g.natDegree ∧ ∃ w : K, w ≠ 0 ∧ Pure s x y g g.natDegree w := by
  have hu' : IsUnit g.leadingCoeff := by
    obtain ⟨r, hr⟩ := hd
    rw [hr, leadingCoeff_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  obtain ⟨w, hw, he⟩ := Polynomial.isUnit_iff.mp hu'
  constructor
  · by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    rw [leadingCoeff, hz] at hu'
    exact hg ((Polynomial.isUnit_iff).mpr ⟨_, hu', (eq_C_of_natDegree_eq_zero hz).symm⟩)
  let c := C (C w⁻¹)
  have hc : IsUnit c := (hw.inv.map C).map C
  have hm : (c*g).Monic := by
    rw [Monic, leadingCoeff_mul, ← he]
    simp [c, ← C_mul, hw.ne_zero]
  have h := pure_monic hm hf hv ((associated_unit_mul_left _ _ hc).dvd_iff_dvd_left.mpr hd)
  refine ⟨w, hw.ne_zero, ?_⟩
  intro i hi
  have h₀ := h i hi
  rw [natDegree_mul hc.ne_zero (by intro e; rw [e, leadingCoeff_zero] at hu'; simp at hu'),
    show c.natDegree = 0 from natDegree_C _, zero_add, map_mul,
    show cut (x i) c = C w⁻¹ from by rw [show c = _ from rfl, cut_C, eval_C],
    C_1, one_mul] at h₀
  rw [← h₀, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hw.ne_zero, C_1, one_mul]

def Match (s : Finset ι) (x y : ι → K) (a b : ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, (x i - x j)^a = (y i - y j)^b

lemma Match.flip (h : Match s x y a b) : Match s y x b a :=
  fun i hi j hj => (h i hi j hj).symm

lemma inherited {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hu : u ≠ 0) (h : Pure s x y f b v) (hh : Pure s y x (swap f) a u)
    (hi' : x i - x j = 1) (hj' : y i - y j = 1) : Match s x y a b := by
  have h₁ (r : ι) (hr : r ∈ s) (t : ι) (ht : t ∈ s) :
      v * (-1)^b * (y r - y t)^b = u * (x r - x t)^a := by
    have he := cut_at (x r) (y t) f
    rw [h r hr, hh t ht, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_sub,
      eval_sub, eval_X, eval_X, eval_C, eval_C] at he
    rw [mul_assoc, ← mul_pow, neg_one_mul, neg_sub, he]
  have he := h₁ i hi j hj
  rw [hi', hj', one_pow, one_pow, mul_one, mul_one] at he
  intro r hr t ht
  apply mul_left_cancel₀ hu
  rw [← h₁ r hr t ht, he]

lemma interpolant (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : a < s.card) (ht : b < s.card) (hm : Match s x y a b) :
    ∃ f : K[X][Y], (swap f).natDegree = a ∧ f.natDegree = b ∧
      IsUnit (swap f).leadingCoeff ∧ IsUnit f.leadingCoeff ∧
      Pure s x y f b ((-1)^b) ∧ Pure s y x (swap f) a 1 := by
  let V (i : ι) : K[X] := C ((-1:K)^b) * (X - C (y i)) ^ b
  let H (j : ι) : K[X] := C (1:K) * (X - C (x j)) ^ a
  have hv (i : ι) (_ : i ∈ s) : (V i).natDegree ≤ b := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hh (i : ι) (_ : i ∈ s) : (H i).natDegree ≤ a := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have he (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      (V i).eval (y j) = (H j).eval (x i) := by
    simp only [V, H, eval_mul, eval_C, eval_pow, eval_sub, eval_X,
      ← mul_pow, neg_one_mul, neg_sub, one_mul, hm i hi j hj]
  obtain ⟨f,ha,hb,hv',hh'⟩ := grid hx hy hs ht V H hv hh he
  have hn : (-1 : K)^b ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have ph : Pure s x y f b ((-1)^b) := hv'
  have pv : Pure s y x (swap f) a 1 := hh'
  obtain ⟨h₀,h₁⟩ := pure_deg hx (ha.trans_lt hs) hb hn ph
  obtain ⟨h₂,h₃⟩ := pure_deg hy (by rw [swap_swap_apply]; omega) ha one_ne_zero pv
  exact ⟨f,h₂,h₀,by rw [h₃, C_1]; exact isUnit_one,
    by rw [h₁]; exact (isUnit_iff_ne_zero.mpr hn).map C,ph,pv⟩

lemma piece (hf : IsUnit f.leadingCoeff) (hf' : IsUnit (swap f).leadingCoeff)
    (h : Pure s x y f b v) (hh : Pure s y x (swap f) a u)
    (hv : v ≠ 0) (hu : u ≠ 0) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hi' : x i - x j = 1) (hj' : y i - y j = 1)
    (hd : g ∣ f) (hg : ¬ IsUnit g) :
    0 < (swap g).natDegree ∧ 0 < g.natDegree ∧
      Match s x y (swap g).natDegree g.natDegree := by
  obtain ⟨hg₁,c,hc,he⟩ := pure_part h hv hf hd hg
  have hswap : ¬ IsUnit (swap g) := mt (MulEquiv.isUnit_map swap).mp hg
  have hdd : swap g ∣ swap f := by
    obtain ⟨z,hz⟩ := hd
    exact ⟨swap z, by rw [hz, map_mul]⟩
  obtain ⟨hg₂,e,he',hw⟩ := pure_part (g := swap g) hh hu hf' hdd hswap
  exact ⟨hg₂,hg₁,inherited (f := g) (a := (swap g).natDegree) (b := g.natDegree) hi hj he' he hw hi' hj'⟩

lemma shorten (hb : 0 < b) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hi' : x i - x j = 1) (hj' : y i - y j = 1)
    (hsd : (swap f).natDegree = a) (hfd : f.natDegree = b)
    (hu' : IsUnit (swap f).leadingCoeff) (hv' : IsUnit f.leadingCoeff)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : Pure s x y f b v) (hh : Pure s y x (swap f) a u)
    (hr : ¬ Irreducible f) :
    ∃ e k : ℕ, 0 < e ∧ e < a ∧ 0 < k ∧ k < b ∧ 2*(e+k) ≤ a+b ∧ Match s x y e k := by
  have hn₀ : ¬ IsUnit f := by
    intro h₀
    obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp h₀
    rw [← hc, natDegree_C] at hfd
    omega
  rw [irreducible_iff, and_iff_right hn₀] at hr
  push Not at hr
  obtain ⟨g,r,hgr,hg,hr⟩ := hr
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hfd; omega
  have hg₀ : g ≠ 0 := by intro e; exact hf (by rw [hgr,e,zero_mul])
  have hr₀ : r ≠ 0 := by intro e; exact hf (by rw [hgr,e,mul_zero])
  have hg' : g ∣ f := ⟨r,hgr⟩
  have hr' : r ∣ f := ⟨g,by rw [hgr,mul_comm]⟩
  obtain ⟨hgx,hgy,hmg⟩ := piece hv' hu' h hh hv hu hi hj hi' hj' hg' hg
  obtain ⟨hrx,hry,hmr⟩ := piece hv' hu' h hh hv hu hi hj hi' hj' hr' hr
  rw [hgr, map_mul, natDegree_mul (by simpa using hg₀) (by simpa using hr₀)] at hsd
  rw [hgr, natDegree_mul hg₀ hr₀] at hfd
  by_cases hle : 2*((swap g).natDegree + g.natDegree) ≤ a+b
  · exact ⟨_,_,hgx,by omega,hgy,by omega,hle,hmg⟩
  exact ⟨_,_,hrx,by omega,hry,by omega,by omega,hmr⟩

/-- A proper factor supplies a pair with both exponents strictly smaller. -/
lemma smaller (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : a < s.card) (ht : b < s.card) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : a = b ∨ a+b ≤ s.card+1) (hn' : a+b ≤ s.card+2)
    (ha' : (a:K) ≠ 0) (hb' : (b:K) ≠ 0)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hi' : x i - x j = 1) (hj' : y i - y j = 1)
    (hm : Match s x y a b) :
    ∃ e k : ℕ, 0 < e ∧ e < a ∧ 0 < k ∧ k < b ∧ Match s x y e k := by
  obtain ⟨f, hfa,hfb,hfu,hfv,h,hh⟩ := interpolant hx hy hs ht hm
  have hnz : (-1 : K)^b ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hr : ¬ Irreducible f := by
    rcases le_total b a with hle | hle
    · exact split_curve hx hy hs ht ha hb hn (by omega) hfa.le hfb.le
        one_ne_zero hnz ha' hb' h hh
    have h₁ : Pure s x y (swap (swap f)) b ((-1)^b) := by rw [swap_swap_apply]; exact h
    exact mt (MulEquiv.irreducible_iff swap).mpr (split_curve hy hx ht hs hb ha
      (by omega) (by omega) (by rw [swap_swap_apply,hfb]) hfa.le hnz one_ne_zero hb' ha' hh h₁)
  obtain ⟨e,k,he,h₁,hk,h₂,_,heq⟩ :=
    shorten (by omega) hi hj hi' hj' hfa hfb hfu hfv one_ne_zero hnz h hh hr
  exact ⟨e,k,he,h₁,hk,h₂,heq⟩

lemma unit_case (hy : Set.InjOn y ↑s) (ht : b < s.card) (hb : 2 ≤ b)
    (hb' : (b:K) ≠ 0) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hj' : y i - y j = 1)
    (hm : Match s x y 1 b) : False := by
  have he : (X - C (y j))^b = (X - C (y i))^b + C (x i-x j) := by
    apply deg_eq hy
    · rwa [natDegree_pow, natDegree_X_sub_C, mul_one]
    · refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_pow, natDegree_X_sub_C, mul_one, natDegree_C, max_eq_left (Nat.zero_le _)]
      exact ht
    intro k hk
    simp only [eval_pow, eval_sub, eval_X, eval_C, eval_add, ← hm k hk i hi, ← hm k hk j hj, pow_one]
    ring
  have h := congrArg (eval (y i)) (congrArg derivative he)
  simp only [derivative_pow, derivative_X_sub_C, mul_one, map_add, derivative_C, add_zero,
    eval_mul, eval_C, eval_pow, eval_sub, eval_X, hj', one_pow, sub_self, zero_pow (show b-1 ≠ 0 by omega),
    mul_zero] at h
  exact hb' h

variable (p : ℕ) [hp : ExpChar K p]

lemma peel {m : ℕ} (h : 0 < m) (he : (m:K) = 0) :
    ∃ r, m = p*r ∧ 0 < r ∧ r < m := by
  cases hp with
  | zero => exact False.elim ((Nat.cast_ne_zero.mpr h.ne') he)
  | prime hpr =>
    obtain ⟨r,hr⟩ := (CharP.cast_eq_zero_iff K _ m).mp he
    have hr₀ : 0 < r := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hr; omega
    refine ⟨r,hr,hr₀,?_⟩
    rw [hr]
    simpa using Nat.mul_lt_mul_of_pos_right hpr.one_lt hr₀

/-- Normalized pairs with either a common large exponent or two possibly
different smaller exponents must agree after powers of Frobenius. -/
theorem paired_powers (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : a < s.card) (ht : b < s.card) (ha : 0 < a) (hb : 0 < b)
    (hn : a = b ∨ a+b ≤ s.card+1) (hn' : a+b ≤ s.card+2)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hi' : x i - x j = 1) (hj' : y i - y j = 1)
    (hm : Match s x y a b) :
    ∃ r t : ℕ, p^r ≤ a ∧ p^t ≤ b ∧ Match s x y (p^r) (p^t) := by
  classical
  let ok (n : ℕ) := ∃ r t u v : ℕ, 0 < u ∧ 0 < v ∧ p^r*u ≤ a ∧ p^t*v ≤ b ∧
    Match s x y (p^r*u) (p^t*v) ∧ u+v = n
  have hex : ∃ n, ok n := by
    exact ⟨a+b,0,0,a,b,ha,hb,by simp,by simp,by simpa, rfl⟩
  obtain ⟨r,t,u,v,hu,hv,hru,htv,hm₀,hmin⟩ := Nat.find_spec hex
  have hus : u ≤ a := (Nat.le_mul_of_pos_left u (pow_pos (Nat.pos_of_ne_zero
    (expChar_ne_zero K p)) r)).trans hru
  have hvs : v ≤ b := (Nat.le_mul_of_pos_left v (pow_pos (Nat.pos_of_ne_zero
    (expChar_ne_zero K p)) t)).trans htv
  have hu₀ : (u:K) ≠ 0 := by
    intro hu'
    obtain ⟨w,he,hw,hwu⟩ := peel p hu hu'
    rw [he, ← mul_assoc, ← pow_succ] at hru hm₀
    exact Nat.find_min hex (m := w+v) (by omega) ⟨r+1,t,w,v,hw,hv,hru,htv,hm₀,rfl⟩
  have hv₀ : (v:K) ≠ 0 := by
    intro hv'
    obtain ⟨w,he,hw,hwv⟩ := peel p hv hv'
    rw [he, ← mul_assoc, ← pow_succ] at htv hm₀
    exact Nat.find_min hex (m := u+w) (by omega) ⟨r,t+1,u,w,hu,hw,hru,htv,hm₀,rfl⟩
  let X' (k : ι) := x k ^ p^r
  let Y' (k : ι) := y k ^ p^t
  have hx' : Set.InjOn X' ↑s := fun _ h _ h' e =>
    hx h h' ((iterateFrobenius K p r).injective e)
  have hy' : Set.InjOn Y' ↑s := fun _ h _ h' e =>
    hy h h' ((iterateFrobenius K p t).injective e)
  have hi₁ : X' i - X' j = 1 := by
    simp only [X', ← sub_pow_expChar_pow, hi', one_pow]
  have hj₁ : Y' i - Y' j = 1 := by
    simp only [Y', ← sub_pow_expChar_pow, hj', one_pow]
  have he (c d : ℕ) : Match s X' Y' c d ↔ Match s x y (p^r*c) (p^t*d) := by
    simp only [Match, X', Y', ← sub_pow_expChar_pow, pow_mul]
  have hxy := (he u v).mpr hm₀
  have hsmall : u = 1 ∧ v = 1 := by
    by_cases hey : u = 1
    · rw [hey] at hxy
      exact ⟨hey, by by_contra h; exact unit_case hy' (by omega) (by omega) hv₀ hi hj hj₁ hxy⟩
    by_cases hey' : v = 1
    · rw [hey'] at hxy
      exact False.elim (unit_case hx' (by omega) (by omega) hu₀ hi hj hi₁ hxy.flip)
    obtain ⟨c,d,hc,hcu,hd,hdv,hcd⟩ := smaller hx' hy' (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hu₀ hv₀ hi hj hi₁ hj₁ hxy
    exact False.elim (Nat.find_min hex (m := c+d) (by omega)
      ⟨r,t,c,d,hc,hd,(Nat.mul_le_mul_left _ hcu.le).trans hru,
        (Nat.mul_le_mul_left _ hdv.le).trans htv,(he _ _).mp hcd,rfl⟩)
  rw [hsmall.1,mul_one] at hru
  rw [hsmall.2,mul_one] at htv
  rw [hsmall.1,hsmall.2,mul_one,mul_one] at hm₀
  exact ⟨r,t,hru,htv,hm₀⟩

lemma exponent_diff {r t : ℕ} (h : t ≤ r) {u v : K}
    (he : u ^ p^r = v ^ p^t) : v = u ^ p^(r-t) := by
  apply (iterateFrobenius K p t).injective
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel h, he]

def shift (x : ι → K) (i j : ι) (k : ι) := (x k - x j)/(x i - x j)

lemma shift_inj {i j : ι} (hne : x i ≠ x j) (hx : Set.InjOn x ↑s) :
    Set.InjOn (shift x i j) ↑s := by
  intro a ha b hb e
  exact hx ha hb (sub_left_inj.mp (div_left_inj₀ (sub_ne_zero.mpr hne) |>.mp e))

lemma shift_one {i j : ι} (hne : x i ≠ x j) : shift x i j i - shift x i j j = 1 := by
  simp [shift, div_self (sub_ne_zero.mpr hne)]

lemma undo {r t : ℕ} (h : t ≤ r) {i j : ι} (hj : j ∈ s) (hx : x i ≠ x j)
    (hy : y i ≠ y j) (he : Match s (shift x i j) (shift y i j) (p^r) (p^t)) :
    ∃ c e : K, c ≠ 0 ∧ ∀ k ∈ s, y k = c * (x k) ^ p^(r-t) + e := by
  let c := (y i-y j) / (x i-x j)^p^(r-t)
  refine ⟨c, y j - c * (x j)^p^(r-t),
    div_ne_zero (sub_ne_zero.mpr hy) (pow_ne_zero _ (sub_ne_zero.mpr hx)), ?_⟩
  intro k hk
  have he' := exponent_diff p h (he k hk j hj)
  simp only [shift, sub_self, zero_div, sub_zero, div_pow, sub_pow_expChar_pow] at he'
  have heq := (div_eq_iff (sub_ne_zero.mpr hy)).mp he'
  rw [show y k = (y k-y j) + y j by abel, heq]
  unfold c
  rw [sub_pow_expChar_pow]
  ring

/-- A two-exponent theorem for injective point lists. Neither the field nor
the point set has to be a prime field. -/
theorem affine_frobenius (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : a < s.card) (ht : b < s.card) (ha : 0 < a) (hb : 0 < b)
    (hn : a = b ∨ a+b ≤ s.card+1) (hn' : a+b ≤ s.card+2)
    {w : K} (hw : w ≠ 0)
    (hm : ∀ k ∈ s, ∀ l ∈ s, (x k - x l)^a = w * (y k - y l)^b) :
    (∃ r : ℕ, p^r ≤ a ∧ ∃ c e : K, c ≠ 0 ∧ ∀ k ∈ s, y k = c * (x k) ^ p^r + e) ∨
    (∃ t : ℕ, p^t ≤ b ∧ ∃ c e : K, c ≠ 0 ∧ ∀ k ∈ s, x k = c * (y k) ^ p^t + e) := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (show 1 < s.card by omega)
  have hxi := hx.ne hi hj hne
  have hyi := hy.ne hi hj hne
  have he : Match s (shift x i j) (shift y i j) a b := by
    intro k hk l hl
    unfold shift
    rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      div_pow, div_pow, hm k hk l hl, hm i hi j hj, mul_div_mul_left _ _ hw]
  obtain ⟨r,t,hr,hτ,hk⟩ := paired_powers p (shift_inj hxi hx) (shift_inj hyi hy)
    hs ht ha hb hn hn' hi hj (shift_one hxi) (shift_one hyi) he
  have hpp : 0 < p := Nat.pos_of_ne_zero (expChar_ne_zero K p)
  rcases le_total t r with hr' | ht'
  · exact Or.inl ⟨r-t,(Nat.pow_le_pow_right hpp (Nat.sub_le r t)).trans hr,undo p hr' hj hxi hyi hk⟩
  exact Or.inr ⟨t-r,(Nat.pow_le_pow_right hpp (Nat.sub_le t r)).trans hτ,undo p ht' hj hyi hxi hk.flip⟩

/-- At only one more point than the degree, any proper factor already
forces an equality of normalized Frobenius powers. -/
theorem reducible {d : ℕ} (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : d < s.card) (hd : 0 < d)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hi' : x i - x j = 1) (hj' : y i - y j = 1)
    (hfa : (swap f).natDegree ≤ d) (hfb : f.natDegree ≤ d)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : Pure s x y f d v) (hh : Pure s y x (swap f) d u)
    (hr : ¬ Irreducible f) :
    ∃ r t : ℕ, p^r ≤ d ∧ p^t ≤ d ∧ Match s x y (p^r) (p^t) := by
  obtain ⟨hfd,hfc⟩ := pure_deg hx (hfa.trans_lt hs) hfb hv h
  obtain ⟨hsd,hsc⟩ := pure_deg hy (by rw [swap_swap_apply]; omega) hfa hu hh
  have hv' : IsUnit f.leadingCoeff := hfc.symm ▸ (isUnit_iff_ne_zero.mpr hv).map C
  have hu' : IsUnit (swap f).leadingCoeff := hsc.symm ▸ (isUnit_iff_ne_zero.mpr hu).map C
  obtain ⟨a,b,ha,h₁,hb,h₂,hab,hm⟩ := shorten hd hi hj hi' hj' hsd hfd hu' hv' hu hv h hh hr
  obtain ⟨r,t,hr,ht,h₃⟩ := paired_powers p hx hy (by omega) (by omega) ha hb
    (by omega) (by omega) hi hj hi' hj' hm
  exact ⟨r,t,by omega,by omega,h₃⟩

end PureFibers

/-!
# Large power cliques and subfield support

Uses Fibers.lean and Forces.lean. Work first in normalized coordinates
where the clique contains 0 and 1. The argument finds the actual
quadratic subfield when the canonical line is impossible.
-/

namespace SquareSupport

open Polynomial Polynomial.Bivariate Finset PureFibers

variable {E : Type*} [Field E] {S : Finset E} {p n k d a b : ℕ}

def Paired (S : Finset E) (q d : ℕ) : Prop :=
  Match S id (fun z => z^q) d d

def Short (S : Finset E) (p n d : ℕ) : Prop :=
  ∃ r t : ℕ, p^r ≤ d ∧ p^t ≤ d ∧
    Match S id (fun z => z ^ p^n) (p^r) (p^t)

def Line (S : Finset E) (q : ℕ) : Prop := ∀ z ∈ S, z^q = z

lemma small_divisor (hm : 0 < b) (hd : a ∣ b) (he : a ≠ b) :
    2*a ≤ b := by
  obtain ⟨k,rfl⟩ := hd
  have h : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  nlinarith

lemma equal_exponents (ha : a < S.card) (hb : b < S.card)
    (he : ∀ z ∈ S, z^a = z^b) : a = b := by
  have hp : (X : E[X])^a = X^b := by
    refine deg_eq (x := id) (s := S) Function.injective_id.injOn
      (by rwa [natDegree_X_pow]) (by rwa [natDegree_X_pow]) ?_
    simpa only [eval_pow, eval_X, id_eq]
  simpa using congrArg natDegree hp

variable [Fact p.Prime] [CharP E p] [Fintype E]

/-- Reduce either orientation using the involution on the ambient field. -/
lemma short_power (ho : Fintype.card E = (p^n)^2) (h₀ : (0:E) ∈ S)
    (h : Short S p n d) :
    ∃ k : ℕ, p^k ≤ d ∧ ∀ z ∈ S, z^(p^n) = z^(p^k) := by
  obtain ⟨r,t,hr,ht,he⟩ := h
  have hpp := (Fact.out : p.Prime).pos
  have h₁ (z : E) (hz : z ∈ S) : z^p^r = (z^p^n)^p^t := by
    have hn := (pow_pos hpp n).ne'
    simpa only [id_eq, zero_pow hn, sub_zero] using he z hz 0 h₀
  rcases le_total t r with e | e
  · exact ⟨r-t,(Nat.pow_le_pow_right hpp (Nat.sub_le _ _)).trans hr,
      fun z hz => exponent_diff p e (h₁ z hz)⟩
  refine ⟨t-r,(Nat.pow_le_pow_right hpp (Nat.sub_le _ _)).trans ht, ?_⟩
  intro z hz
  have he' := congrArg (fun x : E => x^p^n) (exponent_diff p e (h₁ z hz).symm)
  rwa [← pow_mul, mul_comm, pow_mul, ← pow_mul z, ← pow_two, ← ho, FiniteField.pow_card] at he'

omit [Fintype E] in
lemma short_of_size (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S)
    (hs : d < S.card) (hd : 0 < d) (hn : 2*d ≤ S.card+2)
    (hc : Paired S (p^n) d) : Short S p n d := by
  have hi : Set.InjOn (fun z : E => z^p^n) ↑S := (iterateFrobenius E p n).injective.injOn
  exact paired_powers p Function.injective_id.injOn hi hs hs hd hd (Or.inl rfl)
    (by omega) h₁ h₀ (by simp) (by rw [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero),
      one_pow,sub_zero]) hc

omit [Fact p.Prime] [CharP E p] in
lemma double (ho : Fintype.card E = (p^n)^2) (hk : ∀ z ∈ S, z^p^n = z^p^k) :
    Line S ((p^k)^2) := by
  intro z hz
  rw [pow_two, pow_mul, ← hk z hz, ← pow_mul, mul_comm, pow_mul, ← hk z hz, ← pow_mul,
    ← pow_two, ← ho, FiniteField.pow_card]

/-- A proper subfield of the quadratic field has at most its square-root size.
The period of the marked points therefore forces an odd exponent. -/
lemma odd_power (ho : Fintype.card E = (p^n)^2)
    (hh : 0 < k) (hkn : k < n) (hs : p^k < S.card)
    (hk : ∀ z ∈ S, z^p^n = z^p^k) : ∃ l : ℕ, 0 < l ∧ n = k*(2*l+1) := by
  let c := Nat.gcd (n-k) (2*k)
  have hpp := (Fact.out : p.Prime).one_lt
  have h₁ (z : E) (hz : z ∈ S) : Function.IsPeriodicPt (frobenius E p) (n-k) z := by
    change (frobenius E p)^[n-k] z = z
    rw [iterate_frobenius]
    exact (exponent_diff p hkn.le (hk z hz)).symm
  have h₂ (z : E) (hz : z ∈ S) : Function.IsPeriodicPt (frobenius E p) (2*k) z := by
    change (frobenius E p)^[2*k] z = z
    rw [iterate_frobenius, mul_comm, pow_mul]
    exact double ho hk z hz
  have he : c = 2*k := by
    by_contra hne
    have hle : 2*c ≤ 2*k := small_divisor (by omega) (Nat.gcd_dvd_right _ _) hne
    have hpos : 0 < c := Nat.gcd_pos_of_pos_right _ (by omega)
    have ht := equal_exponents ((Nat.pow_le_pow_right (by omega : 0 < p) (by omega : c ≤ k)).trans_lt hs)
      ((show 1 ≤ p^k by exact Nat.one_le_pow k p (by omega)).trans_lt hs : 1 < S.card)
      (fun z hz => by
        rw [pow_one, ← iterate_frobenius]
        exact (h₁ z hz).gcd (h₂ z hz))
    exact (one_lt_pow₀ hpp hpos.ne').ne' ht
  have hd : 2*k ∣ n-k := he ▸ Nat.gcd_dvd_left (n-k) (2*k)
  obtain ⟨l,hl⟩ := hd
  refine ⟨l, by by_contra! e; rw [Nat.eq_zero_of_le_zero e,mul_zero] at hl; omega, ?_⟩
  rw [mul_add,mul_one, ← mul_assoc, mul_comm k 2, ← hl]
  omega

omit [Fintype E] in
lemma gcd_match {u v : E} (hu : u ≠ 0)
    (ha : u^a = v^a) (hb : u^b = v^b) : u^(Nat.gcd a b) = v^(Nat.gcd a b) := by
  have hg : (v/u)^Nat.gcd a b = 1 := pow_gcd_eq_one.mpr
    ⟨by rw [div_pow, ← ha, div_self (pow_ne_zero _ hu)],
     by rw [div_pow, ← hb, div_self (pow_ne_zero _ hu)]⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ hu), one_mul] at hg
  exact hg.symm

omit [Fintype E] in
lemma step_match {u : E} (he : u^(a^2) = u) : u^(a+1) = (u^a)^(a+1) := by
  rw [pow_succ, pow_succ, ← pow_mul u, ← pow_two, he, mul_comm]

/-- The exponent bound in the two-list theorem excludes a proper subgroup
of the directions on any candidate quadratic subfield. -/
lemma forced_index (ho : Fintype.card E = (p^n)^2)
    (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S) (hd : 0 < d) (hs : p^k < S.card)
    (hp : 1 < p^k) (hk : ∀ z ∈ S, z^p^n = z^p^k)
    (hc : Paired S (p^n) d) : p^k+1 ∣ d := by
  let r := p^k
  let m := Nat.gcd d (r+1)
  by_contra h
  have hne : m ≠ r+1 := fun e => h (show r+1 ∣ d from e ▸ (Nat.gcd_dvd_left d (r+1)))
  have hle : 2*m ≤ p^k+1 := small_divisor (by omega) (Nat.gcd_dvd_right _ _) hne
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ hd
  have hmatch : Paired S (p^n) m := by
    intro z hz t ht
    by_cases he : z = t
    · rw [he, sub_self, sub_self]
    apply gcd_match (sub_ne_zero.mpr he) (hc z hz t ht)
    change (z-t)^(p^k+1) = (z^p^n - t^p^n)^(p^k+1)
    rw [hk z hz, hk t ht, ← sub_pow_char_pow]
    apply step_match
    rw [← pow_mul, sub_pow_char_pow, pow_mul p]
    exact congrArg₂ (· - ·) (double ho hk z hz) (double ho hk t ht)
  obtain ⟨e,h₁',he⟩ := short_power ho h₀
    (short_of_size h₀ h₁ (show m < S.card by omega) hm (by omega) hmatch)
  have := equal_exponents (h₁'.trans_lt (by omega)) hs (fun z hz => (he z hz).symm.trans (hk z hz))
  omega

omit [CharP E p] in
lemma subfield_card [DecidableEq E] {m : ℕ} (ho : Fintype.card E = (p^n)^2)
    (he : 0 < m) (hm : m ∣ n*2) :
    (univ.filter fun z : E => z^p^m = z).card = p^m := by
  classical
  have hp := (Fact.out : p.Prime).one_lt
  have ht : 1 < p^m := one_lt_pow₀ hp he.ne'
  let f := (X : E[X]) ^ p^m - X
  have hd : f ∣ X ^ Fintype.card E - X := by
    rw [ho, ← pow_mul]
    exact dvd_pow_pow_sub_self_of_dvd hm
  have hn : (X : E[X]) ^ Fintype.card E - X ≠ 0 :=
    X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hle := roots.le_of_dvd hn hd
  rw [FiniteField.roots_X_pow_card_sub_X] at hle
  have hsp : (X ^ Fintype.card E - X : E[X]).Splits := by
    rw [← Nat.card_eq_fintype_card]
    exact splits_X_pow_nat_card_sub_X
  have hc : (univ.filter fun z : E => z^p^m = z) = f.roots.toFinset := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Multiset.mem_toFinset]
    rw [mem_roots
      (show f ≠ 0 from X_pow_sub_X_ne_zero ht), IsRoot]
    simp [f, sub_eq_zero]
  rw [hc, Multiset.toFinset_card_of_nodup (Multiset.nodup_of_le hle univ.nodup),
    splits_iff_card_roots.mp (hsp.of_dvd hn hd)]
  exact natDegree_X_pow_sub_X ht

omit [Fintype E] in
lemma extend_fixed (hh : Line S (p^(k*2))) (hd : p^k+1 ∣ d)
    (he : ∃ l : ℕ, n = k*2*l+k) :
    Paired S (p^n) d := by
  obtain ⟨l,hl⟩ := he
  intro x hx y hy
  change (x-y)^d = (x^p^n-y^p^n)^d
  rw [← sub_pow_char_pow]
  have hs : Function.IsPeriodicPt (frobenius E p) (k*2) (x-y) := by
    change (frobenius E p)^[k*2] (x-y) = x-y
    rw [iterate_frobenius, sub_pow_char_pow, hh x hx, hh y hy]
  have hl' := hs.mul_const l
  change (frobenius E p)^[k*2*l] (x-y) = x-y at hl'
  rw [iterate_frobenius] at hl'
  rw [hl, pow_add, pow_mul, hl']
  obtain ⟨t,ht⟩ := hd
  rw [ht, pow_mul (x-y), pow_mul ((x-y)^p^k)]
  apply congrArg (fun a : E => a^t)
  apply step_match
  rw [← pow_mul, sub_pow_char_pow, hh x hx, hh y hy]

def Maximal (S : Finset E) (q d : ℕ) : Prop :=
  ∀ T, Paired T q d → S ⊆ T → T = S

/-- Classification with no assumption on the binomial row. -/
theorem field_support (ho : Fintype.card E = (p^n)^2)
    (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S)
    (hd : 0 < d) (hdq : d < p^n) (hs : d < S.card)
    (hc : Paired S (p^n) d) (hmax : Maximal S (p^n) d)
    (ha : Short S p n d) :
    (S.card = p^n ∧ ∀ z, z ∈ S ↔ z^p^n = z) ∨
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ n = k*(2*l+1) ∧ p^k+1 ∣ d ∧
      S.card = (p^k)^2 ∧ ∀ z, z ∈ S ↔ z^((p^k)^2) = z := by
  classical
  obtain ⟨k,hkd,hk⟩ := short_power ho h₀ ha
  have hkn : k < n := by
    by_contra! e
    exact hdq.not_ge ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos e).trans hkd)
  by_cases he : k = 0
  · left
    subst k
    simp only [pow_zero, pow_one] at hk
    let T := univ.filter (fun z : E => z^p^n = z)
    have hm (z : E) : z ∈ T ↔ z^p^n = z := by simp [T]
    have hTS : T = S := by
      apply hmax T _ (fun z hz => (hm z).mpr (hk z hz))
      intro x hx y hy
      exact congrArg (fun a : E => a^d) (congrArg₂ (· - ·) ((hm x).mp hx).symm ((hm y).mp hy).symm)
    rw [← hTS]
    exact ⟨subfield_card ho (by omega) (dvd_mul_right _ _),hm⟩
  right
  have hkp : 0 < k := Nat.pos_of_ne_zero he
  obtain ⟨l,hl,hln⟩ := odd_power ho hkp hkn (hkd.trans_lt hs) hk
  have hd' := forced_index ho h₀ h₁ hd (hkd.trans_lt hs)
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt he) hk hc
  let T := univ.filter (fun z : E => z^p^(k*2) = z)
  have hm (z : E) : z ∈ T ↔ z^p^(k*2) = z := by simp [T]
  have hTS : T = S := by
    apply hmax T (extend_fixed (fun z hz => (hm z).mp hz) hd' ⟨l,by rw [hln]; ring⟩)
    intro z hz
    apply (hm z).mpr
    rw [pow_mul]
    exact double ho hk z hz
  refine ⟨k,l,hkp,hl,hln,hd',?_,?_⟩
  · rw [← hTS, ← pow_mul]
    exact subfield_card ho (by omega) ⟨2*l+1, by rw [hln]; ring⟩
  intro z
  rw [← hTS, hm, pow_mul]

theorem large (ho : Fintype.card E = (p^n)^2)
    (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S)
    (hd : 0 < d) (hdq : d < p^n) (hs : d < S.card)
    (hc : Paired S (p^n) d) (hmax : Maximal S (p^n) d)
    (hn : 2*d ≤ S.card+2) :
    (S.card = p^n ∧ ∀ z, z ∈ S ↔ z^p^n = z) ∨
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ n = k*(2*l+1) ∧ p^k+1 ∣ d ∧
      S.card = (p^k)^2 ∧ ∀ z, z ∈ S ↔ z^((p^k)^2) = z :=
  field_support ho h₀ h₁ hd hdq hs hc hmax (short_of_size h₀ h₁ hs hd hn hc)

/-- A subfield of proper square order is too small for the original
Paley gap. -/
lemma no_short (ho : Fintype.card E = (p^n)^2)
    (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S)
    (hd : 2*d = p^n+1) (hs : d < S.card) (ht : S.card < p^n)
    (hc : Paired S (p^n) d) (hmax : Maximal S (p^n) d) : ¬ Short S p n d := by
  intro he
  rcases field_support ho h₀ h₁ (by omega) (by omega) hs hc hmax he with
    ⟨h,_⟩ | ⟨k,l,hk,hl,hln,_,hS,_⟩
  · omega
  have hp : 2 ≤ p^k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'
  have hL : 2*(p^k)^2 ≤ p^n := by
    rw [hln,pow_mul]
    exact (Nat.mul_le_mul_right _ hp).trans
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- Every hypothetical oversized nonmaximum maximal Paley clique
needs the full power index even before using the pure-fiber curve. -/
theorem no_smaller_index (ho : Fintype.card E = (p^n)^2)
    (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S)
    (hd : 2*d = p^n+1) (hs : d < S.card) (ht : S.card < p^n)
    (hc : Paired S (p^n) d) (hmax : Maximal S (p^n) d)
    (ha : a ∣ d) (he : a < d) : ¬ Paired S (p^n) a := by
  intro hm
  have hle := small_divisor (by omega) ha he.ne
  have ha' := Nat.pos_of_dvd_of_pos ha (by omega)
  obtain ⟨r,t,hr,ht',he'⟩ := short_of_size h₀ h₁ (by omega) ha' (by omega) hm
  exact no_short ho h₀ h₁ hd hs ht hc hmax ⟨r,t,by omega,by omega,he'⟩


/-- The square-root interpolant in a hypothetical counterexample is
irreducible even over an algebraic closure. -/
theorem irreducible_model (ho : Fintype.card E = (p^n)^2)
    (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S)
    (hd : 2*d = p^n+1) (hs : d < S.card) (ht : S.card < p^n)
    (hc : Paired S (p^n) d) (hmax : Maximal S (p^n) d)
    {K : Type*} [Field K] [CharP K p] (ι : E →+* K) :
    ∃ f : K[X][Y], Irreducible f ∧ (swap f).natDegree = d ∧ f.natDegree = d ∧
      Pure S ι (fun z => ι (z^p^n)) f d ((-1)^d) ∧
      Pure S (fun z => ι (z^p^n)) ι (swap f) d 1 := by
  have hx : Set.InjOn ι ↑S := ι.injective.injOn
  have hy : Set.InjOn (fun z : E => ι (z^p^n)) ↑S :=
    (ι.injective.comp (iterateFrobenius E p n).injective).injOn
  have he (a b : ℕ) :
      Match S ι (fun z => ι (z^p^n)) a b ↔ Match S id (fun z => z^p^n) a b := by
    simp only [Match, id_eq, ← map_sub, ← map_pow, ι.injective.eq_iff]
  obtain ⟨f, ha,hb,_,_,hf,hf'⟩ := interpolant hx hy hs hs ((he d d).mpr hc)
  refine ⟨f,?_,ha,hb,hf,hf'⟩
  by_contra hr
  obtain ⟨r,t,hr,ht',hm⟩ := PureFibers.reducible p hx hy hs
    (by omega) h₁ h₀ (by simp) (by
      rw [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero),
        one_pow, map_one, map_zero, sub_zero])
    ha.le hb.le one_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hf hf' hr
  exact no_short ho h₀ h₁ hd hs ht hc hmax ⟨r,t,hr,ht',(he _ _).mp hm⟩

end SquareSupport

/-!
# Exact large-clique classification in generalized Paley graphs

After Fibers, Forces and Subfields. Every clique with two distinct
members can be normalized by an affine transformation taking them
to 0 and 1. Work with these normalized cliques throughout.
-/

namespace SquareSupport

open Finset

variable {E : Type*} [Field E] {p n k l d m q : ℕ} {S : Finset E}

def Exceptional (p n d k : ℕ) : Prop :=
  0 < k ∧ (∃ a : ℕ, 0 < a ∧ n = k*(2*a+1)) ∧
    p^k+1 ∣ d ∧ 2*d ≤ (p^k)^2+2

/-- Two distinct divisors of this form cannot both explain a
large clique. The complementary divisors would be distinct positive
integers below r but congruent modulo r. -/
lemma no_two_scales {r s : ℕ} (hd : 0 < d) (hr : 1 < r)
    (hle : 2*d ≤ r^2 + 2) (hrs : r < s) (hdiv : r ∣ s)
    (h₁ : r + 1 ∣ d) (h₂ : s + 1 ∣ d) : False := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have hb' : 0 < b := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hb; omega
  have hba : b < a := by
    by_contra! h
    have ht := Nat.mul_le_mul_left (r+1) h
    have hu := Nat.mul_lt_mul_of_pos_right (show r+1 < s+1 by omega) hb'
    omega
  have har : a < r := by
    by_contra! h
    have hu := Nat.mul_le_mul_left (r+1) h
    nlinarith
  have h : r ∣ a-b := by
    rw [add_mul,one_mul] at ha hb
    rw [show a-b = s*b-r*a by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left hdiv _) (dvd_mul_right _ _)
  have := Nat.le_of_dvd (by omega) h
  omega

lemma exceptional_unique (hp : 1 < p) (hd : 0 < d)
    (h : Exceptional p n d k) (h' : Exceptional p n d l) : k = l := by
  rcases lt_trichotomy k l with he|he|he
  · exact (no_two_scales hd (one_lt_pow₀ hp h.1.ne') h.2.2.2
      (pow_lt_pow_right₀ hp he) (pow_dvd_pow p he.le) h.2.2.1 h'.2.2.1).elim
  · exact he
  · exact (no_two_scales hd (one_lt_pow₀ hp h'.1.ne') h'.2.2.2
      (pow_lt_pow_right₀ hp he) (pow_dvd_pow p he.le) h'.2.2.1 h.2.2.1).elim

variable [Fintype E]

lemma maximal_extension (hc : Paired S q d) :
    ∃ T, S ⊆ T ∧ Paired T q d ∧ Maximal T q d := by
  classical
  let f := univ.filter (fun T : Finset E => S ⊆ T ∧ Paired T q d)
  have hs : S ∈ f := mem_filter.mpr ⟨mem_univ _,Subset.rfl,hc⟩
  obtain ⟨T,hT,ht⟩ := exists_max_image f Finset.card ⟨_,hs⟩
  obtain ⟨_,hST,hp⟩ := mem_filter.mp hT
  refine ⟨T,hST,hp,?_⟩
  intro U hu htu
  exact (eq_of_subset_of_card_le htu
    (ht U (mem_filter.mpr ⟨mem_univ _,hST.trans htu,hu⟩))).symm

/-- Fixed-point sets in the ambient field. -/
def Full (S : Finset E) (r : ℕ) : Prop :=
  S.card = r ∧ ∀ z, z ∈ S ↔ z^r = z

omit [Fintype E] in
lemma Full.eq {T : Finset E} {r : ℕ} (h : Full S r) (h' : Full T r) : S = T := by
  ext x
  exact (h.2 x).trans (h'.2 x).symm

lemma exceptional_small (hp : 1 < p) (he : Exceptional p n d k) : (p^k)^2 < p^n := by
  obtain ⟨a,ha,hn⟩ := he.2.1
  rw [← pow_mul]
  apply pow_lt_pow_right₀ hp
  rw [hn]
  exact Nat.mul_lt_mul_of_pos_left (by omega) he.1

variable [Fact p.Prime] [CharP E p]

omit [Fintype E] in
lemma exceptional_exterior (h : Full S ((p^k)^2)) (he : Exceptional p n d k) :
    ¬ Line S (p^n) := by
  intro hL
  have hp : 1 < p^k := one_lt_pow₀ (Fact.out : p.Prime).one_lt he.1.ne'
  have hc : p^k < S.card := h.1.symm ▸ (by rw [pow_two]; exact lt_mul_of_one_lt_right (by omega) hp)
  apply hp.ne'
  apply equal_exponents hc (hp.trans hc)
  intro z hz
  obtain ⟨a,_,hn⟩ := he.2.1
  have hs : Function.IsPeriodicPt (frobenius E p) (k*2) z := by
    change (frobenius E p)^[k*2] z = z
    rw [iterate_frobenius,pow_mul]
    exact (h.2 z).mp hz
  have hs' := hs.mul_const a
  change (frobenius E p)^[k*2*a] z = z at hs'
  rw [iterate_frobenius] at hs'
  have hz' := hL z hz
  rw [hn,mul_add,← mul_assoc,mul_one,pow_add,pow_mul,hs'] at hz'
  rw [hz',pow_one]

/-- Range of the power map on a finite cyclic group. -/
lemma cyclic_root {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {a : ℕ} (h : Nat.card G = m*a) (x : G) : (∃ y, y^m = x) ↔ x^a = 1 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [← pow_mul, ← h]
    exact pow_card_eq_one'
  intro hx
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hc := (Subgroup.zpowers g).eq_top_of_card_eq ((Nat.card_zpowers g).trans hg)
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (show x ∈ Subgroup.zpowers g by rw [hc]; exact Subgroup.mem_top _)
  have hp : (0:ℤ) < a := by
    have ht := Nat.card_pos (α := G)
    rw [h] at ht
    exact_mod_cast (Nat.pos_of_mul_pos_left ht)
  have he : (orderOf g : ℤ) ∣ i * (a : ℤ) :=
    orderOf_dvd_iff_zpow_eq_one.mpr (by rw [zpow_mul,zpow_natCast,hx])
  rw [hg,h,Nat.cast_mul] at he
  obtain ⟨l,hl⟩ := he
  have hi : i = m * l := mul_right_cancel₀ hp.ne' (by rw [hl, mul_right_comm])
  exact ⟨g^l, by rw [hi,mul_comm,zpow_mul,zpow_natCast]⟩

omit [Fact p.Prime] [CharP E p] in
lemma power_pair (ho : Fintype.card E = q^2) (hp : 1 < q)
    (hm : 0 < m) (hd : 0 < d) (hmq : m*d = q+1) (z : E) :
    (∃ y, y^m = z) ↔ z^d = (z^q)^d := by
  by_cases hz : z = 0
  · subst z
    rw [zero_pow hd.ne', zero_pow (by omega : q ≠ 0)]
    exact ⟨fun _ => (zero_pow hd.ne').symm, fun _ => ⟨0,zero_pow hm.ne'⟩⟩
  have eq : Nat.card Eˣ = m*((q-1)*d) := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,ho,mul_left_comm m,hmq]
    simpa [mul_comm] using Nat.sq_sub_sq q 1
  let u := Units.mk0 z hz
  have red : (∃ y, y^m = z) ↔ ∃ y : Eˣ, y^m = u := by
    constructor
    · rintro ⟨v,hv⟩
      have h : v ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hv; exact hz hv.symm
      exact ⟨Units.mk0 v h, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hv)⟩
    · rintro ⟨v,hv⟩
      exact ⟨v, by rw [← Units.val_pow_eq_pow_val, hv]; rfl⟩
  rw [red,cyclic_root eq]
  have ht : q*d=(q-1)*d+d := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  rw [← pow_mul,ht,pow_add]
  constructor
  · intro hu
    have hy : z^((q-1)*d) = 1 := by
      change (u:E)^_ = _
      rw [← Units.val_pow_eq_pow_val,hu,Units.val_one]
    rw [hy,one_mul]
  intro he
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact mul_right_cancel₀ (pow_ne_zero d hz) (by rw [one_mul]; exact he.symm)

/-- The large exceptional subfield, when present, is already maximal.
A larger normalized clique could only lie in the canonical field or
have another eligible index, and both routes are excluded. -/
theorem classified (ho : Fintype.card E = (p^n)^2)
    (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S) (hd : 3 ≤ d) (hq : 2*d ≤ p^n+1) :
    (Paired S (p^n) d ∧ Maximal S (p^n) d ∧ 2*d ≤ S.card+2) ↔
      Full S (p^n) ∨ ∃ k, Exceptional p n d k ∧ Full S ((p^k)^2) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hs {T : Finset E} (h : S ⊆ T) (hc : Paired T (p^n) d)
      (hm : Maximal T (p^n) d) (hsize : 2*d ≤ T.card+2) :
      Full T (p^n) ∨ ∃ k, Exceptional p n d k ∧ Full T ((p^k)^2) := by
    rcases large ho (h h₀) (h h₁) (by omega : 0 < d) (by omega)
      (by omega) hc hm hsize with h|⟨k,a,hk,ha,hn,he,hr,hf⟩
    · exact Or.inl h
    exact Or.inr ⟨k,⟨hk,⟨a,ha,hn⟩,he,by omega⟩,hr,hf⟩
  constructor
  · rintro ⟨hc,hm,hsize⟩
    exact hs Subset.rfl hc hm hsize
  intro h
  have hsize : 2*d ≤ S.card+2 := by
    rcases h with ⟨e,_⟩|⟨k,he,hr,_⟩
    · omega
    rw [hr]
    exact he.2.2.2
  have hc : Paired S (p^n) d := by
    rcases h with h|⟨k,he,hr⟩
    · intro x hx y hy
      exact congrArg (fun a => a^d) (congrArg₂ (· - ·)
        ((h.2 x).mp hx).symm ((h.2 y).mp hy).symm)
    obtain ⟨a,_,hn⟩ := he.2.1
    apply extend_fixed (k:=k) _ _ ⟨a,by rw [hn]; ring⟩
    · intro z hz
      rw [pow_mul]
      exact (hr.2 z).mp hz
    · exact he.2.2.1
  obtain ⟨T,hst,hct,hmt⟩ := maximal_extension hc
  have hle := card_le_card hst
  have eq : S = T := by
    rcases hs hst hct hmt (by omega) with hT|⟨l,hl,hT⟩
    · rcases h with h|⟨k,he,hr⟩
      · exact h.eq hT
      exact (exceptional_exterior hr he (fun z hz => (hT.2 z).mp (hst hz))).elim
    rcases h with h|⟨k,he,hr⟩
    · have := exceptional_small hp hl
      rw [h.1,hT.1] at hle
      omega
    have hu := exceptional_unique hp (by omega) he hl
    subst l
    exact hr.eq hT
  exact ⟨hc,eq.symm ▸ hmt,hsize⟩

end SquareSupport

open SquareSupport Finset

/-- Among normalized maximal power cliques at or above the linear threshold
there is exactly the canonical field and at most one further subfield.
The arithmetic test for the second field is necessary and sufficient. -/
theorem Conjectures.ArxivProblems.GeneralizedPaleyStability :
    (by
  classical
  exact ∀ (E : Type*) [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p]
      (n m d : ℕ), Fintype.card E = (p^n)^2 → 2 ≤ m → 3 ≤ d → m*d = p^n+1 →
    let I : Set ℕ := {k | 0 < k ∧ (∃ a : ℕ, 0 < a ∧ n = k*(2*a+1)) ∧
      p^k+1 ∣ d ∧ 2*d ≤ (p^k)^2+2}
    let C := fun S : Finset E => ∀ x ∈ S, ∀ y ∈ S, ∃ z : E, z^m = x-y
    let F := fun (S : Finset E) (r : ℕ) => S.card = r ∧ ∀ z, (z ∈ S ↔ z^r = z)
    I.Subsingleton ∧ ∀ S : Finset E, (0:E) ∈ S → (1:E) ∈ S →
      ((C S ∧ (∀ T, C T → S ⊆ T → T = S) ∧ 2*d ≤ S.card+2) ↔
        F S (p^n) ∨ ∃ k ∈ I, F S ((p^k)^2))) := by
  intro K _ _ l hp _ r a b ho ha hb h I C F
  have hq := (Nat.mul_le_mul_right b ha).trans_eq h
  have hc (T : Finset K) : C T ↔ Paired T (l^r) b := by
    have he (x y : K) : (∃ z : K, z^a = x-y) ↔ (x-y)^b = (x^l^r-y^l^r)^b := by
      rw [← sub_pow_char_pow, power_pair ho (by omega) (by omega) (by omega) h]
    exact ⟨fun h x hx y hy => (he x y).mp (h x hx y hy),
      fun h x hx y hy => (he x y).mpr (h x hx y hy)⟩
  refine ⟨fun _ hk _ hj => exceptional_unique hp.out.one_lt (by omega) hk hj,?_⟩
  intro T h₀ h₁
  simp only [hc]
  exact classified ho h₀ h₁ hb hq
