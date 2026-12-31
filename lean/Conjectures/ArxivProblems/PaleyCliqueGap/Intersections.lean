import Mathlib

/-!
# Polynomial intersections and the moving determinant

The Sylvester matrix bounds are the rectangular version of PairedCharts.
For multiplicity we lift nonsingular marks one order at a time.
-/

noncomputable section

namespace PaleyCurve

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K] {ι : Type*}

/-- Degree in the coefficient variable. -/
def xdeg (f : K[X][Y]) : ℕ := (swap f).natDegree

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

lemma coeff_bound (f : K[X][Y]) (j : ℕ) : (f.coeff j).natDegree ≤ xdeg f := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

/-- Bidegrees give the sharp columnwise bound on a Sylvester determinant. -/
theorem elimination_bound (f g : K[X][Y]) :
    (resultant f g).natDegree ≤ f.natDegree * xdeg g + g.natDegree * xdeg f := by
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  rw [Fin.sum_univ_add]
  apply Nat.add_le_add
  · refine (sum_le_card_nsmul _ _ (xdeg g) ?_).trans ?_
    · intro i _
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact coeff_bound g _
      · simp
    · simp
  · refine (sum_le_card_nsmul _ _ (xdeg f) ?_).trans ?_
    · intro i _
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact coeff_bound f _
      · simp
    · simp

private lemma ppEval (f : K[X][Y]) (q : K[X]) (a : K) :
    (f.eval q).eval a = f.evalEval a (q.eval a) := by
  rw [← map_evalRingHom_eval, eval_map]
  exact (eval₂_hom (p := f) (evalRingHom a) q).symm

/-- Polynomial lifting suffices for any finite contact order. -/
lemma lift_branch {f : K[X][Y]} {a b : K} (hz : f.evalEval a b = 0)
    (hd : f.derivative.evalEval a b ≠ 0) (m : ℕ) :
    ∃ q : K[X], q.eval a = b ∧ (X - C a)^m ∣ f.eval q := by
  induction m with
  | zero => exact ⟨C b, eval_C, by simp⟩
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨C b, eval_C, by rw [pow_one, dvd_iff_isRoot]; exact hz⟩
    obtain ⟨q, hq, r, hr⟩ := ih
    let z := X - C a
    let c := -r.eval a / f.derivative.evalEval a b
    let w := z^m * C c
    have hw : w.eval a = 0 := by simp [w, z, hm]
    refine ⟨q + w, by rw [eval_add, hw, add_zero, hq], ?_⟩
    obtain ⟨t, ht⟩ := exists_mul_sq_add_linear_part_eq_eval_add f q w
    have hz' : z ∣ t * z^m * C c ^ 2 + f.derivative.eval q * C c + r := by
      rw [show z = X - C a from rfl, dvd_iff_isRoot, IsRoot.def]
      simp only [eval_add, eval_mul, eval_pow, eval_C, ppEval, hq]
      simp [hm, c]
      field_simp
      ring
    change z^(m+1) ∣ _
    rw [← ht, hr, pow_succ]
    convert mul_dvd_mul_left (z ^ m) hz' using 1
    simp only [w, z]
    ring

theorem divides_of_contact {f g : K[X][Y]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) {s : Finset ι} {x y : ι → K} (hx : Function.Injective x)
    (ha : ∀ i ∈ s, f.evalEval (x i) (y i) = 0)
    (hd' : ∀ i ∈ s, f.derivative.evalEval (x i) (y i) ≠ 0)
    {m : ℕ}
    (hb : ∀ i ∈ s, ∀ q : K[X], q.eval (x i) = y i → (X - C (x i))^m ∣ g.eval q)
    (hn : f.natDegree * xdeg g + g.natDegree * xdeg f < s.card * m) : f ∣ g := by
  classical
  have hp := hf.isPrimitive hd
  have hz : resultant f g = 0 := by
    obtain ⟨u, v, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant f g
      (le_refl f.natDegree) (le_refl g.natDegree) (Or.inl hd)
    have hdiv : (∏ i ∈ s, (X - C (x i)) ^ m) ∣ resultant f g := by
      apply Finset.prod_dvd_of_coprime (fun i _ j _ h => (pairwise_coprime_X_sub_C hx h).pow)
      intro i hi
      obtain ⟨q, hq, hdq⟩ := lift_branch (ha i hi) (hd' i hi) m
      have he' := congrArg (eval q) he
      simp only [eval_add, eval_mul, eval_C] at he'
      rw [← he']
      exact dvd_add (dvd_mul_of_dvd_left hdq _) (dvd_mul_of_dvd_left (hb i hi q hq) _)
    by_contra h
    have ht := (natDegree_le_of_dvd hdiv h).trans (elimination_bound f g)
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (x i)).pow m)] at ht
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at ht
    exact hn.not_ge ht
  let ρ := algebraMap K[X] (FractionRing K[X])
  have hinj := IsFractionRing.injective K[X] (FractionRing K[X])
  have hzero : resultant (f.map ρ) (g.map ρ) = 0 := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map, hz, map_zero]
  have hfi : Irreducible (f.map ρ) := hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  apply hp.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing K[X])
  by_contra h
  exact (resultant_eq_zero_iff.mp hzero).2 (hfi.coprime_iff_not_dvd.mpr h)

variable {s : Finset ι} {x y : ι → K}

/-- An irreducible primitive biform that shares enough points with a second
one divides it. Only the first projection has to distinguish the points. -/
theorem divides_of_many {f g : K[X][Y]} (hf : Irreducible f) 
    (hd : f.natDegree ≠ 0) (hx : Set.InjOn x ↑s)
    (ha : ∀ i ∈ s, f.evalEval (x i) (y i) = 0)
    (hb : ∀ i ∈ s, g.evalEval (x i) (y i) = 0)
    (hn : f.natDegree * xdeg g + g.natDegree * xdeg f < s.card) : f ∣ g := by
  have hp := hf.isPrimitive hd
  have hz : resultant f g = 0 := by
    obtain ⟨p, q, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant f g
      (le_refl f.natDegree) (le_refl g.natDegree) (Or.inl hd)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx.injective
    · intro i
      have hi := congrArg (evalEval (x i) (y i)) he
      simpa only [evalEval_add, evalEval_mul, evalEval_C, ha i i.property, hb i i.property,
        zero_mul, zero_add, eq_comm] using! hi
    · simpa using (elimination_bound f g).trans_lt hn
  let ρ := algebraMap K[X] (FractionRing K[X])
  have hinj := IsFractionRing.injective K[X] (FractionRing K[X])
  have hzero : resultant (f.map ρ) (g.map ρ) = 0 := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map, hz, map_zero]
  have hfi : Irreducible (f.map ρ) := hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  apply hp.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing K[X])
  by_contra h
  exact (resultant_eq_zero_iff.mp hzero).2 (hfi.coprime_iff_not_dvd.mpr h)

theorem xdeg_derivative_le (F : K[X][Y]) : xdeg F.derivative ≤ xdeg F := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext j
  rw [coeff_swap, coeff_derivative]
  change _ = (0 : K[X]).coeff j
  rw [coeff_zero, ← Nat.cast_succ]
  apply coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt natDegree_mul_le
  simpa only [natDegree_natCast, add_zero] using (coeff_bound F (j + 1)).trans_lt hi

theorem derivative_ne_of_small {p : ℕ} [CharP K p] {F : K[X][Y]}
    (hF : F ≠ 0) (hd : F.natDegree ≠ 0) (hp : F.natDegree < p) :
    F.derivative ≠ 0 := by
  have hcast : (F.natDegree : K[X]) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K[X] p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd) hp
  intro h
  have he := coeff_derivative F (F.natDegree - 1)
  rw [h, coeff_zero, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)] at he
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hF) hcast) he.symm

theorem divides_many_contact [Fintype ι] {p m f : ℕ} [CharP K p]
    {F G : K[X][Y]} (hF : Irreducible F) (hFx : xdeg F = f) (hFy : F.natDegree = f)
    (hf : 0 < f) (hfp : f < p) (hx : Function.Injective x)
    (ha : ∀ i, F.evalEval (x i) (y i) = 0)
    (hb : ∀ i, ∀ q : K[X], q.eval (x i) = y i → (X - C (x i))^m ∣ G.eval q)
    (hn : f * xdeg G + G.natDegree * f < (Fintype.card ι - 2 * f ^ 2) * m) : F ∣ G := by
  classical
  let bad := univ.filter (fun i => F.derivative.evalEval (x i) (y i) = 0)
  have hd : F.natDegree ≠ 0 := by omega
  have hbcount : bad.card ≤ 2 * f ^ 2 := by
    by_contra! h
    have hdvd : F ∣ F.derivative := by
      refine divides_of_many hF hd (s := bad) hx.injOn (fun i _ => ha i)
        (fun i hi => (mem_filter.mp hi).2) ?_
      rw [hFx, hFy]
      refine lt_of_le_of_lt ?_ h
      have h1 : xdeg F.derivative ≤ f := (xdeg_derivative_le F).trans hFx.le
      have h2 := natDegree_derivative_lt hd
      nlinarith
    have hne := derivative_ne_of_small hF.ne_zero hd (hFy.trans_lt hfp)
    exact (natDegree_derivative_lt hd).not_ge (natDegree_le_of_dvd hdvd hne)
  refine divides_of_contact hF hd (s := univ \ bad) hx (fun i _ => ha i)
    (fun i hi => ?_) (fun i _ => hb i) ?_
  · intro hi'
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hi'⟩)
  · rw [hFx, hFy, card_sdiff_of_subset (subset_univ _), card_univ]
    exact hn.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hbcount _))

section Rectangles

variable (K) in
/-- Polynomial box with both degrees bounded by k. -/
def box (k : ℕ) : Submodule K K[X][Y] := by
  refine { add_mem' := ?_, carrier := {P | xdeg P ≤ k ∧ P.natDegree ≤ k},
           zero_mem' := by simp [xdeg], smul_mem' := ?_ }
  · intro a b ha hb
    refine ⟨?_, (natDegree_add_le _ _).trans (max_le ha.2 hb.2)⟩
    rw [xdeg, map_add]
    exact (natDegree_add_le _ _).trans (max_le ha.1 hb.1)
  · intro r a ha
    refine ⟨?_, (natDegree_smul_le _ _).trans ha.2⟩
    rw [xdeg, map_smul]
    exact (natDegree_smul_le _ _).trans ha.1

lemma mem_box {k : ℕ} {P : K[X][Y]} : P ∈ box K k ↔ xdeg P ≤ k ∧ P.natDegree ≤ k :=
  Iff.rfl

lemma mul_mem_box {k j : ℕ} {P Q : K[X][Y]}
    (hP : P ∈ box K k) (hQ : Q ∈ box K j) : P * Q ∈ box K (k+j) := by
  rw [mem_box] at *
  refine ⟨?_, natDegree_mul_le.trans (Nat.add_le_add hP.2 hQ.2)⟩
  rw [xdeg, map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1)

lemma pow_mem_box {k : ℕ} {P : K[X][Y]} (hP : P ∈ box K k) (n : ℕ) :
    P ^ n ∈ box K (n * k) := by
  rw [mem_box] at *
  refine ⟨?_, natDegree_pow_le.trans (Nat.mul_le_mul_left n hP.2)⟩
  rw [xdeg, map_pow]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left n hP.1)

def getCoeffs (k : ℕ) : box K k →ₗ[K] Fin (k+1) → Fin (k+1) → K where
  toFun P i j := ((P : K[X][Y]).coeff i).coeff j
  map_add' := by intro a b; ext; simp
  map_smul' := by intro a b; ext; simp

lemma getCoeffs_injective (k : ℕ) : Function.Injective (getCoeffs (K := K) k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P hP
  have hd := mem_box.mp P.property
  apply Subtype.ext
  change (P : K[X][Y]) = 0
  ext i j
  rw [coeff_zero, coeff_zero]
  by_cases hi : i < k + 1
  · by_cases hj : j < k + 1
    · exact congrFun (congrFun hP ⟨i,hi⟩) ⟨j,hj⟩
    · exact coeff_eq_zero_of_natDegree_lt ((coeff_bound P.val i).trans_lt (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (show P.val.natDegree < i by omega), coeff_zero]

lemma getCoeffs_surjective (k : ℕ) : Function.Surjective (getCoeffs (K := K) k) := by
  intro v
  let P := ∑ a : Fin (k+1), ∑ b : Fin (k+1), monomial a (monomial b (v a b))
  have hp : P ∈ box K k := by
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    rw [mem_box, xdeg, swap_monomial_monomial]
    exact ⟨(natDegree_monomial_le _).trans (Nat.le_of_lt_succ b.isLt),
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ a.isLt)⟩
  refine ⟨⟨P,hp⟩, ?_⟩
  ext i j
  change (P.coeff i).coeff j = _
  unfold P
  rw [finsetSum_coeff, sum_eq_single i]
  · simp only [finsetSum_coeff, coeff_monomial_same, coeff_monomial_apply, Fin.val_inj]
    simp
  · intro a _ hai
    simp only [finsetSum_coeff, coeff_monomial_apply, Fin.val_inj, ite_eq_right hai, sum_const_zero]
  · simp

instance finiteBox (k : ℕ) : FiniteDimensional K (box K k) :=
  FiniteDimensional.of_injective _ (getCoeffs_injective _)

lemma finrank_box (k : ℕ) :
    Module.finrank K (box K k) = (k+1)^2 := by
  rw [(LinearEquiv.ofBijective _ ⟨getCoeffs_injective (K := K) k,
    getCoeffs_surjective k⟩).finrank_eq, Module.finrank_pi_fintype]
  simp [sq]

end Rectangles

end PaleyCurve

end
