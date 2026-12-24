import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Params

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: restricted sumsets (Lemma 4.4)

For an odd prime `q`, `L ⊆ 𝔽_q` with `|L| = ℓ` and a set `R` of forbidden differences,
`|{u + v : u, v ∈ L, u - v ∉ R}| ≥ min (q, 2ℓ - 1 - 2|R|)` (`card_restrictedSumset_ge`).

The proof follows Luo–Wu.  If `2ℓ > q + |R|`, a pigeonhole argument gives all of `𝔽_q`.
Otherwise the polynomial `∏_{b ∈ C} (X + Y - b) ∏_{s ∈ R} (X - Y - s)` vanishes on `L × L`;
by the Combinatorial Nullstellensatz all its top coefficients in the window
`j < ℓ, w - j < ℓ` vanish.  These are the coefficients of `(Z + 1)^d (Z - 1)^a`, which then
has at most `d` nonzero terms although `-1` is a root of multiplicity `d`; a Vandermonde
argument (`card_support_gt_of_pow_dvd`) rules this out.

Corollaries for Proposition 4.5:
* `card_farSumset_ge` : pairs at circular distance `> H` give `≥ min (q, 2ℓ - 4H - 3)` sums;
* `card_distinctSumset_ge` : distinct pairs give `≥ min (q, 2ℓ - 3)` sums (Erdős–Heilbronn);
* `card_add_ge` : Cauchy–Davenport `|A + B| ≥ |A| + |B| - 1` when `|A| + |B| ≤ q`.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

open Finset

/-! ### A sparsity lemma for polynomials with a multiple root -/

section Sparse

open Polynomial

variable {F : Type*} [Field F]

/-- The Euler operator `θ g = X g'`. -/
noncomputable def euler (g : F[X]) : F[X] := X * derivative g

theorem coeff_euler (g : F[X]) (n : ℕ) : (euler g).coeff n = (n : F) * g.coeff n := by
  unfold euler
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem coeff_euler_iterate (g : F[X]) (k n : ℕ) :
    (euler^[k] g).coeff n = (n : F) ^ k * g.coeff n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_euler, ih]
    ring

theorem pow_dvd_euler_iterate {f : F[X]} {c : F} {d : ℕ} (h : (X - C c) ^ d ∣ f) (k : ℕ) :
    (X - C c) ^ (d - k) ∣ euler^[k] f := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := pow_sub_one_dvd_derivative_of_pow_dvd ih
    rw [Nat.sub_sub] at this
    exact dvd_mul_of_dvd_right this X

theorem natDegree_euler_iterate_le (f : F[X]) (k : ℕ) :
    (euler^[k] f).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_euler_iterate, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

theorem eval_euler_iterate (f : F[X]) (c : F) (k : ℕ) :
    (euler^[k] f).eval c = ∑ e ∈ f.support, (e : F) ^ k * f.coeff e * c ^ e := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_euler_iterate_le f k))]
  simp_rw [coeff_euler_iterate]
  symm
  apply Finset.sum_subset
  · intro e he
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_natDegree_of_mem_supp e he)
  · intro e _ he
    rw [mem_support_iff, not_not] at he
    rw [he]
    ring

/-- A nonzero polynomial with a nonzero root of multiplicity `≥ d` has more than `d` nonzero
coefficients, provided its exponents stay distinct in `F`. -/
theorem card_support_gt_of_pow_dvd {f : F[X]} (hf : f ≠ 0) {c : F} (hc : c ≠ 0) {d : ℕ}
    (hdvd : (X - C c) ^ d ∣ f)
    (hinj : ∀ e₁ ∈ f.support, ∀ e₂ ∈ f.support, (e₁ : F) = (e₂ : F) → e₁ = e₂) :
    d < f.support.card := by
  by_contra hcon
  rw [not_lt] at hcon
  have hspos : 0 < f.support.card :=
    Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hf (support_eq_empty.1 h))
  let σ : Fin f.support.card ≃ f.support := f.support.equivFin.symm
  have hσ : ∀ i, (σ i : ℕ) ∈ f.support := fun i => (σ i).2
  let E : Fin f.support.card → F := fun i => ((σ i : ℕ) : F)
  have hE : Function.Injective E := by
    intro i j hij
    have h1 : (σ i : ℕ) = (σ j : ℕ) := hinj _ (hσ i) _ (hσ j) hij
    exact σ.injective (Subtype.ext h1)
  let v : Fin f.support.card → F := fun i => f.coeff (σ i) * c ^ (σ i : ℕ)
  -- the moments `∑ E_i^k v_i` vanish for `k < s`
  have hmom : ∀ k : Fin f.support.card, ∑ i : Fin f.support.card, E i ^ (k : ℕ) * v i = 0 := by
    intro k
    have hk : (k : ℕ) < d := lt_of_lt_of_le k.2 hcon
    have hroot : (euler^[k] f).eval c = 0 := by
      have h1 := pow_dvd_euler_iterate hdvd k
      have h2 : X - C c ∣ euler^[k] f :=
        (dvd_pow_self _ (by omega : d - k ≠ 0)).trans h1
      exact dvd_iff_isRoot.1 h2
    calc ∑ i : Fin f.support.card, E i ^ (k : ℕ) * v i
        = ∑ i : Fin f.support.card,
            (fun x : f.support => ((x : ℕ) : F) ^ (k : ℕ) * f.coeff x * c ^ (x : ℕ))
            (σ i) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [E, v]
          ring
      _ = ∑ x : f.support, ((x : ℕ) : F) ^ (k : ℕ) * f.coeff x * c ^ (x : ℕ) :=
          Equiv.sum_comp σ
            (fun x : f.support => ((x : ℕ) : F) ^ (k : ℕ) * f.coeff x * c ^ (x : ℕ))
      _ = ∑ x ∈ f.support, (x : F) ^ (k : ℕ) * f.coeff x * c ^ x :=
          Finset.sum_coe_sort f.support (fun x => (x : F) ^ (k : ℕ) * f.coeff x * c ^ x)
      _ = 0 := by rw [← eval_euler_iterate]; exact hroot
  have hmv : Matrix.mulVec (Matrix.transpose (Matrix.vandermonde E)) v = 0 := by
    funext k
    exact hmom k
  have hdet : (Matrix.transpose (Matrix.vandermonde E)).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.2 hE
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
  have h0 : f.coeff (σ ⟨0, hspos⟩) * c ^ (σ ⟨0, hspos⟩ : ℕ) = 0 := by
    have : v ⟨0, hspos⟩ = 0 := by rw [hv]; rfl
    exact this
  have hcoeff : f.coeff (σ ⟨0, hspos⟩) ≠ 0 := mem_support_iff.1 (hσ _)
  exact hcoeff ((mul_eq_zero.1 h0).resolve_right (pow_ne_zero _ hc))

end Sparse

/-! ### The restricted sumset -/

section Sumset

variable {q : ℕ}

/-- The restricted sumset `{u + v : u, v ∈ L, u - v ∉ R}`. -/
def restrictedSumset (L R : Finset (ZMod q)) : Finset (ZMod q) :=
  ((L ×ˢ L).filter fun x => x.1 - x.2 ∉ R).image fun x => x.1 + x.2

theorem mem_restrictedSumset {L R : Finset (ZMod q)} {b : ZMod q} :
    b ∈ restrictedSumset L R ↔ ∃ u ∈ L, ∃ v ∈ L, u - v ∉ R ∧ u + v = b := by
  constructor
  · intro hb
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_filter, Finset.mem_product] at huv
    exact ⟨u, huv.1.1, v, huv.1.2, huv.2, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact Finset.mem_image.2
      ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, huv⟩, rfl⟩

theorem restrictedSumset_anti {L R R' : Finset (ZMod q)} (h : R ⊆ R') :
    restrictedSumset L R' ⊆ restrictedSumset L R := by
  intro b hb
  rw [mem_restrictedSumset] at hb ⊢
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := hb
  exact ⟨u, hu, v, hv, fun h' => huv (h h'), rfl⟩

theorem two_ne_zero_of_ne_two [hq : Fact q.Prime] (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h2
  have h : ((2 : ℕ) : ZMod q) = ((0 : ℕ) : ZMod q) := by simpa using h2
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have h3 : 3 ≤ q := by
    have := hq.out.two_le
    omega
  rw [Nat.mod_eq_of_lt (by omega : 2 < q), Nat.zero_mod] at h
  omega

/-- Pigeonhole case of Lemma 4.4: if `2ℓ > q + |R|`, every element is a restricted sum. -/
theorem restrictedSumset_eq_univ [Fact q.Prime] [NeZero q] (hq2 : q ≠ 2) {L R : Finset (ZMod q)}
    (h : q + R.card < 2 * L.card) : restrictedSumset L R = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro b
  obtain ⟨M, hM⟩ : ∃ M, M = L ∩ L.image (fun v => b - v) := ⟨_, rfl⟩
  have hinjL : Set.InjOn (fun v => b - v) (L : Set (ZMod q)) := by
    intro x _ y _ hxy
    simpa using hxy
  have hcardI : (L.image fun v => b - v).card = L.card := Finset.card_image_of_injOn hinjL
  have hRM : R.card < M.card := by
    have hu := Finset.card_union_add_card_inter L (L.image fun v => b - v)
    have hle := Finset.card_le_univ (L ∪ L.image fun v => b - v)
    rw [ZMod.card] at hle
    rw [← hM] at hu
    omega
  have h2 := two_ne_zero_of_ne_two hq2
  have hinjφ : Set.InjOn (fun u => u - (b - u)) (M : Set (ZMod q)) := by
    intro x _ y _ hxy
    have hxy' : x - (b - x) = y - (b - y) := hxy
    have : (2 : ZMod q) * (x - y) = 0 := by linear_combination hxy'
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' h2
    · exact sub_eq_zero.1 h'
  have hcardφ : (M.image fun u => u - (b - u)).card = M.card :=
    Finset.card_image_of_injOn hinjφ
  obtain ⟨z, hz, hzR⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := R) (t := M.image fun u => u - (b - u))
      (by omega)
  obtain ⟨u, huM, rfl⟩ := Finset.mem_image.1 hz
  rw [hM, Finset.mem_inter, Finset.mem_image] at huM
  obtain ⟨huL, v, hvL, hvu⟩ := huM
  rw [mem_restrictedSumset]
  have hbu : b - u = v := by rw [← hvu]; ring
  refine ⟨u, huL, b - u, ?_, hzR, by ring⟩
  rw [hbu]
  exact hvL

/-! ### The polynomial -/

open MvPolynomial

/-- The linear factor of a forbidden sum `b` (left) or a forbidden difference `s` (right). -/
noncomputable def sumsetFactor : ZMod q ⊕ ZMod q → MvPolynomial (Fin 2) (ZMod q)
  | Sum.inl b => X 0 + X 1 - C b
  | Sum.inr s => X 0 - X 1 - C s

/-- `∏_{b ∈ S} (X + Y - b) ∏_{s ∈ R} (X - Y - s)`. -/
noncomputable def sumsetPoly (S R : Finset (ZMod q)) : MvPolynomial (Fin 2) (ZMod q) :=
  ∏ e ∈ S.disjSum R, sumsetFactor e

theorem totalDegree_sumsetFactor_le [Fact q.Prime] (e : ZMod q ⊕ ZMod q) :
    (sumsetFactor e).totalDegree ≤ 1 := by
  cases e with
  | inl b =>
    simp only [sumsetFactor]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · rw [totalDegree_C]
      exact zero_le_one
  | inr s =>
    simp only [sumsetFactor]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · rw [totalDegree_C]
      exact zero_le_one

theorem totalDegree_sumsetPoly_le [Fact q.Prime] (S R : Finset (ZMod q)) :
    (sumsetPoly S R).totalDegree ≤ S.card + R.card := by
  unfold sumsetPoly
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ e ∈ S.disjSum R, (sumsetFactor e).totalDegree
      ≤ ∑ _e ∈ S.disjSum R, 1 := Finset.sum_le_sum fun e _ => totalDegree_sumsetFactor_le e
    _ = S.card + R.card := by simp [Finset.card_disjSum]

theorem eval_sumsetPoly_eq_zero {L R : Finset (ZMod q)} (s : Fin 2 → ZMod q)
    (hs : ∀ i, s i ∈ L) : eval s (sumsetPoly (restrictedSumset L R) R) = 0 := by
  unfold sumsetPoly
  rw [map_prod]
  by_cases hR : s 0 - s 1 ∈ R
  · apply Finset.prod_eq_zero (Finset.inr_mem_disjSum.2 hR)
    simp [sumsetFactor]
  · have hS : s 0 + s 1 ∈ restrictedSumset L R :=
      mem_restrictedSumset.2 ⟨s 0, hs 0, s 1, hs 1, hR, rfl⟩
    apply Finset.prod_eq_zero (Finset.inl_mem_disjSum.2 hS)
    simp [sumsetFactor]

/-! ### Top coefficients via the substitution `X ↦ Z T`, `Y ↦ T` -/

/-- The substitution `X ↦ Z T`, `Y ↦ T` into `(𝔽_q[Z])[T]`. -/
noncomputable def subst2 :
    MvPolynomial (Fin 2) (ZMod q) →ₐ[ZMod q] Polynomial (Polynomial (ZMod q)) :=
  aeval ![Polynomial.C Polynomial.X * Polynomial.X, Polynomial.X]

theorem subst2_monomial (u : Fin 2 →₀ ℕ) (a : ZMod q) :
    subst2 (monomial u a) =
      Polynomial.C (Polynomial.C a * Polynomial.X ^ (u 0)) * Polynomial.X ^ (u 0 + u 1) := by
  rw [subst2, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [mul_pow, pow_add, Polynomial.C_mul, Polynomial.C_pow]
  ring

theorem coeff_subst2 (G : MvPolynomial (Fin 2) (ZMod q)) (j k : ℕ) :
    ((subst2 G).coeff (j + k)).coeff j =
      G.coeff (Finsupp.single 0 j + Finsupp.single 1 k) := by
  induction G using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [subst2_monomial, Polynomial.coeff_C_mul_X_pow, coeff_monomial]
    have hiff : u = Finsupp.single 0 j + Finsupp.single 1 k ↔ u 0 = j ∧ u 1 = k := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨h0, h1⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    by_cases hu : u = Finsupp.single 0 j + Finsupp.single 1 k
    · obtain ⟨h0, h1⟩ := hiff.1 hu
      rw [ite_eq_left hu, ite_eq_left (show j + k = u 0 + u 1 by omega),
        Polynomial.coeff_C_mul_X_pow, ite_eq_left h0.symm]
    · rw [ite_eq_right hu]
      by_cases hs : j + k = u 0 + u 1
      · rw [ite_eq_left hs, Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        intro hj
        exact hu (hiff.2 ⟨hj.symm, by omega⟩)
      · rw [ite_eq_right hs]
        exact Polynomial.coeff_zero j
  | add p r hp hr =>
    rw [show subst2 (p + r) = subst2 p + subst2 r from map_add subst2 p r,
      Polynomial.coeff_add, Polynomial.coeff_add, hp, hr]
    simp

theorem subst2_factor_inl (b : ZMod q) :
    subst2 (sumsetFactor (Sum.inl b : ZMod q ⊕ ZMod q)) =
      Polynomial.C (Polynomial.X + 1) * Polynomial.X + Polynomial.C (Polynomial.C (-b)) := by
  simp only [sumsetFactor, subst2, map_sub, map_add, aeval_X, aeval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [Polynomial.C_1, Polynomial.C_neg]
  ring

theorem subst2_factor_inr (s : ZMod q) :
    subst2 (sumsetFactor (Sum.inr s : ZMod q ⊕ ZMod q)) =
      Polynomial.C (Polynomial.X - 1) * Polynomial.X + Polynomial.C (Polynomial.C (-s)) := by
  simp only [sumsetFactor, subst2, map_sub, aeval_X, aeval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [Polynomial.C_1, Polynomial.C_neg]
  ring

theorem coeff_subst2_sumsetPoly (S R : Finset (ZMod q)) :
    (subst2 (sumsetPoly S R)).coeff (S.card + R.card) =
      (Polynomial.X + 1) ^ S.card * (Polynomial.X - 1) ^ R.card := by
  unfold sumsetPoly
  rw [map_prod]
  have hcard : S.card + R.card = (S.disjSum R).card * 1 := by
    rw [Finset.card_disjSum, Nat.mul_one]
  have hl : ∀ b, (subst2 (sumsetFactor (Sum.inl b : ZMod q ⊕ ZMod q))).coeff 1 =
      Polynomial.X + 1 := by
    intro b
    rw [subst2_factor_inl]
    simp [Polynomial.coeff_C]
  have hr : ∀ s, (subst2 (sumsetFactor (Sum.inr s : ZMod q ⊕ ZMod q))).coeff 1 =
      Polynomial.X - 1 := by
    intro s
    rw [subst2_factor_inr]
    simp [Polynomial.coeff_C]
  rw [hcard, Polynomial.coeff_prod_of_natDegree_le (s := S.disjSum R)
    (f := fun e => subst2 (sumsetFactor e)) (n := 1)]
  · rw [Finset.prod_disjSum]
    simp only [hl, hr, Finset.prod_const]
  · intro e _
    cases e with
    | inl b =>
      rw [subst2_factor_inl]
      exact Polynomial.natDegree_linear_le
    | inr s =>
      rw [subst2_factor_inr]
      exact Polynomial.natDegree_linear_le

/-- The top coefficients of `sumsetPoly S R` are those of `(Z + 1)^|S| (Z - 1)^|R|`. -/
theorem coeff_sumsetPoly_top (S R : Finset (ZMod q)) {j k : ℕ}
    (hjk : j + k = S.card + R.card) :
    (sumsetPoly S R).coeff (Finsupp.single 0 j + Finsupp.single 1 k) =
      ((Polynomial.X + 1) ^ S.card * (Polynomial.X - 1) ^ R.card :
        Polynomial (ZMod q)).coeff j := by
  rw [← coeff_subst2, hjk, coeff_subst2_sumsetPoly]

/-! ### Lemma 4.4 -/

/-- **Lemma 4.4** (restricted sumsets, Luo–Wu after Guo–Sun): for an odd prime `q`,
`|{u + v : u, v ∈ L, u - v ∉ R}| ≥ min (q, 2|L| - 1 - 2|R|)`. -/
theorem card_restrictedSumset_ge [Fact q.Prime] [NeZero q] (hq2 : q ≠ 2)
    (L R : Finset (ZMod q)) :
    min q (2 * L.card - 1 - 2 * R.card) ≤ (restrictedSumset L R).card := by
  obtain ⟨S, hS⟩ : ∃ S, S = restrictedSumset L R := ⟨_, rfl⟩
  rw [← hS]
  by_contra hlt
  rw [not_le] at hlt
  have h1 : S.card < q := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : S.card + 2 * R.card + 2 ≤ 2 * L.card := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    omega
  by_cases hbig : q + R.card < 2 * L.card
  · have huniv := restrictedSumset_eq_univ hq2 hbig
    rw [hS, huniv, Finset.card_univ, ZMod.card] at h1
    exact lt_irrefl _ h1
  rw [not_lt] at hbig
  obtain ⟨w, hw⟩ : ∃ w, w = S.card + R.card := ⟨_, rfl⟩
  have hwq : w < q := by omega
  obtain ⟨f, hf⟩ : ∃ f : Polynomial (ZMod q),
      f = (Polynomial.X + 1) ^ S.card * (Polynomial.X - 1) ^ R.card := ⟨_, rfl⟩
  have hm1 : (Polynomial.X + 1 : Polynomial (ZMod q)).Monic := by
    rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C 1
  have hm2 : (Polynomial.X - 1 : Polynomial (ZMod q)).Monic := by
    rw [← Polynomial.C_1]; exact Polynomial.monic_X_sub_C 1
  have hd1 : (Polynomial.X + 1 : Polynomial (ZMod q)).natDegree = 1 := by
    rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1
  have hd2 : (Polynomial.X - 1 : Polynomial (ZMod q)).natDegree = 1 := by
    rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_sub_C 1
  have hf0 : f ≠ 0 := by
    rw [hf]
    exact ((hm1.pow _).mul (hm2.pow _)).ne_zero
  have hfdeg : f.natDegree ≤ w := by
    rw [hf, hw]
    refine Polynomial.natDegree_mul_le.trans (add_le_add ?_ ?_)
    · exact Polynomial.natDegree_pow_le.trans (le_of_eq (by rw [hd1, Nat.mul_one]))
    · exact Polynomial.natDegree_pow_le.trans (le_of_eq (by rw [hd2, Nat.mul_one]))
  -- the window of vanishing coefficients
  have hvan : ∀ j, j ≤ w → j < L.card → w - j < L.card → f.coeff j = 0 := by
    intro j hjw hjl hwj
    have htop := coeff_sumsetPoly_top S R (j := j) (k := w - j) (by omega)
    rw [← hf] at htop
    rw [← htop]
    by_contra hne
    have htdeg : (Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (w - j) : Fin 2 →₀ ℕ).degree = w := by
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
      omega
    have hdegP : (sumsetPoly S R).totalDegree =
        (Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (w - j) : Fin 2 →₀ ℕ).degree := by
      apply le_antisymm
      · rw [htdeg, hw]
        exact totalDegree_sumsetPoly_le S R
      · exact le_totalDegree (mem_support_iff.2 hne)
    have htS : ∀ i : Fin 2,
        (Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (w - j) : Fin 2 →₀ ℕ) i < L.card := by
      rw [Fin.forall_fin_two]
      constructor
      · simp
        omega
      · simp
        omega
    obtain ⟨s, hsL, hsne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero
      (sumsetPoly S R) _ hne hdegP (fun _ => L) htS
    rw [hS] at hsne
    exact hsne (eval_sumsetPoly_eq_zero s hsL)
  -- hence `f` has at most `|S|` nonzero coefficients
  have hsupp : f.support.card ≤ S.card := by
    by_cases hwl : w < L.card
    · have : f.support = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        have hjw : j ≤ w := (Polynomial.le_natDegree_of_mem_supp j hj).trans hfdeg
        exact (Polynomial.mem_support_iff.1 hj) (hvan j hjw (by omega) (by omega))
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
    · rw [not_lt] at hwl
      have hsub : f.support ⊆ Finset.range (w - L.card + 1) ∪ Finset.Icc L.card w := by
        intro j hj
        have hjw : j ≤ w := (Polynomial.le_natDegree_of_mem_supp j hj).trans hfdeg
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
        by_contra hcon
        exact (Polynomial.mem_support_iff.1 hj) (hvan j hjw (by omega) (by omega))
      calc f.support.card ≤ (Finset.range (w - L.card + 1) ∪ Finset.Icc L.card w).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range (w - L.card + 1)).card + (Finset.Icc L.card w).card :=
            Finset.card_union_le _ _
        _ = (w - L.card + 1) + (w + 1 - L.card) := by rw [Finset.card_range, Nat.card_Icc]
        _ ≤ S.card := by omega
  -- but `-1` is a root of multiplicity `|S|`
  have hlin : (Polynomial.X - Polynomial.C (-1 : ZMod q)) = Polynomial.X + 1 := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have hdvd : (Polynomial.X - Polynomial.C (-1 : ZMod q)) ^ S.card ∣ f := by
    rw [hlin, hf]
    exact dvd_mul_right _ _
  have hinj : ∀ e₁ ∈ f.support, ∀ e₂ ∈ f.support,
      (e₁ : ZMod q) = (e₂ : ZMod q) → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    have h₁ : e₁ < q :=
      lt_of_le_of_lt ((Polynomial.le_natDegree_of_mem_supp e₁ he₁).trans hfdeg) hwq
    have h₂ : e₂ < q :=
      lt_of_le_of_lt ((Polynomial.le_natDegree_of_mem_supp e₂ he₂).trans hfdeg) hwq
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at heq
    exact heq
  have hneg1 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have := card_support_gt_of_pow_dvd hf0 hneg1 hdvd hinj
  omega

/-! ### Corollaries used in Proposition 4.5 -/

/-- Differences of circular norm at most `H`. -/
def nearSet (q : ℕ) [NeZero q] (H : ℕ) : Finset (ZMod q) :=
  Finset.univ.filter fun x => cnorm x ≤ H

theorem card_nearSet_le [NeZero q] (H : ℕ) : (nearSet q H).card ≤ 2 * H + 1 := by
  have hsub : nearSet q H ⊆ (Finset.range (H + 1)).image (fun k : ℕ => (k : ZMod q)) ∪
      (Finset.range H).image (fun k : ℕ => -((k + 1 : ℕ) : ZMod q)) := by
    intro x hx
    have hx : min x.val (-x).val ≤ H := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases h : x.val ≤ H
    · left
      exact ⟨x.val, Finset.mem_range.2 (by omega), ZMod.natCast_zmod_val x⟩
    · right
      have hneg : (-x).val ≤ H := by
        rcases min_le_iff.1 hx with h' | h'
        · exact absurd h' h
        · exact h'
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at h
      have hnx0 : (-x).val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero, neg_eq_zero]
        exact hx0
      refine ⟨(-x).val - 1, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hnx0), ZMod.natCast_zmod_val, neg_neg]
  calc (nearSet q H).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (H + 1) + H := add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))
    _ = 2 * H + 1 := by ring

theorem mem_restrictedSumset_nearSet [NeZero q] {L : Finset (ZMod q)} {H : ℕ} {b : ZMod q} :
    b ∈ restrictedSumset L (nearSet q H) ↔ ∃ u ∈ L, ∃ v ∈ L, H < cnorm (u - v) ∧ u + v = b := by
  rw [mem_restrictedSumset]
  simp [nearSet]

/-- **Lemma 4.4 with `R = {-H, …, H}`** (Proposition 4.5, Case 1): sums of pairs at circular
distance `> H` number at least `min (q, 2ℓ - 4H - 3)`. -/
theorem card_farSumset_ge [Fact q.Prime] [NeZero q] (hq2 : q ≠ 2) (L : Finset (ZMod q)) (H : ℕ) :
    min q (2 * L.card - 4 * H - 3) ≤ (restrictedSumset L (nearSet q H)).card := by
  refine le_trans ?_ (card_restrictedSumset_ge hq2 L (nearSet q H))
  have := card_nearSet_le (q := q) H
  apply min_le_min_left
  omega

theorem mem_restrictedSumset_zero {L : Finset (ZMod q)} {b : ZMod q} :
    b ∈ restrictedSumset L {0} ↔ ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ u + v = b := by
  rw [mem_restrictedSumset]
  simp [sub_eq_zero]

/-- **Lemma 4.4 with `R = {0}`** (Erdős–Heilbronn; Proposition 4.5, Case 2(i)). -/
theorem card_distinctSumset_ge [Fact q.Prime] [NeZero q] (hq2 : q ≠ 2) (L : Finset (ZMod q)) :
    min q (2 * L.card - 3) ≤ (restrictedSumset L {0}).card := by
  have := card_restrictedSumset_ge hq2 L {0}
  rw [Finset.card_singleton] at this
  omega

open Pointwise in
/-- **Cauchy–Davenport** in the form used in Proposition 4.5, Case 2(ii). -/
theorem card_add_ge [hq : Fact q.Prime] {s t : Finset (ZMod q)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : s.card + t.card ≤ q) : s.card + t.card - 1 ≤ (s + t).card := by
  have := ZMod.cauchy_davenport hq.out hs ht
  omega

end Sumset

end Conjectures.Mathoverflow.KriesellDegreeTwo
