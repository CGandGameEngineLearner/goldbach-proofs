import Mathlib
import Conjectures.CenterManuscripts.SubringDenominatorDepth
import Conjectures.CenterManuscripts.SubringResidueAlgorithm

/-!
A geometric orbit in an infinite Laurent-integrality locus.

We use the finite multiplier test and the local estimates of PurePower from
SubringDenominatorDepth, and QuotientCover.finite_mod from SubringResidueAlgorithm.
The selection argument below allows one-sided exponents and generators that
are not invariant under the given field automorphism.
-/

noncomputable section
namespace LaurentOrbits
open NumberField IsDedekindDomain Filter Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

abbrev Place (K : Type) [Field K] [NumberField K] :=
  HeightOneSpectrum (RingOfIntegers K)
abbrev O (s : Finset K) := PurePower.closureRing (s : Set K)
def good (s : Finset K) (v : Place K) := ∀ t ∈ s, v.valuation K t ≤ 1

omit [NumberField K] in
lemma integer_mem (s : Finset K) {x : K} (hx : IsIntegral ℤ x) : x ∈ O s :=
  Algebra.subset_adjoin (Or.inr hx)

lemma clear (x : K) : ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n:K)*x) := by
  have alg : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨z,hz,h⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at h
  refine ⟨z.natAbs, Int.natAbs_pos.mpr hz, ?_⟩
  rw [← Int.cast_natCast]
  rcases le_total 0 z with he|he
  · rw [show (z.natAbs : ℤ) = z by omega]
    exact h
  rw [show (z.natAbs : ℤ) = -z by omega, Int.cast_neg, neg_mul]
  exact h.neg

lemma clear_family {ι : Type} (I : Finset ι) (f : ι → K) :
    ∃ n : ℕ, 0 < n ∧ ∀ i ∈ I, IsIntegral ℤ ((n:K)*f i) := by
  choose d hd he using fun i => clear (f i)
  refine ⟨∏ i ∈ I, d i, prod_pos fun i _ => hd i, fun i hi => ?_⟩
  obtain ⟨r, hr⟩ := dvd_prod_of_mem d hi
  rw [hr, Nat.cast_mul, mul_right_comm]
  exact (he i).mul (isIntegral_natCast _)

/-- The overring is characterized by the places where its generators are bounded. -/
theorem local_test {s : Finset K} {x : K} :
    x ∈ O s ↔ ∀ v : Place K, good s v → v.valuation K x ≤ 1 := by
  refine ⟨fun h v hv => PurePower.bounded v hv h, fun h => ?_⟩
  obtain ⟨d,hd,dx⟩ := clear x
  let n := d ^ Module.finrank ℚ K
  have hn : d ^ Module.finrank ℚ K ≤ 2^n := (Nat.lt_two_pow_self).le
  have aux (y : K) (hy : ∀ t ∈ PurePower.test s n, IsIntegral ℤ (y*t)) :
      IsIntegral ℤ (y*x) := by
    have hy0 : IsIntegral ℤ y := by simpa using hy 1 (Set.mem_insert ..)
    have small (v : Place K) : v.valuation K (y*x) ≤ 1 := by
      rw [map_mul]
      by_cases hv : good s v
      · exact (mul_le_mul' (PurePower.integer v hy0) (h v hv)).trans_eq (one_mul _)
      unfold good at hv
      push Not at hv
      obtain ⟨t,ht,large⟩ := hv
      have key := PurePower.compare v hd hn (PurePower.integer v dx) large
      have ht' := PurePower.integer v (hy (t^n) (Or.inr ⟨t,ht,rfl⟩))
      rw [map_mul] at ht'
      exact (mul_le_mul' le_rfl key).trans ht'
    obtain ⟨a,ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (y*x) small
    rw [← ha]
    exact a.property
  apply PurePower.closure (T := PurePower.test s n)
  · rintro z (rfl|⟨t,ht,rfl⟩)
    · exact (O s).one_mem
    exact (O s).pow_mem (Algebra.subset_adjoin (Or.inl ht)) _
  exact PurePower.byMultipliers ((s.finite_toSet.image _).insert _) (Set.mem_insert ..) _ aux

lemma almost_good (s : Finset K) : ∀ᶠ v in cofinite, good s v := by
  unfold good
  apply (eventually_all_finite s.finite_toSet).mpr
  intro t _
  rw [eventually_cofinite]
  simp only [not_le]
  exact HeightOneSpectrum.Support.finite _ t

/-- A relation can be imposed simultaneously along an infinite subsequence. -/
def Thin {X : Type} (Y : Set X) (R : X → X → Prop) : Prop :=
  ∀ x : ℕ → X, (∀ i, x i ∈ Y) → ∃ u : ℕ ↪o ℕ, ∀ i j : ℕ, i ≤ j → R (x (u i)) (x (u j))

theorem Thin.pair {X : Type} {Y : Set X} {R S : X → X → Prop}
    (h : Thin Y R) (k : Thin Y S) : Thin Y (fun x y => R x y ∧ S x y) := by
  intro x hx
  obtain ⟨u,hu⟩ := h x hx
  obtain ⟨v,hv⟩ := k (x ∘ u) (fun i => hx _)
  exact ⟨v.trans u, fun i j hij => ⟨hu _ _ (v.monotone hij), hv i j hij⟩⟩

theorem Thin.family {X ι : Type} {Y : Set X} {R : ι → X → X → Prop}
    (I : Finset ι) (h : ∀ t ∈ I, Thin Y (R t)) :
    Thin Y (fun x y => ∀ t ∈ I, R t x y) := by
  induction I using Finset.induction_on with
  | empty => exact fun _ _ => ⟨(OrderIso.refl ℕ).toOrderEmbedding, by simp⟩
  | @insert i I hi ih =>
    simp only [forall_mem_insert] at h ⊢
    exact h.1.pair (ih h.2)

def Bounded (s : Finset K) (Y : Set K) (f : K → K) :=
  ∃ d : ℕ, 0 < d ∧ ∀ x ∈ Y, (d:K)*f x ∈ O s

variable {s : Finset K} {Y : Set K} {f : K → K}

/-- Clearing one multiplier is enough, since the multiplier can itself be cleared. -/
lemma bounded_of_factor {c : K} (hc : c ≠ 0) (h : ∀ x ∈ Y, c*f x ∈ O s) :
    Bounded s Y f := by
  obtain ⟨d,hd,hd'⟩ := clear c⁻¹
  refine ⟨d,hd, fun x hx => ?_⟩
  have hh := (O s).mul_mem (integer_mem s hd') (h x hx)
  rwa [mul_assoc, inv_mul_cancel_left₀ hc] at hh

omit [NumberField K] in
lemma Bounded.mul {g : K → K} (h : Bounded s Y f) (k : Bounded s Y g) :
    Bounded s Y (fun x => f x * g x) := by
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨e,hh,hg⟩ := k
  refine ⟨d*e, Nat.mul_pos hd hh, fun x hx => ?_⟩
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact (O s).mul_mem (he x hx) (hg x hx)

omit [NumberField K] in
lemma Bounded.pow (h : Bounded s Y f) (n : ℕ) :
    Bounded s Y (fun x => (f x)^n) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d^n, pow_pos hd _, fun x hx => ?_⟩
  rw [Nat.cast_pow, ← mul_pow]
  exact (O s).pow_mem (he x hx) _

lemma bounded_const (s : Finset K) (Y : Set K) (z : K) :
    Bounded s Y (fun _ => z) := by
  obtain ⟨d,hd,h⟩ := clear z
  exact ⟨d,hd,fun _ _ => integer_mem s h⟩

/-- Fixed denominators leave only finitely many additive residue classes. -/
lemma Bounded.thin_sub (h : Bounded s Y f) :
    Thin Y (fun x y => f y - f x ∈ O s) := by
  obtain ⟨d,hd,he⟩ := h
  intro x hx
  let A := (O s).toSubmodule
  let H := (nsmulAddMonoidHom (α := A) d).range
  let : Finite (A ⧸ H) := QuotientCover.finite_mod A d hd
  let z (i : ℕ) : A := ⟨d*f (x i), he _ (hx i)⟩
  obtain ⟨u,hu⟩ := (Finite.wellQuasiOrdered (α := A ⧸ H) Eq).exists_monotone_subseq
    (fun i => (z i : A ⧸ H))
  refine ⟨u, fun i j hij => ?_⟩
  have sub : z (u j) - z (u i) ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (hu i j hij).symm
  obtain ⟨t, ht⟩ := sub
  have eq : (d:K)*t.val = (d:K)*f (x (u j)) - (d:K)*f (x (u i)) := by
    rw [← nsmul_eq_mul]
    exact congrArg Subtype.val ht
  rw [← mul_sub] at eq
  change f (x (u j)) - f (x (u i)) ∈ O s
  rw [← mul_left_cancel₀ (show (d:K) ≠ 0 by exact_mod_cast hd.ne') eq]
  exact t.property

lemma almost_le (z : K) : ∀ᶠ v : Place K in cofinite, v.valuation K z ≤ 1 := by
  rw [eventually_cofinite]
  simp only [not_le]
  exact HeightOneSpectrum.Support.finite _ z

lemma Bounded.almost (h : Bounded s Y f) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ Y, v.valuation K (f x) ≤ 1 := by
  obtain ⟨d,hd,he⟩ := h
  have dn : (d:K) ≠ 0 := by exact_mod_cast hd.ne'
  filter_upwards [almost_good s, almost_le (d:K)⁻¹] with v hv hd'
  intro x hx
  have key := mul_le_mul' hd' (local_test.mp (he x hx) v hv)
  rwa [← map_mul, inv_mul_cancel_left₀ dn, one_mul] at key

/-- For a nonzero family whose reciprocals are bounded over possibly
different generators, divisibility has an infinite chain. -/
theorem Bounded.thin_ratio {t : Finset K} (h : Bounded s Y f)
    (k : Bounded t Y (fun x => (f x)⁻¹)) (nz : ∀ x ∈ Y, f x ≠ 0) :
    Thin Y (fun x y => f y / f x ∈ O s) := by
  obtain ⟨d,hd,he⟩ := h
  have dn : (d:K) ≠ 0 := by exact_mod_cast hd.ne'
  let z (x : K) := (d:K)*f x
  have zn (x) (hx : x ∈ Y) : z x ≠ 0 := mul_ne_zero dn (nz x hx)
  have hi : Bounded t Y (fun x => (z x)⁻¹) := by
    simpa only [z, mul_inv] using (bounded_const t Y (d:K)⁻¹).mul k
  let T := {v : Place K | ¬ ∀ x ∈ Y, v.valuation K (z x)⁻¹ ≤ 1}
  have hT : T.Finite := eventually_cofinite.mp hi.almost
  let : Finite T := hT
  intro x hx
  let w : ℕ → T → ℕ := fun i v => (-(v.val.valuation K (z (x i))).log).toNat
  obtain ⟨u,hu⟩ := wellQuasiOrdered_le.exists_monotone_subseq w
  refine ⟨u, fun i j hij => ?_⟩
  change f (x (u j)) / f (x (u i)) ∈ O s
  rw [← mul_div_mul_left _ _ dn]
  apply local_test.mpr
  intro v hv
  let V := v.valuation K
  have vx (m : ℕ) : V (z (x m)) ≤ 1 := local_test.mp (he _ (hx m)) v hv
  have vz (m : ℕ) : V (z (x m)) ≠ 0 := by simp [V, zn _ (hx m)]
  change V (z (x (u j)) / z (x (u i))) ≤ 1
  rw [map_div₀, div_le_one₀ (lt_of_le_of_ne zero_le (vz _).symm)]
  by_cases hvT : v ∈ T
  · have hw : (-(V (z (x (u i)))).log).toNat ≤ (-(V (z (x (u j)))).log).toNat :=
      hu i j hij ⟨v,hvT⟩
    have hl (m : ℕ) : (V (z (x m))).log ≤ 0 := by
      rw [← WithZero.log_one, WithZero.log_le_log (vz m) one_ne_zero]
      exact vx m
    rw [← WithZero.log_le_log (vz _) (vz _)]
    have := hl (u i)
    have := hl (u j)
    omega
  have lower : V (z (x (u i)))⁻¹ ≤ 1 := (not_not.mp hvT) _ (hx _)
  rw [map_inv₀, inv_le_one₀ (lt_of_le_of_ne zero_le (vz _).symm)] at lower
  exact (vx _).trans lower

/-- A pole of a Laurent polynomial bounds the argument, uniformly in the
integral value. Dividing by the next-to-leading power avoids root estimates. -/
theorem pole_bound {ι : Type} (I : Finset ι) (a : ι → K) (e : ι → ℤ)
    (ha : ∀ i ∈ I, a i ≠ 0) (he : Set.InjOn e ↑I)
    (pole : ∃ i ∈ I, 0 < e i) (nz : ∀ x ∈ Y, f x ≠ 0)
    (valid : ∀ x ∈ Y, (∑ i ∈ I, a i * (f x)^(e i)) ∈ O s) :
    Bounded s Y f := by
  obtain ⟨j,hj,hpos⟩ := pole
  obtain ⟨m,hm,hmax⟩ := I.exists_max_image e ⟨j,hj⟩
  have pos := hpos.trans_le (hmax j hj)
  obtain ⟨D,hD,coeff⟩ := clear_family I a
  refine bounded_of_factor (c := (D:K)*a m)
    (mul_ne_zero (by exact_mod_cast hD.ne') (ha m hm)) ?_
  intro x hx
  apply local_test.mpr
  intro v hv
  let V := v.valuation K
  by_cases small : V (f x) ≤ 1
  · rw [map_mul]
    exact (mul_le_mul' (PurePower.integer v (coeff m hm)) small).trans_eq (one_mul _)
  have bound (z : K) (hz : V z ≤ 1) (n : ℤ) (hn : n ≤ 0) : V (z * f x ^ n) ≤ 1 := by
    rw [map_mul, map_zpow₀]
    exact (mul_le_mul' hz (zpow_le_one_of_nonpos₀ (le_of_not_ge small) hn)).trans_eq (one_mul _)
  let term (i : ι) := (D:K) * a i * (f x)^(e i + (1-e m))
  have rest : V (∑ i ∈ I.erase m, term i) ≤ 1 := by
    refine V.map_sum_le ?_
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have lt := lt_of_le_of_ne (hmax i hi) (fun eq => ne (he hi hm eq))
    exact bound _ (PurePower.integer v (coeff i hi)) _ (by omega)
  have total : V (∑ i ∈ I, term i) ≤ 1 := by
    have hsum : (∑ i ∈ I, term i) =
        ((D:K) * ∑ i ∈ I, a i * (f x)^(e i)) * (f x)^(1-e m) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun i _ => by simp only [term, zpow_add₀ (nz x hx), mul_assoc]
    rw [hsum]
    exact bound _ (local_test.mp ((O s).mul_mem ((O s).natCast_mem D) (valid _ hx)) v hv)
      _ (by omega)
  have hminor := ValuationClass.map_add_le_max V (∑ i ∈ I, term i) (-(∑ i ∈ I.erase m, term i))
  have key := hminor.trans (max_le total (by simpa using rest))
  rw [← sub_eq_add_neg, sum_erase_eq_sub hm, sub_sub_cancel] at key
  simpa only [term, add_sub_cancel, zpow_one] using key

open NumberField.Units

/-- Removing torsion cosets still leaves infinitely many choices. -/
lemma free_sequence (hy : Y.Infinite) :
    ∃ x : ℕ → K, (∀ i, x i ∈ Y) ∧ Function.Injective (fun i => x i ^ torsionOrder K) := by
  let f := fun z : K => z ^ torsionOrder K
  have inf : (f '' Y).Infinite := by
    intro hf
    have fin (t : K) (_ : t ∈ f '' Y) : {z : K | f z = t}.Finite := by
      apply (Polynomial.finite_setOfPred_isRoot
        (Polynomial.X_pow_sub_C_ne_zero (torsionOrder_pos K) t)).subset
      intro z hz
      change f z = t at hz
      simp [Polynomial.IsRoot, ← hz, f]
    apply hy
    exact (hf.biUnion fin).subset (fun z hz => Set.mem_biUnion (Set.mem_image_of_mem f hz) rfl)
  let a := inf.natEmbedding _
  choose x hx e using fun i => (a i).property
  refine ⟨x,hx,fun i j h => a.injective (Subtype.ext ?_)⟩
  exact (e i).symm.trans (h.trans (e j))

omit [NumberField K] in
lemma free_orbit {c y : K} (hy : y ≠ 0) (hc : c ≠ 0) (h : c ^ torsionOrder K ≠ 1) :
    Function.Injective (fun n : ℕ => y*c^n) := by
  have step {i j : ℕ} (hij : i < j) (e : y*c^i = y*c^j) : False := by
    have he : c^(j-i) = 1 := by
      rw [pow_sub₀ c hc hij.le, ← mul_left_cancel₀ hy e, mul_inv_cancel₀ (pow_ne_zero _ hc)]
    have ho : IsOfFinOrder c := isOfFinOrder_iff_pow_eq_one.mpr ⟨j-i, by omega, he⟩
    let : NeZero (orderOf c) := ⟨ho.orderOf_pos.ne'⟩
    exact h (orderOf_dvd_iff_pow_eq_one.mp
      (dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf c)))
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => step h e.symm) (le_of_not_gt fun h => step h e)

variable {σ : K ≃ₐ[ℚ] K}

/-- A norm constraint transfers denominator control to the inverse argument
over a possibly different ring. -/
theorem Bounded.transport (h : Bounded s Y f) (σ : K ≃ₐ[ℚ] K) :
    Bounded (s.image σ) Y (fun x => σ (f x)) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d,hd,fun x hx => ?_⟩
  rw [← map_natCast σ d, ← map_mul]
  have mem (z : K) (hz : z ∈ O s) : σ z ∈ O (s.image σ) := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with h|h
      · exact Algebra.subset_adjoin (Or.inl (mem_image.mpr ⟨z,h,rfl⟩))
      exact integer_mem _ (h.map (σ.restrictScalars ℤ))
    | algebraMap r => simp
    | add _ _ _ _ hp hq => rw [map_add]; exact (O _).add_mem hp hq
    | mul _ _ _ _ hp hq => rw [map_mul]; exact (O _).mul_mem hp hq
  exact mem _ (he x hx)

def fits (s : Finset K) (y c : K) (t : K × ℤ) :=
  c^t.2 ∈ O s ∧ t.1 * y^t.2 * (c^t.2 - 1) ∈ O s

theorem thin_term (t : K × ℤ) (hnz : ∀ z ∈ Y, z ≠ 0)
    (h : Bounded s Y (fun z => z^t.2))
    (h' : ∃ r, Bounded r Y (fun z => (z^t.2)⁻¹)) :
    Thin Y (fun y x => fits s y (x/y) t) := by
  obtain ⟨r,k⟩ := h'
  have ratio := h.thin_ratio k (fun x hx => zpow_ne_zero _ (hnz x hx))
  have diff := ((bounded_const s Y t.1).mul h).thin_sub
  intro x hx
  obtain ⟨u,hu⟩ := (ratio.pair diff) x hx
  refine ⟨u, fun i j hij => ?_⟩
  obtain ⟨a,b⟩ := hu i j hij
  unfold fits
  rw [div_zpow]
  refine ⟨a,?_⟩
  rw [mul_sub, mul_one, mul_assoc, mul_div_cancel₀ _ (zpow_ne_zero _ (hnz _ (hx _)))]
  exact b

theorem ratio_choice (T : Finset (K × ℤ)) (hy : Y.Infinite) (hnz : ∀ z ∈ Y, z ≠ 0)
    (h : ∀ t ∈ T, Bounded s Y (fun z => z^t.2))
    (h' : ∀ t ∈ T, ∃ r, Bounded r Y (fun z => (z^t.2)⁻¹)) :
    ∃ y ∈ Y, ∃ x ∈ Y, (x/y)^torsionOrder K ≠ 1 ∧ ∀ t ∈ T, fits s y (x/y) t := by
  obtain ⟨x,hx,inj⟩ := free_sequence hy
  have thin := Thin.family (Y := Y) (R := fun t y z => fits s y (z/y) t) T
    (fun t ht => thin_term t hnz (h t ht) (h' t ht))
  obtain ⟨u,hu⟩ := thin x hx
  refine ⟨x (u 0),hx _,x (u 1),hx _,?_,hu _ _ (Nat.zero_le 1)⟩
  rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hnz _ (hx _)))]
  exact fun e => Nat.one_ne_zero (u.injective (inj e))

theorem power_bound {m : ℤ}
    (h : 0 < m → Bounded s Y (fun z => z)) (h' : m < 0 → Bounded s Y (fun z => z⁻¹)) :
    Bounded s Y (fun z => z^m) := by
  rcases lt_trichotomy m 0 with neg|rfl|pos
  · have he (z : K) : z^m = (z⁻¹)^(-m).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow, zpow_neg, inv_inv]
    simpa only [he] using (h' neg).pow (-m).toNat
  · simpa only [zpow_zero] using bounded_const s Y (1:K)
  have he (z : K) : z^m = z^m.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg pos.le]
  simpa only [he] using (h pos).pow m.toNat

lemma inverse_bound {m : ℤ} (h : Bounded s Y (fun z => z^m))
    (eq : ∀ z ∈ Y, z * σ z = 1) :
    Bounded (s.image σ) Y (fun z => (z^m)⁻¹) := by
  obtain ⟨d,hd,mem⟩ := h.transport σ
  refine ⟨d,hd, fun z hz => ?_⟩
  have he : (d:K) * σ (z^m) ∈ O (s.image σ) := mem z hz
  rwa [map_zpow₀, ← inv_eq_of_mul_eq_one_right (eq z hz), inv_zpow] at he

/-- With a free direction, an ordinary integer congruent to one clears all
differences at once. For a pole only at zero use its reciprocal. -/
lemma one_side (s : Finset K) (y : K) (T : Finset (K × ℤ))
    (dir : (∀ t ∈ T, 0 ≤ t.2) ∨ (∀ t ∈ T, t.2 ≤ 0)) :
    ∃ c : K, c ≠ 0 ∧ c ^ torsionOrder K ≠ 1 ∧ ∀ t ∈ T, fits s y c t := by
  obtain ⟨d,hd,he⟩ := clear_family T (fun t => t.1 * y^t.2)
  let c : K := ((d+1 : ℕ) : K)
  have cn : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have free : c ^ torsionOrder K ≠ 1 := by
    have h := one_lt_pow₀ (show 1 < d + 1 by omega) (torsionOrder_pos K).ne'
    unfold c
    exact_mod_cast (ne_of_gt h)
  have aux (t : K × ℤ) (ht : t ∈ T) (n : ℕ) :
      c^n ∈ O s ∧ t.1 * y^t.2 * (c^n - 1) ∈ O s := by
    have inc : c ∈ O s := (O s).natCast_mem _
    refine ⟨(O s).pow_mem inc _, ?_⟩
    rw [← mul_geom_sum, ← mul_assoc, show c - 1 = d by simp [c], mul_comm _ (d:K)]
    exact (O s).mul_mem (integer_mem _ (he t ht))
      ((O s).sum_mem fun _ _ => (O s).pow_mem inc _)
  rcases dir with h|h
  · refine ⟨c,cn,free,fun t ht => ?_⟩
    have hpow : c^t.2 = c^t.2.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg (h t ht)]
    unfold fits
    rw [hpow]
    exact aux _ ht _
  refine ⟨c⁻¹, inv_ne_zero cn, by simpa only [inv_pow, Ne, inv_eq_one] using free, fun t ht => ?_⟩
  have hpow : c⁻¹^t.2 = c^(-t.2).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr (h t ht)), zpow_neg, inv_zpow]
  unfold fits
  rw [hpow]
  exact aux _ ht _

theorem orbit_data (T : Finset (K × ℤ)) (hy : Y.Infinite)
    (hnz : ∀ z ∈ Y, z ≠ 0) (σ : K ≃ₐ[ℚ] K) (M : Prop)
    (norm : M → ∀ z ∈ Y, z * σ z = 1)
    (hp : (∃ t ∈ T, 0 < t.2) → Bounded s Y (fun z => z))
    (hn : (∃ t ∈ T, t.2 < 0) → Bounded s Y (fun z => z⁻¹)) :
    ∃ y ∈ Y, ∃ c : K, c ≠ 0 ∧ c ^ torsionOrder K ≠ 1 ∧
      (M → c * σ c = 1) ∧ ∀ t ∈ T, fits s y c t := by
  by_cases active : M ∨ ((∃ t ∈ T, 0 < t.2) ∧ (∃ t ∈ T, t.2 < 0))
  · have h (t) (ht : t ∈ T) : Bounded s Y (fun z => z^t.2) :=
      power_bound (fun h => hp ⟨t,ht,h⟩) (fun h => hn ⟨t,ht,h⟩)
    have h' (t) (ht : t ∈ T) : ∃ r, Bounded r Y (fun z => (z^t.2)⁻¹) := by
      rcases active with hM|⟨hpos,hneg⟩
      · exact ⟨_,inverse_bound (h t ht) (norm hM)⟩
      exact ⟨s, by simpa only [zpow_neg] using
        (power_bound (m := -t.2) (fun _ => hp hpos) (fun _ => hn hneg))⟩
    obtain ⟨y,hy',x,hx,free,good⟩ := ratio_choice T hy hnz h h'
    refine ⟨y,hy',x/y, div_ne_zero (hnz _ hx) (hnz _ hy'),free,fun hM => ?_,good⟩
    rw [map_div₀, div_mul_div_comm, norm hM x hx, norm hM y hy', div_one]
  have dir : (∀ t ∈ T, 0 ≤ t.2) ∨ (∀ t ∈ T, t.2 ≤ 0) := by
    by_contra! hh
    exact active (Or.inr ⟨hh.2,hh.1⟩)
  obtain ⟨y,h⟩ := hy.nonempty
  obtain ⟨c,hc,free,r⟩ := one_side s y T dir
  exact ⟨y,h,c,hc,free,fun hm => (active (Or.inl hm)).elim,r⟩

def evaluate (p : ℤ →₀ K) (z : K) := p.sum fun j b => b * z^j

/-- Simultaneous version for a finite collection of Laurent polynomials, an
arbitrary field automorphism, and any infinite subset of the admissible locus. -/
theorem geometric {ι : Type} (I : Finset ι) (p : ι → ℤ →₀ K)
    (hy : Y.Infinite) (hnz : ∀ z ∈ Y, z ≠ 0)
    (σ : K ≃ₐ[ℚ] K) (M : Prop) (norm : M → ∀ z ∈ Y, z * σ z = 1)
    (valid : ∀ i ∈ I, ∀ z ∈ Y, evaluate (p i) z ∈ O s) :
    ∃ y c : K, y ∈ Y ∧ Function.Injective (fun n : ℕ => y*c^n) ∧
    (∀ n : ℕ, y*c^n ≠ 0 ∧ (M → (y*c^n)*σ (y*c^n) = 1)) ∧
    ∀ i ∈ I, ∃ U : List (K × K),
      (∀ t ∈ U, t.2 ∈ O s ∧ t.1 * (t.2 - 1) ∈ O s) ∧
      ∀ n : ℕ, evaluate (p i) (y*c^n) = (U.map fun t => t.1 * t.2^n).sum := by
  let T := I.biUnion fun i => (p i).support.image (fun j => (p i j,j))
  have pos : (∃ t ∈ T, 0 < t.2) → Bounded s Y (fun z => z) := by
    rintro ⟨t,ht,hpos⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
    exact pole_bound (p i).support (p i) id (fun _ h => Finsupp.mem_support_iff.mp h)
      (Set.injOn_id _) ⟨j,hj,hpos⟩ hnz (valid i hi)
  have neg : (∃ t ∈ T, t.2 < 0) → Bounded s Y (fun z => z⁻¹) := by
    rintro ⟨t,ht,hneg⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
    refine pole_bound (p i).support (p i) (fun j => -j)
      (fun _ h => Finsupp.mem_support_iff.mp h) (fun _ _ _ _ eq => neg_injective eq)
      ⟨j,hj,neg_pos.mpr hneg⟩ (fun z hz => inv_ne_zero (hnz _ hz)) ?_
    intro z hz
    simpa only [inv_zpow, zpow_neg, inv_inv, evaluate, Finsupp.sum] using valid i hi z hz
  obtain ⟨y,hY,c,hc,hfree,nc,F⟩ := orbit_data T hy hnz σ M norm pos neg
  refine ⟨y,c,hY,free_orbit (hnz y hY) hc hfree, ?_, ?_⟩
  · intro n
    refine ⟨mul_ne_zero (hnz y hY) (pow_ne_zero _ hc), fun h => ?_⟩
    rw [map_mul, map_pow, mul_mul_mul_comm, ← mul_pow, norm h y hY, nc h, one_pow, one_mul]
  intro i hi
  let row (j : ℤ) := (p i j * y^j,c^j)
  refine ⟨(p i).support.toList.map row, ?_, ?_⟩
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact F (p i j,j) (mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,mem_toList.mp hj,rfl⟩⟩)
  intro n
  rw [List.map_map, sum_map_toList]
  refine sum_congr rfl fun j _ => ?_
  simp only [row, Function.comp_apply, mul_zpow, mul_assoc]
  rw [← zpow_natCast c n, ← zpow_mul, mul_comm (n:ℤ), zpow_mul, zpow_natCast]

abbrev Poly := List (FieldSysCommon.A × ℕ × ℕ)
def collect (a : K) (p : Poly) : ℤ →₀ K :=
  (p.map fun t => Finsupp.single ((t.2.1 : ℤ) - t.2.2) (FieldSysCommon.val a t.1)).sum

theorem eval_collect (a : K) (p : Poly) {x : K} (hx : x ≠ 0) :
    evaluate (collect a p) x =
      (p.map fun t => FieldSysCommon.val a t.1 * x^t.2.1 * x⁻¹^t.2.2).sum := by
  induction p with
  | nil => simp [evaluate, collect]
  | cons t p ih =>
    simp only [collect, evaluate, List.map_cons, List.sum_cons] at *
    rw [Finsupp.sum_add_index' (fun i => zero_mul _) (fun i b c => add_mul b c _),
      Finsupp.sum_single_index (zero_mul _), ih, zpow_sub₀ hx, zpow_natCast, zpow_natCast,
      div_eq_mul_inv, inv_pow, mul_assoc]

end LaurentOrbits
end

theorem Conjectures.CenterManuscripts.LaurentInfiniteOrbit : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let orbit := fun {K : Type} [Field K] (R : Subalgebra ℤ K) (U : List (K × K)) (n : ℕ) => (U.map (fun t => t.1 * t.2^n)).sum; let ok := fun {K : Type} [Field K] (R : Subalgebra ℤ K) (U : List (K × K)) => ∀ t ∈ U, t.2 ∈ R ∧ t.1 * (t.2 - 1) ∈ R; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → let Y := {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s}; Y.Infinite → ∃ y c : K, y ∈ Y ∧ Function.Injective (fun n : ℕ => y*c^n) ∧ (∀ n : ℕ, y*c^n ≠ 0 ∧ (b.isSome = true → (y*c^n) * σ (y*c^n) = 1)) ∧ ∀ p ∈ F, ∃ U : List (K × K), ok (O a s) U ∧ ∀ n : ℕ, ev a (y*c^n,(y*c^n)⁻¹) p = orbit (O a s) U n) := by
  classical
  intro A P pol valid val Z B T S R O ev orbit ok K _ _ a l _ s F b σ _ _ Y hy
  have hx (x : K) (h : x ∈ Y) : x ≠ 0 := h.1
  let D := (s.map (FieldSysCommon.val a)).toFinset
  have loc (p : LaurentOrbits.Poly) (hp : p ∈ F) (x : K) (hz : x ∈ Y) :
      LaurentOrbits.evaluate (LaurentOrbits.collect a p) x ∈ LaurentOrbits.O D := by
    rw [LaurentOrbits.eval_collect a p (hx _ hz)]
    exact hz.2.2 p hp
  obtain ⟨y,c,hy',hi,hn,rep⟩ := LaurentOrbits.geometric
    F.toFinset (LaurentOrbits.collect a) hy hx σ (b.isSome = true)
    (fun hm x hz => hz.2.1 hm) (s := D)
    (fun p hp => loc p (List.mem_toFinset.mp hp))
  refine ⟨y,c,hy',hi,hn,fun p hp => ?_⟩
  obtain ⟨u,hu,e⟩ := rep p (List.mem_toFinset.mpr hp)
  refine ⟨u,hu,fun n => ?_⟩
  have he := e n
  rw [LaurentOrbits.eval_collect a p (hn n).1] at he
  exact he
