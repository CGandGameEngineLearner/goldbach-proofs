import Conjectures.LanglandsBridges.BridgeV2UnramifiedTorusUnitNorm

noncomputable section
namespace Liuxiv.FiniteResidueTorusNorm

variable {l : Type} [Field l] (p : ℕ) [Fact p.Prime] [CharP l p] (m : ℕ)
    {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)

abbrev Points (L : Type) [Field L] (s : ℕ) := Fin s → (PowerSeries L)ˣ

def step (x : Points l r) : Points l r :=
  fun i => ∏ j, (Units.map (PowerSeries.map (iterateFrobenius l p m)).toMonoidHom
    (x j)) ^ (M i j)

def norm (d : ℕ) (x : Points l r) : Points l r :=
  ∏ j ∈ Finset.range d, (step p m M)^[j] x

private def stepHom : Points l r →* Points l r where
  toFun := step p m M
  map_one' := by
    funext i
    simp [step]
  map_mul' x y := by
    funext i
    simp only [step, Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]

private def normHom (d : ℕ) : Points l r →* Points l r where
  toFun := norm p m M d
  map_one' := by
    simp only [norm]
    exact Finset.prod_eq_one fun j _ => iterate_map_one (stepHom (l := l) p m M) j
  map_mul' x y := by
    simp only [norm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => iterate_map_mul (stepHom (l := l) p m M) j x y

private lemma zpow_sum_eq_prod {G : Type*} [CommGroup G] {ι : Type*}
    (s : Finset ι) (a : G) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

private lemma iterate_map_prod_hom {G : Type*} [CommMonoid G] (F : G →* G)
    (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → G) :
    F^[n] (∏ i ∈ s, f i) = ∏ i ∈ s, F^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_prod]
    exact Finset.prod_congr rfl fun i _ => (Function.iterate_succ_apply' F n (f i)).symm

private lemma step_iterate_formula (n : ℕ) (x : Points l r) (i : Fin r) :
    ((step p m M)^[n] x) i =
      ∏ j, (Units.map (PowerSeries.map (iterateFrobenius l p (m * n))).toMonoidHom
        (x j)) ^ ((M ^ n) i j) := by
  induction n generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, mul_zero, pow_zero]
    have hsum : ∏ j : Fin r, (x j) ^ ((1 : Matrix (Fin r) (Fin r) ℤ) i j) = x i := by
      rw [Finset.prod_eq_single i]
      · simp [Matrix.one_apply_eq]
      · intro j _ hji
        simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    calc x i = ∏ j : Fin r, (x j) ^ ((1 : Matrix (Fin r) (Fin r) ℤ) i j) := hsum.symm
      _ = ∏ j : Fin r, (Units.map (PowerSeries.map (iterateFrobenius l p 0)).toMonoidHom
            (x j)) ^ ((1 : Matrix (Fin r) (Fin r) ℤ) i j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          congr 1
          apply Units.ext
          ext k
          simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [step]
    have hinner : ∀ k : Fin r,
        Units.map (PowerSeries.map (iterateFrobenius l p m)).toMonoidHom
          (((step p m M)^[n] x) k) =
        ∏ j : Fin r,
          (Units.map (PowerSeries.map (iterateFrobenius l p (m * (n + 1)))).toMonoidHom
            (x j)) ^ ((M ^ n) k j) := by
      intro k
      rw [ih k, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_zpow]
      congr 1
      apply Units.ext
      ext t
      simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        PowerSeries.coeff_map, iterateFrobenius_def]
      rw [← pow_mul, ← pow_add, show m * n + m = m * (n + 1) by ring]
    calc ∏ k : Fin r, (Units.map (PowerSeries.map (iterateFrobenius l p m)).toMonoidHom
            (((step p m M)^[n] x) k)) ^ (M i k)
        = ∏ k : Fin r, (∏ j : Fin r,
            (Units.map (PowerSeries.map (iterateFrobenius l p (m * (n + 1)))).toMonoidHom
              (x j)) ^ ((M ^ n) k j)) ^ (M i k) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [hinner k]
      _ = ∏ k : Fin r, ∏ j : Fin r,
            (Units.map (PowerSeries.map (iterateFrobenius l p (m * (n + 1)))).toMonoidHom
              (x j)) ^ ((M ^ n) k j * M i k) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [← Finset.prod_zpow]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← zpow_mul]
      _ = ∏ j : Fin r, ∏ k : Fin r,
            (Units.map (PowerSeries.map (iterateFrobenius l p (m * (n + 1)))).toMonoidHom
              (x j)) ^ (M i k * (M ^ n) k j) := by
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
            congr 1
            exact mul_comm _ _
      _ = ∏ j : Fin r,
            (Units.map (PowerSeries.map (iterateFrobenius l p (m * (n + 1)))).toMonoidHom
              (x j)) ^ ((M ^ (n + 1)) i j) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← zpow_sum_eq_prod, pow_succ', Matrix.mul_apply]

theorem splitPower (d : ℕ) (hd : 0 < d) (period : M ^ d = 1)
    (x : Points l r) (i : Fin r) :
    (((step p m M)^[d] x) i).val =
      PowerSeries.map (iterateFrobenius l p (m*d)) (x i).val := by
  have _ := hd
  have h := step_iterate_formula (l := l) p m M d x i
  rw [period] at h
  rw [Finset.prod_eq_single i] at h
  · simp only [Matrix.one_apply_eq, zpow_one] at h
    exact congrArg Units.val h
  · intro j _ hji
    simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private def embedPoints (K : Type) [Field K] (f : l →+* K) : Points l r →* Points K r where
  toFun x i := Units.map (PowerSeries.map f).toMonoidHom (x i)
  map_one' := by
    funext i
    simp
  map_mul' x y := by
    funext i
    simp

private lemma embedPoints_injective (K : Type) [Field K] (f : l →+* K) :
    Function.Injective (embedPoints (l := l) (r := r) K f) := by
  intro x y h
  funext i
  apply Units.ext
  ext n
  have hi := congrArg (fun g => PowerSeries.coeff n (g i).val) h
  simpa [embedPoints, PowerSeries.coeff_map] using f.injective hi

private lemma embedPoints_step (K : Type) [Field K] [CharP K p] (f : l →+* K)
    (x : Points l r) :
    embedPoints K f (step p m M x) = step p m M (embedPoints K f x) := by
  funext i
  simp only [embedPoints, step, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_zpow]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  apply Units.ext
  ext t
  simp [PowerSeries.coeff_map, iterateFrobenius_def, map_pow]

private lemma embedPoints_step_iterate (K : Type) [Field K] [CharP K p] (f : l →+* K)
    (n : ℕ) (x : Points l r) :
    embedPoints K f ((step p m M)^[n] x) = (step p m M)^[n] (embedPoints K f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact embedPoints_step p m M K f _

private lemma embedPoints_norm (K : Type) [Field K] [CharP K p] (f : l →+* K)
    (d : ℕ) (x : Points l r) :
    embedPoints K f (norm p m M d x) = norm p m M d (embedPoints K f x) := by
  simp only [norm, map_prod]
  exact Finset.prod_congr rfl fun j _ => embedPoints_step_iterate p m M K f j x

private lemma embedPoints_mulSingle (K : Type) [Field K] (f : l →+* K)
    (i : Fin r) (u : (PowerSeries l)ˣ) :
    embedPoints K f (Pi.mulSingle i u) =
      Pi.mulSingle i (Units.map (PowerSeries.map f).toMonoidHom u) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [embedPoints]
  · simp [embedPoints, Pi.mulSingle_eq_of_ne h]

omit [CharP l p] in
private lemma mem_range_of_frobenius_fix [Fintype l] (d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (size : Fintype.card l = p ^ (m * d))
    (c : AlgebraicClosure l) (hc : c ^ (p ^ (m * d)) = c) :
    ∃ a : l, algebraMap l (AlgebraicClosure l) a = c := by
  classical
  let K := AlgebraicClosure l
  let f : l →+* K := algebraMap l K
  let q := p ^ (m * d)
  have hq : 2 ≤ q := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.mul_pos hm hd).ne' p)
  let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hPne : P ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ q : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_zero] at hdeg
    omega
  have hdegP : P.natDegree ≤ q := by
    have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ q : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  let S : Finset K := Finset.univ.image f
  have hScard : S.card = q := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, size]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
    have ha : a ^ q = a := by
      dsimp only [q]
      rw [← size]
      exact FiniteField.pow_card a
    rw [ha, sub_self]
  have hrcard : P.roots.toFinset.card ≤ q :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdegP)
  have hSeq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSsub (by omega)
  have hcroot : c ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp [P, q, hc]
  rw [← hSeq] at hcroot
  rcases Finset.mem_image.mp hcroot with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

private lemma descend_unit [Fintype l] (d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (size : Fintype.card l = p ^ (m * d))
    (u : (PowerSeries (AlgebraicClosure l))ˣ)
    (hu : PowerSeries.map (iterateFrobenius (AlgebraicClosure l) p (m * d)) u.val = u.val) :
    ∃ v : (PowerSeries l)ˣ,
      Units.map (PowerSeries.map (algebraMap l (AlgebraicClosure l))).toMonoidHom v = u := by
  classical
  let K := AlgebraicClosure l
  let f : l →+* K := algebraMap l K
  have hcoeff : ∀ n : ℕ, ∃ a : l, f a = PowerSeries.coeff n u.val := by
    intro n
    have hn := congrArg (PowerSeries.coeff n) hu
    rw [PowerSeries.coeff_map, iterateFrobenius_def] at hn
    exact mem_range_of_frobenius_fix p m d hm hd size (PowerSeries.coeff n u.val) hn
  choose a ha using hcoeff
  let g : PowerSeries l := PowerSeries.mk a
  have hg : PowerSeries.map f g = u.val := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, ha n]
  have hgu : IsUnit g := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk, isUnit_iff_ne_zero]
    intro h0
    have h1 := u.isUnit.map (PowerSeries.constantCoeff (R := K))
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← ha 0, h0, map_zero] at h1
    exact h1.ne_zero rfl
  refine ⟨hgu.unit, ?_⟩
  apply Units.ext
  simpa [IsUnit.unit_spec] using hg

private lemma descend_points [Fintype l] (d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (size : Fintype.card l = p ^ (m * d))
    (u : Points (AlgebraicClosure l) r)
    (hu : ∀ i, PowerSeries.map (iterateFrobenius (AlgebraicClosure l) p (m * d)) (u i).val =
      (u i).val) :
    ∃ v : Points l r,
      embedPoints (AlgebraicClosure l) (algebraMap l (AlgebraicClosure l)) v = u := by
  choose v hv using fun i => descend_unit p m d hm hd size (u i) (hu i)
  exact ⟨v, funext hv⟩

theorem cyclic [Fintype l] (d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (size : Fintype.card l = p ^ (m*d)) (period : M ^ d = 1) :
    (∀ x : Points l r, (step p m M)^[d] x = x) ∧
    (∀ x : Points l r, step p m M x = x ↔ ∃ z : Points l r, norm p m M d z = x) ∧
    (∀ z : Points l r, norm p m M d z = 1 ↔ ∃ y : Points l r, z = step p m M y / y) ∧
    ∀ x : Points l r, step p m M x = x →
      ∃ z : Points l r, norm p m M d z = x ∧
        (∀ i, step p m M (norm p m M d (Pi.mulSingle i (z i))) =
          norm p m M d (Pi.mulSingle i (z i))) ∧
        x = ∏ i, norm p m M d (Pi.mulSingle i (z i)) := by
  classical
  have hfix : ∀ x : Points l r, (step p m M)^[d] x = x := by
    intro x
    funext i
    apply Units.ext
    rw [splitPower p m M d hd period x i]
    ext n
    rw [PowerSeries.coeff_map, iterateFrobenius_def, ← size, FiniteField.pow_card]
  have hstep_norm : ∀ z : Points l r, step p m M (norm p m M d z) = norm p m M d z := by
    intro z
    have h2 : step p m M (norm p m M d z) = ∏ j ∈ Finset.range d, (step p m M)^[j + 1] z := by
      change stepHom (l := l) p m M (∏ j ∈ Finset.range d, (step p m M)^[j] z) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => (Function.iterate_succ_apply' (step p m M) j z).symm
    have h3 := Finset.prod_range_succ (fun j => (step p m M)^[j] z) d
    rw [Finset.prod_range_succ' (fun j => (step p m M)^[j] z) d] at h3
    rw [h2]
    have h4 : (step p m M)^[0] z = (step p m M)^[d] z := (hfix z).symm
    rw [h4] at h3
    exact mul_right_cancel h3
  let K := AlgebraicClosure l
  let f : l →+* K := algebraMap l K
  have hcharK : CharP K p := RingHom.charP_iff_charP f p |>.mp inferInstance
  have hbridge := Conjectures.LanglandsBridges.BridgeV2UnramifiedTorusUnitNorm
    K p (m * d) d (Nat.mul_pos hm hd) hd
  have hstepF : ∀ (x : Points K r) (i : Fin r),
      (((stepHom (l := K) p m M)^[d] x) i).val =
        PowerSeries.map (iterateFrobenius K p (m * d)) (x i).val :=
    fun x i => splitPower (l := K) p m M d hd period x i
  have hpart4 : ∀ x : Points l r, step p m M x = x →
      ∃ z : Points l r, norm p m M d z = x ∧
        (∀ i, step p m M (norm p m M d (Pi.mulSingle i (z i))) =
          norm p m M d (Pi.mulSingle i (z i))) ∧
        x = ∏ i, norm p m M d (Pi.mulSingle i (z i)) := by
    intro x hx
    have hxK : stepHom (l := K) p m M (embedPoints K f x) = embedPoints K f x := by
      change step p m M (embedPoints K f x) = embedPoints K f x
      rw [← embedPoints_step p m M K f x, hx]
    obtain ⟨zK, _, hNzK, hφzK, hfixSingleK, hprodK⟩ :=
      (hbridge.2 r (stepHom (l := K) p m M) hstepF).2 (embedPoints K f x) hxK
    obtain ⟨z, hz⟩ := descend_points p m d hm hd size zK hφzK
    refine ⟨z, ?_, fun i => hstep_norm _, ?_⟩
    · apply embedPoints_injective K f
      rw [embedPoints_norm p m M K f d z, hz]
      exact hNzK
    · apply embedPoints_injective K f
      rw [map_prod]
      have hcongr : ∏ i, embedPoints K f (norm p m M d (Pi.mulSingle i (z i))) =
          ∏ i, norm p m M d (Pi.mulSingle i (zK i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [embedPoints_norm p m M K f d, embedPoints_mulSingle K f i (z i)]
        have hzi : Units.map (PowerSeries.map f).toMonoidHom (z i) = zK i :=
          congrFun hz i
        rw [hzi]
      rw [hcongr]
      exact hprodK
  refine ⟨hfix, ?_, ?_, hpart4⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨z, hz, _, _⟩ := hpart4 x hx
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact hstep_norm z
  · intro z
    constructor
    · intro hNz
      let zK := embedPoints K f z
      have hNzK : norm p m M d zK = 1 := by
        rw [← embedPoints_norm p m M K f d z, hNz, map_one]
      choose u hu using fun i => hbridge.1 (zK i)
      have hud : (step p m M)^[d] u = zK * u := by
        funext i
        apply Units.ext
        rw [splitPower (l := K) p m M d hd period u i]
        exact hu i
      let yK : Points K r := norm p m M d u
      have hstepyK : step p m M yK / yK = zK := by
        have h1 : step p m M yK = ∏ j ∈ Finset.range d, (step p m M)^[j + 1] u := by
          change stepHom (l := K) p m M (∏ j ∈ Finset.range d, (step p m M)^[j] u) = _
          rw [map_prod]
          exact Finset.prod_congr rfl fun j _ => (Function.iterate_succ_apply' (step p m M) j u).symm
        rw [h1]
        change (∏ j ∈ Finset.range d, (step p m M)^[j + 1] u) /
          (∏ j ∈ Finset.range d, (step p m M)^[j] u) = zK
        rw [← Finset.prod_div_distrib, Finset.prod_range_div (fun j => (step p m M)^[j] u),
          hud, Function.iterate_zero_apply, mul_div_cancel_right]
      have hfixyK : (step p m M)^[d] yK = yK := by
        have hcomm : (step p m M)^[d] yK = norm p m M d ((step p m M)^[d] u) := by
          change (stepHom (l := K) p m M)^[d] (∏ j ∈ Finset.range d, (step p m M)^[j] u) = _
          rw [iterate_map_prod_hom]
          refine Finset.prod_congr rfl fun j _ => ?_
          change (step p m M)^[d] ((step p m M)^[j] u) = (step p m M)^[j] ((step p m M)^[d] u)
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
        rw [hcomm, hud]
        change normHom (l := K) p m M d (zK * u) = yK
        rw [map_mul]
        change norm p m M d zK * yK = yK
        rw [hNzK, one_mul]
      have hφyK : ∀ i, PowerSeries.map (iterateFrobenius K p (m * d)) (yK i).val = (yK i).val := by
        intro i
        rw [← splitPower (l := K) p m M d hd period yK i, hfixyK]
      obtain ⟨y, hy⟩ := descend_points p m d hm hd size yK hφyK
      refine ⟨y, ?_⟩
      apply embedPoints_injective K f
      rw [map_div, embedPoints_step p m M K f y, hy]
      exact hstepyK.symm
    · rintro ⟨y, rfl⟩
      have h1 : ∀ j, (step p m M)^[j] (step p m M y / y) =
          (step p m M)^[j + 1] y / (step p m M)^[j] y := fun j => by
        change (stepHom (l := l) p m M)^[j] (step p m M y / y) = _
        rw [iterate_map_div]
        change (step p m M)^[j] (step p m M y) / (step p m M)^[j] y = _
        rw [← Function.iterate_succ_apply]
      rw [norm, Finset.prod_congr rfl fun j _ => h1 j,
        Finset.prod_range_div (fun j => (step p m M)^[j] y), hfix y,
        Function.iterate_zero_apply, div_self']

end Liuxiv.FiniteResidueTorusNorm
