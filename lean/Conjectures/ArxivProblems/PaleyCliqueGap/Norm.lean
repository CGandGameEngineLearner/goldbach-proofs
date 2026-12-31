import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Intersections

noncomputable section

namespace PaleyCurve

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K] {ι : Type*}

section Image

variable {κ : Type*} {u v : κ → K} {D : K[X][Y]} {e k : ℕ}

/-- Evaluation on the index marks. -/
def boxEval (u v : κ → K) (k : ℕ) : box K k →ₗ[K] κ → K where
  toFun P i := P.val.evalEval (u i) (v i)
  map_add' := by intro P Q; ext i; simp [evalEval_add]
  map_smul' := by intro r P; ext i; simp

abbrev W (u v : κ → K) (k : ℕ) := LinearMap.range (boxEval u v k)

lemma vanishing [Fintype κ] (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hcount : 2 * e * k < Fintype.card κ)
    {P : K[X][Y]} (hP : P ∈ box K k) (hvan : ∀ a, P.evalEval (u a) (v a) = 0) :
    D ∣ P := by
  refine divides_of_many hD (by omega) (s := univ) hu.injOn
    (fun i _ => hI i) (fun i _ => hvan i) ?_
  rw [hDx, hDy, card_univ]
  apply lt_of_le_of_lt _ hcount
  rw [mem_box] at hP
  nlinarith [Nat.mul_le_mul_left e hP.1, Nat.mul_le_mul_right e hP.2]

private def mulKer (hDx : xdeg D = e) (hDy : D.natDegree = e) (hek : e ≤ k)
    (hI : ∀ a, D.evalEval (u a) (v a) = 0) :
    box K (k-e) →ₗ[K] LinearMap.ker (boxEval u v k) where
  toFun P := ⟨⟨D * P.val, by
    have h := mul_mem_box (mem_box.mpr ⟨hDx.le,hDy.le⟩) P.property
    rwa [Nat.add_sub_of_le hek] at h⟩, by
      rw [LinearMap.mem_ker]
      ext i
      change (D * P.val).evalEval (u i) (v i) = 0
      rw [evalEval_mul, hI, zero_mul]⟩
  map_add' := by intro P Q; apply Subtype.ext; apply Subtype.ext; exact mul_add _ _ _
  map_smul' := by intro r P; apply Subtype.ext; apply Subtype.ext; exact mul_smul_comm _ _ _

theorem dim_W [Fintype κ] (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hek : e ≤ k) (hcount : 2 * e * k < Fintype.card κ) :
    Module.finrank K (W u v k) = e * (2 * k + 2 - e) := by
  have hbij : Function.Bijective (mulKer hDx hDy hek hI) := by
    constructor
    · intro P Q hpq
      have h : D * P.val = D * Q.val := congrArg (fun z => z.val.val) hpq
      exact Subtype.ext (mul_left_cancel₀ hD.ne_zero h)
    · intro P
      have hp := mem_box.mp P.val.property
      have hdvd : D ∣ P.val.val :=
        vanishing hD hDx hDy he hu hI hcount P.val.property
          (fun i => congrFun (LinearMap.mem_ker.mp P.property) i)
      obtain ⟨Q, hQ⟩ := hdvd
      have hmem : Q ∈ box K (k-e) := by
        by_cases hq : Q = 0
        · rw [hq]; exact Submodule.zero_mem _
        have h₁ : swap D ≠ 0 := by simpa using hD.ne_zero
        have h₂ : swap Q ≠ 0 := by simpa using hq
        rw [hQ, xdeg, map_mul, natDegree_mul h₁ h₂, natDegree_mul hD.ne_zero hq,
          hDy] at hp
        rw [mem_box, xdeg]
        unfold xdeg at hDx
        omega
      exact ⟨⟨Q,hmem⟩, Subtype.ext (Subtype.ext hQ.symm)⟩
  have h₁ := (LinearEquiv.ofBijective _ hbij).finrank_eq
  have h₂ := LinearMap.finrank_range_add_finrank_ker (K := K) (V := box K k)
    (V₂ := κ → K) (boxEval u v k)
  rw [finrank_box] at h₁
  rw [← h₁, finrank_box] at h₂
  unfold W
  have ha : k - e + e = k := Nat.sub_add_cancel hek
  have hb : 2 * k + 2 - e + e = 2 * k + 2 := Nat.sub_add_cancel (by omega)
  nlinarith [congrArg (fun n : ℕ => (n+1)^2) ha, congrArg (fun n : ℕ => e*n) hb,
    congrArg (fun n : ℕ => 2*e*n) ha]

end Image

section Determinant

open Module

variable {A I J : Type*} [AddCommGroup A] [Module K A]
  [FiniteDimensional K A] [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] [Fintype J] in
private lemma extend_columns (b : Basis I K A) {w : J → A} (hw : LinearIndependent K w) :
    ∃ (c : Basis I K A) (g : J ↪ I), ∀ i, c (g i) = w i := by
  classical
  let t := hw.linearIndepOn_id.extend (Set.subset_univ _)
  let b' : Basis t K A := Basis.extend hw.linearIndepOn_id
  let _ : Fintype t := FiniteDimensional.fintypeBasisIndex b'
  let e : t ≃ I := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis b))
  let j : J → t := fun i =>
    ⟨w i, hw.linearIndepOn_id.subset_extend (Set.subset_univ _) (Set.mem_range_self _)⟩
  have hj : Function.Injective j := fun _ _ h => hw.injective (congrArg Subtype.val h)
  exact ⟨b'.reindex e, ⟨e ∘ j, e.injective.comp hj⟩, fun i => by
    change b'.reindex e (e (j i)) = _
    rw [Basis.reindex_apply, e.symm_apply_apply]
    exact Basis.extend_apply_self _ _⟩

private lemma det_multiple {R : Type*} [CommRing R] (M : Matrix I I R)
    (g : J ↪ I) (z : R) (n : ℕ) (hm : ∀ i j, z ^ n ∣ M i (g j)) :
    z ^ (n * Fintype.card J) ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let s := Finset.univ.map g
  have hs : z ^ (n * Fintype.card J) = ∏ _i ∈ s, z ^ n := by
    rw [Finset.prod_const, show s.card = Fintype.card J by simp [s], pow_mul]
  rw [hs]
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset s univ
    (fun i => M (σ i) i) (Finset.subset_univ s))
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact hm _ _

def formMatrix (b : Basis I K A) (T : A →ₗ[K] I → K[X]) : Matrix I I K[X] :=
  Matrix.of fun i j => T (b j) i

omit [FiniteDimensional K A] [DecidableEq I] in
private lemma formMatrix_change (b c : Basis I K A) (T : A →ₗ[K] I → K[X]) :
    formMatrix b T * (b.toMatrix c).map C = formMatrix c T := by
  ext i j : 1
  rw [Matrix.mul_apply]
  change (∑ k, T (b k) i * C ((b.toMatrix c) k j)) = T (c j) i
  conv_rhs => rw [← b.sum_repr (c j), map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, Pi.smul_apply, Basis.toMatrix_apply, smul_eq_C_mul, mul_comm]

lemma det_contact (b : Basis I K A) (T : A →ₗ[K] I → K[X])
    {w : J → A} (hw : LinearIndependent K w)
    (z : K[X]) (n : ℕ) (hm : ∀ i j, z ^ n ∣ T (w j) i) :
    z ^ (n * Fintype.card J) ∣ (formMatrix b T).det := by
  obtain ⟨c,g,hg⟩ := extend_columns b hw
  rw [← formMatrix_change c b, Matrix.det_mul]
  apply dvd_mul_of_dvd_left
  apply det_multiple _ g
  intro i j
  change z ^ n ∣ T (c (g j)) i
  rw [hg]
  exact hm i j

end Determinant

section Multipliers

variable {κ : Type*} {u v : κ → K} {D : K[X][Y]} {e k j : ℕ}

/-- Product of coordinate differences as an index polynomial. -/
def pairForm (a b : K) : K[X][Y] := (CC a - C X) * (CC b - Y)

lemma pairForm_mem (a b : K) : pairForm a b ∈ box K 1 := by
  have h₁ : (CC a - C X : K[X][Y]).natDegree = 0 := by
    rw [CC, ← map_sub, natDegree_C]
  have h₂ (r : K) : (CC r - Y : K[X][Y]).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  rw [mem_box, xdeg, pairForm, map_mul, map_sub, map_sub,
      swap_C_C, swap_C_C, swap_X, swap_Y]
  constructor
  · apply natDegree_mul_le.trans
    rw [h₂ a, ← map_sub, natDegree_C, add_zero]
  · apply natDegree_mul_le.trans
    rw [h₁, h₂ b, zero_add]

lemma pairForm_eval (a b x y : K) :
    (pairForm a b).evalEval x y = (a-x)*(b-y) := by
  rw [pairForm, evalEval_mul, evalEval_sub, evalEval_sub, evalEval_CC, evalEval_CC,
    evalEval_X, evalEval_C, eval_X]

lemma not_dvd_pairForm (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (a b : K) : ¬ D ∣ pairForm a b := by
  intro hd
  rcases hD.prime.dvd_or_dvd hd with h|h
  · have hz : (CC a - C X : K[X][Y]) ≠ 0 := by
      rw [CC, ← map_sub, ← neg_sub, map_neg]
      exact neg_ne_zero.mpr (C_ne_zero.mpr (X_sub_C_ne_zero a))
    have h₁ := natDegree_le_of_dvd h hz
    rw [CC, ← map_sub, natDegree_C] at h₁
    omega
  · have hs := map_dvd swap h
    change swap D ∣ swap (CC b - Y) at hs
    rw [map_sub, swap_C_C, swap_Y, ← map_sub] at hs
    have hz : (C (C b - X) : K[X][Y]) ≠ 0 := by
      rw [← neg_sub, map_neg]
      exact neg_ne_zero.mpr (C_ne_zero.mpr (X_sub_C_ne_zero b))
    have h₁ := natDegree_le_of_dvd hs hz
    rw [natDegree_C] at h₁
    unfold xdeg at hDx
    omega

def pairVal (u v : κ → K) (a b : K) : κ → K :=
  fun i => (a - u i)*(b - v i)

lemma pairVal_mem (u v : κ → K) (a b : K) : pairVal u v a b ∈ W u v 1 := by
  refine ⟨⟨pairForm a b, pairForm_mem _ _⟩, ?_⟩
  exact funext fun i => pairForm_eval a b _ _

lemma mul_mem_W {z t : κ → K} (hz : z ∈ W u v k) (ht : t ∈ W u v j) :
    z * t ∈ W u v (k+j) := by
  obtain ⟨P, rfl⟩ := hz
  obtain ⟨Q, rfl⟩ := ht
  refine ⟨⟨P.val * Q.val, mul_mem_box P.property Q.property⟩, ?_⟩
  exact funext fun i => evalEval_mul _ _ _ _

lemma pow_mem_W {z : κ → K} (hz : z ∈ W u v 1) (j : ℕ) :
    z ^ j ∈ W u v j := by
  obtain ⟨P,rfl⟩ := hz
  refine ⟨⟨P.val ^ j, by simpa using pow_mem_box P.property j⟩, ?_⟩
  exact funext fun i => evalEval_pow _ _ _ _

def firstMap (u v : κ → K) (a b : K) (hjk : j ≤ k) :
    W u v (k-j) →ₗ[K] W u v k where
  toFun z := ⟨pairVal u v a b ^ j * z.val, by
    have hz := mul_mem_W (pow_mem_W (pairVal_mem u v a b) j) z.property
    rwa [Nat.add_sub_of_le hjk] at hz⟩
  map_add' := by intro z t; apply Subtype.ext; exact mul_add _ _ _
  map_smul' := by intro r z; apply Subtype.ext; exact mul_smul_comm _ _ _

lemma firstMap_injective [Fintype κ] (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hcount : 2 * e * k < Fintype.card κ)
    (a b : K) (hjk : j ≤ k) :
    Function.Injective (firstMap u v a b hjk) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨Q,hQ⟩ := z.property
  have hmem : pairForm a b ^ j * Q.val ∈ box K k := by
    have h := mul_mem_box (pow_mem_box (pairForm_mem a b) j) Q.property
    rwa [mul_one, Nat.add_sub_of_le hjk] at h
  have hd : D ∣ pairForm a b ^ j * Q.val := by
    refine vanishing hD hDx hDy he hu hI hcount hmem (fun i => ?_)
    rw [evalEval_mul, evalEval_pow, pairForm_eval]
    change (pairVal u v a b i)^j * (boxEval u v (k-j) Q i) = 0
    rw [hQ]
    exact congrFun (congrArg Subtype.val hz) i
  have hq : D ∣ Q.val := (hD.prime.dvd_or_dvd hd).resolve_left fun h =>
    not_dvd_pairForm hD hDx hDy he a b (hD.prime.dvd_of_dvd_pow h)
  apply Subtype.ext
  change z.val = 0
  rw [← hQ]
  ext i
  change Q.val.evalEval (u i) (v i) = 0
  obtain ⟨P,hP⟩ := hq
  rw [hP, evalEval_mul, hI, zero_mul]

end Multipliers

end PaleyCurve

end

noncomputable section

namespace PaleyCurve

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K] {ι : Type*}

section Contacts

variable {κ I : Type*} [Fintype κ] {u v : κ → K} {h j k : ℕ}

private lemma functional_sum (φ : (κ → K) →ₗ[K] K) (w : κ → K) :
    ∑ a, φ (Pi.basisFun K κ a) * w a = φ w := by
  conv_rhs => rw [← (Pi.basisFun K κ).sum_repr w, map_sum]
  apply sum_congr rfl
  intro a _
  rw [Pi.basisFun_repr, map_smul, smul_eq_mul, mul_comm]

private lemma drop_power {z : K} (hz : z = 0 ∨ z ^ h = 1)
    {i : ℕ} (hi : i < j) (hi' : i ≤ h) :
    z ^ (h - i) * z ^ j = z ^ (j - i) := by
  rcases hz with h0 | h1
  · rw [h0, zero_pow (show j ≠ 0 by omega), mul_zero, zero_pow (show j - i ≠ 0 by omega)]
  · rw [← pow_add, show h-i+j = h+(j-i) by omega, pow_add, h1, one_mul]

private def arc (u v : κ → K) (q : K[X]) (a : κ) :=
  (X - C (u a)) * (q - C (v a))

omit [Fintype κ] in
private lemma arc_eval (u v : κ → K) (q : K[X]) (a : κ) (t : K) :
    (arc u v q a).eval t = pairVal u v t (q.eval t) a := by
  simp [arc, pairVal]

private lemma vanish_low [Infinite K] (φ : (κ → K) →ₗ[K] K)
    (hφ : ∀ w ∈ W u v k, φ w = 0)
    (x y : K) (q : K[X]) (hz : ∀ a, pairVal u v x y a = 0 ∨ pairVal u v x y a ^ h = 1)
    {i : ℕ} (hi : i < j) (hi' : i ≤ h) (hjk : j ≤ k) (w : W u v (k-j)) :
    (∑ a, (arc u v q a - C (pairVal u v x y a)) ^ i *
       (C (pairVal u v x y a)) ^ (h-i) * (h.choose i : K[X]) *
       C (φ (Pi.basisFun K κ a) * (pairVal u v x y a ^ j * w.val a))) = 0 := by
  apply Polynomial.zero_of_eval_zero
  intro t
  let m := (pairVal u v t (q.eval t) - pairVal u v x y) ^ i *
    pairVal u v x y ^ (j-i) * w.val
  have hm : m ∈ W u v k := by
    have h1 := (W u v 1).sub_mem (pairVal_mem u v t (q.eval t)) (pairVal_mem u v x y)
    have h2 := mul_mem_W (mul_mem_W (pow_mem_W h1 i)
      (pow_mem_W (pairVal_mem u v x y) (j-i))) w.property
    rwa [Nat.add_sub_of_le hi.le, Nat.add_sub_of_le hjk] at h2
  calc
    _ = (h.choose i : K) * φ m := by
      rw [← functional_sum, Finset.mul_sum, eval_finsetSum]
      apply sum_congr rfl
      intro a _
      simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_natCast, arc_eval, m,
        Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
      rw [← drop_power (hz a) hi hi']
      ring
    _ = 0 := by rw [hφ m hm, mul_zero]

private lemma column_contact [Infinite K] (φ : (κ → K) →ₗ[K] K)
    (hφ : ∀ w ∈ W u v k, φ w = 0)
    (x y : K) (q : K[X]) (hq : q.eval x = y)
    (hz : ∀ a, pairVal u v x y a = 0 ∨ pairVal u v x y a ^ h = 1)
    (hjk : j ≤ k) (w : W u v (k-j)) :
    (X - C x) ^ j ∣ ∑ a, (arc u v q a) ^ h *
       C (φ (Pi.basisFun K κ a) * (pairVal u v x y a ^ j * w.val a)) := by
  have hbin (a : κ) : arc u v q a ^ h =
      ∑ i ∈ range (h+1), (arc u v q a - C (pairVal u v x y a)) ^ i *
         (C (pairVal u v x y a)) ^ (h-i) * (h.choose i : K[X]) := by
    rw [← add_pow, sub_add_cancel]
  simp_rw [hbin, sum_mul]
  rw [sum_comm]
  apply Finset.dvd_sum
  intro i hi
  by_cases hij : i < j
  · rw [vanish_low φ hφ x y q hz hij (Nat.le_of_lt_succ (mem_range.mp hi)) hjk w]
    exact dvd_zero _
  · apply Finset.dvd_sum
    intro a _
    have hd : X - C x ∣ arc u v q a - C (pairVal u v x y a) := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, arc_eval, hq, sub_self]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact (pow_dvd_pow _ (le_of_not_gt hij)).trans (pow_dvd_pow_of_dvd hd _)

end Contacts

section InterpolationMatrix

open Module

variable {κ I : Type*} [Fintype κ] {u v : κ → K} {h j k e : ℕ}

private def polyMatrix (u v : κ → K) (h : ℕ)
    (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v k)) : Matrix I I K[X][Y] :=
  Matrix.of fun i l => ∑ a, pairForm (u a) (v a) ^ h *
    CC (φ i (Pi.basisFun K κ a) * (b l).val a)

private lemma polyMatrix_mem (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v k))
    (h : ℕ) (i l : I) : polyMatrix u v h φ b i l ∈ box K h := by
  apply Submodule.sum_mem
  intro a _
  have hc (c : K) : CC c ∈ box K 0 := by
    rw [mem_box, xdeg, swap_C_C, natDegree_C]
    exact ⟨le_rfl,le_rfl⟩
  exact (show pairForm (u a) (v a) ^ h *
      CC (φ i (Pi.basisFun K κ a) * (b l).val a) ∈ box K h from by
    simpa using mul_mem_box (pow_mem_box (pairForm_mem (u a) (v a)) h)
      (hc (φ i (Pi.basisFun K κ a) * (b l).val a)))

private def branchMap (u v : κ → K) (k h : ℕ) (φ : I → (κ → K) →ₗ[K] K) (q : K[X]) :
    W u v k →ₗ[K] I → K[X] where
  toFun z i := ∑ a, (arc u v q a)^h * C (φ i (Pi.basisFun K κ a) * z.val a)
  map_add' := by
    intro z t
    ext i : 1
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, map_add, sum_add_distrib]
  map_smul' := by
    intro r z
    ext i : 1
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_eq_C_mul, Finset.mul_sum, map_mul]
    apply sum_congr rfl
    intro a _
    ring

omit [Fintype κ] in
private lemma pairForm_arc (u v : κ → K) (q : K[X]) (a : κ) :
    (pairForm (u a) (v a)).eval q = arc u v q a := by
  simp only [pairForm, CC, eval_mul, eval_sub, eval_X, eval_C, arc]
  ring

private lemma polyMatrix_arc (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v k))
    (h : ℕ) (q : K[X]) :
    (polyMatrix u v h φ b).map (evalRingHom q) = formMatrix b (branchMap u v k h φ q) := by
  ext i l : 1
  simp only [polyMatrix, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom, eval_finsetSum,
    eval_mul, eval_pow, pairForm_arc, CC, eval_C, formMatrix, branchMap,
    LinearMap.coe_mk, AddHom.coe_mk]

variable [Fintype I] [DecidableEq I]

private lemma det_natDegree_le {R : Type*} [CommRing R]
    {M : Matrix I I R[X]} (hM : ∀ i l, (M i l).natDegree ≤ h) :
    M.det.natDegree ≤ Fintype.card I * h := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_card_nsmul _ _ h (fun i _ => hM _ _)).trans (by simp)

private lemma det_box {M : Matrix I I K[X][Y]} (hM : ∀ i l, M i l ∈ box K h) :
    M.det ∈ box K (Fintype.card I * h) := by
  rw [mem_box, xdeg, AlgEquiv.map_det]
  exact ⟨det_natDegree_le (fun i l => (mem_box.mp (hM i l)).1),
    det_natDegree_le (fun i l => (mem_box.mp (hM i l)).2)⟩

private lemma det_eq_one {r s : K} (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v k))
    (hφ : ∀ i l, φ i (pairVal u v r s ^ h * (b l).val) = if i = l then 1 else 0) :
    (polyMatrix u v h φ b).det.evalEval r s = 1 := by
  change evalEvalRingHom r s _ = _
  rw [RingHom.map_det]
  change ((polyMatrix u v h φ b).map (evalEvalRingHom r s)).det = 1
  suffices (polyMatrix u v h φ b).map (evalEvalRingHom r s) = 1 by
    rw [this, Matrix.det_one]
  ext i l
  rw [Matrix.one_apply, ← hφ i l, ← functional_sum]
  simp only [polyMatrix, Matrix.map_apply, Matrix.of_apply, coe_evalEvalRingHom,
    evalEval_finsetSum, evalEval_mul, evalEval_pow, pairForm_eval, evalEval_CC,
    Pi.mul_apply, Pi.pow_apply, pairVal]
  apply sum_congr rfl
  intro a _
  rw [show (u a - r)*(v a - s) = (r-u a)*(s-v a) by ring]
  ring

private lemma polyMatrix_contact [Infinite K] {D : K[X][Y]} (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hcount : 2 * e * k < Fintype.card κ)
    (φ : I → (κ → K) →ₗ[K] K)
    (hφ : ∀ i, ∀ z ∈ W u v k, φ i z = 0)
    (b : Basis I K (W u v k)) (hjk : j ≤ k)
    (x y : K) (q : K[X]) (hq : q.eval x = y)
    (hz : ∀ a, pairVal u v x y a = 0 ∨ pairVal u v x y a ^ h = 1) :
    (X - C x) ^ (j * finrank K (W u v (k-j))) ∣
        (polyMatrix u v h φ b).det.eval q := by
  let c := Module.finBasis K (W u v (k-j))
  have hi := firstMap_injective hD hDx hDy he hu hI hcount x y hjk
  have hw := c.linearIndependent.map' (firstMap u v x y hjk) (LinearMap.ker_eq_bot.mpr hi)
  change _ ∣ evalRingHom q _
  rw [RingHom.map_det]
  change _ ∣ ((polyMatrix u v h φ b).map (evalRingHom q)).det
  rw [polyMatrix_arc]
  have hm := det_contact b (branchMap u v k h φ q) hw (X - C x) j
    (fun i l => column_contact (φ i) (hφ i) x y q hq hz hjk (c l))
  simpa only [Fintype.card_fin] using hm

end InterpolationMatrix

section Projection

open Module

variable {κ I : Type*} [DecidableEq I]

private lemma separating {V : Submodule K (κ → K)} (b : Basis I K V)
    (w : κ → K) (h : ∀ z : V, w * z.val ∈ V → z = 0) :
    ∃ φ : I → (κ → K) →ₗ[K] K,
      (∀ i, ∀ z ∈ V, φ i z = 0) ∧
      ∀ i l, φ i (w * (b l).val) = if i = l then 1 else 0 := by
  let T : V →ₗ[K] κ → K :=
    { toFun := fun z => w * z.val
      map_add' := fun z s => mul_add w z.val s.val
      map_smul' := fun c z => mul_smul_comm c w z.val }
  have hk : LinearMap.ker (V.mkQ.comp T) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    exact h z ((Submodule.Quotient.mk_eq_zero V).mp hz)
  obtain ⟨g,hg⟩ := (V.mkQ.comp T).exists_leftInverse_of_injective hk
  refine ⟨fun i => (b.coord i).comp (g.comp V.mkQ), ?_, ?_⟩
  · intro i z hz
    have he : V.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hz
    simp only [LinearMap.comp_apply, he, map_zero]
  · intro i l
    have he : g (V.mkQ (w * (b l).val)) = b l := LinearMap.congr_fun hg (b l)
    simp only [LinearMap.comp_apply, he, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, eq_comm]

end Projection

private lemma moving_relation {K ι κ : Type*} [Field K] [Infinite K]
    [Fintype ι] [Fintype κ] {p h k j f e : ℕ} [CharP K p]
    {F D : K[X][Y]} (hF : Irreducible F) (hD : Irreducible D)
    (hFx : (swap F).natDegree = f) (hFy : F.natDegree = f)
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (hf : 0 < f) (he : 0 < e) (hfp : f < p)
    {x y : ι → K} {u v : κ → K} (hx : Function.Injective x)
    (hu : Function.Injective u)
    (hC : ∀ i, F.evalEval (x i) (y i) = 0)
    (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hsq : ∀ i a, ((x i - u a) * (y i - v a)) = 0 ∨
                     ((x i - u a) * (y i - v a)) ^ h = 1)
    (hjk : j + e ≤ k)
    (hcount : 2 * e * (2 * k + 1) < Fintype.card κ)
    (hdense : 2 * f * h * (e * (2 * k + 2 - e)) <
        (Fintype.card ι - 2 * f ^ 2) * (j * (e * (2 * (k - j) + 2 - e))))
    (r s : K) (hrs : F.evalEval r s = 0) :
    ∃ z : W u v k, z ≠ 0 ∧ pairVal u v r s ^ h * z.val ∈ W u v k := by
  classical
  by_contra! hbad
  let b := Module.finBasis K (W u v k)
  have hsep : ∀ z : W u v k, pairVal u v r s ^ h * z.val ∈ W u v k → z = 0 := by
    intro z hz
    by_contra hne
    exact hbad z hne hz
  obtain ⟨φ,hφ,hb⟩ := separating b _ hsep
  let M := polyMatrix u v h φ b
  have hsmall : 2 * e * k < Fintype.card κ := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show k ≤ 2*k+1 by omega)) hcount
  have hlower : 2 * e * (k-j) < Fintype.card κ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hsmall
  have hk : e ≤ k := by omega
  have hw₁ := dim_W hD hDx hDy he hu hI hk hsmall
  have hw₂ := dim_W hD hDx hDy he hu hI (show e ≤ k-j by omega) hlower
  have hdeg : M.det ∈ box K (Module.finrank K (W u v k) * h) := by
    simpa only [Fintype.card_fin] using det_box (polyMatrix_mem φ b h)
  have hdiv : F ∣ M.det := by
    apply divides_many_contact hF hFx hFy hf hfp hx hC
      (m := j * Module.finrank K (W u v (k-j)))
    · exact fun i q hq =>
        polyMatrix_contact hD hDx hDy he hu hI hsmall φ hφ b (by omega) _ _ q hq (hsq i)
    rw [mem_box] at hdeg
    rw [← hw₁, ← hw₂] at hdense
    refine lt_of_le_of_lt ?_ hdense
    have hm := Nat.mul_le_mul_left f hdeg.1
    have hn := Nat.mul_le_mul_right f hdeg.2
    exact (Nat.add_le_add hm hn).trans (le_of_eq (by ring))
  have hvan : M.det.evalEval r s = 0 := by
    obtain ⟨P,hP⟩ := hdiv
    rw [hP, evalEval_mul, hrs, zero_mul]
  exact one_ne_zero ((det_eq_one φ b hb).symm.trans hvan)

private lemma square_transfer {K : Type*} [Field K] {p h : ℕ} [CharP K p] [Fact p.Prime]
    {r s u v a b : K} (hp : 2 * h + 1 = p)
    (hu : u ^ p = v) (hv : v ^ p = u)
    (hb : b = ((r-u)*(s-v)) ^ h * a) :
    ((r-u)*(s-v))*b^2 - ((r^p-v)*(s^p-u))*a^2 = 0 := by
  have hw : ((r-u)*(s-v)) ^ p = (r^p-v)*(s^p-u) := by
    rw [mul_pow, sub_pow_char, sub_pow_char, hu, hv]
  have hpow (t : K) : t ^ p = (t ^ h)^2 * t := by
    rw [← hp, pow_succ, Nat.mul_comm 2 h, pow_mul]
  rw [← hw, hb, hpow]
  ring

/-- The moving interpolation argument uses only polynomial operations, determinants and
univariate lifting. The field may already contain a generic point of the first curve. -/
theorem moving {K ι κ : Type*} [Field K] [Infinite K]
    [Fintype ι] [Fintype κ] {p h k j f e : ℕ} [CharP K p] [Fact p.Prime]
    {F D : K[X][Y]} (hF : Irreducible F) (hD : Irreducible D)
    (hFx : (swap F).natDegree = f) (hFy : F.natDegree = f)
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (hf : 0 < f) (he : 0 < e) (hfp : f < p)
    {x y : ι → K} {u v : κ → K} (hx : Function.Injective x)
    (hu : Function.Injective u)
    (hC : ∀ i, F.evalEval (x i) (y i) = 0)
    (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hp : 2 * h + 1 = p) (huv : ∀ a, u a ^ p = v a)
    (hvu : ∀ a, v a ^ p = u a)
    (hsq : ∀ i a, ((x i - u a) * (y i - v a)) = 0 ∨
                     ((x i - u a) * (y i - v a)) ^ h = 1)
    (hjk : j + e ≤ k) (_hJ : 0 < j)
    (hcount : 2 * e * (2 * k + 1) < Fintype.card κ)
    (hdense : 2 * f * h * (e * (2 * k + 2 - e)) <
        (Fintype.card ι - 2 * f ^ 2) * (j * (e * (2 * (k - j) + 2 - e))))
    (r s : K) (hrs : F.evalEval r s = 0) :
    ∃ A B : K[X][Y], ¬ D ∣ A ∧
      (D ∣
       (CC r - C X) * (CC s - Y) * B ^ 2 -
       (CC (r ^ p) - Y) * (CC (s ^ p) - C X) * A ^ 2) := by
  obtain ⟨z,hz,hmem⟩ :=
    moving_relation hF hD hFx hFy hDx hDy hf he hfp hx hu hC hI hsq hjk hcount hdense r s hrs
  obtain ⟨A,hA⟩ := z.property
  obtain ⟨B,hB⟩ := hmem
  refine ⟨A.val, B.val, ?_, ?_⟩
  · rintro ⟨P,hP⟩
    apply hz
    apply Subtype.ext
    change z.val = 0
    rw [← hA]
    ext i
    change A.val.evalEval (u i) (v i) = 0
    rw [hP, evalEval_mul, hI, zero_mul]
  · apply vanishing hD hDx hDy he hu hI hcount
    · have ha := mul_mem_box (pairForm_mem (s^p) (r^p)) (pow_mem_box A.property 2)
      have hb := mul_mem_box (pairForm_mem r s) (pow_mem_box B.property 2)
      rw [Nat.add_comm 1] at ha hb
      unfold pairForm at ha hb
      rw [mul_comm (CC (s^p) - C X)] at ha
      exact (box K (2*k+1)).sub_mem hb ha
    · intro i
      have heq : B.val.evalEval (u i) (v i) = ((r-u i)*(s-v i)) ^ h *
          A.val.evalEval (u i) (v i) := by
        change boxEval u v k B i = (pairVal u v r s ^ h * boxEval u v k A) i
        rw [hA,hB]
      simp only [evalEval_sub, evalEval_mul, evalEval_C, eval_C, eval_X, evalEval_X,
        evalEval_pow]
      exact square_transfer hp (huv i) (hvu i) heq

end PaleyCurve

end

/-!
# Classification after the moving determinant

The key step repeatedly cancels the vertical coordinate factor, after
multiplying away a possible diagonal root in the other coordinate.
-/

noncomputable section

namespace PaleyClass

open Polynomial Polynomial.Bivariate

universe u v

section Generic

variable {K : Type u} [Field K]

/-- The generic point of an irreducible affine plane polynomial, packaged
as a continuation so a proof can use its field without fixing a model. -/
theorem atGeneric {F : K[X][Y]} (hF : Irreducible F) {P : Prop}
    (usePoint : ∀ (L : Type u) [Field L] [Algebra K L] (r s : L),
      (∀ G : K[X][Y], (G.map (mapRingHom (algebraMap K L))).evalEval r s = 0 ↔ F ∣ G) →
      P) : P := by
  let I := Ideal.span ({F} : Set K[X][Y])
  let _ : I.IsPrime := (Ideal.span_singleton_prime hF.ne_zero).mpr hF.prime
  suffices h : ∀ (R : Type u) [CommRing R] [IsDomain R] (q : K[X][Y] →+* R),
      (∀ G, q G = 0 ↔ F ∣ G) → P by
    apply h (K[X][Y] ⧸ I) (Ideal.Quotient.mk I)
    intro G
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  intro R _ _ q hq
  let L := FractionRing R
  let a : K[X][Y] →+* L := (algebraMap R L).comp q
  let _ : Algebra K L := (a.comp (C.comp C)).toAlgebra
  let r := a (C X)
  let s := a Y
  apply usePoint L r s
  have hv : (evalEvalRingHom r s).comp (mapRingHom (mapRingHom (algebraMap K L))) = a := by
    refine Polynomial.ringHom_ext (fun Q => ?_) ?_
    · change (map (mapRingHom (algebraMap K L)) (C Q)).evalEval r s = a (C Q)
      rw [map_C, evalEval_C]
      have hh : (evalRingHom r).comp (mapRingHom (algebraMap K L)) = a.comp C := by
        refine Polynomial.ringHom_ext (fun t => ?_) ?_
        · change (map (algebraMap K L) (C t)).eval r = a (C (C t))
          rw [map_C, eval_C]
          rfl
        · change (map (algebraMap K L) X).eval r = a (C X)
          rw [map_X, eval_X]
      exact DFunLike.congr_fun hh Q
    · change (map (mapRingHom (algebraMap K L)) X).evalEval r s = a Y
      rw [map_X, evalEval_X]
  intro G
  change ((evalEvalRingHom r s).comp (mapRingHom (mapRingHom (algebraMap K L)))) G = 0 ↔ _
  rw [hv]
  unfold a
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective R L), hq]

end Generic

section Specialization

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

private theorem specialize [IsAlgClosed K] (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra K R] [Algebra.FiniteType K R] : Nonempty (R →ₐ[K] K) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  have : Module.Finite K (R ⧸ I) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ I)
  exact ⟨(IsAlgClosed.lift : (R ⧸ I) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K I)⟩

private theorem liftCoefficients (P : L[X][Y]) :
    ∃ J : Finset L, ∀ R : Subalgebra K L, (∀ x ∈ J, x ∈ R) →
    ∃ Q : R[X][Y], Q.map (mapRingHom R.val.toRingHom) = P := by
  classical
  let J (i : ℕ) := (P.coeff i).support.image (P.coeff i).coeff
  refine ⟨P.support.biUnion J, fun R h => ?_⟩
  change P ∈ lifts (mapRingHom R.val.toRingHom)
  rw [lifts_iff_coeff_lifts]
  intro i
  change P.coeff i ∈ lifts R.val.toRingHom
  rw [lifts_iff_coeff_lifts]
  intro j
  by_cases hz : (P.coeff i).coeff j = 0
  · exact ⟨0, by rw [map_zero, hz]⟩
  have hi : P.coeff i ≠ 0 := fun e => hz (by rw [e, coeff_zero])
  have hm : (P.coeff i).coeff j ∈ R :=
    h _ (Finset.mem_biUnion.mpr ⟨i, mem_support_iff.mpr hi,
      Finset.mem_image.mpr ⟨j, mem_support_iff.mpr hz, rfl⟩⟩)
  exact ⟨⟨_, hm⟩, rfl⟩

theorem mapPoly_injective {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Injective f) : Function.Injective (mapRingHom f) :=
  Polynomial.map_injective f hf

theorem swap_mapHom {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (P : A[X][Y]) :
    swap (P.map (mapRingHom φ)) = (swap P).map (mapRingHom φ) := by
  induction P using Polynomial.induction_on' with
  | add => simp_all only [Polynomial.map_add, map_add]
  | monomial i p =>
    induction p using Polynomial.induction_on' with
    | add => simp_all only [Polynomial.map_add, map_add]
    | monomial j a =>
      rw [Polynomial.map_monomial, swap_monomial_monomial, Polynomial.map_monomial]
      change swap (monomial i ((monomial j a).map φ)) = monomial j ((monomial i a).map φ)
      rw [Polynomial.map_monomial, Polynomial.map_monomial, swap_monomial_monomial]

private theorem degreeZeroUnit {k : Type*} [Field k] {P : k[X][Y]}
    (hn : P ≠ 0) (hy : P.natDegree = 0) (hx : (swap P).natDegree = 0) : IsUnit P := by
  have hP := eq_C_of_natDegree_eq_zero hy
  rw [hP, swap_C, natDegree_map_eq_of_injective C_injective] at hx
  have hQ := eq_C_of_natDegree_eq_zero hx
  rw [hP, hQ] at hn ⊢
  rw [isUnit_C, isUnit_C, isUnit_iff_ne_zero]
  exact fun h => hn (by rw [h, map_zero, map_zero])

private theorem noDrop {R : Type*} [CommRing R] [IsDomain R]
    {k : Type*} [Field k] {f : R →+* k} {P Q : R[X][Y]}
    (hne : (P * Q).map (mapRingHom f) ≠ 0)
    (heq : ((P * Q).map (mapRingHom f)).natDegree = (P * Q).natDegree) :
    (P.map (mapRingHom f)).natDegree = P.natDegree := by
  have hpq : P * Q ≠ 0 := by
    rintro he
    exact hne (by rw [he, Polynomial.map_zero])
  rw [Polynomial.map_mul] at hne heq
  have h' := (mul_ne_zero_iff.mp hne)
  have h := mul_ne_zero_iff.mp hpq
  rw [natDegree_mul h'.1 h'.2, natDegree_mul h.1 h.2] at heq
  have hy : (Q.map (mapRingHom f)).natDegree ≤ Q.natDegree := natDegree_map_le
  exact Nat.le_antisymm natDegree_map_le (by omega)

omit [Algebra K L] in
private theorem unitLeft {R : Type*} [CommRing R] [IsDomain R]
    [Algebra K R] {φ : R →+* K} (hc : φ.comp (algebraMap K R) = RingHom.id K)
    {P Q : R[X][Y]} {D : K[X][Y]} (hd : D ≠ 0)
    (he : D.map (mapRingHom (algebraMap K R)) = P * Q)
    (hu : IsUnit (P.map (mapRingHom φ))) {ψ : R →+* L} (hψ : Function.Injective ψ) :
    IsUnit (P.map (mapRingHom ψ)) := by
  have hi := mapPoly_injective (algebraMap K R).injective
  have hgen (A B : R[X][Y]) (G : K[X][Y]) (hg : G ≠ 0)
      (hh : G.map (mapRingHom (algebraMap K R)) = A * B)
      (hu' : IsUnit (A.map (mapRingHom φ))) : A.natDegree = 0 := by
    have hmap : (A * B).map (mapRingHom φ) = G := by
      rw [← hh, map_map, mapRingHom_comp, hc, mapRingHom_id, Polynomial.map_id]
    have hdeg : ((A * B).map (mapRingHom φ)).natDegree = (A * B).natDegree := by
      rw [hmap, ← hh, natDegree_map_eq_of_injective hi]
    rw [← noDrop (by rw [hmap]; exact hg) hdeg]
    exact natDegree_eq_zero_of_isUnit hu'
  apply degreeZeroUnit
  · apply (map_ne_zero_iff _ (mapPoly_injective (mapPoly_injective hψ))).mpr
    intro hz
    exact hu.ne_zero (by rw [hz, Polynomial.map_zero])
  · rw [natDegree_map_eq_of_injective (mapPoly_injective hψ)]
    exact hgen _ _ _ hd he hu
  · rw [swap_mapHom, natDegree_map_eq_of_injective (mapPoly_injective hψ)]
    apply hgen (swap P) (swap Q) (swap D) (by simpa using hd)
    · rw [← swap_mapHom, he, map_mul]
    · rw [← swap_mapHom]
      exact hu.map swap

/-- Irreducibility of a bivariate polynomial over an algebraically closed
base is unchanged by any field extension. -/
theorem liftIrreducible [IsAlgClosed K] {D : K[X][Y]} (hD : Irreducible D) :
    Irreducible (D.map (mapRingHom (algebraMap K L))) := by
  classical
  have hi := mapPoly_injective (algebraMap K L).injective
  constructor
  · intro hu
    apply hD.not_isUnit
    apply degreeZeroUnit hD.ne_zero
    · rw [← natDegree_map_eq_of_injective hi]
      exact natDegree_eq_zero_of_isUnit hu
    · rw [← natDegree_map_eq_of_injective hi, ← swap_mapHom]
      exact natDegree_eq_zero_of_isUnit (hu.map swap)
  intro A B hAB
  obtain ⟨J, hJ⟩ := liftCoefficients (K := K) A
  obtain ⟨M, hM⟩ := liftCoefficients (K := K) B
  let R := Algebra.adjoin K ((↑(J ∪ M) : Set L))
  let ψ := R.val.toRingHom
  have hψ : Function.Injective ψ := Subtype.val_injective
  obtain ⟨P, hP⟩ := hJ R fun x hx =>
    Algebra.subset_adjoin (Finset.mem_union.mpr (Or.inl hx))
  obtain ⟨Q, hQ⟩ := hM R fun x hx =>
    Algebra.subset_adjoin (Finset.mem_union.mpr (Or.inr hx))
  have he : D.map (mapRingHom (algebraMap K R)) = P * Q := by
    apply mapPoly_injective (mapPoly_injective hψ)
    change (D.map (mapRingHom (algebraMap K R))).map (mapRingHom ψ) =
      (P * Q).map (mapRingHom ψ)
    have hψc : ψ.comp (algebraMap K R) = algebraMap K L := by
      ext t
      exact R.val.commutes t
    rw [Polynomial.map_mul, map_map, mapRingHom_comp, hψc, hP, hQ]
    exact hAB
  obtain ⟨φ⟩ := specialize (K := K) R
  have hc : φ.toRingHom.comp (algebraMap K R) = RingHom.id K := by
    ext t
    exact φ.commutes t
  have hspec := congrArg (Polynomial.map (mapRingHom φ.toRingHom)) he
  rw [Polynomial.map_mul, map_map, mapRingHom_comp, hc, mapRingHom_id, Polynomial.map_id] at hspec
  rcases hD.isUnit_or_isUnit hspec with hu | hu
  · left
    rw [← hP]
    exact unitLeft hc hD.ne_zero he hu hψ
  · right
    rw [← hQ]
    exact unitLeft hc hD.ne_zero (he.trans (mul_comm P Q)) hu hψ

end Specialization

lemma liftEval {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (P : K[X][Y]) (x y : K) :
    (P.map (mapRingHom φ)).evalEval (φ x) (φ y) = φ (P.evalEval x y) := by
  change ((P.map (mapRingHom φ)).eval (C (φ y))).eval (φ x) = φ ((P.eval (C y)).eval x)
  rw [← show mapRingHom φ (C y) = C (φ y) from map_C φ, eval_map_apply]
  exact eval_map_apply φ x

end PaleyClass

end

noncomputable section

namespace PaleyClass

open Polynomial Polynomial.Bivariate

section Descent

variable {S Q R : Type*} [CommRing S] [CommRing Q] [IsDomain Q] [CommRing R]
  [DecompositionMonoid R]
  (π : S →+* Q) (ρ : S →+* R) (D T W J : S)
  (hπ : ∀ Z, π Z = 0 ↔ D ∣ Z) (hρ : ∀ Z, ρ Z = 0 ↔ T ∣ Z)

omit [IsDomain Q] [DecompositionMonoid R] in
include hπ hρ in
private theorem transferFactor (hs : Function.Surjective ρ) {A : S}
    (ha : ρ D ∣ ρ A) : ∃ A₁, π A = π T * π A₁ := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨C, rfl⟩ := hs c
  have h : T ∣ A - D * C := (hρ _).mp (by rw [map_sub, map_mul, hc, sub_self])
  obtain ⟨A₁, hA₁⟩ := h
  have hD : π D = 0 := (hπ _).mpr dvd_rfl
  refine ⟨A₁, ?_⟩
  have hh := congrArg π hA₁
  simpa only [map_sub, map_mul, hD, zero_mul, sub_zero] using hh

include hπ hρ in
private theorem forcePowers (hs : Function.Surjective ρ)
    (ht : π T ≠ 0) (hd : Squarefree (ρ D)) (hj : IsCoprime (ρ D) (ρ J))
    (A B : S) (h : π T * π W * π B ^ 2 = π J * π A ^ 2) (k : ℕ) :
    π T ^ k ∣ π W ^ k * π A := by
  induction k generalizing A B with
  | zero => simp
  | succ k ih =>
    have hreduce (Z : S) (hz : π Z = 0) : ρ D ∣ ρ Z :=
      map_dvd ρ ((hπ _).mp hz)
    have hT : ρ T = 0 := (hρ _).mpr dvd_rfl
    have ha : ρ D ∣ ρ A := by
      have hv := hreduce (T * W * B ^ 2 - J * A ^ 2) (by
        rw [map_sub, map_mul, map_mul, map_pow, map_mul, map_pow, h, sub_self])
      simp only [map_sub, map_mul, map_pow, hT, zero_mul, zero_sub, dvd_neg] at hv
      exact (hd.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp (hj.dvd_of_dvd_mul_left hv)
    obtain ⟨A₁, hA⟩ := transferFactor π ρ D T hπ hρ hs ha
    have hb : π W * π B ^ 2 = π T * π J * π A₁ ^ 2 := by
      apply mul_left_cancel₀ ht
      calc
        _ = π T * π W * π B ^ 2 := by ring
        _ = _ := by rw [h, hA]; ring
    have hw : ρ D ∣ ρ (W * B) := by
      have hv := hreduce (W * B ^ 2 - T * J * A₁ ^ 2) (by
        simp only [map_sub, map_mul, map_pow, hb, sub_self])
      simp only [map_sub, map_mul, map_pow, hT, zero_mul, sub_zero] at hv
      apply (hd.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp
      rw [map_mul, mul_pow, pow_two (ρ W), mul_assoc]
      exact dvd_mul_of_dvd_right hv _
    obtain ⟨B₁, hB⟩ := transferFactor π ρ D T hπ hρ hs hw
    rw [map_mul] at hB
    have hnext : π T * π W * π B₁ ^ 2 = π J * π (W * A₁) ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ht)
      calc
        _ = π T * π W * (π T * π B₁) ^ 2 := by ring
        _ = π T * π W ^ 2 * (π W * π B ^ 2) := by rw [← hB]; ring
        _ = _ := by rw [hb, map_mul]; ring
    obtain ⟨z, hz⟩ := ih (W * A₁) B₁ hnext
    refine ⟨z, ?_⟩
    calc
      _ = π T * (π W ^ k * π (W * A₁)) := by rw [hA, map_mul, pow_succ]; ring
      _ = _ := by rw [hz, pow_succ]; ring

include hπ hρ in
private theorem descend (hsurj : Function.Surjective π) (hs : Function.Surjective ρ)
    (ht : π T ≠ 0) (hd : Squarefree (ρ D)) (hj : IsCoprime (ρ D) (ρ J))
    (A B : S) (h : π T * π W * π B ^ 2 = π J * π A ^ 2)
    (V : S) (hv : IsUnit (ρ V)) (m : ℕ) (hm : π A ∣ π T ^ m * π V) :
    ρ D ∣ ρ W := by
  obtain ⟨c, hc⟩ := forcePowers π ρ D T W J hπ hρ hs ht hd hj A B h (m+1)
  obtain ⟨b, hb⟩ := hm
  have hmul : π W ^ (m+1) * π V = π T * (c * b) := by
    apply mul_left_cancel₀ (pow_ne_zero m ht)
    calc
      _ = π W ^ (m+1) * (π T ^ m * π V) := by ring
      _ = π W ^ (m+1) * π A * b := by rw [hb, mul_assoc]
      _ = _ := by rw [hc, pow_succ]; ring
  obtain ⟨z, hz⟩ := hsurj (c * b)
  have hdiv : D ∣ W ^ (m+1) * V - T * z := (hπ _).mp (by
    rw [map_sub, map_mul, map_pow, map_mul, hz, hmul, sub_self])
  have hv' := map_dvd ρ hdiv
  rw [map_sub, map_mul, map_pow, map_mul, (hρ T).mpr dvd_rfl, zero_mul, sub_zero] at hv'
  apply (hd.dvd_pow_iff_dvd (Nat.succ_ne_zero m)).mp
  obtain ⟨u,hu⟩ := isUnit_iff_dvd_one.mp hv
  have hh := dvd_mul_of_dvd_left hv' u
  rwa [mul_assoc, ← hu, mul_one] at hh

end Descent

section Fibers
variable {k : Type*} [Field k]

private def cut (r : k) : k[X][Y] →+* k[X] := mapRingHom (evalRingHom r)

private lemma cut_C (r : k) (A : k[X]) : cut r (C A) = C (A.eval r) :=
  map_C (evalRingHom r)

private lemma cut_Y (r : k) : cut r Y = X := map_X (evalRingHom r)

private lemma cut_surjective (r : k) : Function.Surjective (cut r) := by
  intro P
  refine ⟨P.map C, ?_⟩
  change (P.map C).map (evalRingHom r) = P
  have he : (evalRingHom r).comp C = RingHom.id k := by ext x; simp
  rw [map_map, he, Polynomial.map_id]

private lemma cut_kernel (r : k) (A : k[X][Y]) :
    cut r A = 0 ↔ C (X - C r) ∣ A := by
  rw [C_dvd_iff_dvd_coeff]
  change A.map (evalRingHom r) = 0 ↔ _
  simp only [dvd_iff_isRoot, IsRoot.def]
  constructor
  · intro h i
    simpa only [coeff_map, coeff_zero, coe_evalRingHom] using congrArg (·.coeff i) h
  · intro h
    ext i
    rw [coeff_map, coeff_zero, coe_evalRingHom, h]

lemma res_ne {D A : k[X][Y]} (hD : Irreducible D) (hd : D.natDegree ≠ 0)
    (hA : ¬ D ∣ A) : resultant D A ≠ 0 := by
  let φ := algebraMap k[X] (FractionRing k[X])
  have hi := IsFractionRing.injective k[X] (FractionRing k[X])
  intro hz
  have hzero : resultant (D.map φ) (A.map φ) = 0 := by
    rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi,
      resultant_map_map, hz, map_zero]
  have hp := hD.isPrimitive hd
  have hirr : Irreducible (D.map φ) := hp.irreducible_iff_irreducible_map_fraction_map.mp hD
  apply (resultant_eq_zero_iff.mp hzero).2
  apply hirr.coprime_iff_not_dvd.mpr
  intro hdv
  exact hA (hp.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing k[X]) hdv)

private lemma pureCut {D A B J : k[X][Y]} (r s : k)
    (hD : Irreducible D) (hd : D.natDegree ≠ 0)
    (hf : Squarefree (cut r D)) (hj : IsCoprime (cut r D) (cut r J))
    (hA : ¬ D ∣ A)
    (h : D ∣ C (X - C r) * (Y - CC s) * B ^ 2 - J * A ^ 2) :
    cut r D ∣ X - C s := by
  let I := Ideal.span ({D} : Set k[X][Y])
  let _ : I.IsPrime := (Ideal.span_singleton_prime hD.ne_zero).mpr hD.prime
  suffices hq : ∀ (Q : Type _) [CommRing Q] [IsDomain Q] (π : k[X][Y] →+* Q),
      Function.Surjective π → (∀ Z, π Z = 0 ↔ D ∣ Z) → cut r D ∣ X - C s by
    apply hq (k[X][Y] ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    intro Z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  intro Q _ _ π hs hπ
  have ht : π (C (X - C r)) ≠ 0 := by
    intro hz
    have ht' := (hπ _).mp hz
    have hn : (C (X - C r) : k[X][Y]) ≠ 0 :=
      (map_ne_zero_iff _ C_injective).mpr (X_sub_C_ne_zero r)
    have hh := natDegree_le_of_dvd ht' hn
    rw [natDegree_C] at hh
    exact hd (Nat.eq_zero_of_le_zero hh)
  have he := (hπ _).mpr h
  rw [map_sub, map_mul, map_mul, map_pow, map_mul, map_pow, sub_eq_zero] at he
  obtain ⟨U, V, _, _, hres⟩ :=
    exists_mul_add_mul_eq_C_resultant D A le_rfl le_rfl (Or.inl hd)
  obtain ⟨G, hg, hg'⟩ :=
    (resultant D A).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (res_ne hD hd hA) r
  have hn : IsUnit (cut r (C G)) := by
    rw [cut_C, isUnit_C, isUnit_iff_ne_zero]
    exact mt dvd_iff_isRoot.mpr hg'
  have hm : π A ∣ π (C (X - C r)) ^ (resultant D A).rootMultiplicity r * π (C G) := by
    refine ⟨π V, ?_⟩
    have hh := congrArg π hres
    rw [hg, map_mul, map_pow, map_add, map_mul, (hπ D).mpr dvd_rfl, zero_mul, zero_add,
      map_mul, map_mul, map_pow] at hh
    exact hh.symm
  have hc := descend π (cut r) D (C (X - C r)) (Y - CC s) J hπ (cut_kernel r)
    hs (cut_surjective r) ht hf hj A B he (C G) hn _ hm
  rw [map_sub, cut_Y, show CC s = (C (C s) : k[X][Y]) from rfl, cut_C, eval_C] at hc
  exact hc

end Fibers

end PaleyClass

end

noncomputable section

namespace PaleyClass

open Polynomial Polynomial.Bivariate


section Classification

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {p f e : ℕ} {F D : K[X][Y]}

/-- The first coordinate of a generic point cannot annihilate a nonzero
univariate polynomial. -/
lemma transcendence (hFy : 0 < F.natDegree) (r s : L)
    (hker : ∀ P : K[X][Y],
      (P.map (mapRingHom (algebraMap K L))).evalEval r s = 0 ↔ F ∣ P) :
    Function.Injective ((evalRingHom r).comp (mapRingHom (algebraMap K L))) := by
  let φ := (evalRingHom r).comp (mapRingHom (algebraMap K L))
  have hz (P : K[X]) (h : φ P = 0) : P = 0 := by
    have hd : F ∣ C P := (hker _).mp (by rw [map_C, evalEval_C]; exact h)
    by_contra hn
    have hh := natDegree_le_of_dvd hd ((map_ne_zero_iff _ C_injective).mpr hn)
    rw [natDegree_C] at hh
    exact hFy.not_ge hh
  intro P Q h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, sub_eq_zero]
  exact h

omit [Algebra K L] in
private lemma genericSquarefree [CharP K p] (hD : Irreducible D)
    (he : 0 < D.natDegree) (hep : D.natDegree < p)
    {φ : K[X] →+* L} (hi : Function.Injective φ) : Squarefree (D.map φ) := by
  let Fr := FractionRing K[X]
  let ι := algebraMap K[X] Fr
  have hι := IsFractionRing.injective K[X] Fr
  have hp := hD.isPrimitive he.ne'
  have hirr : Irreducible (D.map ι) := hp.irreducible_iff_irreducible_map_fraction_map.mp hD
  have hn : (D.natDegree : K[X]) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K[X] p _).mp (Nat.not_dvd_of_pos_of_lt he hep)
  have hderiv : derivative D ≠ 0 := by
    intro h
    have hh := congrArg (fun P : K[X][Y] => P.coeff (D.natDegree - 1)) h
    simp only [coeff_derivative, coeff_zero, ← Nat.cast_succ, Nat.sub_add_cancel he] at hh
    rw [show (D.natDegree - 1).succ = D.natDegree from Nat.sub_add_cancel he] at hh
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hD.ne_zero) hn) hh
  have hsep : (D.map ι).Separable := by
    rw [separable_iff_derivative_ne_zero hirr, derivative_map]
    exact (map_ne_zero_iff _ (mapPoly_injective hι)).mpr hderiv
  let ψ : Fr →+* L := IsFractionRing.lift hi
  have heq : ψ.comp ι = φ := RingHom.ext fun t => IsFractionRing.lift_algebraMap hi t
  have hh := (hsep.map (f := ψ)).squarefree
  rw [map_map, heq] at hh
  exact hh

private lemma avoidGraph (hD : D ≠ 0) (hep : (swap D).natDegree < p) :
    D.eval (X ^ p) ≠ 0 := by
  intro hz
  have hv : Y - C (X ^ p) ∣ D := dvd_iff_isRoot.mpr hz
  have hh := natDegree_le_of_dvd (map_dvd swap hv) (by simpa using hD)
  rw [map_sub, swap_Y, swap_C, Polynomial.map_pow, Polynomial.map_X,
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow] at hh
  · exact hep.not_ge hh
  · rw [natDegree_C, natDegree_X_pow]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hep

private lemma avoidInverseGraph (hF : Irreducible F) (hfp : F.natDegree < p)
    (r s : L) (hker : ∀ P : K[X][Y],
      (P.map (mapRingHom (algebraMap K L))).evalEval r s = 0 ↔ F ∣ P) :
    s ^ p ≠ r := by
  intro hz
  have hv : F ∣ C X - Y ^ p := (hker _).mp (by
    rw [Polynomial.map_sub, map_C, Polynomial.map_pow, Polynomial.map_X, evalEval_sub,
      evalEval_C, evalEval_pow, evalEval_X]
    change (X.map (algebraMap K L)).eval r - s ^ p = 0
    rw [map_X, eval_X, hz, sub_self])
  have hs := map_dvd swap hv
  rw [map_sub, map_pow, swap_X, swap_Y, ← map_pow] at hs
  have hu := (Irreducible.map swap hF).dvd_symm (irreducible_X_sub_C (X ^ p)) hs
  have hh := natDegree_le_of_dvd (map_dvd swap hu) (by simpa using hF.ne_zero)
  rw [swap_swap_apply, map_sub, swap_Y, swap_C, Polynomial.map_pow, Polynomial.map_X,
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow] at hh
  · exact hfp.not_ge hh
  · rw [natDegree_C, natDegree_X_pow]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hfp

private lemma avoidNumerator (hD : D ≠ 0) (hep : (swap D).natDegree < p)
    (r s : L) (hs : s ^ p ≠ r)
    (hi : Function.Injective ((evalRingHom r).comp (mapRingHom (algebraMap K L)))) :
    IsCoprime (cut r (D.map (mapRingHom (algebraMap K L))))
      (cut r ((CC (r ^ p) - Y) * (CC (s ^ p) - C X))) := by
  let φ := (evalRingHom r).comp (mapRingHom (algebraMap K L))
  have hr : φ X = r := by
    change (X.map (algebraMap K L)).eval r = r
    rw [map_X, eval_X]
  have hv : cut r (D.map (mapRingHom (algebraMap K L))) = D.map φ := map_map _ _ _
  rw [hv, map_mul, map_sub, map_sub, cut_Y,
    show CC (r ^ p) = (C (C (r ^ p)) : L[X][Y]) from rfl,
    show CC (s ^ p) = (C (C (s ^ p)) : L[X][Y]) from rfl,
    cut_C, cut_C, cut_C, eval_C, eval_C, eval_X]
  apply IsCoprime.mul_right
  · rw [← neg_sub]
    apply IsCoprime.neg_right
    apply IsCoprime.symm
    apply (irreducible_X_sub_C (r ^ p)).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot, IsRoot.def, ← hr, ← map_pow, eval_map_apply]
    exact (map_ne_zero_iff _ hi).mpr (avoidGraph hD hep)
  · have hu : IsUnit (C (s ^ p) - C r : L[X]) := by
      rw [← map_sub, isUnit_C, isUnit_iff_ne_zero]
      exact sub_ne_zero.mpr hs
    obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hu
    exact ⟨0, u, by rw [zero_mul, zero_add, mul_comm]; exact hu.symm⟩

private lemma cut_eval (r s : L) (P : L[X][Y]) :
    (cut r P).eval s = P.evalEval r s := by
  change (P.map (evalRingHom r)).eval s = eval r (P.eval (C s))
  rw [eval_map]
  simpa only [coe_evalRingHom, eval_C] using eval₂_at_apply (p := P) (evalRingHom r) (C s)

/-- A square identity from the moving determinant forces the two curves
to be the same curve of bidegree (1, 1). -/
theorem classifyQ {q : ℕ} [CharP K p]
    (hF : Irreducible F) (hD : Irreducible D)
    (hDL : Irreducible (D.map (mapRingHom (algebraMap K L))))
    (_hFx : (swap F).natDegree = f) (hFy : F.natDegree = f)
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (hf : 0 < f) (he : 0 < e) (hfq : f < q) (heq : e < q) (hep : e < p)
    (r s : L)
    (hker : ∀ P : K[X][Y],
      (P.map (mapRingHom (algebraMap K L))).evalEval r s = 0 ↔ F ∣ P)
    {A B : L[X][Y]}
    (hA : ¬ D.map (mapRingHom (algebraMap K L)) ∣ A)
    (hcongr : D.map (mapRingHom (algebraMap K L)) ∣
       (CC r - C X) * (CC s - Y) * B ^ 2 -
       (CC (r ^ q) - Y) * (CC (s ^ q) - C X) * A ^ 2) :
    Associated F D ∧ f = 1 ∧ e = 1 := by
  let φ := (evalRingHom r).comp (mapRingHom (algebraMap K L))
  let E := D.map (mapRingHom (algebraMap K L))
  have hi : Function.Injective φ := transcendence (hFy.symm ▸ hf) r s hker
  have hcut : cut r E = D.map φ := map_map _ _ _
  have hd : E.natDegree = e :=
    (natDegree_map_eq_of_injective (mapPoly_injective (algebraMap K L).injective) D).trans hDy
  have hcd : (cut r E).natDegree = e := by
    rw [hcut, natDegree_map_eq_of_injective hi, hDy]
  have hsq : Squarefree (cut r E) := by
    rw [hcut]
    exact genericSquarefree hD (hDy.symm ▸ he) (hDy.symm ▸ hep) hi
  have hs := avoidInverseGraph hF (hFy.symm ▸ hfq) r s hker
  have hj := avoidNumerator hD.ne_zero (hDx.symm ▸ heq) r s hs hi
  have hab : (CC r - C X) * (CC s - Y) = C (X - C r) * (Y - CC s) := by
    rw [map_sub, show CC r = (C (C r) : L[X][Y]) from rfl]
    ring
  rw [hab] at hcongr
  have hv : cut r E ∣ X - C s :=
    pureCut r s hDL (hd.symm ▸ he.ne') hsq hj hA hcongr
  have he1 : e = 1 := by
    have hh := natDegree_le_of_dvd hv (X_sub_C_ne_zero _)
    rw [hcd, natDegree_X_sub_C] at hh
    exact Nat.le_antisymm hh he
  have hnu : ¬ IsUnit (cut r E) := fun hu =>
    he.ne' (hcd.symm.trans (natDegree_eq_zero_of_isUnit hu))
  have hv' := ((irreducible_X_sub_C _).dvd_iff.mp hv).resolve_left hnu
  have hc : F ∣ D := (hker _).mp (by
    change E.evalEval r s = 0
    rw [← cut_eval]
    exact (dvd_iff_isRoot.mp hv'.dvd))
  have hf1 : f = 1 := by
    have hh := natDegree_le_of_dvd hc hD.ne_zero
    rw [hFy, hDy, he1] at hh
    exact Nat.le_antisymm hh hf
  exact ⟨hF.associated_of_dvd hD hc, hf1, he1⟩

end Classification

end PaleyClass

end

noncomputable section

namespace PaleyClass

open Polynomial Polynomial.Bivariate

/-- Under the two counting inequalities, the moving determinant forces
both irreducible components to coincide and have bidegree (1, 1). -/
theorem rigid {K ι κ : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] [Fintype κ] {p h k j f e : ℕ} [CharP K p] [Fact p.Prime]
    {F D : K[X][Y]} (hF : Irreducible F) (hD : Irreducible D)
    (hFx : (swap F).natDegree = f) (hFy : F.natDegree = f)
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (hf : 0 < f) (he : 0 < e) (hfp : f < p) (hep : e < p)
    {x y : ι → K} {u v : κ → K} (hx : Function.Injective x)
    (hu : Function.Injective u)
    (hC : ∀ i, F.evalEval (x i) (y i) = 0)
    (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hp : 2 * h + 1 = p) (huv : ∀ a, u a ^ p = v a)
    (hvu : ∀ a, v a ^ p = u a)
    (hsq : ∀ i a, ((x i - u a) * (y i - v a)) = 0 ∨
                     ((x i - u a) * (y i - v a)) ^ h = 1)
    (hjk : j + e ≤ k) (hJ : 0 < j)
    (hcount : 2 * e * (2 * k + 1) < Fintype.card κ)
    (hdense : 2 * f * h * (e * (2 * k + 2 - e)) <
        (Fintype.card ι - 2 * f ^ 2) * (j * (e * (2 * (k - j) + 2 - e)))) :
    Associated F D ∧ f = 1 ∧ e = 1 := by
  apply atGeneric hF
  intro L _ _ r s hker
  let φ := algebraMap K L
  have hi : Function.Injective φ := φ.injective
  let _ : CharP L p := (φ.charP_iff hi p).mp inferInstance
  let _ : Infinite L :=
    Infinite.of_injective _ (transcendence (hFy.symm ▸ hf) r s hker)
  have hFL := liftIrreducible (L := L) hF
  have hDL := liftIrreducible (L := L) hD
  have hdeg (P : K[X][Y]) : (P.map (mapRingHom φ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (mapPoly_injective hi) P
  have hswap (P : K[X][Y]) : (swap (P.map (mapRingHom φ))).natDegree = (swap P).natDegree :=
    by rw [swap_mapHom, hdeg]
  have hsqL (i : ι) (a : κ) : (φ (x i) - φ (u a)) * (φ (y i) - φ (v a)) = 0 ∨
      ((φ (x i) - φ (u a)) * (φ (y i) - φ (v a))) ^ h = 1 := by
    rcases hsq i a with hz | hz
    · left
      simpa only [map_mul, map_sub, map_zero] using congrArg φ hz
    · right
      simpa only [map_pow, map_mul, map_sub, map_one] using congrArg φ hz
  obtain ⟨A, B, hA, hh⟩ := PaleyCurve.moving (x := φ ∘ x) (y := φ ∘ y)
    (u := φ ∘ u) (v := φ ∘ v) hFL hDL ((hswap F).trans hFx) ((hdeg F).trans hFy)
    ((hswap D).trans hDx) ((hdeg D).trans hDy) hf he hfp (hi.comp hx) (hi.comp hu)
    (fun i => (liftEval φ F (x i) (y i)).trans (by rw [hC i, map_zero]))
    (fun a => (liftEval φ D (u a) (v a)).trans (by rw [hI a, map_zero])) hp
    (fun a => (map_pow φ (u a) p).symm.trans (congrArg φ (huv a)))
    (fun a => (map_pow φ (v a) p).symm.trans (congrArg φ (hvu a)))
    hsqL hjk hJ hcount hdense r s ((hker F).mpr dvd_rfl)
  exact classifyQ hF hD hDL hFx hFy hDx hDy hf he hfp hep hep r s hker hA hh

end PaleyClass

end
