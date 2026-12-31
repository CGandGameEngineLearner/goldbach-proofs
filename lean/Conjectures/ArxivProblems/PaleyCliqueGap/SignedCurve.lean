import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Norm

/-!
# Rectangular polynomial spaces on a balanced component
-/

noncomputable section

namespace PaleyCurve.Signed

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

section Rectangles

variable (K) in
/-- Polynomial box with bidegree bounded by (k+d, k). -/
def box (d k : ℕ) : Submodule K K[X][Y] :=
  { add_mem' := by
      intro a b ha hb
      refine ⟨?_, (natDegree_add_le _ _).trans (max_le ha.2 hb.2)⟩
      rw [xdeg, map_add]
      exact (natDegree_add_le _ _).trans (max_le ha.1 hb.1)
    carrier := {P | xdeg P ≤ k+d ∧ P.natDegree ≤ k}
    zero_mem' := by simp [xdeg]
    smul_mem' := by
      intro r a ha
      refine ⟨?_, (natDegree_smul_le _ _).trans ha.2⟩
      rw [xdeg, map_smul]
      exact (natDegree_smul_le _ _).trans ha.1 }

lemma mem_box {d k : ℕ} {P : K[X][Y]} : P ∈ box K d k ↔ xdeg P ≤ k+d ∧ P.natDegree ≤ k :=
  Iff.rfl

lemma mul_mem_box {d d' k j : ℕ} {P Q : K[X][Y]}
    (hP : P ∈ box K d k) (hQ : Q ∈ box K d' j) : P * Q ∈ box K (d+d') (k+j) := by
  rw [mem_box] at *
  refine ⟨?_, natDegree_mul_le.trans (Nat.add_le_add hP.2 hQ.2)⟩
  rw [xdeg, map_mul]
  exact natDegree_mul_le.trans ((Nat.add_le_add hP.1 hQ.1).trans (by omega))

lemma pow_mem_box {d k : ℕ} {P : K[X][Y]} (hP : P ∈ box K d k) (n : ℕ) :
    P ^ n ∈ box K (n * d) (n * k) := by
  rw [mem_box] at *
  refine ⟨?_, natDegree_pow_le.trans (Nat.mul_le_mul_left n hP.2)⟩
  rw [xdeg, map_pow]
  rw [← Nat.mul_add]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left n hP.1)

def getCoeffs (d k : ℕ) : box K d k →ₗ[K] Fin (k+1) → Fin (k+d+1) → K where
  toFun P i j := ((P : K[X][Y]).coeff i).coeff j
  map_add' := by intro a b; ext; simp
  map_smul' := by intro a b; ext; simp

lemma getCoeffs_injective (d k : ℕ) : Function.Injective (getCoeffs (K := K) d k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P hP
  have hd := mem_box.mp P.property
  apply Subtype.ext
  change (P : K[X][Y]) = 0
  ext i j
  rw [coeff_zero, coeff_zero]
  by_cases hi : i < k + 1
  · by_cases hj : j < k + d + 1
    · exact congrFun (congrFun hP ⟨i,hi⟩) ⟨j,hj⟩
    · exact coeff_eq_zero_of_natDegree_lt ((coeff_bound P.val i).trans_lt (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (show P.val.natDegree < i by omega), coeff_zero]

lemma getCoeffs_surjective (d k : ℕ) : Function.Surjective (getCoeffs (K := K) d k) := by
  intro v
  let P := ∑ a : Fin (k+1), ∑ b : Fin (k+d+1), monomial a (monomial b (v a b))
  have hp : P ∈ box K d k := by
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

instance finiteBox (d k : ℕ) : FiniteDimensional K (box K d k) :=
  FiniteDimensional.of_injective _ (getCoeffs_injective _ _)

lemma finrank_box (d k : ℕ) :
    Module.finrank K (box K d k) = (k+d+1)*(k+1) := by
  rw [(LinearEquiv.ofBijective _ ⟨getCoeffs_injective (K := K) d k,
    getCoeffs_surjective d k⟩).finrank_eq, Module.finrank_pi_fintype]
  simp [mul_comm]

end Rectangles

section Image

variable {κ : Type*} {u v : κ → K} {D : K[X][Y]} {e d k : ℕ}

/-- Evaluation on the index marks. -/
def boxEval (u v : κ → K) (d k : ℕ) : box K d k →ₗ[K] κ → K where
  toFun P i := P.val.evalEval (u i) (v i)
  map_add' := by intro P Q; ext i; simp [evalEval_add]
  map_smul' := by intro r P; ext i; simp

abbrev W (u v : κ → K) (d k : ℕ) := LinearMap.range (boxEval u v d k)

lemma vanishing [Fintype κ] (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hcount : e * (2*k+d) < Fintype.card κ)
    {P : K[X][Y]} (hP : P ∈ box K d k) (hvan : ∀ a, P.evalEval (u a) (v a) = 0) :
    D ∣ P := by
  refine divides_of_many hD (by omega) (s := univ) hu.injOn
    (fun i _ => hI i) (fun i _ => hvan i) ?_
  rw [hDx, hDy, card_univ]
  apply lt_of_le_of_lt _ hcount
  rw [mem_box] at hP
  nlinarith [Nat.mul_le_mul_left e hP.1, Nat.mul_le_mul_right e hP.2]

private def mulKer (hDx : xdeg D = e) (hDy : D.natDegree = e) (hek : e ≤ k)
    (hI : ∀ a, D.evalEval (u a) (v a) = 0) :
    box K d (k-e) →ₗ[K] LinearMap.ker (boxEval u v d k) where
  toFun P := ⟨⟨D * P.val, by
    have h := mul_mem_box (d := 0) (k := e) (mem_box.mpr ⟨hDx.le, hDy.le⟩) P.property
    rwa [Nat.add_sub_of_le hek, zero_add] at h⟩, by
      rw [LinearMap.mem_ker]
      ext i
      change (D * P.val).evalEval (u i) (v i) = 0
      rw [evalEval_mul, hI, zero_mul]⟩
  map_add' := by intro P Q; apply Subtype.ext; apply Subtype.ext; exact mul_add _ _ _
  map_smul' := by intro r P; apply Subtype.ext; apply Subtype.ext; exact mul_smul_comm _ _ _

def len (e d k : ℕ) : ℕ := (k+d+1)*(k+1) - (k+d+1-e)*(k+1-e)

private theorem dim_W_large [Fintype κ] (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hek : e ≤ k) (hcount : e * (2*k+d) < Fintype.card κ) :
    Module.finrank K (W u v d k) = len e d k := by
  have hbij : Function.Bijective (mulKer (d := d) hDx hDy hek hI) := by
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
      have hmem : Q ∈ box K d (k-e) := by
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
  have h₂ := LinearMap.finrank_range_add_finrank_ker (K := K) (V := box K d k)
    (V₂ := κ → K) (boxEval u v d k)
  rw [finrank_box] at h₁
  rw [← h₁, finrank_box] at h₂
  unfold W
  rw [len, ← h₂, show k+d+1-e = k-e+d+1 by omega, show k+1-e = k-e+1 by omega,
    Nat.add_sub_cancel]

/-- Dimension after evaluation, including boxes shorter than the curve degree. -/
theorem dim_W [Fintype κ] (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hcount : e * (2*k+d) < Fintype.card κ) :
    Module.finrank K (W u v d k) = len e d k := by
  by_cases hek : e ≤ k
  · exact dim_W_large hD hDx hDy he hu hI hek hcount
  have hi : Function.Injective (boxEval u v d k) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro P hP
    apply Subtype.ext
    change P.val = 0
    by_contra hz
    have hd := vanishing hD hDx hDy he hu hI hcount P.property (fun i => congrFun hP i)
    have hk := (natDegree_le_of_dvd hd hz).trans (mem_box.mp P.property).2
    exact hek (hDy.symm.le.trans hk)
  rw [W, LinearMap.finrank_range_of_inj hi, finrank_box, len,
    Nat.sub_eq_zero_of_le (show k+1 ≤ e by omega), mul_zero, Nat.sub_zero]

end Image
section Multipliers

variable {κ : Type*} {u v : κ → K} {D : K[X][Y]} {e d k j : ℕ}

lemma pairForm_mem (a b : K) : pairForm a b ∈ box K 0 1 :=
  PaleyCurve.pairForm_mem a b

lemma pairVal_mem (u v : κ → K) (a b : K) : pairVal u v a b ∈ W u v 0 1 := by
  refine ⟨⟨pairForm a b, pairForm_mem _ _⟩, ?_⟩
  exact funext fun i => pairForm_eval a b _ _

lemma mul_mem_W {z t : κ → K} (hz : z ∈ W u v 0 k) (ht : t ∈ W u v d j) :
    z * t ∈ W u v d (k+j) := by
  obtain ⟨P, rfl⟩ := hz
  obtain ⟨Q, rfl⟩ := ht
  refine ⟨⟨P.val * Q.val, by simpa using mul_mem_box P.property Q.property⟩, ?_⟩
  exact funext fun i => evalEval_mul _ _ _ _

lemma pow_mem_W {z : κ → K} (hz : z ∈ W u v 0 1) (j : ℕ) :
    z ^ j ∈ W u v 0 j := by
  obtain ⟨P,rfl⟩ := hz
  refine ⟨⟨P.val ^ j, by simpa using pow_mem_box P.property j⟩, ?_⟩
  exact funext fun i => evalEval_pow _ _ _ _

def firstMap (u v : κ → K) (a b : K) (d : ℕ) (hjk : j ≤ k) :
    W u v d (k-j) →ₗ[K] W u v d k where
  toFun z := ⟨pairVal u v a b ^ j * z.val, by
    have hz := mul_mem_W (pow_mem_W (pairVal_mem u v a b) j) z.property
    rwa [Nat.add_sub_of_le hjk] at hz⟩
  map_add' := by intro z t; apply Subtype.ext; exact mul_add _ _ _
  map_smul' := by intro r z; apply Subtype.ext; exact mul_smul_comm _ _ _

lemma firstMap_injective [Fintype κ] (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hcount : e * (2*k+d) < Fintype.card κ)
    (a b : K) (hjk : j ≤ k) :
    Function.Injective (firstMap u v a b d hjk) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨Q,hQ⟩ := z.property
  have hmem : pairForm a b ^ j * Q.val ∈ box K d k := by
    have h := mul_mem_box (pow_mem_box (pairForm_mem a b) j) Q.property
    rwa [mul_one, Nat.add_sub_of_le hjk, mul_zero, zero_add] at h
  have hd : D ∣ pairForm a b ^ j * Q.val := by
    refine vanishing hD hDx hDy he hu hI hcount hmem (fun i => ?_)
    rw [evalEval_mul, evalEval_pow, pairForm_eval]
    change (pairVal u v a b i)^j * (boxEval u v d (k-j) Q i) = 0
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

end PaleyCurve.Signed

end

noncomputable section

namespace PaleyCurve.Signed

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K]

section Adapted

variable {V I : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype I]

/-- A basis adapted to the successive order constraints. A maximal choice of
assigned orders suffices even without a nesting hypothesis. -/
theorem adapted (b₀ : Basis I K V) (S : ℕ → Submodule K V)
    (h₀ : ∀ v, v ∈ S 0) (d : ℕ) :
    ∃ (b : Basis I K V) (t : I → ℕ),
      (∀ i, t i ≤ d) ∧ (∀ i, b i ∈ S (t i)) ∧
      (∑ j ∈ range d, finrank K (S (j+1))) ≤ ∑ i, t i := by
  classical
  let good := fun t : I → Fin (d+1) => ∃ b : Basis I K V, ∀ i, b i ∈ S (t i).val
  let T := univ.filter good
  have hn : T.Nonempty :=
    ⟨fun _ => 0, mem_filter.mpr ⟨mem_univ _, b₀, fun i => h₀ (b₀ i)⟩⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image T (fun t => ∑ i, (t i).val) hn
  obtain ⟨b,hb⟩ := (mem_filter.mp ht).2
  refine ⟨b, fun i => (t i).val, fun i => Nat.le_of_lt_succ (t i).isLt, hb, ?_⟩
  have repr_zero (j : ℕ) (hj : j < d) (v : S (j+1)) (i : I)
      (hi : (t i).val ≤ j) : b.repr v i = 0 := by
    by_contra hne
    let t' := Function.update t i (⟨j+1, Nat.succ_lt_succ hj⟩ : Fin (d+1))
    have hl : LinearIndependent K (Function.update (⇑b) i v.val) :=
      b.linearIndependent.update i v.val
        ⟨1, one_mem _, b.repr v, mem_nonZeroDivisors_iff_ne_zero.mpr hne,
         by rw [one_smul, b.linearCombination_repr]⟩
    have ht' : t' ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,
        basisOfLinearIndependentOfCardEqFinrank' _ hl (finrank_eq_card_basis b).symm, ?_⟩
      intro a
      rw [coe_basisOfLinearIndependentOfCardEqFinrank']
      by_cases ha : a = i
      · subst a
        simp [t']
      · simpa [t', ha] using hb a
    refine (not_lt_of_ge (hmax t' ht')) (sum_lt_sum ?_ ⟨i, mem_univ _, ?_⟩)
    · intro a _
      by_cases ha : a = i
      · subst a
        simp [t']
        omega
      · simp [t', ha]
    · simpa [t'] using Nat.lt_succ_of_le hi
  calc
    (∑ j ∈ range d, finrank K (S (j+1))) ≤
        ∑ j ∈ range d, Fintype.card {i // j < (t i).val} := by
          refine sum_le_sum fun j hj => ?_
          let ρ : S (j+1) →ₗ[K] ({i // j < (t i).val} → K) :=
            LinearMap.pi fun i => (b.coord i.val).comp (S (j+1)).subtype
          have hi : Function.Injective ρ := by
            intro v w hvw
            apply Subtype.ext
            apply b.repr.injective
            ext i
            by_cases h : j < (t i).val
            · exact congrFun hvw ⟨i,h⟩
            · rw [repr_zero j (mem_range.mp hj) v i (le_of_not_gt h),
                  repr_zero j (mem_range.mp hj) w i (le_of_not_gt h)]
          simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi
    _ = ∑ i, (t i).val := by
      simp_rw [Fintype.card_subtype, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← card_filter]
      have he : ((range d).filter fun j => j < (t i).val) = range (t i).val := by
        ext j
        simp only [mem_filter, mem_range]
        omega
      rw [he, card_range]

end Adapted

section Determinant

variable {A V I : Type*} [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
  [Fintype I]

def biMatrix (B : A →ₗ[K] V →ₗ[K] K[X]) (a : Basis I K A) (b : Basis I K V) :
    Matrix I I K[X] := Matrix.of fun i j => B (a i) (b j)

private lemma biMatrix_right (B : A →ₗ[K] V →ₗ[K] K[X])
    (a : Basis I K A) (b c : Basis I K V) :
    biMatrix B a b * (b.toMatrix c).map C = biMatrix B a c := by
  ext i j : 1
  rw [Matrix.mul_apply]
  change (∑ l, B (a i) (b l) * C ((b.toMatrix c) l j)) = B (a i) (c j)
  conv_rhs => rw [← b.sum_repr (c j), map_sum]
  apply sum_congr rfl
  intro l _
  rw [map_smul, Basis.toMatrix_apply, smul_eq_C_mul, mul_comm]

private lemma biMatrix_left (B : A →ₗ[K] V →ₗ[K] K[X])
    (a c : Basis I K A) (b : Basis I K V) :
    ((a.toMatrix c).map C).transpose * biMatrix B a b = biMatrix B c b := by
  ext i j : 1
  rw [Matrix.mul_apply]
  change (∑ l, C ((a.toMatrix c) l i) * B (a l) (b j)) = B (c i) (b j)
  conv_rhs => rw [← a.sum_repr (c i), map_sum, LinearMap.sum_apply]
  apply sum_congr rfl
  intro l _
  rw [map_smul, Basis.toMatrix_apply, LinearMap.smul_apply, smul_eq_C_mul]

variable [DecidableEq I] [FiniteDimensional K A] [FiniteDimensional K V]

/-- A simultaneous bound from depth of columns and a bound on the dimension
of their principal parts. The two order estimates add because the entry
bound includes their sum. -/
theorem det_flags (B : A →ₗ[K] V →ₗ[K] K[X]) (a : Basis I K A) (b : Basis I K V)
    (R : ℕ → Submodule K A) (S : ℕ → Submodule K V)
    (hR : ∀ v, v ∈ R 0) (hS : ∀ v, v ∈ S 0) (m n : ℕ) (z : K[X])
    (hB : ∀ i ≤ m, ∀ j ≤ n, ∀ u ∈ R i, ∀ v ∈ S j, z^(i+j) ∣ B u v) :
    z^((∑ i ∈ range m, finrank K (R (i+1))) + ∑ j ∈ range n, finrank K (S (j+1))) ∣
      (biMatrix B a b).det := by
  obtain ⟨a', r, hr, ha, hra⟩ := adapted a R hR m
  obtain ⟨b', s, hs, hb, hsb⟩ := adapted b S hS n
  rw [← biMatrix_right B a b' b, ← biMatrix_left B a' a b', Matrix.det_mul, Matrix.det_mul]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  refine (pow_dvd_pow z (Nat.add_le_add hra hsb)).trans ?_
  rw [Matrix.det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have he : (∑ i, r i) + ∑ j, s j = ∑ i, (r (σ i)+s i) := by
    rw [sum_add_distrib, Equiv.sum_comp σ r]
  rw [he, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact hB _ (hr (σ i)) _ (hs i) _ (ha (σ i)) _ (hb i)

end Determinant

section PrincipalParts

open Classical

variable {κ : Type*} [Fintype κ] {V P : Submodule K (κ → K)}

/-- At most the dimension of principal parts is lost when prescribing
additional annihilation conditions. -/
theorem dual_rank (G : (κ → K) →ₗ[K] V) (hG : ∀ z ∈ V, G z = 0)
    (hVP : V ≤ P) :
    2 * finrank K V - finrank K P ≤ finrank K (P.map G).dualAnnihilator := by
  have hr := (G.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype] at hr
  have hker : finrank K V ≤ finrank K (LinearMap.ker (G.comp P.subtype)) := by
    let ρ : V →ₗ[K] LinearMap.ker (G.comp P.subtype) :=
      (Submodule.inclusion hVP).codRestrict _ (fun z => hG z z.property)
    refine LinearMap.finrank_le_finrank_of_injective (f := ρ) ?_
    intro z w h
    exact Subtype.ext (congrArg (fun x => x.val.val) h)
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq (P.map G)
  omega

def partsMap (w : κ → K) (r : ℕ) (P : Submodule K (κ → K)) :
    P × K →ₗ[K] κ → K where
  toFun z a := if w a = 0 then z.2 else z.1.val a / w a ^ r
  map_add' := by
    intro z y
    funext a
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    split <;> simp [add_div]
  map_smul' := by
    intro t z
    funext a
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      smul_eq_mul, RingHom.id_apply]
    split <;> simp [mul_div_assoc]

def parts (w : κ → K) (r : ℕ) (P : Submodule K (κ → K)) : Submodule K (κ → K) :=
  LinearMap.range (partsMap w r P)

theorem parts_rank (w : κ → K) (r : ℕ) (P : Submodule K (κ → K)) :
    finrank K (parts w r P) ≤ finrank K P + 1 := by
  refine (partsMap w r P).finrank_range_le.trans ?_
  rw [finrank_prod, finrank_self]

omit [Fintype κ] in
theorem parts_mem {w z : κ → K} {r : ℕ}
    (hw : ∀ a b, w a = 0 → w b = 0 → a = b)
    (t : κ → K) (ht : t ∈ P)
    (hz : ∀ a, w a ≠ 0 → w a ^ r * z a = t a) : z ∈ parts w r P := by
  have hc : ∃ c : K, ∀ a, w a = 0 → z a = c := by
    by_cases h : ∃ a, w a = 0
    · obtain ⟨b,hb⟩ := h
      exact ⟨z b, fun a ha => congrArg z (hw a b ha hb)⟩
    · exact ⟨0, fun a ha => (h ⟨a,ha⟩).elim⟩
  obtain ⟨c,hc⟩ := hc
  refine ⟨(⟨t, ht⟩, c), ?_⟩
  funext a
  change (if w a = 0 then c else t a / w a ^ r) = z a
  split
  · exact (hc a ‹_›).symm
  · apply (div_eq_iff (pow_ne_zero _ ‹w a ≠ 0›)).mpr
    rw [mul_comm]
    exact (hz a ‹_›).symm

end PrincipalParts

end PaleyCurve.Signed

end

/-!
# Intersections with arbitrary contact at singular marks

Shifting both inputs to the resultant in the second variable lets us
read contact directly from the first few rows in each determinant term.
-/

noncomputable section

namespace PaleyClass

open Polynomial Polynomial.Bivariate PaleyCurve Finset

variable {K : Type*} [Field K]

/-- Congruences at all slopes imply congruences coefficient by coefficient. -/
private lemma higherCoeffs [Infinite K] (a : K) (m : ℕ) (P : K[X][Y])
    (hp : ∀ t : K, (X - C a) ^ m ∣ P.eval (C t)) :
    ∀ i : ℕ, (X - C a) ^ m ∣ P.coeff i := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    have hzero : P.map (evalRingHom a) = 0 := by
      apply Polynomial.funext
      intro t
      have ht := dvd_trans (dvd_pow_self (X - C a) (Nat.succ_ne_zero m)) (hp t)
      rw [dvd_iff_isRoot, IsRoot.def] at ht
      rw [eval_zero, ← ht]
      have h := eval_map_apply (p := P) (evalRingHom a) (C t)
      simpa only [coe_evalRingHom, eval_C] using h
    have hd : C (X - C a) ∣ P := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      rw [dvd_iff_isRoot, IsRoot.def]
      simpa only [coeff_map, coeff_zero, coe_evalRingHom] using congrArg (·.coeff i) hzero
    obtain ⟨Q, rfl⟩ := hd
    have hq (t : K) : (X - C a) ^ m ∣ Q.eval (C t) := by
      have hh := hp t
      rwa [eval_mul, eval_C, pow_succ', mul_dvd_mul_iff_left (X_sub_C_ne_zero a)] at hh
    intro i
    rw [coeff_C_mul, pow_succ']
    exact mul_dvd_mul_left _ (ih Q hq i)

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R]
    (P : R[X]) (z : R) (i : ℕ) :
    (P.comp (C z * X)).coeff i = z ^ i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add => simp_all only [add_comp, coeff_add, mul_add]
  | monomial j b =>
    rw [monomial_comp, mul_pow, coeff_C_mul, ← map_pow, coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst i; simp [mul_comm]
    · simp [h]

private lemma allSlopes [Infinite K] (a b : K) {m : ℕ} (G : K[X][Y])
    (h : ∀ q : K[X], q.eval a = b → (X - C a) ^ m ∣ G.eval q) (i : ℕ) :
    (X - C a) ^ m ∣ (X - C a) ^ i * (G.taylor (C b)).coeff i := by
  rw [← coeff_comp_C_mul_X]
  apply higherCoeffs
  intro t
  rw [eval_comp, eval_mul, eval_X, eval_C, taylor_eval]
  apply h
  simp

section Sylvester

variable {R : Type*} [CommRing R] [IsDomain R]
  {d n m : ℕ} (F G : R[X]) (z : R)

omit [IsDomain R] in
private lemma beforeFirst (σ : Equiv.Perm (Fin (d + n))) (k : Fin (d + n))
    (hfirst : ∀ i, i < k → d ≤ (σ i).val)
    (hnz : ∀ i, sylvester F G d n i (σ i) ≠ 0)
    (hf : z ∣ F.coeff 0) (i : Fin (d+n)) (hi : i < k) :
    (σ i).val = d + i.val ∧ z ∣ sylvester F G d n i (σ i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hh := hfirst i hi
    let j : Fin n := ⟨(σ i).val - d, by omega⟩
    have he : σ i = Fin.natAdd d j := Fin.ext (by rw [Fin.val_natAdd]; exact
      (Nat.add_sub_of_le hh).symm)
    have hs : sylvester F G d n i (σ i) = F.coeff (i.val - j.val) ∧ j.val ≤ i.val := by
      have h := hnz i
      rw [he, sylvester, Matrix.of_apply, Fin.addCases_right] at h ⊢
      split
      · rename_i hm
        exact ⟨rfl, hm.1⟩
      · rename_i hm
        exact (h (ite_eq_right hm)).elim
    have heq : j.val = i.val := by
      by_contra ho
      let r : Fin (d+n) := ⟨j.val, by omega⟩
      have hr : r < i := Fin.lt_def.mpr (lt_of_le_of_ne hs.2 ho)
      have hv := (ih r hr (hr.trans hi)).1
      have ht : σ r = σ i := Fin.ext (by rw [hv, he, Fin.val_natAdd])
      exact hr.ne (σ.injective ht)
    refine ⟨by rw [he, Fin.val_natAdd, heq], ?_⟩
    rw [hs.1, heq, Nat.sub_self]
    exact hf

private lemma sylvesterContact (hd : 0 < d)
    (hf : z ∣ F.coeff 0) (hg : ∀ i, z ^ m ∣ z ^ i * G.coeff i) :
    z ^ m ∣ resultant F G d n := by
  rw [resultant, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  simp only [Matrix.transpose_apply]
  by_cases hz : ∏ i, sylvester F G d n i (σ i) = 0
  · rw [hz]; exact dvd_zero _
  have hnz (i) := Finset.prod_ne_zero_iff.mp hz i (mem_univ _)
  have hex : (univ.filter fun i => (σ i).val < d).Nonempty := by
    exact ⟨σ.symm ⟨0, by omega⟩, by simp [hd]⟩
  obtain ⟨k, hk, hmin⟩ := exists_min_image _ id hex
  have hfirst (i) (hi : i < k) : d ≤ (σ i).val :=
    le_of_not_gt fun hh => hi.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _, hh⟩))
  have hprod : z ^ (k : ℕ) ∣ ∏ i ∈ Iio k, sylvester F G d n i (σ i) := by
    have hh := prod_dvd_prod_of_dvd (s := Iio k) (fun _ => z)
      (fun i => sylvester F G d n i (σ i))
      (fun i hi => (beforeFirst F G z σ k hfirst hnz hf i (mem_Iio.mp hi)).2)
    rwa [prod_const, Fin.card_Iio] at hh
  apply dvd_trans _ (prod_dvd_prod_of_subset (insert k (Iio k)) univ
    (fun i => sylvester F G d n i (σ i)) (subset_univ _))
  rw [prod_insert (by simp), mul_comm]
  apply dvd_trans _ (mul_dvd_mul_right hprod _)
  let j : Fin d := ⟨(σ k).val, (mem_filter.mp hk).2⟩
  have he : σ k = Fin.castAdd n j := Fin.ext rfl
  rw [he, sylvester, Matrix.of_apply, Fin.addCases_left]
  split
  · apply dvd_trans (hg _)
    exact mul_dvd_mul_right (pow_dvd_pow z (Nat.sub_le _ _)) _
  · rw [mul_zero]
    exact dvd_zero _

end Sylvester

/-- All polynomial arcs at a mark suffice, with no smoothness assumption. -/
lemma resultant_contact [Infinite K] {m : ℕ} {F G : K[X][Y]} (hd : 0 < F.natDegree)
    {a b : K} (ha : F.evalEval a b = 0)
    (hb : ∀ q : K[X], q.eval a = b → (X - C a) ^ m ∣ G.eval q) :
    (X - C a) ^ m ∣ resultant F G := by
  rw [← resultant_taylor F G (C b)]
  apply sylvesterContact
  · rwa [natDegree_taylor]
  · rw [taylor_coeff_zero, dvd_iff_isRoot]
    exact ha
  · exact allSlopes a b G hb

/-- A bidegree intersection bound counting all marks, including singular ones. -/
theorem divides_many_contact {ι : Type*} [Infinite K] [Fintype ι] {m f : ℕ}
    {x y : ι → K} {F G : K[X][Y]}
    (hF : Irreducible F) (hFx : xdeg F = f) (hFy : F.natDegree = f)
    (hf : 0 < f) (hx : Function.Injective x)
    (ha : ∀ i, F.evalEval (x i) (y i) = 0)
    (hb : ∀ i, ∀ q : K[X], q.eval (x i) = y i → (X - C (x i))^m ∣ G.eval q)
    (hn : f * xdeg G + G.natDegree * f < Fintype.card ι * m) : F ∣ G := by
  have hd : 0 < F.natDegree := hFy.symm ▸ hf
  have hdiv : (∏ i, (X - C (x i)) ^ m) ∣ resultant F G := by
    apply Finset.prod_dvd_of_coprime (fun i _ j _ h => (pairwise_coprime_X_sub_C hx h).pow)
    intro i _
    exact resultant_contact hd (ha i) (hb i)
  by_contra h
  have hz := res_ne hF hd.ne' h
  have ht := (natDegree_le_of_dvd hdiv hz).trans (elimination_bound F G)
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (x i)).pow m)] at ht
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul, card_univ,
    hFx, hFy] at ht
  exact hn.not_ge ht

end PaleyClass

end

noncomputable section

namespace PaleyCurve.Signed

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K]

section Order

variable {κ : Type*} [Fintype κ] {u v : κ → K} {d k h j n i e : ℕ}

private lemma functional_sum (φ : (κ → K) →ₗ[K] K) (w : κ → K) :
    ∑ a, φ (Pi.basisFun K κ a) * w a = φ w := by
  conv_rhs => rw [← (Pi.basisFun K κ).sum_repr w, map_sum]
  apply sum_congr rfl
  intro a _
  rw [Pi.basisFun_repr, map_smul, smul_eq_mul, mul_comm]

private def arc (u v : κ → K) (q : K[X]) (a : κ) :=
  (X - C (u a)) * (q - C (v a))

omit [Fintype κ] in
private lemma arc_eval (u v : κ → K) (q : K[X]) (a : κ) (t : K) :
    (arc u v q a).eval t = pairVal u v t (q.eval t) a := by
  simp [arc, pairVal]


/-- A column of assigned depth j comes from a smaller polynomial box. -/
def cols (u v : κ → K) (d k : ℕ) (x y : K) (j : ℕ) : Submodule K (W u v d k) :=
  if hj : j ≤ k then LinearMap.range (firstMap u v x y d hj) else ⊥

/-- The rows of positive depth kill principal parts, while depth zero
only requires vanishing on the original polynomial space. -/
def rows (u v : κ → K) (d k : ℕ) (x y : K)
    (G : (κ → K) →ₗ[K] W u v d k) : ℕ → Submodule K (Dual K (W u v d k))
  | 0 => ⊤
  | r+1 => ((parts (pairVal u v x y) r (W u v d (k+r))).map G).dualAnnihilator

omit [Fintype κ] in
lemma cols_zero (u v : κ → K) (d k : ℕ) (x y : K) (z : W u v d k) :
    z ∈ cols u v d k x y 0 := by
  rw [cols, dite_eq_left (Nat.zero_le _)]
  refine ⟨z, Subtype.ext ?_⟩
  change pairVal u v x y ^ 0 * z.val = z.val
  rw [pow_zero, one_mul]

omit [Fintype κ] in
private lemma W_le_parts (x y : K)
    (hw : ∀ a b, pairVal u v x y a = 0 → pairVal u v x y b = 0 → a = b)
    (r : ℕ) : W u v d k ≤ parts (pairVal u v x y) r (W u v d (k+r)) := by
  intro z hz
  apply parts_mem hw (pairVal u v x y ^ r * z)
  · rw [Nat.add_comm]
    exact mul_mem_W (pow_mem_W (pairVal_mem u v x y) r) hz
  · exact fun _ _ => rfl

private lemma rows_rank {D : K[X][Y]} (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (x y : K)
    (hw : ∀ a b, pairVal u v x y a = 0 → pairVal u v x y b = 0 → a = b)
    (G : (κ → K) →ₗ[K] W u v d k) (hG : ∀ z ∈ W u v d k, G z = 0)
    (r : ℕ) (hcount : e * (2*(k+r)+d) < Fintype.card κ) :
    2 * len e d k - (len e d (k+r)+1) ≤
      finrank K (rows u v d k x y G (r+1)) := by
  have hk : e * (2*k+d) < Fintype.card κ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left e (by omega)) hcount
  rw [← dim_W hD hDx hDy he hu hI hk, ← dim_W hD hDx hDy he hu hI hcount, rows]
  exact (Nat.sub_le_sub_left (parts_rank _ _ _) _).trans (dual_rank G hG (W_le_parts x y hw r))

private lemma cols_rank {D : K[X][Y]} (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (x y : K) (hj : j ≤ k) (hcount : e * (2*k+d) < Fintype.card κ) :
    finrank K (cols u v d k x y j) = len e d (k-j) := by
  have hsmall : e * (2*(k-j)+d) < Fintype.card κ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left e (by omega)) hcount
  rw [cols, dite_eq_left hj, LinearMap.finrank_range_of_inj
      (firstMap_injective hD hDx hDy he hu hI hcount x y hj)]
  exact dim_W hD hDx hDy he hu hI hsmall

omit [Fintype κ] in
private lemma signed_reduce {ε : κ → K} {δ : K}
    (x y : K)
    (hz : ∀ a, pairVal u v x y a = 0 ∨ ε a * pairVal u v x y a ^ h = δ)
    (hw : ∀ a b, pairVal u v x y a = 0 → pairVal u v x y b = 0 → a = b)
    (G : (κ → K) →ₗ[K] W u v d k) (hG : ∀ z ∈ W u v d k, G z = 0)
    (φ : Dual K (W u v d k)) (hφ : φ ∈ rows u v d k x y G n)
    (H : κ → K) (hH : H ∈ W u v 0 1) (hjk : j ≤ k) (w : W u v d (k-j))
    (hi : i < n+j) (hih : i ≤ h) :
    φ (G (ε * (H ^ i * pairVal u v x y ^ (h-i)) * (pairVal u v x y ^ j * w.val))) = 0 := by
  let z₀ := pairVal u v x y
  let z := ε * (H ^ i * z₀ ^ (h-i)) * (z₀ ^ j * w.val)
  let t := fun r : ℕ => δ • (H ^ i * z₀ ^ (j+r-i) * w.val)
  have ht (r : ℕ) (hir : i ≤ j+r) : t r ∈ W u v d (k+r) := by
    refine Submodule.smul_mem _ _ ?_
    have h₁ := mul_mem_W (mul_mem_W (pow_mem_W hH i)
      (pow_mem_W (pairVal_mem u v x y) (j+r-i))) w.property
    rwa [show i+(j+r-i)+(k-j) = k+r by omega] at h₁
  have he (r : ℕ) (hir : i ≤ j+r) (a : κ) (ha : z₀ a ≠ 0) :
      z₀ a ^ r * z a = t r a := by
    have hz₀ : ε a * z₀ a ^ h = δ := (hz a).resolve_left ha
    simp only [z, t, Pi.pow_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    calc
      _ = H a ^ i * (ε a * z₀ a ^ (h-i+(j+r))) * w.val a := by
        rw [pow_add, pow_add]
        ring
      _ = _ := by
        rw [show h-i+(j+r) = h+(j+r-i) by omega, pow_add, ← mul_assoc (ε a), hz₀]
        ring
  change φ (G z) = 0
  cases n with
  | zero =>
      have heq : z = t 0 := by
        funext a
        by_cases ha : z₀ a = 0
        · simp only [z, t, Pi.pow_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ha,
            zero_pow (show j ≠ 0 by omega), zero_pow (show j+0-i ≠ 0 by omega),
            mul_zero, zero_mul]
        · simpa using he 0 (by omega) a ha
      rw [heq, hG _ (ht 0 (by omega)), map_zero]
  | succ r =>
      have hp : z ∈ parts z₀ r (W u v d (k+r)) :=
        parts_mem hw (t r) (ht r (by omega)) (he r (by omega))
      rw [rows, Submodule.mem_dualAnnihilator] at hφ
      exact hφ _ (Submodule.mem_map_of_mem hp)

private lemma vanish_low [Infinite K] {ε : κ → K} {δ : K}
    (x y : K) (q : K[X])
    (hz : ∀ a, pairVal u v x y a = 0 ∨ ε a * pairVal u v x y a ^ h = δ)
    (hw : ∀ a b, pairVal u v x y a = 0 → pairVal u v x y b = 0 → a = b)
    (G : (κ → K) →ₗ[K] W u v d k) (hG : ∀ z ∈ W u v d k, G z = 0)
    (φ : Dual K (W u v d k)) (hφ : φ ∈ rows u v d k x y G n)
    (hjk : j ≤ k) (w : W u v d (k-j)) (hi : i < n+j) (hih : i ≤ h) :
    (∑ a, (arc u v q a - C (pairVal u v x y a)) ^ i *
       (C (pairVal u v x y a)) ^ (h-i) * (h.choose i : K[X]) *
       C (φ (G (Pi.basisFun K κ a)) * ε a * (pairVal u v x y a ^ j * w.val a))) = 0 := by
  apply Polynomial.zero_of_eval_zero
  intro t
  let H := pairVal u v t (q.eval t) - pairVal u v x y
  let z := ε * (H ^ i * pairVal u v x y ^ (h-i)) * (pairVal u v x y ^ j * w.val)
  have hH := (W u v 0 1).sub_mem (pairVal_mem u v t (q.eval t)) (pairVal_mem u v x y)
  have he : (φ.comp G) z = 0 :=
    signed_reduce x y hz hw G hG φ hφ H hH hjk w hi hih
  calc
    _ = (h.choose i : K) * (φ.comp G) z := by
      rw [← functional_sum, Finset.mul_sum, eval_finsetSum]
      apply sum_congr rfl
      intro a _
      simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_natCast, arc_eval, z, H,
        Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, LinearMap.comp_apply]
      ring
    _ = 0 := by rw [he, mul_zero]

private lemma entry_contact [Infinite K] {ε : κ → K} {δ : K}
    (x y : K) (q : K[X]) (hq : q.eval x = y)
    (hz : ∀ a, pairVal u v x y a = 0 ∨ ε a * pairVal u v x y a ^ h = δ)
    (hw : ∀ a b, pairVal u v x y a = 0 → pairVal u v x y b = 0 → a = b)
    (G : (κ → K) →ₗ[K] W u v d k) (hG : ∀ z ∈ W u v d k, G z = 0)
    (φ : Dual K (W u v d k)) (hφ : φ ∈ rows u v d k x y G n)
    (hjk : j ≤ k) (w : W u v d (k-j)) :
    (X - C x) ^ (n+j) ∣ ∑ a, (arc u v q a)^h *
       C (φ (G (Pi.basisFun K κ a)) * ε a * (pairVal u v x y a ^ j * w.val a)) := by
  have hbin (a : κ) : arc u v q a ^ h =
      ∑ i ∈ range (h+1), (arc u v q a - C (pairVal u v x y a)) ^ i *
         (C (pairVal u v x y a)) ^ (h-i) * (h.choose i : K[X]) := by
    rw [← add_pow, sub_add_cancel]
  simp_rw [hbin, sum_mul]
  rw [sum_comm]
  apply Finset.dvd_sum
  intro i hi
  by_cases hij : i < n+j
  · rw [vanish_low x y q hz hw G hG φ hφ hjk w hij (Nat.le_of_lt_succ (mem_range.mp hi))]
    exact dvd_zero _
  · apply Finset.dvd_sum
    intro a _
    have hd : X - C x ∣ arc u v q a - C (pairVal u v x y a) := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, arc_eval, hq, sub_self]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact (pow_dvd_pow _ (le_of_not_gt hij)).trans (pow_dvd_pow_of_dvd hd _)

end Order

section InterpolationMatrix

variable {κ I : Type*} [Fintype κ] {u v : κ → K} {h k e d : ℕ} {ε : κ → K}

private def polyMatrix (u v : κ → K) (h : ℕ) (ε : κ → K)
    (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v d k)) : Matrix I I K[X][Y] :=
  Matrix.of fun i l => ∑ a, pairForm (u a) (v a) ^ h *
    CC (φ i (Pi.basisFun K κ a) * ε a * (b l).val a)

private lemma polyMatrix_mem (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v d k))
    (h : ℕ) (i l : I) : polyMatrix u v h ε φ b i l ∈ PaleyCurve.box K h := by
  apply Submodule.sum_mem
  intro a _
  have hc (c : K) : CC c ∈ PaleyCurve.box K 0 := by
    rw [PaleyCurve.mem_box, xdeg, swap_C_C, natDegree_C]
    exact ⟨le_rfl,le_rfl⟩
  exact (show pairForm (u a) (v a) ^ h *
      CC (φ i (Pi.basisFun K κ a) * ε a * (b l).val a) ∈ PaleyCurve.box K h from by
    simpa using PaleyCurve.mul_mem_box (PaleyCurve.pow_mem_box (PaleyCurve.pairForm_mem (u a) (v a)) h)
      (hc (φ i (Pi.basisFun K κ a) * ε a * (b l).val a)))

private def onBranch (u v : κ → K) (d k h : ℕ) (ε : κ → K)
    (G : (κ → K) →ₗ[K] W u v d k) (q : K[X]) :
    Dual K (W u v d k) →ₗ[K] W u v d k →ₗ[K] K[X] := by
  refine LinearMap.mk₂ K (fun φ z => ∑ a, (arc u v q a)^h *
    C (φ (G (Pi.basisFun K κ a)) * ε a * z.val a)) ?_ ?_ ?_ ?_
  · intro φ ψ z
    simp only [LinearMap.add_apply, add_mul, map_add, mul_add, sum_add_distrib]
  · intro t φ z
    simp only [LinearMap.smul_apply, smul_eq_mul, smul_eq_C_mul, Finset.mul_sum, map_mul]
    apply sum_congr rfl
    intro a _
    ring
  · intro φ z w
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, map_add, sum_add_distrib]
  · intro t φ z
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      smul_eq_C_mul, Finset.mul_sum, map_mul]
    apply sum_congr rfl
    intro a _
    ring

omit [Fintype κ] in
private lemma pairForm_arc (u v : κ → K) (q : K[X]) (a : κ) :
    (pairForm (u a) (v a)).eval q = arc u v q a := by
  simp only [pairForm, CC, eval_mul, eval_sub, eval_X, eval_C, arc]
  ring

variable [Fintype I] [DecidableEq I]

private def dualRows (G : (κ → K) →ₗ[K] W u v d k) (b : Basis I K (W u v d k))
    (i : I) : (κ → K) →ₗ[K] K := (b.dualBasis i).comp G

private lemma polyMatrix_arc (G : (κ → K) →ₗ[K] W u v d k)
    (b : Basis I K (W u v d k)) (h : ℕ) (q : K[X]) :
    (polyMatrix u v h ε (dualRows G b) b).map (evalRingHom q) =
      biMatrix (onBranch u v d k h ε G q) b.dualBasis b := by
  ext i l : 1
  simp only [polyMatrix, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom, eval_finsetSum,
    eval_mul, eval_pow, pairForm_arc, CC, eval_C, biMatrix, onBranch, LinearMap.mk₂_apply,
    dualRows, LinearMap.comp_apply]

private lemma det_natDegree_le {R : Type*} [CommRing R]
    {M : Matrix I I R[X]} (hM : ∀ i l, (M i l).natDegree ≤ h) :
    M.det.natDegree ≤ Fintype.card I * h := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_card_nsmul _ _ h (fun i _ => hM _ _)).trans (by simp)

private lemma det_box {M : Matrix I I K[X][Y]} (hM : ∀ i l, M i l ∈ PaleyCurve.box K h) :
    M.det ∈ PaleyCurve.box K (Fintype.card I * h) := by
  rw [PaleyCurve.mem_box, xdeg, AlgEquiv.map_det]
  exact ⟨det_natDegree_le (fun i l => (PaleyCurve.mem_box.mp (hM i l)).1),
    det_natDegree_le (fun i l => (PaleyCurve.mem_box.mp (hM i l)).2)⟩

private lemma det_eq_one {r s : K} (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v d k))
    (hφ : ∀ i l, φ i (ε * pairVal u v r s ^ h * (b l).val) = if i = l then 1 else 0) :
    (polyMatrix u v h ε φ b).det.evalEval r s = 1 := by
  change evalEvalRingHom r s _ = _
  rw [RingHom.map_det]
  change ((polyMatrix u v h ε φ b).map (evalEvalRingHom r s)).det = 1
  suffices (polyMatrix u v h ε φ b).map (evalEvalRingHom r s) = 1 by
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

def contact (e d k : ℕ) : ℕ :=
  (∑ i ∈ range (k+1), (2 * len e d k - (len e d (k+i) + 1))) +
    ∑ j ∈ range k, len e d (k-(j+1))

private lemma polyMatrix_contact [Infinite K] {D : K[X][Y]} (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hcount : e * (4*k + 2*d + 2) < Fintype.card κ)
    (G : (κ → K) →ₗ[K] W u v d k) (hG : ∀ z ∈ W u v d k, G z = 0)
    (b : Basis I K (W u v d k)) (x y : K) (q : K[X]) (hq : q.eval x = y)
    {δ : K} (hz : ∀ a, pairVal u v x y a = 0 ∨ ε a * pairVal u v x y a ^ h = δ)
    (hw : ∀ a b, pairVal u v x y a = 0 → pairVal u v x y b = 0 → a = b) :
    (X - C x) ^ contact e d k ∣
        (polyMatrix u v h ε (dualRows G b) b).det.eval q := by
  change _ ∣ evalRingHom q _
  rw [RingHom.map_det]
  change _ ∣ ((polyMatrix u v h ε (dualRows G b) b).map (evalRingHom q)).det
  rw [polyMatrix_arc]
  refine (pow_dvd_pow _ ?_).trans
    (det_flags (onBranch u v d k h ε G q) b.dualBasis b
      (rows u v d k x y G) (cols u v d k x y)
      (by simp [rows]) (cols_zero _ _ _ _ _ _) (k+1) k (X - C x) ?_)
  · unfold contact
    apply Nat.add_le_add
    · apply sum_le_sum
      intro r hr
      have := mem_range.mp hr
      exact rows_rank hD hDx hDy he hu hI x y hw G hG r
        (lt_of_le_of_lt (Nat.mul_le_mul_left e (by omega)) hcount)
    · apply sum_le_sum
      intro j hj
      exact (cols_rank hD hDx hDy he hu hI x y (Nat.succ_le_of_lt (mem_range.mp hj))
        (lt_of_le_of_lt (Nat.mul_le_mul_left e (by omega)) hcount)).ge
  · intro n _ j hj φ hφ z hz'
    rw [cols, dite_eq_left hj] at hz'
    obtain ⟨w,rfl⟩ := hz'
    exact entry_contact x y q hq hz hw G hG φ hφ hj w

end InterpolationMatrix

section Projection

variable {κ : Type*}

private lemma separating {V : Submodule K (κ → K)}
    (w : κ → K) (h : ∀ z : V, w * z.val ∈ V → z = 0) :
    ∃ G : (κ → K) →ₗ[K] V,
      (∀ z ∈ V, G z = 0) ∧ ∀ z : V, G (w * z.val) = z := by
  let T : V →ₗ[K] κ → K :=
    { toFun := fun z => w * z.val
      map_add' := fun z s => mul_add w z.val s.val
      map_smul' := fun c z => mul_smul_comm c w z.val }
  have hk : LinearMap.ker (V.mkQ.comp T) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    exact h z ((Submodule.Quotient.mk_eq_zero V).mp hz)
  obtain ⟨g,hg⟩ := (V.mkQ.comp T).exists_leftInverse_of_injective hk
  refine ⟨g.comp V.mkQ, ?_, fun z => LinearMap.congr_fun hg z⟩
  intro z hz
  have he : V.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hz
  rw [LinearMap.comp_apply, he, map_zero]

end Projection

/-- Two-sided moving interpolation with signed entries. The determinant order
holds at singular marks too, using contact along arbitrary polynomial arcs. -/
theorem moving_relation {K ι κ : Type*} [Field K] [Infinite K]
    [Fintype ι] [Fintype κ] {q h k d f e : ℕ}
    {F D : K[X][Y]} (hF : Irreducible F) (hD : Irreducible D)
    (hFx : (swap F).natDegree = f) (hFy : F.natDegree = f)
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (hf : 0 < f) (he : 0 < e)
    {x y : ι → K} {u v : κ → K} (hx : Function.Injective x)
    (hu : Function.Injective u)
    (hC : ∀ i, F.evalEval (x i) (y i) = 0)
    (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hxy : ∀ i, x i ^ q = y i)
    (huv : ∀ a, u a ^ q = v a) (hvu : ∀ a, v a ^ q = u a)
    {δ : ι → K} {ε : κ → K}
    (hsq : ∀ i a, ((x i - u a) * (y i - v a)) = 0 ∨
                     ε a * ((x i - u a) * (y i - v a)) ^ h = δ i)
    (hcount : e * (4*k + 2*d + 2) < Fintype.card κ)
    (hdense : 2 * f * h * len e d k < Fintype.card ι * contact e d k)
    (r s : K) (hrs : F.evalEval r s = 0) :
    ∃ z : W u v d k, z ≠ 0 ∧ ε * pairVal u v r s ^ h * z.val ∈ W u v d k := by
  classical
  by_contra! hbad
  let b := Module.finBasis K (W u v d k)
  have hsep : ∀ z : W u v d k, ε * pairVal u v r s ^ h * z.val ∈ W u v d k → z = 0 := by
    intro z hz
    by_contra hne
    exact hbad z hne hz
  obtain ⟨G,hG,hb⟩ := separating _ hsep
  let M := polyMatrix u v h ε (dualRows G b) b
  have hsmall : e * (2*k+d) < Fintype.card κ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hcount
  have hlen := dim_W hD hDx hDy he hu hI hsmall
  have hdeg : M.det ∈ PaleyCurve.box K (finrank K (W u v d k) * h) := by
    simpa only [Fintype.card_fin] using det_box (polyMatrix_mem (ε := ε) (dualRows G b) b h)
  have hzero (i : ι) (a : κ) (hz : pairVal u v (x i) (y i) a = 0) : y i = v a := by
    rcases mul_eq_zero.mp hz with hz | hz
    · rw [← hxy, ← huv, sub_eq_zero.mp hz]
    · exact sub_eq_zero.mp hz
  have hdiv : F ∣ M.det := by
    apply PaleyClass.divides_many_contact hF hFx hFy hf hx hC (m := contact e d k)
    · intro i l hl
      apply polyMatrix_contact hD hDx hDy he hu hI hcount G hG b _ _ l hl (hsq i)
      intro a c ha hc
      apply hu
      rw [← hvu, ← hvu, ← hzero i a ha, ← hzero i c hc]
    rw [PaleyCurve.mem_box] at hdeg
    rw [← hlen] at hdense
    refine lt_of_le_of_lt ?_ hdense
    have hm := Nat.mul_le_mul_left f hdeg.1
    have hn := Nat.mul_le_mul_right f hdeg.2
    exact (Nat.add_le_add hm hn).trans (le_of_eq (by ring))
  have hvan : M.det.evalEval r s = 0 := by
    obtain ⟨P,hP⟩ := hdiv
    rw [hP, evalEval_mul, hrs, zero_mul]
  have hone : M.det.evalEval r s = 1 := by
    apply det_eq_one
    intro i l
    simp only [dualRows, LinearMap.comp_apply, hb, Basis.dualBasis_apply_self, eq_comm]
  exact one_ne_zero (hone.symm.trans hvan)

private lemma square_transfer {K : Type*} [Field K] {p q m h : ℕ} [CharP K p] [Fact p.Prime]
    {r s u v a b ε : K} (hq : q = p ^ m) (hp : 2 * h + 1 = q)
    (hu : u ^ q = v) (hv : v ^ q = u) (hε : ε ^ 2 = 1)
    (hb : b = ε * ((r-u)*(s-v)) ^ h * a) :
    ((r-u)*(s-v))*b^2 - ((r^q-v)*(s^q-u))*a^2 = 0 := by
  have hw : ((r-u)*(s-v)) ^ q = (r^q-v)*(s^q-u) := by
    subst q
    rw [mul_pow, sub_pow_char_pow, sub_pow_char_pow, hu, hv]
  have hpow (t : K) : t ^ q = (t ^ h)^2 * t := by
    rw [← hp, pow_succ, Nat.mul_comm 2 h, pow_mul]
  rw [← hw, hb, hpow, mul_pow (ε * _), mul_pow ε, hε]
  ring

/-- Signed moving interpolation for a prime power. -/
theorem moving {K ι κ : Type*} [Field K] [Infinite K]
    [Fintype ι] [Fintype κ] {p q m h k d f e : ℕ} [CharP K p] [Fact p.Prime]
    {F D : K[X][Y]} (hF : Irreducible F) (hD : Irreducible D)
    (hFx : (swap F).natDegree = f) (hFy : F.natDegree = f)
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (hf : 0 < f) (he : 0 < e)
    {x y : ι → K} {u v : κ → K} (hx : Function.Injective x)
    (hu : Function.Injective u)
    (hC : ∀ i, F.evalEval (x i) (y i) = 0)
    (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hq : q = p^m) (hp : 2 * h + 1 = q) (hxy : ∀ i, x i ^ q = y i)
    (huv : ∀ a, u a ^ q = v a) (hvu : ∀ a, v a ^ q = u a)
    {δ : ι → K} {ε : κ → K} (hε : ∀ a, ε a ^ 2 = 1)
    (hsq : ∀ i a, ((x i - u a) * (y i - v a)) = 0 ∨
                     ε a * ((x i - u a) * (y i - v a)) ^ h = δ i)
    (hcount : e * (4*k + 2*d + 2) < Fintype.card κ)
    (hdense : 2 * f * h * len e d k < Fintype.card ι * contact e d k)
    (r s : K) (hrs : F.evalEval r s = 0) :
    ∃ A B : K[X][Y], ¬ D ∣ A ∧
      (D ∣
       (CC r - C X) * (CC s - Y) * B ^ 2 -
       (CC (r ^ q) - Y) * (CC (s ^ q) - C X) * A ^ 2) := by
  obtain ⟨z,hz,hmem⟩ :=
    moving_relation hF hD hFx hFy hDx hDy hf he hx hu hC hI hxy huv hvu hsq hcount hdense r s hrs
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
  · rw [show 4*k+2*d+2 = 2*(2*k+1)+2*d by ring] at hcount
    apply vanishing hD hDx hDy he hu hI hcount
    · have ha := mul_mem_box (pairForm_mem (s^q) (r^q)) (pow_mem_box A.property 2)
      have hb := mul_mem_box (pairForm_mem r s) (pow_mem_box B.property 2)
      rw [Nat.zero_add, Nat.add_comm 1] at ha hb
      unfold pairForm at ha hb
      rw [mul_comm (CC (s^q) - C X)] at ha
      exact (box K (2*d) (2*k+1)).sub_mem hb ha
    · intro i
      have heq : B.val.evalEval (u i) (v i) = ε i * ((r-u i)*(s-v i)) ^ h *
          A.val.evalEval (u i) (v i) := by
        change boxEval u v d k B i = (ε * pairVal u v r s ^ h * boxEval u v d k A) i
        rw [hA,hB]
      simp only [evalEval_sub, evalEval_mul, evalEval_C, eval_C, eval_X, evalEval_X,
        evalEval_pow]
      exact square_transfer hq hp (huv i) (hvu i) (hε i) heq

end PaleyCurve.Signed

end

noncomputable section

namespace PaleyCurve.Signed

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K]

section Numerical

variable {k e M q h C : ℕ}

private lemma len_eq_of_ge (h : e ≤ k+1) :
    len e 0 k + e^2 = e * (2*k+2) := by
  simp only [len, add_zero]
  have hd : (k+1-e)*(k+1-e) ≤ (k+1)*(k+1) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have he : k+1-e+e = k+1 := Nat.sub_add_cancel h
  have heq : (k+1-e+e)^2 = (k+1)^2 := congrArg (· ^ 2) he
  have hel : (k+1-e+e) * e = (k+1) * e := congrArg (· * e) he
  nlinarith only [Nat.sub_add_cancel hd, heq, hel]

private lemma len_ge (e k : ℕ) :
    e * (2*k+2) ≤ len e 0 k + e^2 := by
  by_cases h : e ≤ k+1
  · exact (len_eq_of_ge h).ge
  simp only [len, add_zero, Nat.sub_eq_zero_of_le (show k+1 ≤ e by omega),
    mul_zero, Nat.sub_zero]
  nlinarith [sq_nonneg ((e : ℤ) - (k+1))]

private def rowCost (e k i : ℕ) := 2 * len e 0 k - (len e 0 (k+i) + 1)
private def colCost (e k j : ℕ) := len e 0 (k-(j+1))

private lemma row_le (hek : e ≤ k) (i : ℕ) :
    len e 0 k ≤ rowCost e k i + 2 * e * i + 1 := by
  have h : len e 0 (k+i) = len e 0 k + 2 * e * i := by
    nlinarith only [len_eq_of_ge (e := e) (k := k) (by omega),
      len_eq_of_ge (e := e) (k := k+i) (by omega)]
  rw [rowCost, h]
  omega

private lemma col_le (hek : e ≤ k) {j : ℕ} (hj : j < k) :
    len e 0 k ≤ colCost e k j + 2 * e * (j+1) := by
  have h : (k-(j+1)+(j+1)) * e = k * e := by rw [Nat.sub_add_cancel hj]
  unfold colCost
  nlinarith only [h, len_eq_of_ge (e := e) (k := k) (by omega), len_ge e (k-(j+1))]

private lemma partial_lower (hek : e ≤ k) {t : ℕ} (ht : t ≤ k) :
    (2*t+1) * len e 0 k ≤
      (∑ i ∈ range (t+1), rowCost e k i) + (∑ j ∈ range t, colCost e k j) +
        2*e*t*(t+1) + (t+1) := by
  induction t with
  | zero => simpa using row_le hek 0
  | succ t ih =>
      rw [sum_range_succ, sum_range_succ (colCost e k)]
      nlinarith only [ih (by omega), row_le hek (t+1), col_le hek ht]

private lemma full_lower (hek : e ≤ k) {t : ℕ} (ht : t ≤ k) :
    (2*t+1) * len e 0 k ≤ contact e 0 k + 2*e*t*(t+1) + (t+1) := by
  refine (partial_lower hek ht).trans ?_
  unfold contact
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl) le_rfl
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ ht))
      (fun _ _ _ => Nat.zero_le _)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun _ _ _ => Nat.zero_le _)

/-- The two sums of orders imply the simple quadratic lower bound. -/
theorem contact_floor (he : 0 < e) (hek : e ≤ k) :
    len e 0 k * (2*k+1-e) ≤ 2 * contact e 0 k := by
  let t := (2*k+1-e)/2
  have ht : t ≤ k := by dsimp [t]; omega
  have h := full_lower hek ht
  have hl : len e 0 k = e * (2*k+1-e+1) := by
    have ha : e * (2*k+1-e+e) = e * (2*k+1) := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith only [ha, len_eq_of_ge (e := e) (k := k) (by omega)]
  have hp : 2*t+2 ≤ e * (2*t+2) := Nat.le_mul_of_pos_left _ he
  rcases show 2*k+1-e = 2*t ∨ 2*k+1-e = 2*t+1 by dsimp [t]; omega with h'|h'
  · rw [hl] at h ⊢
    rw [h'] at h ⊢
    nlinarith only [h, hp]
  · rw [hl] at h ⊢
    rw [h'] at h ⊢
    nlinarith only [h, hp]

/-- The two integer inequalities required by the signed determinant. -/
def Width (e M h : ℕ) : Prop :=
  ∃ k d, e * (4*k + 2*d + 2) < M ∧ 2*e*h*len e d k < M*contact e d k

theorem width_of_quadratic (he : 0 < e) (hM : e*C < M) (hC : 4*e+2 ≤ C)
    (hbig : 8*h + (2*e+3)*C < C^2) : Width e M h := by
  let k := (C-2)/4
  have hek : e ≤ k := by dsimp [k]; omega
  have h₁ : 4*k+2 ≤ C := by dsimp [k]; omega
  have h₂ : C ≤ 2*(2*k+1-e)+(2*e+3) := by dsimp [k]; omega
  have hsmall : e * (4*k + 2*0 + 2) < M := by
    simpa using lt_of_le_of_lt (Nat.mul_le_mul_left e h₁) hM
  refine ⟨k, 0, hsmall, ?_⟩
  have hL : 4*h < C*(2*k+1-e) := by
    nlinarith only [Nat.mul_le_mul_right C h₂, hbig]
  have hL' : 4*e*h < M*(2*k+1-e) := by
    nlinarith only [Nat.mul_lt_mul_of_pos_left hL he,
      Nat.mul_le_mul_right (2*k+1-e) hM.le]
  have hlen : 0 < len e 0 k := by
    have hpos : e * e < e * (2*k+2) := Nat.mul_lt_mul_of_pos_left (by omega) he
    nlinarith only [hpos, len_eq_of_ge (e := e) (k := k) (by omega)]
  nlinarith only [Nat.mul_lt_mul_of_pos_right hL' hlen, Nat.mul_le_mul_left M (contact_floor he hek)]

theorem width_of_large (he : 0 < e) (hh : 2*h+1 = q)
    (hM : e*C < M) (hC : 4*e+2 ≤ C) (hq : 2*Nat.sqrt q + 2*e + 5 ≤ C) : Width e M h := by
  apply width_of_quadratic he hM hC
  have h₁ : 2 * (Nat.sqrt q+1) + (2*e+3) ≤ C := by omega
  have h₂ : 2 * (Nat.sqrt q+1) ≤ C := by omega
  nlinarith only [Nat.lt_succ_sqrt q, hh, Nat.mul_le_mul_right C h₁,
    Nat.mul_le_mul_left (2*(Nat.sqrt q+1)) h₂]

theorem width343_two (hm : 77 < M) : Width 2 M 171 := by
  refine ⟨9,0,by omega,?_⟩
  have hc : contact 2 0 9 = 316 := by decide
  rw [hc]
  norm_num [len]
  omega

theorem width343_three (hm : 122 < M) : Width 3 M 171 := by
  refine ⟨9,0,by omega,?_⟩
  have hc : contact 3 0 9 = 428 := by decide
  rw [hc]
  norm_num [len]
  omega

theorem width343_four (hm : 161 < M) : Width 4 M 171 := by
  refine ⟨9,1,by omega,?_⟩
  have hc : contact 4 1 9 = 575 := by decide
  rw [hc]
  norm_num [len]
  omega

end Numerical

end PaleyCurve.Signed

end

noncomputable section

namespace PaleyClass

open Polynomial Polynomial.Bivariate

open PaleyCurve.Signed

/-- Rigidity for signed data in arbitrary odd prime-power order. -/
theorem rigidQ {K ι κ : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] [Fintype κ] {p q m h k d f e : ℕ} [CharP K p] [Fact p.Prime]
    {F D : K[X][Y]} (hF : Irreducible F) (hD : Irreducible D)
    (hFx : (swap F).natDegree = f) (hFy : F.natDegree = f)
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (hf : 0 < f) (he : 0 < e) (hfq : f < q) (heq : e < q) (hep : e < p)
    {x y : ι → K} {u v : κ → K} (hx : Function.Injective x)
    (hu : Function.Injective u)
    (hC : ∀ i, F.evalEval (x i) (y i) = 0)
    (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hq : q = p^m) (hp : 2 * h + 1 = q) (hxy : ∀ i, x i ^ q = y i)
    (huv : ∀ a, u a ^ q = v a) (hvu : ∀ a, v a ^ q = u a)
    {δ : ι → K} {ε : κ → K} (hε : ∀ a, ε a ^ 2 = 1)
    (hsq : ∀ i a, ((x i - u a) * (y i - v a)) = 0 ∨
                     ε a * ((x i - u a) * (y i - v a)) ^ h = δ i)
    (hcount : e * (4*k + 2*d + 2) < Fintype.card κ)
    (hdense : 2 * f * h * len e d k < Fintype.card ι * contact e d k) :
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
      φ (ε a) * ((φ (x i) - φ (u a)) * (φ (y i) - φ (v a))) ^ h = φ (δ i) := by
    rcases hsq i a with hz | hz
    · left
      simpa only [map_mul, map_sub, map_zero] using congrArg φ hz
    · right
      simpa only [map_pow, map_mul, map_sub] using congrArg φ hz
  obtain ⟨A, B, hA, hh⟩ := PaleyCurve.Signed.moving (x := φ ∘ x) (y := φ ∘ y)
    (u := φ ∘ u) (v := φ ∘ v) (δ := φ ∘ δ) (ε := φ ∘ ε)
    hFL hDL ((hswap F).trans hFx) ((hdeg F).trans hFy)
    ((hswap D).trans hDx) ((hdeg D).trans hDy) hf he (hi.comp hx) (hi.comp hu)
    (fun i => (liftEval φ F (x i) (y i)).trans (by rw [hC i, map_zero]))
    (fun a => (liftEval φ D (u a) (v a)).trans (by rw [hI a, map_zero])) hq hp
    (fun i => (map_pow φ (x i) q).symm.trans (congrArg φ (hxy i)))
    (fun a => (map_pow φ (u a) q).symm.trans (congrArg φ (huv a)))
    (fun a => (map_pow φ (v a) q).symm.trans (congrArg φ (hvu a)))
    (fun a => (map_pow φ (ε a) 2).symm.trans (by rw [hε a, map_one]))
    hsqL hcount hdense r s ((hker F).mpr dvd_rfl)
  exact classifyQ hF hD hDL hFx hFy hDx hDy hf he hfq heq hep r s hker hA hh

end PaleyClass

end

noncomputable section

namespace PaleyCurve.Signed

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K]

variable {ι : Type*} {p m d u v c : ℕ} [CharP K p] [Fact p.Prime]
  {x ε : ι → K} {s : Finset ι}

/-- Divisibility by the swapped Frobenius transform forces equal degrees.
Only marks on the chosen component are used. -/
theorem equal_degree {F : K[X][Y]} (hF : Irreducible F)
    (hFx : xdeg F = u) (hFy : F.natDegree = v) (hv : 0 < v)
    (hx : Function.Injective x) (hperiod : ∀ i, x i ^ (p^(m+m)) = x i)
    (hmark : ∀ i ∈ s, F.evalEval (x i) (x i ^ (p^m)) = 0)
    (hmany : u^2+v^2 < s.card) : u = v := by
  let ρ := iterateFrobenius K p m
  let G := (swap F).map (mapRingHom ρ)
  have hi := PaleyClass.mapPoly_injective ρ.injective
  have hg : G.natDegree = u := (natDegree_map_eq_of_injective hi _).trans hFx
  have hg' : xdeg G = v := by
    unfold G xdeg
    rw [PaleyClass.swap_mapHom, swap_swap_apply,
      natDegree_map_eq_of_injective hi, hFy]
  have hvG : G ≠ 0 := by
    intro hz
    rw [hz, xdeg, map_zero, natDegree_zero] at hg'
    omega
  have hp (i : ι) : ρ (x i ^ (p^m)) = x i := by
    change (x i ^ (p^m)) ^ (p^m) = x i
    rw [← pow_mul, ← pow_add, hperiod]
  have hG (i : ι) (h : i ∈ s) : G.evalEval (x i) (x i ^ (p^m)) = 0 := by
    have ha := PaleyClass.liftEval ρ (swap F) (x i ^ (p^m)) (x i)
    have hs : (swap F).evalEval (x i ^ (p^m)) (x i) = F.evalEval (x i) (x i ^ (p^m)) := by
      simpa only [coe_aevalAeval_eq_evalEval] using aevalAeval_swap (x i ^ (p^m)) (x i) F
    rw [hp, hs, hmark i h, map_zero] at ha
    exact ha
  have hd : F ∣ G := by
    refine divides_of_many hF (by omega) hx.injOn hmark hG ?_
    rw [hFy, hg', hg, hFx]
    nlinarith only [hmany]
  have hu := natDegree_le_of_dvd hd hvG
  have hv' := natDegree_le_of_dvd (map_dvd (swap (R := K)) hd)
    ((map_ne_zero_iff _ swap.injective).mpr hvG)
  exact Nat.le_antisymm (hFx.symm.le.trans (hv'.trans hg'.le))
    (hFy.symm.le.trans (hu.trans hg.le))

/-- Convert the projectively signed power equality to the multiplicative
condition on the rows of the moving determinant. -/
theorem signs (hd : 2*d = p^m+1) (hperiod : ∀ i, x i ^ (p^(m+m)) = x i)
    (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i-x j)^d = ε i * ε j * (x i^(p^m) - x j^(p^m))^d)
    (i j : ι) :
    (x i-x j) * (x i^(p^m) - x j^(p^m)) = 0 ∨
      ε j * ((x i-x j) * (x i^(p^m) - x j^(p^m))) ^ ((p^m-1)/2) = ε i := by
  let h := (p^m-1)/2
  let A := x i-x j
  let B := x i^(p^m) - x j^(p^m)
  have he : A^d = ε i * ε j * B^d := hxy i j
  have hb : B^(p^m) = A := by
    unfold B A
    rw [sub_pow_char_pow, ← pow_mul, ← pow_mul, ← pow_add, hperiod, hperiod]
  by_cases ha : A = 0
  · left
    change A * B = 0
    rw [ha, zero_mul]
  right
  change ε j * (A*B)^h = ε i
  apply mul_right_cancel₀ ha
  calc
    _ = ε j * A^d * B^h := by
      rw [mul_pow, show d = h+1 by dsimp [h]; omega, pow_succ]
      ring
    _ = (ε j*ε j) * ε i * B^(d+h) := by rw [he, pow_add]; ring
    _ = ε i * A := by rw [hε, one_mul, show d+h = p^m by dsimp [h]; omega, hb]

/-- A mixed component costs at most the given degree budget. The line
estimate is supplied separately so the same result handles all small
parameters. -/
theorem component_bound [IsAlgClosed K] {F : K[X][Y]}
    (hF : Irreducible F) (hFx : xdeg F = u) (hFy : F.natDegree = v)
    (hv : 0 < v) (hvp : v < p) (hvq : v < p^m)
    (hx : Function.Injective x) (hperiod : ∀ i, x i ^ (p^(m+m)) = x i)
    (hd : 2*d = p^m+1) (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i-x j)^d = ε i * ε j * (x i^(p^m) - x j^(p^m))^d)
    (hmark : ∀ i ∈ s, F.evalEval (x i) (x i ^ (p^m)) = 0)
    (hnon : u^2+v^2 ≤ u+c*v)
    (hline : u = 1 → v = 1 → s.card ≤ u+c*v)
    (hwidth : ∀ M : ℕ, u = v → 2 ≤ v → u+c*v < M → Width v M ((p^m-1)/2)) :
    s.card ≤ u+c*v := by
  by_contra! hmany
  have huv := equal_degree hF hFx hFy hv hx hperiod hmark (hnon.trans_lt hmany)
  have hv' : 2 ≤ v := by
    by_contra! ho
    exact hmany.not_ge (hline (by omega) (by omega))
  obtain ⟨k,l,hcount,hdense⟩ := hwidth _ huv hv' hmany
  let z : s → K := fun i => x i
  let y : s → K := fun i => z i ^ (p^m)
  let σ : s → K := fun i => ε i
  have hz : Function.Injective z := fun _ _ h => Subtype.ext (hx h)
  have hC (i : s) : F.evalEval (z i) (y i) = 0 := hmark i i.property
  have hs (i : s) : σ i ^ 2 = 1 := (pow_two (σ i)).trans (hε i)
  have hy (i : s) : y i ^ (p^m) = z i := by
    dsimp only [z,y]
    rw [← pow_mul, ← pow_add, hperiod]
  have hh : 2*((p^m-1)/2)+1 = p^m := by omega
  rw [← Fintype.card_coe] at hcount hdense
  have hf := hFx.trans huv
  have hrig := PaleyClass.rigidQ (p := p) (m := m) (x := z) (y := y) (u := z) (v := y)
    (δ := σ) (ε := σ) hF hF hf hFy hf hFy hv hv hvq hvq hvp hz hz hC hC rfl hh
    (fun _ => rfl) (fun _ => rfl) hy hs (fun i j => signs hd hperiod hε hxy i j)
    hcount hdense
  have := hrig.2.2
  omega

omit [Fact p.Prime] in
theorem width_generic {θ : ℕ} (hvθ : v ≤ θ) (hc : 17*θ ≤ c)
    (hq : 2*Nat.sqrt (p^m) + 2*θ + 10 ≤ c) (hd : 2*d = p^m+1) :
    ∀ M : ℕ, u = v → 2 ≤ v → u+c*v < M → Width v M ((p^m-1)/2) := by
  intro M _ hv hM
  rw [Nat.mul_comm c v] at hM
  exact width_of_large (by omega) (q := p^m) (C := c)
    (by omega) (by omega) (by omega) (by omega)

theorem width343 (hv : v ≤ 4) :
    ∀ M : ℕ, u = v → 2 ≤ v → u+40*v < M → Width v M ((343-1)/2) := by
  intro M he h₂ hM
  interval_cases v
  · exact width343_two (by omega)
  · exact width343_three (by omega)
  · exact width343_four (by omega)

theorem noninvariant_generic {θ : ℕ} (hu : u ≤ 4*v) (hvθ : v ≤ θ)
    (hc : 17*θ ≤ c) : u^2+v^2 ≤ u+c*v := by
  nlinarith only [Nat.pow_le_pow_left hu 2, Nat.mul_le_mul_right v hc,
    Nat.mul_le_mul_left v hvθ, Nat.zero_le u]

theorem noninvariant343 (hu : u ≤ 3*v) (hv : v ≤ 4) :
    u^2+v^2 ≤ u+40*v := by
  nlinarith only [Nat.pow_le_pow_left hu 2, Nat.mul_le_mul_left v hv, Nat.zero_le u]

end PaleyCurve.Signed

end
