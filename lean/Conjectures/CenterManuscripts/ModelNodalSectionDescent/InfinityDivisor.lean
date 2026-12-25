import Conjectures.CenterManuscripts.ModelNodalSectionDescent.InfinityLift
import Conjectures.Erdos.MerelAllDimensions.M030

/- At a point of the boundary the complete linear system separates the
residue and the first jet. Genericity preserves both separations. -/
noncomputable section
open MvPolynomial Curve WithZero
namespace Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary

variable {K L A M : Type} [Field K] [Field L] [Algebra K L]
  [Field A] [Algebra K A] [Field M] [Algebra L M] {n : ℕ}

def coeff₀ (P : Place K A) (m : ℕ) : A →ₗ[K] K :=
  P.value.comp (LinearMap.mulLeft K (P.uniformizer ^ m))

def coeff₁ (P : Place K A) (m : ℕ) : A →ₗ[K] K :=
  P.value.comp ((LinearMap.mulLeft K P.uniformizer⁻¹).comp
    ((LinearMap.mulLeft K (P.uniformizer ^ m)) - (Algebra.linearMap K A).comp (coeff₀ P m)))

lemma coeff₁_eq (P : Place K A) (m : ℕ) (x : A) :
    coeff₁ P m x = P.value (tailAt P (P.uniformizer ^ m * x)) := by
  change P.value (P.uniformizer⁻¹ * (P.uniformizer^m * x -
    algebraMap K A (P.value (P.uniformizer^m * x)))) = _
  rw [tailAt,div_eq_inv_mul]

lemma alpha_sum (P : Place K A) (m : ℕ) (u : Fin n → A) (c : Fin n → K) :
    ∑ i, c i * alpha P m u i = coeff₀ P m (∑ i, c i • u i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul (coeff₀ P m) (c i) (u i)).symm

lemma beta_sum (P : Place K A) (m : ℕ) (u : Fin n → A) (c : Fin n → K) :
    ∑ i, c i * beta P m u i = coeff₁ P m (∑ i, c i • u i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,coeff₁_eq];rfl

variable (D : Divisor K A) (hD : 0 ≤ D)

include hD in
lemma unif (P : Place K A) :
    P.1 (P.uniformizer ^ (D P).toNat) = exp (-(D P)) := by
  have h : 0 ≤ D P := hD P
  rw [map_pow,P.valuation_uniformizer,← exp_nsmul,nsmul_eq_mul,Int.toNat_of_nonneg h]
  simp

variable [IsAlgClosed K] [IsFunctionField K A]

include hD in
lemma exact_zero (P : Place K A) {x : A} (hx : P.1 x = exp (D P)) :
    coeff₀ P (D P).toNat x ≠ 0 := by
  apply P.value_ne_zero P.deg_eq_one
  change P.1 (P.uniformizer ^ (D P).toNat * x) = 1
  rw [map_mul,unif D hD,hx,← exp_add,neg_add_cancel,exp_zero]

include hD in
omit [IsAlgClosed K] [IsFunctionField K A] in
lemma drop_zero (P : Place K A) {x : A} (hx : P.1 x ≤ exp (D P - 1)) :
    coeff₀ P (D P).toNat x = 0 := by
  apply P.value_eq_zero
  change P.1 (P.uniformizer ^ (D P).toNat * x) < 1
  rw [map_mul,unif D hD]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx zero_le) ?_
  rw [← exp_add,← exp_zero,exp_lt_exp];omega

include hD in
lemma exact_first (P : Place K A) {x : A} (hx : P.1 x = exp (D P - 1)) :
    coeff₁ P (D P).toNat x ≠ 0 := by
  rw [coeff₁_eq,tailAt]
  have hh : P.value (P.uniformizer ^ (D P).toNat * x) = 0 := drop_zero D hD P hx.le
  rw [hh,map_zero,sub_zero]
  apply P.value_ne_zero P.deg_eq_one
  rw [map_div₀,map_mul,unif D hD,hx,P.valuation_uniformizer,← exp_add,
    show -D P + (D P - 1) = -1 by omega,div_self WithZero.exp_ne_zero]

variable (u : Fin n → A) (hspan : Submodule.span K (Set.range u) = D.sections)
  (he : ∀ P : Place K A, ∃ f ∈ D.sections, P.1 f = exp (D P))
  (hs : ∀ P Q : Place K A, ∃ f ∈ (D - Finsupp.single P 1).sections,
     Q.1 f = exp ((D - Finsupp.single P 1 : Divisor K A) Q))
  (c : Fin (n+n) → L) (hind : AlgebraicIndependent K c)

include hD hspan he in
lemma attain (P : Place K A) :
    ∃ w : Fin n → K, (∑ i, w i * alpha P (D P).toNat u i) ≠ 0 := by
  obtain ⟨x,hx,eq⟩ := he P
  rw [← hspan,Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨w,rfl⟩ := hx
  exact ⟨w,by rw [alpha_sum];exact exact_zero D hD P eq⟩

include hD hspan he hind in
lemma form_ne (P : Place K A) : form (alpha P (D P).toNat u) (left c) ≠ 0 := by
  apply generic_left hind
  obtain ⟨w,hw⟩ := attain D hD u hspan he P
  by_contra! h
  simp [h] at hw

include hD hspan hs in
omit [IsAlgClosed K] [IsFunctionField K A] in
lemma attain_drop (P Q : Place K A) :
    ∃ a : Fin n → K, (∑ i, a i * alpha P (D P).toNat u i) = 0 ∧
    Q.1 (∑ i, a i • u i) = exp ((D - Finsupp.single P 1 : Divisor K A) Q) := by
  classical
  obtain ⟨x,hx,eq⟩ := hs P Q
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro R
    by_cases e : R = P <;> simp [e]
  have h := Divisor.sections_mono hle hx
  rw [← hspan,Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨a,rfl⟩ := h
  refine ⟨a,?_,eq⟩
  rw [alpha_sum]
  apply drop_zero D hD
  simpa using hx P

include hD hspan he hs hind in
lemma slope_inj : Function.Injective (fun P : Place K A => slope (alpha P (D P).toNat u) c) := by
  classical
  intro P Q eq
  dsimp only at eq
  by_contra h
  obtain ⟨a,ha,ea⟩ := attain_drop D hD u hspan hs P Q
  rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne (Ne.symm h),sub_zero] at ea
  obtain ⟨w,hw⟩ := attain D hD u hspan he P
  have ne : (∑ i, a i * alpha Q (D Q).toNat u i) ≠ 0 := by
    rw [alpha_sum];exact exact_zero D hD Q ea
  apply generic_det hind ha ne hw
  rw [eq,slope,div_mul_cancel₀ _ (form_ne D hD u hspan he c hind Q),sub_self]

include hD hspan he hs hind in
lemma slope_deriv (P : Place K A) :
    form (beta P (D P).toNat u) (right c) - slope (alpha P (D P).toNat u) c *
      form (beta P (D P).toNat u) (left c) ≠ 0 := by
  obtain ⟨a,ha,ea⟩ := attain_drop D hD u hspan hs P P
  obtain ⟨w,hw⟩ := attain D hD u hspan he P
  rw [Finsupp.sub_apply,Finsupp.single_eq_same] at ea
  apply generic_det hind ha _ hw
  rw [beta_sum];exact exact_first D hD P ea

include hD hspan he hs hind in
lemma degree [IsAlgClosed L] (hdeg : D.deg = n)
    (φ : A →+* M) (hd : Disjoint K L φ)
    (hc : ∀ a : K, φ (algebraMap K A a) = algebraMap L M (algebraMap K L a))
    {x : Fin n → M} (hx : ∀ i, φ (u i) = x i)
    (p : MvPolynomial (Fin 2) L) (k : ℕ) (hp1 : p.degreeOf 1 < n)
    (hp : aeval ![rowVal x (left c),rowVal x (right c)] p ∈
      Submodule.span L (Set.range fun j : Fin k → Fin n => ∏ i, x (j i))) :
    p.totalDegree ≤ k := by
  classical
  by_contra! hk
  let f := fun P : Place K A => slope (alpha P (D P).toNat u) c
  let q := topPart p
  have ht (P : Place K A) (hP : P ∈ D.support) :
      (D P).toNat ≤ q.roots.count (f P) := by
    have H : 0 ≤ D P := hD P
    have hm : 0 < (D P).toNat := by have := Finsupp.mem_support_iff.mp hP; omega
    rw [Polynomial.count_roots]
    refine scaled φ hd hc P P.deg_eq_one _ hm u ?_ c (form_ne D hD u hspan he c hind P)
      (slope_deriv D hD u hspan he hs c hind P) hx p k hk hp
    intro i
    have hh : u i ∈ D.sections := hspan ▸ Submodule.subset_span (Set.mem_range_self i)
    rw [map_mul,unif D hD]
    refine (mul_le_mul_of_nonneg_left (hh P) zero_le).trans ?_
    rw [← exp_add,neg_add_cancel,exp_zero]
  have hd' : ∑ P ∈ D.support, (D P).toNat = n := by
    have hd'' : ∑ P ∈ D.support, D P = (n : ℤ) := by
      simpa [Divisor.deg_eq_sum,Place.deg_eq_one] using hdeg
    apply Int.ofNat_injective
    change ((∑ P ∈ D.support, (D P).toNat : ℕ) : ℤ) = (n : ℤ)
    rw [Nat.cast_sum]
    exact (Finset.sum_congr rfl fun P _ => Int.toNat_of_nonneg (hD P)).trans hd''
  have hi : Function.Injective f := slope_inj D hD u hspan he hs c hind
  have hle : n ≤ p.degreeOf 1 := calc
    n = ∑ P ∈ D.support, (D P).toNat := hd'.symm
    _ ≤ ∑ P ∈ D.support, q.roots.count (f P) := Finset.sum_le_sum ht
    _ = ∑ a ∈ D.support.image f, q.roots.count a := by rw [Finset.sum_image hi.injOn]
    _ ≤ ∑ a ∈ D.support.image f ∪ q.roots.toFinset, q.roots.count a :=
      Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    _ = q.roots.card := Multiset.sum_count_eq_card (fun a ha =>
      Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ p.degreeOf 1 := top_deg p
  exact hp1.not_ge hle

end Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary
