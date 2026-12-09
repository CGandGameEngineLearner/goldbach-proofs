import B23ShoulderRecords
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.NatDivisors

/-! Exact enumeration of the normalized Möbius terms used at the shoulder. -/
namespace B23ShoulderEnumeration

open Finset B23ShoulderSigned B23ShoulderRecords
open scoped BigOperators Classical
noncomputable section

def indexedProd (J : Finset ℕ) (f : ℕ → ℕ) : ℕ := ∏ i ∈ J, f i

def mobiusPrefix (U a : ℕ) : ℝ :=
  ∑ d ∈ a.divisors.filter (fun d => d ≤ U), -μ d

theorem shortWeight_eq_prefix (U a : ℕ) (ha : a ≠ 1) :
    shortWeight U a = mobiusPrefix U a := by
  rw [shortWeight_eq_neg_prefix U a ha, mobiusPrefix, sum_neg_distrib]
  rfl

private theorem divisor_sum_mul {a b : ℕ} (h : a.Coprime b) (F : ℕ → ℝ) :
    (∑ d ∈ (a*b).divisors, F d) =
      ∑ s ∈ a.divisors, ∑ t ∈ b.divisors, F (s*t) := by
  rw [h.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun x : ℕ × ℕ => F (x.1*x.2))).trans (sum_product _ _ _)

theorem prefix_mul_coprime {a b U : ℕ} (hc : a.Coprime b) :
    mobiusPrefix U (a*b) =
      ∑ s ∈ a.divisors, μ s * mobiusPrefix (U/s) b := by
  unfold mobiusPrefix
  rw [sum_filter, divisor_sum_mul hc]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hst := (hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hs)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors ht)
  have hcut : s*t ≤ U ↔ t ≤ U/s := by
    rw [mul_comm, Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hs)]
  by_cases hle : t ≤ U/s
  · simp only [ite_eq_left hle, ite_eq_left (hcut.mpr hle), complement_sign hst.symm, mul_neg,
      mul_comm (μ t) (μ s)]
  · simp only [ite_eq_right hle, ite_eq_right (fun h => hle (hcut.mp h)), mul_zero]

theorem prod_pos_marks {α : ℝ} {n : ℕ} {J : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i ∈ J, eligible α n i (f i)) : 0 < indexedProd J f :=
  prod_pos fun i hi => (hf i hi).1.pos

private theorem marks_image_inj {α : ℝ} {n : ℕ} {J : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i ∈ J, eligible α n i (f i)) : Set.InjOn f J :=
  fun i hi j hj h => eligible_unique_index (h ▸ hf i hi) (hf j hj)

theorem indexedProd_dvd {a : ℕ} {J : Finset ℕ} {f : ℕ → ℕ}
    (hI : Set.InjOn f J) (hf : ∀ i ∈ J, f i ∈ a.primeFactors) : indexedProd J f ∣ a := by
  unfold indexedProd
  rw [← prod_image (f := fun p : ℕ => p) hI]
  exact (prod_dvd_prod_of_subset _ _ _ (image_subset_iff.mpr hf)).trans (Nat.prod_primeFactors_dvd a)

theorem primeFactors_indexedProd {J : Finset ℕ} {f : ℕ → ℕ}
    (hI : Set.InjOn f J) (hf : ∀ i ∈ J, (f i).Prime) :
    (indexedProd J f).primeFactors = J.image f := by
  unfold indexedProd
  rw [← prod_image (f := fun p : ℕ => p) hI]
  exact Nat.primeFactors_prod (fun _ hp => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hf i hi)

private theorem indexedProd_squarefree {a : ℕ} {J : Finset ℕ} {f : ℕ → ℕ}
    (hI : Set.InjOn f J) (hf : ∀ i ∈ J, f i ∈ a.primeFactors) : Squarefree (indexedProd J f) := by
  unfold indexedProd
  rw [← prod_image (f := fun p : ℕ => p) hI]
  exact (Nat.squarefree_prod_primeFactors a).squarefree_of_dvd
    (prod_dvd_prod_of_subset _ _ _ (image_subset_iff.mpr hf))

theorem indexedProd_coprime_quotient {a : ℕ} (ha : 0 < a) {J : Finset ℕ} {f : ℕ → ℕ}
    (hI : Set.InjOn f J) (hf : ∀ i ∈ J, f i ∈ a.primeFactors)
    (hsq : ∀ i ∈ J, ¬(f i)^2 ∣ a) :
    (indexedProd J f).Coprime (a/indexedProd J f) := by
  by_contra hbad
  have hd := indexedProd_dvd hI hf
  obtain ⟨p,hp,hP,haP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hP,(Nat.pos_of_dvd_of_pos hd ha).ne'⟩
  rw [primeFactors_indexedProd hI (fun i hi => Nat.prime_of_mem_primeFactors (hf i hi))] at hmem
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
  apply hsq i hi
  rw [pow_two, ← Nat.mul_div_cancel' hd]
  exact mul_dvd_mul hP haP

/-- Enumerate the divisors of a marked product by subsets of the original
mark indices, so the sign exponent counts indices rather than prime values. -/
theorem sum_indexedProd_divisors {a : ℕ} {J : Finset ℕ} {f : ℕ → ℕ}
    (hI : Set.InjOn f J) (hf : ∀ i ∈ J, f i ∈ a.primeFactors) (F : ℕ → ℝ) :
    (∑ d ∈ (indexedProd J f).divisors, F d) = ∑ T ∈ J.powerset, F (indexedProd T f) := by
  have hsf := indexedProd_squarefree hI hf
  have hpf : (indexedProd J f).primeFactors = J.image f :=
    primeFactors_indexedProd hI (fun i hi => Nat.prime_of_mem_primeFactors (hf i hi))
  symm
  apply sum_nbij (fun T => indexedProd T f)
  · intro T hT
    have h := mem_powerset.mp hT
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ h, hsf.ne_zero⟩
  · intro S hS T hT hProd
    have hS' := mem_powerset.mp hS
    have hT' := mem_powerset.mp hT
    have he := congrArg Nat.primeFactors hProd
    rw [primeFactors_indexedProd (hI.mono hS') (fun i hi => Nat.prime_of_mem_primeFactors (hf i (hS' hi))),
      primeFactors_indexedProd (hI.mono hT') (fun i hi => Nat.prime_of_mem_primeFactors (hf i (hT' hi)))] at he
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,hij⟩ := mem_image.mp (he ▸ mem_image_of_mem f hi)
      exact (hI (hT' hj) (hS' hi) hij) ▸ hj
    · intro hi
      obtain ⟨j,hj,hij⟩ := mem_image.mp (he.symm ▸ mem_image_of_mem f hi)
      exact (hI (hS' hj) (hT' hi) hij) ▸ hj
  · intro d hd
    have hsub := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hsf.ne_zero
    rw [hpf] at hsub
    let T := J.filter (fun i => f i ∈ d.primeFactors)
    have hT : T ⊆ J := filter_subset _ _
    have he : T.image f = d.primeFactors := by
      ext p
      constructor
      · rintro hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hi).2
      · intro hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (hsub hp)
        exact mem_image_of_mem f (mem_filter.mpr ⟨hi,hp⟩)
    refine ⟨T, mem_powerset.mpr hT,?_⟩
    change (∏ i ∈ T, f i) = d
    rw [← prod_image (f := fun p : ℕ => p) (hI.mono hT), he,
      Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
  · simp

theorem μ_indexedProd {a : ℕ} {J : Finset ℕ} {f : ℕ → ℕ}
    (hI : Set.InjOn f J) (hf : ∀ i ∈ J, f i ∈ a.primeFactors) :
    μ (indexedProd J f) = (-1 : ℝ)^J.card := by
  have hsf := indexedProd_squarefree hI hf
  have hprime (p : ℕ) (hp : p∈J.image f) : p.Prime := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact Nat.prime_of_mem_primeFactors (hf i hi)
  have hw := ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hsf
  rw [primeFactors_indexedProd hI (fun i hi => Nat.prime_of_mem_primeFactors (hf i hi))] at hw
  unfold μ
  rw [← hw,Int.cast_prod]
  calc
    _ = ∏ p ∈ J.image f, (-1 : ℝ) := prod_congr rfl
      (fun p hp => by simp [ArithmeticFunction.moebius_apply_prime (hprime p hp)])
    _ = _ := by rw [prod_const,card_image_of_injOn hI]

theorem prefix_over_all_subsets {U a : ℕ} (ha : 0 < a) {J : Finset ℕ} {f : ℕ → ℕ}
    (hI : Set.InjOn f J) (hf : ∀ i ∈ J, f i ∈ a.primeFactors)
    (hsq : ∀ i ∈ J, ¬(f i)^2 ∣ a) :
    mobiusPrefix U a =
      ∑ T ∈ J.powerset, (-1:ℝ)^T.card * mobiusPrefix (U/indexedProd T f) (a/indexedProd J f) := by
  have hDiv := indexedProd_dvd hI hf
  have hCo := indexedProd_coprime_quotient ha hI hf hsq
  calc
    _ = mobiusPrefix U (indexedProd J f*(a/indexedProd J f)) := by rw [Nat.mul_div_cancel' hDiv]
    _ = ∑ d ∈ (indexedProd J f).divisors, μ d * mobiusPrefix (U/d) (a/indexedProd J f) :=
      prefix_mul_coprime hCo
    _ = ∑ T ∈ J.powerset, μ (indexedProd T f) *
        mobiusPrefix (U/indexedProd T f) (a/indexedProd J f) := sum_indexedProd_divisors hI hf _
    _ = _ := by
      apply sum_congr rfl
      intro T hT
      have h := mem_powerset.mp hT
      rw [μ_indexedProd (hI.mono h) (fun i hi => hf i (h hi))]

def marks (α : ℝ) (n a i : ℕ) : Finset ℕ :=
  a.primeFactors.filter (eligible α n i)

abbrev Choice (α : ℝ) (n a : ℕ) (J : Finset ℕ) :=
  (i : J) → marks α n a i

def markAt {α : ℝ} {n a : ℕ} {J : Finset ℕ} (f : Choice α n a J) (i : ℕ) : ℕ :=
  if hi : i∈J then f ⟨i,hi⟩ else 1

theorem markAt_eligible {α : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : Choice α n a J) {i : ℕ} (hi : i∈J) :
    markAt f i ∈ a.primeFactors ∧ eligible α n i (markAt f i) := by
  have hm := (f ⟨i,hi⟩).property
  simpa only [marks,mem_filter,markAt,dite_eq_left hi] using hm

def multiplicity (α : ℝ) (n a : ℕ) (J : Finset ℕ) : ℕ :=
  ∏ i ∈ J, markCount α n i a

theorem choice_card (α : ℝ) (n a : ℕ) (J : Finset ℕ) :
    Fintype.card (Choice α n a J) = multiplicity α n a J := by
  classical
  rw [Fintype.card_pi]
  calc
    _ = ∏ i : J, (marks α n a i).card :=
      prod_congr rfl (fun i _ => Fintype.card_coe (marks α n a i))
    _ = _ := Finset.prod_coe_sort (s := J) (f := fun i : ℕ => (marks α n a i).card)

theorem choice_nonempty {α : ℝ} {n a : ℕ} {J : Finset ℕ}
    (h : ∀ i ∈ J, (marks α n a i).Nonempty) : Nonempty (Choice α n a J) :=
  ⟨fun i => ⟨(h i i.2).choose,(h i i.2).choose_spec⟩⟩

theorem shortWeight_over_all_mark_choices {α : ℝ} {n a : ℕ} {J : Finset ℕ}
    (ha : 1 < a) (h : ∀ i ∈ J, (marks α n a i).Nonempty)
    (hsq : ∀ i ∈ J, ∀ p ∈ marks α n a i, ¬p^2 ∣ a) :
    shortWeight (cutoff n) a =
      ∑ f : Choice α n a J, ((multiplicity α n a J : ℕ):ℝ)⁻¹ *
        ∑ T ∈ J.powerset, (-1:ℝ)^T.card *
          mobiusPrefix (cutoff n/indexedProd T (markAt f)) (a/indexedProd J (markAt f)) := by
  classical
  have hm : multiplicity α n a J ≠ 0 := by
    rw [← choice_card]
    exact (Fintype.card_pos_iff.mpr (choice_nonempty h)).ne'
  have hf (f : Choice α n a J) :
      (∑ T ∈ J.powerset, (-1:ℝ)^T.card *
          mobiusPrefix (cutoff n/indexedProd T (markAt f)) (a/indexedProd J (markAt f))) =
        mobiusPrefix (cutoff n) a := by
    symm
    apply prefix_over_all_subsets (Nat.zero_lt_of_lt ha)
      (marks_image_inj (fun i hi => (markAt_eligible f hi).2))
      (fun i hi => (markAt_eligible f hi).1)
    exact fun i hi => hsq i hi _ (mem_filter.mpr (markAt_eligible f hi))
  simp_rw [hf, shortWeight_eq_prefix _ _ (ne_of_gt ha)]
  rw [sum_const,card_univ,choice_card,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hm),one_mul]

def smooth (Z s : ℕ) : Prop := ∀ p ∈ s.primeFactors, p ≤ Z
def rough (Z m : ℕ) : Prop := ∀ p ∈ m.primeFactors, Z < p

theorem smooth_rough_exists (Z : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ s m : ℕ, 0 < s ∧ 0 < m ∧ d=s*m ∧ smooth Z s ∧ rough Z m := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h : d=1
    · subst d
      exact ⟨1,1,by decide,by decide,rfl,by simp [smooth],by simp [rough]⟩
    · obtain ⟨p,hp,t,rfl⟩ := Nat.exists_prime_and_dvd h
      have ht : 0 < t := Nat.pos_of_ne_zero (fun he => by simp [he] at hd)
      obtain ⟨s,m,hs,hm,ht',hS,hM⟩ := ih t
        ((one_mul t).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt ht)) ht
      by_cases hZ : p ≤ Z
      · refine ⟨p*s,m,Nat.mul_pos hp.pos hs,hm,by rw [ht',mul_assoc],?_,hM⟩
        intro r hr
        rw [Nat.primeFactors_mul hp.ne_zero hs.ne',hp.primeFactors] at hr
        exact (mem_union.mp hr).elim (fun hr => mem_singleton.mp hr ▸ hZ) (hS r)
      · refine ⟨s,p*m,hs,Nat.mul_pos hp.pos hm,by rw [ht',mul_left_comm],hS,?_⟩
        intro r hr
        rw [Nat.primeFactors_mul hp.ne_zero hm.ne',hp.primeFactors] at hr
        exact (mem_union.mp hr).elim (fun hr => mem_singleton.mp hr ▸ lt_of_not_ge hZ) (hM r)

theorem smooth_rough_coprime {Z s m : ℕ} (hs : 0 < s) (hm : 0 < m)
    (hS : smooth Z s) (hM : rough Z m) : s.Coprime m := by
  by_contra h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show s.gcd m ≠ 1 from h)
  have h₁ := hS p (Nat.mem_primeFactors.mpr ⟨hp,hd.trans (Nat.gcd_dvd_left _ _),hs.ne'⟩)
  have h₂ := hM p (Nat.mem_primeFactors.mpr ⟨hp,hd.trans (Nat.gcd_dvd_right _ _),hm.ne'⟩)
  exact h₂.not_ge h₁

theorem smooth_rough_unique {Z s m s' m' : ℕ}
    (hs : 0 < s) (hm : 0 < m) (hs' : 0 < s') (hm' : 0 < m')
    (hS : smooth Z s) (hM : rough Z m) (hS' : smooth Z s') (hM' : rough Z m')
    (he : s*m=s'*m') : s=s' ∧ m=m' := by
  have h₁ : s ∣ s' := (smooth_rough_coprime hs hm' hS hM').dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right s m)
  have h₂ : s' ∣ s := (smooth_rough_coprime hs' hm hS' hM).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right s' m')
  have h := Nat.dvd_antisymm h₁ h₂
  exact ⟨h,Nat.eq_of_mul_eq_mul_left hs (h.symm ▸ he)⟩

def rightDivisors (Z U b : ℕ) : Finset (ℕ × ℕ) :=
  (b.divisors ×ˢ b.divisors).filter (fun d =>
    smooth Z d.1 ∧ rough Z d.2 ∧ d.1*d.2∣b ∧ U<d.1*d.2)

theorem rightDivisors_spec {Z U b : ℕ} {d : ℕ × ℕ} (hd : d ∈ rightDivisors Z U b) :
    0 < d.1 ∧ 0 < d.2 ∧ smooth Z d.1 ∧ rough Z d.2 ∧ d.1*d.2∣b ∧ U<d.1*d.2 := by
  obtain ⟨⟨hs,hm⟩,hS,hM,hdvd,hcut⟩ := (mem_filter.mp hd).imp_left mem_product.mp
  exact ⟨Nat.pos_of_mem_divisors hs,Nat.pos_of_mem_divisors hm,hS,hM,hdvd,hcut⟩

theorem shortWeight_right_expansion (Z U b : ℕ) (hb : 0 < b) :
    shortWeight U b = ∑ d ∈ rightDivisors Z U b, μ d.1*μ d.2 := by
  unfold shortWeight
  symm
  apply sum_nbij (fun d : ℕ × ℕ => d.1*d.2)
  · intro d hd
    obtain ⟨_,_,_,_,hD,hC⟩ := rightDivisors_spec hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hD,hb.ne'⟩,hC⟩
  · intro s hs t ht he
    obtain ⟨hs₁,hs₂,hsS,hsM,_,_⟩ := rightDivisors_spec hs
    obtain ⟨ht₁,ht₂,htS,htM,_,_⟩ := rightDivisors_spec ht
    exact Prod.ext (smooth_rough_unique hs₁ hs₂ ht₁ ht₂ hsS hsM htS htM he).1
      (smooth_rough_unique hs₁ hs₂ ht₁ ht₂ hsS hsM htS htM he).2
  · intro d hd
    obtain ⟨⟨hdb,_⟩,hcut⟩ := (mem_filter.mp hd).imp_left Nat.mem_divisors.mp
    obtain ⟨s,m,_,_,he,hs,hm⟩ := smooth_rough_exists Z (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
    have hsm : s*m∣b := he ▸ hdb
    refine ⟨(s,m),mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right s m).trans hsm,hb.ne'⟩,
        Nat.mem_divisors.mpr ⟨(dvd_mul_left m s).trans hsm,hb.ne'⟩⟩,hs,hm,hsm,he ▸ hcut⟩,he.symm⟩
  · intro d hd
    obtain ⟨hs,hm,hS,hM,_,_⟩ := rightDivisors_spec hd
    exact (mul_comm _ _).trans (complement_sign (smooth_rough_coprime hs hm hS hM).symm).symm

theorem active_class (J T : Finset ℕ) (k : ℕ) (h : 2*k ≤ J.card) :
    ∃ K ⊆ J, K.card=k ∧ (K⊆T ∨ Disjoint K T) := by
  by_cases hi : k ≤ (J∩T).card
  · obtain ⟨K,hK,hc⟩ := exists_subset_card_eq hi
    exact ⟨K,hK.trans inter_subset_left,hc,Or.inl (hK.trans inter_subset_right)⟩
  · have hj : k ≤ (J\T).card := by
      have hc := card_sdiff_add_card_inter J T
      omega
    obtain ⟨K,hK,hc⟩ := exists_subset_card_eq hj
    exact ⟨K,hK.trans sdiff_subset,hc,Or.inr (disjoint_left.mpr fun i hi => (mem_sdiff.mp (hK hi)).2)⟩

def pattern (J T : Finset ℕ) (k : ℕ) : Pattern :=
  let K := if h : 2*k ≤ J.card then (active_class J T k h).choose else ∅
  ⟨J,K,T,decide (K⊆T)⟩

theorem pattern_spec {J T : Finset ℕ} {k : ℕ} (h : 2*k ≤ J.card) :
    (pattern J T k).active ⊆ J ∧ (pattern J T k).active.card=k ∧
      (if (pattern J T k).activeSide then (pattern J T k).active⊆T else
        Disjoint (pattern J T k).active T) := by
  have hc := (active_class J T k h).choose_spec
  unfold pattern
  simp only [dite_eq_left h, decide_eq_true_eq]
  refine ⟨hc.1,hc.2.1,?_⟩
  split
  · assumption
  · exact hc.2.2.resolve_left (by assumption)

def markedIndices (α : ℝ) (n a : ℕ) : Finset ℕ :=
  (range ⌊(1/2-α/4)*Real.log (Real.log (n:ℝ))/Real.log 2⌋₊).filter
    (fun i => (marks α n a i).Nonempty)

def admissible (J : Finset ℕ) (k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ J ∧ S.card=2*k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → i+3 ≤ j

def chosen (α : ℝ) (k n a : ℕ) : Finset ℕ :=
  if h : ∃ S, admissible (markedIndices α n a) k S then h.choose else ∅

theorem chosen_admissible {α : ℝ} {k n a : ℕ} (ha : 0 < a)
    (hm : marked α k n a) :
    admissible (markedIndices α n a) k (chosen α k n a) := by
  have h : ∃ S, admissible (markedIndices α n a) k S := by
    obtain ⟨S,hS,hc,hsep⟩ := hm
    refine ⟨S,?_,hc,hsep⟩
    intro i hi
    obtain ⟨ht,p,hp,hpn,hd,hlo,hhi⟩ := hS i hi
    exact mem_filter.mpr ⟨mem_range.mpr ht,
      ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,ha.ne'⟩,hp,hpn,hlo,hhi⟩⟩⟩
  simpa only [chosen,dite_eq_left h] using h.choose_spec

def leftAtoms (α : ℝ) (k n a : ℕ) :=
  let J := chosen α k n a
  (univ : Finset (Choice α n a J)).sigma fun f =>
    J.powerset.sigma fun T =>
      (a/indexedProd J (markAt f)).divisors.filter
        (fun h => indexedProd T (markAt f)*h ≤ cutoff n)

def leftTerm (α : ℝ) (k n a p : ℕ) (_f : Choice α n a (chosen α k n a))
    (T : Finset ℕ) (h : ℕ) : ℝ :=
  ((multiplicity α n a (chosen α k n a):ℕ):ℝ)⁻¹ *
    ((-1:ℝ)^T.card * -μ h) * ArithmeticFunction.vonMangoldt p

theorem left_atoms_sum {α : ℝ} {k n a p : ℕ}
    (ha : 1 < a) (hm : marked α k n a)
    (hsq : ∀ i ∈ chosen α k n a, ∀ r ∈ marks α n a i, ¬r^2 ∣ a) :
    (∑ t ∈ leftAtoms α k n a, leftTerm α k n a p t.1 t.2.1 t.2.2) =
      shortWeight (cutoff n) a * ArithmeticFunction.vonMangoldt p := by
  let J := chosen α k n a
  have hJ := (chosen_admissible (Nat.zero_lt_of_lt ha) hm).1
  have hNE (i : ℕ) (hi : i∈J) := (mem_filter.mp (hJ hi)).2
  rw [shortWeight_over_all_mark_choices (J := J) ha hNE hsq,sum_mul]
  unfold leftAtoms
  simp only [sum_sigma]
  apply sum_congr rfl
  intro f _
  rw [mul_assoc, sum_mul, mul_sum]
  apply sum_congr rfl
  intro T hT
  have hT' := mem_powerset.mp hT
  have hp : 0 < indexedProd T (markAt f) :=
    prod_pos_marks (fun i hi => (markAt_eligible f (hT' hi)).2)
  have htest (d : ℕ) :
      indexedProd T (markAt f)*d ≤ cutoff n ↔ d ≤ cutoff n/indexedProd T (markAt f) := by
    rw [mul_comm,Nat.le_div_iff_mul_le hp]
  unfold mobiusPrefix
  simp only [htest,leftTerm,mul_sum,sum_mul]
  apply sum_congr rfl
  intro d _
  ring

def rightTerm (p : ℕ) (d : ℕ × ℕ) : ℝ :=
  μ d.1*μ d.2*ArithmeticFunction.vonMangoldt p

theorem right_atoms_sum (Z U b p : ℕ) (hb : 0 < b) :
    (∑ d ∈ rightDivisors Z U b, rightTerm p d) =
      shortWeight U b * ArithmeticFunction.vonMangoldt p := by
  rw [shortWeight_right_expansion Z U b hb, sum_mul]
  rfl

abbrev LeftAtom (α : ℝ) (k n a : ℕ) := Σ _ : Choice α n a (chosen α k n a), Σ _ : Finset ℕ, ℕ

abbrev PairAtom (α : ℝ) (k n : ℕ) := Σ r : Row × Row,
  (LeftAtom α k n r.1.1 × (ℕ × ℕ))

def pairAtoms (α : ℝ) (k n : ℕ) (rows : Finset (Row × Row)) : Finset (PairAtom α k n) :=
  rows.sigma fun r =>
    leftAtoms α k n r.1.1 ×ˢ rightDivisors ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊ (cutoff n) r.2.1

def atomWeight (α : ℝ) (k n : ℕ) (t : PairAtom α k n) : ℂ :=
  ((leftTerm α k n t.1.1.1 t.1.1.2 t.2.1.1 t.2.1.2.1 t.2.1.2.2 *
    rightTerm t.1.2.2 t.2.2 : ℝ) : ℂ)

theorem all_pair_atoms_sum (α : ℝ) (k n : ℕ) (S : Finset (Row × Row))
    (F : Row × Row → ℂ)
    (hS : ∀ r ∈ S, 1 < r.1.1 ∧ marked α k n r.1.1 ∧ 0 < r.2.1 ∧
      ∀ i ∈ chosen α k n r.1.1, ∀ p ∈ marks α n r.1.1 i, ¬p^2∣r.1.1) :
    (∑ t ∈ pairAtoms α k n S, atomWeight α k n t * F t.1) =
      ∑ r ∈ S, rowWeight (cutoff n) r.1 * rowWeight (cutoff n) r.2 * F r := by
  unfold pairAtoms
  rw [sum_sigma]
  apply sum_congr rfl
  intro r hr
  obtain ⟨ha,hmark,hb,hsq⟩ := hS r hr
  let A := leftAtoms α k n r.1.1
  let D := rightDivisors ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊ (cutoff n) r.2.1
  let w (t : LeftAtom α k n r.1.1) := leftTerm α k n r.1.1 r.1.2 t.1 t.2.1 t.2.2
  let v (d : ℕ × ℕ) := rightTerm r.2.2 d
  rw [sum_product]
  change (∑ t ∈ A, ∑ d ∈ D, (((w t*v d : ℝ):ℂ)*F r)) = _
  calc
    _ = (((∑ t ∈ A, w t)*(∑ d ∈ D, v d) : ℝ):ℂ)*F r := by
      simp only [Complex.ofReal_mul, Complex.ofReal_sum, sum_mul, mul_sum]
      exact sum_comm
    _ = _ := by
      have hA : ∑ t ∈ A, w t =
          shortWeight (cutoff n) r.1.1 * ArithmeticFunction.vonMangoldt r.1.2 :=
        left_atoms_sum ha hmark hsq
      have hD : ∑ d ∈ D, v d =
          shortWeight (cutoff n) r.2.1 * ArithmeticFunction.vonMangoldt r.2.2 :=
        right_atoms_sum _ _ _ _ hb
      rw [hA,hD,Complex.ofReal_mul]
      rfl

def atomPattern {α : ℝ} {k n : ℕ} (t : PairAtom α k n) : Pattern :=
  pattern (chosen α k n t.1.1.1) t.2.1.2.1 k

def atomRecord {α : ℝ} {k n : ℕ} (t : PairAtom α k n) : Record :=
  let P := atomPattern t
  let f := markAt t.2.1.1
  ofOriginal t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 (indexedProd P.active f)
    (indexedProd (P.selected \ P.active) f) (indexedProd (P.inCutoff \ P.active) f)
    t.2.1.2.2 t.2.2.1 t.2.2.2

theorem atomRecord_properties {α : ℝ} {k n : ℕ} {S : Finset (Row × Row)}
    {t : PairAtom α k n} (ht : t∈pairAtoms α k n S)
    (ha : 0 < t.1.1.1) (hp : 0 < t.1.1.2) (hℓ : 0 < t.1.2.2)
    (hM : marked α k n t.1.1.1) :
    let z := atomRecord t
    z.Positive ∧ z.a=t.1.1.1 ∧ z.b=t.1.2.1 ∧ z.c=t.2.2.1*t.2.2.2 ∧
      z.d (atomPattern t) ≤ cutoff n ∧ cutoff n < z.c := by
  intro z
  let J := chosen α k n t.1.1.1
  let T := t.2.1.2.1
  let P := atomPattern t
  let f := markAt t.2.1.1
  have hj : 2*k ≤ J.card := (chosen_admissible ha hM).2.1.ge
  obtain ⟨hK,_,hclass⟩ := pattern_spec (T := T) hj
  change P.active ⊆ J at hK
  have hmem := (mem_product.mp (mem_sigma.mp ht).2)
  obtain ⟨_,hf⟩ := mem_sigma.mp hmem.1
  obtain ⟨hT,hh⟩ := mem_sigma.mp hf
  have hTJ : T ⊆ J := mem_powerset.mp hT
  have hCut := (mem_filter.mp hh).2
  have hh₀ := Nat.pos_of_mem_divisors (mem_filter.mp hh).1
  obtain ⟨hs,hm,_,_,hD,hC⟩ := rightDivisors_spec hmem.2
  have he (i : ℕ) (hi : i∈J) := markAt_eligible t.2.1.1 hi
  have hpos {R : Finset ℕ} (hR : R⊆J) : 0 < indexedProd R f :=
    prod_pos_marks (fun i hi => (he i (hR hi)).2)
  have hu : indexedProd P.active f ∣ t.1.1.1 :=
    indexedProd_dvd (marks_image_inj (fun i hi => (he i (hK hi)).2)) (fun i hi => (he i (hK hi)).1)
  obtain ⟨ha',hb',hc'⟩ := original_roundtrip (p := t.1.1.2) (ℓ := t.1.2.2)
    (inactive := indexedProd (P.selected \ P.active) f)
    (cut := indexedProd (P.inCutoff \ P.active) f) (h := t.2.1.2.2) hu hD
  have hL : 0 < t.1.1.1/indexedProd P.active f :=
    Nat.div_pos (Nat.le_of_dvd ha hu) (hpos hK)
  have hb : 0 < t.1.2.1 := Nat.pos_of_ne_zero
    (Nat.mem_divisors.mp (mem_product.mp (mem_filter.mp hmem.2).1).1).2
  have hR : 0 < t.1.2.1/(t.2.2.1*t.2.2.2) :=
    Nat.div_pos (Nat.le_of_dvd hb hD) (Nat.mul_pos hs hm)
  have hPositive : z.Positive :=
    ⟨hpos hK,hm,hL,hp,hpos sdiff_subset,hpos (sdiff_subset.trans hTJ),hh₀,hs,hR,hℓ⟩
  have hde := truncated_divisor_preserved P z f rfl rfl hclass
  exact ⟨hPositive,ha',hb',hc',hde.symm ▸ hCut,hc'.symm ▸ hC⟩

theorem atomRecord_weight {α : ℝ} {k n : ℕ} {S : Finset (Row × Row)}
    {t : PairAtom α k n} (ht : t∈pairAtoms α k n S)
    (ha : 0 < t.1.1.1) (hp : 0 < t.1.1.2) (hℓ : 0 < t.1.2.2)
    (hM : marked α k n t.1.1.1) (hsq : ¬largeSquare α n (atomRecord t)) :
    signedWeight α n (atomPattern t) (atomRecord t) = atomWeight α k n t := by
  let P := atomPattern t
  let z := atomRecord t
  obtain ⟨hz,ha',_,hc',_,_⟩ := atomRecord_properties ht ha hp hℓ hM
  have hJ : P.active ⊆ chosen α k n t.1.1.1 :=
    (pattern_spec (T := t.2.1.2.1) (chosen_admissible ha hM).2.1.ge).1
  have hf (i : ℕ) (hi : i∈P.active) : eligible α n i (markAt t.2.1.1 i) :=
    (markAt_eligible t.2.1.1 (hJ hi)).2
  have hs := rightDivisors_spec (mem_product.mp (mem_sigma.mp ht).2).2
  have hcop := smooth_rough_coprime hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  rw [reindex_signed_weight hz (markAt t.2.1.1) hf rfl hsq hcop.symm,ha',hc',complement_sign hcop.symm]
  simp only [atomWeight,leftTerm,rightTerm,multiplicity,atomPattern,pattern,atomRecord,ofOriginal]
  rw [show P.selected=chosen α k n t.1.1.1 from rfl, show P.inCutoff=t.2.1.2.1 from rfl]
  push_cast
  ring

/-- Group the actual signed atoms by their canonical mode. Retain the original
row functional, so this equality can be used with the fixed target phase. -/
theorem across_patterns (α : ℝ) (k n : ℕ) (S : Finset (Row × Row))
    (F : Row × Row → ℂ)
    (hS : ∀ r ∈ S, 1 < r.1.1 ∧ marked α k n r.1.1 ∧ 0 < r.2.1 ∧
      ∀ i ∈ chosen α k n r.1.1, ∀ p ∈ marks α n r.1.1 i, ¬p^2∣r.1.1) :
    let A := pairAtoms α k n S
    (∑ P ∈ A.image atomPattern, ∑ t ∈ A.filter (fun t => atomPattern t=P),
      atomWeight α k n t * F t.1) =
      ∑ r ∈ S, rowWeight (cutoff n) r.1 * rowWeight (cutoff n) r.2 * F r := by
  intro A
  calc
    _ = ∑ t ∈ A, atomWeight α k n t*F t.1 :=
      sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem _ ht) _
    _ = _ := all_pair_atoms_sum α k n S F hS

theorem atomRecord_inj_same_pattern {α : ℝ} {k n : ℕ} {S : Finset (Row × Row)}
    {t w : PairAtom α k n} (ht : t∈pairAtoms α k n S) (hw : w∈pairAtoms α k n S)
    (hS : ∀ r ∈ S, 0 < r.1.1 ∧ 0 < r.1.2 ∧ 0 < r.2.2 ∧ marked α k n r.1.1)
    (hP : atomPattern t = atomPattern w) (hZ : atomRecord t = atomRecord w) : t=w := by
  obtain ⟨hta,htp,htℓ,htM⟩ := hS t.1 (mem_sigma.mp ht).1
  obtain ⟨hwa,hwp,hwℓ,hwM⟩ := hS w.1 (mem_sigma.mp hw).1
  obtain ⟨_,hta',htb',_⟩ := atomRecord_properties ht hta htp htℓ htM
  obtain ⟨_,hwa',hwb',_⟩ := atomRecord_properties hw hwa hwp hwℓ hwM
  have hr : t.1=w.1 := Prod.ext
    (Prod.ext (hta'.symm.trans ((congrArg Record.a hZ).trans hwa')) (congrArg Record.leftPrime hZ))
    (Prod.ext (htb'.symm.trans ((congrArg Record.b hZ).trans hwb')) (congrArg Record.rightPrime hZ))
  rcases t with ⟨r,⟨⟨f,⟨T,h⟩⟩,d⟩⟩
  rcases w with ⟨r',⟨⟨g,⟨V,h'⟩⟩,d'⟩⟩
  change r=r' at hr
  subst r'
  have hTV : T=V := congrArg Pattern.inCutoff hP
  subst V
  let J := chosen α k n r.1.1
  let P := pattern J T k
  have hJ : P.active ⊆ J :=
    (pattern_spec (T := T) (chosen_admissible hta htM).2.1.ge).1
  have hu : indexedProd P.active (markAt f)=indexedProd P.active (markAt g) :=
    congrArg Record.activeProduct hZ
  have hi : indexedProd (J\P.active) (markAt f)=indexedProd (J\P.active) (markAt g) :=
    congrArg Record.inactiveProduct hZ
  have ha₁ := recover_selected_primes P.active (markAt f) (markAt g)
    (fun i hi => (markAt_eligible f (hJ hi)).2) (fun i hi => (markAt_eligible g (hJ hi)).2) hu
  have ha₂ := recover_selected_primes (J\P.active) (markAt f) (markAt g)
    (fun i hi => (markAt_eligible f ((mem_sdiff.mp hi).1)).2)
    (fun i hi => (markAt_eligible g ((mem_sdiff.mp hi).1)).2) hi
  have hfg : f=g := by
    funext i
    apply Subtype.ext
    have he : markAt f i=markAt g i := by
      by_cases h : i.1∈P.active
      · exact ha₁ i h
      · exact ha₂ i (mem_sdiff.mpr ⟨i.2,h⟩)
    simpa only [markAt,dite_eq_left i.2] using he
  have hh : h=h' := congrArg Record.shortDivisor hZ
  have hd : d=d' := Prod.ext (congrArg Record.smoothDivisor hZ) (congrArg Record.roughDivisor hZ)
  subst g
  subst h'
  subst d'
  rfl

def poolByPattern {α : ℝ} {k n : ℕ} (A : Finset (PairAtom α k n)) (P : Pattern) : Finset Record :=
  (A.filter (fun t => atomPattern t=P)).image atomRecord

theorem sum_poolByPattern (α : ℝ) (k n : ℕ) (S : Finset (Row × Row)) (P : Pattern)
    (hS : ∀ r ∈ S, 0 < r.1.1 ∧ 0 < r.1.2 ∧ 0 < r.2.2 ∧ marked α k n r.1.1)
    (hSquare : ∀ t ∈ pairAtoms α k n S, ¬largeSquare α n (atomRecord t)) :
    (∑ z ∈ poolByPattern (pairAtoms α k n S) P, signedWeight α n P z) =
      ∑ t ∈ (pairAtoms α k n S).filter (fun t => atomPattern t=P), atomWeight α k n t := by
  unfold poolByPattern
  rw [sum_image]
  · apply sum_congr rfl
    intro t ht
    obtain ⟨ht',hP⟩ := mem_filter.mp ht
    obtain ⟨ha,hp,hℓ,hM⟩ := hS t.1 (mem_sigma.mp ht').1
    rw [← hP]
    exact atomRecord_weight ht' ha hp hℓ hM (hSquare t ht')
  · intro t ht w hw he
    obtain ⟨ht',hT⟩ := mem_filter.mp ht
    obtain ⟨hw',hW⟩ := mem_filter.mp hw
    exact atomRecord_inj_same_pattern ht' hw' hS (hT.trans hW.symm) he

theorem across_pattern_record_pools (α : ℝ) (k n : ℕ) (S : Finset (Row × Row))
    (hS : ∀ r ∈ S, 1 < r.1.1 ∧ marked α k n r.1.1 ∧ 0 < r.2.1 ∧
      ∀ i ∈ chosen α k n r.1.1, ∀ p ∈ marks α n r.1.1 i, ¬p^2∣r.1.1)
    (hPrime : ∀ r ∈ S, 0 < r.1.2 ∧ 0 < r.2.2)
    (hSquare : ∀ t ∈ pairAtoms α k n S, ¬largeSquare α n (atomRecord t)) :
    let A := pairAtoms α k n S
    (∑ P ∈ A.image atomPattern, ∑ z ∈ poolByPattern A P, signedWeight α n P z) =
      ∑ r ∈ S, rowWeight (cutoff n) r.1 * rowWeight (cutoff n) r.2 := by
  intro A
  have hpos (r : Row × Row) (hr : r∈S) :
      0 < r.1.1 ∧ 0 < r.1.2 ∧ 0 < r.2.2 ∧ marked α k n r.1.1 :=
    ⟨Nat.zero_lt_of_lt (hS r hr).1,(hPrime r hr).1,(hPrime r hr).2,(hS r hr).2.1⟩
  simp_rw [show ∀ P, (∑ z ∈ poolByPattern A P, signedWeight α n P z) =
    ∑ t ∈ A.filter (fun t => atomPattern t=P), atomWeight α k n t from
      fun P => sum_poolByPattern α k n S P hpos hSquare]
  simpa only [mul_one] using across_patterns α k n S (fun _ => 1) hS

def rowLargeSquare (α : ℝ) (n a : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ Real.exp ((Real.log (n:ℝ))^(α/8)) < p ∧ p^2∣a

def markedWindowPairs (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n i j : ℕ) : Finset (Row × Row) :=
  ((rows n L.1 L.2 (cutoff n)) ×ˢ (rows n R.1 R.2 (cutoff n))).filter
    (fun r => window L.1 L.2 i r.1.1 ∧ window R.1 R.2 j r.2.1 ∧
      r.1.2.Prime ∧ r.2.2.Prime ∧ physical r.1+physical r.2=n ∧
      marked α k n r.1.1 ∧ ¬rowLargeSquare α n r.1.1 ∧
      (dir = .reversed → ¬marked α k n r.2.1))

def originalMarkPairs (dir : Direction) (α : ℝ) (k n i j : ℕ) : Finset (Row × Row) :=
  markedWindowPairs dir (dir.first (Q n)) (dir.second (Q n)) α k n i j

theorem markedWindowPairs_size_and_signs {dir : Direction} {L R : ℕ × ℕ} {α : ℝ}
    {k n i j : ℕ} {r : Row × Row}
    (hLo : 1 ≤ L.1) (hr : r∈markedWindowPairs dir L R α k n i j) :
    (1 < r.1.1 ∧ marked α k n r.1.1 ∧ 0 < r.2.1 ∧
      ∀ i ∈ chosen α k n r.1.1, ∀ p ∈ marks α n r.1.1 i, ¬p^2∣r.1.1) ∧
      (0 < r.1.2 ∧ 0 < r.2.2) := by
  obtain ⟨_,ha,hb,hp,hℓ,_,hm,hSq,_⟩ := mem_filter.mp hr
  refine ⟨⟨hLo.trans_lt ha.1,hm,Nat.zero_lt_of_lt hb.1,?_⟩,hp.pos,hℓ.pos⟩
  intro i _ p hp hd
  obtain ⟨_,he⟩ := mem_filter.mp hp
  have hlt : Real.exp ((Real.log (n:ℝ))^(α/8)) < (p:ℝ) :=
    (Real.exp_le_exp.mpr (le_mul_of_one_le_left
      (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))).trans_lt he.2.2.1
  exact hSq ⟨p,he.1,hlt,hd⟩

theorem markPairs_size_and_signs {dir : Direction} {α : ℝ} {k n i j : ℕ} {r : Row × Row}
    (hLo : 1 ≤ (dir.first (Q n)).1) (hr : r∈originalMarkPairs dir α k n i j) :
    (1 < r.1.1 ∧ marked α k n r.1.1 ∧ 0 < r.2.1 ∧
      ∀ i ∈ chosen α k n r.1.1, ∀ p ∈ marks α n r.1.1 i, ¬p^2∣r.1.1) ∧
      (0 < r.1.2 ∧ 0 < r.2.2) :=
  markedWindowPairs_size_and_signs hLo hr

/-- For either orientation of the original shoulder, enumeration by canonical
patterns preserves the marked fixed-target contribution with true weights. -/
theorem windows_marked_sum_across_modes (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n i j : ℕ)
    (hLo : 1 ≤ L.1) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped L i).1)
    (h₂ : 0 < (clipped L i).2)
    (h₃ : 0 < (clipped R j).1)
    (h₄ : 0 < (clipped R j).2) :
    let S := markedWindowPairs dir L R α k n i j
    let A := pairAtoms α k n S
    (∑ P ∈ A.image atomPattern, originalSum (poolByPattern A P) n P (boundsFor L R n i j) α) =
      ∑ r ∈ S, rowWeight (cutoff n) r.1 * rowWeight (cutoff n) r.2 := by
  intro S A
  have hsz (r : Row × Row) (hr : r∈S) := markedWindowPairs_size_and_signs hLo hr
  have hprops (t : PairAtom α k n) (ht : t ∈ A) := by
    have hr := (mem_sigma.mp ht).1
    obtain ⟨hsz₁,hsz₂⟩ := hsz t.1 hr
    exact atomRecord_properties ht (Nat.zero_lt_of_lt hsz₁.1) hsz₂.1 hsz₂.2 hsz₁.2.1
  have hSq (t : PairAtom α k n) (ht : t ∈ A) : ¬largeSquare α n (atomRecord t) := by
    have hr := (mem_sigma.mp ht).1
    have hr' := (mem_filter.mp hr).2
    intro h
    apply hr'.2.2.2.2.2.2.1
    simpa only [largeSquare,rowLargeSquare,(hprops t ht).2.1] using h
  have horig (P : Pattern) (z : Record) (hz : z∈poolByPattern A P) :
      original α n P (boundsFor L R n i j) z := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,hTP⟩ := mem_filter.mp ht
    have hr := (mem_sigma.mp ht).1
    obtain ⟨_,hA,hB,_,_,hEq,_,_,_⟩ := mem_filter.mp hr
    obtain ⟨hpos,ha,hb,_,hd,hc⟩ := hprops t ht
    refine ⟨?_,?_,hSq t ht⟩
    · rw [(atomRecord t).physical_decode.1,(atomRecord t).physical_decode.2,ha,hb]
      exact hEq
    · exact (sharp_eq_windows L R n i j P _ hpos hU h₁ h₂ h₃ h₄).mpr
        ⟨ha.symm ▸ hA,hb.symm ▸ hB,hTP ▸ hd,hc⟩
  simp_rw [originalSum, filter_true_of_mem (fun z hz => horig _ z hz)]
  exact across_pattern_record_pools α k n S (fun r hr => (hsz r hr).1)
    (fun r hr => (hsz r hr).2) hSq

theorem shoulder_marked_sum_across_modes (dir : Direction) (α : ℝ) (k n i j : ℕ)
    (hLo : 1 ≤ (dir.first (Q n)).1) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped (dir.first (Q n)) i).1)
    (h₂ : 0 < (clipped (dir.first (Q n)) i).2)
    (h₃ : 0 < (clipped (dir.second (Q n)) j).1)
    (h₄ : 0 < (clipped (dir.second (Q n)) j).2) :
    let S := originalMarkPairs dir α k n i j
    let A := pairAtoms α k n S
    (∑ P ∈ A.image atomPattern, originalSum (poolByPattern A P) n P (bounds dir n i j) α) =
      ∑ r ∈ S, rowWeight (cutoff n) r.1 * rowWeight (cutoff n) r.2 :=
  windows_marked_sum_across_modes dir _ _ α k n i j hLo hU h₁ h₂ h₃ h₄

theorem forward_pool_positive (dir : Direction) (α : ℝ) (k n i j : ℕ)
    (hLo : 1 ≤ (dir.first (Q n)).1) (hk : 1 ≤ k) (P : Pattern)
    {z : Record} (hz : z ∈ poolByPattern (pairAtoms α k n (originalMarkPairs dir α k n i j)) P) :
    z.Positive ∧ 2 ≤ z.activeProduct := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  obtain ⟨ht,hTP⟩ := mem_filter.mp ht
  have hr := (mem_sigma.mp ht).1
  obtain ⟨hsize,hpr⟩ := markPairs_size_and_signs hLo hr
  have ha := Nat.zero_lt_of_lt hsize.1
  have hMark := hsize.2.1
  have hj := (chosen_admissible ha hMark).2.1.ge
  let P' := atomPattern t
  obtain ⟨hK,hcard,_⟩ := pattern_spec (T := t.2.1.2.1) hj
  change P'.active ⊆ chosen α k n t.1.1.1 at hK
  change P'.active.card=k at hcard
  obtain ⟨b,hb⟩ := card_pos.mp (hcard.symm ▸ (show 0 < k by omega))
  have hprime := (markAt_eligible t.2.1.1 (hK hb)).2.1
  have hd : markAt t.2.1.1 b ∣ (atomRecord t).activeProduct :=
    dvd_prod_of_mem (markAt t.2.1.1) hb
  have hpos := (atomRecord_properties ht ha hpr.1 hpr.2 hMark).1
  exact ⟨hpos,hprime.two_le.trans (Nat.le_of_dvd hpos.u hd)⟩

/-- The forward pools now plug into the finite rectangle identity. For use in
the analytic estimate, they still need the reverse-completeness argument for
the independently generated product pools. -/
theorem shoulder_marked_sum_rectangles (dir : Direction) (α : ℝ) (k n i j : ℕ)
    (δ Cβ η σ E : ℝ)
    (hLo : 1 ≤ (dir.first (Q n)).1) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped (dir.first (Q n)) i).1)
    (h₂ : 0 < (clipped (dir.first (Q n)) i).2)
    (h₃ : 0 < (clipped (dir.second (Q n)) j).1)
    (h₄ : 0 < (clipped (dir.second (Q n)) j).2)
    (hk : 1 ≤ k) (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E) :
    let S := originalMarkPairs dir α k n i j
    let A := pairAtoms α k n S
    let T := bounds dir n i j
    (∑ r ∈ S, rowWeight (cutoff n) r.1 * rowWeight (cutoff n) r.2) =
      ∑ P ∈ A.image atomPattern,
        let pool := poolByPattern A P
        rectangleSum pool n P T α δ Cβ η E +
          ∑ z ∈ pool.filter (bad α n P T δ Cβ E), discrepancy pool n P T α δ Cβ η E z := by
  intro S A T
  rw [← shoulder_marked_sum_across_modes dir α k n i j hLo hU h₁ h₂ h₃ h₄]
  apply sum_congr rfl
  intro P _
  have h := signed_rectangle_reconstruction dir n i j P (poolByPattern A P)
    α δ Cβ η σ E hn hη hδ hσ hσδ hexp hE
    (fun _ hz => forward_pool_positive dir α k n i j hLo hk P hz)
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end
end B23ShoulderEnumeration
