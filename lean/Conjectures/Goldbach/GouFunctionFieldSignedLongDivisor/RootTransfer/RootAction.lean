import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Repeated

/-!
# Multisets of roots under powering

Powering is injective on the distinct roots of any invariant multiset.
On the quotient algebra, simple zeros are allowed. At every nonzero point
of a characteristic-zero field the order of vanishing is preserved.
-/

noncomputable section
open scoped Classical BigOperators
open Matrix Finset Polynomial

namespace RootTransfer

variable {K : Type} [Field K] {n m : ℕ}

def rootPoly (v : Fin n → K) := ∏ i, (X - C (v i))

theorem rootPoly_deg (v : Fin n → K) : (rootPoly v).IsMonicOfDegree n := by
  have hm (i : Fin n) (_ : i ∈ univ) : (X-C (v i)).Monic := monic_X_sub_C _
  unfold rootPoly
  exact ⟨by rw [natDegree_prod_of_monic _ _ hm]; simp,monic_prod_of_monic _ _ hm⟩

theorem rootPoly_roots (v : Fin n → K) :
    (rootPoly v).roots = univ.val.map v := by
  rw [rootPoly,roots_prod _ _ (rootPoly_deg v).monic.ne_zero]
  simp only [roots_X_sub_C,Multiset.bind_singleton]

theorem rootPoly_eval (v : Fin n → K) (i : Fin n) : (rootPoly v).eval (v i) = 0 := by
  rw [rootPoly,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

theorem rootPoly_mult (v : Fin n → K) (a : K) :
    rootMultiplicity a (rootPoly v) = (univ.filter fun i => a = v i).card := by
  rw [← count_roots,rootPoly_roots,Multiset.count_map,← Finset.filter_val,card_val]

theorem rootPoly_comp (v : Fin n → K) (m : ℕ) :
    rootPoly v ∣ (rootPoly (fun i => v i ^ m)).comp (X^m) := by
  rw [rootPoly,rootPoly,Polynomial.prod_comp]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => dvd_iff_isRoot.mpr ?_
  simp [IsRoot]

def oneZero (v : Fin n → K) : Prop := ∀ i j, v i = 0 → v j = 0 → i = j

def separates (v : Fin n → K) (m : ℕ) : Prop :=
  ∀ i j, v i ^ m = v j ^ m → v i = v j

theorem oneZero_iff (v : Fin n → K) :
    oneZero v ↔ rootMultiplicity 0 (rootPoly v) ≤ 1 := by
  rw [rootPoly_mult,Finset.card_le_one]
  simp only [mem_filter,mem_univ,true_and,oneZero]
  constructor
  · exact fun h i hi j hj => h i j hi.symm hj.symm
  · exact fun h i j hi hj => h i hi.symm j hj.symm

theorem oneZero.pow {v : Fin n → K} (h : oneZero v) (m : ℕ) :
    oneZero (fun i => v i ^ m) :=
  fun i j hi hj => h i j (eq_zero_of_pow_eq_zero hi) (eq_zero_of_pow_eq_zero hj)

theorem zero_twice {v : Fin n → K} (h : ¬oneZero v) : 2 ≤ n ∧ doubleAt (rootPoly v) 0 := by
  have hm := lt_of_not_ge (mt (oneZero_iff v).mpr h)
  refine ⟨?_,(one_lt_rootMultiplicity_iff_isRoot (rootPoly_deg v).monic.ne_zero).mp hm⟩
  rw [rootPoly_mult] at hm
  exact Nat.le_trans hm ((card_le_univ _).trans (Fintype.card_fin n).le)

theorem separates_mult {v : Fin n → K} (hs : separates v m) (i : Fin n) :
    rootMultiplicity (v i ^ m) (rootPoly (fun j => v j ^ m)) =
      rootMultiplicity (v i) (rootPoly v) := by
  rw [rootPoly_mult,rootPoly_mult]
  congr 1
  exact filter_congr fun j _ => ⟨hs i j,fun h => congrArg (· ^ m) h⟩

theorem separates_of_perm {v : Fin n → K} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, v (σ i) = v i ^ m) : separates v m := by
  let S := univ.image v
  have hi : S.image (· ^ m) = S := by
    ext a
    simp only [S,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨b,⟨i,rfl⟩,rfl⟩
      exact ⟨σ i,hσ i⟩
    · rintro ⟨i,rfl⟩
      exact ⟨v (σ.symm i),⟨_,rfl⟩,by rw [← hσ,σ.apply_symm_apply]⟩
  have hin := Finset.card_image_iff.mp (congrArg Finset.card hi)
  exact fun i j => hin (mem_image_of_mem v (mem_univ i)) (mem_image_of_mem v (mem_univ j))

theorem rootPoly_perm (v : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    rootPoly (v ∘ σ) = rootPoly v :=
  Equiv.prod_comp σ (fun i => X - C (v i))

theorem rootPoly_fix {v : Fin n → K} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, v (σ i) = v i ^ m) : rootPoly (fun i => v i ^ m) = rootPoly v := by
  rw [← show v ∘ σ = fun i => v i ^ m from funext hσ,rootPoly_perm]

theorem mult_pow_aux {P : K[X]} (hP : P ≠ 0) (a : K) (r : ℕ) :
    rootMultiplicity a (P ^ r) = r * rootMultiplicity a P := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero r hP) hP),ih,Nat.succ_mul]

theorem comp_ne_zero {P : K[X]} (hP : P ≠ 0) (hm : m ≠ 0) :
    P.comp (X^m) ≠ 0 := by
  intro h
  have he := congrArg natDegree (((comp_eq_zero_iff.mp h).resolve_left hP).2)
  exact hm (by simpa only [natDegree_C,natDegree_X_pow] using he)

variable [CharZero K]

theorem mult_powered {P : K[X]} (hP : P ≠ 0) {a : K} (ha : a ≠ 0) (hm : m ≠ 0) :
    rootMultiplicity a (P.comp (X^m)) = rootMultiplicity (a^m) P := by
  let B := X ^ m - C (a^m)
  have hB : B ≠ 0 := by
    intro h
    have := congrArg natDegree h
    exact hm (by simpa only [B,natDegree_X_pow_sub_C,natDegree_zero] using this)
  have h1 : rootMultiplicity a B = 1 := by
    have h : B.IsRoot a := by simp [B,IsRoot]
    have h0 : ¬B.derivative.IsRoot a := by
      unfold B
      rw [IsRoot,map_sub,derivative_C,sub_zero,derivative_X_pow]
      simp [hm,ha]
    have hp := (rootMultiplicity_pos hB).mpr h
    have hl : ¬1 < rootMultiplicity a B :=
      fun h' => h0 ((one_lt_rootMultiplicity_iff_isRoot hB).mp h').2
    omega
  obtain ⟨R,he,hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP (a^m)
  have hr : ¬(R.comp (X^m)).IsRoot a := by
    simpa [IsRoot,eval_comp] using mt dvd_iff_isRoot.mpr hR
  have he' : P.comp (X^m) = B ^ rootMultiplicity (a^m) P * R.comp (X^m) := by
    conv_lhs => rw [he,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  have hn := comp_ne_zero hP hm
  rw [he'] at hn ⊢
  rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero hr,mult_pow_aux hB,h1,mul_one,add_zero]

theorem pullback_dvd {v : Fin n → K} (hs : separates v m) (hz : oneZero v)
    (hm : m ≠ 0) {P : K[X]} (hP : P ≠ 0) (hd : rootPoly v ∣ P.comp (X^m)) :
    rootPoly (fun i => v i ^ m) ∣ P := by
  have hsp : (rootPoly (fun i => v i ^ m)).Splits :=
    Splits.prod fun i _ => Splits.X_sub_C _
  rw [hsp.dvd_iff_roots_le_roots (rootPoly_deg _).monic.ne_zero hP,Multiset.le_iff_count]
  intro a
  by_cases ha : a ∈ (rootPoly (fun i => v i ^ m)).roots
  · rw [rootPoly_roots,Multiset.mem_map] at ha
    obtain ⟨i,_,rfl⟩ := ha
    rw [count_roots,count_roots,separates_mult hs]
    by_cases hi : v i = 0
    · rw [hi,zero_pow hm]
      apply ((oneZero_iff v).mp hz).trans
      apply (rootMultiplicity_pos hP).mpr
      have he := eval_eq_zero_of_dvd_of_eval_eq_zero hd (rootPoly_eval v i)
      simpa [IsRoot,eval_comp,hi,hm] using he
    · rw [← mult_powered hP hi hm]
      exact rootMultiplicity_le_rootMultiplicity_of_dvd (comp_ne_zero hP hm) hd _
  · rw [Multiset.count_eq_zero_of_notMem ha]
    exact Nat.zero_le _

theorem powerMap_unit {v : Fin n → K} (hs : separates v m) (hz : oneZero v)
    (hm : m ≠ 0) : IsUnit (powerMap n (rootPoly v) m).det := by
  rw [isUnit_iff_ne_zero,Ne,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨x,hx,he⟩
  replace he := congrArg vecPoly he
  rw [powerMap_apply (rootPoly_deg v),vecPoly_zero,
    modByMonic_eq_zero_iff_dvd (rootPoly_deg v).monic] at he
  have hne : vecPoly x ≠ 0 := fun h => hx (vecPoly_inj (h.trans vecPoly_zero.symm))
  have hl := degree_le_of_dvd (pullback_dvd hs hz hm hne he) hne
  rw [degree_eq_natDegree (rootPoly_deg _).monic.ne_zero,(rootPoly_deg _).natDegree_eq] at hl
  exact (vecPoly_deg x).not_ge hl

theorem repeated_det {v : Fin n → K} {σ : Equiv.Perm (Fin n)}
    (hm : 3 ≤ m) (hσ : ∀ i, v (σ i) = v i ^ m) (hz : oneZero v)
    (hn : ¬ Function.Injective v) :
    (powerMap n (rootPoly v) m - diffMap n (rootPoly v) m).det = 0 := by
  let S := (univ.image v).filter (fun a => 1 < rootMultiplicity a (rootPoly v))
  have hi := separates_of_perm hσ
  have hmem (i : Fin n) : v i ∈ S ↔ 1 < rootMultiplicity (v i) (rootPoly v) :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),h⟩⟩
  have hinj : Set.InjOn (fun a : K => a ^ m) ↑S := by
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact hi i j
  apply det_sub_zero (rootPoly_deg v) hm (S:=S)
  · by_contra h
    apply hn
    intro i j he
    have hl : rootMultiplicity (v i) (rootPoly v) ≤ 1 :=
      le_of_not_gt fun hi' => h ⟨_,(hmem i).mpr hi'⟩
    rw [rootPoly_mult,card_le_one_iff] at hl
    exact hl (by simp) (by simp [he])
  · intro a ha
    obtain ⟨_,hr⟩ := mem_filter.mp ha
    refine ⟨?_,(one_lt_rootMultiplicity_iff_isRoot (rootPoly_deg _).monic.ne_zero).mp hr⟩
    rintro rfl
    exact hr.not_ge ((oneZero_iff v).mp hz)
  · apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injOn hinj).ge
    rw [image_subset_iff]
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    have he := separates_mult hi i
    rw [rootPoly_fix hσ] at he
    rw [← hσ,hmem,hσ,he]
    exact (hmem i).mp ha

end RootTransfer
