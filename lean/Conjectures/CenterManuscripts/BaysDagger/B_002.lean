import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti

section BaysSec_11




 



















































 

public section

open FractionalIdeal Module
open scoped nonZeroDivisors

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] {ι : Type*}

 
theorem FractionalIdeal.exists_dual_finset (I : FractionalIdeal A⁰ K) (hI : I ≠ 0) :
    ∃ (s : Finset K) (a b : K → K), (∀ x ∈ s, a x ∈ I) ∧ (∀ x ∈ s, b x ∈ I⁻¹) ∧
      ∑ x ∈ s, a x * b x = 1 := by
  classical
  have h1 : (1 : K) ∈ (I * I⁻¹ : FractionalIdeal A⁰ K) := by
    rw [mul_inv_cancel₀ hI]
    exact (FractionalIdeal.mem_one_iff _).2 ⟨1, by simp⟩
  rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
    Submodule.mul_eq_span_mul_set, Submodule.mem_span_set] at h1
  obtain ⟨c, hc, hsum⟩ := h1
  have hmem : ∀ x ∈ c.support, ∃ p q : K, p ∈ I ∧ q ∈ I⁻¹ ∧ p * q = x := by
    intro x hx
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_mul.1 (hc hx)
    exact ⟨p, q, hp, hq, hpq⟩
  choose! p q hp hq hpq using hmem
  refine ⟨c.support, fun x ↦ c x • p x, q, fun x hx ↦ ?_, fun x hx ↦ hq x hx, ?_⟩
  · exact (I : Submodule A K).smul_mem _ (hp x hx)
  · rw [← hsum, Finsupp.sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [smul_mul_assoc, hpq x hx]


 
private theorem bp11_exists_split (M : Submodule A (ι → K)) (hM : M.FG)
    (f : (ι → K) →ₗ[K] K) (hf : ∃ m ∈ M, f m ≠ 0) :
    ∃ (y : ι → K) (𝔞 : FractionalIdeal A⁰ K), 𝔞 ≠ 0 ∧ f y = 1 ∧
      (∀ c ∈ 𝔞, c • y ∈ M) ∧ (∀ x ∈ M, f x ∈ 𝔞) := by
  classical
  set I₀ : Submodule A K := Submodule.map (f.restrictScalars A) M with hI₀
  have hI₀fg : I₀.FG := hM.map _
  set 𝔞 : FractionalIdeal A⁰ K := ⟨I₀, isFractional_of_fg hI₀fg⟩ with h𝔞
  have hmem𝔞 : ∀ z : K, z ∈ 𝔞 ↔ z ∈ I₀ := fun _ ↦ Iff.rfl
  have h𝔞ne : 𝔞 ≠ 0 := by
    obtain ⟨m, hm, hfm⟩ := hf
    intro h
    apply hfm
    have : f m ∈ 𝔞 := (hmem𝔞 _).2 ⟨m, hm, rfl⟩
    rw [h] at this
    simpa using this
  obtain ⟨s, a, b, ha, hb, hab⟩ := FractionalIdeal.exists_dual_finset 𝔞 h𝔞ne
  have hpre : ∀ x ∈ s, ∃ m ∈ M, f m = a x := fun x hx ↦ ha x hx
  choose! m hmM hfm using hpre
  refine ⟨∑ x ∈ s, b x • m x, 𝔞, h𝔞ne, ?_, ?_, fun x hx ↦ (hmem𝔞 _).2 ⟨x, hx, rfl⟩⟩
  · rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [← hab]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hfm x hx, mul_comm]
  · intro c hc
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun x hx ↦ ?_
    have hone : c * b x ∈ (1 : FractionalIdeal A⁰ K) := by
      rw [← mul_inv_cancel₀ h𝔞ne]
      exact FractionalIdeal.mul_mem_mul hc (hb x hx)
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1 hone
    rw [smul_smul, ← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ (hmM x hx)

omit [IsDedekindDomain A] in

 
theorem Submodule.exists_smul_mem_of_mem_span (M : Submodule A (ι → K)) {v : ι → K}
    (hv : v ∈ Submodule.span K (M : Set (ι → K))) : ∃ d : A⁰, (d : A) • v ∈ M := by
  classical
  set S : Submodule K (ι → K) :=
    { carrier := {w | ∃ d : A⁰, (d : A) • w ∈ M}
      , add_mem' := by
          rintro x y ⟨d, hd⟩ ⟨e, he⟩
          refine ⟨d * e, ?_⟩
          have : ((d * e : A⁰) : A) • (x + y)
              = (e : A) • ((d : A) • x) + (d : A) • ((e : A) • y) := by
            simp [smul_add, smul_smul, mul_comm]
          rw [this]
          exact M.add_mem (M.smul_mem _ hd) (M.smul_mem _ he)
      , zero_mem' := ⟨1, by simp⟩
      , smul_mem' := by
          rintro c x ⟨d, hd⟩
          obtain ⟨⟨r, q⟩, hrq⟩ := IsLocalization.surj (M := A⁰) (S := K) c
          refine ⟨q * d, ?_⟩
          have hc : c * (algebraMap A K (q : A)) = algebraMap A K r := hrq
          have : ((q * d : A⁰) : A) • (c • x) = r • ((d : A) • x) := by
            funext l
            rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
            simp only [Submonoid.coe_mul, smul_eq_mul, Algebra.smul_def, map_mul]
            rw [← hc]; ring
          rw [this]
          exact M.smul_mem _ hd } with hS
  have hMS : (M : Set (ι → K)) ⊆ (S : Set (ι → K)) := fun x hx ↦ ⟨1, by simpa using hx⟩
  exact (Submodule.span_le.2 hMS) hv

 
theorem Submodule.exists_pseudoBasis [Finite ι] : ∀ (k : ℕ) (M : Submodule A (ι → K)), M.FG →
    finrank K (Submodule.span K (M : Set (ι → K))) = k →
    ∃ (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal A⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧
      (∀ x, x ∈ M ↔ ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro k
  induction k with
  | zero =>
    intro M hM hk
    have hbot : Submodule.span K (M : Set (ι → K)) = ⊥ := Submodule.finrank_eq_zero.1 hk
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, linearIndependent_empty_type,
      fun i ↦ i.elim0, fun x ↦ ?_⟩
    constructor
    · intro hx
      refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
      have hx' : x ∈ Submodule.span K (M : Set (ι → K)) := Submodule.subset_span hx
      rw [hbot, Submodule.mem_bot] at hx'
      simp [hx']
    · rintro ⟨c, -, rfl⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact M.zero_mem
  | succ k ih =>
    intro M hM hk
    
    have hne : ∃ m ∈ M, m ≠ 0 := by
      by_contra h
      push Not at h
      have : Submodule.span K (M : Set (ι → K)) = ⊥ := Submodule.span_eq_bot.2 (fun x hx ↦ h x hx)
      rw [this] at hk
      simp at hk
    obtain ⟨m, hmM, hm0⟩ := hne
    obtain ⟨l, hl⟩ : ∃ l, m l ≠ 0 := by
      by_contra h
      push Not at h
      exact hm0 (baysFunext h)
    set f : (ι → K) →ₗ[K] K := LinearMap.proj l with hf
    obtain ⟨y₀, 𝔞₀, h𝔞₀, hfy₀, hsmul, hfM⟩ := bp11_exists_split M hM f ⟨m, hmM, hl⟩
    set M' : Submodule A (ι → K) := M ⊓ (LinearMap.ker f).restrictScalars A with hM'
    have hM'le : M' ≤ M := inf_le_left
    have hM'fg : M'.FG := by
      have hN : IsNoetherian A ↥M := isNoetherian_of_fg_of_noetherian M hM
      have h1 : (M'.comap M.subtype).FG := IsNoetherian.noetherian _
      have h2 : M' = Submodule.map M.subtype (M'.comap M.subtype) :=
        (Submodule.map_comap_eq_self (by simpa using hM'le)).symm
      rw [h2]
      exact h1.map _
    have hspanM' : Submodule.span K (M' : Set (ι → K))
        = Submodule.span K (M : Set (ι → K)) ⊓ LinearMap.ker f := by
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro x ⟨hxM, hxk⟩
        exact ⟨Submodule.subset_span hxM, hxk⟩
      · rintro v ⟨hv1, hv2⟩
        obtain ⟨d, hd⟩ := M.exists_smul_mem_of_mem_span hv1
        have hdK : (algebraMap A K (d : A)) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
        have hfv : f v = 0 := hv2
        have hdM' : ((d : A) • v) ∈ M' := by
          refine Submodule.mem_inf.2 ⟨hd, ?_⟩
          rw [Submodule.restrictScalars_mem, LinearMap.mem_ker,
            ← algebraMap_smul (R := A) K (d : A) v, map_smul, hfv, smul_zero]
        have hvv : v = (algebraMap A K (d : A))⁻¹ • ((d : A) • v) := by
          rw [← algebraMap_smul (R := A) K (d : A) v, inv_smul_smul₀ hdK]
        rw [hvv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hdM')
    have hrank' : finrank K (Submodule.span K (M' : Set (ι → K))) = k := by
      set W := Submodule.span K (M : Set (ι → K)) with hW
      set g : W →ₗ[K] K := f.domRestrict W with hg
      have hsurj : LinearMap.range g = ⊤ := by
        refine LinearMap.range_eq_top.2 ?_
        intro z
        refine ⟨(z / f m) • ⟨m, Submodule.subset_span hmM⟩, ?_⟩
        simp only [hg, LinearMap.domRestrict_apply, map_smul]
        have hfm : f m ≠ 0 := hl
        rw [smul_eq_mul, div_mul_cancel₀ _ hfm]
      have h1 := LinearMap.finrank_range_add_finrank_ker g
      rw [hsurj, finrank_top, Module.finrank_self] at h1
      have h2 : finrank K ↥(LinearMap.ker g) = k := by omega
      have hkerg : LinearMap.ker g = Submodule.comap W.subtype (LinearMap.ker f) := rfl
      have h3 : Submodule.map W.subtype (LinearMap.ker g) = W ⊓ LinearMap.ker f := by
        rw [hkerg]; exact Submodule.map_comap_subtype W (LinearMap.ker f)
      have h4 : finrank K ↥(Submodule.map W.subtype (LinearMap.ker g))
          = finrank K ↥(LinearMap.ker g) :=
        (Submodule.equivMapOfInjective W.subtype W.injective_subtype
          (LinearMap.ker g)).finrank_eq.symm
      rw [hspanM', ← h3, h4, h2]
    obtain ⟨y', 𝔞', hli', h𝔞', hchar'⟩ := ih M' hM'fg hrank'
    have hy'ker : ∀ i, f (y' i) = 0 := by
      intro i
      obtain ⟨a, ha, ha0⟩ : ∃ a ∈ 𝔞' i, a ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h𝔞' i (FractionalIdeal.eq_zero_iff.2 hcon)
      have hmem : a • y' i ∈ M' := by
        refine (hchar' _).2 ⟨Pi.single i a, fun j ↦ ?_, ?_⟩
        · rcases eq_or_ne j i with rfl | hj
          · simpa using ha
          · simp [hj, (𝔞' j).zero_mem]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [hj]
          · simp
      have : f (a • y' i) = 0 := hmem.2
      rw [map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left ha0
    have hy₀notin : y₀ ∉ Submodule.span K (Set.range y') := by
      intro hcon
      have hle : Submodule.span K (Set.range y') ≤ LinearMap.ker f :=
        Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hy'ker i)
      have : f y₀ = 0 := hle hcon
      rw [hfy₀] at this
      exact one_ne_zero this
    refine ⟨Fin.cons y₀ y', Fin.cons 𝔞₀ 𝔞', linearIndependent_finCons.2 ⟨hli', hy₀notin⟩,
      fun i ↦ Fin.cases h𝔞₀ h𝔞' i, fun x ↦ ?_⟩
    constructor
    · intro hx
      have hc₀ : f x ∈ 𝔞₀ := hfM x hx
      have hrest : x - (f x) • y₀ ∈ M' := by
        refine Submodule.mem_inf.2 ⟨M.sub_mem hx (hsmul _ hc₀), ?_⟩
        rw [Submodule.restrictScalars_mem, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
          hfy₀, mul_one, sub_self]
      obtain ⟨c', hc', heq⟩ := (hchar' _).1 hrest
      refine ⟨Fin.cons (f x) c', fun i ↦ Fin.cases hc₀ hc' i, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← heq]
      abel
    · rintro ⟨c, hc, rfl⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine M.add_mem (hsmul _ (by simpa using hc 0)) (hM'le ((hchar' _).2 ⟨fun i ↦ c i.succ,
        fun i ↦ by simpa using hc i.succ, rfl⟩))

omit [IsDedekindDomain A] in
 
private theorem bp11_mem_spanSingleton_mul_ {b : K} (hb : b ≠ 0) (I : FractionalIdeal A⁰ K) (z : K) :
    z ∈ FractionalIdeal.spanSingleton A⁰ b * I ↔ b⁻¹ * z ∈ I := by
  constructor
  · intro h
    have h2 : b⁻¹ * z ∈ FractionalIdeal.spanSingleton A⁰ b⁻¹ *
        (FractionalIdeal.spanSingleton A⁰ b * I) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb,
      map_one, one_mul] at h2
  · intro h
    have h2 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self A⁰ b) h
    rwa [mul_inv_cancel_left₀ hb] at h2

omit [IsDedekindDomain A] [IsFractionRing A K] in
 
private theorem bp11_exists_ne_zero_mem_ {I : FractionalIdeal A⁰ K} (hI : I ≠ 0) : ∃ a ∈ I, a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hI (FractionalIdeal.eq_zero_iff.2 hcon)

 
theorem Submodule.exists_pseudoBasis_mem [Finite ι] (k : ℕ) (M : Submodule A (ι → K)) (hM : M.FG)
    (hk : finrank K (Submodule.span K (M : Set (ι → K))) = k) :
    ∃ (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal A⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, y i ∈ M) ∧
      (∀ x, x ∈ M ↔ ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨y, 𝔞, hli, h𝔞, hchar⟩ := Submodule.exists_pseudoBasis k M hM hk
  choose a ha ha0 using fun i ↦ bp11_exists_ne_zero_mem_ (h𝔞 i)
  have hmem𝔞' : ∀ (i : Fin k) (z : K),
      z ∈ FractionalIdeal.spanSingleton A⁰ (a i)⁻¹ * 𝔞 i ↔ a i * z ∈ 𝔞 i := fun i z ↦ by
    rw [bp11_mem_spanSingleton_mul_ (inv_ne_zero (ha0 i)), inv_inv]
  refine ⟨fun i ↦ a i • y i, fun i ↦ FractionalIdeal.spanSingleton A⁰ (a i)⁻¹ * 𝔞 i,
    ?_, ?_, ?_, ?_⟩
  · exact hli.units_smul (fun i ↦ Units.mk0 (a i) (ha0 i))
  · intro i
    exact mul_ne_zero
      ((FractionalIdeal.spanSingleton_ne_zero_iff).2 (inv_ne_zero (ha0 i))) (h𝔞 i)
  · intro i
    refine (hchar _).2 ⟨Pi.single i (a i), fun j ↦ ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using ha j
      · simp [hj, (𝔞 j).zero_mem]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
  · intro x
    rw [hchar x]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ (a i)⁻¹ * c i, fun i ↦ ?_, ?_⟩
      · rw [hmem𝔞' i, mul_inv_cancel_left₀ (ha0 i)]
        exact hc i
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_smul]
        congr 1
        rw [mul_comm ((a i)⁻¹) (c i), mul_assoc, inv_mul_cancel₀ (ha0 i), mul_one]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ a i * c i, fun i ↦ (hmem𝔞' i _).1 (hc i), ?_⟩
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul, mul_comm]

end
end BaysSec_11

section BaysSec_12




 



































































 

public section

open MeasureTheory Measure Module Set

open scoped ENNReal Pointwise

namespace ZLattice

section Lattice

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]


 
private theorem bp12_measurableSet_add_lattice (M : Submodule ℤ G) [Countable M] {A : Set G}
    (hA : MeasurableSet A) : MeasurableSet (A + (M : Set G)) := by
  have h : A + (M : Set G) = ⋃ l : M, (fun x ↦ x - (l : G)) ⁻¹' A := by
    ext x
    simp only [Set.mem_add, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, l, hl, he⟩ ↦ ⟨⟨l, hl⟩, by simp only [← he]; simpa using ha⟩,
      fun ⟨l, hx⟩ ↦ ⟨x - (l : G), hx, l, l.2, by abel⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun l ↦ hA.preimage (measurable_id.sub_const _)

omit [MeasurableSpace G] [BorelSpace G] in
 
private theorem bp12_preimage_vadd_add_lattice (M : Submodule ℤ G) {Y : Set G} (g : M) :
    (fun x ↦ g +ᵥ x) ⁻¹' (Y + (M : Set G)) = Y + (M : Set G) := by
  ext x
  constructor
  · rintro ⟨a, ha, l, hl, he⟩
    have he' : a + l = (g : G) + x := he
    refine ⟨a, ha, l - (g : G), Submodule.sub_mem _ hl g.2, ?_⟩
    change a + (l - (g : G)) = x
    linear_combination (norm := abel) he'
  · rintro ⟨a, ha, l, hl, rfl⟩
    refine ⟨a, ha, (g : G) + l, Submodule.add_mem _ g.2 hl, ?_⟩
    change a + ((g : G) + l) = (g : G) + (a + l)
    abel

omit [MeasurableSpace G] [BorelSpace G] in
 
private theorem bp12_mem_add_lattice_iff (M : Submodule ℤ G) {A : Set G} {v : G} (hv : v ∈ M) (x : G) :
    v + x ∈ A + (M : Set G) ↔ x ∈ A + (M : Set G) := by
  constructor
  · rintro ⟨a, ha, l, hl, h⟩
    refine ⟨a, ha, l - v, Submodule.sub_mem _ hl hv, ?_⟩
    simp only at h ⊢
    linear_combination (norm := abel) h
  · rintro ⟨a, ha, l, hl, rfl⟩
    exact ⟨a, ha, v + l, Submodule.add_mem _ hv hl, by simp; abel⟩

omit [MeasurableSpace G] [BorelSpace G] in
 
private theorem bp12_existsUnique_of_eq {M N : Submodule ℤ G} (h : M = N) {F : Set G} {x : G}
    (hM : ∃! v : M, (v : G) + x ∈ F) : ∃! v : N, (v : G) + x ∈ F := by
  obtain ⟨u, hu, huq⟩ := hM
  refine ⟨⟨(u : G), h ▸ u.2⟩, hu, fun w hw ↦ ?_⟩
  have hwm : (w : G) ∈ M := h ▸ w.2
  have hwu : (⟨(w : G), hwm⟩ : M) = u := huq _ hw
  exact Subtype.ext (congrArg (fun z : M ↦ (z : G)) hwu)

end Lattice

section Descent

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]









 
theorem measure_inter_add_eq_of_separated (μ : Measure E) [μ.IsAddLeftInvariant]
    {Λ L : Submodule ℤ E} [Countable Λ] [Countable L] (hΛL : Λ ≤ L) {FΛ FL : Set E}
    (hΛ : ∀ x : E, ∃! v : Λ, (v : E) + x ∈ FΛ) (hL : ∀ x : E, ∃! v : L, (v : E) + x ∈ FL)
    (hmΛ : MeasurableSet FΛ) (hmL : MeasurableSet FL) (hfin : μ FL ≠ ⊤) {A : Set E}
    (hA : MeasurableSet A) (hsep : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ L → x - y ∈ Λ) :
    μ (FΛ ∩ (A + (Λ : Set E))) = μ (FL ∩ (A + (L : Set E))) := by
  have : VAddInvariantMeasure L E μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  set SΛ : Set E := A + (Λ : Set E) with hSΛ
  set SL : Set E := A + (L : Set E) with hSL
  have hsub : SΛ ⊆ SL := Set.add_subset_add_left fun l hl ↦ hΛL hl
  have hmSΛ : MeasurableSet SΛ := bp12_measurableSet_add_lattice Λ hA
  have hmSL : MeasurableSet SL := bp12_measurableSet_add_lattice L hA
  set D : Set E := (FΛ ∩ SΛ) ∪ (FL \ SL) with hD
  have hfd : IsAddFundamentalDomain L D μ := by
    refine IsAddFundamentalDomain.mk' ((hmΛ.inter hmSΛ).union (hmL.diff hmSL)).nullMeasurableSet
      fun x ↦ ?_
    by_cases hx : x ∈ SL
    · have hmemL : ∀ v : L, (v : E) + x ∈ SL := fun v ↦ (bp12_mem_add_lattice_iff L v.2 x).2 hx
      have hiff : ∀ y : E, y ∈ SL → (y ∈ D ↔ y ∈ FΛ ∩ SΛ) := fun y hy ↦ by
        simp only [hD, Set.mem_union, Set.mem_sdiff, hy, not_true_eq_false, and_false, or_false]
      have huniq2 : ∀ v v' : L, (v : E) + x ∈ FΛ ∩ SΛ → (v' : E) + x ∈ FΛ ∩ SΛ → v = v' := by
        intro v v' h1 h2
        obtain ⟨a₁, ha₁, c₁, hc₁, he₁⟩ := h1.2
        obtain ⟨a₂, ha₂, c₂, hc₂, he₂⟩ := h2.2
        have he₁' : a₁ + c₁ = (v : E) + x := he₁
        have he₂' : a₂ + c₂ = (v' : E) + x := he₂
        have hd1 : a₁ - a₂ = ((v : E) - (v' : E)) - (c₁ - c₂) := by
          linear_combination (norm := abel) he₁' - he₂'
        have hdiff : a₁ - a₂ ∈ L := by
          rw [hd1]
          exact Submodule.sub_mem _ (Submodule.sub_mem _ v.2 v'.2)
            (hΛL (Submodule.sub_mem _ hc₁ hc₂))
        have hs := hsep a₁ ha₁ a₂ ha₂ hdiff
        have hw : (v : E) - (v' : E) ∈ Λ := by
          have hd2 : (v : E) - (v' : E) = (a₁ - a₂) + (c₁ - c₂) := by
            linear_combination (norm := abel) he₂' - he₁'
          rw [hd2]
          exact Submodule.add_mem _ hs (Submodule.sub_mem _ hc₁ hc₂)
        obtain ⟨u', -, huq⟩ := hΛ ((v' : E) + x)
        have e1 : (⟨(v : E) - (v' : E), hw⟩ : Λ) = u' := by
          refine huq _ ?_
          change ((v : E) - (v' : E)) + ((v' : E) + x) ∈ FΛ
          rw [show ((v : E) - (v' : E)) + ((v' : E) + x) = (v : E) + x from by abel]
          exact h1.1
        have e2 : (0 : Λ) = u' := by
          refine huq _ ?_
          change ((0 : Λ) : E) + ((v' : E) + x) ∈ FΛ
          simpa using h2.1
        have h4 : (v : E) - (v' : E) = 0 := by
          have h5 := congrArg (fun z : Λ ↦ (z : E)) (e1.trans e2.symm)
          simpa using h5
        exact Subtype.ext (sub_eq_zero.1 h4)
      obtain ⟨a, ha, l, hl, hx'⟩ := hx
      have hx'' : a + l = x := hx'
      obtain ⟨u, hu, -⟩ := hΛ a
      have hex : ∃ v : L, (v : E) + x ∈ FΛ ∩ SΛ := by
        refine ⟨⟨(u : E) - l, Submodule.sub_mem _ (hΛL u.2) hl⟩, ?_⟩
        change ((u : E) - l) + x ∈ FΛ ∩ SΛ
        rw [show ((u : E) - l) + x = (u : E) + a from by rw [← hx'']; abel]
        exact ⟨hu, ⟨a, ha, (u : E), u.2, add_comm _ _⟩⟩
      obtain ⟨v₀, hv₀⟩ := hex
      exact ⟨v₀, (hiff _ (hmemL _)).2 hv₀, fun v hv ↦ huniq2 v v₀ ((hiff _ (hmemL v)).1 hv) hv₀⟩
    · have hmemL : ∀ v : L, (v : E) + x ∉ SL := fun v h ↦ hx ((bp12_mem_add_lattice_iff L v.2 x).1 h)
      have hiff : ∀ v : L, ((v : E) + x ∈ D ↔ (v : E) + x ∈ FL) := by
        intro v
        have h1 : (v : E) + x ∉ SΛ := fun h ↦ hmemL v (hsub h)
        rw [hD]
        simp only [Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h h1
          · exact h
        · exact fun h ↦ Or.inr ⟨h, hmemL v⟩
      obtain ⟨u, hu, huniq⟩ := hL x
      exact ⟨u, (hiff u).2 hu, fun v hv ↦ huniq v ((hiff v).1 hv)⟩
  have hdisj : Disjoint (FΛ ∩ SΛ) (FL \ SL) :=
    Set.disjoint_left.2 fun y hy hy' ↦ hy'.2 (hsub hy.2)
  have hunion : μ D = μ (FΛ ∩ SΛ) + μ (FL \ SL) := measure_union hdisj (hmL.diff hmSL)
  have hFL : μ FL = μ (FL ∩ SL) + μ (FL \ SL) := (measure_inter_add_sdiff FL hmSL).symm
  have hDeq : μ D = μ FL :=
    hfd.measure_eq (IsAddFundamentalDomain.mk' hmL.nullMeasurableSet hL)
  have hlt : μ (FL \ SL) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
  rw [hunion, hFL] at hDeq
  exact (ENNReal.add_left_inj hlt).mp hDeq

end Descent

section Product

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  [BorelSpace W] [FiniteDimensional ℝ W]

 
private instance bp12_countable_prod_bot (Λ : Submodule ℤ V) [Countable Λ] :
    Countable (Λ.prod (⊥ : Submodule ℤ W)) := by
  refine Function.Injective.countable
    (f := fun p : Λ.prod (⊥ : Submodule ℤ W) ↦ (⟨p.1.1, p.2.1⟩ : Λ)) ?_
  intro p q hpq
  have h1 : p.1.1 = q.1.1 := congrArg Subtype.val hpq
  have h2 : p.1.2 = 0 := p.2.2
  have h3 : q.1.2 = 0 := q.2.2
  exact Subtype.ext (Prod.ext h1 (h2.trans h3.symm))

omit [NormedSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] [NormedSpace ℝ W] [BorelSpace W]
  [FiniteDimensional ℝ W] in


 
theorem isAddFundamentalDomain_prod_univ (μV : Measure V) (μW : Measure W) (Λ : Submodule ℤ V)
    {F : Set V} (hF : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ F) (hFm : MeasurableSet F) :
    IsAddFundamentalDomain (Λ.prod (⊥ : Submodule ℤ W)) (F ×ˢ (univ : Set W)) (μV.prod μW) := by
  refine IsAddFundamentalDomain.mk' (hFm.prod MeasurableSet.univ).nullMeasurableSet fun x ↦ ?_
  obtain ⟨v, hv, hu⟩ := hF x.1
  refine ⟨⟨((v : V), 0), ⟨v.2, Submodule.zero_mem _⟩⟩, ⟨hv, mem_univ _⟩, ?_⟩
  rintro ⟨⟨w₁, w₂⟩, hw⟩ hmem
  have hw₂ : w₂ = 0 := by simpa using hw.2
  subst hw₂
  have hvw := hu ⟨w₁, hw.1⟩ hmem.1
  exact Subtype.ext (Prod.ext (congrArg (fun z : Λ ↦ (z : V)) hvw) rfl)

omit [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
 
private theorem bp12_preimage_prodMk_inter (Λ : Submodule ℤ V) (X : Set (V × W)) (z : W) {F : Set V} :
    (fun y ↦ (y, z)) ⁻¹' ((F ×ˢ (univ : Set W)) ∩
        (X + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W))))
      = F ∩ ({y | (y, z) ∈ X} + (Λ : Set V)) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
    Set.mem_add, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_bot]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, hp, l, ⟨hl₁, hl₂⟩, he⟩
    refine ⟨p.1, ?_, l.1, hl₁, ?_⟩
    · have hz : p.2 = z := by
        have := congrArg Prod.snd he
        simpa [hl₂] using this
      rwa [← hz]
    · have := congrArg Prod.fst he
      simpa using this
  · rintro ⟨a, ha, l, hl, he⟩
    exact ⟨(a, z), ha, (l, 0), ⟨hl, rfl⟩, by simp [he]⟩






 
theorem measure_inter_add_prod_eq_lintegral (μV : Measure V) [μV.IsAddHaarMeasure] (μW : Measure W)
    [μW.IsAddHaarMeasure] (Λ : Submodule ℤ V) [Countable Λ] {F : Set V} (hFm : MeasurableSet F)
    {X : Set (V × W)} (hX : MeasurableSet X) :
    (μV.prod μW) ((F ×ˢ (univ : Set W)) ∩ (X + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W))))
      = ∫⁻ z, μV (F ∩ ({y | (y, z) ∈ X} + (Λ : Set V))) ∂μW := by
  rw [Measure.prod_apply_symm ((hFm.prod MeasurableSet.univ).inter
    (bp12_measurableSet_add_lattice _ hX))]
  exact lintegral_congr fun z ↦ by rw [bp12_preimage_prodMk_inter Λ X z]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in


 
private theorem bp12_measure_inter_add_le (μ : Measure V) [μ.IsAddHaarMeasure] (Λ : Submodule ℤ V)
    [Countable Λ] {F : Set V} (hF : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ F) (hFm : MeasurableSet F)
    {X Y : Set V} (hY : MeasurableSet Y) {c : V} (hsub : ∀ y ∈ X, y + c ∈ Y) :
    μ (F ∩ (X + (Λ : Set V))) ≤ μ (F ∩ (Y + (Λ : Set V))) := by
  have : VAddInvariantMeasure Λ V μ := inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup V μ)
  set Fc : Set V := (fun y ↦ y + (-c)) ⁻¹' F with hFc
  have hFcm : MeasurableSet Fc := hFm.preimage (measurable_id.add_const _)
  have hFcfd : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ Fc := by
    intro x
    obtain ⟨u, hu, huq⟩ := hF (x + (-c))
    refine ⟨u, ?_, fun w hw ↦ huq w ?_⟩
    · change ((u : V) + x) + (-c) ∈ F
      rw [show ((u : V) + x) + (-c) = (u : V) + (x + (-c)) from by abel]
      exact hu
    · change (w : V) + (x + (-c)) ∈ F
      rw [show (w : V) + (x + (-c)) = ((w : V) + x) + (-c) from by abel]
      exact hw
  have hstep : μ (F ∩ (X + (Λ : Set V)))
      = μ (Fc ∩ ((fun y ↦ y + (-c)) ⁻¹' (X + (Λ : Set V)))) := by
    rw [hFc, ← Set.preimage_inter]
    exact (measure_preimage_add_right μ (-c) _).symm
  rw [hstep]
  have hsub' : (fun y ↦ y + (-c)) ⁻¹' (X + (Λ : Set V)) ⊆ Y + (Λ : Set V) := by
    rintro y ⟨a, ha, l, hl, he⟩
    refine ⟨a + c, hsub a ha, l, hl, ?_⟩
    simp only at he ⊢
    linear_combination (norm := abel) he
  refine le_trans (measure_mono (Set.inter_subset_inter_right _ hsub')) (le_of_eq ?_)
  have h1 : IsAddFundamentalDomain Λ F μ := IsAddFundamentalDomain.mk' hFm.nullMeasurableSet hF
  have h2 : IsAddFundamentalDomain Λ Fc μ :=
    IsAddFundamentalDomain.mk' hFcm.nullMeasurableSet hFcfd
  rw [Set.inter_comm Fc, Set.inter_comm F]
  exact h2.measure_set_eq h1 (bp12_measurableSet_add_lattice Λ hY) (bp12_preimage_vadd_add_lattice Λ)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W] in
 
private theorem bp12_slice_smul (A : Set (V × W)) {s : ℝ} (hs : s ≠ 0) (z : W) :
    {y | (y, s • z) ∈ s • A} = s • {y | (y, z) ∈ A} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
  constructor
  · rintro ⟨p, hp, he⟩
    have h₂ : s • p.2 = s • z := congrArg Prod.snd he
    have h₂' : p.2 = z := smul_right_injective W hs h₂
    exact ⟨p.1, by rwa [← h₂'], congrArg Prod.fst he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, z), hx, rfl⟩








 
theorem measure_inter_add_prod_smul_le (μV : Measure V) [μV.IsAddHaarMeasure] (μW : Measure W)
    [μW.IsAddHaarMeasure] (Λ : Submodule ℤ V) [Countable Λ] {F : Set V}
    (hF : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ F) (hFm : MeasurableSet F) {A : Set (V × W)}
    (hAm : MeasurableSet A) (hAc : Convex ℝ A) {s : ℝ} (hs : 1 ≤ s) :
    ENNReal.ofReal (s ^ finrank ℝ W) * (μV.prod μW)
        ((F ×ˢ (univ : Set W)) ∩ (A + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W)))) ≤
      (μV.prod μW) ((F ×ˢ (univ : Set W)) ∩
        ((s • A) + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W)))) := by
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le one_pos hs
  have hsAm : MeasurableSet (s • A) := hAm.const_smul₀ s
  rw [measure_inter_add_prod_eq_lintegral μV μW Λ hFm hAm,
    measure_inter_add_prod_eq_lintegral μV μW Λ hFm hsAm]
  set f : W → ℝ≥0∞ := fun z ↦ μV (F ∩ ({y | (y, z) ∈ s • A} + (Λ : Set V))) with hf
  have hsubst : ∫⁻ z, f z ∂μW = ENNReal.ofReal (s ^ finrank ℝ W) * ∫⁻ z, f (s • z) ∂μW := by
    have hne : s ≠ 0 := hs0.ne'
    have hmap : μW.map (fun z : W ↦ s • z) = ENNReal.ofReal |(s ^ finrank ℝ W)⁻¹| • μW :=
      map_addHaar_smul μW hne
    have h1 : ∫⁻ z, f z ∂(μW.map (fun z : W ↦ s • z)) = ∫⁻ z, f (s • z) ∂μW := by
      simpa using lintegral_map_equiv (μ := μW) f (MeasurableEquiv.smul₀ s hne)
    rw [hmap, lintegral_smul_measure,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s ^ finrank ℝ W)⁻¹)] at h1
    rw [← h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity)]
    simp
  rw [hsubst]
  refine mul_le_mul_right (lintegral_mono fun z ↦ ?_) _
  set X : Set V := {y | (y, z) ∈ A} with hX
  have hXm : MeasurableSet X := hAm.preimage measurable_prodMk_right
  have hXc : Convex ℝ X := by
    intro y₁ h₁ y₂ h₂ a b ha hb hab
    change (a • y₁ + b • y₂, z) ∈ A
    rw [show (a • y₁ + b • y₂, z) = a • (y₁, z) + b • (y₂, z) from
      Prod.ext rfl (show z = a • z + b • z by rw [← add_smul, hab, one_smul])]
    exact hAc h₁ h₂ ha hb hab
  have hfz : f (s • z) = μV (F ∩ ((s • X) + (Λ : Set V))) := by
    rw [hf]
    simp only
    rw [bp12_slice_smul A hs0.ne' z, ← hX]
  rw [hfz]
  rcases Set.eq_empty_or_nonempty X with hemp | ⟨y₀, hy₀⟩
  · rw [hemp, Set.empty_add, Set.smul_set_empty, Set.empty_add]
  · refine bp12_measure_inter_add_le μV Λ hF hFm (hXm.const_smul₀ s) (c := (s - 1) • y₀) ?_
    intro y hy
    rw [show y + (s - 1) • y₀ = s • (s⁻¹ • y + (1 - s⁻¹) • y₀) from by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, smul_smul,
        show s * (1 - s⁻¹) = s - 1 from by field_simp]]
    refine Set.smul_mem_smul_set (hXc hy hy₀ (by positivity) ?_ (by ring))
    simp only [sub_nonneg]
    rw [inv_le_one₀ hs0]
    exact hs

end Product

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
 
private theorem bp12_le_restrictScalars_span (Λ : Submodule ℤ E) :
    Λ ≤ (Submodule.span ℝ (Λ : Set E)).restrictScalars ℤ := fun _ hx ↦ Submodule.subset_span hx

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
 
private theorem bp12_span_comap_span_eq_top (Λ : Submodule ℤ E) :
    Submodule.span ℝ ((ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) :
      Set ↥(Submodule.span ℝ (Λ : Set E))) = ⊤ := by
  set V : Submodule ℝ E := Submodule.span ℝ (Λ : Set E) with hV
  have himg : V.subtype '' ((ZLattice.comap ℝ Λ V.subtype) : Set ↥V) = (Λ : Set E) := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
  have hmap : Submodule.map V.subtype
      (Submodule.span ℝ ((ZLattice.comap ℝ Λ V.subtype) : Set ↥V)) = V := by
    rw [Submodule.map_span, himg, ← hV]
  exact Submodule.map_injective_of_injective V.subtype_injective
    (hmap.trans (Submodule.map_subtype_top V).symm)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
 
private def bp12_comapSpanEquiv (Λ : Submodule ℤ E) :
    (ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) ≃ₗ[ℤ] Λ :=
  Submodule.comapSubtypeEquivOfLe (bp12_le_restrictScalars_span Λ)

omit [MeasurableSpace E] [BorelSpace E] in

 
theorem countable_of_discreteTopology (Λ : Submodule ℤ E) [DiscreteTopology Λ] : Countable Λ := by
  have hdisc : DiscreteTopology (ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) :=
    ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective
  have hzl : IsZLattice ℝ (ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) :=
    ⟨bp12_span_comap_span_eq_top Λ⟩
  exact Countable.of_equiv _ (bp12_comapSpanEquiv Λ).toEquiv









 
theorem exists_isAddFundamentalDomain_measure_smul_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    ∃ F : Set E, MeasurableSet F ∧ (∀ x : E, ∃! v : Λ, (v : E) + x ∈ F) ∧
      ∀ A : Set E, MeasurableSet A → Convex ℝ A → ∀ s : ℝ, 1 ≤ s →
        ENNReal.ofReal (s ^ (finrank ℝ E - finrank ℤ Λ)) * μ (F ∩ (A + (Λ : Set E))) ≤
          μ (F ∩ ((s • A) + (Λ : Set E))) := by
  have hcount : Countable Λ := countable_of_discreteTopology Λ
  set V : Submodule ℝ E := Submodule.span ℝ (Λ : Set E) with hV
  obtain ⟨W, hcompl⟩ := V.exists_isCompl
  set e : (↥V × ↥W) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl V W hcompl).toContinuousLinearEquiv with he
  have hea : ∀ p : ↥V × ↥W, e p = (p.1 : E) + (p.2 : E) := fun _ ↦ rfl
  set Λ' : Submodule ℤ ↥V := ZLattice.comap ℝ Λ V.subtype with hΛ'
  have hmemΛ' : ∀ y : ↥V, y ∈ Λ' ↔ (y : E) ∈ Λ := fun _ ↦ Iff.rfl
  have hΛV : ∀ v : E, v ∈ Λ → v ∈ V := fun _ hv ↦ Submodule.subset_span hv
  have hdisc : DiscreteTopology Λ' :=
    ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective
  have hzl : IsZLattice ℝ Λ' := ⟨bp12_span_comap_span_eq_top Λ⟩
  have hcount' : Countable Λ' := inferInstance
  
  have hmodfin : Module.Finite ℤ Λ' := ZLattice.module_finite ℝ Λ'
  have hfree : Module.Free ℤ Λ' := ZLattice.module_free ℝ Λ'
  set bZ : Basis (Module.Free.ChooseBasisIndex ℤ Λ') ℤ Λ' := Module.Free.chooseBasis ℤ Λ' with hbZ
  set bR : Basis (Module.Free.ChooseBasisIndex ℤ Λ') ℝ ↥V := bZ.ofZLatticeBasis ℝ Λ' with hbR
  set FV : Set ↥V := ZSpan.fundamentalDomain bR with hFVdef
  have hFVm : MeasurableSet FV := ZSpan.fundamentalDomain_measurableSet bR
  have hFVfd : ∀ y : ↥V, ∃! v : Λ', (v : ↥V) + y ∈ FV := fun y ↦
    bp12_existsUnique_of_eq (bZ.ofZLatticeBasis_span ℝ)
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain bR y)
  
  set F : Set E := e '' (FV ×ˢ (univ : Set ↥W)) with hFdef
  have hmemF : ∀ y : E, y ∈ F ↔ (e.symm y).1 ∈ FV := by
    intro y
    rw [hFdef]
    exact ⟨fun ⟨p, hp, hpy⟩ ↦ by simpa [← hpy] using hp.1,
      fun hy ↦ ⟨e.symm y, ⟨hy, Set.mem_univ _⟩, by simp⟩⟩
  have hFm : MeasurableSet F := by
    rw [show F = (e.symm : E → ↥V × ↥W) ⁻¹' (FV ×ˢ (univ : Set ↥W)) from by
      ext y; rw [hmemF y]; simp]
    exact (hFVm.prod MeasurableSet.univ).preimage e.symm.continuous.measurable
  have hπ : ∀ (v : Λ) (x : E),
      (e.symm ((v : E) + x)).1 = (⟨(v : E), hΛV _ v.2⟩ : ↥V) + (e.symm x).1 := by
    intro v x
    have hev : e.symm (v : E) = ((⟨(v : E), hΛV _ v.2⟩ : ↥V), (0 : ↥W)) := by
      refine e.injective ?_
      rw [ContinuousLinearEquiv.apply_symm_apply, hea]
      simp
    rw [map_add, hev]
    rfl
  have hFfd : ∀ x : E, ∃! v : Λ, (v : E) + x ∈ F := by
    intro x
    obtain ⟨u, hu, huq⟩ := hFVfd (e.symm x).1
    have huΛ : ((u : ↥V) : E) ∈ Λ := u.2
    refine ⟨⟨((u : ↥V) : E), huΛ⟩, ?_, ?_⟩
    · change ((u : ↥V) : E) + x ∈ F
      rw [hmemF, hπ ⟨((u : ↥V) : E), huΛ⟩ x,
        show (⟨((u : ↥V) : E), hΛV _ huΛ⟩ : ↥V) = (u : ↥V) from Subtype.ext rfl]
      exact hu
    · intro w hw
      have hw2 : (w : E) + x ∈ F := hw
      rw [hmemF, hπ w x] at hw2
      have hw' : (⟨⟨(w : E), hΛV _ w.2⟩, w.2⟩ : Λ') = u := huq _ hw2
      exact Subtype.ext (congrArg (fun z : Λ' ↦ ((z : ↥V) : E)) hw')
  refine ⟨F, hFm, hFfd, ?_⟩
  intro A hAm hAc s hs
  
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, ∀ S : Set E, MeasurableSet S →
      μ S = c * ((addHaar : Measure ↥V).prod (addHaar : Measure ↥W)) (e ⁻¹' S) := by
    set ν : Measure (↥V × ↥W) := μ.map e.symm with hν
    have hνHaar : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μ
    obtain ⟨c, hcν⟩ : ∃ c : ℝ≥0∞, ν = c • ((addHaar : Measure ↥V).prod (addHaar : Measure ↥W)) :=
      ⟨addHaarScalarFactor ν ((addHaar : Measure ↥V).prod (addHaar : Measure ↥W)),
        isAddLeftInvariant_eq_smul _ _⟩
    refine ⟨c, fun S hS ↦ ?_⟩
    have h1 : ν (e ⁻¹' S) = μ S := by
      rw [hν, Measure.map_apply e.symm.continuous.measurable
        (hS.preimage e.continuous.measurable)]
      congr 1
      ext y
      simp
    rw [← h1, hcν]
    simp
  
  have hpreadd : ∀ X Y : Set E, e ⁻¹' (X + Y) = (e ⁻¹' X) + (e ⁻¹' Y) := by
    intro X Y
    ext p
    simp only [Set.mem_preimage, Set.mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨e.symm x, by simpa using hx, e.symm y, by simpa using hy, ?_⟩
      rw [← map_add, hxy]
      exact e.symm_apply_apply p
    · rintro ⟨p₁, h₁, p₂, h₂, rfl⟩
      exact ⟨e p₁, h₁, e p₂, h₂, (map_add e p₁ p₂).symm⟩
  have hpresmul : ∀ (t : ℝ) (X : Set E), e ⁻¹' (t • X) = t • (e ⁻¹' X) := by
    intro t X
    ext p
    simp only [Set.mem_preimage, Set.mem_smul_set]
    constructor
    · rintro ⟨a, ha, hae⟩
      refine ⟨e.symm a, by simpa using ha, ?_⟩
      rw [← map_smul, hae]
      exact e.symm_apply_apply p
    · rintro ⟨q, hq, rfl⟩
      exact ⟨e q, hq, (map_smul e t q).symm⟩
  have hpreΛ : e ⁻¹' (Λ : Set E) = ((Λ'.prod (⊥ : Submodule ℤ ↥W)) : Set (↥V × ↥W)) := by
    ext p
    simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_bot, hea]
    constructor
    · intro hp
      have hpV : (p.1 : E) + (p.2 : E) ∈ V := hΛV _ hp
      have h2 : (p.2 : E) ∈ V := by
        rw [show (p.2 : E) = ((p.1 : E) + (p.2 : E)) - (p.1 : E) from by abel]
        exact Submodule.sub_mem _ hpV p.1.2
      have h3 : p.2 = 0 := by
        have hmem : (p.2 : E) ∈ V ⊓ W := ⟨h2, p.2.2⟩
        rw [hcompl.inf_eq_bot] at hmem
        exact Subtype.ext (by simpa using hmem)
      refine ⟨(hmemΛ' p.1).2 ?_, h3⟩
      rw [show ((p.1 : ↥V) : E) = (p.1 : E) + (p.2 : E) from by
        rw [show (p.2 : E) = 0 from by rw [h3]; simp]; abel]
      exact hp
    · rintro ⟨h1, h2⟩
      rw [show (p.2 : E) = 0 from by rw [h2]; simp, add_zero]
      exact (hmemΛ' p.1).1 h1
  have hpreF : e ⁻¹' F = FV ×ˢ (univ : Set ↥W) := by
    ext p
    rw [Set.mem_preimage, hmemF]
    simp
  
  have hr1 : finrank ℤ Λ = finrank ℝ ↥V := by
    rw [← ZLattice.rank ℝ Λ']
    exact ((bp12_comapSpanEquiv Λ).finrank_eq).symm
  have hr2 : finrank ℝ ↥V + finrank ℝ ↥W = finrank ℝ E :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  have hrank : finrank ℝ E - finrank ℤ Λ = finrank ℝ ↥W := by omega
  
  have hsAm : MeasurableSet (s • A) := hAm.const_smul₀ s
  rw [hc _ (hFm.inter (bp12_measurableSet_add_lattice Λ hAm)),
    hc _ (hFm.inter (bp12_measurableSet_add_lattice Λ hsAm)), Set.preimage_inter, Set.preimage_inter,
    hpreF, hpreadd, hpreΛ, hpreadd, hpreΛ, hpresmul, hrank, mul_left_comm]
  exact mul_le_mul_right (measure_inter_add_prod_smul_le _ _ Λ' hFVfd hFVm
    (hAm.preimage e.continuous.measurable) (hAc.linear_preimage e.toLinearEquiv.toLinearMap) hs) c








 
theorem pow_mul_measure_inter_add_le (μ : Measure E) [μ.IsAddHaarMeasure] {Λ L : Submodule ℤ E}
    [DiscreteTopology Λ] [DiscreteTopology L] (hΛL : Λ ≤ L) {FL : Set E}
    (hL : ∀ x : E, ∃! v : L, (v : E) + x ∈ FL) (hmL : MeasurableSet FL) (hfin : μ FL ≠ ⊤)
    {A : Set E} (hAm : MeasurableSet A) (hAc : Convex ℝ A) {s : ℝ} (hs : 1 ≤ s)
    (hsepA : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ L → x - y ∈ Λ)
    (hsepB : ∀ x ∈ s • A, ∀ y ∈ s • A, x - y ∈ L → x - y ∈ Λ) :
    ENNReal.ofReal (s ^ (finrank ℝ E - finrank ℤ Λ)) * μ (FL ∩ (A + (L : Set E))) ≤
      μ (FL ∩ ((s • A) + (L : Set E))) := by
  have hcΛ : Countable Λ := countable_of_discreteTopology Λ
  have hcL : Countable L := countable_of_discreteTopology L
  obtain ⟨F, hFm, hFfd, hscale⟩ := exists_isAddFundamentalDomain_measure_smul_le μ Λ
  have hsAm : MeasurableSet (s • A) := hAm.const_smul₀ s
  rw [← measure_inter_add_eq_of_separated μ hΛL hFfd hL hFm hmL hfin hAm hsepA,
    ← measure_inter_add_eq_of_separated μ hΛL hFfd hL hFm hmL hfin hsAm hsepB]
  exact hscale A hAm hAc s hs

end Space

end ZLattice
end
end BaysSec_12

section BaysSec_13




 




































































 

public section

open Metric Module MeasureTheory Set

open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}





 



 
theorem Convex.mem_nhds_zero_of_symmetric (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) : B ∈ 𝓝 (0 : E) := by
  obtain ⟨x, hx⟩ := hB₂
  have hneg : -x ∈ B := hB₁ x (interior_subset hx)
  have h0 : (0 : E) ∈ interior B := by
    have := hB₀.combo_interior_self_mem_interior hx hneg (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  exact mem_interior_iff_mem_nhds.1 h0



 
theorem mem_smul_of_gauge_lt (hB₀ : Convex ℝ B) (h₀ : B ∈ 𝓝 (0 : E)) {t : ℝ} {x : E}
    (h : gauge B x < t) : x ∈ t • B := by
  have hx : x ∈ {y : E | gauge B y ≤ gauge B x} := by simp
  rw [setOfPred_gauge_le_eq hB₀ (mem_of_mem_nhds h₀) (absorbent_nhds_zero h₀)
    (gauge_nonneg x)] at hx
  exact mem_iInter₂.1 hx t h




 
theorem gauge_le_iff_mem_smul (hB₀ : Convex ℝ B) (hB₄ : IsClosed B) (h₀ : B ∈ 𝓝 (0 : E)) {t : ℝ}
    (ht : 0 < t) {x : E} : gauge B x ≤ t ↔ x ∈ t • B := by
  refine ⟨fun h ↦ ?_, gauge_le_of_mem ht.le⟩
  have h1 : gauge B (t⁻¹ • x) ≤ 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_le_iff₀ ht, mul_one]
    exact h
  have h2 : t⁻¹ • x ∈ B := by
    rw [← hB₄.closure_eq]
    exact (gauge_le_one_iff_mem_closure hB₀ h₀).1 h1
  rwa [mem_smul_set_iff_inv_smul_mem₀ ht.ne']

namespace ZLattice

variable {i : ℕ}





 
noncomputable def successiveMinimum (L : Submodule ℤ E) (B : Set E) (i : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ v : Fin (i + 1) → E,
    (∀ j, v j ∈ (t • B) ∩ (L : Set E)) ∧ LinearIndependent ℝ v}

variable {L : Submodule ℤ E}


 
theorem successiveMinimum_le {t : ℝ} (ht : 0 < t) {v : Fin (i + 1) → E}
    (hv : ∀ j, v j ∈ (t • B) ∩ (L : Set E)) (hind : LinearIndependent ℝ v) :
    successiveMinimum L B i ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, v, hv, hind⟩


 
theorem successiveMinimum_smul (L : Submodule ℤ E) (B : Set E) (i : ℕ) {c : ℝ} (hc : 0 < c) :
    successiveMinimum L (c • B) i = c⁻¹ * successiveMinimum L B i := by
  rw [successiveMinimum, successiveMinimum, ← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg (inv_nonneg.2 hc.le)]
  congr 1
  ext t
  simp only [mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨ht, v, hv, hind⟩
    refine ⟨t * c, ⟨by positivity, v, fun j ↦ ⟨?_, (hv j).2⟩, hind⟩, by field_simp⟩
    have := (hv j).1
    rwa [smul_smul] at this
  · rintro ⟨s, ⟨hs, v, hv, hind⟩, rfl⟩
    have heq : c⁻¹ * s * c = s := by field_simp
    refine ⟨by positivity, v, fun j ↦ ⟨?_, (hv j).2⟩, hind⟩
    rw [smul_smul, heq]
    exact (hv j).1

variable [FiniteDimensional ℝ E]

section Elementary

variable [DiscreteTopology L] [IsZLattice ℝ L]



 
private theorem bp13_exists_basis_mem (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ j, b j ∈ L := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = finrank ℝ E := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
  refine ⟨((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L).reindex
    (Fintype.equivFinOfCardEq hcard), fun j ↦ ?_⟩
  simp only [Basis.reindex_apply, Basis.ofZLatticeBasis_apply]
  exact SetLike.coe_mem _


 
private theorem bp13_exists_mem_minimumSet (hi : i < finrank ℝ E) (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) :
    ∃ t : ℝ, 0 < t ∧ ∃ v : Fin (i + 1) → E,
      (∀ j, v j ∈ (t • B) ∩ (L : Set E)) ∧ LinearIndependent ℝ v := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨b, hb⟩ := bp13_exists_basis_mem L
  set v : Fin (i + 1) → E := fun j ↦ b (j.castLE hi)
  set t : ℝ := 1 + ∑ j, gauge B (v j)
  have hlt : ∀ j, gauge B (v j) < t := fun j ↦ by
    have : gauge B (v j) ≤ ∑ k, gauge B (v k) :=
      Finset.single_le_sum (fun k _ ↦ gauge_nonneg (v k)) (Finset.mem_univ j)
    linarith
  refine ⟨t, ?_, v, fun j ↦ ⟨mem_smul_of_gauge_lt hB₀ h₀ (hlt j), ?_⟩, ?_⟩
  · have : (0 : ℝ) ≤ ∑ j, gauge B (v j) :=
      Finset.sum_nonneg fun j _ ↦ gauge_nonneg (v j)
    linarith
  · exact hb _
  · exact b.linearIndependent.comp _ fun a c h ↦ Fin.castLE_injective hi h


 
theorem le_successiveMinimum (hi : i < finrank ℝ E) (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) {c : ℝ}
    (H : ∀ t : ℝ, 0 < t → ∀ v : Fin (i + 1) → E, (∀ j, v j ∈ (t • B) ∩ (L : Set E)) →
      LinearIndependent ℝ v → c ≤ t) :
    c ≤ successiveMinimum L B i :=
  le_csInf (bp13_exists_mem_minimumSet hi hB₀ hB₁ hB₂) fun _ ht ↦ H _ ht.1 _ ht.2.choose_spec.1
    ht.2.choose_spec.2

end Elementary




 
theorem successiveMinimum_eq_zero_of_le (L : Submodule ℤ E) (B : Set E) (hi : finrank ℝ E ≤ i) :
    successiveMinimum L B i = 0 := by
  have hempty : {t : ℝ | 0 < t ∧ ∃ v : Fin (i + 1) → E,
      (∀ j, v j ∈ (t • B) ∩ (L : Set E)) ∧ LinearIndependent ℝ v} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro -
    rintro ⟨v, -, hind⟩
    have := hind.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  rw [successiveMinimum, hempty, Real.sInf_empty]



 
theorem successiveMinimum_le_of_le [DiscreteTopology L] [IsZLattice ℝ L] {j : ℕ} (hij : i ≤ j)
    (hj : j < finrank ℝ E) (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) :
    successiveMinimum L B i ≤ successiveMinimum L B j := by
  refine le_csInf (bp13_exists_mem_minimumSet hj hB₀ hB₁ hB₂) ?_
  rintro t ⟨ht, v, hv, hind⟩
  have hle : i + 1 ≤ j + 1 := by omega
  refine successiveMinimum_le ht (v := fun k ↦ v (k.castLE hle)) (fun k ↦ hv _) ?_
  exact hind.comp _ fun a c h ↦ Fin.castLE_injective hle h

section Discrete

variable [DiscreteTopology L]



 
private theorem bp13_finite_gauge_le_inter (L : Submodule ℤ E) [DiscreteTopology L]
    (h₀ : B ∈ 𝓝 (0 : E)) (hB₃ : Bornology.IsBounded B) (t : ℝ) :
    ({x : E | gauge B x ≤ t} ∩ (L : Set E)).Finite := by
  obtain ⟨R, hR, hRB⟩ := hB₃.subset_closedBall_lt 0 0
  refine Metric.finite_isBounded_inter_isClosed ?_ ?_ ?_
  · exact DiscreteTopology.isDiscrete
  · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R * t)).subset fun x hx ↦ ?_
    have hx' : ‖x‖ / R ≤ t :=
      le_trans (le_gauge_of_subset_closedBall (absorbent_nhds_zero h₀) hR.le hRB) hx
    rw [mem_closedBall_zero_iff]
    rw [div_le_iff₀ hR] at hx'
    linarith [hx', mul_comm t R]
  · have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology


 
private theorem bp13_exists_gauge_min (L : Submodule ℤ E) [DiscreteTopology L] (h₀ : B ∈ 𝓝 (0 : E))
    (hB₃ : Bornology.IsBounded B) {S : Set E} (hS : S ⊆ (L : Set E)) (hne : S.Nonempty) :
    ∃ w ∈ S, ∀ y ∈ S, gauge B w ≤ gauge B y := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hfin : (S ∩ {x : E | gauge B x ≤ gauge B x₀}).Finite := by
    refine (bp13_finite_gauge_le_inter L h₀ hB₃ (gauge B x₀)).subset fun x hx ↦ ⟨hx.2, hS hx.1⟩
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image _ (gauge B) hfin ⟨x₀, hx₀, by simp⟩
  refine ⟨w, hw.1, fun y hy ↦ ?_⟩
  by_cases hy' : gauge B y ≤ gauge B x₀
  · exact hmin y ⟨hy, hy'⟩
  · exact le_trans (hmin x₀ ⟨hx₀, by simp⟩) (not_le.1 hy').le

variable [IsZLattice ℝ L]



 
private theorem bp13_exists_pos_le_gauge (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (h₀ : B ∈ 𝓝 (0 : E)) (hB₃ : Bornology.IsBounded B) (hE : 0 < finrank ℝ E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ (L : Set E), x ≠ 0 → δ ≤ gauge B x := by
  obtain ⟨b, hb⟩ := bp13_exists_basis_mem L
  have hne : {x : E | x ∈ (L : Set E) ∧ x ≠ 0}.Nonempty :=
    ⟨b ⟨0, hE⟩, hb _, b.ne_zero _⟩
  obtain ⟨w, hw, hwmin⟩ := bp13_exists_gauge_min L h₀ hB₃
    (S := {y : E | y ∈ (L : Set E) ∧ y ≠ 0}) (fun _ hy ↦ hy.1) hne
  refine ⟨gauge B w, ?_, fun x hx hx0 ↦ hwmin x ⟨hx, hx0⟩⟩
  rw [gauge_pos (absorbent_nhds_zero h₀) ((NormedSpace.isVonNBounded_iff ℝ).2 hB₃)]
  exact hw.2


 
theorem successiveMinimum_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    (hB₃ : Bornology.IsBounded B) (hi : i < finrank ℝ E) : 0 < successiveMinimum L B i := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨δ, hδ, hlow⟩ := bp13_exists_pos_le_gauge L h₀ hB₃ (by omega)
  refine lt_of_lt_of_le hδ (le_successiveMinimum hi hB₀ hB₁ hB₂ fun t ht v hv hind ↦ ?_)
  exact (hlow (v 0) (hv 0).2 (hind.ne_zero 0)).trans (gauge_le_of_mem ht.le (hv 0).1)

end Discrete

section Attainment

variable [DiscreteTopology L] [IsZLattice ℝ L]



 
private theorem bp13_exists_gauge_eq_aux (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    (hB₃ : Bornology.IsBounded B) :
    ∀ m : ℕ, m ≤ finrank ℝ E → ∃ v : Fin m → E, (∀ j, v j ∈ (L : Set E)) ∧
      LinearIndependent ℝ v ∧ (∀ j : Fin m, gauge B (v j) = successiveMinimum L B j) ∧
      ∀ y ∈ (L : Set E), y ∉ Submodule.span ℝ (Set.range v) → ∀ j, gauge B (v j) ≤ gauge B y := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  intro m
  induction m with
  | zero =>
    exact fun _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, linearIndependent_empty_type, fun j ↦ j.elim0,
      fun _ _ _ j ↦ j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨v, hvL, hvind, hvmin, hvlow⟩ := ih (by omega)
    have hrank : finrank ℝ (Submodule.span ℝ (Set.range v)) = m := by
      rw [finrank_span_eq_card hvind, Fintype.card_fin]
    have hWlt : Submodule.span ℝ (Set.range v) < ⊤ :=
      Submodule.lt_top_of_finrank_lt_finrank (by rw [hrank]; omega)
    have hne : {y : E | y ∈ (L : Set E) ∧ y ∉ Submodule.span ℝ (Set.range v)}.Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hcon
      refine hWlt.ne (top_le_iff.1 ?_)
      rw [← (IsZLattice.span_top (K := ℝ) (L := L) : Submodule.span ℝ (L : Set E) = ⊤)]
      refine Submodule.span_le.2 fun y hy ↦ ?_
      by_contra hyW
      exact hcon y ⟨hy, hyW⟩
    obtain ⟨w, hw, hwmin⟩ := bp13_exists_gauge_min L h₀ hB₃
      (S := {y : E | y ∈ (L : Set E) ∧ y ∉ Submodule.span ℝ (Set.range v)})
      (fun _ hy ↦ hy.1) hne
    obtain ⟨hwL, hwW⟩ := hw
    have hgle : ∀ j : Fin (m + 1), gauge B ((Fin.snoc v w : Fin (m + 1) → E) j) ≤ gauge B w := by
      refine Fin.lastCases ?_ fun k ↦ ?_
      · simp
      · simpa using hvlow w hwL hwW k
    have hv'ind : LinearIndependent ℝ (Fin.snoc v w : Fin (m + 1) → E) := hvind.finSnoc hwW
    have hv'L : ∀ j : Fin (m + 1), (Fin.snoc v w : Fin (m + 1) → E) j ∈ (L : Set E) := by
      refine Fin.lastCases ?_ fun k ↦ ?_
      · simpa using hwL
      · simpa using hvL k
    have hgw : gauge B w = successiveMinimum L B m := by
      refine le_antisymm ?_ ?_
      · refine le_successiveMinimum (by omega) hB₀ hB₁ hB₂ fun t ht u hu huind ↦ ?_
        have hex : ∃ k, u k ∉ Submodule.span ℝ (Set.range v) := by
          by_contra hcon
          rw [not_exists] at hcon
          have hle : Submodule.span ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range v) := by
            refine Submodule.span_le.2 ?_
            rintro _ ⟨k, rfl⟩
            exact not_not.1 (hcon k)
          have := Submodule.finrank_mono hle
          rw [finrank_span_eq_card huind, Fintype.card_fin, hrank] at this
          omega
        obtain ⟨k, hk⟩ := hex
        exact (hwmin (u k) ⟨(hu k).2, hk⟩).trans (gauge_le_of_mem ht.le (hu k).1)
      · refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
        refine successiveMinimum_le (lt_of_le_of_lt (gauge_nonneg w) ht)
          (v := Fin.snoc v w) (fun j ↦ ⟨?_, hv'L j⟩) hv'ind
        exact mem_smul_of_gauge_lt hB₀ h₀ (lt_of_le_of_lt (hgle j) ht)
    refine ⟨Fin.snoc v w, hv'L, hv'ind, ?_, ?_⟩
    · refine Fin.lastCases ?_ fun k ↦ ?_
      · simpa using hgw
      · simpa using hvmin k
    · intro y hy hyW
      have hsub : Set.range v ⊆ Set.range (Fin.snoc v w : Fin (m + 1) → E) := by
        rw [Set.range_subset_iff]
        exact fun k ↦ ⟨k.castSucc, by simp⟩
      have hyW' : y ∉ Submodule.span ℝ (Set.range v) := fun h ↦
        hyW (Submodule.span_mono hsub h)
      refine Fin.lastCases ?_ fun k ↦ ?_
      · simpa using hwmin y ⟨hy, hyW'⟩
      · simpa using hvlow y hy hyW' k






 
theorem exists_linearIndependent_gauge_eq_successiveMinimum (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    ∃ v : Fin (finrank ℝ E) → E, (∀ j, v j ∈ (L : Set E)) ∧ LinearIndependent ℝ v ∧
      ∀ j : Fin (finrank ℝ E), gauge B (v j) = successiveMinimum L B j :=
  let ⟨v, hvL, hvind, hvmin, _⟩ := bp13_exists_gauge_eq_aux L hB₀ hB₁ hB₂ hB₃ (finrank ℝ E) le_rfl
  ⟨v, hvL, hvind, hvmin⟩



 
theorem exists_linearIndependent_mem_smul_successiveMinimum (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hB₄ : IsClosed B) :
    ∃ v : Fin (finrank ℝ E) → E, (∀ j, v j ∈ (L : Set E)) ∧ LinearIndependent ℝ v ∧
      ∀ j : Fin (finrank ℝ E), v j ∈ (successiveMinimum L B j) • B := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  refine ⟨v, hvL, hvind, fun j ↦ ?_⟩
  have hpos : 0 < successiveMinimum L B j :=
    successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ j.isLt
  rw [← gauge_le_iff_mem_smul hB₀ hB₄ (hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂) hpos, hvg j]






 
theorem successiveMinimum_le_gauge_of_notMem_span (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    {v : Fin (finrank ℝ E) → E} (hvL : ∀ i, v i ∈ (L : Set E)) (hvind : LinearIndependent ℝ v)
    (hvg : ∀ i, gauge B (v i) = successiveMinimum L B i) :
    ∀ j : ℕ, j ≤ finrank ℝ E → ∀ y ∈ (L : Set E),
      y ∉ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) →
        successiveMinimum L B j ≤ gauge B y := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  intro j
  induction j with
  | zero =>
    intro _ y hy hspan
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    have htpos : 0 < t := lt_of_le_of_lt (gauge_nonneg _) ht
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine successiveMinimum_le htpos (v := fun _ : Fin (0 + 1) ↦ y)
      (fun _ ↦ ⟨mem_smul_of_gauge_lt hB₀ h₀ ht, hy⟩) ?_
    refine (linearIndependent_subsingleton_index_iff _).2 fun _ ↦ ?_
    intro hy0
    rw [hy0] at hspan
    exact hspan (Submodule.zero_mem _)
  | succ j ih =>
    intro hj y hy hspan
    have hjn : j < finrank ℝ E := hj
    have hprev : successiveMinimum L B j ≤ gauge B y :=
      ih hjn.le y hy fun h ↦
        hspan (Submodule.span_mono (Set.image_mono fun i hi ↦ Nat.lt_succ_of_lt hi) h)
    have hrange : Set.range (v ∘ Fin.castLE hj)
        = v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j + 1} := by
      rw [Set.range_comp, Fin.range_castLE]
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    have htpos : 0 < t := lt_of_le_of_lt (gauge_nonneg _) ht
    refine successiveMinimum_le (i := j + 1) htpos (v := Fin.snoc (v ∘ Fin.castLE hj) y) ?_ ?_
    · refine Fin.lastCases ?_ (fun k ↦ ?_)
      · rw [Fin.snoc_last]
        exact ⟨mem_smul_of_gauge_lt hB₀ h₀ ht, hy⟩
      · rw [Fin.snoc_castSucc]
        refine ⟨mem_smul_of_gauge_lt hB₀ h₀ ?_, hvL _⟩
        calc gauge B ((v ∘ Fin.castLE hj) k) = successiveMinimum L B (k.castLE hj) := hvg _
          _ ≤ successiveMinimum L B j :=
              successiveMinimum_le_of_le (by simpa using Fin.is_le k) hjn hB₀ hB₁ hB₂
          _ ≤ gauge B y := hprev
          _ < t := ht
    · rw [linearIndependent_finSnoc]
      exact ⟨hvind.comp _ fun _ _ h ↦ Fin.castLE_injective hj h, fun hmem ↦ hspan (hrange ▸ hmem)⟩




 
theorem mem_span_of_gauge_lt_successiveMinimum (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    {v : Fin (finrank ℝ E) → E} (hvL : ∀ i, v i ∈ (L : Set E)) (hvind : LinearIndependent ℝ v)
    (hvg : ∀ i, gauge B (v i) = successiveMinimum L B i) {y : E} (hy : y ∈ (L : Set E)) {j : ℕ}
    (hgy : gauge B y < successiveMinimum L B j) :
    y ∈ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) := by
  by_contra hspan
  rcases le_or_gt (finrank ℝ E) j with hj | hj
  · rw [successiveMinimum_eq_zero_of_le L B hj] at hgy
    exact absurd hgy (not_lt.2 (gauge_nonneg _))
  · exact absurd (successiveMinimum_le_gauge_of_notMem_span L hB₀ hB₁ hB₂ hvL hvind hvg j hj.le y
      hy hspan) (not_le.2 hgy)

end Attainment





 

omit [FiniteDimensional ℝ E] in

 
theorem successiveMinimum_zero_eq (L : Submodule ℤ E) (B : Set E) :
    successiveMinimum L B 0 = sInf {t : ℝ | 0 < t ∧ ∃ x ∈ (t • B) ∩ (L : Set E), x ≠ 0} := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [successiveMinimum]
  congr 1
  ext t
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨v, hv, hind⟩
    exact ⟨v 0, hv 0, hind.ne_zero 0⟩
  · rintro ⟨x, hx, hx0⟩
    exact ⟨fun _ ↦ x, fun _ ↦ hx, (linearIndependent_subsingleton_index_iff _).2 fun _ ↦ hx0⟩


 
theorem successiveMinimum_zero_le_one [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₅ : IsCompact B)
    (h : 2 ^ finrank ℝ E * covolume L μ ≤ (μ B).toReal) :
    successiveMinimum L B 0 ≤ 1 := by
  classical
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hcount : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hdisc : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  set b := Module.Free.chooseBasis ℤ L
  set F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have fund : IsAddFundamentalDomain L.toAddSubgroup F μ := ZLattice.isAddFundamentalDomain b μ
  have hFfin : μ F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hcov : covolume L μ = (μ F).toReal :=
    covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)
  have key : μ F * 2 ^ finrank ℝ E ≤ μ B := by
    rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hFfin (by finiteness)) hB₅.measure_lt_top.ne,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rw [hcov] at h
    linarith [h]
  obtain ⟨x, hx0, hxB⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure fund hB₁ hB₀ hB₅ key
  refine successiveMinimum_le one_pos (v := fun _ ↦ (x : E)) (fun _ ↦ ⟨?_, ?_⟩)
    ((linearIndependent_subsingleton_index_iff _).2 fun _ hx ↦ hx0 (Subtype.ext hx))
  · rwa [one_smul]
  · exact x.2

end ZLattice

 

section Regrouping





 
theorem Finset.prod_pow_le_prod_range {f : ℕ → ℝ} {N : ℕ} (hf0 : ∀ i, 0 ≤ f i)
    (hmono : ∀ i j, i ≤ j → j < N → f i ≤ f j) (d : ℕ) :
    ∀ k, d * k ≤ N → ∏ j ∈ Finset.range k, f (d * j) ^ d ≤ ∏ i ∈ Finset.range (d * k), f i := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    have hk : d * k ≤ N := le_trans (Nat.mul_le_mul_left d (Nat.le_succ k)) hle
    have hsplit : d * (k + 1) = d * k + d := by ring
    rw [Finset.prod_range_succ, hsplit, Finset.prod_range_add]
    refine mul_le_mul (ih hk) ?_ (pow_nonneg (hf0 _) _)
      (Finset.prod_nonneg fun i _ ↦ hf0 i)
    calc f (d * k) ^ d = ∏ _i ∈ Finset.range d, f (d * k) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range d, f (d * k + i) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ hf0 _) fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          exact hmono _ _ (Nat.le_add_right _ _) (by omega)

end Regrouping

 

section Examples

open ZLattice

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E}




 
example [DiscreteTopology L] [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hE : 0 < finrank ℝ E) :
    ¬ Monotone (successiveMinimum L B) := by
  intro hmono
  have h0 : 0 < successiveMinimum L B 0 := successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ hE
  have hn : successiveMinimum L B (finrank ℝ E) = 0 :=
    successiveMinimum_eq_zero_of_le L B le_rfl
  have := hmono (Nat.zero_le (finrank ℝ E))
  rw [hn] at this
  linarith





 
example [Nontrivial E] [DiscreteTopology L] [IsZLattice ℝ L] :
    ¬ ∃ v : Fin (finrank ℝ E) → E, (∀ j, v j ∈ (L : Set E)) ∧ LinearIndependent ℝ v ∧
      ∀ j : Fin (finrank ℝ E), v j ∈ (successiveMinimum L (ball 0 1) j) • ball (0 : E) 1 := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hE : 0 < finrank ℝ E := finrank_pos
  have hB₀ : Convex ℝ (ball (0 : E) 1) := convex_ball 0 1
  have hB₁ : ∀ x ∈ ball (0 : E) 1, -x ∈ ball (0 : E) 1 := by
    intro x hx
    rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  have hB₂ : (interior (ball (0 : E) 1)).Nonempty := by
    rw [isOpen_ball.interior_eq]
    exact ⟨0, by simp⟩
  have hB₃ : Bornology.IsBounded (ball (0 : E) 1) := Metric.isBounded_ball
  set lam := successiveMinimum L (ball (0 : E) 1) 0 with hlam
  have hpos : 0 < lam := successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ hE
  rintro ⟨v, hvL, hvind, hvmem⟩
  set j : Fin (finrank ℝ E) := ⟨0, hE⟩
  have hx0 : v j ≠ 0 := hvind.ne_zero j
  have hmem : v j ∈ lam • ball (0 : E) 1 := hvmem j
  rw [mem_smul_set_iff_inv_smul_mem₀ hpos.ne', mem_ball_zero_iff, norm_smul, norm_inv,
    Real.norm_eq_abs, abs_of_pos hpos, inv_mul_lt_one₀ hpos] at hmem
  set t := (‖v j‖ + lam) / 2 with ht
  have ht0 : 0 < t := by positivity
  have htlt : t < lam := by rw [ht]; linarith
  have hlow : lam ≤ t := by
    refine successiveMinimum_le ht0 (v := fun _ ↦ v j) (fun _ ↦ ⟨?_, ?_⟩)
      ((linearIndependent_subsingleton_index_iff _).2 fun _ ↦ hx0)
    · rw [mem_smul_set_iff_inv_smul_mem₀ ht0.ne', mem_ball_zero_iff, norm_smul, norm_inv,
        Real.norm_eq_abs, abs_of_pos ht0, inv_mul_lt_one₀ ht0]
      rw [ht]; linarith
    · exact hvL j
  linarith

end Examples
end
end BaysSec_13
