import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart2

/- LCoefficients -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

open GFGSeries (Valid prodP)
variable {s : Finset F[X]} {p : F[X]}

def lCoeff (W : F[X] →* ℂ) (n : ℕ) := ∑ f ∈ M F n, W f

theorem lCoeff_zero (W : F[X] →* ℂ) : lCoeff W 0 = 1 := by simp [lCoeff]

theorem translate_M {f g : F[X]} (hf : f ∈ M F n) (hg : g.degree < ↑n) : f+g ∈ M F n := by
  obtain ⟨hd,hm⟩ := mem_M.mp hf
  have h' := (GFGSeries.madd hm _ hd g).mpr (by rw [degree_eq_natDegree hm.ne_zero,hd];exact hg)
  exact mem_M.mpr ⟨h'.2,h'.1⟩

theorem translate_sum (W : F[X] →* ℂ) {g : F[X]} (hg : g.degree < ↑n) :
    (∑ f ∈ M F n, W (f+g)) = lCoeff W n := by
  refine sum_bij' (fun f _ => f+g) (fun f _ => f+ -g) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hf => translate_M hf hg
  · exact fun _ hf => translate_M hf (by rwa [degree_neg])
  · intro f _; simp
  · intro f _; simp
  · exact fun _ _ => rfl

end
end GFG
end

/- DivisorWeight -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

open UniqueFactorizationMonoid

def monDiv (n : ℕ) (f : F[X]) := ((range (n+1)).biUnion (M F)).filter (· ∣ f)

theorem mem_monDiv {f g : F[X]} (hf : IsMonicOfDegree f n) :
    g ∈ monDiv n f ↔ g.Monic ∧ g ∣ f := by
  simp only [monDiv,mem_filter,mem_biUnion,mem_M,mem_range]
  constructor
  · rintro ⟨⟨i,_,hm⟩,hg⟩
    exact ⟨hm.monic,hg⟩
  · rintro ⟨hm,hg⟩
    have hl := natDegree_le_of_dvd hg hf.ne_zero
    rw [hf.natDegree_eq] at hl
    exact ⟨⟨_,Nat.lt_succ_of_le hl,⟨rfl,hm⟩⟩,hg⟩

omit [Fintype F] in
theorem pow_count_iff {p f : F[X]} (hf : f.Monic) (hm : p.Monic) (hi : Irreducible p) :
    p ^ k ∣ f ↔ k ≤ (normalizedFactors f).count p := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hi.ne_zero) hf.ne_zero,
    normalizedFactors_of_irreducible_pow hi, hm.normalize_eq_self,Multiset.le_count_iff_replicate_le]

theorem pow_membership {p f : F[X]} (hf : IsMonicOfDegree f n) (hm : p.Monic)
    (hi : Irreducible p) :
    (monDiv n f).filter (fun g => ∃ k : ℕ, 0 < k ∧ g = p ^ k) =
      (Icc 1 ((normalizedFactors f).count p)).image (fun k => p ^ k) := by
  ext g
  simp only [mem_filter, mem_monDiv hf,mem_image,mem_Icc]
  constructor
  · rintro ⟨⟨_,hg⟩,k,hk,rfl⟩
    exact ⟨k,⟨hk, (pow_count_iff hf.monic hm hi).mp hg⟩,rfl⟩
  · rintro ⟨k,⟨hk,hc⟩,rfl⟩
    exact ⟨⟨hm.pow _,(pow_count_iff hf.monic hm hi).mpr hc⟩,k,hk,rfl⟩

theorem weight_divisors {f : F[X]} (hf : IsMonicOfDegree f n) :
    ∑ g ∈ monDiv n f, L g = n := by
  let t := normalizedFactors f
  let S := t.toFinset
  have mem (p : F[X]) : p ∈ S ↔ Irreducible p ∧ p.Monic ∧ p ∣ f :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hf.ne_zero)
  have hsum (g : F[X]) (hg : g ∈ monDiv n f) :
      L g = ∑ p ∈ S, if ∃ k : ℕ, 0 < k ∧ g = p ^ k then (p.natDegree : ℝ) else 0 := by
    rw [L_finsum, finsum_eq_sum_of_support_subset _ (s := S)]
    · refine sum_congr rfl fun p hp => ?_
      simp only [((mem p).mp hp).1,((mem p).mp hp).2.1,true_and]
    · intro p hp
      have h : p.Monic ∧ Irreducible p ∧ ∃ k : ℕ, 0 < k ∧ g = p ^ k := by
        by_contra h
        exact hp (ite_eq_right h)
      obtain ⟨hm,hi,k,hk,rfl⟩ := h
      exact (mem p).mpr ⟨hi,hm,(dvd_pow_self p hk.ne').trans ((mem_monDiv hf).mp hg).2⟩
  have hdeg : n = ∑ p ∈ S, (t.count p) • p.natDegree := by
    have he : t.prod = f := (prod_normalizedFactors_eq hf.ne_zero).trans hf.monic.normalize_eq_self
    rw [← hf.natDegree_eq, ← he]
    rw [natDegree_multiset_prod_of_monic t (fun p hp =>
      ((mem p).mp (Multiset.mem_toFinset.mpr hp)).2.1),sum_multiset_map_count]
  rw [sum_congr rfl hsum, sum_comm]
  conv_rhs => rw [hdeg,Nat.cast_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hi,hm,_⟩ := (mem p).mp hp
  have hinj : Function.Injective (fun k : ℕ => p ^ k) := by
    intro k l he
    have hd := congrArg natDegree he
    simp only [natDegree_pow] at hd
    exact Nat.eq_of_mul_eq_mul_right hi.natDegree_pos hd
  rw [← sum_filter,pow_membership hf hm hi,sum_const,nsmul_eq_mul,
    card_image_of_injective _ hinj,Nat.card_Icc,Nat.add_sub_cancel]
  simp [t, smul_eq_mul]

theorem weight_by_degree {f : F[X]} (hf : IsMonicOfDegree f n) :
    (∑ i ∈ range (n+1), ∑ g ∈ M F i with g ∣ f, (L g : ℂ)) = (n : ℂ) := by
  have hh : (↑(range (n+1)) : Set ℕ).PairwiseDisjoint (M F) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun c hi hj => hij ?_
    exact (mem_M.mp hi).natDegree_eq.symm.trans (mem_M.mp hj).natDegree_eq
  have he := congrArg Complex.ofReal (weight_divisors hf)
  rw [monDiv,Complex.ofReal_sum,Complex.ofReal_natCast,sum_filter,sum_biUnion hh] at he
  simpa only [sum_filter] using he

end
end GFG
end

/- Convolution -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

open GFGSeries (Valid prodP)
variable {s : Finset F[X]} {p : F[X]}

variable {j : ℕ} {N : F[X]}

theorem factor_sum_complex (hj : j ≤ n) (hc : IsMonicOfDegree (R := F) N j)
    (u : F[X] → ℂ) :
    (∑ f ∈ M F n with N ∣ f, u f) = ∑ z ∈ M F (n-j), u (N*z) := by
  symm
  apply sum_bij (fun z _ => N*z)
  · intro z hz
    exact mem_filter.mpr ⟨mem_M.mpr (by
      have h := hc.mul (mem_M.mp hz)
      rwa [Nat.add_sub_of_le hj] at h), dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hc.ne_zero h
  · intro f hf
    obtain ⟨hf, z,rfl⟩ := mem_filter.mp hf
    refine ⟨z,mem_M.mpr (hc.of_mul_left ?_),rfl⟩
    rw [Nat.add_sub_of_le hj]
    exact mem_M.mp hf
  · exact fun _ _ => rfl

theorem convolution (W : F[X] →* ℂ) (n : ℕ) :
    (∑ i ∈ range (n+1), logSum W i * lCoeff W (n-i)) = (n : ℂ) * lCoeff W n := by
  calc
    _ = ∑ i ∈ range (n+1), ∑ f ∈ M F n,
        (∑ g ∈ M F i with g ∣ f, (L g : ℂ)) * W f := by
      apply sum_congr rfl
      intro i hi
      have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [logSum,sum_mul,sum_filter,ite_mul,zero_mul]
      rw [sum_comm (s := M F n)]
      apply sum_congr rfl
      intro g hg
      rw [← sum_filter,factor_sum_complex hle (mem_M.mp hg)]
      unfold lCoeff
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [map_mul,mul_assoc]
    _ = _ := by
      rw [sum_comm,lCoeff,mul_sum]
      refine sum_congr rfl fun f hf => ?_
      rw [← sum_mul,weight_by_degree (mem_M.mp hf)]

theorem log_series (W : F[X] →* ℂ) :
    PowerSeries.mk (logSum W) =
      PowerSeries.X * PowerSeries.derivative (PowerSeries.mk (lCoeff W)) *
        (PowerSeries.mk (lCoeff W))⁻¹ := by
  let l := PowerSeries.mk (lCoeff W)
  have h : PowerSeries.constantCoeff l ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, lCoeff_zero]
    exact one_ne_zero
  have he : PowerSeries.mk (logSum W) * l = PowerSeries.X * PowerSeries.derivative l := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [l,PowerSeries.coeff_mk]
    rw [convolution]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,PowerSeries.coeff_mk,
        Nat.cast_succ,mul_comm]
  change _ = PowerSeries.X * PowerSeries.derivative l * l⁻¹
  rw [← he,mul_assoc,PowerSeries.mul_inv_cancel l h,mul_one]

def lPolynomial (W : F[X] →* ℂ) (m : ℕ) : ℂ[X] :=
  ∑ i ∈ range m, C (lCoeff W i) * X ^ i

theorem lPolynomial_coeff (W : F[X] →* ℂ) (i m : ℕ) :
    (lPolynomial W m).coeff i = if i < m then lCoeff W i else 0 := by
  rw [lPolynomial,GFGStep.coeff_finset_sum']
  simp

theorem lPolynomial_degree (W : F[X] →* ℂ) (m : ℕ) :
    (lPolynomial W m).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [lPolynomial_coeff,ite_eq_right (by omega)]

end
end GFG
end

/- MuSeries -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

open GFGSeries (Valid prodP)
variable {s : Finset F[X]} {p : F[X]}

open UniqueFactorizationMonoid

omit [Fintype F] in
theorem mu_valid (hs : Valid s) : mu (prodP s) = (-1:ℝ) ^ s.card := by
  rw [mu_eq hs.mon]
  exact GFGSeries.mu_prod hs

omit [Fintype F] in
theorem support_valid {f : F[X]} (hf : f.Monic) :
    Valid (normalizedFactors f).toFinset := by
  intro p hp
  obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
    (Multiset.mem_toFinset.mp hp)
  exact ⟨hm,hi⟩

theorem mu_divisors {f : F[X]} (hf : IsMonicOfDegree f n) :
    ∑ g ∈ monDiv n f, mu g = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    have he := hf.monic.natDegree_eq_zero.mp hf.natDegree_eq
    subst f
    simp [monDiv,mu,sum_filter]
  let T := (normalizedFactors f).toFinset
  have ht : Valid T := support_valid hf.monic
  have mem (p : F[X]) : p ∈ T ↔ Irreducible p ∧ p.Monic ∧ p ∣ f :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hf.ne_zero)
  have ht0 : T.Nonempty := by
    have hne : ¬IsUnit f := fun h => hn (hf.natDegree_eq.symm.trans
      (hf.monic.natDegree_eq_zero.mpr (hf.monic.eq_one_of_isUnit h)))
    obtain ⟨p,hm,hi,hd⟩ := exists_monic_irreducible_factor f hne
    exact ⟨p,(mem p).mpr ⟨hi,hm,hd⟩⟩
  have hc : ∑ u ∈ T.powerset, (-1:ℝ)^u.card = 0 := by
    have hh := Finset.prod_one_add (f := fun _ : F[X] => (-1:ℝ)) T
    simpa only [add_neg_cancel,prod_const,zero_pow (card_pos.mpr ht0).ne'] using hh.symm
  have he : (monDiv n f).filter Squarefree = T.powerset.image prodP := by
    ext g
    rw [mem_filter,mem_monDiv hf,mem_image]
    constructor
    · rintro ⟨⟨hm,hd⟩,hs⟩
      obtain ⟨u,hu,rfl⟩ := GFGSeries.represent hm hs
      refine ⟨u,mem_powerset.mpr ?_,rfl⟩
      intro p hp
      exact (mem p).mpr ⟨(hu _ hp).2,(hu _ hp).1,(hu.dvd.mp (dvd_refl _) _ hp).trans hd⟩
    · rintro ⟨u,hu,rfl⟩
      have hv := ht.sub (mem_powerset.mp hu)
      exact ⟨⟨hv.mon,hv.dvd.mpr (fun p hp => ((mem p).mp (mem_powerset.mp hu hp)).2.2)⟩,hv.sq⟩
  have hinj : Set.InjOn prodP (↑T.powerset : Set (Finset F[X])) := by
    intro u hu v hv he
    have h1 := ht.sub (mem_powerset.mp hu)
    have h2 := ht.sub (mem_powerset.mp hv)
    ext p
    by_cases hp : p ∈ T
    · rw [← h1.mem (ht _ hp),← h2.mem (ht _ hp),he]
    · exact iff_of_false (fun h => hp (mem_powerset.mp hu h)) (fun h => hp (mem_powerset.mp hv h))
  rw [ite_eq_right hn,← hc]
  have hfilter : (∑ g ∈ monDiv n f, mu g) = ∑ g ∈ monDiv n f with Squarefree g, mu g := by
    rw [sum_filter]
    apply sum_congr rfl
    intro g _
    split
    · rfl
    · rename_i hg; simp [mu,hg]
  rw [hfilter,he,sum_image hinj]
  exact sum_congr rfl fun u hu => mu_valid (ht.sub (mem_powerset.mp hu))

theorem mu_by_degree {f : F[X]} (hf : IsMonicOfDegree f n) :
    (∑ i ∈ range (n+1), ∑ g ∈ M F i with g ∣ f, (mu g : ℂ)) =
      if n = 0 then 1 else 0 := by
  have hh : (↑(range (n+1)) : Set ℕ).PairwiseDisjoint (M F) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun c hi hj => hij ?_
    exact (mem_M.mp hi).natDegree_eq.symm.trans (mem_M.mp hj).natDegree_eq
  have he := congrArg Complex.ofReal (mu_divisors hf)
  rw [monDiv,Complex.ofReal_sum,sum_filter,sum_biUnion hh] at he
  simpa only [sum_filter,apply_ite,Complex.ofReal_one,Complex.ofReal_zero] using he

def muSum (W : F[X] →* ℂ) (n : ℕ) := ∑ f ∈ M F n, (mu f : ℂ) * W f

theorem mu_convolution (W : F[X] →* ℂ) (n : ℕ) :
    (∑ i ∈ range (n+1), muSum W i * lCoeff W (n-i)) =
      if n = 0 then 1 else 0 := by
  calc
    _ = ∑ i ∈ range (n+1), ∑ f ∈ M F n,
        (∑ g ∈ M F i with g ∣ f, (mu g : ℂ)) * W f := by
      apply sum_congr rfl
      intro i hi
      have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [muSum,sum_mul,sum_filter,ite_mul,zero_mul]
      rw [sum_comm (s := M F n)]
      apply sum_congr rfl
      intro g hg
      rw [← sum_filter,factor_sum_complex hle (mem_M.mp hg)]
      unfold lCoeff
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [map_mul,mul_assoc]
    _ = ∑ f ∈ M F n, (if n = 0 then (1:ℂ) else 0) * W f := by
      rw [sum_comm]
      refine sum_congr rfl fun f hf => ?_
      rw [← sum_mul,mu_by_degree (mem_M.mp hf)]
    _ = _ := by by_cases hn : n = 0 <;> simp [hn]

theorem mu_series (W : F[X] →* ℂ) :
    PowerSeries.mk (muSum W) = (PowerSeries.mk (lCoeff W))⁻¹ := by
  have h : PowerSeries.constantCoeff (PowerSeries.mk (lCoeff W)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,lCoeff_zero]
    exact one_ne_zero
  have he : PowerSeries.mk (muSum W) * PowerSeries.mk (lCoeff W) = 1 := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one]
    simp only [PowerSeries.coeff_mk]
    exact mu_convolution W n
  rw [← one_mul ((PowerSeries.mk (lCoeff W))⁻¹),← he,mul_assoc,PowerSeries.mul_inv_cancel _ h,mul_one]

end
end GFG
end

/- Logarithm -/
section
namespace GFG
noncomputable section
open Polynomial Finset
open scoped Classical

lemma logDeriv_mul_eq {A B : PowerSeries ℂ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (hB : PowerSeries.constantCoeff B ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (A * B) * (A * B)⁻¹ =
      PowerSeries.X * PowerSeries.derivative A * A⁻¹ +
        PowerSeries.X * PowerSeries.derivative B * B⁻¹ := by
  rw [Derivation.leibniz, PowerSeries.mul_inv_rev]
  simp only [smul_eq_mul]
  have hAA : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hA
  have hBB : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B hB
  calc
    PowerSeries.X * (A * PowerSeries.derivative B + B * PowerSeries.derivative A) *
        (B⁻¹ * A⁻¹)
      = (PowerSeries.X * PowerSeries.derivative A * A⁻¹) * (B * B⁻¹) +
          (PowerSeries.X * PowerSeries.derivative B * B⁻¹) * (A * A⁻¹) := by ring
    _ = PowerSeries.X * PowerSeries.derivative A * A⁻¹ +
          PowerSeries.X * PowerSeries.derivative B * B⁻¹ := by rw [hAA, hBB, mul_one, mul_one]

lemma logDeriv_multiset_prod (s : Multiset (PowerSeries ℂ))
    (hf : ∀ f ∈ s, PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.X * PowerSeries.derivative s.prod * s.prod⁻¹ =
      (s.map (fun f => PowerSeries.X * PowerSeries.derivative f * f⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha0 : PowerSeries.constantCoeff a ≠ 0 := hf a (Multiset.mem_cons_self a s)
    have hs0 : PowerSeries.constantCoeff s.prod ≠ 0 := by
      rw [map_multiset_prod]
      exact Multiset.prod_ne_zero fun h0 => by
        obtain ⟨f, hfmem, hfc0⟩ := Multiset.mem_map.mp h0
        exact hf f (Multiset.mem_cons_of_mem hfmem) hfc0
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      logDeriv_mul_eq ha0 hs0, ih fun f hfm => hf f (Multiset.mem_cons_of_mem hfm)]

theorem poly_normalized_roots (L : ℂ[X]) (hL0 : L.eval 0 = 1) :
    L = ((L.roots.map (fun r => r⁻¹)).map (fun α => 1 - C α * X)).prod := by
  have hsplit : L.Splits := IsAlgClosed.splits L
  have hprod := hsplit.eq_prod_roots
  have hnonzero : ∀ r ∈ L.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hL_ne : L ≠ 0 := fun hL => by
      have h0 : L.eval 0 = 0 := by rw [hL, eval_zero]
      rw [hL0] at h0
      exact one_ne_zero h0
    have hroot : L.IsRoot 0 := (mem_roots hL_ne).mp hr
    rw [IsRoot, hL0] at hroot
    exact one_ne_zero hroot
  have hlin : (L.roots.map (fun r => X - C r)).prod =
      (L.roots.map (fun r => C (-r))).prod *
        (L.roots.map (fun r => 1 - C r⁻¹ * X)).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun r hr => ?_
    have hr0 := hnonzero r hr
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
    simp [hr0]
    ring
  have hL_fac : L = C (L.leadingCoeff * (L.roots.map (fun r => -r)).prod) *
      (L.roots.map (fun r => 1 - C r⁻¹ * X)).prod := by
    conv_lhs => rw [hprod, hlin]
    have hc : (L.roots.map (fun r => C (-r))).prod = C (L.roots.map (fun r => -r)).prod := by
      have hmap : L.roots.map (fun r => C (-r)) = (L.roots.map (fun x => -x)).map C := by
        rw [Multiset.map_map]; rfl
      rw [hmap, map_multiset_prod]
    rw [hc, C_mul, mul_assoc]
  have hev := congrArg (eval (0 : ℂ)) hL_fac
  rw [hL0, eval_mul, eval_C, eval_multiset_prod] at hev
  have hev1 : (Multiset.map (eval 0) (L.roots.map (fun r => 1 - C r⁻¹ * X))).prod = 1 := by
    rw [Multiset.map_map]
    have h1 : Multiset.map ((eval 0) ∘ (fun r : ℂ => 1 - C r⁻¹ * X)) L.roots =
        Multiset.map (fun _ => (1 : ℂ)) L.roots :=
      Multiset.map_congr rfl fun r _ => by simp
    rw [h1, Multiset.prod_map_one]
  rw [hev1, mul_one] at hev
  conv_lhs => rw [hL_fac, ← hev, C_1, one_mul]
  rw [Multiset.map_map]
  rfl

theorem log_linear (a : ℂ) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n
      (PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C a * PowerSeries.X) *
      (1 - PowerSeries.C a * PowerSeries.X)⁻¹) = -(a ^ n) := by
  let u : PowerSeries ℂ := 1 - PowerSeries.C a * PowerSeries.X
  have h0 : PowerSeries.constantCoeff u ≠ 0 := by simp [u]
  have hd : PowerSeries.X * PowerSeries.derivative u = u - 1 := by
    have hm := PowerSeries.derivative_C_mul_X_pow a 1
    simp only [pow_one,Nat.cast_one,mul_one,Nat.sub_self,pow_zero] at hm
    unfold u
    rw [map_sub,PowerSeries.derivative_one,hm]
    ring
  have hpow (k : ℕ) : PowerSeries.coeff k (u⁻¹) = a ^ k := by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      have he := congrArg (PowerSeries.coeff (k+1)) (PowerSeries.mul_inv_cancel u h0)
      rw [show u = 1 - PowerSeries.C a * PowerSeries.X from rfl, sub_mul,one_mul,
        map_sub,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_one,ite_eq_right (Nat.succ_ne_zero _),sub_eq_zero] at he
      rw [pow_succ',← ih]
      exact he
  change PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative u * u⁻¹) = _
  rw [hd, sub_mul,PowerSeries.mul_inv_cancel u h0,one_mul,map_sub,PowerSeries.coeff_one,
    ite_eq_right hn.ne',zero_sub,hpow]

theorem log_polynomial (L : ℂ[X]) (hL0 : L.eval 0 = 1) {k : ℕ} (hk : 0 < k) :
    PowerSeries.coeff k
      (PowerSeries.X * PowerSeries.derivative (L : PowerSeries ℂ) * (L : PowerSeries ℂ)⁻¹) =
      -((L.roots.map (·⁻¹)).map (fun z => z ^ k)).sum := by
  let αs := L.roots.map (·⁻¹)
  let Lps : PowerSeries ℂ := L
  have hLps_eq : Lps =
      (αs.map (fun α => 1 - PowerSeries.C α * PowerSeries.X)).prod := by
    dsimp [Lps, αs]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    conv_lhs => rw [poly_normalized_roots L hL0]
    rw [map_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => ?_)
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  change PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative Lps * Lps⁻¹) = _
  rw [hLps_eq,logDeriv_multiset_prod]
  · rw [map_multiset_sum,Multiset.map_map,Multiset.map_map]
    have he : -((αs.map (fun z => z ^ k)).sum) =
        ((αs.map (fun z => z ^ k)).map Neg.neg).sum := by
      rw [Multiset.sum_map_neg]
      simp
    rw [he, Multiset.map_map Neg.neg (fun z => z ^ k) αs]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro z _
    simp only [Function.comp_apply]
    rw [log_linear _ hk]
  · intro f hf
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hf
    simp

end
end GFG
end

/- Coset -/
section
namespace GFGStep
noncomputable section
open Polynomial Finset BigOperators
open scoped Classical

section RootCountingAndMain

lemma dvd_pow_of_hasseDeriv_eq_zero {K : Type*} [Field K] {Φ : K[X]} {x : K} {M : ℕ}
    (hderiv : ∀ b < M, (hasseDeriv b Φ).eval x = 0) :
    (X - C x) ^ M ∣ Φ := by
  have hcomp : Polynomial.X ^ M ∣ taylor x Φ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro b hb
    rw [taylor_coeff]
    exact hderiv b hb
  rcases hcomp with ⟨q, hq⟩
  have hid := congrArg (fun p : K[X] => p.comp (X - C x)) hq
  have hL : (taylor x Φ).comp (X - C x) = Φ := by
    dsimp [taylor]
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [hL, mul_comp, pow_comp, X_comp] at hid
  exact ⟨q.comp (X - C x), hid⟩

lemma stepanov_param_ineqs {E d' R : ℕ} (hd'2 : 2 ≤ d')
    (hR_big : 100 * (E + 2) ^ 2 * d' ^ 2 ≤ R) :
    0 < (R * R) / (4 * d' * (E + 2)) ∧
    0 < R / d' + 8 * (E + 2) ^ 2 * d' ∧
    R * ((R * R) / (4 * d' * (E + 2)) + R * E + (R / d' + 8 * (E + 2) ^ 2 * d')) <
      d' * (R / d' + 8 * (E + 2) ^ 2 * d') * ((R * R) / (4 * d' * (E + 2))) ∧
    d' * ((R * R) / (4 * d' * (E + 2)) + (d' - 1) * E) < R * R := by
  set Q := R * R
  set K₁ := 8 * (E + 2) ^ 2 * d'
  set J := R / d' + K₁
  set D_g := Q / (4 * d' * (E + 2))
  have hE2_le : E + 2 ≤ (E + 2) ^ 2 := by
    calc E + 2 = (E + 2) * 1 := (mul_one _).symm
      _ ≤ (E + 2) * (E + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (E + 2) ^ 2 := (sq _).symm
  have hd_le : d' ≤ d' ^ 2 := by
    calc d' = d' * 1 := (mul_one _).symm
      _ ≤ d' * d' := Nat.mul_le_mul_left _ (by omega)
      _ = d' ^ 2 := (sq _).symm
  have hE2_ge4 : 4 ≤ (E + 2) ^ 2 := by
    have : 2 * 2 ≤ (E + 2) * (E + 2) := Nat.mul_le_mul (by omega) (by omega)
    simpa [sq] using this
  have hd_ge4 : 4 ≤ d' ^ 2 := by
    have : 2 * 2 ≤ d' * d' := Nat.mul_le_mul hd'2 hd'2
    simpa [sq] using this
  have hR_ge1600 : 1600 ≤ R := by
    have h1 : 100 * 4 * 4 ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by gcongr
    omega
  have hR_le_Q : R ≤ Q := by
    change R ≤ R * R
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * R := Nat.mul_le_mul_left R (by omega)
  have h100_le_R : 100 * (E + 2) * d' ≤ R := by
    have h1 : 100 * (E + 2) * d' ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by gcongr
    exact h1.trans hR_big
  have h8_le_R : 8 * d' * (E + 2) ≤ R := by
    have h1 : 8 * d' * (E + 2) = 8 * (E + 2) * d' := by ring
    have h2 : 8 * (E + 2) * d' ≤ 100 * (E + 2) * d' := by gcongr; norm_num
    exact (h1.le.trans h2).trans h100_le_R
  have h4_le_Q : 4 * d' * (E + 2) ≤ Q := by
    have : 4 * d' * (E + 2) ≤ 8 * d' * (E + 2) := by
      have : 4 * (d' * (E + 2)) ≤ 8 * (d' * (E + 2)) := Nat.mul_le_mul_right _ (by norm_num)
      linarith
    exact (this.trans h8_le_R).trans hR_le_Q
  have hD_g_pos : 0 < D_g := Nat.div_pos h4_le_Q (by positivity)
  have hK₁_pos : 0 < K₁ := by positivity
  have hJ_pos : 0 < J := Nat.add_pos_right _ hK₁_pos
  have hdim_lt : R * (D_g + R * E + J) < d' * J * D_g := by
    have h1 : R < d' * (R / d') + d' := by
      have hdm := Nat.div_add_mod R d'
      have hmod := Nat.mod_lt R (by omega : 0 < d')
      omega
    have hdK1 : d' * K₁ = 8 * ((E + 2) ^ 2 * d' ^ 2) := by
      change d' * (8 * (E + 2) ^ 2 * d') = _; ring
    have hd_le_big : d' ≤ (E + 2) ^ 2 * d' ^ 2 := by
      calc d' = 1 * d' := (one_mul d').symm
        _ ≤ (E + 2) ^ 2 * d' ^ 2 := Nat.mul_le_mul (by omega) hd_le
    have hK₁_d' : 7 * (E + 2) ^ 2 * d' ^ 2 ≤ d' * K₁ - d' := by
      have h7 : 7 * (E + 2) ^ 2 * d' ^ 2 = 7 * ((E + 2) ^ 2 * d' ^ 2) := by ring
      omega
    have hdJ_eq : d' * J = d' * (R / d') + d' * K₁ := Nat.mul_add d' (R / d') K₁
    have hdJM : 7 * (E + 2) ^ 2 * d' ^ 2 ≤ d' * J - R := by omega
    have hQ_div : Q ≤ 4 * d' * (E + 2) * D_g + 4 * d' * (E + 2) := by
      have hdm := Nat.div_add_mod Q (4 * d' * (E + 2))
      have hmod := Nat.mod_lt Q (by positivity : 0 < 4 * d' * (E + 2))
      change 4 * d' * (E + 2) * D_g + Q % (4 * d' * (E + 2)) = Q at hdm
      omega
    have h8_le_Q : 8 * d' * (E + 2) ≤ Q := h8_le_R.trans hR_le_Q
    have hD_g_lb : Q / 2 ≤ 4 * d' * (E + 2) * D_g := by
      have h2 : 2 * (4 * d' * (E + 2)) = 8 * d' * (E + 2) := by ring
      omega
    have hJ_le : J ≤ R := by
      have h1' : R / d' ≤ R / 2 := Nat.div_le_div_left hd'2 (by omega)
      have h2' : 8 * K₁ ≤ R := by
        have hmul : 8 * K₁ = 64 * (E + 2) ^ 2 * d' := by change 8 * (8 * (E + 2) ^ 2 * d') = _; ring
        have hle : 64 * (E + 2) ^ 2 * d' ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by
          calc 64 * (E + 2) ^ 2 * d' ≤ 100 * (E + 2) ^ 2 * d' := by gcongr; norm_num
            _ ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := Nat.mul_le_mul_left _ hd_le
        exact (hmul.le.trans hle).trans hR_big
      omega
    have hLHS : R * (R * E + J) ≤ (E + 2) * Q := by
      calc
        R * (R * E + J) ≤ R * (R * E + R) := by gcongr
        _ = (E + 1) * Q := by change _ = (E + 1) * (R * R); ring
        _ ≤ (E + 2) * Q := Nat.mul_le_mul_right Q (by omega)
    have hRHS : (E + 2) * Q < (d' * J - R) * D_g := by
      have hmul1 : 7 * (E + 2) * d' * (4 * d' * (E + 2) * D_g) =
          4 * (7 * (E + 2) ^ 2 * d' ^ 2 * D_g) := by ring
      have hQ_ge16 : 16 ≤ Q := (by norm_num : 16 ≤ 1600).trans (hR_ge1600.trans hR_le_Q)
      have h4Q_lt : 4 * Q < 14 * (Q / 2) := by omega
      have h14_le : 14 * (Q / 2) ≤ 7 * d' * (Q / 2) := by
        have : 14 ≤ 7 * d' := by omega
        exact Nat.mul_le_mul_right (Q / 2) this
      have hmul2 : (E + 2) * Q * 4 < 7 * (E + 2) * d' * (Q / 2) := by
        have hL : (E + 2) * Q * 4 = (E + 2) * (4 * Q) := by ring
        have hR : 7 * (E + 2) * d' * (Q / 2) = (E + 2) * (7 * d' * (Q / 2)) := by ring
        rw [hL, hR]
        exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h4Q_lt h14_le) (by omega)
      have hmul3 : 7 * (E + 2) * d' * (Q / 2) ≤ 7 * (E + 2) * d' * (4 * d' * (E + 2) * D_g) :=
        Nat.mul_le_mul_left _ hD_g_lb
      have hmul4 : 7 * (E + 2) ^ 2 * d' ^ 2 * D_g ≤ (d' * J - R) * D_g :=
        Nat.mul_le_mul_right D_g hdJM
      omega
    have hR_le_dJ : R ≤ d' * J := by
      have hd_le_dK : d' ≤ d' * K₁ := Nat.le_mul_of_pos_right d' hK₁_pos
      omega
    have hsub_mul : (d' * J - R) * D_g = d' * J * D_g - R * D_g := Nat.sub_mul _ _ _
    have hRD_le : R * D_g ≤ d' * J * D_g := Nat.mul_le_mul_right D_g hR_le_dJ
    have hdist : R * (D_g + R * E + J) = R * D_g + R * (R * E + J) := by ring
    omega
  have hdeg_lt : d' * (D_g + (d' - 1) * E) < Q := by
    have h1 : d' * D_g ≤ Q / 4 := by
      have hmul_le : (4 * d' * (E + 2)) * D_g ≤ Q := Nat.mul_div_le Q _
      have h4_le : 4 * (d' * D_g) ≤ (4 * d' * (E + 2)) * D_g := by
        have h1' : 4 * (d' * D_g) = (4 * d' * 1) * D_g := by ring
        rw [h1']
        exact Nat.mul_le_mul_right D_g (Nat.mul_le_mul_left (4 * d') (by omega))
      omega
    have h2 : d' * ((d' - 1) * E) ≤ R := by
      have hle1 : d' * ((d' - 1) * E) ≤ d' ^ 2 * (E + 2) := by
        have ha : (d' - 1) * E ≤ d' * (E + 2) := Nat.mul_le_mul (Nat.sub_le d' 1) (by omega)
        calc d' * ((d' - 1) * E) ≤ d' * (d' * (E + 2)) := Nat.mul_le_mul_left d' ha
          _ = d' ^ 2 * (E + 2) := by ring
      have hle2 : d' ^ 2 * (E + 2) ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by
        calc d' ^ 2 * (E + 2) = 1 * (E + 2) * d' ^ 2 := by ring
          _ ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by gcongr; norm_num
      exact (hle1.trans hle2).trans hR_big
    have hR_le_half : R ≤ Q / 2 := by
      have h2R : 2 * R ≤ Q := by
        change 2 * R ≤ R * R
        exact Nat.mul_le_mul_right R (by omega)
      omega
    have hdist : d' * (D_g + (d' - 1) * E) = d' * D_g + d' * ((d' - 1) * E) := by ring
    have hQ4 : Q / 4 + Q / 2 < Q := by
      have : 4 ≤ Q := (by norm_num : 4 ≤ 1600).trans (hR_ge1600.trans hR_le_Q)
      omega
    omega
  exact ⟨hD_g_pos, hJ_pos, hdim_lt, hdeg_lt⟩

end RootCountingAndMain

end
end GFGStep
end

/- Ray -/
section
namespace GFGStep
noncomputable section
open Polynomial Finset BigOperators
open scoped Classical

lemma sum_multiset_map_eq_sum_count {M : Multiset ℂ} {T : Finset ℂ}
    (hMT : ∀ x ∈ M, x ∈ T) (f : ℂ → ℂ) :
    (M.map f).sum = ∑ x ∈ T, (M.count x : ℂ) * f x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have haT : a ∈ T := hMT a (Multiset.mem_cons_self a s)
    have hsT : ∀ x ∈ s, x ∈ T := fun x hx => hMT x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, ih hsT]
    have hsplit : ∀ x ∈ T, (((Multiset.count x (a ::ₘ s)) : ℂ) * f x) =
        (if x = a then f a else 0) + (s.count x : ℂ) * f x := by
      intro x _
      by_cases hxa : x = a
      · subst hxa; simp [Multiset.count_cons_self]; ring
      · simp [Multiset.count_cons_of_ne hxa, hxa]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [haT]

lemma ray_limit_norm_le_sqrt (αs : Multiset ℂ) {q : ℝ} (hq : 0 < q)
    (hbound : ∃ (k₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k ≥ k₀,
      ‖(αs.map (fun α => α ^ (2 * k))).sum‖ ≤ C * q ^ k) :
    ∀ α ∈ αs, ‖α‖ ≤ Real.sqrt q := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨α₀, hα₀_mem, hα₀_gt⟩ := hcontra
  obtain ⟨k₀, C, hC0, hk_bound⟩ := hbound
  let βs : Multiset ℂ := αs.map (fun α => α ^ 2)
  let S : Finset ℂ := βs.toFinset
  let γ₀ : ℂ := α₀ ^ 2
  have hγ₀_mem : γ₀ ∈ S := Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hα₀_mem)
  have hS_ne : S.Nonempty := ⟨γ₀, hγ₀_mem⟩
  obtain ⟨γ₁, hγ₁_mem, hγ₁_max⟩ := Finset.exists_max_image S (fun γ => ‖γ‖) hS_ne
  let M : ℝ := ‖γ₁‖
  have hq_lt_γ₀ : q < ‖γ₀‖ := by
    have h1 : Real.sqrt q < ‖α₀‖ := hα₀_gt
    have h2 : (Real.sqrt q) ^ 2 < ‖α₀‖ ^ 2 := by nlinarith [Real.sqrt_nonneg q]
    rw [Real.sq_sqrt hq.le] at h2
    simpa [γ₀, norm_pow] using h2
  have hq_lt_M : q < M := hq_lt_γ₀.trans_le (hγ₁_max γ₀ hγ₀_mem)
  have hM_pos : 0 < M := hq.trans hq_lt_M
  have hγ₁_ne0 : γ₁ ≠ 0 := norm_pos_iff.mp hM_pos
  have hsum_eq : ∀ k : ℕ, (αs.map (fun α => α ^ (2 * k))).sum =
      ∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k := by
    intro k
    have hmap : αs.map (fun α => α ^ (2 * k)) = βs.map (fun γ => γ ^ k) := by
      dsimp [βs]
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun α _ => ?_
      change α ^ (2 * k) = (α ^ 2) ^ k
      rw [pow_mul]
    rw [hmap]
    exact sum_multiset_map_eq_sum_count (fun γ hγ => Multiset.mem_toFinset.mpr hγ) (fun γ => γ ^ k)
  let m₁ : ℕ := βs.count γ₁
  have hm₁_pos : 1 ≤ m₁ := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hγ₁_mem)
  have hm₁_ge1 : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁_pos
  have hdiff_ne : ∀ γ ∈ S.erase γ₁, ‖1 - γ * γ₁⁻¹‖ ≠ 0 := by
    intro γ hγ
    rw [Finset.mem_erase] at hγ
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro heq
    have : γ = γ₁ := by
      have := congrArg (· * γ₁) heq.symm
      simpa [mul_assoc, inv_mul_cancel₀ hγ₁_ne0] using this
    exact hγ.1 this
  let K₀ : ℝ := ∑ k ∈ Finset.range k₀, ‖∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k‖ * M⁻¹ ^ k
  have hK₀_nn : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity)
  have hqM_lt : q / M < 1 := (div_lt_one hM_pos).mpr hq_lt_M
  have h1qM_pos : 0 < 1 - q / M := sub_pos.mpr hqM_lt
  let B₀ : ℝ := K₀ + C / (1 - q / M)
  have hB₀_nn : 0 ≤ B₀ := add_nonneg hK₀_nn (div_nonneg hC0 h1qM_pos.le)
  let E_sum : ℝ := ∑ γ ∈ S.erase γ₁, 4 * (βs.count γ : ℝ) / ‖1 - γ * γ₁⁻¹‖
  have hE_nn : 0 ≤ E_sum := Finset.sum_nonneg fun γ _ => div_nonneg (by positivity) (norm_nonneg _)
  let T_inv : ℝ := ∑ γ ∈ S.erase γ₁, 1 / ‖1 - γ * γ₁⁻¹‖
  have hT_nn : 0 ≤ T_inv := Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (norm_nonneg _)
  let η : ℝ := 1 / (4 + 2 * T_inv + 4 * (B₀ + E_sum + 2))
  have hden_pos : 0 < 4 + 2 * T_inv + 4 * (B₀ + E_sum + 2) := by positivity
  have hden_ge4 : 4 ≤ 4 + 2 * T_inv + 4 * (B₀ + E_sum + 2) := by linarith
  have hη_pos : 0 < η := div_pos zero_lt_one hden_pos
  have hη_le_half : η ≤ 1 / 2 := by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let r : ℝ := 1 - η
  have hr_pos : 0 < r := by
    have : η < 1 := hη_le_half.trans_lt (by norm_num)
    exact sub_pos.mpr this
  have hr_lt : r < 1 := sub_lt_self 1 hη_pos
  have hη_le_half_diff : ∀ γ ∈ S.erase γ₁, η ≤ ‖1 - γ * γ₁⁻¹‖ / 2 := by
    intro γ hγ
    have hpos_d : 0 < ‖1 - γ * γ₁⁻¹‖ := lt_of_le_of_ne (norm_nonneg _) (hdiff_ne γ hγ).symm
    have hle_T : 1 / ‖1 - γ * γ₁⁻¹‖ ≤ T_inv :=
      Finset.single_le_sum (fun _ _ => div_nonneg zero_le_one (norm_nonneg _)) hγ
    have h2 : 2 / ‖1 - γ * γ₁⁻¹‖ ≤ 4 + 2 * T_inv + 4 * (B₀ + E_sum + 2) := by
      have : 2 / ‖1 - γ * γ₁⁻¹‖ = 2 * (1 / ‖1 - γ * γ₁⁻¹‖) := by ring
      rw [this]
      linarith
    dsimp [η]
    calc
      1 / (4 + 2 * T_inv + 4 * (B₀ + E_sum + 2))
        ≤ 1 / (2 / ‖1 - γ * γ₁⁻¹‖) := one_div_le_one_div_of_le (by positivity) h2
      _ = ‖1 - γ * γ₁⁻¹‖ / 2 := by rw [one_div_div]
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hr_lt
  let N : ℕ := max k₀ N₀
  have hk₀_le_N : k₀ ≤ N := le_max_left _ _
  have hrN_lt : r ^ N ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt.le (le_max_right k₀ N₀)).trans hN₀.le
  let z : ℂ := (r : ℂ) * γ₁⁻¹
  have hz_norm : ‖z‖ = r * M⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_inv]
  have hγz_lt : ∀ γ ∈ S, ‖γ * z‖ ≤ r := by
    intro γ hγ
    rw [norm_mul, hz_norm]
    have hleM : ‖γ‖ ≤ M := hγ₁_max γ hγ
    have hdiv1 : ‖γ‖ * M⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hM_pos).mpr hleM
    calc
      ‖γ‖ * (r * M⁻¹) = (‖γ‖ * M⁻¹) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hdiv1 hr_pos.le
      _ = r := one_mul r
  have hid : (∑ k ∈ Finset.range N, (∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k) =
      ∑ γ ∈ S, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have hne1 : 1 - γ * z ≠ 0 := by
      intro h0
      have h1 : ‖γ * z‖ = 1 := by
        have := sub_eq_zero.mp h0
        rw [← this, norm_one]
      have hle := hγz_lt γ hγ
      linarith
    have hmul_pow : (∑ x ∈ Finset.range N, (βs.count γ : ℂ) * γ ^ x * z ^ x) =
        (βs.count γ : ℂ) * ∑ x ∈ Finset.range N, (γ * z) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [z]
      ring
    rw [hmul_pow]
    congr 1
    exact eq_div_of_mul_eq hne1 (geom_sum_mul_neg (γ * z) N)
  have hLHS_ub : ‖∑ k ∈ Finset.range N, (∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k‖ ≤ B₀ := by
    have hsplit_range : Finset.range N = Finset.range k₀ ∪ Finset.Ico k₀ N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_range : Disjoint (Finset.range k₀) (Finset.Ico k₀ N) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [hsplit_range, Finset.sum_union hdisj_range]
    refine (norm_add_le _ _).trans ?_
    have hpart1 : ‖∑ k ∈ Finset.range k₀, (∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k‖ ≤ K₀ := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_pow, hz_norm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) hr_lt.le) k
    have hpart2 : ‖∑ k ∈ Finset.Ico k₀ N, (∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k‖ ≤
        C / (1 - q / M) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm2 : ∀ k ∈ Finset.Ico k₀ N,
          ‖(∑ γ ∈ S, (βs.count γ : ℂ) * γ ^ k) * z ^ k‖ ≤ C * (q / M) ^ k := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [norm_mul, norm_pow, hz_norm, ← hsum_eq k]
        have h1 := hk_bound k hk.1
        have h2 : (r * M⁻¹) ^ k ≤ (M⁻¹) ^ k :=
          pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) hr_lt.le) k
        calc
          ‖(αs.map (fun α => α ^ (2 * k))).sum‖ * (r * M⁻¹) ^ k
            ≤ (C * q ^ k) * (M⁻¹) ^ k := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = C * (q / M) ^ k := by rw [div_eq_mul_inv, mul_pow]; ring
      refine (Finset.sum_le_sum hterm2).trans ?_
      rw [← Finset.mul_sum]
      have hsub_sum : ∑ k ∈ Finset.Ico k₀ N, (q / M) ^ k ≤ ∑ k ∈ Finset.range N, (q / M) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun _ _ _ => by positivity
      have hbound_geom : ∑ k ∈ Finset.range N, (q / M) ^ k ≤ 1 / (1 - q / M) := by
        have hgeom : (∑ k ∈ Finset.range N, (q / M) ^ k) * (1 - q / M) = 1 - (q / M) ^ N :=
          geom_sum_mul_neg (q / M) N
        rw [le_div_iff₀ h1qM_pos, hgeom]
        exact sub_le_self 1 (pow_nonneg (by positivity) N)
      calc
        C * ∑ k ∈ Finset.Ico k₀ N, (q / M) ^ k
          ≤ C * ∑ k ∈ Finset.range N, (q / M) ^ k :=
              mul_le_mul_of_nonneg_left hsub_sum hC0
        _ ≤ C * (1 / (1 - q / M)) := mul_le_mul_of_nonneg_left hbound_geom hC0
        _ = C / (1 - q / M) := mul_one_div C (1 - q / M)
    exact add_le_add hpart1 hpart2
  have hRHS_lb : B₀ + 1 < ‖∑ γ ∈ S, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ := by
    rw [← Finset.add_sum_erase S _ hγ₁_mem]
    have hmain : (m₁ : ℝ) / (2 * η) ≤
        ‖(m₁ : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z))‖ := by
      have hγ₁z : γ₁ * z = (r : ℂ) := by
        dsimp [z]; rw [mul_left_comm, mul_inv_cancel₀ hγ₁_ne0, mul_one]
      rw [hγ₁z, norm_mul, Complex.norm_natCast, norm_div]
      have hnum : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - (r : ℂ) ^ N‖ := by
        have hrew : (1 : ℂ) - (r : ℂ) ^ N = ((1 - r ^ N : ℝ) : ℂ) := by push_cast; rfl
        rw [hrew, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr_pos.le hr_lt.le))]
        linarith [hrN_lt]
      have hden : ‖(1 : ℂ) - (r : ℂ)‖ = η := by
        have hrew : (1 : ℂ) - (r : ℂ) = (η : ℂ) := by dsimp [r]; push_cast; ring
        rw [hrew, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      rw [hden]
      calc
        (m₁ : ℝ) / (2 * η) = (m₁ : ℝ) * ((1 / 2) / η) := by ring
        _ ≤ (m₁ : ℝ) * (‖(1 : ℂ) - (r : ℂ) ^ N‖ / η) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hη_pos.le) (by positivity)
    have herr : ‖∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ ≤ E_sum := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun γ hγ => ?_
      rw [norm_mul, Complex.norm_natCast, norm_div]
      have hnum_ub : ‖1 - (γ * z) ^ N‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_pow]
        have hpow_le : ‖γ * z‖ ^ N ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) ((hγz_lt γ (Finset.erase_subset _ _ hγ)).trans hr_lt.le)
        linarith
      have hden_lb : ‖1 - γ * γ₁⁻¹‖ / 2 ≤ ‖1 - γ * z‖ := by
        have hrew : (1 : ℂ) - γ * γ₁⁻¹ = (1 - γ * z) - (η : ℂ) * (γ * γ₁⁻¹) := by
          dsimp [z, r]
          push_cast
          ring
        have htri : ‖1 - γ * γ₁⁻¹‖ ≤ ‖1 - γ * z‖ + η * ‖γ * γ₁⁻¹‖ := by
          rw [hrew]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
        have hgg₁ : ‖γ * γ₁⁻¹‖ ≤ 1 := by
          rw [norm_mul, norm_inv, ← div_eq_mul_inv]
          exact (div_le_one hM_pos).mpr (hγ₁_max γ (Finset.erase_subset _ _ hγ))
        have hη_h := hη_le_half_diff γ hγ
        have hmul_η : η * ‖γ * γ₁⁻¹‖ ≤ η := mul_le_of_le_one_right hη_pos.le hgg₁
        linarith
      have hpos_d : 0 < ‖1 - γ * γ₁⁻¹‖ / 2 :=
        half_pos (lt_of_le_of_ne (norm_nonneg _) (hdiff_ne γ hγ).symm)
      calc
        (βs.count γ : ℝ) * (‖1 - (γ * z) ^ N‖ / ‖1 - γ * z‖)
          ≤ (βs.count γ : ℝ) * (2 / (‖1 - γ * γ₁⁻¹‖ / 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div₀ (by norm_num) hnum_ub hpos_d hden_lb
        _ = 4 * (βs.count γ : ℝ) / ‖1 - γ * γ₁⁻¹‖ := by ring
    have hm_div : B₀ + E_sum + 1 < (m₁ : ℝ) / (2 * η) := by
      have hden_eq : 1 / (2 * η) = 2 + T_inv + 2 * (B₀ + E_sum + 2) := by
        dsimp [η]; field_simp [hden_pos.ne']; ring
      have h1 : B₀ + E_sum + 1 < 1 / (2 * η) := by
        rw [hden_eq]
        have : 0 ≤ B₀ := hB₀_nn
        have : 0 ≤ E_sum := hE_nn
        have : 0 ≤ T_inv := hT_nn
        linarith
      have h2 : 1 / (2 * η) ≤ (m₁ : ℝ) / (2 * η) :=
        div_le_div_of_nonneg_right hm₁_ge1 (by positivity)
      exact h1.trans_le h2
    have hrev := norm_sub_le_norm_add
      ((m₁ : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z)))
      (∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z)))
    have hmain' : (m₁ : ℝ) / (2 * η) ≤
        ‖(↑(βs.count γ₁) : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z))‖ := hmain
    have hlt1 : B₀ + 1 < (m₁ : ℝ) / (2 * η) - E_sum := by linarith
    have hle1 : (m₁ : ℝ) / (2 * η) - E_sum ≤
        ‖(↑(βs.count γ₁) : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z))‖ -
          ‖∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ := by
      linarith
    have hle2 : ‖(↑(βs.count γ₁) : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z))‖ -
        ‖∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ ≤
        ‖(↑(βs.count γ₁) : ℂ) * ((1 - (γ₁ * z) ^ N) / (1 - γ₁ * z)) +
          ∑ γ ∈ S.erase γ₁, (βs.count γ : ℂ) * ((1 - (γ * z) ^ N) / (1 - γ * z))‖ := by
      linarith
    exact hlt1.trans_le (hle1.trans hle2)
  rw [hid] at hLHS_ub
  exact absurd (hRHS_lb.trans_le hLHS_ub) (by linarith)

end
end GFGStep
end

/- Hayes -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

open GFGSeries (Valid prodP)
variable {s : Finset F[X]} {p : F[X]}

def leadingChar (ψ : AddChar F ℂ) : F[X] →* ℂ where
  toFun f := if f = 0 then 0 else ψ (normalize f).nextCoeff
  map_one' := by simp [Polynomial.nextCoeff]
  map_mul' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    simp only [ite_eq_right (mul_ne_zero hf hg),ite_eq_right hf,ite_eq_right hg,
      normalize_mul,Monic.nextCoeff_mul (monic_normalize hf) (monic_normalize hg),
      AddChar.map_add_eq_mul]

omit [Fintype F] in
theorem leadingChar_monic (ψ : AddChar F ℂ) (hp : p.Monic) :
    leadingChar ψ p = ψ p.nextCoeff := by
  change (if p = 0 then _ else _) = _
  rw [ite_eq_right hp.ne_zero,hp.normalize_eq_self]

omit [Fintype F] in
theorem next_translate {f g : F[X]} (hf : IsMonicOfDegree f n) (hn : 0 < n)
    (hg : g.degree < ↑n) : (f+g).nextCoeff = f.nextCoeff + g.coeff (n-1) := by
  have he := (GFGSeries.madd hf.monic n hf.natDegree_eq g).mpr
    (by rw [degree_eq_natDegree hf.ne_zero,hf.natDegree_eq]; exact hg)
  simp only [Polynomial.nextCoeff, hf.natDegree_eq, he.2, ite_eq_right hn.ne',coeff_add]

theorem leading_coeff_zero {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hn : 0 < n) :
    lCoeff (leadingChar ψ) n = 0 := by
  obtain ⟨t,ht⟩ : ∃ t : F, ψ t ≠ 1 := by
    by_contra! h
    exact hψ (by ext x; exact h x)
  let g : F[X] := C t * X^(n-1)
  have hg : g.degree < ↑n := by
    have ht0 : t ≠ 0 := fun h => ht (h ▸ ψ.map_zero_eq_one)
    unfold g
    rw [degree_C_mul_X_pow _ ht0]
    exact WithBot.coe_lt_coe.mpr (show n-1 < n by omega)
  have he : lCoeff (leadingChar ψ) n * ψ t = lCoeff (leadingChar ψ) n := by
    conv_rhs => rw [← translate_sum _ hg]
    rw [lCoeff, sum_mul]
    refine sum_congr rfl fun f hf => ?_
    rw [leadingChar_monic _ (mem_M.mp hf).monic,
      leadingChar_monic _ (mem_M.mp (translate_M hf hg)).monic,
      next_translate (mem_M.mp hf) hn hg, AddChar.map_add_eq_mul]
    simp [g]
  exact (mul_eq_zero.mp (show lCoeff (leadingChar ψ) n * (ψ t-1) = 0 by
    rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr ht)

end
end GFG
end

/- Sieve -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

open GFGSeries (Valid prodP)
variable {s : Finset F[X]} {p : F[X]}

open UniqueFactorizationMonoid

omit [Fintype F] in
theorem mu_mul_prime (hp : GFGSeries.Good p) {g : F[X]} (hg : g.Monic) :
    mu (p*g) = if IsCoprime g p then -mu g else 0 := by
  have he : Squarefree (p*g) ↔ IsCoprime g p ∧ Squarefree g := by
    rw [squarefree_mul_iff, hp.2.isRelPrime_iff_not_dvd,
      ← hp.2.coprime_iff_not_dvd,isCoprime_comm,and_iff_right hp.2.squarefree]
  simp only [mu,he,normalizedFactors_mul hp.2.ne_zero hg.ne_zero,
    normalizedFactors_irreducible hp.2,Multiset.card_add,Multiset.card_singleton,
    pow_add,pow_one]
  split_ifs <;> simp_all

def screened (W : F[X] →* ℂ) (c : F[X]) (n : ℕ) :=
  ∑ f ∈ M F n, if IsCoprime f c then (mu f : ℂ) * W f else 0

theorem screened_recur (W : F[X] →* ℂ) (hp : GFGSeries.Good p) (c : F[X]) (n : ℕ) :
    screened W c n - screened W (p*c) n =
      if p.natDegree ≤ n then
        -(if IsCoprime p c then W p else 0) * screened W (p*c) (n-p.natDegree)
      else 0 := by
  let g : F[X] → ℂ := fun f => if IsCoprime f c then (mu f:ℂ) * W f else 0
  have he : screened W c n - screened W (p*c) n = ∑ f ∈ M F n with p ∣ f, g f := by
    rw [screened,screened,← sum_sub_distrib,sum_filter]
    apply sum_congr rfl
    intro f _
    unfold g
    rw [IsCoprime.mul_right_iff, isCoprime_comm (x := f) (y := p),hp.2.coprime_iff_not_dvd]
    split_ifs <;> simp_all
  rw [he]
  split
  · rename_i hd
    rw [factor_sum_complex hd (show IsMonicOfDegree p p.natDegree from ⟨rfl,hp.1⟩),
      screened,mul_sum]
    apply sum_congr rfl
    intro f hf
    unfold g
    rw [IsCoprime.mul_left_iff,IsCoprime.mul_right_iff,mu_mul_prime hp (mem_M.mp hf).monic,map_mul]
    split_ifs <;> simp_all
    ring
  · rename_i hd
    apply sum_eq_zero
    intro f hf
    obtain ⟨hf,hg⟩ := mem_filter.mp hf
    exact (hd ((natDegree_le_of_dvd hg (mem_M.mp hf).ne_zero).trans_eq
      (mem_M.mp hf).natDegree_eq)).elim

theorem remove_primes (W : F[X] →* ℂ) {c : F[X]} (hc : c.Monic)
    (hW : ∀ p : F[X], GFGSeries.Good p → ‖W p‖ ≤ 1)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 2 ≤ R) (hu : ∀ n, ‖muSum W n‖ ≤ A * R^n)
    (n : ℕ) :
    ‖screened W c n‖ ≤ 2^c.natDegree * A * R^n := by
  have hr : 0 < R := by linarith
  induction c using WellFounded.induction (measure (fun f : F[X] => f.natDegree)).wf generalizing n with
  | h c ih =>
    by_cases hc1 : IsUnit c
    · rw [hc.eq_one_of_isUnit hc1]
      simpa [screened,muSum,isCoprime_one_right] using hu n
    obtain ⟨p,hm,hi,b,rfl⟩ := exists_monic_irreducible_factor c hc1
    have hp : GFGSeries.Good p := ⟨hm,hi⟩
    have hb := hm.of_mul_monic_left hc
    have hd : b.natDegree+1 ≤ (p*b).natDegree := by
      rw [hm.natDegree_mul hb,add_comm p.natDegree]
      exact Nat.add_le_add_left hp.pos _
    have hsmall := ih b (show b.natDegree < (p*b).natDegree from hd) hb
    let D := (2:ℝ)^(p*b).natDegree * A
    have hD : 0 ≤ D := by unfold D; positivity
    have hb' (l : ℕ) : ‖screened W b l‖ ≤ D/2 * R^l := by
      refine (hsmall l).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_right_comm,← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) hA
    change _ ≤ D * R^n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hc' : ‖screened W b n - screened W (p*b) n‖ ≤ D/2*R^n := by
        rw [screened_recur W hp]
        split
        · rename_i hn
          rw [norm_mul,norm_neg]
          have hle : ‖if IsCoprime p b then W p else 0‖ ≤ 1 := by
            split
            · exact hW _ hp
            · simp
          refine (mul_le_of_le_one_left (norm_nonneg _) hle).trans ?_
          have hl : n-p.natDegree < n := Nat.sub_lt (hp.pos.trans_le hn) hp.pos
          refine (ihn _ hl).trans ?_
          have hpow : 2 * R^(n-p.natDegree) ≤ R^n := by
            calc
              _ ≤ R * R^(n-p.natDegree) := by gcongr
              _ ≤ R^n := by
                rw [← pow_succ']
                exact pow_le_pow_right₀ (by linarith) hl
          exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hpow
            (show 0 ≤ D/2 by positivity))
        · rw [norm_zero]
          positivity
      have htri := norm_sub_le (screened W b n) (screened W b n - screened W (p*b) n)
      rw [sub_sub_cancel] at htri
      exact htri.trans ((add_le_add (hb' n) hc').trans_eq (by ring))

end
end GFG
end

/- Reciprocal -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

open GFGSeries (Valid prodP)
variable {s : Finset F[X]} {p : F[X]}

def reciprocal (S : Multiset ℂ) : PowerSeries ℂ :=
  ((S.map (fun z => 1 - PowerSeries.C z * PowerSeries.X)).prod)⁻¹

theorem reciprocal_zero (S : Multiset ℂ) : PowerSeries.coeff 0 (reciprocal S) = 1 := by
  rw [reciprocal,PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_inv,
    map_multiset_prod,Multiset.map_map]
  simp

theorem reciprocal_succ (S : Multiset ℂ) (z : ℂ) (n : ℕ) :
    PowerSeries.coeff (n+1) (reciprocal (z ::ₘ S)) =
      PowerSeries.coeff (n+1) (reciprocal S) + z * PowerSeries.coeff n (reciprocal (z ::ₘ S)) := by
  let p := 1 - PowerSeries.C z * PowerSeries.X
  have h0 : PowerSeries.constantCoeff p ≠ 0 := by simp [p]
  have he : reciprocal (z ::ₘ S) * p = reciprocal S := by
    rw [reciprocal,Multiset.map_cons,Multiset.prod_cons,PowerSeries.mul_inv_rev,
      mul_assoc,PowerSeries.inv_mul_cancel p h0,mul_one]
    rfl
  have hh := congrArg (PowerSeries.coeff (n+1)) he
  rw [show p = 1 - PowerSeries.C z * PowerSeries.X from rfl,mul_sub,mul_one,
    mul_comm (reciprocal _) (PowerSeries.C _ * _), mul_assoc,map_sub,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul] at hh
  exact sub_eq_iff_eq_add.mp hh

theorem reciprocal_estimate (S : Multiset ℂ) {r : ℝ} (hr : 0 ≤ r) (hz : ∀ z ∈ S, ‖z‖ ≤ r)
    (n : ℕ) :
    ‖PowerSeries.coeff n (reciprocal S)‖ ≤ (2:ℝ)^(S.card+n) * r^n := by
  induction S using Multiset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp [reciprocal_zero]
    | succ n =>
      simp only [reciprocal,Multiset.map_zero,Multiset.prod_zero,inv_one,
        PowerSeries.coeff_one,ite_eq_right (Nat.succ_ne_zero _), norm_zero]
      positivity
  | @cons z S ih =>
    have h1 := hz z (Multiset.mem_cons_self _ _)
    have h2 := ih (fun w hw => hz w (Multiset.mem_cons_of_mem hw))
    rw [Multiset.card_cons]
    induction n with
    | zero =>
      rw [reciprocal_zero,norm_one,pow_zero,mul_one]
      exact one_le_pow₀ (by norm_num)
    | succ n ihn =>
      rw [reciprocal_succ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      refine (add_le_add (h2 _) (mul_le_mul h1 ihn (norm_nonneg _) hr)).trans ?_
      simp only [pow_add,pow_one]
      exact le_of_eq (by ring)

end
end GFG
end

/- Uniform -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

open GFGSeries (Valid prodP)
variable {s : Finset F[X]} {p : F[X]}

theorem leading_coeff (ψ : AddChar F ℂ) (n : ℕ) :
    lCoeff (leadingChar ψ) n = (if ψ = 1 then (Fintype.card F : ℂ) else 0) ^ n := by
  by_cases hn : n = 0
  · rw [hn,lCoeff_zero,pow_zero]
  by_cases hψ : ψ = 1
  · rw [ite_eq_left hψ,lCoeff]
    subst ψ
    rw [sum_congr rfl (g := fun _ => (1:ℂ)) (fun f hf => by
      rw [leadingChar_monic _ (mem_M.mp hf).monic]
      rfl),sum_const,card_M,nsmul_eq_mul,mul_one,Nat.cast_pow]
  · rw [ite_eq_right hψ,zero_pow hn,leading_coeff_zero hψ (Nat.pos_of_ne_zero hn)]

theorem leading_mu_series (ψ : AddChar F ℂ) :
    PowerSeries.mk (muSum (leadingChar ψ)) =
      1 - PowerSeries.C (if ψ = 1 then (Fintype.card F : ℂ) else 0) * PowerSeries.X := by
  let u := PowerSeries.mk (lCoeff (leadingChar ψ))
  have hu : PowerSeries.constantCoeff u ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,lCoeff_zero]
    exact one_ne_zero
  let a := if ψ = 1 then (Fintype.card F : ℂ) else 0
  have he : (1 - PowerSeries.C a * PowerSeries.X) * u = 1 := by
    apply PowerSeries.ext
    intro i
    cases i with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,map_sub,map_mul,
        PowerSeries.constantCoeff_X,mul_zero,sub_zero,map_one,one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,
        lCoeff_zero,PowerSeries.coeff_one,ite_eq_left rfl]
    | succ i =>
      rw [sub_mul,one_mul,mul_assoc,map_sub,PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk,PowerSeries.coeff_mk,
        leading_coeff,leading_coeff,pow_succ',PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero _)]
      exact sub_self _
  rw [mu_series]
  change u⁻¹ = 1 - PowerSeries.C a * PowerSeries.X
  calc
    _ = ((1-PowerSeries.C a * PowerSeries.X) * u)*u⁻¹ := by rw [he,one_mul]
    _ = _ := by rw [mul_assoc,PowerSeries.mul_inv_cancel u hu,mul_one]

end
end GFG
end

/- AbsoluteClass -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

variable {a' y : K[X]} {A : ℝ}

theorem raw_estimate (ψ : AddChar K ℂ) (n : ℕ) :
    ‖muSum (leadingChar ψ) n‖ ≤ (Fintype.card K:ℝ) := by
  rw [← PowerSeries.coeff_mk n (muSum _),leading_mu_series,map_sub,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X,PowerSeries.coeff_one]
  split_ifs <;> simp <;> try omega
  all_goals exact Fintype.card_pos

theorem masked_estimate (ψ : AddChar K ℂ) (hg : g.Monic) (n : ℕ) :
    ‖screened (leadingChar ψ) g n‖ ≤
      2^g.natDegree * (Fintype.card K:ℝ) * 2^n := by
  apply remove_primes _ hg _ (by positivity) le_rfl
  · intro k
    exact (raw_estimate ψ k).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  intro f hf
  rw [leadingChar_monic ψ hf.1,AddChar.norm_apply]

def traceSum (n : ℕ) (g : K[X]) (b : K) : ℝ :=
  ∑ f ∈ GFG.M K n with IsCoprime f g ∧ f.nextCoeff = b, GFG.mu f

theorem trace_fourier (n : ℕ) (g : K[X]) (b : K) :
    ∑ ψ : AddChar K ℂ, screened (leadingChar ψ) g n * ψ (-b) =
      (traceSum n g b:ℂ) * Fintype.card K := by
  simp only [screened,sum_mul,traceSum,sum_filter,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  by_cases h : IsCoprime f g
  · simp only [ite_eq_left h,leadingChar_monic _ (mem_M.mp hf).monic,mul_assoc,
      ← AddChar.map_add_eq_mul,← mul_sum,AddChar.sum_apply_eq_ite,← sub_eq_add_neg,
      sub_eq_zero,and_iff_right h]
    split <;> simp
  simp [h]

theorem trace_estimate (n : ℕ) (hg : g.Monic) (b : K) :
    |traceSum n g b| ≤ 2^g.natDegree * (Fintype.card K:ℝ) * 2^n := by
  have hp : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_right _ hp
  rw [← Real.norm_eq_abs,← Complex.norm_real,← Complex.norm_natCast,← norm_mul,
    ← trace_fourier]
  apply (norm_sum_le _ _).trans
  have ht (ψ : AddChar K ℂ) : ‖screened (leadingChar ψ) g n * ψ (-b)‖ ≤
      2^g.natDegree * (Fintype.card K:ℝ) * 2^n := by
    rw [norm_mul,AddChar.norm_apply,mul_one]
    exact masked_estimate ψ hg n
  apply (sum_le_card_nsmul _ _ _ (fun ψ _ => ht ψ)).trans
  rw [card_univ,AddChar.card_eq,nsmul_eq_mul,mul_comm,Complex.norm_natCast]

def residues (g : K[X]) := (box K g.natDegree).filter fun r => IsCoprime r g

theorem enough_units (hm : 0 < g.natDegree) : Fintype.card K - 1 ≤ (residues g).card := by
  let s := (univ : Finset K).erase 0
  have hs : s.card = Fintype.card K - 1 := by simp [s]
  rw [← hs]
  apply card_le_card_of_injOn Polynomial.C
  · intro x hx
    have hn : x ≠ 0 := (mem_erase.mp hx).1
    refine mem_filter.mpr ⟨mem_box.mpr ?_, Polynomial.C x⁻¹,0,?_⟩
    · rw [degree_C hn];exact_mod_cast hm
    rw [zero_mul,add_zero,← map_mul,inv_mul_cancel₀ hn,map_one]
  exact Polynomial.C_injective.injOn

omit [Fintype K] in
theorem unit_of_dvd_sub (ha : IsCoprime a g) (h : g ∣ f - a) : IsCoprime f g := by
  obtain ⟨x,hx⟩ := h
  rw [sub_eq_iff_eq_add.mp hx]
  exact ha.mul_add_left_left x

omit [Fintype K] in
theorem mod_dvd (f g : K[X]) : g ∣ f - f %ₘ g := by
  rw [modByMonic_eq_sub_mul_div,sub_sub_cancel];exact dvd_mul_right _ _

theorem rem_mem (hg : g.Monic) (hf : IsCoprime f g) : f %ₘ g ∈ residues g := by
  refine mem_filter.mpr ⟨mem_box.mpr ?_,unit_of_dvd_sub hf ((dvd_neg.mpr (mod_dvd f g)) |>.trans ?_)⟩
  · rw [← degree_eq_natDegree hg.ne_zero]
    exact degree_modByMonic_lt _ hg
  rw [neg_sub]

theorem trace_residues (n : ℕ) (hg : g.Monic) (b : K) :
    ∑ r ∈ residues g, run n g r b = traceSum n g b := by
  let s := (GFG.M K n).filter fun f => IsCoprime f g ∧ f.nextCoeff = b
  have h (f) (hf : f ∈ s) : f %ₘ g ∈ residues g :=
    rem_mem hg (mem_filter.mp hf).2.1
  unfold traceSum
  rw [← sum_fiberwise_of_maps_to (g:=fun f => f %ₘ g) h]
  refine sum_congr rfl fun r hr => sum_congr ?_ fun _ _ => rfl
  obtain ⟨hr,hc⟩ := mem_filter.mp hr
  have he : r %ₘ g = r := (modByMonic_eq_self_iff hg).mpr (by
    rw [degree_eq_natDegree hg.ne_zero];exact mem_box.mp hr)
  ext f
  rw [mem_classes,mem_filter,show s = _ from rfl]
  constructor
  · rintro ⟨hf,hd,hb⟩
    exact ⟨mem_filter.mpr ⟨mem_M.mpr hf,unit_of_dvd_sub hc hd,hb⟩,
      (modByMonic_eq_of_dvd_sub hg hd).trans he⟩
  rintro ⟨hf,hr⟩
  obtain ⟨hm,_,hb⟩ := mem_filter.mp hf
  exact ⟨mem_M.mp hm,hr ▸ mod_dvd f g,hb⟩

theorem one_class (hg : g.Monic) (hm : 1 ≤ g.natDegree) (n : ℕ) (a : K[X]) (b : K)
    {R : ℝ} (h : ∀ r, IsCoprime r g → |run n g a b - run n g r b| ≤ R) :
    |run n g a b| ≤ R + 2^(g.natDegree+n+1) := by
  let s := residues g
  have hq : Fintype.card K ≤ 2 * s.card := by
    have ht : 1 < Fintype.card K := Fintype.one_lt_card
    have hh : Fintype.card K - 1 ≤ s.card := enough_units hm
    omega
  have hs : 0 < s.card := by have := Fintype.card_pos (α:=K);omega
  have hx : |traceSum n g b| ≤ (s.card:ℝ) * 2^(g.natDegree+n+1) := by
    refine (trace_estimate n hg b).trans ?_
    have hv : (Fintype.card K:ℝ) ≤ 2 * (s.card:ℝ) := by exact_mod_cast hq
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
      (by positivity : (0:ℝ) ≤ 2^g.natDegree)) (by positivity : (0:ℝ) ≤ 2^n)).trans ?_
    rw [pow_succ,pow_add]
    exact le_of_eq (by ring)
  have he : (s.card:ℝ) * run n g a b =
      (∑ r ∈ s, (run n g a b - run n g r b)) + traceSum n g b := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,trace_residues _ hg,sub_add_cancel]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hs)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.card),← abs_mul,he,abs_of_nonneg
    (Nat.cast_nonneg (α:=ℝ) s.card),mul_add]
  refine (abs_add_le ..).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) hx)
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s
    (fun r => |run n g a b - run n g r b|) R (fun r hr => h r (mem_filter.mp hr).2)

def Absolute (p n m : ℕ) (A : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K p] (g a : K[X]) (b : K),
    g.Monic → g.natDegree = m → Squarefree g → IsCoprime a g →
    |run n g a b| ≤ A * Real.sqrt (Fintype.card K) ^ (n-m)

theorem absolute [Fact p.Prime] (ho : Odd p)
    (hm : 1 ≤ m) (hn : m ≤ n) (ht : n < p * (m+1)) :
    ∃ A : ℝ, 0 ≤ A ∧ Absolute p n m A := by
  obtain ⟨A,hA,h₁,_⟩ := all_pairs ho (n-m) hm (Nat.add_sub_of_le hn) ht
  refine ⟨A+2^(m+n+1),by positivity,?_⟩
  intro F _ _ _ G a b hg hd hs ha
  apply (one_class hg (by omega) n a b
    (fun r hr => h₁ F G a r b hg hd hs ha hr)).trans
  rw [hd,add_mul]
  exact add_le_add_right (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (sqrt_ge_one _))) _

end Label

end
end GFGStep
end

/- Euler -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

variable {F : Type} [Field F] [Fintype F] {N : F[X]} {n : ℕ}

noncomputable def S (N : F[X]) : ℝ :=
  ∏' p : F[X], if p.Monic ∧ Irreducible p then
    if p ∣ N then (1 - 1 / q F ^ p.natDegree)⁻¹
    else 1 - 1 / (q F ^ p.natDegree - 1)^2 else 1

noncomputable def mainSlice (N : F[X]) (j : ℕ) : ℝ :=
  ∑ c ∈ M F j with IsCoprime c N, mu c / GFGSeries.phi c

theorem prod_eq (hr : 128 ≤ q F) (N : F[X]) : S N = ∏' p, GFGSeries.localF N p := by
  apply tprod_congr
  intro p
  rw [← GFGSeries.factor_eq hr]
  change _ = if p.Monic ∧ Irreducible p then
    (if p ∣ N then q F ^ p.natDegree / (q F ^ p.natDegree - 1)
    else 1 - 1 / (q F ^ p.natDegree - 1) ^ 2) else 1
  split_ifs
  · have h : 0 < q F := by linarith
    rw [one_sub_div (by positivity),inv_div]
  · rfl
  · rfl

theorem slice_eq (N : F[X]) (j : ℕ) : mainSlice N j = GFGSeries.slice N j := by
  rw [mainSlice, sum_filter]
  change _ = ∑ c ∈ M F j, GFGSeries.coeff N c
  apply sum_congr rfl
  intro c hc
  rw [mu_eq (mem_M.mp hc).monic]
  rfl

theorem cut_le (n : ℕ) : cut n ≤ n := by unfold cut; omega

theorem exp_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem exp_size (d : ℕ) :
    Real.exp ((d:ℝ)+8) ≤ Real.exp 8 * 10 ^ (6*d) := by
  have he : Real.exp 1 ≤ 10 ^ (6:ℕ) := exp_le.trans (by norm_num)
  rw [add_comm,Real.exp_add,pow_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← mul_one (d:ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he d

end GFG
end

/- Grid -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

variable {F : Type} [Field F] [Fintype F] {N : F[X]} {n j k : ℕ}

noncomputable def cell (n : ℕ) (N : F[X]) (j k : ℕ) (s : Bool) (B Q : F[X]) : ℝ :=
  ∑ c ∈ M F j, ∑ z ∈ M F (n-k),
    if B * c + Q * z = N ∧ IsCoprime (Q * z) N then mu c * sideMu s Q z else 0

noncomputable def grid (n : ℕ) (N : F[X]) (j k : ℕ) (s : Bool) : ℝ :=
  ∑ B ∈ M F (n+1-j), ∑ Q ∈ M F k, cell n N j k s B Q

noncomputable def row (n : ℕ) (N : F[X]) (j : ℕ) (s : Bool) : ℝ :=
  ∑ k ∈ sideRange n s, (sideDegree n k s : ℝ) * grid n N j k s

theorem inner_exchange (hN : IsMonicOfDegree N (n+1)) (hj : j ≤ n+1)
    {c f : F[X]} (hc : IsMonicOfDegree c j) (hf : IsMonicOfDegree f n) (v : ℝ) :
    (∑ B ∈ M F (n+1-j), if B*c + f = N ∧ IsCoprime f N then mu c * v else 0) =
      mu c * (if IsCoprime f N ∧ c ∣ N-f then v else 0) := by
  by_cases h : IsCoprime f N ∧ c ∣ N-f
  · obtain ⟨hcop,B,hb⟩ := h
    have hB : B ∈ M F (n+1-j) := by
      apply mem_M.mpr
      apply hc.of_mul_left
      rw [Nat.add_sub_of_le hj, ← hb]
      exact hN.sub (by rw [hf.natDegree_eq]; omega)
    have he : B*c+f = N := by rw [mul_comm, ← hb, sub_add_cancel]
    rw [sum_eq_single_of_mem B hB, ite_eq_left ⟨he,hcop⟩, ite_eq_left ⟨hcop,B,hb⟩]
    intro B' _ hne
    apply ite_eq_right
    intro h'
    exact hne (mul_right_cancel₀ hc.ne_zero (add_right_cancel (h'.1.trans he.symm)))
  · rw [ite_eq_right h, mul_zero]
    apply sum_eq_zero
    intro B _
    apply ite_eq_right
    rintro ⟨he,hcop⟩
    exact h ⟨hcop,B,by rw [← he,add_sub_cancel_right,mul_comm]⟩

theorem grid_eq (hN : IsMonicOfDegree N (n+1)) (hj : j ≤ n+1) (hk : k ≤ n) (s : Bool) :
    grid n N j k s = ∑ c ∈ M F j, mu c *
      pairWeight n k s (fun f => IsCoprime f N ∧ c ∣ N-f) := by
  unfold grid cell pairWeight
  rw [sum_comm]
  simp_rw [sum_comm (s := M F (n+1-j)) (t := M F j)]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [mul_sum]
  apply sum_congr rfl
  intro Q hQ
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro z hz
  have hd := (mem_M.mp hQ).mul (mem_M.mp hz)
  rw [Nat.add_sub_of_le hk] at hd
  exact inner_exchange hN hj (mem_M.mp hc) hd _

theorem row_eq (hN : IsMonicOfDegree N (n+1)) (hj : j ≤ n+1) (s : Bool) :
    row n N j s =
      ∑ c ∈ M F j, mu c * ∑ k ∈ sideRange n s, (sideDegree n k s : ℝ) *
        pairWeight n k s (fun f => IsCoprime f N ∧ c ∣ N-f) := by
  unfold row
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have h := (side_le hk).1
  rw [grid_eq hN hj (by omega : k ≤ n) s, mul_sum]
  apply sum_congr rfl
  intro c _
  ring

theorem piece_eq_rows (hN : IsMonicOfDegree N (n+1)) (hj : j ≤ n+1) :
    piece n N j = -(row n N j false + row n N j true) := by
  rw [all_moduli, row_eq hN hj, row_eq hN hj, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro c _
  unfold selected
  rw [sum_switch n (fun f => IsCoprime f N ∧ c ∣ N-f),mul_neg,mul_add]

end GFG
end

/- Long -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

variable {F : Type} [Field F] [Fintype F] {N B Q c z : F[X]} {n j k l : ℕ}

noncomputable def affineSum (l : ℕ) (N Q B c z : F[X]) (s : Bool) : ℝ :=
  ∑ w ∈ box F l, if IsCoprime (c + Q*w) N then
    mu (c + Q*w) * (if s then mu (z - B*w) else 1) else 0

end GFG
end

/- TransportModel -/
section
section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

variable {R : Type} [CommRing R]

def rows (L : List (J → R)) : Submodule R (J → R) :=
  Submodule.span R {v | v ∈ L}

def elimRow (u : J → R) (j : J) (v : J → R) := u j • v - v j • u

theorem in_rows {v : J → R} {L : List (J → R)} (h : v ∈ L) : v ∈ rows L :=
  Submodule.subset_span h

theorem row_elim {u v : J → R} (j : J) {L : List (J → R)}
    (h : v ∈ rows (u :: L)) :
    elimRow u j v ∈ rows (L.map (elimRow u j)) := by
  unfold rows at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    change w ∈ u :: L at hw
    rcases List.mem_cons.mp hw with rfl|hw
    · simp [elimRow]
    · exact in_rows (List.mem_map.mpr ⟨w,hw,rfl⟩)
  | zero => simp [elimRow]
  | add w z _ _ hw hz =>
    have he : elimRow u j (w + z) = elimRow u j w + elimRow u j z := by
      ext i
      simp only [elimRow,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    rw [he]
    exact Submodule.add_mem _ hw hz
  | smul a w _ hw =>
    have he : elimRow u j (a • w) = a • elimRow u j w := by
      ext i
      simp only [elimRow,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact Submodule.smul_mem _ a hw

theorem row_lift (u : J → R) (j : J) {v : J → R} {L : List (J → R)}
    (h : v ∈ rows (L.map (elimRow u j))) :
    v ∈ rows (u :: L) := by
  apply (show rows (L.map (elimRow u j)) ≤ rows (u :: L) from ?_) h
  apply Submodule.span_le.mpr
  intro w hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (in_rows (by simp [hz])))
    (Submodule.smul_mem _ _ (in_rows (by simp)))

def rowEv (x : K) (v : J → K[X]) (i : J) := (v i).eval x

def evRows (x : K) (L : List (J → K[X])) := rows (L.map (rowEv x))

theorem eval_elim (u v : J → K[X]) (j : J) (x : K) :
    rowEv x (elimRow u j v) = elimRow (rowEv x u) j (rowEv x v) := by
  ext i
  simp [elimRow,rowEv]

theorem ev_rows (x : K) {v : J → K[X]} {L : List (J → K[X])} (h : v ∈ rows L) :
    rowEv x v ∈ evRows x L := by
  unfold rows at h
  induction h using Submodule.span_induction with
  | mem w hw => exact in_rows (List.mem_map.mpr ⟨w,hw,rfl⟩)
  | zero => simp [show rowEv x (0 : J → K[X]) = 0 by ext; simp [rowEv]]
  | add w z _ _ hw hz =>
    rw [show rowEv x (w + z) = rowEv x w + rowEv x z by ext; simp [rowEv]]
    exact Submodule.add_mem _ hw hz
  | smul a w _ hw =>
    rw [show rowEv x (a • w) = a.eval x • rowEv x w by ext; simp [rowEv]]
    exact Submodule.smul_mem _ _ hw

theorem ev_near {p : K[X]} (hp : p ≠ 0) : ∀ᶠ x in cofinite, p.eval x ≠ 0 := by
  apply eventually_cofinite.mpr
  simpa [IsRoot] using finite_setOfPred_isRoot hp

def low (n : ℕ) (u : J → K[X]) : Prop := ∀ i, (u i).natDegree ≤ n

theorem low_elim {u v : J → K[X]} (hu : low n u) (hv : low n v) (j : J) :
    low (n+n) (elimRow u j v) := by
  intro i
  simp only [elimRow,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simpa only [max_self] using natDegree_sub_le_of_le (natDegree_mul_le_of_le (hu j) (hv i))
    (natDegree_mul_le_of_le (hv j) (hu i))

theorem empty_dep {v : J → K[X]} (h : ∃ᶠ x in cofinite, rowEv x v = 0) : v = 0 := by
  funext i
  change v i = 0
  by_contra h'
  obtain ⟨x,hx,hx'⟩ := (h.and_eventually (ev_near h')).exists
  exact hx' (congrFun hx i)

theorem row_clear {n : ℕ} {L : List (J → K[X])} {v : J → K[X]} (hv : low n v)
    (hl : ∀ u ∈ L, low n u) (h : ∃ᶠ x in cofinite, rowEv x v ∈ evRows x L) :
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ (2 ^ L.length - 1)*n ∧ p • v ∈ rows L := by
  cases L with
  | nil =>
    have hv' := empty_dep (v := v) (by simpa [evRows,rows] using h)
    exact ⟨1,one_ne_zero,by simp,by simp [hv']⟩
  | cons u L =>
    have hu := hl u (by simp)
    have hl' : ∀ w ∈ L, low n w := fun w hw => hl w (List.mem_cons_of_mem _ hw)
    by_cases hz : u = 0
    · subst u
      have hm (x : K) : evRows x (0::L) = evRows x L := by
        simp [evRows,rows,show rowEv x (0 : J → K[X]) = 0 by ext; simp [rowEv],
          Set.ofPred_or,Submodule.span_insert]
      obtain ⟨p,hp,hdeg,hw⟩ := row_clear hv hl' (by simp_rw [hm] at h; exact h)
      refine ⟨p,hp,hdeg.trans (Nat.mul_le_mul_right n ?_),?_⟩
      · simp only [List.length_cons,pow_succ]; omega
      · exact (Submodule.span_mono (by exact fun x hx => List.mem_cons_of_mem _ hx) :
          rows L ≤ rows ((0:J → K[X])::L)) hw
    obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := not_forall.mp (fun he => hz (funext he))
    have hw : ∃ᶠ x in cofinite, rowEv x (elimRow u j v) ∈ evRows x (L.map (elimRow u j)) := by
      refine h.mono ?_
      intro x hx
      have ht : (rowEv x) ∘ (elimRow u j) = (elimRow (rowEv x u) j) ∘ rowEv x :=
        funext fun w => eval_elim u w j x
      rw [eval_elim,evRows,List.map_map,ht,← List.map_map]
      apply row_elim
      simpa only [evRows,List.map_cons] using hx
    have hL : ∀ w ∈ L.map (elimRow u j), low (n+n) w := by
      intro w hw'
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw'
      exact low_elim hu (hl' f hf) j
    obtain ⟨p,hp,hdeg,hm⟩ := row_clear (low_elim hu hv j) hL hw
    refine ⟨p*u j,mul_ne_zero hp hj,?_,?_⟩
    · rw [List.length_map] at hdeg
      have hnum : (2^L.length-1)*2+1 ≤ 2^(u::L).length-1 := by
        rw [List.length_cons,pow_succ]
        have : 0 < 2^L.length := by positivity
        omega
      exact (natDegree_mul_le.trans (Nat.add_le_add hdeg (hu j))).trans
        (by rw [← two_mul,← mul_assoc, ← Nat.succ_mul]; exact Nat.mul_le_mul_right n hnum)
    · have he : (p*u j) • v = p • elimRow u j v + (p*v j) • u := by
        rw [elimRow,smul_sub,← mul_smul,← mul_smul,sub_add_cancel]
      rw [he]
      exact Submodule.add_mem _ (row_lift u j hm)
        (Submodule.smul_mem _ _ (in_rows (by simp)))
termination_by L.length
decreasing_by all_goals subst_vars; simp

theorem gen_rows {L : List (J → K[X])} {v : J → K[X]} (hv : low n v)
    (hl : ∀ u ∈ L, low n u) (h : ∃ᶠ x in cofinite, rowEv x v ∈ evRows x L) :
    ∀ᶠ x in cofinite, rowEv x v ∈ evRows x L := by
  obtain ⟨p,hp,_,hm⟩ := row_clear hv hl h
  filter_upwards [ev_near hp] with x hx
  apply (Submodule.smul_mem_iff _ hx).mp
  rw [show p.eval x • rowEv x v = rowEv x (p • v) by ext; simp [rowEv]]
  exact ev_rows _ hm

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open Matrix

def initial {R : Type} (v : ℕ → R) (k : ℕ) := (List.range k).map v

theorem mem_initial {R : Type} {v : ℕ → R} {z : R} :
    z ∈ initial v k ↔ ∃ i, i < k ∧ v i = z := by simp [initial]

theorem initial_mem (v : ℕ → J → K) (h : n < k) : v n ∈ rows (initial v k) :=
  in_rows (mem_initial.mpr ⟨n,h,rfl⟩)

theorem initial_mono (v : ℕ → J → K) (h : n ≤ k) : rows (initial v n) ≤ rows (initial v k) := by
  apply Submodule.span_le.mpr
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_initial.mp hw
  exact initial_mem v (hi.trans_le h)

variable [Fintype J]

theorem rank_plateau (v : ℕ → J → K) :
    ∃ d ≤ Fintype.card J, rows (initial v d) = rows (initial v (d+1)) := by
  by_contra! h
  have hr (i : ℕ) (hi : i ≤ Fintype.card J+1) :
      i ≤ Module.finrank K (rows (initial v i)) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hd : rows (initial v i) < rows (initial v (i+1)) :=
        lt_of_le_of_ne (initial_mono v (by omega)) (h i (by omega))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hd))
  have ha := (hr _ le_rfl).trans (rows (initial v (Fintype.card J+1))).finrank_le
  rw [Module.finrank_pi] at ha
  omega

theorem step_span (v : ℕ → J → K) (σ : K →+* K) (A : Matrix J J K)
    (hs : ∀ n, v (n+1) = (σ ∘ (v n)) ᵥ* A) (i : ℕ) :
    v i ∈ rows (initial v (Fintype.card J)) := by
  obtain ⟨d,hd,he⟩ := rank_plateau v
  have hm (w : J → K) (hw : w ∈ rows (initial v d)) :
      (σ ∘ w) ᵥ* A ∈ rows (initial v d) := by
    unfold rows at hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t,ht,rfl⟩ := mem_initial.mp hz
      rw [← hs,he]
      exact initial_mem v (by omega)
    | zero => simp [show (σ ∘ (0 : J → K)) = 0 by ext; simp]
    | add y z _ _ hy hz =>
      rw [show σ ∘ (y + z) = (σ ∘ y) + (σ ∘ z) by ext; simp,add_vecMul]
      exact Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      rw [show σ ∘ (a • y) = σ a • (σ ∘ y) by ext; simp,smul_vecMul]
      exact Submodule.smul_mem _ _ hy
  apply initial_mono v hd
  induction i with
  | zero => rw [he]; exact initial_mem v (by omega)
  | succ i ih => rw [hs]; exact hm _ ih

def Invariant (W : Submodule K (J → K)) (R : Matrix J J K) : Prop :=
  ∀ w ∈ W, w ᵥ* R ∈ W

theorem inv_of_rows {L : List (J → K)} {A : Matrix J J K}
    (h : ∀ v ∈ L, v ᵥ* A ∈ rows L) : Invariant (rows L) A := by
  intro v hv
  unfold rows at hv
  induction hv using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add y z _ _ hy hz => rw [add_vecMul]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [smul_vecMul]; exact Submodule.smul_mem _ _ hy

theorem inv_mul {W : Submodule K (J → K)} {A B : Matrix J J K}
    (hA : Invariant W A) (hB : Invariant W B) : Invariant W (A*B) := by
  intro v hv
  rw [← vecMul_vecMul]
  exact hB _ (hA _ hv)

theorem low_const_mul {v : J → K[X]} (h : low n v) (A : Matrix J J K) :
    low n (v ᵥ* (A.map C)) := by
  intro j
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_mul_le.trans (by simp [h i]))

theorem ev_mul (x : K) (v : J → K[X]) (A : Matrix J J K[X]) :
    rowEv x (v ᵥ* A) = rowEv x v ᵥ* (A.map (evalRingHom x)) := by
  funext i
  exact (evalRingHom x).map_vecMul A v i

theorem ev_const_mul (x : K) (v : J → K[X]) (A : Matrix J J K) :
    rowEv x (v ᵥ* (A.map C)) = rowEv x v ᵥ* A := by
  rw [ev_mul,show (A.map C).map (evalRingHom x) = A by
    ext i j;exact eval_C]

theorem invariant_all {L : List (J → K[X])} (hl : ∀ u ∈ L, low n u)
    (A : Matrix J J K) (hi : ∃ᶠ x in cofinite, Invariant (evRows x L) A) :
    ∀ᶠ x in cofinite, Invariant (evRows x L) A := by
  have hh : ∀ᶠ x in cofinite, ∀ u ∈ ({v | v ∈ L} : Set (J → K[X])),
      rowEv x u ᵥ* A ∈ evRows x L := by
    apply (eventually_all_finite (List.finite_toSet L)).mpr
    intro u hu
    simp_rw [← ev_const_mul]
    apply gen_rows (low_const_mul (hl _ hu) A) hl
    apply hi.mono
    intro x hx
    rw [ev_const_mul]
    exact hx _ (in_rows (List.mem_map.mpr ⟨u,hu,rfl⟩))
  filter_upwards [hh] with x hx
  apply inv_of_rows
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact hx _ hu

theorem invariant_transfer {G : Type} [Finite G] {L : List (J → K[X])}
    (hl : ∀ u ∈ L, low n u) (R : G → Matrix J J K) :
    ∀ᶠ x in cofinite, ∀ g : G, Invariant (evRows x L) (R g) →
      ∀ᶠ y in cofinite, Invariant (evRows y L) (R g) := by
  apply eventually_all.mpr
  intro g
  by_cases hi : ∃ᶠ x in cofinite, Invariant (evRows x L) (R g)
  · exact Eventually.of_forall fun _ _ => invariant_all hl _ hi
  · filter_upwards [not_frequently.mp hi] with x hx
    exact fun h => (hx h).elim

theorem span_dvd {L : List (J → K[X])} {P : K[X]} {Z : J → K[X]}
    (hd : ∀ u ∈ L, P ∣ u ⬝ᵥ Z) {v : J → K[X]} (h : v ∈ rows L) :
    P ∣ v ⬝ᵥ Z := by
  unfold rows at h
  induction h using Submodule.span_induction with
  | mem u hu => exact hd u hu
  | zero => simp
  | add u w _ _ hu hw => rw [add_dotProduct]; exact dvd_add hu hw
  | smul a u _ hu => rw [smul_dotProduct,smul_eq_mul]; exact dvd_mul_of_dvd_right hu a

theorem orbit_dvd [Infinite K] {L : List (J → K[X])} {P : K[X]} {Z : J → K[X]}
    (hd : ∀ u ∈ L, P ∣ u ⬝ᵥ Z) (hl : ∀ u ∈ L, low n u)
    {v : J → K[X]} (hv : v ∈ L) (A : Matrix J J K)
    (hi : ∀ᶠ x in cofinite, Invariant (evRows x L) A) :
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ (2 ^ L.length - 1)*n ∧
      P ∣ p * ((v ᵥ* (A.map C)) ⬝ᵥ Z) := by
  have h : ∃ᶠ x in cofinite, rowEv x (v ᵥ* (A.map C)) ∈ evRows x L := by
    refine hi.frequently.mono fun x hx => ?_
    rw [ev_const_mul]
    exact hx _ (in_rows (List.mem_map.mpr ⟨v,hv,rfl⟩))
  obtain ⟨p,hp,hdeg,hm⟩ := row_clear (low_const_mul (hl _ hv) _) hl h
  have he := span_dvd hd hm
  rw [smul_dotProduct,smul_eq_mul] at he
  exact ⟨p,hp,hdeg,he⟩

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open Matrix
variable {R S : Type} [CommRing R] [CommRing S] [Fintype J]

theorem vec_map (σ : R →+* S) (v : J → R) (A : Matrix J J R) :
    σ ∘ (v ᵥ* A) = (σ ∘ v) ᵥ* (A.map σ) := funext (σ.map_vecMul A v)

theorem map_vec (σ : R →+* S) (A : Matrix J J R) (v : J → R) :
    σ ∘ (A *ᵥ v) = (A.map σ) *ᵥ (σ ∘ v) := funext (σ.map_mulVec A v)

def advance (σ : R →+* R) (B : Matrix J J R) (v : J → R) : ℕ → J → R
  | 0 => v
  | i+1 => (σ ∘ advance σ B v i) ᵥ* B

variable [DecidableEq J]

def orbProd (σ : R →+* R) (M : Matrix J J R) : ℕ → Matrix J J R
  | 0 => 1
  | i+1 => M * σ.mapMatrix (orbProd σ M i)

theorem prod_map (σ : R →+* R) (M : Matrix J J R) (i : ℕ) :
    σ.mapMatrix (orbProd σ M i) = orbProd σ (σ.mapMatrix M) i := by
  induction i with
  | zero => rw [orbProd,map_one,orbProd]
  | succ i ih => rw [orbProd,map_mul,orbProd,ih]

theorem prod_succ_right (σ : R →+* R) (M : Matrix J J R) (i : ℕ) :
    orbProd σ M (i+1) = orbProd σ M i * (σ^i).mapMatrix M := by
  induction i with
  | zero =>
    rw [orbProd.eq_2,orbProd.eq_1,map_one,mul_one,one_mul,pow_zero]
    rfl
  | succ i ih =>
    rw [orbProd.eq_2 σ M (i+1),ih,map_mul,← mul_assoc,← orbProd.eq_2]
    congr 1
    rw [pow_succ']
    rfl

theorem prod_add (σ : R →+* R) (M : Matrix J J R) (i j : ℕ) :
    orbProd σ M (i+j) = orbProd σ M i * (σ^i).mapMatrix (orbProd σ M j) := by
  induction j with
  | zero => rw [orbProd,map_one,mul_one,Nat.add_zero]
  | succ j ih =>
    rw [← Nat.add_assoc,prod_succ_right,ih,prod_succ_right,map_mul,← mul_assoc,pow_add]
    rfl

theorem prod_mul (σ : R →+* R) (M : Matrix J J R) (i : ℕ)
    (h : (σ^i).mapMatrix M = M) (j : ℕ) :
    orbProd σ M (i*j) = (orbProd σ M i)^j := by
  have hm : ∀ k, (σ^i).mapMatrix (orbProd σ M k) = orbProd σ M k := by
    intro k
    induction k with
    | zero => rw [orbProd,map_one]
    | succ k ih =>
      rw [prod_succ_right,map_mul,ih]
      congr 1
      calc
        _ = (σ^k).mapMatrix ((σ^i).mapMatrix M) := by
          change ((σ^i)*(σ^k)).mapMatrix M = ((σ^k)*(σ^i)).mapMatrix M
          rw [← pow_add,← pow_add,add_comm i k]
        _ = _ := by rw [h]
  induction j with
  | zero => rw [Nat.mul_zero,orbProd,pow_zero]
  | succ j ih => rw [Nat.mul_succ,Nat.add_comm,prod_add,hm,ih,pow_succ']

theorem prod_commute (σ : R →+* R) (M A : Matrix J J R)
    (h : ∀ i : ℕ, Commute A ((σ^i).mapMatrix M)) (n : ℕ) :
    Commute A (orbProd σ M n) := by
  induction n with
  | zero => rw [orbProd]; exact Commute.one_right _
  | succ i ih => rw [prod_succ_right]; exact ih.mul_right (h i)

theorem prod_identity (σ : R →+* R) (M A B : Matrix J J R) (v : J → R)
    (hb : B*M = M.det • A) (hc : ∀ i : ℕ, Commute A ((σ^i).mapMatrix M))
    (ha : ∀ i : ℕ, Commute A ((σ^i).mapMatrix A)) (n : ℕ) :
    advance σ B v n ᵥ* orbProd σ M n =
      (orbProd σ M n).det • (((σ^n) ∘ v) ᵥ* orbProd σ A n) := by
  induction n with
  | zero =>
    rw [advance,orbProd,orbProd,det_one,one_smul,pow_zero,RingHom.coe_one]
    rfl
  | succ i ih =>
    have hcomm : Commute A (σ.mapMatrix (orbProd σ M i)) := by
      rw [prod_map]
      apply prod_commute
      intro j
      change Commute A (((σ^j)*σ).mapMatrix M)
      rw [← pow_succ]
      exact hc _
    have hcomm' : Commute A (σ.mapMatrix (orbProd σ A i)) := by
      rw [prod_map]
      apply prod_commute
      intro j
      change Commute A (((σ^j)*σ).mapMatrix A)
      rw [← pow_succ]
      exact ha _
    have he := congrArg (fun w => σ ∘ w) ih
    simp only [vec_map,← RingHom.mapMatrix_apply] at he
    rw [show σ ∘ ((orbProd σ M i).det • (((σ^i) ∘ v) ᵥ* orbProd σ A i)) =
        σ ((orbProd σ M i).det) • (σ ∘ (((σ^i) ∘ v) ᵥ* orbProd σ A i)) by
          funext j; simp [map_mul],vec_map,← RingHom.mapMatrix_apply,σ.map_det] at he
    rw [advance,orbProd.eq_2,orbProd.eq_2,vecMul_vecMul,← mul_assoc,hb,smul_mul_assoc,
      hcomm.eq,vecMul_smul,← vecMul_vecMul,he,smul_vecMul,vecMul_vecMul,smul_smul,
      det_mul,pow_succ',hcomm'.eq]
    rfl

omit [DecidableEq J] in
theorem advance_add (σ : R →+* R) (B : Matrix J J R) (v : J → R) (i j : ℕ) :
    advance σ B v (i+j) = advance σ B (advance σ B v i) j := by
  induction j with
  | zero => exact (advance.eq_1 _ _ _).symm
  | succ j ih => rw [← Nat.add_assoc,advance,ih,advance.eq_2]

theorem advance_fix {σ : R →+* R} {B : Matrix J J R} {v : J → R}
    (hb : (σ^d).mapMatrix B = B) (hv : (σ^d) ∘ v = v) (i : ℕ) :
    (σ^d) ∘ advance σ B v i = advance σ B v i := by
  induction i with
  | zero => exact hv
  | succ i ih =>
    rw [advance,vec_map,← RingHom.mapMatrix_apply,hb]
    have he : (σ^d) ∘ (σ ∘ advance σ B v i) = σ ∘ ((σ^d) ∘ advance σ B v i) := by
      change ⇑((σ^d)*σ) ∘ _ = ⇑(σ*σ^d) ∘ _
      rw [← pow_succ,← pow_succ']
    rw [he,ih]

theorem advance_invariant {G : Type} [Group G] (ρ : G →* Matrix J J K)
    {u g : G} (σ : K →+* K) (M A B : Matrix J J K) (v : J → K)
    (hb : B*M = M.det • A) (hc : ∀ i : ℕ, Commute A ((σ^i).mapMatrix M))
    (ha : ∀ i : ℕ, Commute A ((σ^i).mapMatrix A))
    (hb' : (σ^d).mapMatrix B = B) (hv : (σ^d) ∘ v = v)
    (hM : orbProd σ M d = ρ g) (hA : orbProd σ A d = ρ u) :
    Invariant (rows (initial (advance σ B v) (Fintype.card J))) (ρ (u*g⁻¹)) := by
  apply inv_of_rows
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_initial.mp hw
  have h := prod_identity σ M A B (advance σ B v i) hb hc ha d
  rw [advance_fix hb' hv,← advance_add,hM,hA] at h
  have hdet : (ρ g).det ≠ 0 := by
    have h1 : (ρ g).det * (ρ g⁻¹).det = 1 := by
      rw [← det_mul,← map_mul,mul_inv_cancel,map_one,det_one]
    exact left_ne_zero_of_mul_eq_one h1
  have he := congrArg (fun z => z ᵥ* (ρ g⁻¹)) h
  simp only [vecMul_vecMul,smul_vecMul,← map_mul,mul_inv_cancel,map_one,vecMul_one] at he
  apply (Submodule.smul_mem_iff _ hdet).mp
  rw [← he]
  exact step_span _ σ B (fun _ => rfl) _

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG UniqueFactorizationMonoid
variable {F G : Type} [Field F] [Fintype F] [CommGroup G]

structure ClassMap (F : Type) [Field F] (G : Type) [CommGroup G] where
  base : F[X]
  nz : base ≠ 0
  tag : F[X] → G
  one : tag 1 = 1
  mul : ∀ {f g : F[X]}, f.Monic → g.Monic → IsCoprime f base → IsCoprime g base →
    tag (f*g) = tag f * tag g
  full : ∀ B : F[X], B ≠ 0 → ∃ m : ℕ, ∀ g : G, ∃ f : F[X], IsMonicOfDegree f m ∧
    IsCoprime f base ∧ IsCoprime f B ∧ tag f = g

namespace ClassMap

variable (c : ClassMap F G) (δ : G) (e : ℕ)

def twisted (f : F[X]) : G := δ ^ f.natDegree * (c.tag f ^ e)⁻¹

omit [Fintype F] in
theorem twisted_mul {f g : F[X]} (hf : f.Monic) (hg : g.Monic)
    (hf' : IsCoprime f c.base) (hg' : IsCoprime g c.base) :
    c.twisted δ e (f*g) = c.twisted δ e f * c.twisted δ e g := by
  rw [twisted,twisted,twisted,natDegree_mul hf.ne_zero hg.ne_zero,
    c.mul hf hg hf' hg',pow_add,mul_pow,mul_inv]
  ac_rfl

omit [Fintype F] in
theorem of_factors {f : F[X]} (hf : f.Monic) (hc : IsCoprime f c.base)
    {S : Submonoid G} (hp : ∀ p : F[X], p.Monic → Irreducible p → p ∣ f →
      c.twisted δ e p ∈ S) : c.twisted δ e f ∈ S := by
  have ha (s : Multiset F[X]) (hs : ∀ p ∈ s, Irreducible p ∧ p.Monic ∧ p ∣ f) :
      s.prod.Monic ∧ IsCoprime s.prod c.base ∧ c.twisted δ e s.prod ∈ S := by
    induction s using Multiset.induction_on with
    | empty => simp [twisted,c.one,isCoprime_one_left]
    | cons p s ih =>
      obtain ⟨hi,hm,hd⟩ := hs p (by simp)
      obtain ⟨hsm,hsc,hst⟩ := ih fun p' h => hs p' (Multiset.mem_cons_of_mem h)
      have hpc := hc.of_isCoprime_of_dvd_left hd
      rw [Multiset.prod_cons,c.twisted_mul δ e hm hsm hpc hsc]
      exact ⟨hm.mul hsm,hpc.mul_left hsc,S.mul_mem (hp p hm hi hd) hst⟩
  have h := (ha (normalizedFactors f) (fun p hp' =>
    (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hp')).2.2
  rwa [prod_normalizedFactors_eq hf.ne_zero,hf.normalize_eq_self] at h

omit [Fintype F] in
theorem detects (he : (Nat.card G).Coprime e)
    {S : Submonoid G}
    (h : ∀ᶠ x : AlgebraicClosure F in cofinite, IsCoprime (minpoly F x) c.base →
      c.twisted δ e (minpoly F x) ∈ S) : ∀ g : G, g ∈ S := by
  let T := (eventually_cofinite.mp h).toFinset
  let B := ∏ x ∈ T, minpoly F x
  have hb : B ≠ 0 := prod_ne_zero_iff.mpr fun x _ =>
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  obtain ⟨m,hm⟩ := c.full B hb
  intro g
  obtain ⟨t,ht⟩ := (powCoprime (G := G) he).surjective (g⁻¹ * δ^m)
  rw [powCoprime_apply] at ht
  obtain ⟨f,hf,hc,hfB,hft⟩ := hm t
  have ha : c.twisted δ e f ∈ S := by
    apply c.of_factors δ e hf.monic hc
    intro p hpm hpi hpd
    have hdeg : p.degree ≠ 0 := by
      intro hzero
      apply hpi.not_isUnit
      exact isUnit_iff_degree_eq_zero.mpr hzero
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) p hdeg
    have heq : p = minpoly F x := minpoly.eq_of_irreducible_of_monic hpi hx hpm
    have hxt : x ∉ T := by
      intro hxt
      exact hpi.not_isUnit ((hfB.of_isCoprime_of_dvd_left hpd).isUnit_of_dvd
        (heq.symm ▸ (dvd_prod_of_mem (fun x => minpoly F x) hxt)))
    have hgood : IsCoprime (minpoly F x) c.base → c.twisted δ e (minpoly F x) ∈ S := by
      simpa only [T,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] using hxt
    rw [heq]
    apply hgood
    rw [← heq]
    exact hc.of_isCoprime_of_dvd_left hpd
  rw [twisted,hf.natDegree_eq,hft,ht,show δ^m * (g⁻¹ * δ^m)⁻¹ = g by group] at ha
  exact ha

end ClassMap

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

def powerMap (F : Type) [Field F] [Fintype F] (S : Type) [CommRing S] [Algebra F S] :
    S →+* S := (FiniteField.frobeniusAlgHom F S).toRingHom

theorem power_apply {S : Type} [CommRing S] [Algebra F S] (x : S) :
    powerMap F S x = x ^ Fintype.card F := rfl

theorem iter_apply {S : Type} [CommRing S] [Algebra F S] (x : S) (n : ℕ) :
    ((powerMap F S)^n) x = x ^ (Fintype.card F ^ n) := by
  induction n with
  | zero => simp [RingHom.coe_one]
  | succ i ih =>
    rw [pow_succ',pow_succ, pow_mul]
    change powerMap F S ((powerMap F S ^ i) x) = _
    rw [power_apply,ih]

def atPoint (M : Matrix J J F[X]) (x : AlgebraicClosure F) : Matrix J J (AlgebraicClosure F) :=
  (aeval x).toRingHom.mapMatrix M

omit [Fintype F] in
theorem at_entry (M : Matrix J J F[X]) (x : AlgebraicClosure F) (i j : J) :
    atPoint M x i j = aeval x (M i j) := rfl

theorem at_map (M : Matrix J J F[X]) (x : AlgebraicClosure F) (i : ℕ) :
    ((powerMap F (AlgebraicClosure F))^i).mapMatrix (atPoint M x) =
      atPoint M (x ^ (Fintype.card F ^ i)) := by
  ext k l
  change ((powerMap F (AlgebraicClosure F))^i) (aeval x (M k l)) = _
  rw [iter_apply,at_entry,← frob_iterate,← frob_iterate,aeval_algHom_apply]

def repLift (ρ : G →* Matrix J J F) : G →* Matrix J J (AlgebraicClosure F) :=
  (algebraMap F (AlgebraicClosure F)).mapMatrix.toMonoidHom.comp ρ

def atPeriod (M : Matrix J J F[X]) (s : ℕ) (x : AlgebraicClosure F) : Matrix J J (AlgebraicClosure F) :=
  orbProd (powerMap F (AlgebraicClosure F)) (atPoint M x) s

structure Cover (c : ClassMap F G) (J : Type) [Fintype J] [DecidableEq J] where
  ρ : G →* Matrix J J F
  M : Matrix J J F[X]
  comm : ∀ x y : AlgebraicClosure F, Commute (atPoint M x) (atPoint M y)
  spec : ∀ {s : ℕ} {x : AlgebraicClosure F}, 0 < s → x ∈ points F s → IsCoprime (minpoly F x) c.base →
    atPeriod M s x = repLift ρ (c.tag (characteristic s x))
  w : J → F
  row : G → J → F
  read : ∀ g h : G, (row g) ⬝ᵥ ((ρ h) *ᵥ w) = if g = h then 1 else 0

variable {c : ClassMap F G}

def transferMat (M : Matrix J J F[X]) (a : AlgebraicClosure F) : Matrix J J (AlgebraicClosure F)[X] :=
  ((Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))).mapMatrix M).adjugate *
    C.mapMatrix (atPoint M a)

omit [Fintype F] in
theorem ev_transfer (M : Matrix J J F[X]) (a x : AlgebraicClosure F) :
    (evalRingHom x).mapMatrix (transferMat M a) =
      (atPoint M x).adjugate * atPoint M a := by
  have h : (evalRingHom x).mapMatrix
      ((Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))).mapMatrix M) = atPoint M x := by
    ext i j
    exact eval_map_algebraMap (M i j) x
  rw [transferMat,map_mul,RingHom.map_adjugate,h]
  congr 1
  ext i j
  exact eval_C

theorem advance_ev (v : J → (AlgebraicClosure F)[X]) (B : Matrix J J (AlgebraicClosure F)[X]) (i : ℕ) (x : AlgebraicClosure F) :
    rowEv x (advance (powerMap F (AlgebraicClosure F)[X]) B v i) =
      advance (powerMap F (AlgebraicClosure F)) ((evalRingHom x).mapMatrix B) (rowEv x v) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [advance,advance,ev_mul]
    have he (z : J → (AlgebraicClosure F)[X]) :
        rowEv x (powerMap F (AlgebraicClosure F)[X] ∘ z) = powerMap F (AlgebraicClosure F) ∘ rowEv x z := by
      funext j
      simp [rowEv,power_apply]
    rw [he,ih,RingHom.mapMatrix_apply]

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G} {a x : AlgebraicClosure F} {e : ℕ}

def rationalRow (e : ℕ) (v : J → (AlgebraicClosure F)[X]) :=
  ∀ i, Polynomial.map (powerMap F (AlgebraicClosure F)^e) (v i) = v i

omit [Fintype J] [DecidableEq J] in
theorem rational_ev {v : J → (AlgebraicClosure F)[X]} (h : rationalRow e v) (s : ℕ)
    (hx : x ^ (Fintype.card F ^ (e*s)) = x) :
    ((powerMap F (AlgebraicClosure F))^(e*s)) ∘ rowEv x v = rowEv x v := by
  have hh (i : J) :
      Polynomial.map (powerMap F (AlgebraicClosure F)^(e*s)) (v i) = v i := by
    clear hx
    induction s with
    | zero => rw [Nat.mul_zero,pow_zero]; exact Polynomial.map_id
    | succ s ih =>
      rw [Nat.mul_succ,add_comm,pow_add]
      change Polynomial.map ((powerMap F (AlgebraicClosure F)^e).comp (powerMap F (AlgebraicClosure F)^(e*s))) (v i) = v i
      rw [← Polynomial.map_map,ih,h]
  funext i
  change (powerMap F (AlgebraicClosure F) ^ (e*s)) ((v i).eval x) = (v i).eval x
  rw [← eval_map_apply,hh,iter_apply,hx]

def advances (M : Matrix J J F[X]) (a : AlgebraicClosure F) (v : J → (AlgebraicClosure F)[X]) :=
  initial (advance (powerMap F (AlgebraicClosure F)[X]) (transferMat M a) v) (Fintype.card J)

theorem at_multiple (M : Matrix J J F[X]) (hd : 0 < d) (hx : x ∈ points F d) (n : ℕ) :
    atPeriod M (d*n) x = atPeriod M d x ^ n := by
  apply prod_mul
  rw [at_map,(frob_period x hd).mpr ((mem_points hd).mp hx)]

theorem advances_at (u : Cover c J) (he : 0 < e) (ha : a ∈ points F e)
    (hca : IsCoprime (minpoly F a) c.base) (hcx : IsCoprime (minpoly F x) c.base)
    {v : J → (AlgebraicClosure F)[X]} (hv : rationalRow e v) :
    Invariant (evRows x (advances u.M a v))
      (repLift u.ρ (c.twisted (c.tag (characteristic e a)) e (minpoly F x))) := by
  let s := (minpoly F x).natDegree
  have hs : 0 < s := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
  have hx : x ∈ points F s := (mem_points hs).mpr dvd_rfl
  have ha' : a ^ (Fintype.card F ^ (e*s)) = a :=
    (frob_period a (Nat.mul_pos he hs)).mpr (((mem_points he).mp ha).trans (dvd_mul_right _ _))
  have hx' : x ^ (Fintype.card F ^ (e*s)) = x :=
    (frob_period x (Nat.mul_pos he hs)).mpr (dvd_mul_left _ _)
  rw [evRows,advances,initial,List.map_map]
  simp only [Function.comp_def,advance_ev,ev_transfer]
  unfold ClassMap.twisted
  apply advance_invariant (d := e*s) (M := atPoint u.M x) (A := atPoint u.M a)
  · rw [mul_assoc,(u.comm a x).eq,← mul_assoc,adjugate_mul,smul_mul_assoc,one_mul]
  · intro i
    rw [at_map]
    exact u.comm _ _
  · intro i
    rw [at_map]
    exact u.comm _ _
  · rw [map_mul,RingHom.map_adjugate,at_map,at_map,ha',hx']
  · exact rational_ev hv s hx'
  · change atPeriod u.M (e*s) x = _
    rw [Nat.mul_comm e s,at_multiple _ hs hx,u.spec hs hx hcx,map_pow]
    have heq : characteristic s x = minpoly F x := by
      rw [characteristic]
      change minpoly F x ^ (s/s) = minpoly F x
      rw [Nat.div_self hs,pow_one]
    rw [heq]
  · change atPeriod u.M (e*s) a = _
    rw [at_multiple _ he ha,u.spec he ha hca,map_pow]

theorem advances_everywhere [Fintype G] (u : Cover c J) (he : 0 < e)
    (hc : (Nat.card G).Coprime e) (ha : a ∈ points F e)
    (hca : IsCoprime (minpoly F a) c.base)
    {v : J → (AlgebraicClosure F)[X]} (hv : rationalRow e v)
    (hl : ∀ w ∈ advances u.M a v, low d w) (g : G) :
    ∀ᶠ x in cofinite, Invariant (evRows x (advances u.M a v)) (repLift u.ρ g) := by
  let W (x : AlgebraicClosure F) := evRows x (advances u.M a v)
  let S : Submonoid G := {
    carrier := {t | ∀ᶠ x in cofinite, Invariant (W x) (repLift u.ρ t)}
    one_mem' := by
      change ∀ᶠ x in cofinite, Invariant (W x) (repLift u.ρ 1)
      apply Eventually.of_forall
      intro x y hy
      rw [map_one,vecMul_one]
      exact hy
    mul_mem' := by
      intro b d hb hd
      change ∀ᶠ x in cofinite, Invariant (W x) (repLift u.ρ (b*d))
      rw [map_mul]
      exact (Eventually.and hb hd).mono fun _ h => inv_mul h.1 h.2 }
  suffices g ∈ S from this
  apply c.detects (c.tag (characteristic e a)) e hc
  filter_upwards [invariant_transfer hl (repLift u.ρ)] with x hx
  intro h
  exact hx _ (advances_at u he ha hca h hv)

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G}

def liftPoly (F : Type) [Field F] : F[X] →+* (AlgebraicClosure F)[X] :=
  Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))

def multProd (M : Matrix J J F[X]) (n : ℕ) : Matrix J J F[X] :=
  orbProd (powerMap F F[X]) M n

theorem point_iter (M : Matrix J J F[X]) (n : ℕ) (x : AlgebraicClosure F) :
    atPoint (((powerMap F F[X])^n).mapMatrix M) x =
      atPoint M (x^(Fintype.card F ^ n)) := by
  rw [← at_map]
  ext i j
  change aeval x (((powerMap F F[X])^n) (M i j)) =
    ((powerMap F (AlgebraicClosure F))^n) (aeval x (M i j))
  rw [iter_apply,iter_apply,map_pow]

omit [Fintype F] in
theorem point_mul (A B : Matrix J J F[X]) (x : AlgebraicClosure F) :
    atPoint (A*B) x = atPoint A x * atPoint B x :=
  map_mul (aeval x).toRingHom.mapMatrix _ _

theorem point_multProd (M : Matrix J J F[X]) (n : ℕ) (x : AlgebraicClosure F) :
    atPoint (multProd M n) x = atPeriod M n x := by
  unfold multProd atPeriod
  induction n with
  | zero =>
    rw [orbProd,orbProd]
    exact map_one (aeval x).toRingHom.mapMatrix
  | succ i ih =>
    rw [prod_succ_right,prod_succ_right,point_mul,ih,point_iter,at_map]

omit [Fintype F] in
theorem ext_points {A B : Matrix J J F[X]} (h : ∀ x : AlgebraicClosure F, atPoint A x = atPoint B x) :
    A = B := by
  ext i j : 1
  apply Polynomial.map_injective (algebraMap F (AlgebraicClosure F)) (algebraMap F (AlgebraicClosure F)).injective
  apply Polynomial.funext
  intro x
  rw [eval_map_algebraMap,eval_map_algebraMap]
  exact congrFun (congrFun (h x) i) j

theorem twist_comm (u : Cover c J) (n i : ℕ) :
    Commute (((powerMap F F[X])^n).mapMatrix u.M) (((powerMap F F[X])^i).mapMatrix u.M) := by
  apply ext_points
  intro x
  rw [point_mul,point_mul,point_iter,point_iter]
  exact u.comm _ _

def readVec (u : Cover c J) (n : ℕ) := multProd u.M n *ᵥ (C ∘ u.w)

def geomVec (u : Cover c J) (n : ℕ) := liftPoly F ∘ readVec u n

theorem read_shift (u : Cover c J) (n : ℕ) :
    u.M *ᵥ (powerMap F F[X] ∘ readVec u n) =
      (((powerMap F F[X])^n).mapMatrix u.M) *ᵥ readVec u n := by
  have hw : powerMap F F[X] ∘ (C ∘ u.w) = C ∘ u.w := by
    funext i
    simp [power_apply,← map_pow,FiniteField.pow_card]
  rw [readVec,map_vec,hw,mulVec_mulVec,mulVec_mulVec,← RingHom.mapMatrix_apply,
    multProd,← orbProd.eq_2,prod_succ_right,
    (prod_commute (powerMap F F[X]) u.M _ (twist_comm u n) n).eq]

theorem read_at (u : Cover c J) (n : ℕ) (x : AlgebraicClosure F) :
    rowEv x (geomVec u n) = atPeriod u.M n x *ᵥ (algebraMap F (AlgebraicClosure F) ∘ u.w) := by
  funext i
  change (Polynomial.map (algebraMap F (AlgebraicClosure F)) (readVec u n i)).eval x = _
  rw [eval_map_algebraMap,← point_multProd]
  change (aeval x).toRingHom ((multProd u.M n *ᵥ (C ∘ u.w)) i) = _
  rw [RingHom.map_mulVec]
  change (_ *ᵥ ((aeval x).toRingHom ∘ (C ∘ u.w))) i = _
  have hw : (aeval x).toRingHom ∘ (C ∘ u.w) = algebraMap F (AlgebraicClosure F) ∘ u.w := by
    funext j
    exact aeval_C ..
  rw [hw]; rfl

theorem geom_shift (u : Cover c J) (n : ℕ) :
    ((liftPoly F).mapMatrix u.M) *ᵥ (powerMap F (AlgebraicClosure F)[X] ∘ geomVec u n) =
    ((liftPoly F).mapMatrix (((powerMap F F[X])^n).mapMatrix u.M)) *ᵥ geomVec u n := by
  have h := congrArg (fun t => liftPoly F ∘ t) (read_shift u n)
  simp only [map_vec,← RingHom.mapMatrix_apply] at h
  have he : liftPoly F ∘ (powerMap F F[X] ∘ readVec u n) =
      powerMap F (AlgebraicClosure F)[X] ∘ geomVec u n := by
    funext i; simp [geomVec,power_apply]
  rw [he] at h
  exact h

end
end GFGStep

end
end

/- AlgebraicSeparation -/
section
section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G} {a : AlgebraicClosure F}

theorem power_near (p : (AlgebraicClosure F)[X]) (n : ℕ) (a : AlgebraicClosure F) :
    (X-C a)^(Fintype.card F ^ n) ∣
      p^(Fintype.card F ^ n) - C ((p.eval a)^(Fintype.card F ^ n)) := by
  have h := pow_dvd_pow_of_dvd (X_sub_C_dvd_sub_C_eval (p := p) (a := a)) (Fintype.card F ^ n)
  rw [← iter_apply (F := F) (p-C (p.eval a)),map_sub,iter_apply,iter_apply,← map_pow] at h
  exact h

theorem near_map {S : Type} [CommRing S] (π : (AlgebraicClosure F)[X] →+* S)
    (hz : π ((X-C a)^(Fintype.card F ^ n)) = 0) (p : F[X]) :
    π (liftPoly F ((powerMap F F[X] ^ n) p)) =
      π (C (aeval a p ^ (Fintype.card F ^ n))) := by
  have h := power_near (liftPoly F p) n a
  rw [show eval a (liftPoly F p) = aeval a p by exact eval_map_algebraMap _ _] at h
  obtain ⟨u,hu⟩ := h
  rw [iter_apply,map_pow,← sub_eq_zero,← map_sub,hu,map_mul,hz,zero_mul]

theorem step_mod {S : Type} [CommRing S] (π : (AlgebraicClosure F)[X] →+* S)
    (u : Cover c J) (ha : a ^ (Fintype.card F ^ n) = a)
    (hz : π ((X-C a)^(Fintype.card F ^ n)) = 0) :
    π.mapMatrix (transferMat u.M a) *ᵥ (π ∘ geomVec u n) =
      π (((liftPoly F).mapMatrix u.M).det) •
        (π ∘ (powerMap F (AlgebraicClosure F)[X] ∘ geomVec u n)) := by
  have hc : π.mapMatrix (C.mapMatrix (atPoint u.M a)) =
      π.mapMatrix ((liftPoly F).mapMatrix (((powerMap F F[X])^n).mapMatrix u.M)) := by
    ext i j
    change π (C (aeval a (u.M i j))) = π (liftPoly F (((powerMap F F[X])^n) (u.M i j)))
    rw [near_map π hz,← frob_iterate,← aeval_algHom_apply ((FiniteField.frobeniusAlgHom F (AlgebraicClosure F))^n),frob_iterate,ha]
  have h := congrArg (fun v => π ∘ v) (geom_shift u n)
  simp only [map_vec,← RingHom.mapMatrix_apply] at h
  change π.mapMatrix (((liftPoly F).mapMatrix u.M).adjugate * C.mapMatrix (atPoint u.M a))
    *ᵥ (π ∘ geomVec u n) = _
  rw [map_mul,hc,← mulVec_mulVec,← h,mulVec_mulVec,← map_mul,adjugate_mul]
  have he (b : (AlgebraicClosure F)[X]) :
      π.mapMatrix (b • (1 : Matrix J J (AlgebraicClosure F)[X])) = π b • (1 : Matrix J J S) := by
    ext i j
    simp [Matrix.one_apply,apply_ite π]
  rw [he,smul_mulVec,one_mulVec]

theorem step_dvd (u : Cover c J) (ha : a ^ (Fintype.card F ^ n) = a)
    {v : J → (AlgebraicClosure F)[X]}
    (h : (X-C a)^(Fintype.card F ^ n) ∣ v ⬝ᵥ geomVec u n) :
    (X-C a)^(Fintype.card F ^ n) ∣
      ((powerMap F (AlgebraicClosure F)[X] ∘ v) ᵥ* transferMat u.M a) ⬝ᵥ geomVec u n := by
  let P := (X-C a)^(Fintype.card F ^ n)
  let I := Ideal.span ({P} : Set (AlgebraicClosure F)[X])
  let π := Ideal.Quotient.mk I
  have hz (f : (AlgebraicClosure F)[X]) : π f = 0 ↔ P ∣ f := Ideal.Quotient.eq_zero_iff_mem.trans
    Ideal.mem_span_singleton
  have hh : π (powerMap F (AlgebraicClosure F)[X] (v ⬝ᵥ geomVec u n)) = 0 := by
    rw [power_apply,map_pow,(hz _).mpr h,zero_pow Fintype.card_pos.ne']
  rw [RingHom.map_dotProduct,RingHom.map_dotProduct] at hh
  rw [← hz,← dotProduct_mulVec,RingHom.map_dotProduct,map_vec,← RingHom.mapMatrix_apply,
    step_mod π u ha ((hz _).mpr (dvd_refl P)),dotProduct_smul,hh,smul_zero]

theorem orbit_mod (u : Cover c J) (ha : a ^ (Fintype.card F ^ n) = a)
    {v : J → (AlgebraicClosure F)[X]}
    (h : (X-C a)^(Fintype.card F ^ n) ∣ v ⬝ᵥ geomVec u n) :
    ∀ w ∈ advances u.M a v, (X-C a)^(Fintype.card F ^ n) ∣ w ⬝ᵥ geomVec u n := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_initial.mp hw
  clear hw hi
  induction i with
  | zero => exact h
  | succ i ih => exact step_dvd u ha ih

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G} {a : AlgebraicClosure F}

def heightMat (A : Matrix J J K[X]) : ℕ := univ.sup fun i : J => univ.sup fun j => (A i j).natDegree

omit [DecidableEq J] in
theorem height_entry (A : Matrix J J K[X]) (i j : J) :
    (A i j).natDegree ≤ heightMat A :=
  le_trans (le_sup (f := fun j => (A i j).natDegree) (mem_univ j))
    (le_sup (f := fun i => univ.sup fun j => (A i j).natDegree) (mem_univ i))

omit [DecidableEq J] in
theorem low_mul {v : J → K[X]} (hv : low d v) (A : Matrix J J K[X]) :
    low (d + heightMat A) (v ᵥ* A) := by
  intro j
  apply natDegree_sum_le_of_forall_le
  exact fun i _ => natDegree_mul_le_of_le (hv i) (height_entry _ _ _)

omit [DecidableEq J] in
theorem low_advance {v : J → (AlgebraicClosure F)[X]} (hv : low d v) (A : Matrix J J (AlgebraicClosure F)[X]) (i : ℕ) :
    low ((Fintype.card F + heightMat A + 1)^i * (d+1)) (advance (powerMap F (AlgebraicClosure F)[X]) A v i) := by
  induction i with
  | zero =>
    intro j
    rw [advance,pow_zero,one_mul]
    exact (hv j).trans (Nat.le_succ _)
  | succ i ih =>
    let B := Fintype.card F + heightMat A + 1
    have he : low (Fintype.card F * (B^i*(d+1)))
        (powerMap F (AlgebraicClosure F)[X] ∘ advance (powerMap F (AlgebraicClosure F)[X]) A v i) := by
      intro j
      rw [Function.comp_apply,power_apply]
      exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (ih j))
    intro j
    rw [advance]
    refine (low_mul he A j).trans ?_
    have ht : 1 ≤ B^i*(d+1) := by unfold B; exact Nat.succ_le_of_lt (by positivity)
    change _ ≤ B^(i+1) * (d+1)
    rw [pow_succ',mul_assoc]
    exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right (heightMat A) ht)
      (Fintype.card F * (B^i*(d+1)))) (by
        rw [← add_mul];exact Nat.mul_le_mul_right _ (Nat.le_succ _))

def rowCost (M : Matrix J J F[X]) (a : AlgebraicClosure F) :=
  (Fintype.card F + heightMat (transferMat M a) + 1)^Fintype.card J

theorem advances_low {v : J → (AlgebraicClosure F)[X]} (hv : low d v) (M : Matrix J J F[X]) :
    ∀ w ∈ advances M a v, low (rowCost M a * (d+1)) w := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_initial.mp hw
  intro j
  refine (low_advance hv _ i j).trans (Nat.mul_le_mul_right _ ?_)
  exact Nat.pow_le_pow_right (by omega) hi.le

theorem rm_le {p : K[X]} (hp : p ≠ 0) (a : K) : rootMultiplicity a p ≤ p.natDegree := by
  have h := natDegree_le_of_dvd (pow_rootMultiplicity_dvd p a) hp
  rwa [natDegree_pow,natDegree_X_sub_C,mul_one] at h

theorem short_remove {p f : K[X]} {a : K} (hp : p ≠ 0) (h : (X-C a)^n ∣ p*f)
    (hl : p.natDegree+k ≤ n) : (X-C a)^k ∣ f := by
  by_cases hf : f = 0
  · rw [hf]; exact dvd_zero _
  have hm := (le_rootMultiplicity_iff (mul_ne_zero hp hf)).mpr h
  rw [rootMultiplicity_mul (mul_ne_zero hp hf)] at hm
  apply (le_rootMultiplicity_iff hf).mp
  have := rm_le hp a
  omega

def loss (M : Matrix J J F[X]) (a : AlgebraicClosure F) := (2^Fintype.card J - 1)*rowCost M a + 1

theorem transport_dvd [Fintype G] (u : Cover c J) {e : ℕ} (he : 0 < e)
    (hc : (Nat.card G).Coprime e) (ha : a ∈ points F e)
    (hca : IsCoprime (minpoly F a) c.base)
    (han : a ^ (Fintype.card F ^ n) = a)
    {v : J → (AlgebraicClosure F)[X]} (hv : rationalRow e v) (hd : low d v)
    (h : (X-C a)^(Fintype.card F ^ n) ∣ v ⬝ᵥ geomVec u n)
    (hq : loss u.M a * (d+1) ≤ Fintype.card F ^ n) (g : G) :
    (X-C a)^(d+1) ∣ ((v ᵥ* (repLift u.ρ g).map C) ⬝ᵥ geomVec u n) := by
  have hl := advances_low (a := a) hd u.M
  have hm : v ∈ advances u.M a v := by
    have hJ : Nonempty J := by
      by_contra h'
      have : IsEmpty J := not_nonempty_iff.mp h'
      have hh := u.read 1 1
      simp [dotProduct] at hh
    exact mem_initial.mpr ⟨0,Fintype.card_pos,rfl⟩
  obtain ⟨p,hp,hdeg,hp'⟩ := orbit_dvd (orbit_mod u han h) hl hm _
    (advances_everywhere u he hc ha hca hv hl g)
  apply short_remove hp hp'
  apply le_trans _ hq
  rw [loss,Nat.succ_mul,mul_assoc]
  simpa only [advances,initial,List.length_map,List.length_range] using
    Nat.add_le_add_right hdeg (d+1)

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G} {a : AlgebraicClosure F}

theorem clear_square [Fintype G] (a : K) (A : G → G → K[X]) (s : G)
    (hs : ∀ g h, (A g h).eval a = if h = g*s then 1 else 0)
    (p : G → K[X]) (k : ℕ) (h : ∀ g, (X-C a)^k ∣ ∑ t, p t * A g t) :
    ∀ g, (X-C a)^k ∣ p g := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' : ∀ g, (X-C a)^k ∣ ∑ t, p t * A g t :=
      fun g => dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (h g)
    choose y hy using ih h'
    intro t
    have hc := h (t*s⁻¹)
    simp_rw [hy,mul_assoc,← mul_sum] at hc
    rw [pow_succ] at hc
    have ha := (mul_dvd_mul_iff_left (pow_ne_zero k (X_sub_C_ne_zero a))).mp hc
    rw [dvd_iff_isRoot,IsRoot,eval_finsetSum] at ha
    simp [hs] at ha
    rw [hy,pow_succ]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr ha)

def rowLift (u : Cover c J) (g : G) : J → (AlgebraicClosure F)[X] :=
  C ∘ (algebraMap F (AlgebraicClosure F)) ∘ u.row g

def masking (u : Cover c J) (n : ℕ) (g h : G) :=
  (rowLift u h ᵥ* (repLift u.ρ g).map C) ⬝ᵥ geomVec u n

theorem masking_at (u : Cover c J) (hn : 0 < n) (ha : a ∈ points F n)
    (hca : IsCoprime (minpoly F a) c.base) (g h : G) :
    (masking u n g h).eval a = if h = g*c.tag (characteristic n a) then 1 else 0 := by
  unfold masking
  change evalRingHom a _ = _
  rw [RingHom.map_dotProduct]
  change rowEv a (rowLift u h ᵥ* (repLift u.ρ g).map C) ⬝ᵥ rowEv a (geomVec u n) = _
  rw [ev_const_mul,read_at,u.spec hn ha hca,← dotProduct_mulVec,mulVec_mulVec,← map_mul]
  have he : rowEv a (rowLift u h) = algebraMap F (AlgebraicClosure F) ∘ u.row h := by
    funext j;exact eval_C
  rw [he]
  have hw := congrArg (algebraMap F (AlgebraicClosure F)) (u.read h (g*c.tag (characteristic n a)))
  rw [RingHom.map_dotProduct,map_vec] at hw
  simp only [apply_ite (algebraMap F (AlgebraicClosure F)),map_one,map_zero] at hw
  exact hw

variable [Fintype G]

def combine (u : Cover c J) (p : G → (AlgebraicClosure F)[X]) := ∑ h, p h • rowLift u h

theorem combine_low (u : Cover c J) {p : G → (AlgebraicClosure F)[X]} (hp : low d p) :
    low d (combine u p) := by
  intro i
  rw [combine,Finset.sum_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  simp only [Pi.smul_apply,smul_eq_mul,rowLift,Function.comp_apply]
  exact natDegree_mul_le.trans (by simp [hp g])

theorem combine_rational (u : Cover c J) {p : G → (AlgebraicClosure F)[X]} {e : ℕ} (hp : rationalRow e p) :
    rationalRow e (combine u p) := by
  intro i
  rw [combine,Finset.sum_apply,Polynomial.map_sum]
  apply sum_congr rfl
  intro g _
  simp only [Pi.smul_apply,smul_eq_mul,rowLift,Function.comp_apply,
    Polynomial.map_mul,Polynomial.map_C,hp g,iter_apply,← frob_iterate,AlgHom.commutes]

theorem combine_eq (u : Cover c J) (n : ℕ) (p : G → (AlgebraicClosure F)[X]) (g : G) :
    (combine u p ᵥ* (repLift u.ρ g).map C) ⬝ᵥ geomVec u n =
    ∑ h, p h * masking u n g h := by
  rw [combine,← dotProduct_mulVec,sum_dotProduct]
  simp only [smul_vecMul,smul_dotProduct,smul_eq_mul,dotProduct_mulVec,masking]

theorem local_independent (u : Cover c J) {e : ℕ} (he : 0 < e)
    (hc : (Nat.card G).Coprime e) (ha : a ∈ points F e)
    (hca : IsCoprime (minpoly F a) c.base)
    (hn : 0 < n) (han : a ∈ points F n)
    {p : G → (AlgebraicClosure F)[X]} (hp : rationalRow e p) (hd : low d p)
    (h : (X-C a)^(Fintype.card F ^ n) ∣ combine u p ⬝ᵥ geomVec u n)
    (hq : loss u.M a * (d+1) ≤ Fintype.card F ^ n) : p = 0 := by
  have hm := transport_dvd u he hc ha hca
    ((frob_period a hn).mpr ((mem_points hn).mp han))
    (combine_rational u hp) (combine_low u hd) h hq
  simp_rw [combine_eq] at hm
  have hv := clear_square a (masking u n) _ (masking_at u hn han hca) p (d+1) hm
  funext g
  change p g = 0
  by_contra hne
  have hle := (natDegree_le_of_dvd (hv g) hne).trans (hd g)
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hle
  omega

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

theorem common_order {I : Type} [Fintype I] {A : I → K[X]} (a : K)
    (h : ∃ i, A i ≠ 0) :
    ∃ (k : ℕ) (B : I → K[X]), (∀ i, A i = (X-C a)^k * B i) ∧ ∃ i, (B i).eval a ≠ 0 := by
  let t := univ.filter fun i => A i ≠ 0
  have ht : t.Nonempty := by simpa [t,Finset.filter_nonempty_iff] using h
  obtain ⟨i,hi,hm⟩ := exists_min_image t (fun j => rootMultiplicity a (A j)) ht
  have hi' := (mem_filter.mp hi).2
  let k := rootMultiplicity a (A i)
  have hd (j : I) : (X-C a)^k ∣ A j := by
    by_cases hz : A j = 0
    · rw [hz];exact dvd_zero _
    exact (le_rootMultiplicity_iff hz).mp (hm j (mem_filter.mpr ⟨mem_univ _,hz⟩))
  choose B hB using hd
  refine ⟨k,B,hB,i,?_⟩
  intro he
  have hd' : (X-C a)^(k+1) ∣ A i := by
    rw [hB,pow_succ]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr he)
  exact Nat.not_succ_le_self k ((le_rootMultiplicity_iff hi').mpr hd')

theorem lift_fixed (p : F[X]) (e : ℕ) :
    Polynomial.map (powerMap F (AlgebraicClosure F)^e) (liftPoly F p) = liftPoly F p := by
  have he : (powerMap F (AlgebraicClosure F)^e).comp (algebraMap F (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) := by
    ext a
    rw [RingHom.comp_apply,iter_apply,← frob_iterate,AlgHom.commutes]
  exact (Polynomial.map_map ..).trans (congrArg (fun f => p.map f) he)

theorem factor_fixed {p : F[X]} {a : AlgebraicClosure F} {e : ℕ} (ha : a^(Fintype.card F ^ e) = a)
    {b : (AlgebraicClosure F)[X]} (h : liftPoly F p = (X-C a)^k * b) :
    Polynomial.map (powerMap F (AlgebraicClosure F)^e) b = b := by
  have hx := lift_fixed p e
  rw [h,Polynomial.map_mul, Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,iter_apply,ha] at hx
  exact mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero a)) hx

theorem local_const {S : Type} [CommRing S] {a : AlgebraicClosure F} (ha : a^(Fintype.card F ^ n) = a)
    (π : (AlgebraicClosure F)[X] →+* S) (hz : π ((X-C a)^(Fintype.card F ^ n)) = 0)
    (b : (AlgebraicClosure F)[X]) :
    π (b.comp (X^(Fintype.card F ^ n))) = π (C (b.eval a)) := by
  have h : π (X^(Fintype.card F ^ n)) = π (C a) := by
    rw [← iter_apply (F := F) (X-C a),map_sub,iter_apply,iter_apply,← map_pow,ha,
      map_sub,sub_eq_zero] at hz
    exact hz
  rw [← comp_C]
  change π (b.eval₂ C _) = π (b.eval₂ C _)
  rw [hom_eval₂,hom_eval₂,h]

theorem fixed_values {I : Type} [Fintype I] {A : I → F[X]} {a : AlgebraicClosure F} {e : ℕ}
    (ha : a^(Fintype.card F ^ e) = a)
    (h : ∃ i, A i ≠ 0) :
    ∃ (k : ℕ) (B : I → (AlgebraicClosure F)[X]), (∀ i, liftPoly F (A i) = (X-C a)^k * B i) ∧
    (∀ i, (powerMap F (AlgebraicClosure F)^e) ((B i).eval a) = (B i).eval a) ∧
    ∃ i, (B i).eval a ≠ 0 := by
  have hA : ∃ i, liftPoly F (A i) ≠ 0 := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Polynomial.map_ne_zero hi⟩
  obtain ⟨k,B,hB,hne⟩ := common_order a hA
  refine ⟨k,B,hB,?_,hne⟩
  intro i
  rw [← eval_map_apply,factor_fixed ha (hB i),iter_apply,ha]

def probePoly {I : ℕ} [Fintype G] (Q : ℕ) (A : G × Fin I → K[X]) (Z : G → K[X]) :=
  ∑ t, (A t).comp (X^Q) * X^(t.2.val) * Z t.1

variable [Fintype G]

omit [CommGroup G] in
theorem zero_probe {I : ℕ} {a : AlgebraicClosure F} (ha : a^(Fintype.card F ^ n) = a)
    {A : G × Fin I → F[X]} {B : G × Fin I → (AlgebraicClosure F)[X]} {Z : G → F[X]}
    (hA : ∀ t, liftPoly F (A t) = (X-C a)^k * B t)
    (h : probePoly (Fintype.card F ^ n) A Z = 0) :
    (X-C a)^(Fintype.card F ^ n) ∣
      ∑ g, polyOfVec I (fun i => (B (g,i)).eval a) * liftPoly F (Z g) := by
  let Q := Fintype.card F ^ n
  have hh : (X^Q-C a)^k * probePoly Q B (liftPoly F ∘ Z) = 0 := by
    rw [← map_zero (liftPoly F),← h,probePoly,probePoly,map_sum,mul_sum]
    apply sum_congr rfl
    intro t _
    have he : liftPoly F ((A t).comp (X^Q)) = (liftPoly F (A t)).comp (X^Q) := by
      change Polynomial.map (algebraMap F (AlgebraicClosure F)) _ = _
      rw [Polynomial.map_comp,Polynomial.map_pow,Polynomial.map_X]
      rfl
    change _ = liftPoly F ((A t).comp (X^Q) * X^t.2.val * Z t.1)
    rw [map_mul,map_mul,he,hA,mul_comp,pow_comp,sub_comp,X_comp,C_comp,map_pow,
      show liftPoly F X = X from Polynomial.map_X _]
    simp only [Function.comp_apply]
    ring
  have hn : X^Q - C a ≠ 0 := by
    intro h'
    have hd := congrArg Polynomial.natDegree (sub_eq_zero.mp h')
    rw [natDegree_X_pow,natDegree_C] at hd
    exact (show 0 < Q by unfold Q; positivity).ne' hd
  have hz := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero k hn)
  let P := (X-C a)^Q
  let π := Ideal.Quotient.mk (Ideal.span ({P} : Set (AlgebraicClosure F)[X]))
  have he (f : (AlgebraicClosure F)[X]) : π f = 0 ↔ P ∣ f :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rw [← he,← map_zero π,← hz,probePoly,Fintype.sum_prod_type]
  simp only [polyOfVec,sum_mul,map_sum,map_mul,Function.comp_apply,Q,
    local_const ha π ((he _).mpr (dvd_refl P))]

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G} {a : AlgebraicClosure F} {e I H : ℕ}

def components (u : Cover c J) (n : ℕ) (g : G) := (C ∘ u.row g) ⬝ᵥ readVec u n

variable [Fintype G]

theorem components_eq (u : Cover c J) (n : ℕ) (p : G → (AlgebraicClosure F)[X]) :
    combine u p ⬝ᵥ geomVec u n = ∑ g, p g * liftPoly F (components u n g) := by
  rw [combine,sum_dotProduct]
  apply sum_congr rfl
  intro g _
  rw [smul_dotProduct,smul_eq_mul,components,RingHom.map_dotProduct]
  have he : (liftPoly F ∘ C ∘ u.row g) = rowLift u g := by
    funext i
    exact Polynomial.map_C _
  rw [he];rfl

def aux (u : Cover c J) (n : ℕ) (b : G × Fin I → Fin H → F) :=
  probePoly (Fintype.card F ^ n) (fun t => polyOfVec H (b t)) (components u n)

theorem aux_nonzero (u : Cover c J) (he : 0 < e)
    (hc : (Nat.card G).Coprime e) (ha : a ∈ points F e)
    (hca : IsCoprime (minpoly F a) c.base)
    (hn : 0 < n) (hen : e ∣ n)
    (hq : loss u.M a * (I+1) ≤ Fintype.card F ^ n)
    {b : G × Fin I → Fin H → F} (hb : b ≠ 0) : aux u n b ≠ 0 := by
  have ha' := (frob_period a he).mpr ((mem_points he).mp ha)
  have han := (mem_points hn).mpr (((mem_points he).mp ha).trans hen)
  have han' := (frob_period a hn).mpr ((mem_points hn).mp han)
  let A := fun t => polyOfVec H (b t)
  have hA : ∃ i, A i ≠ 0 := by
    by_contra! hz
    apply hb
    funext t j
    have h := coeff_polyOfVec H (b t) j
    rw [show polyOfVec H (b t) = 0 from hz t,coeff_zero] at h
    exact h.symm
  obtain ⟨k,B,hB,hfixed,⟨⟨g,i⟩,hne⟩⟩ := fixed_values ha' hA
  let p (g : G) := polyOfVec I (fun i => (B (g,i)).eval a)
  have hp : rationalRow e p := by
    intro g'
    unfold p polyOfVec
    rw [Polynomial.map_sum]
    apply sum_congr rfl
    intro j _
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,hfixed]
  have hd : low I p := fun g' => (polyOfVec_natDegree_lt
    (show 0 < I from Nat.zero_lt_of_lt i.isLt) (fun i => (B (g',i)).eval a)).le
  intro hz
  have hv : (X-C a)^(Fintype.card F^n) ∣ combine u p ⬝ᵥ geomVec u n := by
    rw [components_eq]
    exact zero_probe han' hB hz
  have hzero := local_independent u he hc ha hca hn han hp hd hv hq
  have hcoeff : (p g).coeff i.val = (B (g,i)).eval a :=
    coeff_polyOfVec I (fun j => (B (g,j)).eval a) i
  rw [hzero,Pi.zero_apply,coeff_zero] at hcoeff
  exact hne hcoeff.symm

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G}

omit [DecidableEq J] in
theorem height_bound {A : Matrix J J K[X]} (h : ∀ i j, (A i j).natDegree ≤ d) :
    heightMat A ≤ d :=
  Finset.sup_le fun i _ => Finset.sup_le fun j _ => h i j

omit [DecidableEq J] in
theorem height_mul (A B : Matrix J J K[X]) :
    heightMat (A*B) ≤ heightMat A + heightMat B := by
  apply height_bound
  intro i j
  rw [Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun t _ =>
    natDegree_mul_le_of_le (height_entry _ _ _) (height_entry _ _ _)

theorem height_one (J K : Type) [Field K] [Fintype J] [DecidableEq J] :
    heightMat (1 : Matrix J J K[X]) ≤ 0 := by
  apply height_bound
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem height_power (A : Matrix J J F[X]) :
    heightMat ((powerMap F F[X]).mapMatrix A) ≤ Fintype.card F * heightMat A := by
  apply height_bound
  intro i j
  change (powerMap F F[X] _).natDegree ≤ _
  rw [power_apply]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (height_entry _ _ _))

def totalHeight (A : Matrix J J K[X]) := heightMat A + heightMat A.adjugate

theorem height_multProd (M : Matrix J J F[X]) (t : ℕ) :
    totalHeight (multProd M t) ≤ (Fintype.card F ^ t) * totalHeight M := by
  suffices totalHeight (multProd M t) + totalHeight M ≤
      (Fintype.card F ^ t) * totalHeight M from le_trans (Nat.le_add_right _ _) this
  unfold multProd totalHeight
  induction t with
  | zero =>
    rw [orbProd,adjugate_one,pow_zero,one_mul]
    have := height_one J F
    omega
  | succ i ih =>
    rw [orbProd.eq_2,adjugate_mul_distrib,← RingHom.map_adjugate,pow_succ',
      mul_assoc]
    let U := orbProd (powerMap F F[X]) M i
    have h1 := height_mul M ((powerMap F F[X]).mapMatrix U)
    have h2 := height_mul ((powerMap F F[X]).mapMatrix U.adjugate) M.adjugate
    have h3 := Nat.mul_le_mul_left (Fintype.card F) ih
    have h4 := height_power U
    have h5 := height_power U.adjugate
    have h6 := Nat.mul_le_mul_right (heightMat M + heightMat M.adjugate)
      (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
    simp only [Nat.mul_add] at h3 h6 ⊢
    unfold U at *
    omega

def blockRow (u : Cover c J) (t : ℕ) (h : G) (i : ℕ) :=
  (X:F[X])^i • ((C ∘ u.row h) ᵥ* multProd u.M t)

def blockCol (u : Cover c J) (t : ℕ) (g : G) :=
  (multProd u.M t).adjugate *ᵥ (C ∘ (u.ρ g *ᵥ u.w))

def blockCoeff (u : Cover c J) (t : ℕ) (g h : G) (i r : ℕ) :=
  ∑ j, hasseDeriv r (blockRow u t h i j) * blockCol u t g j

theorem block_deg (u : Cover c J) (t : ℕ) (g h : G) (i r : ℕ) :
    (blockCoeff u t g h i r).natDegree ≤ i + Fintype.card F ^ t * totalHeight u.M := by
  let M := multProd u.M t
  have hr : low (heightMat M) ((C ∘ u.row h) ᵥ* M) := by
    have hs : low 0 (C ∘ u.row h) := fun j => by simp
    simpa using low_mul hs M
  have hc : low (heightMat M.adjugate) (blockCol u t g) := by
    intro j
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact natDegree_mul_le.trans (by simpa using height_entry M.adjugate j k)
  refine (natDegree_sum_le_of_forall_le _ _ ?_).trans
    (Nat.add_le_add_left (height_multProd u.M t) i)
  intro j _
  rw [totalHeight,← Nat.add_assoc]
  apply natDegree_mul_le_of_le _ (hc j)
  apply (natDegree_hasseDeriv_le _ _).trans
  apply (Nat.sub_le _ _).trans
  exact natDegree_mul_le_of_le (natDegree_X_pow i).le (hr j)

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G} [Fintype G] {t I H : ℕ}

def conditionPoly (u : Cover c J) (t : ℕ) (g : G)
    (b : G × Fin I → Fin H → F) (r : ℕ) : F[X] :=
  ∑ z, polyOfVec H (b z) * blockCoeff u t g z.1 z.2.val r

omit [Fintype F] in
theorem lin_zero {H : ℕ} {ι : Type} [Fintype ι] (L : ι → ℕ → F[X])
    (hH : 0 < H) (m : ℕ)
    (h : ∀ z r, r < m → (L z r).natDegree ≤ d)
    (hsize : m * (H+d) < Fintype.card ι * H) :
    ∃ b : ι → Fin H → F, b ≠ 0 ∧ ∀ r < m, ∑ z, polyOfVec H (b z) * L z r = 0 := by
  let V := ι → Fin H → F
  let W := Fin m × Fin (H+d) → F
  let P (b : V) (r : ℕ) := ∑ z, polyOfVec H (b z) * L z r
  let A : V →ₗ[F] W := {
    toFun := fun b t => (P b t.1.val).coeff t.2.val
    map_add' := by
      intro b c
      funext t
      simp only [P,V,W,Pi.add_apply,polyOfVec_add,add_mul,sum_add_distrib,coeff_add]
    map_smul' := by
      intro b w
      funext t
      simp only [P,V,W,Pi.smul_apply,polyOfVec_smul,mul_assoc,← mul_sum,coeff_C_mul,
        RingHom.id_apply,smul_eq_mul] }
  have hs : Module.finrank F W < Module.finrank F V := by
    simpa [V,W,Module.finrank_pi_fintype] using hsize
  obtain ⟨b,hb,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A) hs)
  refine ⟨b,hne,?_⟩
  intro r hr
  change P b r = 0
  have hp : (P b r).natDegree < H+d := by
    apply Nat.lt_of_le_pred (by omega)
    apply natDegree_sum_le_of_forall_le
    intro z _
    refine natDegree_mul_le.trans ?_
    have := polyOfVec_natDegree_lt hH (b z)
    have := h z r hr
    rw [Nat.pred_eq_sub_one]
    omega
  ext k
  rw [coeff_zero]
  by_cases hk : k < H+d
  · exact congrFun (LinearMap.mem_ker.mp hb) (⟨r,hr⟩,⟨k,hk⟩)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem auxiliary_vector (u : Cover c J) (g : G)
    (hH : 0 < H)
    (hsize : Fintype.card F ^ t * (I+Fintype.card F ^ t*totalHeight u.M+H) <
      Fintype.card G * H * I) :
    ∃ b : G × Fin I → Fin H → F, b ≠ 0 ∧
      ∀ r < Fintype.card F ^ t, conditionPoly u t g b r = 0 := by
  unfold conditionPoly
  refine lin_zero (ι := G × Fin I) (H := H) (d := I+Fintype.card F ^ t*totalHeight u.M)
    (fun z r => blockCoeff u t g z.1 z.2.val r) hH (Fintype.card F ^ t) ?_ ?_
  · intro z r _
    exact (block_deg ..).trans (Nat.add_le_add_right z.2.isLt.le _)
  · rw [Fintype.card_prod,Fintype.card_fin,add_comm H,mul_right_comm (Fintype.card G) I H]
    exact hsize

end
end GFGStep

end
end
