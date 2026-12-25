import Conjectures.CenterManuscripts.PrimeInputUniversality.ZetaBounds

namespace PrimeInputUniversality

open scoped BigOperators
open Polynomial NumberField IsDedekindDomain

private lemma kummer_irreducible {E : Type*} [Field E] [CharZero E]
    (l : ℕ) (hl : Nat.Prime l) (hl_odd : Odd l)
    (ζ : E) (hζl : ζ ^ l = 1) (hζ1 : ζ ≠ 1)
    (c : E) (hc : ¬ ∃ x : E, x ^ l = c) :
    Irreducible (X ^ l - C c : E[X]) := by
  classical
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    exact hc ⟨0, zero_pow hl.ne_zero⟩
  let f : E[X] := X ^ l - C c
  have hf_monic : f.Monic := monic_X_pow_sub_C c hl.ne_zero
  have hf_deg : f.natDegree = l := natDegree_X_pow_sub_C c
  have hζ_ord : orderOf ζ = l := by
    have hdvd : orderOf ζ ∣ l := orderOf_dvd_of_pow_eq_one hζl
    rcases (Nat.dvd_prime hl).mp hdvd with h1 | hl'
    · exact absurd (orderOf_eq_one_iff.mp h1) hζ1
    · exact hl'
  let A := AlgebraicClosure E
  let emb : E →+* A := algebraMap E A
  have hβ_ex : ∃ β : A, β ^ l = emb c := by
    have hdeg_pos : 0 < (f.map emb).degree := by
      rw [Polynomial.degree_map_eq_of_injective emb.injective,
        Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]
      exact_mod_cast hl.pos
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (f.map emb) (ne_of_gt hdeg_pos)
    refine ⟨β, ?_⟩
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hβ
    exact hβ
  obtain ⟨β, hβ⟩ := hβ_ex
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl.ne_zero] at hβ
    exact hc0 (emb.injective (by simpa using hβ.symm))
  have hroots_inj : Function.Injective (fun j : Fin l => emb ζ ^ j.val * β) := by
    intro j₁ j₂ h
    have h1 : emb ζ ^ j₁.val = emb ζ ^ j₂.val := mul_right_cancel₀ hβ0 h
    have h2 : ζ ^ j₁.val = ζ ^ j₂.val := by
      apply emb.injective
      simpa [map_pow] using h1
    have h3 : j₁.val = j₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : ζ ^ (j₂.val - j₁.val) = 1 := by
          have hζne : ζ ≠ 0 := by intro h0; rw [h0, zero_pow hl.ne_zero] at hζl; exact zero_ne_one hζl
          have hmul : ζ ^ j₁.val * ζ ^ (j₂.val - j₁.val) = ζ ^ j₁.val * 1 := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, h2]
          exact mul_left_cancel₀ (pow_ne_zero _ hζne) hmul
        have hdvd := orderOf_dvd_of_pow_eq_one hdiff
        rw [hζ_ord] at hdvd
        have hpos : 0 < j₂.val - j₁.val := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · have hdiff : ζ ^ (j₁.val - j₂.val) = 1 := by
          have hζne : ζ ≠ 0 := by intro h0; rw [h0, zero_pow hl.ne_zero] at hζl; exact zero_ne_one hζl
          have hmul : ζ ^ j₂.val * ζ ^ (j₁.val - j₂.val) = ζ ^ j₂.val * 1 := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, h2]
          exact mul_left_cancel₀ (pow_ne_zero _ hζne) hmul
        have hdvd := orderOf_dvd_of_pow_eq_one hdiff
        rw [hζ_ord] at hdvd
        have hpos : 0 < j₁.val - j₂.val := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
    exact Fin.ext h3
  have hf_map_eq : f.map emb = ∏ j : Fin l, (X - C (emb ζ ^ j.val * β)) := by
    have hprod_monic : (∏ j : Fin l, (X - C (emb ζ ^ j.val * β))).Monic :=
      monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hprod_deg : (∏ j : Fin l, (X - C (emb ζ ^ j.val * β))).natDegree = l := by
      rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    have hprod_dvd : (∏ j : Fin l, (X - C (emb ζ ^ j.val * β))) ∣ f.map emb := by
      refine Finset.prod_dvd_of_coprime ?_ fun j _ => ?_
      · intro j₁ _ j₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hne (hroots_inj h))))
      · rw [Polynomial.dvd_iff_isRoot]
        simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero, mul_pow, hβ]
        rw [← pow_mul, mul_comm j.val l, pow_mul, ← map_pow, hζl, map_one, one_pow, one_mul]
    obtain ⟨q, hq⟩ := hprod_dvd
    have hq_monic : q.Monic := by
      have hm : (f.map emb).Monic := hf_monic.map emb
      rw [hq] at hm
      exact hprod_monic.of_mul_monic_left hm
    have hq_deg : q.natDegree = 0 := by
      have h1 : (f.map emb).natDegree = l := by
        rw [Polynomial.natDegree_map_eq_of_injective emb.injective, hf_deg]
      have h2 : (f.map emb).natDegree = (∏ j : Fin l, (X - C (emb ζ ^ j.val * β))).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul hprod_monic.ne_zero hq_monic.ne_zero]
      omega
    have hq_eq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq_eq1, mul_one]
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hf_deg] at hdeg0
    exact hl.ne_zero hdeg0
  · by_cases hg0 : g.natDegree = 0
    · left
      have hgne : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hgh; exact hf_monic.ne_zero hgh
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hgne, hg0]; rfl)
    · by_cases hh0 : h.natDegree = 0
      · right
        have hhne : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hgh; exact hf_monic.ne_zero hgh
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hhne, hh0]; rfl)
      · exfalso
        have hgne : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hgh; exact hf_monic.ne_zero hgh
        have hhne : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hgh; exact hf_monic.ne_zero hgh
        have hdeg_sum : g.natDegree + h.natDegree = l := by
          rw [← Polynomial.natDegree_mul hgne hhne, ← hgh, hf_deg]
        set d := g.natDegree
        have hd_pos : 1 ≤ d := by omega
        have hd_lt : d < l := by omega
        let g' : E[X] := C g.leadingCoeff⁻¹ * g
        have hg'_monic : g'.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hgne)]
        have hg'_deg : g'.natDegree = d := by
          rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hgne))]
        have hg'_dvd : g'.map emb ∣ ∏ j : Fin l, (X - C (emb ζ ^ j.val * β)) := by
          rw [← hf_map_eq, show f = g * h from hgh, Polynomial.map_mul]
          refine ⟨C (emb g.leadingCoeff) * h.map emb, ?_⟩
          simp only [g', Polynomial.map_mul, Polynomial.map_C]
          have hinv : C (emb g.leadingCoeff) * C (emb g.leadingCoeff⁻¹) = 1 := by
            rw [← Polynomial.C_mul, ← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hgne),
              map_one, map_one]
          linear_combination - (map emb g * map emb h) * hinv
        have hsplit_g' : ∃ S : Finset (Fin l), S.card = d ∧
            g'.map emb = ∏ j ∈ S, (X - C (emb ζ ^ j.val * β)) := by
          let S : Finset (Fin l) := Finset.univ.filter (fun j => (g'.map emb).IsRoot (emb ζ ^ j.val * β))
          have hS_dvd : (∏ j ∈ S, (X - C (emb ζ ^ j.val * β))) ∣ g'.map emb := by
            refine Finset.prod_dvd_of_coprime ?_ fun j hj => ?_
            · intro j₁ _ j₂ _ hne
              exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
                (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hne (hroots_inj h))))
            · exact Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hj).2
          have hg'_dvd_S : g'.map emb ∣ ∏ j ∈ S, (X - C (emb ζ ^ j.val * β)) := by
            have hcomp : ∏ j : Fin l, (X - C (emb ζ ^ j.val * β)) =
                (∏ j ∈ S, (X - C (emb ζ ^ j.val * β))) *
                (∏ j ∈ Finset.univ \ S, (X - C (emb ζ ^ j.val * β))) := by
              rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
            rw [hcomp] at hg'_dvd
            have hcop_rest : IsCoprime (g'.map emb) (∏ j ∈ Finset.univ \ S, (X - C (emb ζ ^ j.val * β))) := by
              refine IsCoprime.prod_right fun j hj => ?_
              have hjnot : ¬ (g'.map emb).IsRoot (emb ζ ^ j.val * β) := by
                intro hr
                exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr⟩)
              exact (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
                (fun hd => hjnot (Polynomial.dvd_iff_isRoot.mp hd)) |> IsCoprime.symm
            exact hcop_rest.dvd_of_dvd_mul_right hg'_dvd
          have heq_S : g'.map emb = ∏ j ∈ S, (X - C (emb ζ ^ j.val * β)) :=
            Polynomial.eq_of_monic_of_associated (hg'_monic.map emb)
              (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
              (associated_of_dvd_dvd hg'_dvd_S hS_dvd)
          refine ⟨S, ?_, heq_S⟩
          have h1 : (g'.map emb).natDegree = d := by
            rw [Polynomial.natDegree_map_eq_of_injective emb.injective, hg'_deg]
          rw [heq_S, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _] at h1
          simpa only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] using h1
        obtain ⟨S, hScard, hSeq⟩ := hsplit_g'
        have heval0 := congrArg (Polynomial.eval 0) hSeq
        simp only [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at heval0
        have hpow_l : emb (g'.coeff 0) ^ l = emb (((-1 : E) ^ d) * c ^ d) := by
          rw [heval0, ← Finset.prod_pow]
          have hterm : ∀ j ∈ S, (-(emb ζ ^ j.val * β)) ^ l = (-1 : A) * emb c := by
            intro j _
            rw [hl_odd.neg_pow, mul_pow, ← pow_mul, mul_comm j.val l, pow_mul, ← map_pow,
              hζl, map_one, one_pow, one_mul, hβ]
            ring
          rw [Finset.prod_congr rfl hterm, Finset.prod_const, hScard, mul_pow]
          simp [map_mul, map_pow]
        have hpow_E : ((-1 : E) ^ d * g'.coeff 0) ^ l = c ^ d := by
          apply emb.injective
          rw [map_pow, map_mul, mul_pow, map_pow, hpow_l, map_mul, map_pow, map_pow,
            map_neg, map_one]
          have hneg1 : (((-1 : A) ^ d) ^ l) * ((-1 : A) ^ d) = 1 := by
            rw [← pow_mul, ← pow_add, ← mul_add_one]
            have heven : Even (l + 1) := hl_odd.add_one
            obtain ⟨k, hk⟩ := heven
            have hexp : d * (l + 1) = 2 * (d * k) := by rw [hk]; ring
            rw [hexp, pow_mul]
            simp
          calc
            ((-1 : A) ^ d) ^ l * ((-1 : A) ^ d * emb c ^ d)
                = (((-1 : A) ^ d) ^ l * (-1 : A) ^ d) * emb c ^ d := by ring
            _ = emb c ^ d := by rw [hneg1, one_mul]
        have hcop : Nat.Coprime d l := (hl.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
        have hbez := Nat.gcd_eq_gcd_ab d l
        rw [hcop.gcd_eq_one] at hbez
        set α : ℤ := Nat.gcdA d l
        set γ : ℤ := Nat.gcdB d l
        set u : E := (-1 : E) ^ d * g'.coeff 0
        have hu_pow : u ^ l = c ^ d := hpow_E
        have hu_ne : u ≠ 0 := by
          intro h0
          rw [h0, zero_pow hl.ne_zero] at hu_pow
          exact pow_ne_zero d hc0 hu_pow.symm
        refine hc ⟨u ^ α * c ^ γ, ?_⟩
        have hexp : (d : ℤ) * α + (l : ℤ) * γ = 1 := by
          have : (1 : ℤ) = (d : ℤ) * α + (l : ℤ) * γ := by simpa [α, γ] using hbez
          linarith
        calc
          (u ^ α * c ^ γ) ^ l
              = (u ^ α) ^ (l : ℤ) * (c ^ γ) ^ (l : ℤ) := by
                rw [mul_pow, zpow_natCast, zpow_natCast]
          _ = (u ^ (l : ℤ)) ^ α * c ^ ((l : ℤ) * γ) := by
                rw [← zpow_mul, ← zpow_mul, mul_comm α (l : ℤ), zpow_mul u, mul_comm γ (l : ℤ)]
          _ = (c ^ d) ^ α * c ^ ((l : ℤ) * γ) := by
                rw [zpow_natCast, hu_pow]
          _ = c ^ ((d : ℤ) * α) * c ^ ((l : ℤ) * γ) := by
                rw [← zpow_natCast c d, ← zpow_mul]
          _ = c ^ ((d : ℤ) * α + (l : ℤ) * γ) := by
                rw [← zpow_add₀ hc0]
          _ = c := by rw [hexp, zpow_one]

private lemma odd_dvd_of_two_dvd_mul {R : Type*} [CommRing R] {m : ℕ} (hm : Odd m) {z : R}
    (h : (2 : R) ∣ (m : R) * z) : (2 : R) ∣ z := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨w, hw⟩ := h
  refine ⟨w - (k : R) * z, ?_⟩
  have hcast : ((2 * k + 1 : ℕ) : R) = 2 * (k : R) + 1 := by push_cast; ring
  rw [hcast] at hw
  linear_combination hw

private lemma two_unramified_cyclotomic (l : ℕ) (hl : Nat.Prime l) (hl_odd : Odd l) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ζ : 𝓞 E),
      ζ ^ l = 1 ∧ ζ ≠ 1 ∧
      (∀ z : 𝓞 E, (2 : 𝓞 E) ∣ z ^ 2 → (2 : 𝓞 E) ∣ z) := by
  classical
  haveI : Fact (Nat.Prime l) := ⟨hl⟩
  let f : ℚ[X] := Polynomial.cyclotomic l ℚ
  have hf_irr : Irreducible f := Polynomial.cyclotomic.irreducible_rat hl.pos
  have hf_monic : f.Monic := Polynomial.cyclotomic.monic l ℚ
  have hf_deg : f.natDegree = l - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hl]
  let E := AdjoinRoot f
  haveI : Fact (Irreducible f) := ⟨hf_irr⟩
  have hl1 : 1 ≤ l := hl.one_le
  have hl2 : 2 ≤ l := hl.two_le
  have hl3 : 3 ≤ l := by
    have hne2 : l ≠ 2 := by intro h; subst h; exact Nat.not_odd_iff_even.mpr even_two hl_odd
    omega
  let pb := AdjoinRoot.powerBasis hf_monic.ne_zero
  haveI : FiniteDimensional ℚ E := Module.Finite.of_basis pb.basis
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  haveI : NumberField E := ⟨⟩
  let ζK : E := AdjoinRoot.root f
  have hf_eq : f = ∑ i ∈ Finset.range l, X ^ i := Polynomial.cyclotomic_prime ℚ l
  have hζ_sum : ∑ i ∈ Finset.range l, ζK ^ i = 0 := by
    have hr : Polynomial.aeval ζK (∑ i ∈ Finset.range l, (X : ℚ[X]) ^ i) = 0 := by
      rw [← hf_eq]
      exact (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    rw [map_sum] at hr
    simpa only [map_pow, Polynomial.aeval_X] using hr
  have hζl : ζK ^ l = 1 := by
    have hmul : (ζK - 1) * ∑ i ∈ Finset.range l, ζK ^ i = ζK ^ l - 1 := by
      simpa [mul_comm] using geom_sum_mul ζK l
    rw [hζ_sum, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hζ1 : ζK ≠ 1 := by
    intro h1
    rw [h1] at hζ_sum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hζ_sum
    exact (Nat.cast_ne_zero.mpr hl.ne_zero) hζ_sum
  have hζ_int : IsIntegral ℤ ζK :=
    ⟨X ^ l - 1, monic_X_pow_sub_C 1 hl.ne_zero, by simp [hζl]⟩
  let ζO : 𝓞 E := ⟨ζK, hζ_int⟩
  have hζOl : ζO ^ l = 1 := Subtype.ext hζl
  have hζO1 : ζO ≠ 1 := fun h => hζ1 (congrArg Subtype.val h)
  have htrace_pow : ∀ k : ℕ, k < l → Algebra.trace ℚ E (ζK ^ k) = if k = 0 then (l - 1 : ℚ) else -1 := by
    intro k hk
    have hdim : pb.dim = l - 1 := by simp [pb, hf_deg]
    have htr_mat : Algebra.trace ℚ E (ζK ^ k) =
        Matrix.trace (Algebra.leftMulMatrix pb.basis (ζK ^ k)) := by
      have h1 := @Algebra.trace_eq_matrix_trace ℚ (AdjoinRoot f) _ _ (AdjoinRoot.instAlgebra f) _ _ _ pb.basis (ζK ^ k)
      convert h1
      exact Subsingleton.elim _ _
    rw [htr_mat]
    have hpow_ne : ∀ j : Fin pb.dim, pb.basis j = ζK ^ j.val := fun j => pb.basis_eq_pow j
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, ↓reduceIte]
      have hmat : Algebra.leftMulMatrix pb.basis (1 : E) = 1 := by
        ext i j
        rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, pb.basis.repr_self, Finsupp.single_apply,
          Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hmat, Matrix.trace_one, Fintype.card_fin, hdim]
      rw [Nat.cast_sub hl1, Nat.cast_one]
    · simp only [hk0, ↓reduceIte]
      have hdiag : ∀ i : Fin pb.dim,
          Algebra.leftMulMatrix pb.basis (ζK ^ k) i i =
            if i.val + k = l - 1 then -1 else 0 := by
        intro i
        rw [Algebra.leftMulMatrix_eq_repr_mul, hpow_ne i, ← pow_add]
        have hi_lt : i.val < l - 1 := by omega
        by_cases hsum : k + i.val < l - 1
        · have hne : i.val + k ≠ l - 1 := by omega
          rw [if_neg hne]
          have hmem : ζK ^ (k + i.val) = pb.basis ⟨k + i.val, by omega⟩ := (hpow_ne ⟨k + i.val, by omega⟩).symm
          rw [hmem, pb.basis.repr_self, Finsupp.single_apply]
          have hne_fin : (⟨k + i.val, by omega⟩ : Fin pb.dim) ≠ i := by
            intro heq
            have hv : k + i.val = i.val := congrArg Fin.val heq
            omega
          simp [hne_fin]
        · by_cases heq : k + i.val = l - 1
          · have heq' : i.val + k = l - 1 := by omega
            rw [if_pos heq', heq]
            have hlast : ζK ^ (l - 1) = - ∑ j ∈ Finset.range (l - 1), ζK ^ j := by
              have hsplit : ∑ j ∈ Finset.range l, ζK ^ j =
                  (∑ j ∈ Finset.range (l - 1), ζK ^ j) + ζK ^ (l - 1) := by
                have hl_eq : l = (l - 1) + 1 := by omega
                conv_lhs => rw [hl_eq, Finset.sum_range_succ]
              rw [hζ_sum] at hsplit
              exact eq_neg_of_add_eq_zero_right hsplit.symm
            rw [hlast, map_neg, Finsupp.neg_apply]
            have hsum_eq : ∑ j ∈ Finset.range (l - 1), ζK ^ j = ∑ j : Fin pb.dim, pb.basis j := by
              rw [← Finset.sum_coe_sort (Finset.range (l - 1))]
              refine Finset.sum_bij (fun j _ => ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact Subtype.ext (by simpa using congrArg Fin.val h)
              · intro j _; exact ⟨⟨j.val, Finset.mem_range.mpr (by omega)⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro j _; exact (hpow_ne ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩).symm
            rw [hsum_eq, map_sum]
            have hsum_apply : ∀ (g : Fin pb.dim → Fin pb.dim →₀ ℚ) (idx : Fin pb.dim),
                (∑ j : Fin pb.dim, g j) idx = ∑ j : Fin pb.dim, g j idx := fun g idx => by
              simp [map_sum (Finsupp.applyAddHom idx) g Finset.univ]
            rw [hsum_apply]
            simp only [pb.basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          · have hgt : l ≤ k + i.val := by omega
            have hne : i.val + k ≠ l - 1 := by omega
            rw [if_neg hne]
            have hred : ζK ^ (k + i.val) = ζK ^ (k + i.val - l) := by
              have : k + i.val = l + (k + i.val - l) := by omega
              conv_lhs => rw [this, pow_add, hζl, one_mul]
            rw [hred]
            have hlt_rem : k + i.val - l < l - 1 := by omega
            have hmem : ζK ^ (k + i.val - l) = pb.basis ⟨k + i.val - l, by omega⟩ :=
              (hpow_ne ⟨k + i.val - l, by omega⟩).symm
            rw [hmem, pb.basis.repr_self, Finsupp.single_apply]
            have hne_fin : (⟨k + i.val - l, by omega⟩ : Fin pb.dim) ≠ i := by
              intro hEq
              have hv : k + i.val - l = i.val := congrArg Fin.val hEq
              omega
            simp [hne_fin]
      rw [Matrix.trace]
      simp only [Matrix.diag_apply]
      rw [Finset.sum_congr rfl fun i _ => hdiag i]
      have huniq : ∃! i : Fin pb.dim, i.val + k = l - 1 := by
        refine ⟨⟨l - 1 - k, by omega⟩, by dsimp; omega, fun j hj => Fin.ext (by dsimp; omega)⟩
      obtain ⟨i₀, hi₀, huniq'⟩ := huniq
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hjne
        have hne : j.val + k ≠ l - 1 := fun h => hjne (huniq' j h)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hl_mul_mem : ∀ x : 𝓞 E, ∃ b : Fin (l - 1) → ℤ,
      ((l : ℤ) : E) * (x : E) = ∑ i : Fin (l - 1), (b i : E) * ζK ^ i.val := by
    intro x
    have hdim : pb.dim = l - 1 := by simp [pb, hf_deg]
    let a : Fin (l - 1) → ℚ := fun i => pb.basis.repr (x : E) ⟨i.val, by omega⟩
    have hx_eq : (x : E) = ∑ i : Fin (l - 1), (a i : E) * ζK ^ i.val := by
      have hr := (pb.basis.sum_repr (x : E)).symm
      rw [hr]
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _
        rw [pb.basis_eq_pow, Algebra.smul_def]
        rfl
    have ha_int : ∀ j : Fin (l - 1), ∃ z : ℤ, (z : ℚ) = (l : ℚ) * a j := by
      have hind : ∀ m : ℕ, (hm : m < l - 1) → ∃ z : ℤ, (z : ℚ) = (l : ℚ) * a ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero =>
          intro hm
          have htr_int : IsIntegral ℤ (Algebra.trace ℚ E ((x : E) * (1 - ζK))) :=
            Algebra.isIntegral_trace (IsIntegral.mul x.2 (IsIntegral.sub isIntegral_one hζ_int))
          obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_int
          refine ⟨z, ?_⟩
          have hz' : (z : ℚ) = Algebra.trace ℚ E ((x : E) * (1 - ζK)) := hz
          rw [hz']
          have hcalc : Algebra.trace ℚ E ((x : E) * (1 - ζK)) = (l : ℚ) * a ⟨0, hm⟩ := by
            rw [hx_eq, Finset.sum_mul, map_sum]
            rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin (l - 1))]
            · have h1 : (a ⟨0, hm⟩ : E) * ζK ^ 0 * (1 - ζK) = a ⟨0, hm⟩ • (ζK ^ 0 - ζK ^ 1) := by
                rw [Algebra.smul_def, pow_zero, pow_one, mul_one]
                rfl
              rw [h1, map_smul, map_sub, htrace_pow 0 hl.pos, htrace_pow 1 hl.one_lt]
              simp only [↓reduceIte, one_ne_zero, smul_eq_mul]
              ring
            · intro i _ hine
              have hi_pos : 0 < i.val := by
                by_contra h0
                have : i.val = 0 := by omega
                exact hine (Fin.ext this)
              have hi_lt : i.val < l - 1 := i.isLt
              have h1 : (a i : E) * ζK ^ i.val * (1 - ζK) = a i • (ζK ^ i.val - ζK ^ (i.val + 1)) := by
                rw [Algebra.smul_def, pow_succ]
                change (algebraMap ℚ E (a i)) * ζK ^ i.val * (1 - ζK) =
                  (algebraMap ℚ E (a i)) * (ζK ^ i.val - ζK ^ i.val * ζK)
                ring
              rw [h1, map_smul, map_sub, htrace_pow i.val (by omega), htrace_pow (i.val + 1) (by omega)]
              have hi0 : i.val ≠ 0 := by omega
              have hi1 : i.val + 1 ≠ 0 := by omega
              simp [hi0, hi1]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          exact hcalc
        | succ m ih =>
          intro hm
          obtain ⟨zprev, hzprev⟩ := ih (by omega)
          have htr_int : IsIntegral ℤ (Algebra.trace ℚ E ((x : E) * (ζK ^ (l - (m + 1)) - ζK ^ (l - m)))) :=
            Algebra.isIntegral_trace (IsIntegral.mul x.2 (IsIntegral.sub (IsIntegral.pow hζ_int _) (IsIntegral.pow hζ_int _)))
          obtain ⟨zdiff, hzdiff⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_int
          refine ⟨zdiff + zprev, ?_⟩
          have hcalc : Algebra.trace ℚ E ((x : E) * (ζK ^ (l - (m + 1)) - ζK ^ (l - m))) =
              (l : ℚ) * a ⟨m + 1, hm⟩ - (l : ℚ) * a ⟨m, by omega⟩ := by
            rw [hx_eq, Finset.sum_mul, map_sum]
            have hterm : ∀ i : Fin (l - 1),
                Algebra.trace ℚ E ((a i : E) * ζK ^ i.val * (ζK ^ (l - (m + 1)) - ζK ^ (l - m))) =
                if i.val = m + 1 then (l : ℚ) * a i
                else if i.val = m then -((l : ℚ) * a i)
                else 0 := by
              intro i
              have h1 : (a i : E) * ζK ^ i.val * (ζK ^ (l - (m + 1)) - ζK ^ (l - m)) =
                  a i • (ζK ^ (i.val + (l - (m + 1))) - ζK ^ (i.val + (l - m))) := by
                rw [Algebra.smul_def, mul_sub, pow_add, pow_add]
                change (algebraMap ℚ E (a i)) * ζK ^ i.val * ζK ^ (l - (m + 1)) -
                  (algebraMap ℚ E (a i)) * ζK ^ i.val * ζK ^ (l - m) = _
                ring
              rw [h1, map_smul, map_sub]
              have hred : ∀ n : ℕ, Algebra.trace ℚ E (ζK ^ n) =
                  if Nat.mod n l = 0 then (l - 1 : ℚ) else -1 := by
                intro n
                have hdiv : l * (n / l) + Nat.mod n l = n := Nat.div_add_mod n l
                have hpow : ζK ^ n = ζK ^ (Nat.mod n l) := by
                  conv_lhs => rw [← hdiv, pow_add, pow_mul, hζl, one_pow, one_mul]
                rw [hpow]
                exact htrace_pow (Nat.mod n l) (Nat.mod_lt n hl.pos)
              rw [hred, hred]
              have hmod1 : Nat.mod (i.val + (l - (m + 1))) l = 0 ↔ i.val = m + 1 := by
                have hi_lt := i.isLt
                constructor
                · intro h0
                  have hdvd := Nat.dvd_of_mod_eq_zero h0
                  obtain ⟨q, hq⟩ := hdvd
                  have hlt1 : 0 < i.val + (l - (m + 1)) := by omega
                  have hlt2 : i.val + (l - (m + 1)) < 2 * l := by omega
                  have hq1 : q = 1 := by nlinarith
                  rw [hq1, mul_one] at hq
                  omega
                · intro heq
                  rw [heq, show m + 1 + (l - (m + 1)) = l by omega]
                  exact Nat.mod_self l
              have hmod2 : Nat.mod (i.val + (l - m)) l = 0 ↔ i.val = m := by
                have hi_lt := i.isLt
                constructor
                · intro h0
                  have hdvd := Nat.dvd_of_mod_eq_zero h0
                  obtain ⟨q, hq⟩ := hdvd
                  have hlt1 : 0 < i.val + (l - m) := by omega
                  have hlt2 : i.val + (l - m) < 2 * l := by omega
                  have hq1 : q = 1 := by nlinarith
                  rw [hq1, mul_one] at hq
                  omega
                · intro heq
                  rw [heq, show m + (l - m) = l by omega]
                  exact Nat.mod_self l
              by_cases h1eq : i.val = m + 1
              · have h2ne : i.val ≠ m := by omega
                rw [if_pos h1eq, if_pos (hmod1.mpr h1eq), if_neg (mt hmod2.mp h2ne)]
                simp [smul_eq_mul]; ring
              · rw [if_neg h1eq, if_neg (mt hmod1.mp h1eq)]
                by_cases h2eq : i.val = m
                · rw [if_pos h2eq, if_pos (hmod2.mpr h2eq)]
                  simp [smul_eq_mul]; ring
                · rw [if_neg h2eq, if_neg (mt hmod2.mp h2eq)]
                  simp
            rw [Finset.sum_congr rfl fun i _ => hterm i]
            have hsplit_sum :
                ∑ i : Fin (l - 1), (if i.val = m + 1 then (l : ℚ) * a i else if i.val = m then -((l : ℚ) * a i) else 0) =
                (l : ℚ) * a ⟨m + 1, hm⟩ + (-((l : ℚ) * a ⟨m, by omega⟩)) := by
              have hne_fin : (⟨m + 1, hm⟩ : Fin (l - 1)) ≠ ⟨m, by omega⟩ := fun h => by
                have hv : m + 1 = m := congrArg Fin.val h; omega
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m + 1, hm⟩ : Fin (l - 1)))]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_fin.symm, Finset.mem_univ _⟩)]
              have hrest : ∑ i ∈ (Finset.univ.erase (⟨m + 1, hm⟩ : Fin (l - 1))).erase ⟨m, by omega⟩,
                  (if i.val = m + 1 then (l : ℚ) * a i else if i.val = m then -((l : ℚ) * a i) else 0) = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hne2 : i ≠ ⟨m, by omega⟩ := (Finset.mem_erase.mp hi).1
                have hne1 : i ≠ ⟨m + 1, hm⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                have hv1 : i.val ≠ m + 1 := fun h => hne1 (Fin.ext h)
                have hv2 : i.val ≠ m := fun h => hne2 (Fin.ext h)
                simp [hv1, hv2]
              rw [hrest, add_zero]
              simp [show m ≠ m + 1 by omega]
            linarith
          have hzdiff' : (zdiff : ℚ) = Algebra.trace ℚ E ((x : E) * (ζK ^ (l - (m + 1)) - ζK ^ (l - m))) := hzdiff
          push_cast
          rw [hzdiff', hzprev, hcalc]
          ring
      intro j
      exact hind j.val j.isLt
    choose b hb using ha_int
    refine ⟨b, ?_⟩
    rw [hx_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ((b i : ℤ) : E) = ((l : ℤ) : E) * (a i : E) := by
      have := congrArg (algebraMap ℚ E) (hb i)
      simpa using this
    rw [hcast]
    ring
  refine ⟨E, inferInstance, inferInstance, ζO, hζOl, hζO1, fun z hz2 => ?_⟩
  obtain ⟨y, hy⟩ := hz2
  obtain ⟨b, hb⟩ := hl_mul_mem z
  obtain ⟨d, hd⟩ := hl_mul_mem y
  have h2dvd_b : ∀ i : Fin (l - 1), (2 : ℤ) ∣ b i := by
    let w : E := ∑ i : Fin (l - 1), (b i : E) * ζK ^ i.val
    have hw_sq : w ^ 2 = 2 * ((l : ℤ) : E) * ∑ i : Fin (l - 1), (d i : E) * ζK ^ i.val := by
      have h1 : w = ((l : ℤ) : E) * (z : E) := hb.symm
      have h2 : (z : E) ^ 2 = 2 * (y : E) := by
        have := congrArg (algebraMap (𝓞 E) E) hy
        simpa only [map_pow, map_mul, map_ofNat] using this
      calc
        w ^ 2 = ((l : ℤ) : E) ^ 2 * (z : E) ^ 2 := by rw [h1, mul_pow]
        _ = 2 * ((l : ℤ) : E) * (((l : ℤ) : E) * (y : E)) := by rw [h2]; ring
        _ = 2 * ((l : ℤ) : E) * ∑ i : Fin (l - 1), (d i : E) * ζK ^ i.val := by rw [hd]
    let cSq : Fin l → ℤ := fun k =>
      ∑ i : Fin (l - 1), ∑ j : Fin (l - 1),
        if Nat.mod (i.val + j.val) l = k.val then b i * b j else 0
    have hw_sq_expand : w ^ 2 = ∑ k : Fin l, (cSq k : E) * ζK ^ k.val := by
      rw [sq, show w = ∑ i : Fin (l - 1), (b i : E) * ζK ^ i.val from rfl,
        Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hterm_eq : ∀ i j : Fin (l - 1),
          ((b i : E) * ζK ^ i.val) * ((b j : E) * ζK ^ j.val) =
          ∑ k : Fin l, (if Nat.mod (i.val + j.val) l = k.val then ((b i * b j : ℤ) : E) * ζK ^ k.val else 0) := by
        intro i j
        rw [Finset.sum_eq_single (⟨Nat.mod (i.val + j.val) l, Nat.mod_lt _ hl.pos⟩ : Fin l)]
        · simp only [↓reduceIte, Int.cast_mul]
          have hpow : ζK ^ (i.val + j.val) = ζK ^ (Nat.mod (i.val + j.val) l) := by
            have hdiv : l * ((i.val + j.val) / l) + Nat.mod (i.val + j.val) l = i.val + j.val :=
              Nat.div_add_mod (i.val + j.val) l
            conv_lhs => rw [← hdiv, pow_add, pow_mul, hζl, one_pow, one_mul]
          calc
            (b i : E) * ζK ^ i.val * ((b j : E) * ζK ^ j.val)
                = (b i : E) * (b j : E) * ζK ^ (i.val + j.val) := by rw [pow_add]; ring
            _ = (b i : E) * (b j : E) * ζK ^ (Nat.mod (i.val + j.val) l) := by rw [hpow]
        · intro k _ hkne
          have hne : Nat.mod (i.val + j.val) l ≠ k.val := fun h => hkne (Fin.ext h.symm)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      simp_rw [hterm_eq]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cSq, Int.cast_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have hlast_pow : ζK ^ (l - 1) = - ∑ k : Fin (l - 1), ζK ^ k.val := by
      have hsplit : ∑ j ∈ Finset.range l, ζK ^ j =
          (∑ j ∈ Finset.range (l - 1), ζK ^ j) + ζK ^ (l - 1) := by
        have hl_eq : l = (l - 1) + 1 := by omega
        conv_lhs => rw [hl_eq, Finset.sum_range_succ]
      have hfin : ∑ j ∈ Finset.range (l - 1), ζK ^ j = ∑ k : Fin (l - 1), ζK ^ k.val := by
        rw [← Finset.sum_coe_sort (Finset.range (l - 1))]
        refine Finset.sum_bij (fun j _ => ⟨j.1, Finset.mem_range.mp j.2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Subtype.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.val, Finset.mem_range.mpr j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hζ_sum, hfin] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit.symm
    have hcoeff_eq : ∀ k : Fin (l - 1),
        cSq ⟨k.val, by omega⟩ - cSq ⟨l - 1, by omega⟩ = 2 * (l : ℤ) * d k := by
      have hsum_eq :
          ∑ k : Fin (l - 1), (((cSq ⟨k.val, by omega⟩ - cSq ⟨l - 1, by omega⟩ : ℤ) : ℚ)) • pb.basis ⟨k.val, by simp [pb, hf_deg]⟩ =
          ∑ k : Fin (l - 1), (((2 * (l : ℤ) * d k : ℤ) : ℚ)) • pb.basis ⟨k.val, by simp [pb, hf_deg]⟩ := by
        have hLHS : ∑ k : Fin (l - 1), (((cSq ⟨k.val, by omega⟩ - cSq ⟨l - 1, by omega⟩ : ℤ) : ℚ)) • pb.basis ⟨k.val, by simp [pb, hf_deg]⟩ = w ^ 2 := by
          rw [hw_sq_expand]
          have hsplit : ∑ k : Fin l, (cSq k : E) * ζK ^ k.val =
              (∑ k : Fin (l - 1), (cSq ⟨k.val, by omega⟩ : E) * ζK ^ k.val) +
              (cSq ⟨l - 1, by omega⟩ : E) * ζK ^ (l - 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨l - 1, by omega⟩ : Fin l)), add_comm]
            congr 1
            symm
            refine Finset.sum_bij (fun k _ => ⟨k.val, by have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
            · intro k _
              have hk := k.isLt
              rw [Finset.mem_erase]
              exact ⟨fun h => by have hv : k.val = l - 1 := congrArg Fin.val h; omega, Finset.mem_univ _⟩
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro k hk
              rw [Finset.mem_erase] at hk
              have hkl := k.isLt
              have hlt : k.val < l - 1 := by
                have hne : k.val ≠ l - 1 := fun h => hk.1 (Fin.ext h)
                omega
              exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro _ _; rfl
          rw [hsplit, hlast_pow, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen, Algebra.smul_def, map_intCast]
          push_cast
          change ((cSq ⟨k.val, by omega⟩ : E) - (cSq ⟨l - 1, by omega⟩ : E)) * ζK ^ k.val = _
          ring
        have hRHS : ∑ k : Fin (l - 1), (((2 * (l : ℤ) * d k : ℤ) : ℚ)) • pb.basis ⟨k.val, by simp [pb, hf_deg]⟩ = w ^ 2 := by
          rw [hw_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen, Algebra.smul_def, map_intCast]
          push_cast
          change 2 * (l : E) * (d k : E) * ζK ^ k.val = 2 * (l : E) * ((d k : E) * ζK ^ k.val)
          ring
        rw [hLHS, hRHS]
      intro k
      have hrepr := congrArg (fun u : E => pb.basis.repr u ⟨k.val, by simp [pb, hf_deg]⟩) hsum_eq
      have hsum_apply : ∀ (g : Fin (l - 1) → Fin pb.dim →₀ ℚ) (idx : Fin pb.dim),
          (∑ j : Fin (l - 1), g j) idx = ∑ j : Fin (l - 1), g j idx := fun g idx => by
        simpa using map_sum (Finsupp.applyAddHom idx) g Finset.univ
      simp only [map_sum, hsum_apply, map_smul, pb.basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul] at hrepr
      have hsimp1 : ∀ (val : Fin (l - 1) → ℚ),
          (∑ x : Fin (l - 1), val x * if (⟨x.val, by simp [pb, hf_deg]⟩ : Fin pb.dim) = ⟨k.val, by simp [pb, hf_deg]⟩ then 1 else 0) = val k := by
        intro val
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjne
          have hne : (⟨j.val, by simp [pb, hf_deg]⟩ : Fin pb.dim) ≠ ⟨k.val, by simp [pb, hf_deg]⟩ :=
            fun h => hjne (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hsimp1, hsimp1] at hrepr
      exact_mod_cast hrepr
    have hcSq_mod2 : ∀ k : Fin l, (cSq k : ZMod 2) =
        ∑ i : Fin (l - 1), if Nat.mod (2 * i.val) l = k.val then (b i : ZMod 2) else 0 := by
      intro k
      have hsplit_diag : cSq k =
          (∑ i : Fin (l - 1), if Nat.mod (2 * i.val) l = k.val then b i * b i else 0) +
          ∑ i : Fin (l - 1), ∑ j : Fin (l - 1),
            if i ≠ j then (if Nat.mod (i.val + j.val) l = k.val then b i * b j else 0) else 0 := by
        simp only [cSq]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · rw [two_mul]
        · symm
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j
          simp [Finset.mem_erase, Finset.mem_filter, eq_comm]
      have hoff_even : (2 : ℤ) ∣ ∑ i : Fin (l - 1), ∑ j : Fin (l - 1),
          if i ≠ j then (if Nat.mod (i.val + j.val) l = k.val then b i * b j else 0) else 0 := by
        let fpair : Fin (l - 1) → Fin (l - 1) → ℤ := fun i j =>
          if Nat.mod (i.val + j.val) l = k.val then b i * b j else 0
        have hsymm : ∀ i j, fpair i j = fpair j i := fun i j => by
          simp only [fpair, add_comm i.val j.val, mul_comm (b i) (b j)]
        have hlt_gt :
            (∑ i : Fin (l - 1), ∑ j : Fin (l - 1), if i ≠ j then fpair i j else 0) =
            2 * ∑ i : Fin (l - 1), ∑ j : Fin (l - 1), if i < j then fpair i j else 0 := by
          have h1 : ∀ i j : Fin (l - 1),
              (if i ≠ j then fpair i j else 0) =
              (if i < j then fpair i j else 0) + (if j < i then fpair i j else 0) := by
            intro i j
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · simp [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt)]
            · simp
            · simp [ne_of_gt hgt, hgt, not_lt.mpr (le_of_lt hgt)]
          simp_rw [h1, Finset.sum_add_distrib]
          have hswap : (∑ i : Fin (l - 1), ∑ j : Fin (l - 1), if j < i then fpair i j else 0) =
              ∑ i : Fin (l - 1), ∑ j : Fin (l - 1), if i < j then fpair i j else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hsymm]
          rw [hswap, two_mul]
        exact ⟨_, hlt_gt⟩
      rw [hsplit_diag, Int.cast_add]
      have hoff0 : ((∑ i : Fin (l - 1), ∑ j : Fin (l - 1),
          if i ≠ j then (if Nat.mod (i.val + j.val) l = k.val then b i * b j else 0) else 0 : ℤ) : ZMod 2) = 0 := by
        obtain ⟨m, hm⟩ := hoff_even
        rw [hm, Int.cast_mul, Int.cast_ofNat]
        change (2 : ZMod 2) * _ = 0
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_mul]
      rw [hoff0, add_zero, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [Int.cast_mul]
        exact (by decide : ∀ x : ZMod 2, x * x = x) (b i : ZMod 2)
      · simp
    have hc_eq_mod2 : ∀ k : Fin (l - 1), (cSq ⟨k.val, by omega⟩ : ZMod 2) = (cSq ⟨l - 1, by omega⟩ : ZMod 2) := by
      intro k
      have h1 := congrArg (Int.cast : ℤ → ZMod 2) (hcoeff_eq k)
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at h1
      have h20 : (2 : ZMod 2) = 0 := rfl
      rw [h20, zero_mul, zero_mul] at h1
      exact sub_eq_zero.mp h1
    have h2_inj : ∀ i₁ i₂ : Fin l, Nat.mod (2 * i₁.val) l = Nat.mod (2 * i₂.val) l → i₁ = i₂ := by
      intro i₁ i₂ h
      have hcop : Nat.Coprime 2 l := hl_odd.coprime_two_left
      have hmod : Nat.ModEq l (2 * i₁.val) (2 * i₂.val) := h
      have hmod' : Nat.ModEq l i₁.val i₂.val := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      exact Fin.ext (by
        have h1 : Nat.mod i₁.val l = i₁.val := Nat.mod_eq_of_lt i₁.isLt
        have h2 : Nat.mod i₂.val l = i₂.val := Nat.mod_eq_of_lt i₂.isLt
        have hmod_eq : Nat.mod i₁.val l = Nat.mod i₂.val l := hmod'
        omega)
    have hc_last0 : (cSq ⟨l - 1, by omega⟩ : ZMod 2) = 0 := by
      have hl_ge3 : 3 ≤ l := by
        have h2 := hl.two_le
        have hne2 : l ≠ 2 := by intro h; subst h; exact Nat.not_odd_iff_even.mpr even_two hl_odd
        omega
      have hk_spec : (cSq ⟨l - 2, by omega⟩ : ZMod 2) = 0 := by
        rw [hcSq_mod2]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hmod
        · exfalso
          have h1 : Nat.mod (2 * (l - 1)) l = l - 2 := by
            have heq : 2 * (l - 1) = l * 1 + (l - 2) := by omega
            have hmod' : Nat.mod (l * 1 + (l - 2)) l = Nat.mod (l - 2) l := Nat.mul_add_mod l 1 (l - 2)
            rw [heq, hmod']
            exact Nat.mod_eq_of_lt (by omega)
          have heq_fin := h2_inj ⟨i.val, by omega⟩ ⟨l - 1, by omega⟩ (hmod.trans h1.symm)
          have hv : i.val = l - 1 := congrArg Fin.val heq_fin
          omega
        · rfl
      rw [← hc_eq_mod2 ⟨l - 2, by omega⟩, hk_spec]
    intro i
    have hk_val : Nat.mod (2 * i.val) l < l := Nat.mod_lt _ hl.pos
    have hbi_eq : (cSq ⟨Nat.mod (2 * i.val) l, hk_val⟩ : ZMod 2) = (b i : ZMod 2) := by
      rw [hcSq_mod2]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hjne
        split_ifs with hmod
        · exfalso
          have heq := h2_inj ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hmod
          have hv : j.val = i.val := by simpa using congrArg Fin.val heq
          exact hjne (Fin.ext hv)
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hbi0 : (b i : ZMod 2) = 0 := by
      rw [← hbi_eq]
      by_cases hlast : Nat.mod (2 * i.val) l = l - 1
      · have hfin : (⟨Nat.mod (2 * i.val) l, hk_val⟩ : Fin l) = ⟨l - 1, by omega⟩ := Fin.ext hlast
        rw [hfin, hc_last0]
      · have hlt : Nat.mod (2 * i.val) l < l - 1 := by omega
        have hfin : (⟨Nat.mod (2 * i.val) l, hk_val⟩ : Fin l) =
            ⟨(⟨Nat.mod (2 * i.val) l, hlt⟩ : Fin (l - 1)).val, by omega⟩ := rfl
        rw [hfin, hc_eq_mod2 ⟨Nat.mod (2 * i.val) l, hlt⟩, hc_last0]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (b i) 2).mp hbi0
  choose b' hb' using h2dvd_b
  have h2dvd_lz : (2 : 𝓞 E) ∣ (l : 𝓞 E) * z := by
    refine ⟨∑ i : Fin (l - 1), (b' i : 𝓞 E) * ζO ^ i.val, ?_⟩
    apply Subtype.ext
    change (((l : 𝓞 E) * z : 𝓞 E) : E) = ((2 * ∑ i : Fin (l - 1), (b' i : 𝓞 E) * ζO ^ i.val : 𝓞 E) : E)
    have hcoe : (((l : 𝓞 E) * z : 𝓞 E) : E) = ((l : ℤ) : E) * (z : E) := by
      change algebraMap (𝓞 E) E ((l : 𝓞 E) * z) = _
      rw [map_mul, map_natCast, Int.cast_natCast]
    rw [hcoe, hb]
    have hcoe2 : ((2 * ∑ i : Fin (l - 1), (b' i : 𝓞 E) * ζO ^ i.val : 𝓞 E) : E) =
        2 * ∑ i : Fin (l - 1), (b' i : E) * ζK ^ i.val := by
      change algebraMap (𝓞 E) E (2 * ∑ i : Fin (l - 1), (b' i : 𝓞 E) * ζO ^ i.val) = _
      rw [map_mul, map_ofNat, map_sum]
      congr 1
    rw [hcoe2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb' i, Int.cast_mul, Int.cast_ofNat]
    ring
  exact odd_dvd_of_two_dvd_mul hl_odd h2dvd_lz

private lemma trace_adjoin_root_X_pow_sub_C {E : Type*} [Field E] [NumberField E]
    (l : ℕ) (hl : Nat.Prime l) (c : ℤ) (hc0 : c ≠ 0)
    [Fact (Irreducible (X ^ l - C (c : E) : E[X]))] :
    let F := AdjoinRoot (X ^ l - C (c : E) : E[X])
    let α : F := AdjoinRoot.root (X ^ l - C (c : E) : E[X])
    ∀ x : 𝓞 F, ∃ b : Fin l → 𝓞 E,
      ((l : ℤ) * c : F) * (x : F) = ∑ i : Fin l, (algebraMap E F (b i : E)) * α ^ i.val := by
  classical
  intro F α x
  have hf_monic : (X ^ l - C (c : E) : E[X]).Monic := monic_X_pow_sub_C (c : E) hl.ne_zero
  have hf_deg : (X ^ l - C (c : E) : E[X]).natDegree = l := natDegree_X_pow_sub_C (c : E)
  let pb := AdjoinRoot.powerBasis hf_monic.ne_zero
  have hdim : pb.dim = l := by rw [AdjoinRoot.powerBasis_dim, hf_deg]
  haveI : FiniteDimensional E F := Module.Finite.of_basis pb.basis
  have hαl : α ^ l = (c : F) := by
    have hr := AdjoinRoot.eval₂_root (X ^ l - C (c : E) : E[X])
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hr
    simpa [α] using hr
  have hα_int : IsIntegral ℤ α :=
    ⟨X ^ l - C c, monic_X_pow_sub_C c hl.ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simpa using sub_eq_zero.mpr hαl⟩
  have htrace_pow : ∀ k : ℕ, k < l → Algebra.trace E F (α ^ k) = if k = 0 then (l : E) else 0 := by
    intro k hk
    rw [Algebra.trace_eq_matrix_trace pb.basis]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, ↓reduceIte]
      have hmat : Algebra.leftMulMatrix pb.basis (1 : F) = 1 := by
        ext i j
        rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, pb.basis.repr_self, Finsupp.single_apply,
          Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hmat, Matrix.trace_one, Fintype.card_fin, hdim]
    · simp only [hk0, ↓reduceIte]
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, pb.basis_eq_pow,
        AdjoinRoot.powerBasis_gen, ← pow_add]
      by_cases hlt : k + i.val < l
      · have hmem : α ^ (k + i.val) = pb.basis ⟨k + i.val, by omega⟩ := by
          rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
        rw [hmem, pb.basis.repr_self, Finsupp.single_apply]
        have hne : (⟨k + i.val, by omega⟩ : Fin pb.dim) ≠ i := fun h => by
          have hv : k + i.val = i.val := congrArg Fin.val h; omega
        simp [hne]
      · have hge : l ≤ k + i.val := by omega
        have hrem : k + i.val - l < l := by omega
        have hred : α ^ (k + i.val) = (c : E) • pb.basis ⟨k + i.val - l, by omega⟩ := by
          have hadd : k + i.val = l + (k + i.val - l) := by omega
          conv_lhs => rw [hadd, pow_add, hαl]
          rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen, Algebra.smul_def]
          simp [map_intCast]
          left; rfl
        rw [hred, map_smul, pb.basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
        have hne : (⟨k + i.val - l, by omega⟩ : Fin pb.dim) ≠ i := fun h => by
          have hv : k + i.val - l = i.val := congrArg Fin.val h; omega
        simp [hne]
  let a : Fin l → E := fun i => pb.basis.repr (x : F) ⟨i.val, by omega⟩
  have hx_eq : (x : F) = ∑ i : Fin l, (algebraMap E F (a i)) * α ^ i.val := by
    have hr := (pb.basis.sum_repr (x : F)).symm
    rw [hr]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      rw [pb.basis_eq_pow, Algebra.smul_def]
      rfl
  have ha_int : ∀ j : Fin l, IsIntegral ℤ ((l : E) * (c : E) * a j) := by
    intro j
    by_cases hj0 : j.val = 0
    · have htr : Algebra.trace E F (x : F) = (l : E) * a j := by
        rw [hx_eq, map_sum]
        rw [Finset.sum_eq_single j]
        · have h1 : algebraMap E F (a j) * α ^ j.val = a j • α ^ 0 := by
            rw [hj0, Algebra.smul_def]
          rw [h1, map_smul, htrace_pow 0 hl.pos]
          simp [smul_eq_mul, mul_comm]
        · intro i _ hine
          have hi0 : i.val ≠ 0 := fun h => hine (Fin.ext (by omega))
          have h1 : algebraMap E F (a i) * α ^ i.val = a i • α ^ i.val := by rw [Algebra.smul_def]
          rw [h1, map_smul, htrace_pow i.val i.isLt]
          simp [hi0]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      have hint_tr : IsIntegral ℤ (Algebra.trace E F (x : F)) :=
        Algebra.isIntegral_trace (R := ℤ) x.2
      rw [htr] at hint_tr
      have hmul : (l : E) * (c : E) * a j = (c : E) * ((l : E) * a j) := by ring
      rw [hmul]
      exact IsIntegral.mul (isIntegral_intCast c) hint_tr
    · have htr : Algebra.trace E F ((x : F) * α ^ (l - j.val)) = (l : E) * (c : E) * a j := by
        rw [hx_eq, Finset.sum_mul, map_sum]
        rw [Finset.sum_eq_single j]
        · have h1 : algebraMap E F (a j) * α ^ j.val * α ^ (l - j.val) = (a j * (c : E)) • α ^ 0 := by
            rw [mul_assoc, ← pow_add, show j.val + (l - j.val) = l by omega, hαl, pow_zero,
              Algebra.smul_def, map_mul]
            simp
          rw [h1, map_smul, htrace_pow 0 hl.pos]
          simp [smul_eq_mul]
          ring
        · intro i _ hine
          have h1 : algebraMap E F (a i) * α ^ i.val * α ^ (l - j.val) =
              a i • (α ^ (i.val + (l - j.val))) := by
            rw [mul_assoc, ← pow_add, Algebra.smul_def]
          rw [h1, map_smul]
          by_cases hlt : i.val + (l - j.val) < l
          · have hne0 : i.val + (l - j.val) ≠ 0 := by omega
            rw [htrace_pow _ hlt, if_neg hne0, smul_zero]
          · have hge : l ≤ i.val + (l - j.val) := by omega
            have hrem_pos : 0 < i.val + (l - j.val) - l := by
              have hne_val : i.val ≠ j.val := fun h => hine (Fin.ext h)
              omega
            have hrem_lt : i.val + (l - j.val) - l < l := by omega
            have hred : α ^ (i.val + (l - j.val)) = (c : E) • α ^ (i.val + (l - j.val) - l) := by
              have hadd : i.val + (l - j.val) = l + (i.val + (l - j.val) - l) := by omega
              rw [hadd, pow_add, hαl, Algebra.smul_def]
              simp
            rw [hred, map_smul, htrace_pow _ hrem_lt, if_neg (Nat.ne_of_gt hrem_pos),
              smul_zero, smul_zero]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      have hint_tr : IsIntegral ℤ (Algebra.trace E F ((x : F) * α ^ (l - j.val))) :=
        Algebra.isIntegral_trace (R := ℤ) (IsIntegral.mul x.2 (IsIntegral.pow hα_int _))
      rwa [htr] at hint_tr
  refine ⟨fun i => ⟨(l : E) * (c : E) * a i, ha_int i⟩, ?_⟩
  rw [hx_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((l : ℤ) * c : ℤ) : F) * ((algebraMap E F (a i)) * α ^ i.val) =
    (algebraMap E F ((l : E) * (c : E) * a i)) * α ^ i.val
  simp only [map_mul, map_natCast, map_intCast]
  push_cast
  ring

private lemma two_unramified_adjoin_root {E : Type*} [Field E] [NumberField E]
    (l : ℕ) (hl : Nat.Prime l) (hl_odd : Odd l)
    (q : ℕ) (hq_odd : Odd q)
    [Fact (Irreducible (X ^ l - C ((q : ℤ) : E) : E[X]))]
    (hE2 : ∀ z : 𝓞 E, (2 : 𝓞 E) ∣ z ^ 2 → (2 : 𝓞 E) ∣ z) :
    let F := AdjoinRoot (X ^ l - C ((q : ℤ) : E) : E[X])
    ∀ z : 𝓞 F, (2 : 𝓞 F) ∣ z ^ 2 → (2 : 𝓞 F) ∣ z := by
  classical
  intro F z hz2
  have hf_monic : (X ^ l - C ((q : ℤ) : E) : E[X]).Monic := monic_X_pow_sub_C _ hl.ne_zero
  have hf_deg : (X ^ l - C ((q : ℤ) : E) : E[X]).natDegree = l := natDegree_X_pow_sub_C _
  let pb := AdjoinRoot.powerBasis hf_monic.ne_zero
  have hdim : pb.dim = l := by rw [AdjoinRoot.powerBasis_dim, hf_deg]
  haveI : FiniteDimensional E F := Module.Finite.of_basis pb.basis
  haveI : FiniteDimensional ℚ F := Module.Finite.trans E F
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  haveI : NumberField F := ⟨⟩
  let α : F := AdjoinRoot.root (X ^ l - C ((q : ℤ) : E) : E[X])
  have hαl : α ^ l = (q : F) := by
    have hr := AdjoinRoot.eval₂_root (X ^ l - C ((q : ℤ) : E) : E[X])
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hr
    simpa [α] using hr
  have hα_int : IsIntegral ℤ α :=
    ⟨X ^ l - C (q : ℤ), monic_X_pow_sub_C (q : ℤ) hl.ne_zero, by simp [hαl]⟩
  let αO : 𝓞 F := ⟨α, hα_int⟩
  have hq0 : (q : ℤ) ≠ 0 := by
    intro h0
    have hq0' : q = 0 := by exact_mod_cast h0
    subst hq0'
    exact Nat.not_odd_iff_even.mpr ⟨0, rfl⟩ hq_odd
  obtain ⟨y, hy⟩ := hz2
  obtain ⟨b, hb⟩ := trace_adjoin_root_X_pow_sub_C l hl (q : ℤ) hq0 z
  obtain ⟨d, hd⟩ := trace_adjoin_root_X_pow_sub_C l hl (q : ℤ) hq0 y
  have h2dvd_b : ∀ i : Fin l, (2 : 𝓞 E) ∣ b i := by
    let w : F := ∑ i : Fin l, (algebraMap E F (b i : E)) * α ^ i.val
    have hw_sq : w ^ 2 = 2 * (((l * q : ℕ) : E) : F) * ∑ i : Fin l, (algebraMap E F (d i : E)) * α ^ i.val := by
      have h1 : w = (((l : ℤ) * (q : ℤ) : ℤ) : F) * (z : F) := hb.symm
      have h2 : (z : F) ^ 2 = 2 * (y : F) := by
        have := congrArg (algebraMap (𝓞 F) F) hy
        simpa only [map_pow, map_mul, map_ofNat] using this
      calc
        w ^ 2 = (((l : ℤ) * (q : ℤ) : ℤ) : F) ^ 2 * (z : F) ^ 2 := by rw [h1, mul_pow]
        _ = 2 * (((l * q : ℕ) : E) : F) * ((((l : ℤ) * (q : ℤ) : ℤ) : F) * (y : F)) := by
              rw [h2]
              have hmap : (((l * q : ℕ) : E) : F) = (l : F) * (q : F) := by
                change algebraMap E F ((l * q : ℕ) : E) = _
                rw [map_natCast, Nat.cast_mul]
              rw [hmap]
              push_cast
              ring
        _ = 2 * (((l * q : ℕ) : E) : F) * ∑ i : Fin l, (algebraMap E F (d i : E)) * α ^ i.val := by
              rw [hd]
    let cSq : Fin l → 𝓞 E := fun k =>
      ∑ i : Fin l, ∑ j : Fin l,
        if i.val + j.val = k.val then b i * b j
        else if i.val + j.val = k.val + l then (q : 𝓞 E) * (b i * b j)
        else 0
    have hw_sq_expand : w ^ 2 = ∑ k : Fin l, (algebraMap E F (cSq k : E)) * α ^ k.val := by
      rw [sq, show w = ∑ i : Fin l, (algebraMap E F (b i : E)) * α ^ i.val from rfl, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hterm : ∀ i j : Fin l,
          (algebraMap E F (b i : E) * α ^ i.val) * (algebraMap E F (b j : E) * α ^ j.val) =
          ∑ k : Fin l,
            (if i.val + j.val = k.val then algebraMap E F ((b i * b j : 𝓞 E) : E) * α ^ k.val
             else if i.val + j.val = k.val + l then algebraMap E F (((q : 𝓞 E) * (b i * b j) : 𝓞 E) : E) * α ^ k.val
             else 0) := by
        intro i j
        by_cases hlt : i.val + j.val < l
        · rw [Finset.sum_eq_single (⟨i.val + j.val, hlt⟩ : Fin l)]
          · simp only [↓reduceIte, MulMemClass.coe_mul, map_mul]
            rw [pow_add]; ring
          · intro k _ hkne
            have h1 : i.val + j.val ≠ k.val := fun h => hkne (Fin.ext h.symm)
            have h2 : i.val + j.val ≠ k.val + l := by omega
            simp [h1, h2]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hge : l ≤ i.val + j.val := by omega
          have hrem : i.val + j.val - l < l := by omega
          rw [Finset.sum_eq_single (⟨i.val + j.val - l, hrem⟩ : Fin l)]
          · have h1 : i.val + j.val ≠ i.val + j.val - l := by omega
            have h2 : i.val + j.val = i.val + j.val - l + l := by omega
            rw [if_neg h1, if_pos h2]
            simp only [MulMemClass.coe_mul, map_mul]
            have hpow : α ^ (i.val + j.val) = (q : F) * α ^ (i.val + j.val - l) := by
              conv_lhs => rw [h2, add_comm, pow_add, hαl]
            calc
              algebraMap E F (b i : E) * α ^ i.val * (algebraMap E F (b j : E) * α ^ j.val)
                  = algebraMap E F (b i : E) * algebraMap E F (b j : E) * α ^ (i.val + j.val) := by
                    rw [pow_add]; ring
              _ = algebraMap E F (b i : E) * algebraMap E F (b j : E) * ((q : F) * α ^ (i.val + j.val - l)) := by
                    rw [hpow]
              _ = algebraMap E F ((q : 𝓞 E) : E) * (algebraMap E F (b i : E) * algebraMap E F (b j : E)) *
                    α ^ (i.val + j.val - l) := by simp; ring
          · intro k _ hkne
            have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
            have hne_val : k.val ≠ i.val + j.val - l := fun h => hkne (Fin.ext h)
            have h1 : i.val + j.val ≠ k.val := by omega
            have h2 : i.val + j.val ≠ k.val + l := by omega
            simp [h1, h2]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      simp_rw [hterm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cSq]
      have hcoe_sum : ∀ (s : Finset (Fin l)) (g : Fin l → 𝓞 E),
          ((∑ x ∈ s, g x : 𝓞 E) : E) = ∑ x ∈ s, (g x : E) := fun s g => by
        simpa using map_sum (algebraMap (𝓞 E) E) g s
      rw [hcoe_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoe_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have hcoeff_eq : ∀ k : Fin l, cSq k = 2 * ((l * q : ℕ) : 𝓞 E) * d k := by
      have hsum_eq :
          ∑ k : Fin l, (cSq k : E) • pb.basis ⟨k.val, by omega⟩ =
          ∑ k : Fin l, ((2 * ((l * q : ℕ) : 𝓞 E) * d k : 𝓞 E) : E) • pb.basis ⟨k.val, by omega⟩ := by
        have hLHS : ∑ k : Fin l, (cSq k : E) • pb.basis ⟨k.val, by omega⟩ = w ^ 2 := by
          rw [hw_sq_expand]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen, Algebra.smul_def]
        have hRHS : ∑ k : Fin l, ((2 * ((l * q : ℕ) : 𝓞 E) * d k : 𝓞 E) : E) • pb.basis ⟨k.val, by omega⟩ = w ^ 2 := by
          rw [hw_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen, Algebra.smul_def]
          have hmul : ((2 * ((l * q : ℕ) : 𝓞 E) * d k : 𝓞 E) : E) =
              2 * ((l * q : ℕ) : E) * (d k : E) := by
            change algebraMap (𝓞 E) E (2 * ((l * q : ℕ) : 𝓞 E) * d k) = _
            rw [map_mul, map_mul, map_ofNat, map_natCast]
          rw [hmul, map_mul, map_mul, map_ofNat]
          change 2 * (algebraMap E F ((l * q : ℕ) : E)) * (algebraMap E F (d k : E)) * α ^ k.val =
            2 * (algebraMap E F ((l * q : ℕ) : E)) * ((algebraMap E F (d k : E)) * α ^ k.val)
          ring
        rw [hLHS, hRHS]
      intro k
      have hrepr := congrArg (fun u : F => pb.basis.repr u ⟨k.val, by omega⟩) hsum_eq
      have hsum_apply : ∀ (g : Fin l → Fin pb.dim →₀ E) (idx : Fin pb.dim),
          (∑ j : Fin l, g j) idx = ∑ j : Fin l, g j idx := fun g idx => by
        simpa using map_sum (Finsupp.applyAddHom idx) g Finset.univ
      simp only [map_sum, hsum_apply, map_smul, pb.basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul] at hrepr
      have hsimp1 : ∀ (val : Fin l → E),
          (∑ x : Fin l, val x * if (⟨x.val, by omega⟩ : Fin pb.dim) = ⟨k.val, by omega⟩ then 1 else 0) = val k := by
        intro val
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjne
          have hne : (⟨j.val, by omega⟩ : Fin pb.dim) ≠ ⟨k.val, by omega⟩ :=
            fun h => hjne (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hsimp1, hsimp1] at hrepr
      exact Subtype.ext hrepr
    have h2_diag : ∀ k : Fin l,
        (2 : 𝓞 E) ∣ ∑ i : Fin l,
          (if 2 * i.val = k.val then b i ^ 2
           else if 2 * i.val = k.val + l then (q : 𝓞 E) * b i ^ 2
           else 0) := by
      intro k
      let fpair : Fin l → Fin l → 𝓞 E := fun i j =>
        if i.val + j.val = k.val then b i * b j
        else if i.val + j.val = k.val + l then (q : 𝓞 E) * (b i * b j)
        else 0
      have hsymm : ∀ i j, fpair i j = fpair j i := fun i j => by
        simp only [fpair, add_comm i.val j.val, mul_comm (b i) (b j)]
      have hsplit : cSq k =
          (∑ i : Fin l, fpair i i) +
          ∑ i : Fin l, ∑ j : Fin l, if i ≠ j then fpair i j else 0 := by
        simp only [cSq, fpair]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp [Finset.mem_erase, Finset.mem_filter, eq_comm]
      have hoff_dvd : (2 : 𝓞 E) ∣ ∑ i : Fin l, ∑ j : Fin l, if i ≠ j then fpair i j else 0 := by
        refine ⟨∑ i : Fin l, ∑ j : Fin l, if i < j then fpair i j else 0, ?_⟩
        have h1 : ∀ i j : Fin l,
            (if i ≠ j then fpair i j else 0) =
            (if i < j then fpair i j else 0) + (if j < i then fpair i j else 0) := by
          intro i j
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simp [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt)]
          · simp
          · simp [ne_of_gt hgt, hgt, not_lt.mpr (le_of_lt hgt)]
        simp_rw [h1, Finset.sum_add_distrib]
        have hswap : (∑ i : Fin l, ∑ j : Fin l, if j < i then fpair i j else 0) =
            ∑ i : Fin l, ∑ j : Fin l, if i < j then fpair i j else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsymm]
        rw [hswap, two_mul]
      have hcSq_dvd : (2 : 𝓞 E) ∣ cSq k := ⟨((l * q : ℕ) : 𝓞 E) * d k, by rw [hcoeff_eq k]; ring⟩
      have hdiag_dvd : (2 : 𝓞 E) ∣ ∑ i : Fin l, fpair i i := by
        obtain ⟨u, hu⟩ := hcSq_dvd
        obtain ⟨v, hv⟩ := hoff_dvd
        refine ⟨u - v, ?_⟩
        rw [hsplit] at hu
        linear_combination hu - hv
      have hdiag_eq : (∑ i : Fin l, fpair i i) =
          ∑ i : Fin l, (if 2 * i.val = k.val then b i ^ 2
           else if 2 * i.val = k.val + l then (q : 𝓞 E) * b i ^ 2
           else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [fpair, two_mul, sq]
      rwa [← hdiag_eq]
    intro i
    by_cases hlt : 2 * i.val < l
    · have h2 := h2_diag ⟨2 * i.val, hlt⟩
      rw [Finset.sum_eq_single i] at h2
      · simp only [↓reduceIte] at h2
        exact hE2 (b i) h2
      · intro j _ hjne
        have h1 : 2 * j.val ≠ 2 * i.val := fun h => hjne (Fin.ext (by omega))
        have h2' : 2 * j.val ≠ 2 * i.val + l := by
          intro h
          have hl_even : Even l := ⟨j.val - i.val, by omega⟩
          exact Nat.not_odd_iff_even.mpr hl_even hl_odd
        simp [h1, h2']
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · have hge : l ≤ 2 * i.val := by omega
      have hrem : 2 * i.val - l < l := by omega
      have h2 := h2_diag ⟨2 * i.val - l, hrem⟩
      rw [Finset.sum_eq_single i] at h2
      · have h1 : 2 * i.val ≠ 2 * i.val - l := by omega
        have h2' : 2 * i.val = 2 * i.val - l + l := by omega
        rw [if_neg h1, if_pos h2'] at h2
        exact hE2 (b i) (odd_dvd_of_two_dvd_mul hq_odd h2)
      · intro j _ hjne
        have h1 : 2 * j.val ≠ 2 * i.val - l := by
          intro h
          have hl_even : Even l := ⟨i.val - j.val, by omega⟩
          exact Nat.not_odd_iff_even.mpr hl_even hl_odd
        have h2' : 2 * j.val ≠ 2 * i.val - l + l := fun h => hjne (Fin.ext (by omega))
        simp [h1, h2']
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
  choose b' hb' using h2dvd_b
  have h2dvd_lqz : (2 : 𝓞 F) ∣ ((l * q : ℕ) : 𝓞 F) * z := by
    refine ⟨∑ i : Fin l, (algebraMap (𝓞 E) (𝓞 F) (b' i)) * αO ^ i.val, ?_⟩
    apply Subtype.ext
    change ((((l * q : ℕ) : 𝓞 F) * z : 𝓞 F) : F) =
      ((2 * ∑ i : Fin l, (algebraMap (𝓞 E) (𝓞 F) (b' i)) * αO ^ i.val : 𝓞 F) : F)
    have hcoe : ((((l * q : ℕ) : 𝓞 F) * z : 𝓞 F) : F) = (((l : ℤ) * (q : ℤ) : ℤ) : F) * (z : F) := by
      change algebraMap (𝓞 F) F (((l * q : ℕ) : 𝓞 F) * z) = _
      rw [map_mul, map_natCast]
      push_cast
      rfl
    rw [hcoe, hb]
    have hcoe2 : ((2 * ∑ i : Fin l, (algebraMap (𝓞 E) (𝓞 F) (b' i)) * αO ^ i.val : 𝓞 F) : F) =
        2 * ∑ i : Fin l, (algebraMap E F (b' i : E)) * α ^ i.val := by
      change algebraMap (𝓞 F) F (2 * ∑ i : Fin l, (algebraMap (𝓞 E) (𝓞 F) (b' i)) * αO ^ i.val) = _
      rw [map_mul, map_ofNat, map_sum]
      congr 1
    rw [hcoe2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : (b i : E) = 2 * (b' i : E) := by
      have := congrArg (algebraMap (𝓞 E) E) (hb' i)
      simpa only [map_mul, map_ofNat] using this
    rw [hbi, map_mul, map_ofNat]
    ring
  exact odd_dvd_of_two_dvd_mul (hl_odd.mul hq_odd) h2dvd_lqz

private lemma exists_base_field_for_finset (l : ℕ) (hl : Nat.Prime l) (hl_odd : Odd l)
    (F : Finset ℕ) (hF : ∀ q ∈ F, Nat.Prime q ∧ Odd q) :
    ∃ (K₁ : Type) (_ : Field K₁) (_ : NumberField K₁) (ζ : 𝓞 K₁),
      ζ ^ l = 1 ∧ ζ ≠ 1 ∧
      (∀ z : 𝓞 K₁, (2 : 𝓞 K₁) ∣ z ^ 2 → (2 : 𝓞 K₁) ∣ z) ∧
      (∀ q ∈ F, ∃ r : 𝓞 K₁, r ^ l = (q : 𝓞 K₁)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨E, hF_E, hNF_E, ζ, hζl, hζ1, h2⟩ := two_unramified_cyclotomic l hl hl_odd
    exact ⟨E, hF_E, hNF_E, ζ, hζl, hζ1, h2, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert q S hqS ih =>
    obtain ⟨E, hFE, hNFE, ζ, hζl, hζ1, hE2, hS⟩ :=
      ih (fun q' hq' => hF q' (Finset.mem_insert_of_mem hq'))
    letI : Field E := hFE
    haveI : NumberField E := hNFE
    have hq_odd : Odd q := (hF q (Finset.mem_insert_self q S)).2
    by_cases hpow : ∃ x : E, x ^ l = (q : E)
    · obtain ⟨x, hx⟩ := hpow
      have hx_int : IsIntegral ℤ x :=
        ⟨X ^ l - C (q : ℤ), monic_X_pow_sub_C (q : ℤ) hl.ne_zero, by simp [hx]⟩
      refine ⟨E, hFE, hNFE, ζ, hζl, hζ1, hE2, fun q' hq' => ?_⟩
      rcases Finset.mem_insert.mp hq' with rfl | hq'S
      · refine ⟨⟨x, hx_int⟩, Subtype.ext ?_⟩
        have h1 : (((⟨x, hx_int⟩ : 𝓞 E) ^ l : 𝓞 E) : E) = x ^ l :=
          map_pow (algebraMap (𝓞 E) E) ⟨x, hx_int⟩ l
        have h2 : ((q' : 𝓞 E) : E) = (q' : E) := map_natCast (algebraMap (𝓞 E) E) q'
        exact h1.trans (hx.trans h2.symm)
      · exact hS q' hq'S
    · have hirr : Irreducible (X ^ l - C ((q : ℤ) : E) : E[X]) := by
        refine kummer_irreducible l hl hl_odd (ζ : E) (by exact_mod_cast hζl)
          (fun h => hζ1 (Subtype.ext h)) ((q : ℤ) : E) ?_
        simpa using hpow
      let F' := AdjoinRoot (X ^ l - C ((q : ℤ) : E) : E[X])
      haveI : Fact (Irreducible (X ^ l - C ((q : ℤ) : E) : E[X])) := ⟨hirr⟩
      haveI : FiniteDimensional E F' :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis (monic_X_pow_sub_C _ hl.ne_zero).ne_zero).basis
      haveI : FiniteDimensional ℚ F' := Module.Finite.trans E F'
      haveI : CharZero F' := charZero_of_injective_algebraMap (algebraMap E F').injective
      haveI : NumberField F' := ⟨⟩
      have hF'2 : ∀ z : 𝓞 F', (2 : 𝓞 F') ∣ z ^ 2 → (2 : 𝓞 F') ∣ z :=
        two_unramified_adjoin_root l hl hl_odd q hq_odd hE2
      let embO : 𝓞 E →+* 𝓞 F' := algebraMap (𝓞 E) (𝓞 F')
      have hemb_inj : Function.Injective embO := by
        intro a b hab
        apply Subtype.ext
        have h1 : algebraMap E F' (a : E) = algebraMap E F' (b : E) := congrArg Subtype.val hab
        exact (algebraMap E F').injective h1
      let α : F' := AdjoinRoot.root (X ^ l - C ((q : ℤ) : E) : E[X])
      have hαl : α ^ l = (q : F') := by
        have hr := AdjoinRoot.eval₂_root (X ^ l - C ((q : ℤ) : E) : E[X])
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hr
        simpa [α, map_intCast, map_natCast] using hr
      have hα_int : IsIntegral ℤ α :=
        ⟨X ^ l - C (q : ℤ), monic_X_pow_sub_C (q : ℤ) hl.ne_zero, by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
          simpa using sub_eq_zero.mpr hαl⟩
      refine ⟨F', inferInstance, inferInstance, embO ζ, by rw [← map_pow, hζl, map_one],
        fun h => hζ1 (hemb_inj (by rwa [map_one])), hF'2, fun q' hq' => ?_⟩
      rcases Finset.mem_insert.mp hq' with rfl | hq'S
      · refine ⟨⟨α, hα_int⟩, Subtype.ext ?_⟩
        have h1 : (((⟨α, hα_int⟩ : 𝓞 F') ^ l : 𝓞 F') : F') = α ^ l :=
          map_pow (algebraMap (𝓞 F') F') ⟨α, hα_int⟩ l
        have h2 : ((q' : 𝓞 F') : F') = (q' : F') := map_natCast (algebraMap (𝓞 F') F') q'
        exact h1.trans (hαl.trans h2.symm)
      · obtain ⟨r, hr⟩ := hS q' hq'S
        exact ⟨embO r, by rw [← map_pow, hr, map_natCast]⟩

private lemma two_not_lth_power {K₁ : Type*} [Field K₁] [NumberField K₁]
    (l : ℕ) (hl : Nat.Prime l)
    (h2red : ∀ z : 𝓞 K₁, (2 : 𝓞 K₁) ∣ z ^ 2 → (2 : 𝓞 K₁) ∣ z) :
    ¬ ∃ x : K₁, x ^ l = 2 := by
  rintro ⟨x, hx⟩
  have hx_int : IsIntegral ℤ x :=
    ⟨X ^ l - C 2, monic_X_pow_sub_C 2 hl.ne_zero, by simp [hx]⟩
  let xO : 𝓞 K₁ := ⟨x, hx_int⟩
  have hxOl : xO ^ l = 2 := by
    have h1 : ((xO ^ l : 𝓞 K₁) : K₁) = x ^ l := map_pow (algebraMap (𝓞 K₁) K₁) xO l
    have h2 : ((2 : 𝓞 K₁) : K₁) = 2 := map_ofNat (algebraMap (𝓞 K₁) K₁) 2
    exact Subtype.ext (h1.trans (hx.trans h2.symm))
  have h2dvd_pow : ∀ k : ℕ, (2 : 𝓞 K₁) ∣ xO ^ (2 ^ k) → (2 : 𝓞 K₁) ∣ xO := by
    intro k
    induction k with
    | zero => simpa
    | succ k ih =>
      intro h
      rw [pow_succ, pow_mul] at h
      exact ih (h2red _ h)
  have h2dvd_x : (2 : 𝓞 K₁) ∣ xO := by
    refine h2dvd_pow l ?_
    have hle : l ≤ 2 ^ l := le_of_lt Nat.lt_two_pow_self
    have hdvd : xO ^ l ∣ xO ^ (2 ^ l) := pow_dvd_pow xO hle
    rw [hxOl] at hdvd
    exact hdvd
  obtain ⟨y, hy⟩ := h2dvd_x
  have h1 : (2 : 𝓞 K₁) = 2 * (2 ^ (l - 1) * y ^ l) := by
    have hl1 : 1 ≤ l := hl.one_le
    calc
      (2 : 𝓞 K₁) = xO ^ l := hxOl.symm
      _ = (2 * y) ^ l := by rw [hy]
      _ = 2 ^ l * y ^ l := mul_pow 2 y l
      _ = 2 * (2 ^ (l - 1) * y ^ l) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hl1]
  have hunit : (1 : 𝓞 K₁) = 2 ^ (l - 1) * y ^ l := by
    apply mul_left_cancel₀ (show (2 : 𝓞 K₁) ≠ 0 by exact_mod_cast (by norm_num : (2 : ℤ) ≠ 0))
    simpa [mul_one] using h1
  have h2dvd1 : (2 : 𝓞 K₁) ∣ 1 := by
    have hl2 : 1 ≤ l - 1 := by have := hl.two_le; omega
    refine ⟨2 ^ (l - 2) * y ^ l, ?_⟩
    rw [hunit, ← mul_assoc, ← pow_succ', show l - 2 + 1 = l - 1 by omega]
  have hnorm_dvd : Algebra.norm ℤ (2 : 𝓞 K₁) ∣ Algebra.norm ℤ (1 : 𝓞 K₁) :=
    map_dvd (Algebra.norm ℤ) h2dvd1
  rw [map_one] at hnorm_dvd
  have hnorm2 : Algebra.norm ℤ (2 : 𝓞 K₁) = (2 : ℤ) ^ Module.finrank ℚ K₁ := by
    have h2eq : (2 : 𝓞 K₁) = algebraMap ℤ (𝓞 K₁) 2 := by simp
    rw [h2eq, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K₁]
  rw [hnorm2] at hnorm_dvd
  have hDpos : 0 < Module.finrank ℚ K₁ := Module.finrank_pos
  have h2dvd_int : (2 : ℤ) ∣ 1 := dvd_trans (dvd_pow_self 2 (Nat.ne_of_gt hDpos)) hnorm_dvd
  omega

theorem exists_prime_power_nonresidue_and_residues
    (l : ℕ) (hl : Nat.Prime l) (hl_odd : Odd l)
    (F : Finset ℕ) (hF : ∀ q ∈ F, Nat.Prime q ∧ Odd q)
    (M : ℕ) :
    ∃ p : ℕ, M < p ∧ Nat.Prime p ∧ Nat.mod p l = 1 ∧
      (¬ ∃ x : ZMod p, x ^ l = 2) ∧
      (∀ q ∈ F, ∃ x : ZMod p, x ^ l = q) := by
  classical
  by_contra hnone
  push_neg at hnone
  obtain ⟨K₁, hFK₁, hNFK₁, ζ, hζl, hζ1, hK₁2, hFq⟩ :=
    exists_base_field_for_finset l hl hl_odd F hF
  letI : Field K₁ := hFK₁
  haveI : NumberField K₁ := hNFK₁
  have h2not : ¬ ∃ x : K₁, x ^ l = 2 := two_not_lth_power l hl hK₁2
  have hirr2 : Irreducible (X ^ l - C ((2 : ℤ) : K₁) : K₁[X]) := by
    refine kummer_irreducible l hl hl_odd (ζ : K₁) (by exact_mod_cast hζl)
      (fun h => hζ1 (Subtype.ext h)) ((2 : ℤ) : K₁) ?_
    simpa using h2not
  let K₂ := AdjoinRoot (X ^ l - C ((2 : ℤ) : K₁) : K₁[X])
  haveI : Fact (Irreducible (X ^ l - C ((2 : ℤ) : K₁) : K₁[X])) := ⟨hirr2⟩
  let pb₂ := AdjoinRoot.powerBasis (monic_X_pow_sub_C ((2 : ℤ) : K₁) hl.ne_zero).ne_zero
  have hdim₂ : pb₂.dim = l := by rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  haveI : FiniteDimensional K₁ K₂ := Module.Finite.of_basis pb₂.basis
  haveI : FiniteDimensional ℚ K₂ := Module.Finite.trans K₁ K₂
  haveI : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap K₁ K₂).injective
  haveI : NumberField K₂ := ⟨⟩
  let α : K₂ := AdjoinRoot.root (X ^ l - C ((2 : ℤ) : K₁) : K₁[X])
  have hαl : α ^ l = (2 : K₂) := by
    have hr := AdjoinRoot.eval₂_root (X ^ l - C ((2 : ℤ) : K₁) : K₁[X])
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hr
    simpa [α, map_intCast, map_ofNat] using hr
  have hα_int : IsIntegral ℤ α :=
    ⟨X ^ l - C 2, monic_X_pow_sub_C 2 hl.ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simpa using sub_eq_zero.mpr hαl⟩
  let αO : 𝓞 K₂ := ⟨α, hα_int⟩
  have hζ_sub_dvd : (1 - ζ) ∣ (l : 𝓞 K₁) := by
    have hsum0 : ∑ i ∈ Finset.range l, ζ ^ i = 0 := by
      have hmul : (ζ - 1) * ∑ i ∈ Finset.range l, ζ ^ i = ζ ^ l - 1 := by
        simpa [mul_comm] using geom_sum_mul ζ l
      rw [hζl, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ1)
    have hsum_eq : (l : 𝓞 K₁) = ∑ i ∈ Finset.range l, (1 - ζ ^ i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        hsum0, sub_zero]
    rw [hsum_eq]
    refine Finset.dvd_sum fun i _ => ?_
    have := sub_dvd_pow_sub_pow (1 : 𝓞 K₁) ζ i
    simpa using this
  let M' : ℕ := max M (2 * l)
  have hdegOne_split : ∀ P : {P : PrimeIdeal K₁ // M' < Ideal.absNorm P.asIdeal ∧ Nat.Prime (Ideal.absNorm P.asIdeal)},
      ∃ Q : Fin l → PrimeIdeal K₂,
        (∀ j₁ j₂, Q j₁ = Q j₂ → j₁ = j₂) ∧
        (∀ j, Ideal.absNorm (Q j).asIdeal = Ideal.absNorm P.1.asIdeal) ∧
        (∀ j, Ideal.comap (algebraMap (𝓞 K₁) (𝓞 K₂)) (Q j).asIdeal = P.1.asIdeal) := by
    intro P
    set p := Ideal.absNorm P.1.asIdeal
    have hp : Nat.Prime p := P.2.2
    have hp_gt : M' < p := P.2.1
    have hp_gt_M : M < p := lt_of_le_of_lt (le_max_left M (2 * l)) hp_gt
    have hp_gt_2l : 2 * l < p := lt_of_le_of_lt (le_max_right M (2 * l)) hp_gt
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    haveI : P.1.asIdeal.IsMaximal := P.1.isMaximal
    letI : Field (𝓞 K₁ ⧸ P.1.asIdeal) := Ideal.Quotient.field P.1.asIdeal
    haveI : Finite (𝓞 K₁ ⧸ P.1.asIdeal) :=
      (Ideal.absNorm_ne_zero_iff P.1.asIdeal).mp
        (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨P.1.asIdeal, mem_nonZeroDivisors_of_ne_zero P.1.ne_bot⟩)
    letI : Fintype (𝓞 K₁ ⧸ P.1.asIdeal) := Fintype.ofFinite _
    have hcard_k : Fintype.card (𝓞 K₁ ⧸ P.1.asIdeal) = p := by
      have h1 : Ideal.absNorm P.1.asIdeal = Nat.card (𝓞 K₁ ⧸ P.1.asIdeal) := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]; rfl
      rw [← Nat.card_eq_fintype_card, ← h1]
    have hchar_p : ((p : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal) = 0 := by
      have h1 := addOrderOf_dvd_card (x := (1 : 𝓞 K₁ ⧸ P.1.asIdeal))
      rw [hcard_k] at h1
      have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.mp h1
      simpa using h2
    haveI : CharP (𝓞 K₁ ⧸ P.1.asIdeal) p := by
      obtain ⟨p', hp'⟩ := CharP.exists (𝓞 K₁ ⧸ P.1.asIdeal)
      haveI : CharP (𝓞 K₁ ⧸ P.1.asIdeal) p' := hp'
      have hp'pr : Nat.Prime p' := by
        rcases CharP.char_is_prime_or_zero (𝓞 K₁ ⧸ P.1.asIdeal) p' with hpr | h0
        · exact hpr
        · exfalso
          subst h0
          haveI : CharZero (𝓞 K₁ ⧸ P.1.asIdeal) := CharP.charP_to_charZero _
          exact not_finite (𝓞 K₁ ⧸ P.1.asIdeal)
      have hp'dvd : p' ∣ p := (CharP.cast_eq_zero_iff (𝓞 K₁ ⧸ P.1.asIdeal) p' p).mp hchar_p
      have heq : p' = p := (Nat.prime_dvd_prime_iff_eq hp'pr hp).mp hp'dvd
      rwa [← heq]
    let eZMod : ZMod p ≃+* (𝓞 K₁ ⧸ P.1.asIdeal) := by
      have hbij : Function.Bijective (ZMod.castHom dvd_rfl (𝓞 K₁ ⧸ P.1.asIdeal)) := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨RingHom.injective _, by rw [ZMod.card, hcard_k]⟩
      exact RingEquiv.ofBijective (ZMod.castHom dvd_rfl (𝓞 K₁ ⧸ P.1.asIdeal)) hbij
    let mkP : 𝓞 K₁ →+* (𝓞 K₁ ⧸ P.1.asIdeal) := Ideal.Quotient.mk P.1.asIdeal
    let ζbar : 𝓞 K₁ ⧸ P.1.asIdeal := mkP ζ
    have hζbar_l : ζbar ^ l = 1 := by
      rw [← map_pow, hζl, map_one]
    have hζbar_ne1 : ζbar ≠ 1 := by
      intro h1
      have hmem : 1 - ζ ∈ P.1.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
        exact sub_eq_zero.mpr h1.symm
      have hl_mem : (l : 𝓞 K₁) ∈ P.1.asIdeal := P.1.asIdeal.mem_of_dvd hζ_sub_dvd hmem
      have hl0 : ((l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal) = 0 := by
        simpa [mkP] using Ideal.Quotient.eq_zero_iff_mem.mpr hl_mem
      have hpl : p ∣ l := (CharP.cast_eq_zero_iff (𝓞 K₁ ⧸ P.1.asIdeal) p l).mp hl0
      have hle := Nat.le_of_dvd hl.pos hpl
      omega
    have hζbar_ord : orderOf ζbar = l := by
      rcases (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hζbar_l) with h1 | hl'
      · exact absurd (orderOf_eq_one_iff.mp h1) hζbar_ne1
      · exact hl'
    have hζbar_ne0 : ζbar ≠ 0 := by
      intro h0; rw [h0, zero_pow hl.ne_zero] at hζbar_l; exact zero_ne_one hζbar_l
    have hl_dvd_pm1 : l ∣ p - 1 := by
      let u : (𝓞 K₁ ⧸ P.1.asIdeal)ˣ := Units.mk0 ζbar hζbar_ne0
      have hu_ord : orderOf u = l := by
        rw [← orderOf_units (y := u)]
        exact hζbar_ord
      have hdvd := orderOf_dvd_card (x := u)
      rw [hu_ord, Fintype.card_units, hcard_k] at hdvd
      exact hdvd
    have hp_mod_l : Nat.mod p l = 1 := by
      obtain ⟨k, hk⟩ := hl_dvd_pm1
      have hp1 : 1 ≤ p := hp.one_le
      have hpeq : p = l * k + 1 := by omega
      rw [hpeq]
      have h1 : Nat.mod (l * k + 1) l = Nat.mod 1 l := Nat.mul_add_mod l k 1
      rw [h1]
      exact Nat.mod_eq_of_lt hl.one_lt
    have hFq_mod : ∀ q ∈ F, ∃ x : ZMod p, x ^ l = (q : ZMod p) := by
      intro q hq
      obtain ⟨r, hr⟩ := hFq q hq
      refine ⟨eZMod.symm (mkP r), ?_⟩
      rw [← map_pow, ← map_pow, hr, map_natCast, map_natCast]
    have hx2_ex : ∃ x2 : ZMod p, x2 ^ l = 2 := by
      by_contra hno2
      push_neg at hno2
      obtain ⟨q, hqF, hqno⟩ := hnone p hp_gt_M hp hp_mod_l hno2
      obtain ⟨x, hx⟩ := hFq_mod q hqF
      exact hqno x hx
    obtain ⟨x2, hx2⟩ := hx2_ex
    let r₀ : 𝓞 K₁ ⧸ P.1.asIdeal := eZMod x2
    have hr₀_l : r₀ ^ l = 2 := by
      rw [← map_pow, hx2, map_ofNat]
    have hr₀_ne0 : r₀ ≠ 0 := by
      intro h0
      rw [h0, zero_pow hl.ne_zero] at hr₀_l
      have h20 : ((2 : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal) = 0 := by simpa using hr₀_l.symm
      have hp2 := (CharP.cast_eq_zero_iff (𝓞 K₁ ⧸ P.1.asIdeal) p 2).mp h20
      have hle := Nat.le_of_dvd (by decide) hp2
      have := hl.two_le
      omega
    let roots : Fin l → (𝓞 K₁ ⧸ P.1.asIdeal) := fun j => ζbar ^ j.val * r₀
    have hroots_l : ∀ j : Fin l, (roots j) ^ l = 2 := fun j => by
      dsimp only [roots]
      rw [mul_pow, ← pow_mul, mul_comm j.val l, pow_mul, hζbar_l, one_pow, one_mul, hr₀_l]
    have hroots_inj : Function.Injective roots := by
      intro j₁ j₂ h
      have h1 : ζbar ^ j₁.val = ζbar ^ j₂.val := mul_right_cancel₀ hr₀_ne0 h
      by_contra hne
      have hne_val : j₁.val ≠ j₂.val := fun hv => hne (Fin.ext hv)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hdiff : ζbar ^ (j₂.val - j₁.val) = 1 := by
          apply mul_left_cancel₀ (pow_ne_zero j₁.val hζbar_ne0)
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, h1]
        have hdvd := orderOf_dvd_of_pow_eq_one hdiff
        rw [hζbar_ord] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hdiff : ζbar ^ (j₁.val - j₂.val) = 1 := by
          apply mul_left_cancel₀ (pow_ne_zero j₂.val hζbar_ne0)
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, h1]
        have hdvd := orderOf_dvd_of_pow_eq_one hdiff
        rw [hζbar_ord] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    have h2l_ne0 : ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal) ≠ 0 := by
      intro h0
      have hp2l := (CharP.cast_eq_zero_iff (𝓞 K₁ ⧸ P.1.asIdeal) p (2 * l)).mp h0
      have hle := Nat.le_of_dvd (by have := hl.pos; omega) hp2l
      omega
    have huniq_coeff : ∀ (b₁ b₂ : Fin l → 𝓞 K₁),
        (∑ i : Fin l, (algebraMap K₁ K₂ (b₁ i : K₁)) * α ^ i.val) =
        (∑ i : Fin l, (algebraMap K₁ K₂ (b₂ i : K₁)) * α ^ i.val) → b₁ = b₂ := by
      intro b₁ b₂ heq
      funext i
      have hsum_eq :
          ∑ j : Fin l, (b₁ j : K₁) • pb₂.basis ⟨j.val, by omega⟩ =
          ∑ j : Fin l, (b₂ j : K₁) • pb₂.basis ⟨j.val, by omega⟩ := by
        have h1 : ∀ b : Fin l → 𝓞 K₁,
            ∑ j : Fin l, (b j : K₁) • pb₂.basis ⟨j.val, by omega⟩ =
            ∑ j : Fin l, (algebraMap K₁ K₂ (b j : K₁)) * α ^ j.val := fun b =>
          Finset.sum_congr rfl fun j _ => by
            rw [pb₂.basis_eq_pow, AdjoinRoot.powerBasis_gen, Algebra.smul_def]
        rw [h1 b₁, h1 b₂, heq]
      have hrepr := congrArg (fun u : K₂ => pb₂.basis.repr u ⟨i.val, by omega⟩) hsum_eq
      have hsum_apply : ∀ (g : Fin l → Fin pb₂.dim →₀ K₁) (idx : Fin pb₂.dim),
          (∑ j : Fin l, g j) idx = ∑ j : Fin l, g j idx := fun g idx => by
        simpa using map_sum (Finsupp.applyAddHom idx) g Finset.univ
      simp only [map_sum, hsum_apply, map_smul, pb₂.basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul] at hrepr
      have hsimp1 : ∀ (val : Fin l → K₁),
          (∑ x : Fin l, val x * if (⟨x.val, by omega⟩ : Fin pb₂.dim) = ⟨i.val, by omega⟩ then 1 else 0) = val i := by
        intro val
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hjne
          have hne : (⟨j.val, by omega⟩ : Fin pb₂.dim) ≠ ⟨i.val, by omega⟩ :=
            fun h => hjne (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hsimp1, hsimp1] at hrepr
      exact Subtype.ext hrepr
    let coeffOf (x : 𝓞 K₂) : Fin l → 𝓞 K₁ :=
      (trace_adjoin_root_X_pow_sub_C l hl 2 (by norm_num) x).choose
    have hcoeffOf_spec : ∀ x : 𝓞 K₂,
        (((l : ℤ) * 2 : ℤ) : K₂) * (x : K₂) = ∑ i : Fin l, (algebraMap K₁ K₂ (coeffOf x i : K₁)) * α ^ i.val :=
      fun x => (trace_adjoin_root_X_pow_sub_C l hl 2 (by norm_num) x).choose_spec
    let evalR (j : Fin l) (b : Fin l → 𝓞 K₁) : 𝓞 K₁ ⧸ P.1.asIdeal :=
      ∑ i : Fin l, mkP (b i) * (roots j) ^ i.val
    let ψ (j : Fin l) : 𝓞 K₂ →+* (𝓞 K₁ ⧸ P.1.asIdeal) :=
      { toFun := fun x => ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ * evalR j (coeffOf x)
        map_one' := by
          have hb1 : coeffOf 1 = fun i => if i.val = 0 then ((2 * l : ℕ) : 𝓞 K₁) else 0 := by
            apply huniq_coeff
            rw [← hcoeffOf_spec 1]
            rw [Finset.sum_eq_single (⟨0, hl.pos⟩ : Fin l)]
            · simp only [↓reduceIte, pow_zero, mul_one]
              change (((l : ℤ) * 2 : ℤ) : K₂) * 1 =
                algebraMap K₁ K₂ (algebraMap (𝓞 K₁) K₁ ((2 * l : ℕ) : 𝓞 K₁))
              rw [map_natCast, map_natCast]
              push_cast
              ring
            · intro i _ hine
              have hi0 : i.val ≠ 0 := fun h => hine (Fin.ext h)
              simp [hi0]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          have heval1 : evalR j (coeffOf 1) = ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal) := by
            simp only [evalR, hb1]
            rw [Finset.sum_eq_single (⟨0, hl.pos⟩ : Fin l)]
            · simp only [↓reduceIte, pow_zero, mul_one, map_natCast]
            · intro i _ hine
              have hi0 : i.val ≠ 0 := fun h => hine (Fin.ext h)
              simp [hi0]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [heval1, inv_mul_cancel₀ h2l_ne0]
        map_mul' := by
          intro x y
          let bmul : Fin l → 𝓞 K₁ := fun k =>
            ∑ i₁ : Fin l, ∑ i₂ : Fin l,
              if i₁.val + i₂.val = k.val then coeffOf x i₁ * coeffOf y i₂
              else if i₁.val + i₂.val = k.val + l then (2 : 𝓞 K₁) * (coeffOf x i₁ * coeffOf y i₂)
              else 0
          have hbmul_eq :
              ∑ k : Fin l, (algebraMap K₁ K₂ (bmul k : K₁)) * α ^ k.val =
              ((2 * l : ℕ) : K₂) * ((((l : ℤ) * 2 : ℤ) : K₂) * ((x * y : 𝓞 K₂) : K₂)) := by
            have hprod :
                (∑ i₁ : Fin l, (algebraMap K₁ K₂ (coeffOf x i₁ : K₁)) * α ^ i₁.val) *
                (∑ i₂ : Fin l, (algebraMap K₁ K₂ (coeffOf y i₂ : K₁)) * α ^ i₂.val) =
                ∑ k : Fin l, (algebraMap K₁ K₂ (bmul k : K₁)) * α ^ k.val := by
              rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              have hterm : ∀ i₁ i₂ : Fin l,
                  (algebraMap K₁ K₂ (coeffOf x i₁ : K₁) * α ^ i₁.val) *
                  (algebraMap K₁ K₂ (coeffOf y i₂ : K₁) * α ^ i₂.val) =
                  ∑ k : Fin l,
                    (if i₁.val + i₂.val = k.val then algebraMap K₁ K₂ ((coeffOf x i₁ * coeffOf y i₂ : 𝓞 K₁) : K₁) * α ^ k.val
                     else if i₁.val + i₂.val = k.val + l then algebraMap K₁ K₂ (((2 : 𝓞 K₁) * (coeffOf x i₁ * coeffOf y i₂) : 𝓞 K₁) : K₁) * α ^ k.val
                     else 0) := by
                intro i₁ i₂
                by_cases hlt : i₁.val + i₂.val < l
                · rw [Finset.sum_eq_single (⟨i₁.val + i₂.val, hlt⟩ : Fin l)]
                  · simp only [↓reduceIte, MulMemClass.coe_mul, map_mul]
                    rw [pow_add]; ring
                  · intro k _ hkne
                    have h1 : i₁.val + i₂.val ≠ k.val := fun h => hkne (Fin.ext h.symm)
                    have h2 : i₁.val + i₂.val ≠ k.val + l := by omega
                    simp [h1, h2]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
                · have hrem : i₁.val + i₂.val - l < l := by omega
                  rw [Finset.sum_eq_single (⟨i₁.val + i₂.val - l, hrem⟩ : Fin l)]
                  · have h1 : i₁.val + i₂.val ≠ i₁.val + i₂.val - l := by omega
                    have h2 : i₁.val + i₂.val = i₁.val + i₂.val - l + l := by omega
                    rw [if_neg h1, if_pos h2]
                    simp only [MulMemClass.coe_mul, map_mul]
                    have hpow : α ^ (i₁.val + i₂.val) = 2 * α ^ (i₁.val + i₂.val - l) := by
                      conv_lhs => rw [h2, add_comm, pow_add, hαl]
                    calc
                      algebraMap K₁ K₂ (coeffOf x i₁ : K₁) * α ^ i₁.val *
                          (algebraMap K₁ K₂ (coeffOf y i₂ : K₁) * α ^ i₂.val)
                          = algebraMap K₁ K₂ (coeffOf x i₁ : K₁) * algebraMap K₁ K₂ (coeffOf y i₂ : K₁) *
                              α ^ (i₁.val + i₂.val) := by rw [pow_add]; ring
                      _ = algebraMap K₁ K₂ (coeffOf x i₁ : K₁) * algebraMap K₁ K₂ (coeffOf y i₂ : K₁) *
                              (2 * α ^ (i₁.val + i₂.val - l)) := by rw [hpow]
                      _ = algebraMap K₁ K₂ ((2 : 𝓞 K₁) : K₁) *
                            (algebraMap K₁ K₂ (coeffOf x i₁ : K₁) * algebraMap K₁ K₂ (coeffOf y i₂ : K₁)) *
                            α ^ (i₁.val + i₂.val - l) := by
                            have h2 : algebraMap K₁ K₂ (algebraMap (𝓞 K₁) K₁ (2 : 𝓞 K₁)) = 2 := by
                              rw [map_ofNat, map_ofNat]
                            change _ = algebraMap K₁ K₂ (algebraMap (𝓞 K₁) K₁ (2 : 𝓞 K₁)) * _ * _
                            rw [h2]; ring
                  · intro k _ hkne
                    have hi1 := i₁.isLt; have hi2 := i₂.isLt; have hk := k.isLt
                    have hne_val : k.val ≠ i₁.val + i₂.val - l := fun h => hkne (Fin.ext h)
                    have h1 : i₁.val + i₂.val ≠ k.val := by omega
                    have h2 : i₁.val + i₂.val ≠ k.val + l := by omega
                    simp [h1, h2]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
              simp_rw [hterm]
              conv_lhs => arg 2; ext i₁; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [bmul]
              have hcoe_sum : ∀ (s : Finset (Fin l)) (g : Fin l → 𝓞 K₁),
                  ((∑ u ∈ s, g u : 𝓞 K₁) : K₁) = ∑ u ∈ s, (g u : K₁) := fun s g => by
                simpa using map_sum (algebraMap (𝓞 K₁) K₁) g s
              rw [hcoe_sum, map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [hcoe_sum, map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              split_ifs <;> simp
            rw [← hprod, ← hcoeffOf_spec x, ← hcoeffOf_spec y]
            have hmulK : ((x * y : 𝓞 K₂) : K₂) = (x : K₂) * (y : K₂) := map_mul (algebraMap (𝓞 K₂) K₂) x y
            rw [hmulK]
            push_cast
            ring
          have hbmul_coeff : bmul = fun k => ((2 * l : ℕ) : 𝓞 K₁) * coeffOf (x * y) k := by
            apply huniq_coeff
            rw [hbmul_eq, hcoeffOf_spec (x * y), Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hmul1 : algebraMap (𝓞 K₁) K₁ (((2 * l : ℕ) : 𝓞 K₁) * coeffOf (x * y) k) =
                ((2 * l : ℕ) : K₁) * (coeffOf (x * y) k : K₁) := by
              rw [map_mul, map_natCast]
            change _ = algebraMap K₁ K₂ (algebraMap (𝓞 K₁) K₁ (((2 * l : ℕ) : 𝓞 K₁) * coeffOf (x * y) k)) * _
            rw [hmul1, map_mul, map_natCast]
            ring
          have heval_mul : evalR j (coeffOf x) * evalR j (coeffOf y) =
              ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal) * evalR j (coeffOf (x * y)) := by
            have h1 : evalR j (coeffOf x) * evalR j (coeffOf y) = evalR j bmul := by
              simp only [evalR, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              have hterm : ∀ i₁ i₂ : Fin l,
                  (mkP (coeffOf x i₁) * roots j ^ i₁.val) * (mkP (coeffOf y i₂) * roots j ^ i₂.val) =
                  ∑ k : Fin l,
                    (if i₁.val + i₂.val = k.val then mkP (coeffOf x i₁ * coeffOf y i₂) * roots j ^ k.val
                     else if i₁.val + i₂.val = k.val + l then mkP ((2 : 𝓞 K₁) * (coeffOf x i₁ * coeffOf y i₂)) * roots j ^ k.val
                     else 0) := by
                intro i₁ i₂
                by_cases hlt : i₁.val + i₂.val < l
                · rw [Finset.sum_eq_single (⟨i₁.val + i₂.val, hlt⟩ : Fin l)]
                  · simp only [↓reduceIte, map_mul]
                    rw [pow_add]; ring
                  · intro k _ hkne
                    have h1 : i₁.val + i₂.val ≠ k.val := fun h => hkne (Fin.ext h.symm)
                    have h2 : i₁.val + i₂.val ≠ k.val + l := by omega
                    simp [h1, h2]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
                · have hrem : i₁.val + i₂.val - l < l := by omega
                  rw [Finset.sum_eq_single (⟨i₁.val + i₂.val - l, hrem⟩ : Fin l)]
                  · have h1 : i₁.val + i₂.val ≠ i₁.val + i₂.val - l := by omega
                    have h2 : i₁.val + i₂.val = i₁.val + i₂.val - l + l := by omega
                    rw [if_neg h1, if_pos h2]
                    simp only [map_mul, map_ofNat]
                    have hpow : roots j ^ (i₁.val + i₂.val) = 2 * roots j ^ (i₁.val + i₂.val - l) := by
                      conv_lhs => rw [h2, add_comm, pow_add, hroots_l j]
                    calc
                      mkP (coeffOf x i₁) * roots j ^ i₁.val * (mkP (coeffOf y i₂) * roots j ^ i₂.val)
                          = mkP (coeffOf x i₁) * mkP (coeffOf y i₂) * roots j ^ (i₁.val + i₂.val) := by
                            rw [pow_add]; ring
                      _ = mkP (coeffOf x i₁) * mkP (coeffOf y i₂) * (2 * roots j ^ (i₁.val + i₂.val - l)) := by
                            rw [hpow]
                      _ = 2 * (mkP (coeffOf x i₁) * mkP (coeffOf y i₂)) * roots j ^ (i₁.val + i₂.val - l) := by
                            ring
                  · intro k _ hkne
                    have hi1 := i₁.isLt; have hi2 := i₂.isLt; have hk := k.isLt
                    have hne_val : k.val ≠ i₁.val + i₂.val - l := fun h => hkne (Fin.ext h)
                    have h1 : i₁.val + i₂.val ≠ k.val := by omega
                    have h2 : i₁.val + i₂.val ≠ k.val + l := by omega
                    simp [h1, h2]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
              simp_rw [hterm]
              conv_lhs => arg 2; ext i₁; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [bmul, map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              split_ifs <;> simp
            rw [h1, hbmul_coeff]
            simp only [evalR, map_mul, map_natCast, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          calc
            ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ * evalR j (coeffOf (x * y))
                = ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ * ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ *
                    (((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal) * evalR j (coeffOf (x * y))) := by
                  rw [mul_assoc, inv_mul_cancel_left₀ h2l_ne0]
            _ = ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ * ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ *
                    (evalR j (coeffOf x) * evalR j (coeffOf y)) := by rw [← heval_mul]
            _ = (((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ * evalR j (coeffOf x)) *
                    (((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ * evalR j (coeffOf y)) := by ring
        map_zero' := by
          have hb0 : coeffOf 0 = 0 := by
            apply huniq_coeff
            rw [← hcoeffOf_spec 0]
            simp
          simp only [evalR, hb0, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, mul_zero]
        map_add' := by
          intro x y
          have hbadd : coeffOf (x + y) = fun i => coeffOf x i + coeffOf y i := by
            apply huniq_coeff
            rw [← hcoeffOf_spec (x + y)]
            have haddK : ((x + y : 𝓞 K₂) : K₂) = (x : K₂) + (y : K₂) := map_add (algebraMap (𝓞 K₂) K₂) x y
            rw [haddK, mul_add, hcoeffOf_spec x, hcoeffOf_spec y, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hadd1 : ((coeffOf x i + coeffOf y i : 𝓞 K₁) : K₁) = (coeffOf x i : K₁) + (coeffOf y i : K₁) :=
              map_add (algebraMap (𝓞 K₁) K₁) _ _
            rw [hadd1, map_add, add_mul]
          have heval_add : evalR j (coeffOf (x + y)) = evalR j (coeffOf x) + evalR j (coeffOf y) := by
            simp only [evalR, hbadd, map_add, add_mul, Finset.sum_add_distrib]
          rw [heval_add, mul_add] }
    have hψ_emb : ∀ (j : Fin l) (a : 𝓞 K₁), ψ j (algebraMap (𝓞 K₁) (𝓞 K₂) a) = mkP a := by
      intro j a
      have hba : coeffOf (algebraMap (𝓞 K₁) (𝓞 K₂) a) =
          fun i => if i.val = 0 then ((2 * l : ℕ) : 𝓞 K₁) * a else 0 := by
        apply huniq_coeff
        rw [← hcoeffOf_spec (algebraMap (𝓞 K₁) (𝓞 K₂) a)]
        rw [Finset.sum_eq_single (⟨0, hl.pos⟩ : Fin l)]
        · simp only [↓reduceIte, pow_zero, mul_one]
          change (((l : ℤ) * 2 : ℤ) : K₂) * (algebraMap K₁ K₂ (a : K₁)) =
            (algebraMap K₁ K₂ (algebraMap (𝓞 K₁) K₁ (((2 * l : ℕ) : 𝓞 K₁) * a)))
          rw [map_mul, map_natCast, map_mul, map_natCast]
          push_cast
          ring
        · intro i _ hine
          have hi0 : i.val ≠ 0 := fun h => hine (Fin.ext h)
          simp [hi0]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      change ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ * evalR j (coeffOf (algebraMap (𝓞 K₁) (𝓞 K₂) a)) = mkP a
      rw [hba]
      simp only [evalR]
      rw [Finset.sum_eq_single (⟨0, hl.pos⟩ : Fin l)]
      · simp only [↓reduceIte, pow_zero, mul_one, map_mul, map_natCast]
        rw [inv_mul_cancel_left₀ h2l_ne0]
      · intro i _ hine
        have hi0 : i.val ≠ 0 := fun h => hine (Fin.ext h)
        simp [hi0]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hψ_α : ∀ j : Fin l, ψ j αO = roots j := by
      intro j
      have hbα : coeffOf αO = fun i => if i.val = 1 then ((2 * l : ℕ) : 𝓞 K₁) else 0 := by
        apply huniq_coeff
        rw [← hcoeffOf_spec αO]
        rw [Finset.sum_eq_single (⟨1, hl.one_lt⟩ : Fin l)]
        · simp only [↓reduceIte, pow_one]
          change (((l : ℤ) * 2 : ℤ) : K₂) * α =
            (algebraMap K₁ K₂ (algebraMap (𝓞 K₁) K₁ ((2 * l : ℕ) : 𝓞 K₁))) * α
          rw [map_natCast, map_natCast]
          push_cast
          ring
        · intro i _ hine
          have hi1 : i.val ≠ 1 := fun h => hine (Fin.ext h)
          simp [hi1]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      change ((2 * l : ℕ) : 𝓞 K₁ ⧸ P.1.asIdeal)⁻¹ * evalR j (coeffOf αO) = roots j
      rw [hbα]
      simp only [evalR]
      rw [Finset.sum_eq_single (⟨1, hl.one_lt⟩ : Fin l)]
      · simp only [↓reduceIte, pow_one, map_natCast]
        rw [inv_mul_cancel_left₀ h2l_ne0]
      · intro i _ hine
        have hi1 : i.val ≠ 1 := fun h => hine (Fin.ext h)
        simp [hi1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hψ_surj : ∀ j : Fin l, Function.Surjective (ψ j) := by
      intro j y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨algebraMap (𝓞 K₁) (𝓞 K₂) a, hψ_emb j a⟩
    let Q : Fin l → PrimeIdeal K₂ := fun j =>
      ⟨RingHom.ker (ψ j),
        RingHom.ker_isPrime (ψ j),
        by
          intro hbot
          have hp_ker : ((p : ℕ) : 𝓞 K₂) ∈ RingHom.ker (ψ j) := by
            rw [RingHom.mem_ker, map_natCast, hchar_p]
          rw [hbot, Ideal.mem_bot] at hp_ker
          exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp_ker⟩
    refine ⟨Q, ?_, ?_, ?_⟩
    · intro j₁ j₂ hEq
      have hker_eq : RingHom.ker (ψ j₁) = RingHom.ker (ψ j₂) := congrArg HeightOneSpectrum.asIdeal hEq
      obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (roots j₁)
      have hmem1 : αO - algebraMap (𝓞 K₁) (𝓞 K₂) a₁ ∈ RingHom.ker (ψ j₁) := by
        rw [RingHom.mem_ker, map_sub, hψ_α j₁, hψ_emb j₁ a₁, ha₁, sub_self]
      rw [hker_eq, RingHom.mem_ker, map_sub, hψ_α j₂, hψ_emb j₂ a₁, ha₁, sub_eq_zero] at hmem1
      exact hroots_inj hmem1.symm
    · intro j
      let eQ : (𝓞 K₂ ⧸ (Q j).asIdeal) ≃+* (𝓞 K₁ ⧸ P.1.asIdeal) :=
        RingHom.quotientKerEquivOfSurjective (hψ_surj j)
      have hcard_Q : Nat.card (𝓞 K₂ ⧸ (Q j).asIdeal) = p := by
        rw [Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card, hcard_k]
      rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
      exact hcard_Q
    · intro j
      ext a
      simp only [Q, Ideal.mem_comap, RingHom.mem_ker, hψ_emb j a]
      exact Ideal.Quotient.eq_zero_iff_mem
  choose f hf_inj hf_norm hf_comap using hdegOne_split
  exact no_uniform_l_splitting K₁ K₂ l M' hl.two_le ⟨f, fun P₁ P₂ j₁ j₂ h => by
    have hP : P₁ = P₂ := by
      apply Subtype.ext
      apply HeightOneSpectrum.ext
      have hc1 := hf_comap P₁ j₁
      have hc2 := hf_comap P₂ j₂
      rw [h] at hc1
      exact hc1.symm.trans hc2
    subst hP
    exact ⟨rfl, hf_inj P₁ j₁ j₂ h⟩, hf_norm⟩

end PrimeInputUniversality
