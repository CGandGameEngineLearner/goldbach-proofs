import OAI.NumberTheory.DirichletL.Eisenstein.ConjugateLevelAction
import OAI.NumberTheory.DirichletL.QuadraticSieve.InitialBound

open scoped BigOperators Classical SchwartzMap
open OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.CanonicalRowCompletion
open OAI.CompletedGauss (actualSextic)
open OAI.ConcreteTraceCRT (eisEmbedding)
open OAI.QuadraticInitialBound
open UniqueFactorizationMonoid

namespace GoldbachSexticActualPairPV

noncomputable section
local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "Id" => Ideal Eis
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

private theorem sexticCharacter_order_divides_six (P:Id) [P.IsMaximal] (hg:lambda∉P) :
    actualSextic P hg^6=1 := by
  apply MulChar.ext
  intro t
  obtain ⟨n,hn⟩:=Ideal.Quotient.mk_surjective (t:Eis⧸P)
  have hnot:n∉P:=by
    intro hm
    have ht:(t:Eis⧸P)=0:=by rw [←hn];exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    exact t.ne_zero ht
  have h:=canonicalSextic_sixth_power_mask P hg n
  change actualSextic P hg (Ideal.Quotient.mk P (n^6))=_ at h
  rw [map_pow,map_pow,ite_eq_right hnot] at h
  rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,←hn]
  exact h

private def netExponent (a b : ℕ) := (b + 5 * a) % 6

private theorem netExponent_eq_zero_iff {a b : ℕ} (ha : a < 6) (hb : b < 6) :
    netExponent a b = 0 ↔ a = b := by
  unfold netExponent
  omega

private theorem local_pair (P : Id) [P.IsMaximal] (hg : lambda ∉ P)
    (a b : ℕ) (hab : a ≠ 0 ∨ b ≠ 0) (z : Eis) :
    star (idealRowHom z P ^ a) * idealRowHom z P ^ b =
      (canonicalSextic P hg ^ netExponent a b) (Ideal.Quotient.mk P z) := by
  let χ := canonicalSextic P hg
  let x := Ideal.Quotient.mk P z
  change star (idealRowHom z P ^ a) * idealRowHom z P ^ b = (χ ^ netExponent a b) x
  have hval : idealRowHom z P = χ x := idealRowHom_prime z P hg
  by_cases hx : x = 0
  · rw [hval, hx, MulChar.map_zero, MulChar.map_zero]
    rcases hab with ha | hb
    · rw [zero_pow ha, star_zero, zero_mul]
    · rw [zero_pow hb, mul_zero]
  let : Field (Eis ⧸ P) := Ideal.Quotient.field P
  have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx
  have hpow (n : ℕ) : χ x ^ n = (χ ^ n) x := by
    by_cases hn : n = 0
    · rw [hn, pow_zero, pow_zero, MulChar.one_apply hu]
    · exact (MulChar.pow_apply' χ hn x).symm
  have h6 : χ ^ 6 = 1 := sexticCharacter_order_divides_six P hg
  have h5 : χ ^ 5 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [← pow_succ] using h6
  rw [hval, hpow a, hpow b, MulChar.star_apply', ← MulChar.mul_apply]
  apply congrArg (fun ψ : MulChar (Eis ⧸ P) ℂ => ψ x)
  calc
    _ = χ ^ (b + 5 * a) := by rw [pow_add, pow_mul, h5, inv_pow, mul_comm]
    _ = _ := pow_eq_pow_mod _ h6

private theorem principal_product_eq_mask {α : Type*}
    (P : α → Id) [∀ i, (P i).IsMaximal] (S : Finset α) (z : Eis) :
    (∏ i ∈ S, (1 : MulChar (Eis ⧸ P i) ℂ) (Ideal.Quotient.mk (P i) z)) =
      rowCoprimeMask P S z := by
  by_cases h : ∃ i ∈ S, z ∈ P i
  · rw [rowCoprimeMask, ite_eq_left h]
    obtain ⟨i, hi, hz⟩ := h
    apply Finset.prod_eq_zero hi
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, MulChar.map_zero]
  · rw [rowCoprimeMask, ite_eq_right h]
    apply Finset.prod_eq_one
    intro i hi
    apply MulChar.one_apply
    let : Field (Eis ⧸ P i) := Ideal.Quotient.field (P i)
    apply isUnit_iff_ne_zero.mpr
    exact fun hz => h ⟨i, hi, Ideal.Quotient.eq_zero_iff_mem.mp hz⟩

private def mask {α : Type*} [Fintype α] (a b : α → ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i = b i)

private def active {α : Type*} [Fintype α] (a b : α → ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i ≠ b i)

private theorem grid_pair_factor {α : Type*} [Fintype α]
    (P : α → Id) [∀ i, (P i).IsMaximal] (hg : ∀ i, lambda ∉ P i)
    (a b : α → ℕ) (ha : ∀ i, a i < 6) (hb : ∀ i, b i < 6)
    (hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0) (z : Eis) :
    star (idealRowHom z (∏ i, P i ^ a i)) * idealRowHom z (∏ i, P i ^ b i) =
      rowCoprimeMask P (mask a b) z *
        finiteSexticRow (fun i : active a b => P i.val) (fun i => hg i.val)
          (fun i => netExponent (a i.val) (b i.val)) z := by
  let f (i : α) := (canonicalSextic (P i) (hg i) ^ netExponent (a i) (b i))
    (Ideal.Quotient.mk (P i) z)
  have hprod : star (idealRowHom z (∏ i, P i ^ a i)) * idealRowHom z (∏ i, P i ^ b i) =
      ∏ i, f i := by
    simp only [map_prod, map_pow, star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => local_pair (P i) (hg i) (a i) (b i) (hab i) z)
  have hm : (∏ i ∈ mask a b, f i) = rowCoprimeMask P (mask a b) z := by
    rw [← principal_product_eq_mask]
    apply Finset.prod_congr rfl
    intro i hi
    have he := (netExponent_eq_zero_iff (ha i) (hb i)).mpr (Finset.mem_filter.mp hi).2
    simp only [f, he, pow_zero]
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => a i = b i) f]
  change (∏ i ∈ mask a b, f i) * (∏ i ∈ active a b, f i) = _
  rw [hm]
  congr 1
  exact (Finset.prod_coe_sort (s := active a b) (f := f)).symm

private theorem grid_support_budget {α : Type*} [Fintype α]
    (P : α → Id) (a b : α → ℕ) (hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    (∏ i ∈ mask a b, P i) ^ 2 * (∏ i ∈ active a b, P i) ∣
      (∏ i, P i ^ a i) * (∏ i, P i ^ b i) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp_rw [← pow_add]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => a i = b i)
    (fun i => P i ^ (a i + b i))]
  apply mul_dvd_mul
  · apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    have hne := hab i
    exact pow_dvd_pow _ (by omega)
  · apply Finset.prod_dvd_prod_of_dvd
    intro i _
    have hne := hab i
    simpa only [pow_one] using (pow_dvd_pow (P i) (by omega : (1 : ℕ) ≤ a i + b i))

private theorem ideal_eq_grid_of_subset (I : Id) (hI : I ≠ 0) (S : Finset Id)
    (hS : (normalizedFactors I).toFinset ⊆ S) :
    I = ∏ i : S, i.val ^ (normalizedFactors I).count i.val := by
  calc
    _ = ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P :=
      (Ideal.prod_normalizedFactors_eq_self hI).symm.trans (Finset.prod_multiset_count _)
    _ = ∏ P ∈ S, P ^ (normalizedFactors I).count P := by
      apply Finset.prod_subset hS
      intro P _ hP
      rw [Multiset.count_eq_zero_of_notMem (fun h => hP (Multiset.mem_toFinset.mpr h)), pow_zero]
    _ = _ := (Finset.prod_coe_sort S (fun P => P ^ (normalizedFactors I).count P)).symm

theorem actual_ideal_pair_pv (W : 𝓢(ℝ, ℂ)) (L : ℝ) (hL : 0 < L) (X : ℝ) (hX : 0 ≤ X)
    (I J : Id) (hI : Supported I) (hJ : Supported J) (hne : I ≠ J)
    (hI6 : ∀ P : Id, (normalizedFactors I).count P < 6)
    (hJ6 : ∀ P : Id, (normalizedFactors J).count P < 6)
    (hIN : N[I] ≤ X) (hJN : N[J] ≤ X) :
    ‖∑' z : Eis, (star (idealRowHom z I) * idealRowHom z J) * W (‖eisEmbedding z‖ ^ 2 / L)‖ ≤
      pvControl W * X := by
  let S := (normalizedFactors I).toFinset ∪ (normalizedFactors J).toFinset
  let P (i : S) : Id := i.val
  let a (i : S) := (normalizedFactors I).count i.val
  let b (i : S) := (normalizedFactors J).count i.val
  have hi : I = ∏ i : S, P i ^ a i := ideal_eq_grid_of_subset I hI.1 S Finset.subset_union_left
  have hj : J = ∏ i : S, P i ^ b i := ideal_eq_grid_of_subset J hJ.1 S Finset.subset_union_right
  have hgData (i : S) : (P i).IsMaximal ∧ lambda ∉ P i ∧ ringChar (Eis ⧸ P i) ≠ 2 := by
    rcases Finset.mem_union.mp i.property with h | h
    · exact supported_factors_good I hI _ (Multiset.mem_toFinset.mp h)
    · exact supported_factors_good J hJ _ (Multiset.mem_toFinset.mp h)
  let (i : S) : (P i).IsMaximal := (hgData i).1
  let hg (i : S) := (hgData i).2.1
  have hab (i : S) : a i ≠ 0 ∨ b i ≠ 0 := by
    rcases Finset.mem_union.mp i.property with h | h
    · exact Or.inl (Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h)))
    · exact Or.inr (Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h)))
  have hactive : (active a b).Nonempty := by
    by_contra hEmpty
    apply hne
    rw [hi, hj]
    apply Finset.prod_congr rfl
    intro i hui
    congr 1
    by_contra hdiff
    exact hEmpty ⟨i, Finset.mem_filter.mpr ⟨hui, hdiff⟩⟩
  let : Nonempty (active a b) := hactive.to_subtype
  let Q (i : active a b) : Id := P i.val
  let e (i : active a b) : ℕ := netExponent (a i.val) (b i.val)
  have hcop : Pairwise (Function.onFun IsCoprime Q) := by
    intro i j hij
    apply Ideal.isCoprime_of_isMaximal
    exact fun h => hij (Subtype.ext (Subtype.ext h))
  have he0 (i : active a b) : e i ≠ 0 := fun h => (Finset.mem_filter.mp i.property).2
    ((netExponent_eq_zero_iff (hI6 i.val.val) (hJ6 i.val.val)).mp h)
  have he6 (i : active a b) : e i < 6 := Nat.mod_lt _ (by decide)
  have hpair (z : Eis) : star (idealRowHom z I) * idealRowHom z J =
      rowCoprimeMask P (mask a b) z * finiteSexticRow Q (fun i => hg i.val) e z := by
    rw [hi, hj]
    exact grid_pair_factor P hg a b (fun i => hI6 i.val) (fun i => hJ6 i.val) hab z
  have hPV := canonical_masked_polya_vinogradov P Subtype.val_injective (mask a b) Q hcop
    (fun i => hg i.val) (fun i => (hgData i.val).2.2) e he0 he6 W L hL
  have hf : (∏ i ∈ mask a b, P i) ^ 2 * (∏ i, Q i) ∣ I * J := by
    rw [hi, hj, Finset.prod_coe_sort (s := active a b) (f := P)]
    exact grid_support_budget P a b hab
  have hNp : 0 < Ideal.absNorm (I * J) := Nat.pos_of_ne_zero
    (fun h => (mul_ne_zero hI.1 hJ.1) (Ideal.absNorm_eq_zero_iff.mp h))
  have hnorm : N[(∏ i ∈ mask a b, P i) ^ 2 * (∏ i, Q i)] ≤ N[I * J] :=
    Nat.cast_le.mpr (Nat.le_of_dvd hNp (map_dvd Ideal.absNorm hf))
  have hnorm' : supportNorm P (mask a b) ^ 2 * ‖eisEmbedding (finitePrimeModulus Q)‖ ^ 2 ≤ N[I] * N[J] := by
    rw [finitePrimeModulus_norm_sq]
    simpa only [supportNorm, map_mul, map_pow, Nat.cast_mul, Nat.cast_pow] using hnorm
  have hgeom : (2 : ℝ) ^ (mask a b).card * ‖eisEmbedding (finitePrimeModulus Q)‖ ≤ X := by
    have hmul := mul_le_mul_of_nonneg_right (two_pow_card_le_supportNorm P (mask a b))
      (norm_nonneg (eisEmbedding (finitePrimeModulus Q)))
    apply (sq_le_sq₀ (by positivity) hX).mp
    calc
      _ ≤ (supportNorm P (mask a b) * ‖eisEmbedding (finitePrimeModulus Q)‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmul 2
      _ = supportNorm P (mask a b) ^ 2 * ‖eisEmbedding (finitePrimeModulus Q)‖ ^ 2 := mul_pow ..
      _ ≤ N[I] * N[J] := hnorm'
      _ ≤ X ^ 2 := by rw [pow_two]; exact mul_le_mul hIN hJN (Nat.cast_nonneg _) hX
  simp_rw [hpair]
  exact hPV.trans (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hgeom (pvControl_nonneg W))

end
end GoldbachSexticActualPairPV

#print axioms GoldbachSexticActualPairPV.actual_ideal_pair_pv
