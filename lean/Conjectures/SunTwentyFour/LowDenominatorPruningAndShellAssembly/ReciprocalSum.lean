import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.ZeroCycle

noncomputable section
open Polynomial Finset GoldbachDesk.Hayes Function
open scoped Classical
namespace SunLow

section OneVarResidues

variable {k : Type} [Field k]

def polyRes (S Q : k[X]) (a : k) : k :=
  (((branchTranslate a S : PowerSeries k) : LaurentSeries k) /
   ((branchTranslate a Q : PowerSeries k) : LaurentSeries k)).coeff (-1)

def infRes (S Q : k[X]) : k :=
  if 0 < Q.natDegree then S.coeff (Q.natDegree - 1) / Q.leadingCoeff else 0

lemma ofPowerSeries_inj {s₁ s₂ : PowerSeries k}
    (h : ((s₁ : PowerSeries k) : LaurentSeries k) = s₂) : s₁ = s₂ := by
  ext n
  have h1 := congrArg (fun x : LaurentSeries k => x.coeff (n : ℤ)) h
  simp only [PowerSeries.coeff_coe, ite_eq_right (Int.natCast_nonneg n).not_gt,
    Int.natAbs_natCast] at h1
  exact h1

lemma poly_sum_coeff {ι : Type} (s : Finset ι) (f : ι → k[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, coeff_add, ih, sum_insert ha]

lemma coe_branchTranslate_ne_zero (a : k) {Q : k[X]} (hQ : Q ≠ 0) :
    ((branchTranslate a Q : PowerSeries k) : LaurentSeries k) ≠ 0 := by
  intro h
  have hps : branchTranslate a Q = 0 := ofPowerSeries_inj (by simpa using h)
  exact hQ (branchTranslateInjective a (by simpa using hps))

lemma polyRes_zero_left (Q : k[X]) (a : k) : polyRes 0 Q a = 0 := by
  simp [polyRes]

lemma polyRes_eq_zero_of_eval_ne_zero (S : k[X]) {Q : k[X]} {a : k} (hQ : Q.eval a ≠ 0) :
    polyRes S Q a = 0 := by
  unfold polyRes
  have hu : IsUnit (branchTranslate a Q) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_branchTranslate, isUnit_iff_ne_zero]
    exact hQ
  obtain ⟨u, hu_eq⟩ := hu
  let uinv : PowerSeries k := ((u⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
  have hdiv : ((branchTranslate a S : PowerSeries k) : LaurentSeries k) /
      ((branchTranslate a Q : PowerSeries k) : LaurentSeries k) =
      ((branchTranslate a S * uinv : PowerSeries k) : LaurentSeries k) := by
    have hqne : ((branchTranslate a Q : PowerSeries k) : LaurentSeries k) ≠ 0 := by
      intro h0
      have hps : branchTranslate a Q = 0 := ofPowerSeries_inj (by simpa using h0)
      have hc := congrArg PowerSeries.constantCoeff hps
      rw [constantCoeff_branchTranslate, map_zero] at hc
      exact hQ hc
    rw [div_eq_iff hqne]
    rw [← PowerSeries.coe_mul]
    congr 1
    rw [mul_assoc, ← hu_eq]
    have h1 : uinv * (u : PowerSeries k) = 1 := Units.inv_mul u
    rw [h1, mul_one]
  rw [hdiv, PowerSeries.coeff_coe]
  simp

lemma polyRes_split {S₁ S₂ Q₁ Q₂ : k[X]} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (a : k) :
    polyRes (S₁ * Q₂ + S₂ * Q₁) (Q₁ * Q₂) a = polyRes S₁ Q₁ a + polyRes S₂ Q₂ a := by
  unfold polyRes
  have h1 := coe_branchTranslate_ne_zero a hQ₁
  have h2 := coe_branchTranslate_ne_zero a hQ₂
  have hfrac :
      ((branchTranslate a (S₁ * Q₂ + S₂ * Q₁) : PowerSeries k) : LaurentSeries k) /
        ((branchTranslate a (Q₁ * Q₂) : PowerSeries k) : LaurentSeries k) =
      ((branchTranslate a S₁ : PowerSeries k) : LaurentSeries k) /
        ((branchTranslate a Q₁ : PowerSeries k) : LaurentSeries k) +
      ((branchTranslate a S₂ : PowerSeries k) : LaurentSeries k) /
        ((branchTranslate a Q₂ : PowerSeries k) : LaurentSeries k) := by
    simp only [map_add, map_mul]
    field_simp [h1, h2]
  rw [hfrac, HahnSeries.coeff_add]

lemma taylor_coeff_top (a : k) (S : k[X]) {m : ℕ} (hm : 0 < m)
    (hS : S = 0 ∨ S.natDegree < m) :
    (taylor a S).coeff (m - 1) = S.coeff (m - 1) := by
  rcases hS with rfl | hdeg
  · simp
  · have hle : S.natDegree ≤ m - 1 := by omega
    conv_lhs => rw [as_sum_range_C_mul_X_pow S]
    have hsub : range (S.natDegree + 1) ⊆ range m := range_mono (by omega)
    rw [map_sum, poly_sum_coeff]
    have hterm : ∀ i ∈ range (S.natDegree + 1),
        (taylor a (C (S.coeff i) * X ^ i)).coeff (m - 1) =
          if i = m - 1 then S.coeff (m - 1) else 0 := by
      intro i hi
      have him : i ≤ m - 1 := by
        have := mem_range.mp hi
        omega
      rw [← Polynomial.taylorAlgHom_apply, map_mul, map_pow, Polynomial.taylorAlgHom_apply,
        Polynomial.taylorAlgHom_apply, taylor_C, taylor_X]
      by_cases heq : i = m - 1
      · rw [ite_eq_left heq, heq, coeff_C_mul]
        have hmon : ((X + C a : k[X]) ^ (m - 1)).Monic := (monic_X_add_C a).pow (m - 1)
        have hnd : ((X + C a : k[X]) ^ (m - 1)).natDegree = m - 1 := by
          rw [natDegree_pow, natDegree_X_add_C, mul_one]
        have hlc : ((X + C a : k[X]) ^ (m - 1)).coeff (m - 1) = 1 := by
          calc
            ((X + C a : k[X]) ^ (m - 1)).coeff (m - 1)
                = ((X + C a : k[X]) ^ (m - 1)).coeff ((X + C a : k[X]) ^ (m - 1)).natDegree :=
                  congrArg _ hnd.symm
            _ = 1 := hmon.leadingCoeff
        rw [hlc, mul_one]
      · rw [ite_eq_right heq, coeff_C_mul]
        have hlt : ((X + C a : k[X]) ^ i).natDegree < m - 1 := by
          rw [natDegree_pow, natDegree_X_add_C, mul_one]
          omega
        rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    rw [sum_congr rfl hterm]
    by_cases hmem : m - 1 ∈ range (S.natDegree + 1)
    · rw [sum_ite_eq' _ _ (fun _ => S.coeff (m - 1)), ite_eq_left hmem]
    · rw [sum_ite_eq' _ _ (fun _ => S.coeff (m - 1)), ite_eq_right hmem]
      symm
      apply coeff_eq_zero_of_natDegree_lt
      rw [mem_range] at hmem
      omega

lemma polyRes_C_mul_X_sub_C_pow {c a : k} (_hc : c ≠ 0) {m : ℕ} (hm : 0 < m)
    (S : k[X]) (hS : S = 0 ∨ S.natDegree < m) :
    polyRes S (C c * (X - C a) ^ m) a = S.coeff (m - 1) / c := by
  unfold polyRes
  have hQ : ((branchTranslate a (C c * (X - C a) ^ m) : PowerSeries k) : LaurentSeries k) =
      HahnSeries.single (m : ℤ) c := by
    rw [map_mul, map_pow, branchTranslate_C, branchTranslate_X_sub_C]
    rw [PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow, PowerSeries.coe_X]
    rw [← RatFunc.single_one_eq_pow]
    change HahnSeries.single (0 : ℤ) c * HahnSeries.single (m : ℤ) 1 = HahnSeries.single (m : ℤ) c
    rw [HahnSeries.single_mul_single]
    simp
  rw [hQ, div_eq_mul_inv, HahnSeries.inv_single, HahnSeries.coeff_mul_single]
  have hidx : (-1 : ℤ) - (-(m : ℤ)) = ((m - 1 : ℕ) : ℤ) := by omega
  rw [hidx, PowerSeries.coeff_coe, ite_eq_right (Int.natCast_nonneg (m - 1)).not_gt,
    Int.natAbs_natCast]
  have hcoef : PowerSeries.coeff (m - 1) (branchTranslate a S) = (taylor a S).coeff (m - 1) :=
    Polynomial.coeff_coe (taylor a S) (m - 1)
  rw [hcoef, taylor_coeff_top a S hm hS, div_eq_mul_inv]

lemma infRes_mul_add {S₁ S₂ Q₁ Q₂ : k[X]}
    (hQ₁ : 0 < Q₁.natDegree) (hQ₂ : 0 < Q₂.natDegree)
    (hS₁ : S₁ = 0 ∨ S₁.natDegree < Q₁.natDegree)
    (hS₂ : S₂ = 0 ∨ S₂.natDegree < Q₂.natDegree) :
    infRes (S₁ * Q₂ + S₂ * Q₁) (Q₁ * Q₂) = infRes S₁ Q₁ + infRes S₂ Q₂ := by
  have hQ₁0 : Q₁ ≠ 0 := fun h => by rw [h, natDegree_zero] at hQ₁; omega
  have hQ₂0 : Q₂ ≠ 0 := fun h => by rw [h, natDegree_zero] at hQ₂; omega
  have hdeg : (Q₁ * Q₂).natDegree = Q₁.natDegree + Q₂.natDegree := natDegree_mul hQ₁0 hQ₂0
  have hpos : 0 < (Q₁ * Q₂).natDegree := by omega
  unfold infRes
  rw [ite_eq_left hpos, ite_eq_left hQ₁, ite_eq_left hQ₂, hdeg, leadingCoeff_mul]
  have hmul_coeff : ∀ (P R : k[X]), 0 < R.natDegree →
      (P = 0 ∨ P.natDegree < R.natDegree) →
      ∀ (T : k[X]), 0 < T.natDegree →
      (P * T).coeff (R.natDegree + T.natDegree - 1) = P.coeff (R.natDegree - 1) * T.leadingCoeff := by
    intro P R hR hP T hT
    rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (R.natDegree - 1, T.natDegree)]
    · rfl
    · intro x hx hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx1 : x.1 < R.natDegree - 1
      · have hx2 : T.natDegree < x.2 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hx2, mul_zero]
      · have hx1' : R.natDegree ≤ x.1 := by
          by_contra hlt
          have h1 : x.1 = R.natDegree - 1 := by omega
          have h2 : x.2 = T.natDegree := by omega
          exact hne (Prod.ext h1 h2)
        rcases hP with rfl | hPd
        · simp
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hPd hx1'), zero_mul]
    · intro hnot
      exfalso
      apply hnot
      simp only [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  have hc1 := hmul_coeff S₁ Q₁ hQ₁ hS₁ Q₂ hQ₂
  have hc2 := hmul_coeff S₂ Q₂ hQ₂ hS₂ Q₁ hQ₁
  rw [add_comm Q₂.natDegree Q₁.natDegree] at hc2
  rw [coeff_add, hc1, hc2]
  have hl1 : Q₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ₁0
  have hl2 : Q₂.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ₂0
  field_simp [hl1, hl2]

lemma splits_eq_prod_linear [IsAlgClosed k] (Q : k[X]) :
    Q = C Q.leadingCoeff * (Q.roots.map fun a => X - C a).prod :=
  (IsAlgClosed.splits Q).eq_prod_roots

theorem sum_polyRes_eq_infRes [IsAlgClosed k] :
    ∀ (n : ℕ) (Q S : k[X]), Q ≠ 0 → Q.roots.toFinset.card = n →
      (S = 0 ∨ S.natDegree < Q.natDegree) →
      ∑ a ∈ Q.roots.toFinset, polyRes S Q a = infRes S Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q S hQ hcard hS
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : Q.roots.toFinset = ∅ := card_eq_zero.mp hcard
      have hremp : Q.roots = 0 := Multiset.toFinset_eq_empty.mp hemp
      have hdeg0 : Q.natDegree = 0 := by
        rw [(IsAlgClosed.splits Q).natDegree_eq_card_roots, hremp, Multiset.card_zero]
      rw [hemp, sum_empty, infRes, ite_eq_right (by omega)]
    · by_cases hn1 : n = 1
      · subst hn1
        obtain ⟨a, ha⟩ := card_eq_one.mp hcard
        have hm_pos : 0 < Q.natDegree := by
          rw [(IsAlgClosed.splits Q).natDegree_eq_card_roots]
          have hmem : a ∈ Q.roots := Multiset.mem_toFinset.mp (by rw [ha]; simp)
          exact Multiset.card_pos_iff_exists_mem.mpr ⟨a, hmem⟩
        have hroots_eq : Q.roots = Multiset.replicate Q.natDegree a := by
          apply Multiset.ext.mpr
          intro x
          by_cases hxa : x = a
          · subst hxa
            rw [Multiset.count_replicate_self, (IsAlgClosed.splits Q).natDegree_eq_card_roots]
            rw [← Multiset.toFinset_sum_count_eq Q.roots, ha, sum_singleton]
          · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hxa)]
            exact Multiset.count_eq_zero_of_notMem fun hx =>
              hxa (mem_singleton.mp (ha ▸ Multiset.mem_toFinset.mpr hx))
        have hQeq : Q = C Q.leadingCoeff * (X - C a) ^ Q.natDegree := by
          conv_lhs => rw [splits_eq_prod_linear Q, hroots_eq]
          simp [Multiset.map_replicate, Multiset.prod_replicate]
        rw [ha, sum_singleton]
        conv_lhs => rw [hQeq]
        rw [polyRes_C_mul_X_sub_C_pow (leadingCoeff_ne_zero.mpr hQ) hm_pos S hS]
        unfold infRes
        rw [ite_eq_left hm_pos]
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < Q.roots.toFinset.card)
        let m := Q.roots.count a
        let Q₁ : k[X] := (X - C a) ^ m
        let R₂ : Multiset k := Q.roots.filter (· ≠ a)
        let Q₂ : k[X] := C Q.leadingCoeff * (R₂.map fun r => X - C r).prod
        have hm_pos : 0 < m := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
        have hQ₁_monic : Q₁.Monic := (monic_X_sub_C a).pow m
        have hQ₁_ne : Q₁ ≠ 0 := hQ₁_monic.ne_zero
        have hQ₁_deg : Q₁.natDegree = m := by
          rw [natDegree_pow, natDegree_X_sub_C, mul_one]
        have hsplit_roots : Q.roots = Multiset.replicate m a + R₂ := by
          apply Multiset.ext.mpr
          intro x
          rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
          by_cases hxa : x = a
          · subst hxa; simp [m]
          · rw [ite_eq_right (Ne.symm hxa), zero_add, ite_eq_left hxa]
        have hQ_eq : Q = Q₁ * Q₂ := by
          conv_lhs => rw [splits_eq_prod_linear Q, hsplit_roots]
          rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
          dsimp only [Q₁, Q₂]
          ring
        have hQ₂_ne : Q₂ ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hQ_eq; exact hQ hQ_eq
        have hQ₂_roots : Q₂.roots = R₂ := by
          have hlc : C Q.leadingCoeff ≠ 0 := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hQ)
          rw [show Q₂ = C Q.leadingCoeff * (R₂.map fun r => X - C r).prod from rfl]
          rw [roots_C_mul _ (leadingCoeff_ne_zero.mpr hQ)]
          exact roots_multiset_prod_X_sub_C R₂
        have hQ₂_eval_a : Q₂.eval a ≠ 0 := by
          intro h0
          have hmem : a ∈ Q₂.roots := (mem_roots hQ₂_ne).mpr h0
          rw [hQ₂_roots] at hmem
          exact (Multiset.mem_filter.mp hmem).2 rfl
        have hcop : IsCoprime Q₁ Q₂ := by
          refine IsCoprime.pow_left ?_
          rcases (irreducible_X_sub_C a).isCoprime_or_dvd Q₂ with hc | hdvd
          · exact hc
          · exact absurd (dvd_iff_isRoot.mp hdvd) hQ₂_eval_a
        have hQ₁_toFinset : Q₁.roots.toFinset = {a} := by
          have hr1 : Q₁.roots = Multiset.replicate m a := by
            rw [show Q₁ = (X - C a) ^ m from rfl, roots_pow, roots_X_sub_C,
              Multiset.nsmul_singleton]
          rw [hr1]
          ext x
          simp [hm_pos.ne']
        have hQ₂_toFinset : Q₂.roots.toFinset = Q.roots.toFinset.erase a := by
          rw [hQ₂_roots]
          ext x
          simp [R₂, and_comm]
        have hQ₂_card : Q₂.roots.toFinset.card = n - 1 := by
          rw [hQ₂_toFinset, card_erase_of_mem ha, hcard]
        have hQ₂_deg_pos : 0 < Q₂.natDegree := by
          have hpos : 0 < Q₂.roots.toFinset.card := by omega
          obtain ⟨b, hb⟩ := card_pos.mp hpos
          have hbr : b ∈ Q₂.roots := Multiset.mem_toFinset.mp hb
          have := Multiset.card_pos_iff_exists_mem.mpr ⟨b, hbr⟩
          exact lt_of_lt_of_le this (card_roots' Q₂)
        obtain ⟨U, V, hUV⟩ := hcop
        let S₁ : k[X] := (S * V) % Q₁
        let S₂ : k[X] := S * U + Q₂ * ((S * V) / Q₁)
        have hS_decomp : S₁ * Q₂ + S₂ * Q₁ = S := by
          have hdiv := EuclideanDomain.div_add_mod (S * V) Q₁
          dsimp only [S₁, S₂]
          linear_combination Q₂ * hdiv + S * hUV
        have hS₁_deg : S₁ = 0 ∨ S₁.natDegree < Q₁.natDegree := by
          by_cases h0 : S₁ = 0
          · exact Or.inl h0
          · exact Or.inr (natDegree_mod_lt (S * V) (by omega))
        have hS₂_deg : S₂ = 0 ∨ S₂.natDegree < Q₂.natDegree := by
          by_cases h0 : S₂ = 0
          · exact Or.inl h0
          · right
            have hmul : S₂ * Q₁ = S - S₁ * Q₂ := by linear_combination hS_decomp
            have hnd_lhs : (S₂ * Q₁).natDegree = S₂.natDegree + Q₁.natDegree :=
              natDegree_mul h0 hQ₁_ne
            have hQ_deg : Q.natDegree = Q₁.natDegree + Q₂.natDegree := by
              rw [hQ_eq, natDegree_mul hQ₁_ne hQ₂_ne]
            have hbound1 : S.natDegree < Q₁.natDegree + Q₂.natDegree := by
              rcases hS with rfl | hlt
              · rw [natDegree_zero]; omega
              · omega
            have hbound2 : (S₁ * Q₂).natDegree < Q₁.natDegree + Q₂.natDegree := by
              rcases hS₁_deg with h10 | h1lt
              · rw [h10, zero_mul, natDegree_zero]; omega
              · exact lt_of_le_of_lt (natDegree_mul_le) (by omega)
            have hsub : (S - S₁ * Q₂).natDegree < Q₁.natDegree + Q₂.natDegree :=
              lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hbound1 hbound2)
            rw [← hmul, hnd_lhs] at hsub
            omega
        have hdisj : Disjoint Q₁.roots.toFinset Q₂.roots.toFinset := by
          rw [hQ₁_toFinset, hQ₂_toFinset]
          simp
        have hunion : Q.roots.toFinset = Q₁.roots.toFinset ∪ Q₂.roots.toFinset := by
          rw [hQ₁_toFinset, hQ₂_toFinset]
          exact (insert_erase ha).symm
        rw [hunion, sum_union hdisj]
        have hsum1 : ∑ x ∈ Q₁.roots.toFinset, polyRes S Q x =
            ∑ x ∈ Q₁.roots.toFinset, polyRes S₁ Q₁ x := by
          refine sum_congr rfl fun x hx => ?_
          have hxa : x = a := mem_singleton.mp (hQ₁_toFinset ▸ hx)
          subst hxa
          rw [← hS_decomp, hQ_eq, polyRes_split hQ₁_ne hQ₂_ne,
            polyRes_eq_zero_of_eval_ne_zero S₂ hQ₂_eval_a, add_zero]
        have hsum2 : ∑ x ∈ Q₂.roots.toFinset, polyRes S Q x =
            ∑ x ∈ Q₂.roots.toFinset, polyRes S₂ Q₂ x := by
          refine sum_congr rfl fun x hx => ?_
          have hxne : x ≠ a := (mem_erase.mp (hQ₂_toFinset ▸ hx)).1
          have hQ₁_eval : Q₁.eval x ≠ 0 := by
            simp [Q₁, sub_ne_zero.mpr hxne]
          rw [← hS_decomp, hQ_eq, polyRes_split hQ₁_ne hQ₂_ne,
            polyRes_eq_zero_of_eval_ne_zero S₁ hQ₁_eval, zero_add]
        rw [hsum1, hsum2]
        have ih1 := ih 1 (by omega) Q₁ S₁ hQ₁_ne (by rw [hQ₁_toFinset]; simp) hS₁_deg
        have ih2 := ih (n - 1) (by omega) Q₂ S₂ hQ₂_ne hQ₂_card hS₂_deg
        rw [ih1, ih2, ← hS_decomp, hQ_eq]
        exact (infRes_mul_add (by omega) hQ₂_deg_pos hS₁_deg hS₂_deg).symm

theorem sum_polyRes_eq_zero [IsAlgClosed k] {Q S : k[X]} (hQ : Q ≠ 0)
    (hdeg : S = 0 ∨ S.natDegree + 2 ≤ Q.natDegree) :
    ∑ a ∈ Q.roots.toFinset, polyRes S Q a = 0 := by
  have hlt : S = 0 ∨ S.natDegree < Q.natDegree := by
    rcases hdeg with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  rw [sum_polyRes_eq_infRes Q.roots.toFinset.card Q S hQ rfl hlt]
  unfold infRes
  split_ifs with hpos
  · rcases hdeg with rfl | h
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  · rfl

lemma polyRes_simple_root {S f R : k[X]} {a : k}
    (hf0 : f.eval a = 0) (hf' : (Polynomial.derivative f).eval a ≠ 0)
    (hR : R.eval a ≠ 0) :
    polyRes S (f * R) a = S.eval a / ((Polynomial.derivative f).eval a * R.eval a) := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hf0
  have hga : g.eval a = (Polynomial.derivative f).eval a := by
    have hd := congrArg Polynomial.derivative hg
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
    have he := congrArg (Polynomial.eval a) hd
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at he
    exact he.symm
  have hgR : (g * R).eval a ≠ 0 := by
    rw [eval_mul, hga]
    exact mul_ne_zero hf' hR
  have hu : IsUnit (branchTranslate a (g * R)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_branchTranslate, isUnit_iff_ne_zero]
    exact hgR
  obtain ⟨u, hu_eq⟩ := hu
  let uinv : PowerSeries k := ((u⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
  have hQ_eq : ((branchTranslate a (f * R) : PowerSeries k) : LaurentSeries k) =
      HahnSeries.single (1 : ℤ) 1 * ((u : PowerSeries k) : LaurentSeries k) := by
    rw [hg, mul_assoc, map_mul, branchTranslate_X_sub_C, PowerSeries.coe_mul, PowerSeries.coe_X,
      hu_eq]
  have hu_ne : ((u : PowerSeries k) : LaurentSeries k) ≠ 0 := by
    intro h0
    have hps : (u : PowerSeries k) = 0 := ofPowerSeries_inj (by simpa using h0)
    rw [hu_eq] at hps
    have hc := congrArg PowerSeries.constantCoeff hps
    rw [constantCoeff_branchTranslate, map_zero] at hc
    exact hgR hc
  have hs1_ne : (HahnSeries.single (1 : ℤ) (1 : k) : LaurentSeries k) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  unfold polyRes
  have hdiv : ((branchTranslate a S : PowerSeries k) : LaurentSeries k) /
      ((branchTranslate a (f * R) : PowerSeries k) : LaurentSeries k) =
      ((branchTranslate a S * uinv : PowerSeries k) : LaurentSeries k) *
        HahnSeries.single (-1 : ℤ) 1 := by
    rw [hQ_eq, div_eq_iff (mul_ne_zero hs1_ne hu_ne)]
    set sL : LaurentSeries k := ((branchTranslate a S * uinv : PowerSeries k) : LaurentSeries k)
    set uL : LaurentSeries k := ((u : PowerSeries k) : LaurentSeries k)
    have hsu : sL * uL = ((branchTranslate a S : PowerSeries k) : LaurentSeries k) := by
      dsimp only [sL, uL]
      rw [← PowerSeries.coe_mul]
      congr 1
      rw [mul_assoc]
      have h1 : uinv * (u : PowerSeries k) = 1 := Units.inv_mul u
      rw [h1, mul_one]
    have hsing : HahnSeries.single (-1 : ℤ) (1 : k) * HahnSeries.single (1 : ℤ) (1 : k) = 1 := by
      rw [HahnSeries.single_mul_single]; simp
    calc
      ((branchTranslate a S : PowerSeries k) : LaurentSeries k) = sL * uL := hsu.symm
      _ = sL * (HahnSeries.single (-1 : ℤ) 1 * HahnSeries.single (1 : ℤ) 1) * uL := by
            rw [hsing, mul_one]
      _ = sL * HahnSeries.single (-1 : ℤ) 1 * (HahnSeries.single (1 : ℤ) 1 * uL) := by ring
  rw [hdiv, HahnSeries.coeff_mul_single]
  have hzero : (-1 : ℤ) - (-1 : ℤ) = ((0 : ℕ) : ℤ) := by norm_num
  rw [hzero, PowerSeries.coeff_coe, ite_eq_right (Int.natCast_nonneg 0).not_gt,
    Int.natAbs_natCast, mul_one, PowerSeries.coeff_zero_eq_constantCoeff]
  rw [map_mul, constantCoeff_branchTranslate]
  have huinv : PowerSeries.constantCoeff uinv =
      ((Polynomial.derivative f).eval a * R.eval a)⁻¹ := by
    have h1 := congrArg PowerSeries.constantCoeff u.mul_inv
    rw [map_mul, map_one, hu_eq, constantCoeff_branchTranslate, eval_mul, hga] at h1
    exact eq_inv_of_mul_eq_one_right h1
  rw [huinv, div_eq_mul_inv]

lemma derivative_branchTranslate (a : k) (p : k[X]) :
    PowerSeries.derivative (branchTranslate a p) = branchTranslate a (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
  | monomial n c =>
    have hmon : monomial n c = C c * X ^ n := C_mul_X_pow_eq_monomial.symm
    rw [hmon, map_mul (branchTranslate a), map_pow (branchTranslate a),
      branchTranslate_C, branchTranslate_X, derivative_C_mul_X_pow]
    cases n with
    | zero =>
      simp
    | succ n =>
      rw [map_mul (branchTranslate a), map_pow (branchTranslate a),
        branchTranslate_C, branchTranslate_X]
      simp only [Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_C,
        PowerSeries.derivative_X, smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_natCast,
        mul_zero, add_zero, mul_one, zero_add, Nat.add_sub_cancel]
      ring

lemma res_inv_branch_logDeriv {y h : PowerSeries k} {b : k}
    (hy : PowerSeries.constantCoeff y = b) (hb : b ≠ 0) (hh : h ≠ 0) :
    (((PowerSeries.derivative h : PowerSeries k) : LaurentSeries k) /
      ((y * h : PowerSeries k) : LaurentSeries k)).coeff (-1) =
      (h.order.toNat : k) * b⁻¹ := by
  let m := h.order.toNat
  have hm_eq : h.order = (m : ℕ∞) := (PowerSeries.coe_toNat_order hh).symm
  have hdvd : PowerSeries.X ^ m ∣ h := PowerSeries.X_pow_dvd_iff.mpr fun i hi =>
    (PowerSeries.order_eq_nat.mp hm_eq).2 i hi
  obtain ⟨u, hu⟩ := hdvd
  have hcu : PowerSeries.constantCoeff u ≠ 0 := by
    have hcm := (PowerSeries.order_eq_nat.mp hm_eq).1
    have hcu_eq : PowerSeries.coeff m h = PowerSeries.constantCoeff u := by
      have hc := PowerSeries.coeff_X_pow_mul (n := m) (d := 0) u
      simpa [PowerSeries.coeff_zero_eq_constantCoeff, hu] using hc
    rwa [← hcu_eq]
  have hy_unit : IsUnit y := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hy, isUnit_iff_ne_zero]; exact hb
  have hu_unit : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]; exact hcu
  obtain ⟨uy, huy⟩ := hy_unit
  obtain ⟨uu, huu⟩ := hu_unit
  let uyinv : PowerSeries k := ((uy⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
  let uuinv : PowerSeries k := ((uu⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
  have huy_ne : ((uy : PowerSeries k) : LaurentSeries k) ≠ 0 := by
    intro h0
    have hps : y = 0 := by rw [← huy]; exact ofPowerSeries_inj (by simpa using h0)
    rw [hps, map_zero] at hy
    exact hb hy.symm
  have huu_ne : ((uu : PowerSeries k) : LaurentSeries k) ≠ 0 := by
    intro h0
    have hps : u = 0 := by rw [← huu]; exact ofPowerSeries_inj (by simpa using h0)
    rw [hps, map_zero] at hcu
    exact hcu rfl
  cases hm0 : m with
  | zero =>
    rw [hm0, pow_zero, one_mul] at hu
    have hdiv : ((PowerSeries.derivative h : PowerSeries k) : LaurentSeries k) /
        ((y * h : PowerSeries k) : LaurentSeries k) =
        ((PowerSeries.derivative h * uyinv * uuinv : PowerSeries k) : LaurentSeries k) := by
      rw [hu, ← huy, ← huu]
      rw [PowerSeries.coe_mul, div_eq_iff (mul_ne_zero huy_ne huu_ne)]
      rw [← PowerSeries.coe_mul, ← PowerSeries.coe_mul]
      congr 1
      have h1 : uyinv * (uy : PowerSeries k) = 1 := Units.inv_mul uy
      have h2 : uuinv * (uu : PowerSeries k) = 1 := Units.inv_mul uu
      calc
        PowerSeries.derivative (uu : PowerSeries k)
            = PowerSeries.derivative (uu : PowerSeries k) * (uyinv * uy) * (uuinv * uu) := by
              rw [h1, h2, mul_one, mul_one]
        _ = PowerSeries.derivative (uu : PowerSeries k) * uyinv * uuinv *
              ((uy : PowerSeries k) * (uu : PowerSeries k)) := by ring
    rw [hdiv, PowerSeries.coeff_coe]
    have hord0 : h.order.toNat = 0 := hm0
    rw [hord0]
    simp
  | succ m' =>
    have hderiv : PowerSeries.derivative h =
        PowerSeries.C ((m' + 1 : ℕ) : k) * PowerSeries.X ^ m' * u +
          PowerSeries.X ^ (m' + 1) * PowerSeries.derivative u := by
      rw [hu, hm0, Derivation.leibniz, PowerSeries.derivative_X_pow, Nat.add_sub_cancel]
      ring
    have hX_ne : ((PowerSeries.X : PowerSeries k) : LaurentSeries k) ≠ 0 := by
      rw [PowerSeries.coe_X]
      exact HahnSeries.single_ne_zero one_ne_zero
    have hdiv : ((PowerSeries.derivative h : PowerSeries k) : LaurentSeries k) /
        ((y * h : PowerSeries k) : LaurentSeries k) =
        ((PowerSeries.C ((m' + 1 : ℕ) : k) * uyinv : PowerSeries k) : LaurentSeries k) *
          HahnSeries.single (-1 : ℤ) 1 +
        ((PowerSeries.derivative u * uyinv * uuinv : PowerSeries k) : LaurentSeries k) := by
      rw [hderiv, hu, hm0, ← huy, ← huu]
      set uyL : LaurentSeries k := ((uy : PowerSeries k) : LaurentSeries k)
      set uuL : LaurentSeries k := ((uu : PowerSeries k) : LaurentSeries k)
      set uyinvL : LaurentSeries k := ((uyinv : PowerSeries k) : LaurentSeries k)
      set uuinvL : LaurentSeries k := ((uuinv : PowerSeries k) : LaurentSeries k)
      set XL : LaurentSeries k := ((PowerSeries.X : PowerSeries k) : LaurentSeries k)
      set duL : LaurentSeries k :=
        ((PowerSeries.derivative (uu : PowerSeries k) : PowerSeries k) : LaurentSeries k)
      set cL : LaurentSeries k := ((PowerSeries.C ((m' + 1 : ℕ) : k) : PowerSeries k) : LaurentSeries k)
      have hden : uyL * (XL ^ (m' + 1) * uuL) ≠ 0 :=
        mul_ne_zero huy_ne (mul_ne_zero (pow_ne_zero _ hX_ne) huu_ne)
      have hnum : ((PowerSeries.C ((m' + 1 : ℕ) : k) * PowerSeries.X ^ m' * (uu : PowerSeries k) +
          PowerSeries.X ^ (m' + 1) * PowerSeries.derivative (uu : PowerSeries k) : PowerSeries k) :
          LaurentSeries k) = cL * XL ^ m' * uuL + XL ^ (m' + 1) * duL := by
        simp only [PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_pow, cL, XL, uuL, duL]
      have hdenom : (((uy : PowerSeries k) * (PowerSeries.X ^ (m' + 1) * (uu : PowerSeries k)) :
          PowerSeries k) : LaurentSeries k) = uyL * (XL ^ (m' + 1) * uuL) := by
        simp only [PowerSeries.coe_mul, PowerSeries.coe_pow, uyL, XL, uuL]
      have hrhs1 : ((PowerSeries.C ((m' + 1 : ℕ) : k) * uyinv : PowerSeries k) : LaurentSeries k) =
          cL * uyinvL := PowerSeries.coe_mul _ _
      have hrhs2 : ((PowerSeries.derivative (uu : PowerSeries k) * uyinv * uuinv : PowerSeries k) :
          LaurentSeries k) = duL * uyinvL * uuinvL := by
        simp only [PowerSeries.coe_mul, duL, uyinvL, uuinvL]
      rw [hnum, hdenom, hrhs1, hrhs2, div_eq_iff hden]
      have hs : HahnSeries.single (-1 : ℤ) (1 : k) * XL = 1 := by
        dsimp only [XL]
        rw [PowerSeries.coe_X, HahnSeries.single_mul_single]
        simp
      have huy_inv : uyinvL * uyL = 1 := by
        dsimp only [uyinvL, uyL]
        rw [← PowerSeries.coe_mul]
        have h1 : uyinv * (uy : PowerSeries k) = 1 := Units.inv_mul uy
        rw [h1, PowerSeries.coe_one]
      have huu_inv : uuinvL * uuL = 1 := by
        dsimp only [uuinvL, uuL]
        rw [← PowerSeries.coe_mul]
        have h1 : uuinv * (uu : PowerSeries k) = 1 := Units.inv_mul uu
        rw [h1, PowerSeries.coe_one]
      have hpow : XL ^ (m' + 1) = XL * XL ^ m' := pow_succ' XL m'
      have ht1 : cL * uyinvL * HahnSeries.single (-1 : ℤ) 1 * (uyL * (XL ^ (m' + 1) * uuL)) =
          cL * XL ^ m' * uuL := by
        rw [hpow]
        calc
          cL * uyinvL * HahnSeries.single (-1 : ℤ) 1 * (uyL * (XL * XL ^ m' * uuL))
              = cL * (uyinvL * uyL) * (HahnSeries.single (-1 : ℤ) 1 * XL) * XL ^ m' * uuL := by ring
          _ = cL * XL ^ m' * uuL := by rw [huy_inv, hs, mul_one, mul_one]
      have ht2 : duL * uyinvL * uuinvL * (uyL * (XL ^ (m' + 1) * uuL)) = XL ^ (m' + 1) * duL := by
        calc
          duL * uyinvL * uuinvL * (uyL * (XL ^ (m' + 1) * uuL))
              = (uyinvL * uyL) * (uuinvL * uuL) * (XL ^ (m' + 1) * duL) := by ring
          _ = XL ^ (m' + 1) * duL := by rw [huy_inv, huu_inv, one_mul, one_mul]
      rw [add_mul, ht1, ht2]
    rw [hdiv, HahnSeries.coeff_add, HahnSeries.coeff_mul_single]
    have hneg : (-1 : ℤ) < 0 := by decide
    have hzero : (-1 : ℤ) - (-1 : ℤ) = ((0 : ℕ) : ℤ) := by norm_num
    rw [hzero, PowerSeries.coeff_coe, PowerSeries.coeff_coe,
      ite_eq_right (Int.natCast_nonneg 0).not_gt, ite_eq_left hneg, add_zero,
      Int.natAbs_natCast, mul_one, PowerSeries.coeff_zero_eq_constantCoeff]
    rw [map_mul, PowerSeries.constantCoeff_C]
    have hyinv : PowerSeries.constantCoeff uyinv = b⁻¹ := by
      have h1 := congrArg PowerSeries.constantCoeff uy.mul_inv
      rw [map_mul, map_one, huy, hy] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hord_eq : h.order.toNat = m' + 1 := hm0
    rw [hyinv, hord_eq]

end OneVarResidues

section NormDerivative

variable {k : Type} [Field k]

def evenPartD (f A B C D A' B' C' D' : k[X]) : k[X] :=
  2 * A * A' + f * (2 * C * C' - 2 * B * D' - 2 * B' * D)

def oddPartD (f A B C D A' B' C' D' : k[X]) : k[X] :=
  2 * A * C' + 2 * A' * C - 2 * B * B' - 2 * f * D * D'

def normPolyD (f A B C D A' B' C' D' : k[X]) : k[X] :=
  2 * evenPart f A B C D * evenPartD f A B C D A' B' C' D' -
    2 * f * oddPart f A B C D * oddPartD f A B C D A' B' C' D'

lemma quartic_normDeriv_factor {R : Type} [CommRing R]
    (a b c d a' b' c' d' y i : R) (hi : i ^ 2 = -1) :
    let h := fun x : R => a + b * x + c * x ^ 2 + d * x ^ 3
    let w := fun x : R => a' + b' * x + c' * x ^ 2 + d' * x ^ 3
    w y * (h (-y) * h (i * y) * h (-(i * y))) +
    w (-y) * (h y * h (i * y) * h (-(i * y))) +
    w (i * y) * (h y * h (-y) * h (-(i * y))) +
    w (-(i * y)) * (h y * h (-y) * h (i * y)) =
      2 * (a ^ 2 + y ^ 4 * (c ^ 2 - 2 * b * d)) *
        (2 * a * a' + y ^ 4 * (2 * c * c' - 2 * b * d' - 2 * b' * d)) -
      2 * y ^ 4 * (2 * a * c - b ^ 2 - y ^ 4 * d ^ 2) *
        (2 * a * c' + 2 * a' * c - 2 * b * b' - 2 * y ^ 4 * d * d') := by
  let h := fun x : R => a + b * x + c * x ^ 2 + d * x ^ 3
  let w := fun x : R => a' + b' * x + c' * x ^ 2 + d' * x ^ 3
  have hP (x : R) : h x * h (-x) =
      (a ^ 2 + x ^ 4 * (c ^ 2 - 2 * b * d)) + x ^ 2 * (2 * a * c - b ^ 2 - x ^ 4 * d ^ 2) := by
    unfold h; ring
  have hQ (x : R) : w x * h (-x) + w (-x) * h x =
      (2 * a * a' + x ^ 4 * (2 * c * c' - 2 * b * d' - 2 * b' * d)) +
      x ^ 2 * (2 * a * c' + 2 * a' * c - 2 * b * b' - 2 * x ^ 4 * d * d') := by
    unfold h w; ring
  have hi4 : i ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hi]; ring
  change w y * (h (-y) * h (i * y) * h (-(i * y))) +
      w (-y) * (h y * h (i * y) * h (-(i * y))) +
      w (i * y) * (h y * h (-y) * h (-(i * y))) +
      w (-(i * y)) * (h y * h (-y) * h (i * y)) = _
  have hgrp :
      w y * (h (-y) * h (i * y) * h (-(i * y))) +
      w (-y) * (h y * h (i * y) * h (-(i * y))) +
      w (i * y) * (h y * h (-y) * h (-(i * y))) +
      w (-(i * y)) * (h y * h (-y) * h (i * y)) =
      (w y * h (-y) + w (-y) * h y) * (h (i * y) * h (-(i * y))) +
      (h y * h (-y)) * (w (i * y) * h (-(i * y)) + w (-(i * y)) * h (i * y)) := by ring
  rw [hgrp, hP, hP, hQ, hQ, mul_pow, hi4, mul_pow, hi]
  ring

def wA (f B : k[X]) : k[X] := f * Polynomial.derivative B + C (4 : k)⁻¹ * Polynomial.derivative f * B
def wB (f C₂ : k[X]) : k[X] := f * Polynomial.derivative C₂ + C (2 * (4 : k)⁻¹) * Polynomial.derivative f * C₂
def wC (f D : k[X]) : k[X] := f * Polynomial.derivative D + C (3 * (4 : k)⁻¹) * Polynomial.derivative f * D
def wD (A : k[X]) : k[X] := Polynomial.derivative A

def diffNum (f A B C₂ D : k[X]) : k[X] :=
  normPolyD f A B C₂ D (wA f B) (wB f C₂) (wC f D) (wD A)

lemma branch_derivative_link {f A B C₂ D : k[X]} {a b : k} (h4 : (4 : k) ≠ 0)
    (ha : f.eval a ≠ 0) (hb : b ∈ fibreRoots f a) :
    let y := qBranch f a b
    let h := ((cubicPoly A B C₂ D).map (branchTranslate a)).eval y
    let w := ((cubicPoly (wA f B) (wB f C₂) (wC f D) (wD A)).map (branchTranslate a)).eval y
    y ^ 3 * PowerSeries.derivative h = w := by
  intro y h w
  have hy4 : y ^ 4 = branchTranslate a f := qBranch_pow_four h4 ha hb
  have hy' : (4 : PowerSeries k) * y ^ 3 * PowerSeries.derivative y =
      branchTranslate a (Polynomial.derivative f) := by
    have hd := congrArg PowerSeries.derivative hy4
    rw [Derivation.leibniz_pow, derivative_branchTranslate] at hd
    simpa [nsmul_eq_mul, mul_assoc] using hd
  have hh_eq : h = branchTranslate a A + branchTranslate a B * y +
      branchTranslate a C₂ * y ^ 2 + branchTranslate a D * y ^ 3 := by
    simp [h, cubicPoly]
  have hw_eq : w = branchTranslate a (wA f B) + branchTranslate a (wB f C₂) * y +
      branchTranslate a (wC f D) * y ^ 2 + branchTranslate a (wD A) * y ^ 3 := by
    simp [w, cubicPoly]
  have hdh : PowerSeries.derivative h =
      (branchTranslate a (Polynomial.derivative A) +
       branchTranslate a (Polynomial.derivative B) * y +
       branchTranslate a (Polynomial.derivative C₂) * y ^ 2 +
       branchTranslate a (Polynomial.derivative D) * y ^ 3) +
      (branchTranslate a B +
       2 * branchTranslate a C₂ * y +
       3 * branchTranslate a D * y ^ 2) * PowerSeries.derivative y := by
    rw [hh_eq]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_branchTranslate,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have h4inv : (4 : PowerSeries k) * PowerSeries.C (4 : k)⁻¹ = 1 := by
    have h4c : (4 : PowerSeries k) = PowerSeries.C (4 : k) := by
      rw [show (4 : k) = 1 + 1 + 1 + 1 by ring]; simp; ring
    rw [h4c, ← map_mul, mul_inv_cancel₀ h4, map_one]
  have h4mul : (4 : PowerSeries k) * y ^ 3 * (y ^ 3 * PowerSeries.derivative h) =
      (4 : PowerSeries k) * y ^ 3 * w := by
    rw [hdh, hw_eq]
    simp only [wA, wB, wC, wD, map_add, map_mul, branchTranslate_C]
    have h2c : PowerSeries.C (2 : k) = (2 : PowerSeries k) := by
      rw [show (2 : k) = 1 + 1 by ring]; simp; ring
    have h3c : PowerSeries.C (3 : k) = (3 : PowerSeries k) := by
      rw [show (3 : k) = 1 + 1 + 1 by ring]; simp; ring
    rw [h2c, h3c]
    linear_combination
      (branchTranslate a B + 2 * branchTranslate a C₂ * y + 3 * branchTranslate a D * y ^ 2) *
        y ^ 3 * hy' +
      (4 * branchTranslate a (Polynomial.derivative B) * y ^ 3 +
       4 * branchTranslate a (Polynomial.derivative C₂) * y ^ 4 +
       4 * branchTranslate a (Polynomial.derivative D) * y ^ 5) * hy4 -
      (branchTranslate a (Polynomial.derivative f) * branchTranslate a B * y ^ 3 +
       2 * branchTranslate a (Polynomial.derivative f) * branchTranslate a C₂ * y ^ 4 +
       3 * branchTranslate a (Polynomial.derivative f) * branchTranslate a D * y ^ 5) * h4inv
  have hb0 : b ≠ 0 := by
    intro h0; have := mem_fibreRoots.mp hb; rw [h0] at this; exact ha (by simpa using this.symm)
  have hu : IsUnit ((4 : PowerSeries k) * y ^ 3) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, map_mul, map_pow,
      qBranch_constantCoeff h4 ha hb]
    have h4cc : PowerSeries.constantCoeff (4 : PowerSeries k) = (4 : k) := by
      rw [show (4 : PowerSeries k) = 1 + 1 + 1 + 1 by ring]; simp; ring
    rw [h4cc]
    exact mul_ne_zero h4 (pow_ne_zero 3 hb0)
  exact hu.mul_left_cancel h4mul

lemma diffNum_eval_root {f A B C₂ D : k[X]} {a : k} (h4 : (4 : k) ≠ 0)
    (hf0 : f.eval a = 0) (hA : A.eval a = 1) :
    (diffNum f A B C₂ D).eval a = (Polynomial.derivative f).eval a * B.eval a := by
  simp only [diffNum, normPolyD, evenPart, evenPartD, wA, eval_sub, eval_add, eval_mul, eval_pow,
    eval_ofNat, eval_C, hf0, hA, zero_mul, mul_zero, add_zero, sub_zero, one_pow, mul_one,
    zero_add]
  have h4' : (4 : k) * (4 : k)⁻¹ = 1 := mul_inv_cancel₀ h4
  calc
    2 * (2 * ((4 : k)⁻¹ * (Polynomial.derivative f).eval a * B.eval a))
        = (4 * (4 : k)⁻¹) * ((Polynomial.derivative f).eval a * B.eval a) := by ring
    _ = (Polynomial.derivative f).eval a * B.eval a := by rw [h4', one_mul]

lemma diffNum_degree_bound {d : ℕ} {f : k[X]} (hl : 3 ≤ f.natDegree) (hu : f.natDegree ≤ 4)
    (ell : k) (v : BoxCoeffs k d) :
    diffNum f (pA f v) (pB f ell v) (rowPoly v 0) (rowPoly v 1) = 0 ∨
      (diffNum f (pA f v) (pB f ell v) (rowPoly v 0) (rowPoly v 1)).natDegree + 2 ≤
        (f * pointNorm f ell v).natDegree := by
  right
  set A := pA f v
  set B := pB f ell v
  set C₂ := rowPoly v 0
  set D := rowPoly v 1
  let M := d + 64
  let e := f.natDegree
  have hA : A.natDegree = M := leadingDegree (by omega) hu v
  have hC : C₂.natDegree ≤ M - 6 := by have := rowDegree v 0; dsimp only [C₂, M]; omega
  have hD : D.natDegree ≤ M - 6 := by have := rowDegree v 1; dsimp only [D, M]; omega
  have hB : B.natDegree ≤ M - 6 + e := by
    have h1 := natDegree_add_le (C ell) (f * rowPoly v 3)
    rw [natDegree_C] at h1
    have h2 := natDegree_mul_le (p := f) (q := rowPoly v 3)
    have h3 := rowDegree v 3
    have hBeq : B = C ell + f * rowPoly v 3 := rfl
    rw [hBeq]
    dsimp only [M, e]
    omega
  have h2deg : (2 : k[X]).natDegree = 0 := natDegree_ofNat 2
  have hdeg_mul_le : ∀ p q : k[X], (p * q).natDegree ≤ p.natDegree + q.natDegree :=
    fun p q => natDegree_mul_le
  have hf' : (Polynomial.derivative f).natDegree ≤ e - 1 := by
    have := natDegree_derivative_le f; omega
  have hwA : (wA f B).natDegree ≤ M - 7 + 2 * e := by
    unfold wA
    have h1 : (f * Polynomial.derivative B).natDegree ≤ e + (B.natDegree - 1) :=
      (natDegree_mul_le).trans (Nat.add_le_add_left (natDegree_derivative_le B) _)
    have h2 : (C (4 : k)⁻¹ * Polynomial.derivative f * B).natDegree ≤ (e - 1) + B.natDegree := by
      refine (natDegree_mul_le).trans (Nat.add_le_add_right ?_ _)
      exact (natDegree_C_mul_le _ _).trans hf'
    exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  have hwB : (wB f C₂).natDegree ≤ M - 7 + e := by
    unfold wB
    have h1 : (f * Polynomial.derivative C₂).natDegree ≤ e + (C₂.natDegree - 1) :=
      (natDegree_mul_le).trans (Nat.add_le_add_left (natDegree_derivative_le C₂) _)
    have h2 : (C (2 * (4 : k)⁻¹) * Polynomial.derivative f * C₂).natDegree ≤
        (e - 1) + C₂.natDegree := by
      refine (natDegree_mul_le).trans (Nat.add_le_add_right ?_ _)
      exact (natDegree_C_mul_le _ _).trans hf'
    exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  have hwC : (wC f D).natDegree ≤ M - 7 + e := by
    unfold wC
    have h1 : (f * Polynomial.derivative D).natDegree ≤ e + (D.natDegree - 1) :=
      (natDegree_mul_le).trans (Nat.add_le_add_left (natDegree_derivative_le D) _)
    have h2 : (C (3 * (4 : k)⁻¹) * Polynomial.derivative f * D).natDegree ≤
        (e - 1) + D.natDegree := by
      refine (natDegree_mul_le).trans (Nat.add_le_add_right ?_ _)
      exact (natDegree_C_mul_le _ _).trans hf'
    exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  have hwD : (wD A).natDegree ≤ M - 1 := by
    unfold wD
    have := natDegree_derivative_le A; omega
  have hE : (evenPart f A B C₂ D).natDegree ≤ 2 * M := by
    unfold evenPart
    have h1 : (A ^ 2).natDegree ≤ 2 * M := (natDegree_pow_le).trans (by omega)
    have h2 : (C₂ ^ 2).natDegree ≤ 2 * (M - 6) := (natDegree_pow_le).trans (by omega)
    have h3 : (2 * B * D).natDegree ≤ B.natDegree + D.natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_mul_le).trans (by rw [h2deg, zero_add])) _)
    have h4 : (f * (C₂ ^ 2 - 2 * B * D)).natDegree ≤ e + max (2 * (M - 6)) (B.natDegree + D.natDegree) :=
      (natDegree_mul_le).trans (Nat.add_le_add_left ((natDegree_sub_le _ _).trans (max_le_max h2 h3)) _)
    exact (natDegree_add_le _ _).trans (max_le h1 (by omega))
  have hO : (oddPart f A B C₂ D).natDegree ≤ 2 * M - 4 := by
    unfold oddPart
    have h1 : (2 * A * C₂).natDegree ≤ A.natDegree + C₂.natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_mul_le).trans (by rw [h2deg, zero_add])) _)
    have h2 : (B ^ 2).natDegree ≤ 2 * B.natDegree := natDegree_pow_le
    have h3 : (f * D ^ 2).natDegree ≤ e + 2 * D.natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_left natDegree_pow_le _)
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le (by omega) (by omega))) (by omega))
  have hED : (evenPartD f A B C₂ D (wA f B) (wB f C₂) (wC f D) (wD A)).natDegree ≤
      2 * M - 7 + 2 * e := by
    unfold evenPartD
    have t1 : (2 * A * wA f B).natDegree ≤ A.natDegree + (wA f B).natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_mul_le).trans (by rw [h2deg, zero_add])) _)
    have t2 : (2 * C₂ * wC f D).natDegree ≤ C₂.natDegree + (wC f D).natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_mul_le).trans (by rw [h2deg, zero_add])) _)
    have t3 : (2 * B * wD A).natDegree ≤ B.natDegree + (wD A).natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_mul_le).trans (by rw [h2deg, zero_add])) _)
    have t4 : (2 * wB f C₂ * D).natDegree ≤ (wB f C₂).natDegree + D.natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_mul_le).trans (by rw [h2deg, zero_add])) _)
    have t234 : (2 * C₂ * wC f D - 2 * B * wD A - 2 * wB f C₂ * D).natDegree ≤ 2 * M - 7 + e :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le (by omega) (by omega))) (by omega))
    have tf : (f * (2 * C₂ * wC f D - 2 * B * wD A - 2 * wB f C₂ * D)).natDegree ≤ 2 * M - 7 + 2 * e :=
      (natDegree_mul_le).trans (by omega)
    exact (natDegree_add_le _ _).trans (max_le (by omega) tf)
  have hOD : (oddPartD f A B C₂ D (wA f B) (wB f C₂) (wC f D) (wD A)).natDegree ≤
      2 * M - 7 + e := by
    unfold oddPartD
    have t1 : (2 * A * wC f D).natDegree ≤ A.natDegree + (wC f D).natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_mul_le).trans (by rw [h2deg, zero_add])) _)
    have t2 : (2 * wA f B * C₂).natDegree ≤ (wA f B).natDegree + C₂.natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_mul_le).trans (by rw [h2deg, zero_add])) _)
    have t3 : (2 * B * wB f C₂).natDegree ≤ B.natDegree + (wB f C₂).natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_mul_le).trans (by rw [h2deg, zero_add])) _)
    have t4 : (2 * f * D * wD A).natDegree ≤ e + D.natDegree + (wD A).natDegree := by
      refine (natDegree_mul_le).trans (Nat.add_le_add_right ?_ _)
      refine (natDegree_mul_le).trans (Nat.add_le_add_right ?_ _)
      exact (natDegree_mul_le).trans (by rw [h2deg, zero_add])
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega)))
      (by omega))
  have hterm1 : (2 * evenPart f A B C₂ D * evenPartD f A B C₂ D (wA f B) (wB f C₂) (wC f D) (wD A)).natDegree ≤
      4 * M - 7 + 2 * e := by
    refine (natDegree_mul_le).trans ?_
    have h2E : (2 * evenPart f A B C₂ D).natDegree ≤ 2 * M :=
      (natDegree_mul_le).trans (by rw [h2deg, zero_add]; exact hE)
    omega
  have hterm2 : (2 * f * oddPart f A B C₂ D * oddPartD f A B C₂ D (wA f B) (wB f C₂) (wC f D) (wD A)).natDegree ≤
      4 * M - 11 + 2 * e := by
    refine (natDegree_mul_le).trans ?_
    have h2fO : (2 * f * oddPart f A B C₂ D).natDegree ≤ e + (2 * M - 4) := by
      refine (natDegree_mul_le).trans (Nat.add_le_add ?_ hO)
      exact (natDegree_mul_le).trans (by rw [h2deg, zero_add])
    omega
  have hS_bound : (diffNum f A B C₂ D).natDegree ≤ 4 * M - 7 + 2 * e := by
    unfold diffNum normPolyD
    exact (natDegree_sub_le _ _).trans (max_le hterm1 (by omega))
  have hf_pos : 0 < f.natDegree := Nat.lt_of_lt_of_le (by decide : 0 < 3) hl
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hf_pos; exact lt_irrefl 0 hf_pos
  have hR_deg : (pointNorm f ell v).natDegree = 4 * M := by
    have hnd := norm_degree hf_pos hu ell v
    calc
      (pointNorm f ell v).natDegree = d + (3 * d + 256) := hnd
      _ = 4 * M := by dsimp only [M]; omega
  have hR_ne : pointNorm f ell v ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hR_deg
    have : 4 * M = 0 := hR_deg.symm
    dsimp only [M] at this; omega
  have hmul_deg : (f * pointNorm f ell v).natDegree = e + 4 * M := by
    rw [natDegree_mul hf_ne hR_ne, hR_deg]
  rw [hmul_deg]
  exact Nat.le_trans (Nat.add_le_add_right hS_bound 2) (by dsimp only [e, M] at *; omega)

lemma polyRes_diffNum_at_norm_root [IsAlgClosed k] {f A B C₂ D : k[X]} {a : k}
    (h4 : (4 : k) ≠ 0) (ha : f.eval a ≠ 0)
    (hR_ne : normPoly f A B C₂ D ≠ 0) :
    let H := cubicPoly A B C₂ D
    polyRes (diffNum f A B C₂ D) (f * normPoly f A B C₂ D) a =
      ∑ b ∈ fibreRoots f a,
        ((((H.map (branchTranslate a)).eval (qBranch f a b)).order.toNat : k) * b⁻¹) := by
  intro H
  have hr_ne : (model f).resultant H ≠ 0 := by
    rw [model_resultant_cubic]; exact hR_ne
  have hfour : (fibreRoots f a).card = 4 := roots_four h4 ha
  obtain ⟨b₀, hb₀⟩ := card_pos.mp (by omega : 0 < (fibreRoots f a).card)
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0; have := mem_fibreRoots.mp hb₀; rw [h0] at this; exact ha (by simpa using this.symm)
  have hdeg2 : (X ^ 2 + 1 : k[X]).degree ≠ 0 := by
    have hnd : (X ^ 2 + 1 : k[X]).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree (by intro h; simp [h] at hnd), hnd]
    decide
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : k[X]) hdeg2
  have hi2 : i ^ 2 = -1 := by
    rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one, add_eq_zero_iff_eq_neg] at hi
    exact hi
  have hi4 : i ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hi2]; ring
  have h2ne : (2 : k) ≠ 0 := by
    intro h2; apply h4; rw [show (4 : k) = 2 * 2 by ring, h2, zero_mul]
  have hine : i ≠ 0 := by intro h0; rw [h0] at hi2; norm_num at hi2
  have hmem1 : -b₀ ∈ fibreRoots f a := by
    rw [mem_fibreRoots, show (-b₀) ^ 4 = b₀ ^ 4 by ring]
    exact mem_fibreRoots.mp hb₀
  have hmem2 : i * b₀ ∈ fibreRoots f a := by
    rw [mem_fibreRoots, mul_pow, hi4, one_mul]
    exact mem_fibreRoots.mp hb₀
  have hmem3 : -(i * b₀) ∈ fibreRoots f a := by
    rw [mem_fibreRoots, show (-(i * b₀)) ^ 4 = i ^ 4 * b₀ ^ 4 by ring, hi4, one_mul]
    exact mem_fibreRoots.mp hb₀
  have hne01 : b₀ ≠ -b₀ := by
    intro h; apply h2ne
    have h2b : 2 * b₀ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2b).resolve_right hb₀_ne
  have hi_ne_one : i ≠ 1 := by
    intro h; rw [h, one_pow] at hi2; apply h2ne; linear_combination hi2
  have hi_ne_neg_one : i ≠ -1 := by
    intro h; rw [h] at hi2; apply h2ne; linear_combination hi2
  have hne02 : b₀ ≠ i * b₀ := fun h => hi_ne_one (mul_right_cancel₀ hb₀_ne (by simpa using h.symm))
  have hne03 : b₀ ≠ -(i * b₀) := fun h =>
    hi_ne_neg_one (mul_right_cancel₀ hb₀_ne (by linear_combination h))
  have hne12 : -b₀ ≠ i * b₀ := fun h =>
    hi_ne_neg_one (mul_right_cancel₀ hb₀_ne (by linear_combination h.symm))
  have hne13 : -b₀ ≠ -(i * b₀) := fun h =>
    hi_ne_one (mul_right_cancel₀ hb₀_ne (by linear_combination h))
  have hne23 : i * b₀ ≠ -(i * b₀) := by
    intro h
    have : 2 * (i * b₀) = 0 := by linear_combination h
    exact absurd ((mul_eq_zero.mp this).resolve_left h2ne) (mul_ne_zero hine hb₀_ne)
  let S4 : Finset k := {b₀, -b₀, i * b₀, -(i * b₀)}
  have hS4_card : S4.card = 4 := by
    simp [S4, hne01, hne02, hne03, hne12, hne13, hne23]
  have hS4_eq : fibreRoots f a = S4 := by
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [hfour, hS4_card])
    intro x hx
    simp only [S4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hb₀
    · exact hmem1
    · exact hmem2
    · exact hmem3
  let y₀ := qBranch f a b₀
  have hy₀4 : y₀ ^ 4 = branchTranslate a f := qBranch_pow_four h4 ha hb₀
  have hy₀c : PowerSeries.constantCoeff y₀ = b₀ := qBranch_constantCoeff h4 ha hb₀
  have hci2 : (PowerSeries.C i : PowerSeries k) ^ 2 = -1 := by
    rw [← map_pow, hi2, map_neg, map_one]
  have hci4 : (PowerSeries.C i : PowerSeries k) ^ 4 = 1 := by
    rw [← map_pow, hi4, map_one]
  have hbr1 : qBranch f a (-b₀) = -y₀ := by
    symm; refine qBranch_eq_of_spec h4 ha hmem1 ?_ ?_
    · rw [map_neg, hy₀c]
    · simp only [model, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
        eval_sub, eval_pow, eval_X, eval_C]
      rw [show (-y₀) ^ 4 = y₀ ^ 4 by ring, hy₀4, sub_self]
  have hbr2 : qBranch f a (i * b₀) = PowerSeries.C i * y₀ := by
    symm; refine qBranch_eq_of_spec h4 ha hmem2 ?_ ?_
    · rw [map_mul, PowerSeries.constantCoeff_C, hy₀c]
    · simp only [model, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
        eval_sub, eval_pow, eval_X, eval_C]
      rw [mul_pow, hci4, one_mul, hy₀4, sub_self]
  have hbr3 : qBranch f a (-(i * b₀)) = -(PowerSeries.C i * y₀) := by
    symm; refine qBranch_eq_of_spec h4 ha hmem3 ?_ ?_
    · rw [map_neg, map_mul, PowerSeries.constantCoeff_C, hy₀c]
    · simp only [model, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
        eval_sub, eval_pow, eval_X, eval_C]
      rw [show (-(PowerSeries.C i * y₀)) ^ 4 = (PowerSeries.C i) ^ 4 * y₀ ^ 4 by ring,
        hci4, one_mul, hy₀4, sub_self]
  let W := cubicPoly (wA f B) (wB f C₂) (wC f D) (wD A)
  let hh := fun s : PowerSeries k => (H.map (branchTranslate a)).eval s
  let ww := fun s : PowerSeries k => (W.map (branchTranslate a)).eval s
  have hhh : ∀ s, hh s = branchTranslate a A + branchTranslate a B * s +
      branchTranslate a C₂ * s ^ 2 + branchTranslate a D * s ^ 3 := fun s => by
    simp [hh, H, cubicPoly]
  have hww : ∀ s, ww s = branchTranslate a (wA f B) + branchTranslate a (wB f C₂) * s +
      branchTranslate a (wC f D) * s ^ 2 + branchTranslate a (wD A) * s ^ 3 := fun s => by
    simp [ww, W, cubicPoly]
  have hR_ps : branchTranslate a (normPoly f A B C₂ D) =
      hh y₀ * hh (-y₀) * (hh (PowerSeries.C i * y₀) * hh (-(PowerSeries.C i * y₀))) := by
    have hq := quartic_norm_factor (branchTranslate a A) (branchTranslate a B)
      (branchTranslate a C₂) (branchTranslate a D) y₀ (PowerSeries.C i) hci2
    dsimp only at hq
    rw [hhh, hhh, hhh, hhh, hq, hy₀4]
    have h2bt : branchTranslate a (2 : k[X]) = (2 : PowerSeries k) := by
      rw [show (2 : k[X]) = 1 + 1 by ring, map_add, map_one]; ring
    simp [normPoly, evenPart, oddPart, h2bt]
  have hS_ps : branchTranslate a (diffNum f A B C₂ D) =
      ww y₀ * (hh (-y₀) * hh (PowerSeries.C i * y₀) * hh (-(PowerSeries.C i * y₀))) +
      ww (-y₀) * (hh y₀ * hh (PowerSeries.C i * y₀) * hh (-(PowerSeries.C i * y₀))) +
      ww (PowerSeries.C i * y₀) * (hh y₀ * hh (-y₀) * hh (-(PowerSeries.C i * y₀))) +
      ww (-(PowerSeries.C i * y₀)) * (hh y₀ * hh (-y₀) * hh (PowerSeries.C i * y₀)) := by
    have hqd := quartic_normDeriv_factor (branchTranslate a A) (branchTranslate a B)
      (branchTranslate a C₂) (branchTranslate a D)
      (branchTranslate a (wA f B)) (branchTranslate a (wB f C₂))
      (branchTranslate a (wC f D)) (branchTranslate a (wD A)) y₀ (PowerSeries.C i) hci2
    dsimp only at hqd
    rw [hhh, hhh, hhh, hhh, hww, hww, hww, hww, hqd, hy₀4]
    have h2bt : branchTranslate a (2 : k[X]) = (2 : PowerSeries k) := by
      rw [show (2 : k[X]) = 1 + 1 by ring, map_add, map_one]; ring
    simp [diffNum, normPolyD, evenPart, oddPart, evenPartD, oddPartD, h2bt]
  have hlink : ∀ b ∈ fibreRoots f a,
      (qBranch f a b) ^ 3 * PowerSeries.derivative (hh (qBranch f a b)) = ww (qBranch f a b) :=
    fun b hb => branch_derivative_link h4 ha hb
  have hh_ne : ∀ b ∈ fibreRoots f a, hh (qBranch f a b) ≠ 0 :=
    fun b hb => qBranch_eval_ne_zero h4 ha hb H hr_ne
  have hy_ne : ∀ b ∈ fibreRoots f a, qBranch f a b ≠ 0 := by
    intro b hb h0
    have hc := qBranch_constantCoeff h4 ha hb
    rw [h0, map_zero] at hc
    have h4b := mem_fibreRoots.mp hb
    rw [← hc] at h4b
    exact ha (by simpa using h4b.symm)
  have hcoe_ne : ∀ s : PowerSeries k, s ≠ 0 → ((s : PowerSeries k) : LaurentSeries k) ≠ 0 :=
    fun s hs h0 => hs (ofPowerSeries_inj (by simpa using h0))
  have hterm_eq : ∀ b ∈ fibreRoots f a,
      ((ww (qBranch f a b) : PowerSeries k) : LaurentSeries k) /
        (((branchTranslate a f : PowerSeries k) : LaurentSeries k) *
          ((hh (qBranch f a b) : PowerSeries k) : LaurentSeries k)) =
      ((PowerSeries.derivative (hh (qBranch f a b)) : PowerSeries k) : LaurentSeries k) /
        (((qBranch f a b * hh (qBranch f a b) : PowerSeries k) : LaurentSeries k)) := by
    intro b hb
    have h4eq : branchTranslate a f = (qBranch f a b) ^ 4 := (qBranch_pow_four h4 ha hb).symm
    have hl := hlink b hb
    have hyne' := hcoe_ne _ (hy_ne b hb)
    have hhne' := hcoe_ne _ (hh_ne b hb)
    rw [h4eq, ← hl]
    simp only [PowerSeries.coe_mul, PowerSeries.coe_pow]
    field_simp [hyne', hhne']
  have hfrac :
      ((branchTranslate a (diffNum f A B C₂ D) : PowerSeries k) : LaurentSeries k) /
        ((branchTranslate a (f * normPoly f A B C₂ D) : PowerSeries k) : LaurentSeries k) =
      ((ww (qBranch f a b₀) : PowerSeries k) : LaurentSeries k) /
        (((branchTranslate a f : PowerSeries k) : LaurentSeries k) *
          ((hh (qBranch f a b₀) : PowerSeries k) : LaurentSeries k)) +
      ((ww (qBranch f a (-b₀)) : PowerSeries k) : LaurentSeries k) /
        (((branchTranslate a f : PowerSeries k) : LaurentSeries k) *
          ((hh (qBranch f a (-b₀)) : PowerSeries k) : LaurentSeries k)) +
      ((ww (qBranch f a (i * b₀)) : PowerSeries k) : LaurentSeries k) /
        (((branchTranslate a f : PowerSeries k) : LaurentSeries k) *
          ((hh (qBranch f a (i * b₀)) : PowerSeries k) : LaurentSeries k)) +
      ((ww (qBranch f a (-(i * b₀))) : PowerSeries k) : LaurentSeries k) /
        (((branchTranslate a f : PowerSeries k) : LaurentSeries k) *
          ((hh (qBranch f a (-(i * b₀))) : PowerSeries k) : LaurentSeries k)) := by
    rw [map_mul, hR_ps, hS_ps, hbr1, hbr2, hbr3]
    change ((ww y₀ * (hh (-y₀) * hh (PowerSeries.C i * y₀) * hh (-(PowerSeries.C i * y₀))) +
        ww (-y₀) * (hh y₀ * hh (PowerSeries.C i * y₀) * hh (-(PowerSeries.C i * y₀))) +
        ww (PowerSeries.C i * y₀) * (hh y₀ * hh (-y₀) * hh (-(PowerSeries.C i * y₀))) +
        ww (-(PowerSeries.C i * y₀)) * (hh y₀ * hh (-y₀) * hh (PowerSeries.C i * y₀)) : PowerSeries k) :
        LaurentSeries k) /
      ((branchTranslate a f * (hh y₀ * hh (-y₀) * (hh (PowerSeries.C i * y₀) *
          hh (-(PowerSeries.C i * y₀)))) : PowerSeries k) : LaurentSeries k) =
      ((ww y₀ : PowerSeries k) : LaurentSeries k) /
        (((branchTranslate a f : PowerSeries k) : LaurentSeries k) *
          ((hh y₀ : PowerSeries k) : LaurentSeries k)) +
      ((ww (-y₀) : PowerSeries k) : LaurentSeries k) /
        (((branchTranslate a f : PowerSeries k) : LaurentSeries k) *
          ((hh (-y₀) : PowerSeries k) : LaurentSeries k)) +
      ((ww (PowerSeries.C i * y₀) : PowerSeries k) : LaurentSeries k) /
        (((branchTranslate a f : PowerSeries k) : LaurentSeries k) *
          ((hh (PowerSeries.C i * y₀) : PowerSeries k) : LaurentSeries k)) +
      ((ww (-(PowerSeries.C i * y₀)) : PowerSeries k) : LaurentSeries k) /
        (((branchTranslate a f : PowerSeries k) : LaurentSeries k) *
          ((hh (-(PowerSeries.C i * y₀)) : PowerSeries k) : LaurentSeries k))
    have hfne' : ((branchTranslate a f : PowerSeries k) : LaurentSeries k) ≠ 0 := by
      apply hcoe_ne
      intro h0
      have := congrArg PowerSeries.constantCoeff h0
      rw [constantCoeff_branchTranslate, map_zero] at this
      exact ha this
    have h0ne : ((hh y₀ : PowerSeries k) : LaurentSeries k) ≠ 0 := hcoe_ne _ (hh_ne b₀ hb₀)
    have h1ne : ((hh (-y₀) : PowerSeries k) : LaurentSeries k) ≠ 0 := by
      rw [← hbr1]; exact hcoe_ne _ (hh_ne _ hmem1)
    have h2ne' : ((hh (PowerSeries.C i * y₀) : PowerSeries k) : LaurentSeries k) ≠ 0 := by
      rw [← hbr2]; exact hcoe_ne _ (hh_ne _ hmem2)
    have h3ne : ((hh (-(PowerSeries.C i * y₀)) : PowerSeries k) : LaurentSeries k) ≠ 0 := by
      rw [← hbr3]; exact hcoe_ne _ (hh_ne _ hmem3)
    simp only [PowerSeries.coe_add, PowerSeries.coe_mul]
    field_simp [hfne', h0ne, h1ne, h2ne', h3ne]
  unfold polyRes
  rw [hfrac, hterm_eq b₀ hb₀, hterm_eq (-b₀) hmem1, hterm_eq (i * b₀) hmem2,
    hterm_eq (-(i * b₀)) hmem3]
  simp only [HahnSeries.coeff_add]
  have hres_b : ∀ b ∈ fibreRoots f a,
      (((PowerSeries.derivative (hh (qBranch f a b)) : PowerSeries k) : LaurentSeries k) /
        (((qBranch f a b * hh (qBranch f a b) : PowerSeries k) : LaurentSeries k))).coeff (-1) =
      ((hh (qBranch f a b)).order.toNat : k) * b⁻¹ := by
    intro b hb
    have hbne : b ≠ 0 := by
      intro h0; have := mem_fibreRoots.mp hb; rw [h0] at this; exact ha (by simpa using this.symm)
    exact res_inv_branch_logDeriv (qBranch_constantCoeff h4 ha hb) hbne (hh_ne b hb)
  rw [hres_b b₀ hb₀, hres_b (-b₀) hmem1, hres_b (i * b₀) hmem2, hres_b (-(i * b₀)) hmem3]
  rw [hS4_eq]
  simp [S4, hne01, hne02, hne03, hne12, hne13, hne23, hh]
  ring

theorem zeroCycle_inv_sum {q : ℕ} [Fact q.Prime] (h3 : 3 < q)
    {G : (ZMod q)[X]} {b : ZMod q} (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4)
    (hs : G.Separable) (hb : b ≠ 0) {d : ℕ}
    {t0 ell0 : ZMod q} (hell : (G.natDegree : ZMod q) * ell0 = -t0)
    (v : Params q d) :
    ((zeroCycle G b hb ell0 v).map (fun x => x.val.2⁻¹)).sum =
      algebraMap (ZMod q) (Clo q) t0 := by
  let ι := algebraMap (ZMod q) (Clo q)
  let f := curveF G b
  let ell := ι ell0
  let vbar := mapBox ι v
  let A := pA f vbar
  let B := pB f ell vbar
  let C₂ := rowPoly vbar 0
  let D := rowPoly vbar 1
  let H := secH G b ell0 v
  let R := secNorm G b ell0 v
  let S := diffNum f A B C₂ D
  have h4 : (4 : Clo q) ≠ 0 := clo_four_ne_zero h3
  have hf_deg : f.natDegree = G.natDegree := curveF_natDegree hb
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hf_deg; omega
  have hR_ne : R ≠ 0 := secNorm_ne_zero hb hl hu ell0 v
  have hf_sep : f.Separable := by
    have hbase : (baseF G b).Separable := by
      unfold baseF Separable
      rw [derivative_mul, derivative_C, zero_mul, zero_add]
      obtain ⟨u, w, huw⟩ := hs
      refine ⟨C b * u, C b * w, ?_⟩
      calc
        C b * u * (C b⁻¹ * G) + C b * w * (C b⁻¹ * Polynomial.derivative G)
            = C (b * b⁻¹) * (u * G + w * Polynomial.derivative G) := by
              rw [map_mul]; ring
        _ = 1 := by rw [mul_inv_cancel₀ hb, map_one, huw, mul_one]
    exact hbase.map
  have hdeg_S : S = 0 ∨ S.natDegree + 2 ≤ (f * R).natDegree :=
    diffNum_degree_bound (by omega) (by omega) ell vbar
  have hzero := sum_polyRes_eq_zero (mul_ne_zero hf_ne hR_ne) hdeg_S
  have hroots_union : (f * R).roots.toFinset = f.roots.toFinset ∪ R.roots.toFinset := by
    rw [roots_mul (mul_ne_zero hf_ne hR_ne), Multiset.toFinset_add]
  have hdisj : Disjoint f.roots.toFinset R.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro a haf haR
    have hfa0 : f.eval a = 0 := (mem_roots hf_ne).mp (Multiset.mem_toFinset.mp haf)
    exact secNorm_root_eval_ne_zero ell0 v haR hfa0
  rw [hroots_union, sum_union hdisj] at hzero
  have hsum_f : ∑ a ∈ f.roots.toFinset, polyRes S (f * R) a = -(ι t0) := by
    have hterm : ∀ a ∈ f.roots.toFinset, polyRes S (f * R) a = ell := by
      intro a haf
      have hfa0 : f.eval a = 0 := (mem_roots hf_ne).mp (Multiset.mem_toFinset.mp haf)
      have hfa' : (Polynomial.derivative f).eval a ≠ 0 := by
        intro h0
        have hcop := hf_sep
        rw [Separable] at hcop
        obtain ⟨u, w, huw⟩ := hcop
        have hev := congrArg (Polynomial.eval a) huw
        simp [hfa0, h0] at hev
      have hRa : R.eval a = 1 := norm_avoids_zero ell vbar hfa0
      have hAa : A.eval a = 1 := by
        simp only [A, pA, eval_add, eval_sub, eval_mul, eval_one,
          eval_mod_eq_self_of_root hfa0, hfa0]
        ring
      have hBa : B.eval a = ell := by
        simp [B, pB, hfa0]
      rw [polyRes_simple_root hfa0 hfa' (by rw [hRa]; exact one_ne_zero),
        diffNum_eval_root h4 hfa0 hAa, hBa, hRa, mul_one, mul_div_cancel_left₀ _ hfa']
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    have hcard : f.roots.toFinset.card = G.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hf_sep),
        (IsAlgClosed.splits f).natDegree_eq_card_roots.symm, hf_deg]
    rw [hcard]
    have hmap := congrArg ι hell
    simpa [ι, ell] using hmap
  have hsum_R : ∑ a ∈ R.roots.toFinset, polyRes S (f * R) a =
      ((zeroCycle G b hb ell0 v).map (fun x => x.val.2⁻¹)).sum := by
    have hmap_sum : ∀ {α : Type} (s : Finset α) (g : α → Multiset (Point G b)),
        ((∑ x ∈ s, g x).map (fun x => x.val.2⁻¹)).sum =
          ∑ x ∈ s, ((g x).map (fun x => x.val.2⁻¹)).sum := by
      intro α s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih => rw [sum_insert hx, Multiset.map_add, Multiset.sum_add, ih, sum_insert hx]
    unfold zeroCycle
    rw [hmap_sum]
    refine sum_congr rfl fun a haR => ?_
    have ha : f.eval a ≠ 0 := secNorm_root_eval_ne_zero ell0 v haR
    rw [dite_eq_left ha, hmap_sum]
    change polyRes (diffNum f A B C₂ D) (f * normPoly f A B C₂ D) a = _
    rw [polyRes_diffNum_at_norm_root h4 ha hR_ne]
    rw [← sum_attach (fibreRoots f a)]
    refine sum_congr rfl fun y _ => ?_
    simp only [ptOrd, secH, sectionPoly, mkPoint, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_eq_mul]
    rfl
  rw [hsum_f, hsum_R] at hzero
  linear_combination hzero

end NormDerivative

end SunLow
