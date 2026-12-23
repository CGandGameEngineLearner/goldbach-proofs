import Mathlib
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Hartley
import Conjectures.Bsd.ClosureShaSeed01.GaloisAmbient
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Goldbach.BsdClosurePlaceClearP
import Conjectures.Goldbach.BsdClosurePlaceWeakSingle
import Conjectures.Goldbach.BsdClosurePlaceApiDifflog

namespace ClosureShaWildFinitePeriodCodingStageAux

open NumberField Module
open OAI.NumberTheory.RankCircuits

private lemma place_fin_abs_eq_iff {K : Type*} [Field K] {p : Nat.Primes}
    (v w : FinEmb K p) :
    (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, w⟩).abs =
      (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, v⟩).abs ↔
    ∀ t : K, ‖w t‖ = ‖v t‖ := by
  constructor
  · intro h t
    exact congrArg (fun a : AbsoluteValue K ℝ => a t) h
  · intro h
    ext t
    exact h t

private lemma stable_target_aux {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} [Fact p.val.Prime] {y : K}
    (hy : ∀ x : NumberField.RingOfIntegers K,
      ‖(Algebra.trace ℚ K ((x : K) * y) : Cp p)‖ ≤ 1)
    (hne : y ≠ 0) (v : FinEmb K p) (z : ℚ)
    (hz : ‖(z : Cp p)‖ ≤ ‖v y‖) :
    ‖(Module.finrank ℚ K : Cp p) * (z : Cp p)‖ ≤ 1 := by
  classical
  have hp (w : FinEmb K p) : 0 < ‖w y‖ :=
    norm_pos_iff.mpr ((map_ne_zero w).mpr hne)
  let x : K := (z : K) / y
  have hx : ‖v x‖ ≤ 1 := by
    rwa [show v x = (z : Cp p) / v y by simp [x], norm_div, div_le_one (hp v)]
  obtain ⟨t, h, h'⟩ := Conjectures.Goldbach.BsdClosurePlaceWeakSingle (K := K) (p := p)
    (v := v) (x := x) hx (fun w => 1 / ‖w y‖) (fun w => one_div_pos.mpr (hp w))
  let stable : Subgroup Gal(K/ℚ) :=
    { carrier := {σ | ∀ x : K, ‖v (σ x)‖ = ‖v x‖}
      one_mem' := fun _ => rfl
      mul_mem' := fun {σ τ} h g x => (h (τ x)).trans (g x)
      inv_mem' := fun {σ} h x => by simpa using (h (σ⁻¹ x)).symm }
  have mem_stable (σ : Gal(K/ℚ)) :
      (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, v.comp σ⟩).abs =
        (Conjectures.Bsd.SeedPlace.Place.fin ⟨p, v⟩).abs ↔ σ ∈ stable := by
    rw [place_fin_abs_eq_iff v (v.comp σ)]
    rfl
  let f (σ : Gal(K/ℚ)) : Cp p := if σ ∈ stable then (z : Cp p) else 0
  have hb (σ : Gal(K/ℚ)) : ‖f σ - v (σ ((t : K) * y))‖ ≤ 1 := by
    let w : FinEmb K p := v.comp σ
    change ‖f σ - w ((t : K) * y)‖ ≤ 1
    rw [norm_sub_rev, map_mul]
    dsimp only [f]
    split_ifs with hσ
    · have he : w x * w y = (z : Cp p) := by
        rw [← map_mul, div_mul_cancel₀ _ hne, map_ratCast]
      rw [← he, ← sub_mul, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h w ((mem_stable σ).mpr hσ)).le
    · rw [sub_zero, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h' w (fun habs => hσ ((mem_stable σ).mp habs))).le
  have ha : ‖∑ σ : Gal(K/ℚ), v (σ ((t : K) * y))‖ ≤ 1 := by
    have heq : (∑ σ : Gal(K/ℚ), v (σ ((t : K) * y))) =
        (Algebra.trace ℚ K ((t : K) * y) : Cp p) := by
      rw [← map_sum v, ← trace_eq_sum_automorphisms ((t : K) * y)]
      exact map_ratCast v (Algebra.trace ℚ K ((t : K) * y))
    rw [heq]
    exact hy t
  have hsum : ‖∑ σ : Gal(K/ℚ), f σ‖ ≤ 1 := by
    have hsub : ‖(∑ σ : Gal(K/ℚ), f σ) -
        (∑ σ : Gal(K/ℚ), v (σ ((t : K) * y)))‖ ≤ 1 := by
      rw [← Finset.sum_sub_distrib]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        (fun σ _ => hb σ)
    have h := IsUltrametricDist.norm_add_le_max
      ((∑ σ : Gal(K/ℚ), f σ) - (∑ σ : Gal(K/ℚ), v (σ ((t : K) * y))))
      (∑ σ : Gal(K/ℚ), v (σ ((t : K) * y)))
    rw [sub_add_cancel] at h
    exact h.trans (max_le hsub ha)
  have he : (∑ σ : Gal(K/ℚ), f σ) = (Nat.card stable : Cp p) * (z : Cp p) := by
    simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
    congr 2
    exact (Fintype.card_subtype _).symm
  obtain ⟨n, hn⟩ := stable.card_subgroup_dvd_card
  rw [← IsGalois.card_aut_eq_finrank (F := ℚ) (E := K)]
  rw [hn, Nat.cast_mul]
  rw [show ((Nat.card stable : ℕ) : Cp p) * (n : Cp p) * (z : Cp p) =
      (n : Cp p) * (((Nat.card stable : ℕ) : Cp p) * (z : Cp p)) by ring]
  rw [norm_mul]
  calc ‖(n : Cp p)‖ * ‖((Nat.card stable : ℕ) : Cp p) * (z : Cp p)‖
      = ‖(n : Cp p)‖ * ‖∑ σ : Gal(K/ℚ), f σ‖ := by rw [← he]
    _ ≤ 1 * 1 := mul_le_mul (IsUltrametricDist.norm_natCast_le_one (Cp p) n) hsum
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma dual_bound_aux {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} [Fact p.val.Prime] {y : K}
    (hy : ∀ x : NumberField.RingOfIntegers K,
      ‖(Algebra.trace ℚ K ((x : K) * y) : Cp p)‖ ≤ 1) :
    ∀ v : FinEmb K p,
      ‖v (((p.val : ℚ) * (Module.finrank ℚ K : ℚ)) • y)‖ ≤ 1 := by
  intro v
  by_cases hne : y = 0
  · simp [hne]
  have hd : (Module.finrank ℚ K : Cp p) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hp : (p.val : Cp p) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [Rat.smul_def, map_mul, map_ratCast, norm_mul]
  by_contra! h
  have e := stable_target_aux (p := p) (y := y) hy hne v
    (((p.val : ℚ) * (Module.finrank ℚ K : ℚ))⁻¹) (by
      rw [Rat.cast_inv, norm_inv, inv_eq_one_div,
        div_le_iff₀' (by push_cast; exact norm_pos_iff.mpr (mul_ne_zero hp hd))]
      exact h.le)
  push_cast at e
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr hp)] at e
  have hp_lt : ‖(p.val : Cp p)‖ < 1 := by
    have h1 : (p.val : Cp p) = ((p.val : ℚ_[p.val]) : Cp p) :=
      (map_natCast (algebraMap ℚ_[p.val] (Cp p)) p.val).symm
    rw [h1, PadicComplex.norm_extends', Padic.norm_p]
    have hp1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
    exact inv_lt_one_of_one_lt₀ hp1
  exact (not_le_of_gt hp_lt) e

end ClosureShaWildFinitePeriodCodingStageAux

theorem Conjectures.Bsd.ClosureShaWildFinitePeriodCodingStage : (∀ (S : Finset Nat.Primes) (m : ℕ), m ≠ 0 →
  let F : Set OAI.NumberTheory.ShaFiniteness.Amb :=
    {L | ∃ hNF : NumberField L,
      letI : NumberField L := hNF;
      ∃ hG : IsGalois ℚ L,
      letI : IsGalois ℚ L := hG;
      Module.finrank ℚ L ≤ m ^ 6 ∧
      ∀ q : Nat.Primes, q ∉ S → ¬ q.val ∣ m →
        OAI.NumberTheory.RankCircuits.Unram L q};
  (∀ (K : Type) [Field K] [NumberField K]
    (p : Nat.Primes) [Fact p.val.Prime] (x : K),
    (∀ v : OAI.NumberTheory.RankCircuits.FinEmb K p,
      ‖v x‖ ≤ 1) →
    ∃ z : ℤ, ‖(z : OAI.NumberTheory.RankCircuits.Cp p)‖ = 1 ∧
      IsIntegral ℤ ((z : K) * x)) ∧
  (∀ (K : Type) [Field K] [NumberField K]
    (p : Nat.Primes) [Fact p.val.Prime]
    (v : OAI.NumberTheory.RankCircuits.FinEmb K p) (x : K)
    (r : OAI.NumberTheory.RankCircuits.FinEmb K p → ℝ),
    ‖v x‖ ≤ 1 → (∀ w, 0 < r w) →
    ∃ y : NumberField.RingOfIntegers K,
      (∀ w : OAI.NumberTheory.RankCircuits.FinEmb K p,
        (∀ t : K, ‖w t‖ = ‖v t‖) →
          ‖w (y : K) - w x‖ < r w) ∧
      (∀ w : OAI.NumberTheory.RankCircuits.FinEmb K p,
        ¬ (∀ t : K, ‖w t‖ = ‖v t‖) →
          ‖w (y : K)‖ < r w)) ∧
  (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) [Fact p.val.Prime] (y : K),
    (∀ x : NumberField.RingOfIntegers K,
      ‖(Algebra.trace ℚ K ((x : K) * y) :
        OAI.NumberTheory.RankCircuits.Cp p)‖ ≤ 1) →
    ∀ v : OAI.NumberTheory.RankCircuits.FinEmb K p,
      ‖v (((p.val : ℚ) * (Module.finrank ℚ K : ℚ)) • y)‖ ≤ 1) ∧
  (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) [Fact p.val.Prime],
    OAI.NumberTheory.RankCircuits.diffLog K p ≤
      Real.log (p.val : ℝ) -
        Real.log ‖(Module.finrank ℚ K : OAI.NumberTheory.RankCircuits.Cp p)‖) ∧
  (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    (∀ p : Nat.Primes, p ∉ S → ¬ p.val ∣ m →
      OAI.NumberTheory.RankCircuits.Unram K p) →
    OAI.NumberTheory.RankCircuits.rdLog K ≤
      Real.log (Module.finrank ℚ K : ℝ) + (∑ p ∈ S, Real.log (p.val : ℝ)) +
        Real.log (m : ℝ)) ∧
  (F.Finite ∧
    ∀ (A : Type) [Finite A],
      {f : OAI.NumberTheory.ShaFiniteness.AutC → A |
        ∃ L : OAI.NumberTheory.ShaFiniteness.Amb, L ∈ F ∧
          ∀ g h : OAI.NumberTheory.ShaFiniteness.AutC,
            OAI.NumberTheory.ShaFiniteness.embC L g =
              OAI.NumberTheory.ShaFiniteness.embC L h → f g = f h}.Finite)) := by
  classical
  intro S m hm
  dsimp only
  set F : Set OAI.NumberTheory.ShaFiniteness.Amb :=
    {L | ∃ hNF : NumberField L,
      letI : NumberField L := hNF;
      ∃ hG : IsGalois ℚ L,
      letI : IsGalois ℚ L := hG;
      Module.finrank ℚ L ≤ m ^ 6 ∧
      ∀ q : Nat.Primes, q ∉ S → ¬ q.val ∣ m →
        OAI.NumberTheory.RankCircuits.Unram L q} with hFdef
  have h_clear : (∀ (K : Type) [Field K] [NumberField K]
      (p : Nat.Primes) [Fact p.val.Prime] (x : K),
      (∀ v : OAI.NumberTheory.RankCircuits.FinEmb K p,
        ‖v x‖ ≤ 1) →
      ∃ z : ℤ, ‖(z : OAI.NumberTheory.RankCircuits.Cp p)‖ = 1 ∧
        IsIntegral ℤ ((z : K) * x)) := by
    intro K _ _ p _ x hx
    exact Conjectures.Goldbach.BsdClosurePlaceClearP (K := K) (p := p) (x := x) hx
  have h_weak : (∀ (K : Type) [Field K] [NumberField K]
      (p : Nat.Primes) [Fact p.val.Prime]
      (v : OAI.NumberTheory.RankCircuits.FinEmb K p) (x : K)
      (r : OAI.NumberTheory.RankCircuits.FinEmb K p → ℝ),
      ‖v x‖ ≤ 1 → (∀ w, 0 < r w) →
      ∃ y : NumberField.RingOfIntegers K,
        (∀ w : OAI.NumberTheory.RankCircuits.FinEmb K p,
          (∀ t : K, ‖w t‖ = ‖v t‖) →
            ‖w (y : K) - w x‖ < r w) ∧
        (∀ w : OAI.NumberTheory.RankCircuits.FinEmb K p,
          ¬ (∀ t : K, ‖w t‖ = ‖v t‖) →
            ‖w (y : K)‖ < r w)) := by
    intro K _ _ p _ v x r hvx hr
    obtain ⟨y, h1, h2⟩ := Conjectures.Goldbach.BsdClosurePlaceWeakSingle (K := K) (p := p)
      (v := v) (x := x) hvx r hr
    refine ⟨y, ?_, ?_⟩
    · intro w hw
      exact h1 w ((ClosureShaWildFinitePeriodCodingStageAux.place_fin_abs_eq_iff v w).mpr hw)
    · intro w hw
      exact h2 w (fun h => hw ((ClosureShaWildFinitePeriodCodingStageAux.place_fin_abs_eq_iff v w).mp h))
  have h_dual : (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (p : Nat.Primes) [Fact p.val.Prime] (y : K),
      (∀ x : NumberField.RingOfIntegers K,
        ‖(Algebra.trace ℚ K ((x : K) * y) :
          OAI.NumberTheory.RankCircuits.Cp p)‖ ≤ 1) →
      ∀ v : OAI.NumberTheory.RankCircuits.FinEmb K p,
        ‖v (((p.val : ℚ) * (Module.finrank ℚ K : ℚ)) • y)‖ ≤ 1) := by
    intro K _ _ _ p _ y hy
    exact ClosureShaWildFinitePeriodCodingStageAux.dual_bound_aux (p := p) (y := y) hy
  have h_diff : (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (p : Nat.Primes) [Fact p.val.Prime],
      OAI.NumberTheory.RankCircuits.diffLog K p ≤
        Real.log (p.val : ℝ) -
          Real.log ‖(Module.finrank ℚ K : OAI.NumberTheory.RankCircuits.Cp p)‖) := by
    intro K _ _ _ p _
    exact (Conjectures.Goldbach.BsdClosurePlaceApiDifflog.{0, 0}).1 K p
  let Sm : Finset Nat.Primes :=
    m.primeFactors.attach.image
      (fun x => (⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩ : Nat.Primes))
  have h_rd : (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      (∀ p : Nat.Primes, p ∉ S → ¬ p.val ∣ m →
        OAI.NumberTheory.RankCircuits.Unram K p) →
      OAI.NumberTheory.RankCircuits.rdLog K ≤
        Real.log (Module.finrank ℚ K : ℝ) + (∑ p ∈ S, Real.log (p.val : ℝ)) +
          Real.log (m : ℝ)) := by
    intro K _ _ _ hK
    have hbase := (Conjectures.Goldbach.BsdClosurePlaceApiDifflog.{0, 0}).2 K (S ∪ Sm) (by
      intro q hq
      have hqS : q ∉ S := fun h => hq (Finset.mem_union_left _ h)
      have hqSm : q ∉ Sm := fun h => hq (Finset.mem_union_right _ h)
      exact hK q hqS (fun hdvd => hqSm (by
        dsimp [Sm]
        refine Finset.mem_image.mpr ⟨⟨q.val, Nat.mem_primeFactors.mpr ⟨q.property, hdvd, hm⟩⟩, ?_, ?_⟩
        · exact Finset.mem_attach m.primeFactors _
        · rfl)))
    have hbase' : OAI.NumberTheory.RankCircuits.rdLog K ≤
        Real.log (Module.finrank ℚ K : ℝ) + ∑ p ∈ S ∪ Sm, Real.log (p.val : ℝ) := hbase
    have hsumSm : (∑ p ∈ Sm, Real.log (p.val : ℝ)) =
        ∑ q ∈ m.primeFactors, Real.log (q : ℝ) := by
      calc (∑ p ∈ Sm, Real.log (p.val : ℝ))
          = ∑ x ∈ m.primeFactors.attach, Real.log ((x.1 : ℕ) : ℝ) := by
            dsimp only [Sm]
            exact Finset.sum_image (s := m.primeFactors.attach)
              (g := fun x : {x // x ∈ m.primeFactors} =>
                (⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩ : Nat.Primes))
              (f := fun p : Nat.Primes => Real.log (p.val : ℝ))
              (by intro x _ y _ h; exact Subtype.ext (congrArg (fun q : Nat.Primes => q.val) h))
        _ = ∑ q ∈ m.primeFactors, Real.log (q : ℝ) := by
            simpa using (Finset.sum_attach m.primeFactors (fun q : ℕ => Real.log (q : ℝ)))
    have hlog_le : (∑ q ∈ m.primeFactors, Real.log (q : ℝ)) ≤ Real.log (m : ℝ) := by
      have hprod_dvd : (∏ q ∈ m.primeFactors, q) ∣ m :=
        (Nat.prod_primeFactors_dvd_iff (n := m) (k := m) hm).mpr Finset.Subset.rfl
      have hprod_pos : 0 < ∏ q ∈ m.primeFactors, q :=
        Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
      have hprod_le : ∏ q ∈ m.primeFactors, q ≤ m :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hprod_dvd
      have hlogeq : Real.log ((∏ q ∈ m.primeFactors, q : ℕ) : ℝ) =
          ∑ q ∈ m.primeFactors, Real.log (q : ℝ) := by
        rw [Nat.cast_prod]
        exact Real.log_prod (fun q hq =>
          by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)
      rw [← hlogeq]
      apply Real.log_le_log
      · exact_mod_cast hprod_pos
      · exact_mod_cast hprod_le
    have hsum_union_le : (∑ p ∈ S ∪ Sm, Real.log (p.val : ℝ)) ≤
        (∑ p ∈ S, Real.log (p.val : ℝ)) + Real.log (m : ℝ) := by
      have hsplit : (∑ p ∈ S ∪ Sm, Real.log (p.val : ℝ)) =
          (∑ p ∈ S, Real.log (p.val : ℝ)) + ∑ p ∈ Sm \ S, Real.log (p.val : ℝ) := by
        rw [← Finset.union_sdiff_self_eq_union (s := S) (t := Sm),
          Finset.sum_union Finset.disjoint_sdiff]
      rw [hsplit]
      have hsub_sum : (∑ p ∈ Sm \ S, Real.log (p.val : ℝ)) ≤
          ∑ p ∈ Sm, Real.log (p.val : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        intro p _ _
        exact Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
      have htmp : (∑ p ∈ Sm, Real.log (p.val : ℝ)) ≤ Real.log (m : ℝ) := by
        rw [hsumSm]
        exact hlog_le
      linarith
    linarith [hbase', hsum_union_le]
  have hF_finite : F.Finite := by
    let Pnat : ℕ := ∏ p ∈ S, p.val
    let X : ℝ := (m : ℝ) ^ 6 * (Pnat : ℝ) * (m : ℝ)
    let N : ℕ := (m ^ 6 * Pnat * m) ^ (m ^ 6)
    have hm_nat : 0 < m := Nat.pos_of_ne_zero hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_nat
    have hPnatpos : 0 < Pnat := by
      dsimp only [Pnat]
      exact Finset.prod_pos (fun p _ => p.property.pos)
    have hPpos : (0 : ℝ) < (Pnat : ℝ) := by exact_mod_cast hPnatpos
    have hXpos : 0 < X := by
      dsimp only [X]
      exact mul_pos (mul_pos (pow_pos hm_pos 6) hPpos) hm_pos
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      dsimp only [N]
      have hbase : 0 < m ^ 6 * Pnat * m :=
        mul_pos (mul_pos (pow_pos hm_nat 6) hPnatpos) hm_nat
      exact_mod_cast pow_pos hbase (m ^ 6)
    have hPlog : Real.log (Pnat : ℝ) = ∑ p ∈ S, Real.log (p.val : ℝ) := by
      dsimp only [Pnat]
      rw [Nat.cast_prod]
      exact Real.log_prod (fun p _ => by exact_mod_cast p.property.ne_zero)
    let Sfin : Set {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K} :=
      {K | haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
        |NumberField.discr K| ≤ (N : ℤ)}
    have hSfin : Sfin.Finite := NumberField.finite_of_discr_bdd (A := ℂ) (N := N)
    have hFsub : F ⊆ Subtype.val '' Sfin := by
      intro L hL
      rcases hL with ⟨hNF, hG, hn, hunr⟩
      letI : NumberField L := hNF
      letI : IsGalois ℚ L := hG
      have hnR : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := by
        exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L))
      let B : ℝ := Real.log (Module.finrank ℚ L : ℝ) +
        ∑ p ∈ S, Real.log (p.val : ℝ) + Real.log (m : ℝ)
      have hlog := h_rd L hunr
      have h1 : Real.log |(NumberField.discr L : ℝ)| ≤
          (Module.finrank ℚ L : ℝ) * B := by
        have h := hlog
        rw [OAI.NumberTheory.RankCircuits.rdLog] at h
        rw [div_le_iff₀ hnR] at h
        simpa only [B, mul_comm] using h
      have hlog_le_m6 : Real.log (Module.finrank ℚ L : ℝ) ≤
          Real.log ((m : ℝ) ^ 6) := by
        apply Real.log_le_log hnR
        exact_mod_cast hn
      have hlogX : B ≤ Real.log X := by
        have hXeq : X = ((m : ℝ) ^ 6 * (Pnat : ℝ)) * (m : ℝ) := by
          simp only [X]
        rw [hXeq]
        have hbasepos : (0 : ℝ) < (m : ℝ) ^ 6 * (Pnat : ℝ) :=
          mul_pos (pow_pos hm_pos 6) hPpos
        rw [Real.log_mul hbasepos.ne' hm_pos.ne',
          Real.log_mul (pow_pos hm_pos 6).ne' hPpos.ne', Real.log_pow, hPlog]
        have hm6log := hlog_le_m6
        rw [Real.log_pow] at hm6log
        dsimp only [B]
        linarith
      have hBnonneg : 0 ≤ B := by
        have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by
          exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L))
        have h1' : 0 ≤ Real.log (Module.finrank ℚ L : ℝ) := Real.log_nonneg hn1
        have h2' : 0 ≤ ∑ p ∈ S, Real.log (p.val : ℝ) :=
          Finset.sum_nonneg fun p _ => Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        have h3' : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
        dsimp only [B]
        linarith
      have h2 : (Module.finrank ℚ L : ℝ) * B ≤ (m : ℝ) ^ 6 * Real.log X := by
        calc (Module.finrank ℚ L : ℝ) * B ≤ (m : ℝ) ^ 6 * B :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hBnonneg
          _ ≤ (m : ℝ) ^ 6 * Real.log X :=
              mul_le_mul_of_nonneg_left hlogX (pow_nonneg hm_pos.le 6)
      have hNcast : (N : ℝ) = X ^ (m ^ 6) := by
        dsimp only [N, X]
        push_cast
        rfl
      have hlogN : Real.log (N : ℝ) = (m : ℝ) ^ 6 * Real.log X := by
        rw [hNcast, Real.log_pow]
        push_cast
        ring
      have hdisc_pos : (0 : ℝ) < |(NumberField.discr L : ℝ)| :=
        abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero L)
      have hdisc_real : |(NumberField.discr L : ℝ)| ≤ (N : ℝ) := by
        apply (Real.log_le_log_iff hdisc_pos hNpos).mp
        rw [hlogN]
        exact h1.trans h2
      have hdisc_int : |NumberField.discr L| ≤ (N : ℤ) := by
        exact_mod_cast hdisc_real
      refine ⟨⟨L, hNF.to_finiteDimensional⟩, ?_, rfl⟩
      dsimp only [Sfin]
      change |NumberField.discr (⟨L, hNF.to_finiteDimensional⟩ :
        {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K})| ≤ (N : ℤ)
      simpa only using hdisc_int
    exact (hSfin.image Subtype.val).subset hFsub
  refine ⟨h_clear, h_weak, h_dual, h_diff, h_rd, hF_finite, ?_⟩
  intro A _
  have hgood : ∀ L ∈ F,
      {f : OAI.NumberTheory.ShaFiniteness.AutC → A |
        ∀ g h : OAI.NumberTheory.ShaFiniteness.AutC,
          OAI.NumberTheory.ShaFiniteness.embC L g =
            OAI.NumberTheory.ShaFiniteness.embC L h → f g = f h}.Finite := by
    intro L hL
    rcases hL with ⟨hNF, hG, hn, hunr⟩
    letI : NumberField L := hNF
    letI : IsGalois ℚ L := hG
    classical
    haveI : Finite (L →ₐ[ℚ] ℂ) := Finite.of_fintype _
    let β := Set.range (OAI.NumberTheory.ShaFiniteness.embC L) → A
    haveI : Finite (Set.range (OAI.NumberTheory.ShaFiniteness.embC L)) := inferInstance
    haveI : Finite β := inferInstance
    let Φ : β → (OAI.NumberTheory.ShaFiniteness.AutC → A) :=
      fun u g => u ⟨OAI.NumberTheory.ShaFiniteness.embC L g, ⟨g, rfl⟩⟩
    have hsub : {f : OAI.NumberTheory.ShaFiniteness.AutC → A |
        ∀ g h : OAI.NumberTheory.ShaFiniteness.AutC,
          OAI.NumberTheory.ShaFiniteness.embC L g =
            OAI.NumberTheory.ShaFiniteness.embC L h → f g = f h} ⊆ Set.range Φ := by
      intro f hf
      let u : Set.range (OAI.NumberTheory.ShaFiniteness.embC L) → A :=
        fun σ => f (Classical.choose σ.2)
      refine ⟨u, ?_⟩
      funext g
      change f (Classical.choose (show OAI.NumberTheory.ShaFiniteness.embC L g ∈
          Set.range (OAI.NumberTheory.ShaFiniteness.embC L) from ⟨g, rfl⟩)) = f g
      apply hf
      exact Classical.choose_spec (show OAI.NumberTheory.ShaFiniteness.embC L g ∈
        Set.range (OAI.NumberTheory.ShaFiniteness.embC L) from ⟨g, rfl⟩)
    exact (Set.finite_range Φ).subset hsub
  have hEq : {f : OAI.NumberTheory.ShaFiniteness.AutC → A |
      ∃ L : OAI.NumberTheory.ShaFiniteness.Amb, L ∈ F ∧
        ∀ g h : OAI.NumberTheory.ShaFiniteness.AutC,
          OAI.NumberTheory.ShaFiniteness.embC L g =
            OAI.NumberTheory.ShaFiniteness.embC L h → f g = f h} =
      ⋃ L ∈ F,
        {f : OAI.NumberTheory.ShaFiniteness.AutC → A |
          ∀ g h : OAI.NumberTheory.ShaFiniteness.AutC,
            OAI.NumberTheory.ShaFiniteness.embC L g =
              OAI.NumberTheory.ShaFiniteness.embC L h → f g = f h} := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  rw [hEq]
  exact hF_finite.biUnion (fun L hL => hgood L hL)
