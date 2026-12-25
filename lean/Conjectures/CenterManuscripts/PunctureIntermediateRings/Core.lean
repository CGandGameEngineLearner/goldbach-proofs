import Mathlib
import Conjectures.CenterManuscripts.PunctureIntermediateRings.Grid
import Conjectures.CenterManuscripts.PunctureIntermediateRings.Jets

open Polynomial
open scoped BigOperators

namespace Punc

noncomputable section

def solArity {W : ℕ → Prop} {n0 : ℕ} (G : PrimeGrid W n0) {K : Type} [Field K]
    (t : ℕ) (e : ℕ) (x : Fin t → RatFunc K) (y z : RatFunc K) : Prop :=
  y * (∏ i : Fin t, x i) *
    (Polynomial.aeval (RatFunc.X : RatFunc K) G.cPoly +
      (e : RatFunc K) * (RatFunc.X : RatFunc K) ^ G.m +
      (∑ i : Fin t, (RatFunc.X : RatFunc K) ^ (shiftK G.k (i.val + 1)) * (1 - x i)) +
      (RatFunc.X : RatFunc K) ^ (2 * G.r) * z) = 1

lemma shiftK_gap {k : ℕ} (hk : 4 ≤ k) (j : ℕ) : shiftK k j + 3 ≤ shiftK k (j + 1) := by
  by_cases h0 : j = 0
  · subst h0; simp [shiftK]; omega
  · by_cases h1 : j = 1
    · subst h1; simp [shiftK]; omega
    · simp only [shiftK, h0, h1, show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      have hsub : (j - 1) + 1 = j := by omega
      nlinarith

lemma shiftK_mono {k : ℕ} (hk : 4 ≤ k) {a b : ℕ} (h : a ≤ b) : shiftK k a ≤ shiftK k b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one]
    exact ih.trans (by have := shiftK_gap hk m; omega)

lemma shiftK_lt_of_lt {k : ℕ} (hk : 4 ≤ k) {a b : ℕ} (h : a < b) : shiftK k a + 3 ≤ shiftK k b := by
  have h1 : shiftK k a + 3 ≤ shiftK k (a + 1) := shiftK_gap hk a
  have h2 : shiftK k (a + 1) ≤ shiftK k b := shiftK_mono hk h
  omega

lemma offDiag_sum_even (S : Finset ℕ) (f : ℕ → ℤ) (s : ℕ) :
    (2 : ℤ) ∣ ∑ xy ∈ (S.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s), f xy.1 * f xy.2 := by
  classical
  let F := S.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s
  let F1 := F.filter fun xy : ℕ × ℕ => xy.1 < xy.2
  let F2 := F.filter fun xy : ℕ × ℕ => xy.2 < xy.1
  have hF : F = F1 ∪ F2 := by
    ext ⟨a, b⟩
    simp only [F1, F2, F, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨ha, hb, hne⟩, hsum⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨⟨ha, hb, hne⟩, hsum⟩, h⟩
      · exact Or.inr ⟨⟨⟨ha, hb, hne⟩, hsum⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hswap : F2 = F1.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [F1, F2, F, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨⟨ha, hb, hne⟩, hsum⟩, hlt⟩
      exact ⟨(b, a), ⟨⟨⟨hb, ha, hne.symm⟩, by omega⟩, hlt⟩, rfl⟩
    · rintro ⟨⟨c, d⟩, ⟨⟨⟨hc, hd, hne⟩, hsum⟩, hlt⟩, heq⟩
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨⟨⟨hd, hc, hne.symm⟩, by omega⟩, hlt⟩
  have hsum_eq : (∑ xy ∈ F2, f xy.1 * f xy.2) = ∑ xy ∈ F1, f xy.1 * f xy.2 := by
    rw [hswap, Finset.sum_image (fun a _ b _ h => Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun xy _ => by simp [mul_comm]
  refine ⟨∑ xy ∈ F1, f xy.1 * f xy.2, ?_⟩
  change (∑ xy ∈ F, f xy.1 * f xy.2) = _
  rw [hF, Finset.sum_union hdisj, hsum_eq]; ring

lemma finset_sum_coeff {R : Type} [Semiring R] {ι : Type} (S : Finset ι)
    (f : ι → R[X]) (d : ℕ) :
    (∑ i ∈ S, f i).coeff d = ∑ i ∈ S, (f i).coeff d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

lemma ringHom_map_sum {R S : Type} [Semiring R] [Semiring S] {ι : Type}
    (f : R →+* S) (s : Finset ι) (g : ι → R) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, f.map_add, ih]

lemma subalg_val_sum {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Subalgebra R A} {ι : Type} (s : Finset ι) (g : ι → S) :
    ((∑ i ∈ s, g i : S) : A) = ∑ i ∈ s, ((g i : S) : A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, ih]

lemma coeff_C_mul_X_pow_sum {K : Type} [Field K] {ι : Type} (S : Finset ι)
    (c : ι → K) (deg : ι → ℕ) (d : ℕ) :
    (∑ i ∈ S, Polynomial.C (c i) * (Polynomial.X : K[X]) ^ (deg i)).coeff d =
      ∑ i ∈ S.filter (fun i => deg i = d), c i := by
  classical
  rw [finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  by_cases h : deg i = d
  · simp [h]
  · simp [h, Ne.symm h]

lemma core_forward_and_descent {W : ℕ → Prop} {n0 : ℕ} (G : PrimeGrid W n0)
    (hk4 : 4 ≤ G.k)
    {K : Type} [Field K] [CharZero K]
    (E : Set ℕ) (hE : ∀ p ∈ E, Nat.Prime p ∧ 2 * G.r < p)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t + 2 ≤ n0) (e : ℕ)
    {x : Fin t → RatFunc K} {y z : RatFunc K}
    (hxD : ∀ i, x i ∈ Dring K (((insert G.pStar G.Bsmall : Finset ℕ) : Set ℕ) ∪ E))
    (hyD : y ∈ Dring K (((insert G.pStar G.Bsmall : Finset ℕ) : Set ℕ) ∪ E))
    (hzD : z ∈ Dring K (((insert G.pStar G.Bsmall : Finset ℕ) : Set ℕ) ∪ E))
    (hsol : solArity G t e x y z) :
    W e ∧
    (∀ i, x i ∈ Lring K (((insert G.pStar G.Bsmall : Finset ℕ) : Set ℕ) ∪ E)) ∧
    y ∈ Lring K (((insert G.pStar G.Bsmall : Finset ℕ) : Set ℕ) ∪ E) ∧
    z ∈ Lring K (((insert G.pStar G.Bsmall : Finset ℕ) : Set ℕ) ∪ E) := by
  classical
  let B : Finset ℕ := insert G.pStar G.Bsmall
  let A : Set ℕ := (B : Set ℕ) ∪ E
  have hA_prime : ∀ p ∈ A, Nat.Prime p ∧ Odd p := by
    intro p hp
    rcases hp with hpB | hpE
    · rw [Finset.mem_coe, Finset.mem_insert] at hpB
      rcases hpB with rfl | hpS
      · exact G.hpStar_prime
      · exact G.hB_prime p hpS
    · have h1 := hE p hpE
      have hr := G.hr_pos
      exact ⟨h1.1, h1.1.odd_of_ne_two (by omega)⟩
  have hA_pos : ∀ p ∈ A, 0 < p := fun p hp => (hA_prime p hp).1.pos
  have hA_split : ∀ p ∈ A, p ∉ G.Bsmall → 2 * G.r < p := by
    intro p hp hpNot
    rcases hp with hpB | hpE
    · rw [Finset.mem_coe, Finset.mem_insert] at hpB
      rcases hpB with rfl | hpS
      · exact G.hpStar_gt
      · exact (hpNot hpS).elim
    · exact (hE p hpE).2
  have hBsA : (G.Bsmall : Set ℕ) ⊆ A := fun p hp =>
    Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp))
  let T : RatFunc K := RatFunc.X
  have hT_D : T ∈ Dring K A := Algebra.subset_adjoin (Or.inl rfl)
  have hT_L : T ∈ Lring K A := Algebra.subset_adjoin (Or.inl rfl)
  let cTot : ℤ[X] := G.cPoly + Polynomial.C (e : ℤ) * Polynomial.X ^ G.m
  have hcTot_aeval : Polynomial.aeval T cTot =
      Polynomial.aeval T G.cPoly + (e : RatFunc K) * T ^ G.m := by
    dsimp [cTot]; rw [map_add, map_mul, map_pow, aeval_C, aeval_X]; simp
  have hcTot_D : Polynomial.aeval T cTot ∈ Dring K A :=
    Lring_le_Dring K A (Algebra.adjoin_mono Set.subset_union_left (Polynomial.aeval_mem_adjoin_singleton ℤ T))
  let X0 : RatFunc K :=
    Polynomial.aeval T G.cPoly + (e : RatFunc K) * T ^ G.m +
      (∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) * (1 - x i)) + T ^ (2 * G.r) * z
  have hX0_D : X0 ∈ Dring K A := by
    refine (Dring K A).add_mem ((Dring K A).add_mem ?_ ?_) ((Dring K A).mul_mem ((Dring K A).pow_mem hT_D _) hzD)
    · rw [← hcTot_aeval]; exact hcTot_D
    · exact (Dring K A).sum_mem fun i _ =>
        (Dring K A).mul_mem ((Dring K A).pow_mem hT_D _) ((Dring K A).sub_mem (Dring K A).one_mem (hxD i))
  let Xall : Fin (t + 1) → RatFunc K := fun j =>
    if h : j.val = 0 then X0 else x ⟨j.val - 1, by omega⟩
  have hXall_0 : Xall 0 = X0 := by simp [Xall]
  have hXall_succ : ∀ i : Fin t, Xall i.succ = x i := fun i => by simp [Xall]
  have hXall_D : ∀ j : Fin (t + 1), Xall j ∈ Dring K A := fun j => by
    dsimp [Xall]; split_ifs
    · exact hX0_D
    · exact hxD _
  have hprod_Xall : y * (∏ j : Fin (t + 1), Xall j) = 1 := by
    rw [Fin.prod_univ_succ]
    have h0 : Xall 0 = X0 := hXall_0
    have hs : (∏ i : Fin t, Xall i.succ) = ∏ i : Fin t, x i :=
      Finset.prod_congr rfl fun i _ => hXall_succ i
    rw [h0, hs]
    calc y * (X0 * ∏ i : Fin t, x i) = y * (∏ i : Fin t, x i) * X0 := by ring
      _ = 1 := hsol
  have hXall_inv_D : ∀ j : Fin (t + 1), (Xall j)⁻¹ ∈ Dring K A ∧ Xall j ≠ 0 := by
    intro j
    have hmul : Xall j * (y * ∏ i ∈ Finset.univ.erase j, Xall i) = 1 := by
      have h1 := Finset.mul_prod_erase Finset.univ Xall (Finset.mem_univ j)
      calc Xall j * (y * ∏ i ∈ Finset.univ.erase j, Xall i)
          = y * (Xall j * ∏ i ∈ Finset.univ.erase j, Xall i) := by ring
        _ = y * ∏ i : Fin (t + 1), Xall i := by rw [h1]
        _ = 1 := hprod_Xall
    have hne : Xall j ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)
    have hinv : (Xall j)⁻¹ = y * ∏ i ∈ Finset.univ.erase j, Xall i :=
      eq_inv_of_mul_eq_one_right hmul |>.symm
    refine ⟨hinv ▸ (Dring K A).mul_mem hyD ((Dring K A).prod_mem fun i _ => hXall_D i), hne⟩
  -- Fundamental identity: ∑ j, T^(d j) * Xall j = aeval T cTot + ∑_{i<t} T^(d(i+1)) + T^(2r) * z
  have hfund : (∑ j : Fin (t + 1), T ^ (shiftK G.k j.val) * Xall j) =
      (Polynomial.aeval T cTot + ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1))) + T ^ (2 * G.r) * z := by
    rw [Fin.sum_univ_succ, hXall_0, Fin.val_zero, show shiftK G.k 0 = 0 by rfl, pow_zero, one_mul]
    have htail : (∑ i : Fin t, T ^ (shiftK G.k i.succ.val) * Xall i.succ) =
        ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) * x i :=
      Finset.sum_congr rfl fun i _ => by rw [hXall_succ]; rfl
    rw [htail, hcTot_aeval]
    have hsub : (∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) * (1 - x i)) +
        (∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) * x i) =
        ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp [X0]
    linear_combination hsub
  have hcTot_sum : cTot = 1 + ∑ s ∈ G.Iprime, Polynomial.C (G.cVal e s) * Polynomial.X ^ (s + G.k) :=
    G.hcPoly_eq e
  have hI_gt : ∀ s ∈ G.Iprime, ∀ j : Fin (t + 1), shiftK G.k j.val + 3 ≤ s + G.k := by
    intro s hs j
    have hsP := G.hI_sub hs
    obtain ⟨⟨p1, p2⟩, hp12, rfl⟩ := Finset.mem_image.mp hsP
    rw [Finset.mem_offDiag] at hp12
    have h1 := G.hshift_lt_min p1 (G.hP_sub hp12.1) j.val (by omega)
    omega
  have hp_gt_shift : ∀ p ∈ A, ∀ j : Fin (t + 1), shiftK G.k j.val + 3 ≤ p := by
    intro p hp j
    by_cases hpS : p ∈ G.Bsmall
    · exact (G.hshift_lt_min p hpS j.val (by omega)).le
    · have hgt := hA_split p hp hpS
      have hsh := G.hshift_hi j.val (by omega)
      omega
  -- Inductive descent: every Xall j is a unit product over a finite subset of A
  have hrig_all : ∀ j : Fin (t + 1),
      ∃ (Bj : Finset ℕ) (aj bj : ℕ → ℤ), (Bj : Set ℕ) ⊆ A ∧
        Xall j = ∏ p ∈ Bj, (1 - T ^ p) ^ (aj p) * (1 + T ^ p) ^ (bj p) := by
    suffices hall : ∀ m : ℕ, ∀ hm : m < t + 1,
        ∃ (Bm : Finset ℕ) (am bm : ℕ → ℤ), (Bm : Set ℕ) ⊆ A ∧
          Xall ⟨m, hm⟩ = ∏ p ∈ Bm, (1 - T ^ p) ^ (am p) * (1 + T ^ p) ^ (bm p) by
      intro j; exact hall j.val j.isLt
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let j : Fin (t + 1) := ⟨m, hm⟩
      let N := shiftK G.k m + 3
      have hN_le_2r : N ≤ 2 * G.r := by
        have h1 := G.hshift_hi 1 (by omega)
        simp only [shiftK, one_ne_zero, ↓reduceIte] at h1
        have := G.hshift_hi m (by omega)
        dsimp [N]; omega
      let φ := jetMap K A hA_pos N
      have hφ_T : φ ⟨T, hT_D⟩ = mkJ K N Polynomial.X := jetMap_T hA_pos N hT_D
      have hφ_prev : ∀ j' : Fin (t + 1), j'.val < m → φ ⟨Xall j', hXall_D j'⟩ = 1 := by
        intro j' hj'
        obtain ⟨Bj', aj', bj', hBj', hXj'⟩ := ih j'.val hj' j'.isLt
        have hfac : ∀ p ∈ Bj', ∃ hmem : (1 - T ^ p) ^ (aj' p) * (1 + T ^ p) ^ (bj' p) ∈ Dring K A,
            φ ⟨_, hmem⟩ = 1 := fun p hp =>
          jetMap_factor_gt hA_pos N (hBj' hp) (hp_gt_shift p (hBj' hp) j) (aj' p) (bj' p)
        choose hmem h1 using hfac
        have heq : (⟨Xall j', hXall_D j'⟩ : Dring K A) = ∏ p ∈ Bj'.attach, ⟨_, hmem p.val p.property⟩ := by
          apply Subtype.ext
          change Xall j' = (Dring K A).val (∏ p ∈ Bj'.attach, ⟨_, hmem p.val p.property⟩)
          rw [map_prod, hXj']
          exact (Finset.prod_attach Bj' _).symm
        rw [heq, map_prod]
        exact Finset.prod_eq_one fun p _ => h1 p.val p.property
      -- Evaluate hfund under φ : Dring K A →+* QJet K N
      have hL_D : (∑ i : Fin (t + 1), T ^ (shiftK G.k i.val) * Xall i) ∈ Dring K A :=
        (Dring K A).sum_mem fun i _ => (Dring K A).mul_mem ((Dring K A).pow_mem hT_D _) (hXall_D i)
      have hR_D : ((Polynomial.aeval T cTot + ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1))) +
          T ^ (2 * G.r) * z) ∈ Dring K A :=
        (Dring K A).add_mem ((Dring K A).add_mem hcTot_D
          ((Dring K A).sum_mem fun i _ => (Dring K A).pow_mem hT_D _))
          ((Dring K A).mul_mem ((Dring K A).pow_mem hT_D _) hzD)
      have hφ_eq : φ ⟨_, hL_D⟩ = φ ⟨_, hR_D⟩ := congrArg φ (Subtype.ext hfund)
      have hφ_L : φ ⟨_, hL_D⟩ =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (t + 1) => i.val < m),
              mkJ K N (Polynomial.X ^ shiftK G.k i.val)) +
          mkJ K N (Polynomial.X ^ shiftK G.k m) * φ ⟨Xall j, hXall_D j⟩ := by
        have hsum_eq : (⟨_, hL_D⟩ : Dring K A) =
            ∑ i : Fin (t + 1), ⟨T, hT_D⟩ ^ (shiftK G.k i.val) * ⟨Xall i, hXall_D i⟩ := by
          apply Subtype.ext
          simp only [subalg_val_sum, Subalgebra.coe_mul, Subalgebra.coe_pow]
        rw [hsum_eq, ringHom_map_sum φ]
        have hpart : (∑ i : Fin (t + 1), φ (⟨T, hT_D⟩ ^ (shiftK G.k i.val) * ⟨Xall i, hXall_D i⟩)) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin (t + 1) => i.val ≤ m),
              φ (⟨T, hT_D⟩ ^ (shiftK G.k i.val) * ⟨Xall i, hXall_D i⟩)) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hiNot
          have hgt : m < i.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiNot; omega
          rw [map_mul, map_pow, hφ_T, ← map_pow,
            mkJ_X_pow_eq_zero K N (shiftK_lt_of_lt hk4 hgt), zero_mul]
        rw [hpart]
        have hsplit : Finset.univ.filter (fun i : Fin (t + 1) => i.val ≤ m) =
            insert j (Finset.univ.filter (fun i : Fin (t + 1) => i.val < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j,
            Fin.ext_iff]; omega
        rw [hsplit, Finset.sum_insert (by simp [j]), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hlt : i.val < m := (Finset.mem_filter.mp hi).2
          rw [map_mul, map_pow, hφ_T, ← map_pow, hφ_prev i hlt, mul_one]
        · rw [map_mul, map_pow, hφ_T, ← map_pow]
      have hφ_R : φ ⟨_, hR_D⟩ =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (t + 1) => i.val < m),
              mkJ K N (Polynomial.X ^ shiftK G.k i.val)) +
          mkJ K N (Polynomial.X ^ shiftK G.k m) := by
        have hsum_eq : (⟨_, hR_D⟩ : Dring K A) =
            ⟨Polynomial.aeval T cTot, hcTot_D⟩ +
            (∑ i : Fin t, ⟨T, hT_D⟩ ^ (shiftK G.k (i.val + 1))) +
            ⟨T, hT_D⟩ ^ (2 * G.r) * ⟨z, hzD⟩ := by
          apply Subtype.ext
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, subalg_val_sum]
        rw [hsum_eq, φ.map_add, φ.map_add, ringHom_map_sum φ, φ.map_mul, map_pow φ, hφ_T, ← map_pow,
          mkJ_X_pow_eq_zero K N hN_le_2r, zero_mul, add_zero]
        have hφ_cTot : φ ⟨Polynomial.aeval T cTot, hcTot_D⟩ = 1 := by
          rw [jetMap_aeval_int hA_pos N cTot hcTot_D, hcTot_sum, Polynomial.map_add,
            Polynomial.map_one, Polynomial.map_sum, map_add, map_one, map_sum]
          have h0 : (∑ s ∈ G.Iprime,
              mkJ K N ((Polynomial.C (G.cVal e s) * Polynomial.X ^ (s + G.k)).map (Int.castRingHom K))) = 0 := by
            refine Finset.sum_eq_zero fun s hs => ?_
            rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
              map_mul, mkJ_X_pow_eq_zero K N (hI_gt s hs j), mul_zero]
          rw [h0, add_zero]
        rw [hφ_cTot]
        have hall_sum : (1 : QJet K N) + (∑ i : Fin t, φ (⟨T, hT_D⟩ ^ (shiftK G.k (i.val + 1)))) =
            ∑ i : Fin (t + 1), mkJ K N (Polynomial.X ^ shiftK G.k i.val) := by
          rw [Fin.sum_univ_succ, Fin.val_zero, show shiftK G.k 0 = 0 by rfl, pow_zero, map_one]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_pow, hφ_T, ← map_pow]; rfl
        rw [hall_sum]
        have hpart : (∑ i : Fin (t + 1), mkJ K N (Polynomial.X ^ shiftK G.k i.val)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (t + 1) => i.val ≤ m),
              mkJ K N (Polynomial.X ^ shiftK G.k i.val) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hiNot
          have hgt : m < i.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiNot; omega
          exact mkJ_X_pow_eq_zero K N (shiftK_lt_of_lt hk4 hgt)
        rw [hpart]
        have hsplit : Finset.univ.filter (fun i : Fin (t + 1) => i.val ≤ m) =
            insert j (Finset.univ.filter (fun i : Fin (t + 1) => i.val < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j,
            Fin.ext_iff]; omega
        rw [hsplit, Finset.sum_insert (by simp [j]), add_comm]
      rw [hφ_L, hφ_R] at hφ_eq
      have hmul_zero : mkJ K N (Polynomial.X ^ shiftK G.k m) * (φ ⟨Xall j, hXall_D j⟩ - 1) = 0 := by
        have h1 : mkJ K N (Polynomial.X ^ shiftK G.k m) * φ ⟨Xall j, hXall_D j⟩ =
            mkJ K N (Polynomial.X ^ shiftK G.k m) := add_left_cancel hφ_eq
        rw [mul_sub, mul_one, h1, sub_self]
      have hjet3 : jetMap K A hA_pos 3 ⟨Xall j - 1, (Dring K A).sub_mem (hXall_D j) (Dring K A).one_mem⟩ = 0 := by
        obtain ⟨B0, e0, P, hB0, hP⟩ := Dring_denominators hA_pos ((Dring K A).sub_mem (hXall_D j) (Dring K A).one_mem)
        let Q : K[X] := ∏ p ∈ B0, (1 - Polynomial.X ^ (2 * p)) ^ (e0 p)
        have hQ_map : algebraMap K[X] (RatFunc K) Q =
            ∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e0 p) := by
          dsimp [Q]; rw [map_prod]; refine Finset.prod_congr rfl fun p _ => by
            rw [map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
        have huQ_N : IsUnit (mkJ K N Q) := mkJ_prod_den_isUnit K N B0 e0 (fun p hp => hA_pos p (hB0 hp))
        have huQ_3 : IsUnit (mkJ K 3 Q) := mkJ_prod_den_isUnit K 3 B0 e0 (fun p hp => hA_pos p (hB0 hp))
        have hspecN := Classical.choose_spec
          (Dring_jet_exists K A hA_pos N ⟨Xall j - 1, (Dring K A).sub_mem (hXall_D j) (Dring K A).one_mem⟩)
          P Q huQ_N (hQ_map.symm ▸ hP)
        have hspec3 := Classical.choose_spec
          (Dring_jet_exists K A hA_pos 3 ⟨Xall j - 1, (Dring K A).sub_mem (hXall_D j) (Dring K A).one_mem⟩)
          P Q huQ_3 (hQ_map.symm ▸ hP)
        have hsub_φ : Classical.choose
            (Dring_jet_exists K A hA_pos N ⟨Xall j - 1, (Dring K A).sub_mem (hXall_D j) (Dring K A).one_mem⟩) =
            φ ⟨Xall j, hXall_D j⟩ - 1 := by
          change φ (⟨Xall j, hXall_D j⟩ - 1) = _
          rw [map_sub, map_one]
        rw [hsub_φ] at hspecN
        have hXP0 : mkJ K N (Polynomial.X ^ shiftK G.k m * P) = 0 := by
          rw [map_mul, ← hspecN, ← mul_assoc, hmul_zero, zero_mul]
        have hP_coeff : ∀ d < 3, P.coeff d = 0 := by
          intro d hd
          have h1 := (mkJ_eq_zero_iff K N _).mp hXP0 (shiftK G.k m + d) (by dsimp [N]; omega)
          rw [coeff_X_pow_mul'] at h1
          simpa only [le_add_iff_nonneg_right, zero_le, ite_true, add_tsub_cancel_left] using h1
        have hP3 : mkJ K 3 P = 0 := (mkJ_eq_zero_iff K 3 P).mpr hP_coeff
        change jetMap K A hA_pos 3 ⟨Xall j - 1, _⟩ * mkJ K 3 Q = mkJ K 3 P at hspec3
        rw [hP3] at hspec3
        apply huQ_3.mul_right_cancel
        rw [hspec3, zero_mul]
      have hcong : ∃ h ∈ Dring K A, Xall j - 1 = T ^ 3 * h :=
        (jetMap_eq_zero_iff_dvd hA_pos 3 _).mp hjet3
      exact unit_rigidity_set hA_prime (hXall_D j) (hXall_inv_D j).1 (hXall_inv_D j).2 hcong
  -- Descent of every coordinate to Lring K A!
  choose B_j a_j b_j hBjA hXj_eq using hrig_all
  have hXall_L : ∀ j : Fin (t + 1), Xall j ∈ Lring K A ∧ (Xall j)⁻¹ ∈ Lring K A := fun j => by
    rw [hXj_eq j]; exact prod_unit_mem_Lring hA_pos (B_j j) (hBjA j) (a_j j) (b_j j)
  have hxL : ∀ i : Fin t, x i ∈ Lring K A := fun i => by
    rw [← hXall_succ i]; exact (hXall_L i.succ).1
  have hyL : y ∈ Lring K A := by
    have hy_eq : y = ∏ j : Fin (t + 1), (Xall j)⁻¹ := by
      have hprod_ne : (∏ j : Fin (t + 1), Xall j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => (hXall_inv_D j).2
      apply mul_right_cancel₀ hprod_ne
      rw [hprod_Xall, ← Finset.prod_mul_distrib]
      symm
      exact Finset.prod_eq_one fun j _ => inv_mul_cancel₀ (hXall_inv_D j).2
    rw [hy_eq]
    exact (Lring K A).prod_mem fun j _ => (hXall_L j).2
  have hzL : z ∈ Lring K A := by
    have hnum_L : (∑ j : Fin (t + 1), T ^ (shiftK G.k j.val) * Xall j) -
        (Polynomial.aeval T cTot + ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1))) ∈ Lring K A :=
      (Lring K A).sub_mem
        ((Lring K A).sum_mem fun j _ => (Lring K A).mul_mem ((Lring K A).pow_mem hT_L _) (hXall_L j).1)
        ((Lring K A).add_mem
          (Algebra.adjoin_mono Set.subset_union_left (Polynomial.aeval_mem_adjoin_singleton ℤ T))
          ((Lring K A).sum_mem fun i _ => (Lring K A).pow_mem hT_L _))
    have hnum_eq : (∑ j : Fin (t + 1), T ^ (shiftK G.k j.val) * Xall j) -
        (Polynomial.aeval T cTot + ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1))) = T ^ (2 * G.r) * z := by
      rw [hfund]; ring
    exact Lring_div_T_pow hA_pos (2 * G.r) hnum_L hzD hnum_eq
  -- Now compare coefficients at order 2 * G.r to prove W e!
  let z_j : Fin (t + 1) → ℕ → ℤ := fun j p => if p ∈ B_j j then zOfAB (a_j j p) (b_j j p) else 0
  let w_j : Fin (t + 1) → ℕ → ℤ := fun j p => if p ∈ B_j j then wOfAB (a_j j p) (b_j j p) else 0
  let φ := jetMap K A hA_pos (2 * G.r)
  have hφ_T : φ ⟨T, hT_D⟩ = mkJ K (2 * G.r) Polynomial.X := jetMap_T hA_pos (2 * G.r) hT_D
  have hφ_Xj : ∀ j : Fin (t + 1), φ ⟨Xall j, hXall_D j⟩ =
      mkJ K (2 * G.r) (1 + (∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ p) +
        (∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p)) +
        Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
          Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)) := by
    intro j
    obtain ⟨huD, hjet⟩ := jetMap_unit_prod_expand (K := K) hA_pos (hBjA j) hBsA G.hB_lo
      (fun p hp hpNot => hA_split p (hBjA j hp) hpNot) (a_j j) (b_j j)
    have heq : (⟨Xall j, hXall_D j⟩ : Dring K A) = ⟨_, huD⟩ := Subtype.ext (hXj_eq j)
    rw [heq]; exact hjet
  let LHS_poly : K[X] :=
    (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
        Polynomial.C (z_j j p : K) * Polynomial.X ^ (p + shiftK G.k j.val)) +
    (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
        Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p + shiftK G.k j.val)) +
    Polynomial.C (2 : K)⁻¹ * ∑ j : Fin (t + 1), ∑ xy ∈ G.Bsmall.offDiag,
        Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
          Polynomial.X ^ (xy.1 + xy.2 + shiftK G.k j.val)
  let RHS_poly : K[X] :=
    ∑ s ∈ G.Iprime, Polynomial.C (G.cVal e s : K) * Polynomial.X ^ (s + G.k)
  have hpoly_mod : mkJ K (2 * G.r) LHS_poly = mkJ K (2 * G.r) RHS_poly := by
    have hL_D : (∑ j : Fin (t + 1), T ^ (shiftK G.k j.val) * Xall j) ∈ Dring K A :=
      (Dring K A).sum_mem fun j _ => (Dring K A).mul_mem ((Dring K A).pow_mem hT_D _) (hXall_D j)
    have hR_D : ((Polynomial.aeval T cTot + ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1))) +
        T ^ (2 * G.r) * z) ∈ Dring K A :=
      (Dring K A).add_mem ((Dring K A).add_mem hcTot_D
        ((Dring K A).sum_mem fun i _ => (Dring K A).pow_mem hT_D _))
        ((Dring K A).mul_mem ((Dring K A).pow_mem hT_D _) hzD)
    have hφ_eq : φ ⟨_, hL_D⟩ = φ ⟨_, hR_D⟩ := congrArg φ (Subtype.ext hfund)
    have hφ_L : φ ⟨_, hL_D⟩ =
        mkJ K (2 * G.r) ((∑ j : Fin (t + 1), (Polynomial.X : K[X]) ^ (shiftK G.k j.val)) + LHS_poly) := by
      have hsum_eq : (⟨_, hL_D⟩ : Dring K A) =
          ∑ j : Fin (t + 1), ⟨T, hT_D⟩ ^ (shiftK G.k j.val) * ⟨Xall j, hXall_D j⟩ := by
        apply Subtype.ext
        simp only [subalg_val_sum, Subalgebra.coe_mul, Subalgebra.coe_pow]
      rw [hsum_eq, ringHom_map_sum φ]
      have hterm : ∀ j : Fin (t + 1),
          φ (⟨T, hT_D⟩ ^ (shiftK G.k j.val) * ⟨Xall j, hXall_D j⟩) =
          mkJ K (2 * G.r) ((Polynomial.X : K[X]) ^ (shiftK G.k j.val) +
            (∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ (p + shiftK G.k j.val)) +
            (∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p + shiftK G.k j.val)) +
            Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
              Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
                Polynomial.X ^ (xy.1 + xy.2 + shiftK G.k j.val)) := by
        intro j
        rw [map_mul, map_pow, hφ_T, ← map_pow, hφ_Xj j, ← map_mul]
        congr 1
        have h1 : (Polynomial.X : K[X]) ^ shiftK G.k j.val *
            (∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ p) =
            ∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ (p + shiftK G.k j.val) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
        have h2 : (Polynomial.X : K[X]) ^ shiftK G.k j.val *
            (∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p)) =
            ∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p + shiftK G.k j.val) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
        have h3 : (Polynomial.X : K[X]) ^ shiftK G.k j.val *
            (Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
              Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)) =
            Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
              Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
                Polynomial.X ^ (xy.1 + xy.2 + shiftK G.k j.val) := by
          rw [← mul_assoc, mul_comm ((Polynomial.X : K[X]) ^ _), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun xy _ => by rw [pow_add]; ring
        calc (Polynomial.X : K[X]) ^ shiftK G.k j.val * _
            = (Polynomial.X : K[X]) ^ shiftK G.k j.val * 1 +
              (Polynomial.X : K[X]) ^ shiftK G.k j.val *
                (∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ p) +
              (Polynomial.X : K[X]) ^ shiftK G.k j.val *
                (∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p)) +
              (Polynomial.X : K[X]) ^ shiftK G.k j.val *
                (Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
                  Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)) := by ring
          _ = _ := by rw [mul_one, h1, h2, h3]
      simp_rw [hterm]
      rw [← map_sum]
      congr 1
      dsimp [LHS_poly]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hφ_R : φ ⟨_, hR_D⟩ =
        mkJ K (2 * G.r) ((∑ j : Fin (t + 1), (Polynomial.X : K[X]) ^ (shiftK G.k j.val)) + RHS_poly) := by
      have hsum_eq : (⟨_, hR_D⟩ : Dring K A) =
          ⟨Polynomial.aeval T cTot, hcTot_D⟩ +
          (∑ i : Fin t, ⟨T, hT_D⟩ ^ (shiftK G.k (i.val + 1))) +
          ⟨T, hT_D⟩ ^ (2 * G.r) * ⟨z, hzD⟩ := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, subalg_val_sum]
      rw [hsum_eq, φ.map_add, φ.map_add, ringHom_map_sum φ, φ.map_mul, map_pow φ, hφ_T, ← map_pow,
        mkJ_X_pow_eq_zero K (2 * G.r) le_rfl, zero_mul, add_zero,
        jetMap_aeval_int hA_pos (2 * G.r) cTot hcTot_D, hcTot_sum,
        Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum]
      have htsum : (∑ i : Fin t, φ (⟨T, hT_D⟩ ^ (shiftK G.k (i.val + 1)))) =
          mkJ K (2 * G.r) (∑ i : Fin t, (Polynomial.X : K[X]) ^ (shiftK G.k (i.val + 1))) := by
        rw [ringHom_map_sum (mkJ K (2 * G.r))]
        refine Finset.sum_congr rfl fun i _ => by rw [map_pow φ, hφ_T, ← map_pow]
      rw [htsum, ← map_add]
      congr 1
      have hmap_R : (∑ s ∈ G.Iprime,
            (Polynomial.C (G.cVal e s) * Polynomial.X ^ (s + G.k)).map (Int.castRingHom K)) = RHS_poly := by
        dsimp [RHS_poly]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Int.coe_castRingHom]
      rw [hmap_R, Fin.sum_univ_succ, Fin.val_zero, show shiftK G.k 0 = 0 by rfl, pow_zero]
      have hsucc : (∑ i : Fin t, (Polynomial.X : K[X]) ^ (shiftK G.k i.succ.val)) =
          ∑ i : Fin t, (Polynomial.X : K[X]) ^ (shiftK G.k (i.val + 1)) := rfl
      rw [hsucc]; ring
    rw [hφ_L, hφ_R, map_add, map_add] at hφ_eq
    exact add_left_cancel hφ_eq
  have hcoeff_eq : ∀ d < 2 * G.r, LHS_poly.coeff d = RHS_poly.coeff d :=
    (mkJ_eq_iff K (2 * G.r) LHS_poly RHS_poly).mp hpoly_mod
  -- Step 1: Linear terms (d < G.r) force z_j to vanish except z_1 p = -z_0 (p+k) for p ∈ Pprime!
  have hlin_zero : ∀ d < G.r,
      (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall.filter (fun p => p + shiftK G.k j.val = d), (z_j j p : K)) = 0 := by
    intro d hd
    have h1 := hcoeff_eq d (by omega)
    have hRHS0 : RHS_poly.coeff d = 0 := by
      dsimp [RHS_poly]; rw [coeff_C_mul_X_pow_sum]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsm := (Finset.mem_filter.mp hs).1
      have hsd := (Finset.mem_filter.mp hs).2
      obtain ⟨⟨p1, p2⟩, hp12, rfl⟩ := Finset.mem_image.mp (G.hI_sub hsm)
      rw [Finset.mem_offDiag] at hp12
      have hlo1 := G.hB_lo p1 (G.hP_sub hp12.1)
      have hlo2 := G.hB_lo p2 (G.hP_sub hp12.2.1)
      omega
    have hW0 : (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
        Polynomial.C (w_j j p : K) * (Polynomial.X : K[X]) ^ (2 * p + shiftK G.k j.val)).coeff d = 0 := by
      rw [finset_sum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C_mul_X_pow_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpS := (Finset.mem_filter.mp hp).1
      have hpd := (Finset.mem_filter.mp hp).2
      have hlo := G.hB_lo p hpS
      omega
    have hQ0 : (Polynomial.C (2 : K)⁻¹ * ∑ j : Fin (t + 1), ∑ xy ∈ G.Bsmall.offDiag,
        Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
          (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + shiftK G.k j.val)).coeff d = 0 := by
      rw [coeff_C_mul, finset_sum_coeff]
      have hs0 : (∑ j : Fin (t + 1), (∑ xy ∈ G.Bsmall.offDiag,
          Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
            (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + shiftK G.k j.val)).coeff d) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_C_mul_X_pow_sum]
        refine Finset.sum_eq_zero fun xy hxy => ?_
        have hxyS := (Finset.mem_filter.mp hxy).1
        have hxyd := (Finset.mem_filter.mp hxy).2
        rw [Finset.mem_offDiag] at hxyS
        have hlo1 := G.hB_lo xy.1 hxyS.1
        have hlo2 := G.hB_lo xy.2 hxyS.2.1
        omega
      rw [hs0, mul_zero]
    dsimp only [LHS_poly] at h1
    rw [coeff_add, coeff_add, hW0, hQ0, add_zero, add_zero, hRHS0, finset_sum_coeff] at h1
    simpa only [coeff_C_mul_X_pow_sum] using h1
  have hz_vanish : ∀ (j : Fin (t + 1)) (p : ℕ), p ∈ G.Bsmall →
      (j.val = 1 → p ∉ G.Pprime → z_j j p = 0) ∧
      (j.val = 0 → (∀ u ∈ G.Pprime, p ≠ u + G.k) → z_j j p = 0) ∧
      (2 ≤ j.val → z_j j p = 0) := by
    have hsingle : ∀ (j0 : Fin (t + 1)) (p0 : ℕ) (hp0 : p0 ∈ G.Bsmall),
        (¬ (j0.val = 1 ∧ p0 ∈ G.Pprime)) →
        (¬ (j0.val = 0 ∧ ∃ u ∈ G.Pprime, p0 = u + G.k)) →
        z_j j0 p0 = 0 := by
      intro j0 p0 hp0 hnot1 hnot0
      have hd_lt : p0 + shiftK G.k j0.val < G.r := by
        have hhi := G.hB_hi p0 hp0
        have hsh := G.hshift_hi j0.val (by omega)
        omega
      have h1 := hlin_zero (p0 + shiftK G.k j0.val) hd_lt
      have hsum_single : (∑ j : Fin (t + 1),
            ∑ p ∈ G.Bsmall.filter (fun p => p + shiftK G.k j.val = p0 + shiftK G.k j0.val),
              (z_j j p : K)) = (z_j j0 p0 : K) := by
        rw [Finset.sum_eq_single j0]
        · rw [Finset.sum_eq_single p0]
          · intro p hp hpne
            have hpd := (Finset.mem_filter.mp hp).2
            exact (hpne (by omega)).elim
          · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨hp0, rfl⟩)
        · intro j _ hjne
          refine Finset.sum_eq_zero fun p hp => ?_
          have hpS := (Finset.mem_filter.mp hp).1
          have hpd := (Finset.mem_filter.mp hp).2
          rcases G.hlin_unique p hpS p0 hp0 j.val (by omega) j0.val (by omega) hpd with
              ⟨_, hjeq⟩ | ⟨hpP, hj1, hp0eq, hj00⟩ | ⟨hp0P, hj01, _, _⟩
          · exact (hjne (Fin.ext hjeq)).elim
          · exact (hnot0 ⟨hj00, p, hpP, hp0eq⟩).elim
          · exact (hnot1 ⟨hj01, hp0P⟩).elim
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hsum_single] at h1
      exact Int.cast_eq_zero.mp h1
    intro j p hp
    refine ⟨fun hj1 hpN => hsingle j p hp (fun h => hpN h.2) (fun h => by omega),
      fun hj0 hno => hsingle j p hp (fun h => by omega) (fun ⟨_, u, hu, heq⟩ => hno u hu heq),
      fun hj2 => hsingle j p hp (fun h => by omega) (fun h => by omega)⟩
  -- Step 2: Evaluate coefficients at s + G.k (s ∈ Iprime) to recover W e!
  have h1_lt : 1 < t + 1 := by omega
  let j1 : Fin (t + 1) := ⟨1, h1_lt⟩
  have hW_sat : ∀ s ∈ G.Iprime,
      (∑ xy ∈ (G.Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
        z_j j1 xy.1 * z_j j1 xy.2) = 2 * G.cVal e s := by
    intro s hsI
    have hsP := G.hI_sub hsI
    obtain ⟨⟨a0, b0⟩, hab0, hsum0⟩ := Finset.mem_image.mp hsP
    rw [Finset.mem_offDiag] at hab0
    have hd_lt : s + G.k < 2 * G.r := by
      have ha := G.hB_hi a0 (G.hP_sub hab0.1)
      have hb := G.hB_hi b0 (G.hP_sub hab0.2.1)
      have hsh := G.hshift_hi 1 (by omega)
      simp only [shiftK, one_ne_zero, ite_false, ite_true] at hsh
      omega
    have hd_gt : G.r < s + G.k := by
      have ha := G.hB_lo a0 (G.hP_sub hab0.1)
      have hb := G.hB_lo b0 (G.hP_sub hab0.2.1)
      omega
    have hceq := hcoeff_eq (s + G.k) hd_lt
    have hRHS_s : RHS_poly.coeff (s + G.k) = (G.cVal e s : K) := by
      dsimp [RHS_poly]; rw [coeff_C_mul_X_pow_sum]
      rw [Finset.sum_eq_single s]
      · intro s' hs' hne
        have heq := (Finset.mem_filter.mp hs').2
        exact (hne (by omega)).elim
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨hsI, rfl⟩)
    have hLin0 : (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
        Polynomial.C (z_j j p : K) * (Polynomial.X : K[X]) ^ (p + shiftK G.k j.val)).coeff (s + G.k) = 0 := by
      rw [finset_sum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C_mul_X_pow_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpS := (Finset.mem_filter.mp hp).1
      have hpd := (Finset.mem_filter.mp hp).2
      have hhi := G.hB_hi p hpS
      have hsh := G.hshift_hi j.val (by omega)
      omega
    have hW0 : (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
        Polynomial.C (w_j j p : K) * (Polynomial.X : K[X]) ^ (2 * p + shiftK G.k j.val)).coeff (s + G.k) = 0 := by
      rw [finset_sum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C_mul_X_pow_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpS := (Finset.mem_filter.mp hp).1
      have hpd := (Finset.mem_filter.mp hp).2
      exact (G.hno_double_in_I p hpS j.val (by omega) s hsI hpd).elim
    have hQ_s : (∑ j : Fin (t + 1), (∑ xy ∈ G.Bsmall.offDiag,
          Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
            (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + shiftK G.k j.val)).coeff (s + G.k)) =
        ∑ xy ∈ (G.Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
          (z_j j1 xy.1 : K) * (z_j j1 xy.2 : K) := by
      rw [Finset.sum_eq_single j1]
      · rw [coeff_C_mul_X_pow_sum]
        have hsub : G.Pprime.offDiag.filter (fun xy : ℕ × ℕ => xy.1 + xy.2 = s) ⊆
            G.Bsmall.offDiag.filter (fun xy : ℕ × ℕ => xy.1 + xy.2 + shiftK G.k j1.val = s + G.k) := by
          intro xy hxy
          rw [Finset.mem_filter, Finset.mem_offDiag] at hxy ⊢
          refine ⟨⟨G.hP_sub hxy.1.1, G.hP_sub hxy.1.2.1, hxy.1.2.2⟩, ?_⟩
          simp only [j1, shiftK, one_ne_zero, ite_false, ite_true]; omega
        symm
        apply Finset.sum_subset hsub
        intro xy hxy hnot
        rw [Finset.mem_filter, Finset.mem_offDiag] at hxy
        have hsum_xy : xy.1 + xy.2 = s := by
          have := hxy.2; simp only [j1, shiftK, one_ne_zero, ite_false, ite_true] at this; omega
        by_cases h1 : xy.1 ∈ G.Pprime
        · have h2 : xy.2 ∉ G.Pprime := fun h2 =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2, hxy.1.2.2⟩, hsum_xy⟩)
          rw [(hz_vanish j1 xy.2 hxy.1.2.1).1 rfl h2, Int.cast_zero, mul_zero]
        · rw [(hz_vanish j1 xy.1 hxy.1.1).1 rfl h1, Int.cast_zero, zero_mul]
      · intro j _ hjne
        rw [coeff_C_mul_X_pow_sum]
        refine Finset.sum_eq_zero fun xy hxy => ?_
        rw [Finset.mem_filter, Finset.mem_offDiag] at hxy
        by_cases hj0 : j.val = 0
        · by_cases h1 : ∃ u1 ∈ G.Pprime, xy.1 = u1 + G.k
          · by_cases h2 : ∃ u2 ∈ G.Pprime, xy.2 = u2 + G.k
            · obtain ⟨u1, hu1, hxy1⟩ := h1
              obtain ⟨u2, hu2, hxy2⟩ := h2
              have hu_ne : u1 ≠ u2 := fun h => hxy.1.2.2 (by rw [hxy1, hxy2, h])
              have hs2 : u1 + u2 ∈ G.Pprime.offDiag.image (fun p => p.1 + p.2) :=
                Finset.mem_image.mpr ⟨(u1, u2), Finset.mem_offDiag.mpr ⟨hu1, hu2, hu_ne⟩, rfl⟩
              have heq : s + G.k = (u1 + u2) + 2 * G.k := by
                have := hxy.2
                simp only [hj0, shiftK, ite_true, add_zero] at this
                omega
              exact (G.hsums_disj s hsP (u1 + u2) hs2 heq).elim
            · push Not at h2
              rw [(hz_vanish j xy.2 hxy.1.2.1).2.1 hj0 h2, Int.cast_zero, mul_zero]
          · push Not at h1
            rw [(hz_vanish j xy.1 hxy.1.1).2.1 hj0 h1, Int.cast_zero, zero_mul]
        · have hj2 : 2 ≤ j.val := by
            have : j.val ≠ 1 := fun h => hjne (Fin.ext h)
            omega
          rw [(hz_vanish j xy.1 hxy.1.1).2.2 hj2, Int.cast_zero, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    dsimp only [LHS_poly] at hceq
    rw [coeff_add, coeff_add, hLin0, hW0, zero_add, zero_add, coeff_C_mul,
      finset_sum_coeff, hQ_s, hRHS_s] at hceq
    have hmul2 : (∑ xy ∈ (G.Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
        (z_j j1 xy.1 : K) * (z_j j1 xy.2 : K)) = (2 : K) * (G.cVal e s : K) := by
      have h := congrArg (fun u : K => (2 : K) * u) hceq
      rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0), one_mul] at h
      exact h
    have hcast : ((∑ xy ∈ (G.Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
        z_j j1 xy.1 * z_j j1 xy.2 : ℤ) : K) = ((2 * G.cVal e s : ℤ) : K) := by
      push_cast; exact hmul2
    exact Int.cast_injective hcast
  exact ⟨(G.hW_iff e).mpr ⟨z_j j1, hW_sat⟩, hxL, hyL, hzL⟩

private lemma core_backward_poly_cancel {W : ℕ → Prop} {n0 : ℕ} (G : PrimeGrid W n0)
    (K : Type) [Field K] [CharZero K]
    {t : ℕ} (ht1 : 1 ≤ t) {e : ℕ} (Z : ℕ → ℤ)
    (hZ : ∀ s ∈ G.Iprime,
      (∑ xy ∈ (G.Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s), Z xy.1 * Z xy.2) =
        2 * G.cVal e s) :
    let pairS : Finset ℕ := G.Pprime.offDiag.image (fun xy => xy.1 + xy.2)
    let dSum : ℕ → ℤ := fun s =>
      (∑ xy ∈ (G.Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s), Z xy.1 * Z xy.2) / 2
    let z_j : Fin (t + 1) → ℕ → ℤ := fun j p =>
      if j.val = 1 then (if p ∈ G.Pprime then Z p else 0)
      else if j.val = 0 then (if p - G.k ∈ G.Pprime ∧ p = (p - G.k) + G.k then -Z (p - G.k) else 0)
      else 0
    let w_j : Fin (t + 1) → ℕ → ℤ := fun j p =>
      if j.val = 0 then
        (if h : ∃ s ∈ pairS, G.qOfSum s = p then -(dSum (Classical.choose h)) else 0)
      else if j.val = 1 then
        (if h : ∃ s ∈ pairS, s ∉ G.Iprime ∧ G.qOfSum s = p then -(dSum (Classical.choose h)) else 0)
      else 0
    (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
        Polynomial.C (z_j j p : K) * Polynomial.X ^ (p + shiftK G.k j.val)) +
    (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
        Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p + shiftK G.k j.val)) +
    Polynomial.C (2 : K)⁻¹ * ∑ j : Fin (t + 1), ∑ xy ∈ G.Bsmall.offDiag,
        Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
          Polynomial.X ^ (xy.1 + xy.2 + shiftK G.k j.val) =
    ∑ s ∈ G.Iprime, Polynomial.C (G.cVal e s : K) * Polynomial.X ^ (s + G.k) := by
  classical
  intro pairS dSum z_j w_j
  have hdSum_mul2 : ∀ s, 2 * dSum s =
      ∑ xy ∈ (G.Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s), Z xy.1 * Z xy.2 := by
    intro s; obtain ⟨q, hq⟩ := offDiag_sum_even G.Pprime Z s; dsimp [dSum]; rw [hq]; omega
  have hdSum_I : ∀ s ∈ G.Iprime, dSum s = G.cVal e s := by
    intro s hs; have h1 := hdSum_mul2 s; rw [hZ s hs] at h1; omega
  have h1_lt : 1 < t + 1 := by omega
  let j0 : Fin (t + 1) := ⟨0, by omega⟩
  let j1 : Fin (t + 1) := ⟨1, h1_lt⟩
  have hj0_ne_j1 : j0 ≠ j1 := by
    intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have hz_other : ∀ (j : Fin (t + 1)), j.val ≠ 0 → j.val ≠ 1 → ∀ p, z_j j p = 0 := by
    intro j h0 h1 p; dsimp only [z_j]; simp only [h0, h1, ↓reduceIte]
  have hw_other : ∀ (j : Fin (t + 1)), j.val ≠ 0 → j.val ≠ 1 → ∀ p, w_j j p = 0 := by
    intro j h0 h1 p; dsimp only [w_j]; simp only [h0, h1, ↓reduceIte]
  have hlin_cancel : (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
      Polynomial.C (z_j j p : K) * (Polynomial.X : K[X]) ^ (p + shiftK G.k j.val)) = 0 := by
    have hsplit : (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
          Polynomial.C (z_j j p : K) * (Polynomial.X : K[X]) ^ (p + shiftK G.k j.val)) =
        (∑ p ∈ G.Bsmall, Polynomial.C (z_j j0 p : K) * (Polynomial.X : K[X]) ^ p) +
        (∑ p ∈ G.Bsmall, Polynomial.C (z_j j1 p : K) * (Polynomial.X : K[X]) ^ (p + G.k)) := by
      rw [← Finset.sum_subset (show ({j0, j1} : Finset (Fin (t + 1))) ⊆ Finset.univ from Finset.subset_univ _)]
      · rw [Finset.sum_pair hj0_ne_j1]; simp [j0, j1, shiftK]
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        have h0 : j.val ≠ 0 := fun h => hjnot.1 (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h => hjnot.2 (Fin.ext h)
        refine Finset.sum_eq_zero fun p _ => by rw [hz_other j h0 h1 p]; simp
    rw [hsplit]
    have hL1 : (∑ p ∈ G.Bsmall, Polynomial.C (z_j j1 p : K) * (Polynomial.X : K[X]) ^ (p + G.k)) =
        ∑ p ∈ G.Pprime, Polynomial.C (Z p : K) * (Polynomial.X : K[X]) ^ (p + G.k) := by
      symm
      rw [← Finset.sum_subset G.hP_sub (fun p _ hp => by simp [z_j, j1, hp])]
      refine Finset.sum_congr rfl fun p hp => by simp [z_j, j1, hp]
    have hL0 : (∑ p ∈ G.Bsmall, Polynomial.C (z_j j0 p : K) * (Polynomial.X : K[X]) ^ p) =
        -(∑ p ∈ G.Pprime, Polynomial.C (Z p : K) * (Polynomial.X : K[X]) ^ (p + G.k)) := by
      have hsub : G.Pprime.image (· + G.k) ⊆ G.Bsmall := by
        intro p hp; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp; exact G.hP_shift_sub u hu
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h => by omega), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' : u + G.k - G.k = u := Nat.add_sub_cancel u G.k
        simp only [z_j, j0, ite_true, show (0 : ℕ) ≠ 1 by decide, ite_false, hu', hu, and_self,
          Int.cast_neg, map_neg, neg_mul]
      · intro p _ hpNot
        have hcond : ¬ (p - G.k ∈ G.Pprime ∧ p = (p - G.k) + G.k) := by
          rintro ⟨hu, heq⟩; exact hpNot (Finset.mem_image.mpr ⟨p - G.k, hu, heq.symm⟩)
        simp [z_j, j0, hcond]
    rw [hL0, hL1, neg_add_cancel]
  have hW_eval : (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
        Polynomial.C (w_j j p : K) * (Polynomial.X : K[X]) ^ (2 * p + shiftK G.k j.val)) =
      -(∑ s ∈ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)) -
      (∑ s ∈ pairS \ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k)) -
      (∑ s ∈ pairS \ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)) := by
    have hsplit : (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
          Polynomial.C (w_j j p : K) * (Polynomial.X : K[X]) ^ (2 * p + shiftK G.k j.val)) =
        (∑ p ∈ G.Bsmall, Polynomial.C (w_j j0 p : K) * (Polynomial.X : K[X]) ^ (2 * p)) +
        (∑ p ∈ G.Bsmall, Polynomial.C (w_j j1 p : K) * (Polynomial.X : K[X]) ^ (2 * p + G.k)) := by
      rw [← Finset.sum_subset (show ({j0, j1} : Finset (Fin (t + 1))) ⊆ Finset.univ from Finset.subset_univ _)]
      · rw [Finset.sum_pair hj0_ne_j1]; simp [j0, j1, shiftK]
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        have h0 : j.val ≠ 0 := fun h => hjnot.1 (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h => hjnot.2 (Fin.ext h)
        refine Finset.sum_eq_zero fun p _ => by rw [hw_other j h0 h1 p]; simp
    rw [hsplit]
    have hW0 : (∑ p ∈ G.Bsmall, Polynomial.C (w_j j0 p : K) * (Polynomial.X : K[X]) ^ (2 * p)) =
        -(∑ s ∈ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)) -
        (∑ s ∈ pairS \ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k)) := by
      have hsub : pairS.image G.qOfSum ⊆ G.Bsmall := by
        intro p hp; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp; exact G.hq_mem s hs
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun s1 hs1 s2 hs2 h => G.hq_inj s1 hs1 s2 hs2 h)]
        have hpart : pairS = G.Iprime ∪ (pairS \ G.Iprime) := (Finset.union_sdiff_of_subset G.hI_sub).symm
        conv_lhs => change ∑ x ∈ pairS, _; rw [hpart]
        rw [Finset.sum_union Finset.disjoint_sdiff]
        have hA1 : (∑ s ∈ G.Iprime, Polynomial.C (w_j j0 (G.qOfSum s) : K) *
            (Polynomial.X : K[X]) ^ (2 * G.qOfSum s)) =
            -(∑ s ∈ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsP : s ∈ pairS := G.hI_sub hs
          have hex : ∃ s' ∈ pairS, G.qOfSum s' = G.qOfSum s := ⟨s, hsP, rfl⟩
          have hch : Classical.choose hex = s :=
            G.hq_inj _ (Classical.choose_spec hex).1 s hsP (Classical.choose_spec hex).2
          have h2q := G.hq_eq s hsP; simp only [hs, ↓reduceIte] at h2q
          simp only [w_j, j0, ↓reduceIte, hex, ↓reduceDIte, hch, h2q, Int.cast_neg, map_neg, neg_mul]
        have hA2 : (∑ s ∈ pairS \ G.Iprime, Polynomial.C (w_j j0 (G.qOfSum s) : K) *
            (Polynomial.X : K[X]) ^ (2 * G.qOfSum s)) =
            -(∑ s ∈ pairS \ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsP : s ∈ pairS := (Finset.mem_sdiff.mp hs).1
          have hsNI : s ∉ G.Iprime := (Finset.mem_sdiff.mp hs).2
          have hex : ∃ s' ∈ pairS, G.qOfSum s' = G.qOfSum s := ⟨s, hsP, rfl⟩
          have hch : Classical.choose hex = s :=
            G.hq_inj _ (Classical.choose_spec hex).1 s hsP (Classical.choose_spec hex).2
          have h2q := G.hq_eq s hsP; simp only [hsNI, ↓reduceIte] at h2q
          simp only [w_j, j0, ↓reduceIte, hex, ↓reduceDIte, hch, h2q, Int.cast_neg, map_neg, neg_mul]
        rw [hA1, hA2]; ring
      · intro p _ hpNot
        have hno : ¬ ∃ s ∈ pairS, G.qOfSum s = p := by
          rintro ⟨s, hs, rfl⟩; exact hpNot (Finset.mem_image_of_mem _ hs)
        simp [w_j, j0, hno]
    have hW1 : (∑ p ∈ G.Bsmall, Polynomial.C (w_j j1 p : K) * (Polynomial.X : K[X]) ^ (2 * p + G.k)) =
        -(∑ s ∈ pairS \ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)) := by
      have hsub : (pairS \ G.Iprime).image G.qOfSum ⊆ G.Bsmall := by
        intro p hp; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
        exact G.hq_mem s (Finset.mem_sdiff.mp hs).1
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun s1 hs1 s2 hs2 h =>
            G.hq_inj s1 (Finset.mem_sdiff.mp hs1).1 s2 (Finset.mem_sdiff.mp hs2).1 h),
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsP : s ∈ pairS := (Finset.mem_sdiff.mp hs).1
        have hsNI : s ∉ G.Iprime := (Finset.mem_sdiff.mp hs).2
        have hex : ∃ s' ∈ pairS, s' ∉ G.Iprime ∧ G.qOfSum s' = G.qOfSum s := ⟨s, hsP, hsNI, rfl⟩
        have hch : Classical.choose hex = s :=
          G.hq_inj _ (Classical.choose_spec hex).1 s hsP (Classical.choose_spec hex).2.2
        have h2q := G.hq_eq s hsP; simp only [hsNI, ↓reduceIte] at h2q
        have hdeg : 2 * G.qOfSum s + G.k = s + 2 * G.k := by omega
        simp only [w_j, j1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hex, ↓reduceDIte, hch,
          hdeg, Int.cast_neg, map_neg, neg_mul]
      · intro p _ hpNot
        have hno : ¬ ∃ s ∈ pairS, s ∉ G.Iprime ∧ G.qOfSum s = p := by
          rintro ⟨s, hsP, hsNI, rfl⟩
          exact hpNot (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hsP, hsNI⟩))
        simp [w_j, j1, hno]
    rw [hW0, hW1]; ring
  have hQ_eval : Polynomial.C (2 : K)⁻¹ * (∑ j : Fin (t + 1), ∑ xy ∈ G.Bsmall.offDiag,
        Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
          (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + shiftK G.k j.val)) =
      (∑ s ∈ pairS, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k)) +
      (∑ s ∈ pairS, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)) := by
    have hsplit : (∑ j : Fin (t + 1), ∑ xy ∈ G.Bsmall.offDiag,
          Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
            (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + shiftK G.k j.val)) =
        (∑ xy ∈ G.Bsmall.offDiag, Polynomial.C ((z_j j0 xy.1 : K) * (z_j j0 xy.2 : K)) *
            (Polynomial.X : K[X]) ^ (xy.1 + xy.2)) +
        (∑ xy ∈ G.Bsmall.offDiag, Polynomial.C ((z_j j1 xy.1 : K) * (z_j j1 xy.2 : K)) *
            (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + G.k)) := by
      rw [← Finset.sum_subset (show ({j0, j1} : Finset (Fin (t + 1))) ⊆ Finset.univ from Finset.subset_univ _)]
      · rw [Finset.sum_pair hj0_ne_j1]; simp [j0, j1, shiftK]
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        have h0 : j.val ≠ 0 := fun h => hjnot.1 (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h => hjnot.2 (Fin.ext h)
        refine Finset.sum_eq_zero fun xy _ => by rw [hz_other j h0 h1 xy.1]; simp
    rw [hsplit]
    have hQ1 : (∑ xy ∈ G.Bsmall.offDiag, Polynomial.C ((z_j j1 xy.1 : K) * (z_j j1 xy.2 : K)) *
          (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + G.k)) =
        2 * ∑ s ∈ pairS, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k) := by
      have hsub : G.Pprime.offDiag ⊆ G.Bsmall.offDiag :=
        fun xy h => Finset.mem_offDiag.mpr ⟨G.hP_sub (Finset.mem_offDiag.mp h).1,
          G.hP_sub (Finset.mem_offDiag.mp h).2.1, (Finset.mem_offDiag.mp h).2.2⟩
      rw [← Finset.sum_subset hsub]
      · have h1 : (∑ xy ∈ G.Pprime.offDiag, Polynomial.C ((z_j j1 xy.1 : K) * (z_j j1 xy.2 : K)) *
            (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + G.k)) =
            ∑ xy ∈ G.Pprime.offDiag, Polynomial.C ((Z xy.1 : K) * (Z xy.2 : K)) *
              (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + G.k) :=
          Finset.sum_congr rfl fun xy hxy => by
            rw [Finset.mem_offDiag] at hxy; simp [z_j, j1, hxy.1, hxy.2.1]
        rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun xy : ℕ × ℕ => xy.1 + xy.2)
          (fun xy hxy => Finset.mem_image_of_mem _ hxy), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hf : (∑ xy ∈ G.Pprime.offDiag.filter (fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
            Polynomial.C ((Z xy.1 : K) * (Z xy.2 : K)) * (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + G.k)) =
            Polynomial.C ((∑ xy ∈ G.Pprime.offDiag.filter (fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
              (Z xy.1 : K) * (Z xy.2 : K))) * (Polynomial.X : K[X]) ^ (s + G.k) := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xy hxy => by rw [(Finset.mem_filter.mp hxy).2]
        rw [hf]
        have hd : (∑ xy ∈ G.Pprime.offDiag.filter (fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
            (Z xy.1 : K) * (Z xy.2 : K)) = 2 * (dSum s : K) := by
          have := congrArg (Int.castRingHom K) (hdSum_mul2 s)
          simpa using this.symm
        rw [hd, C_mul, map_ofNat]; ring
      · intro xy hxy hnot
        rw [Finset.mem_offDiag] at hxy
        by_cases h1 : xy.1 ∈ G.Pprime
        · have h2 : xy.2 ∉ G.Pprime := fun h2 => hnot (Finset.mem_offDiag.mpr ⟨h1, h2, hxy.2.2⟩)
          simp [z_j, j1, h2]
        · simp [z_j, j1, h1]
    have hQ0 : (∑ xy ∈ G.Bsmall.offDiag, Polynomial.C ((z_j j0 xy.1 : K) * (z_j j0 xy.2 : K)) *
          (Polynomial.X : K[X]) ^ (xy.1 + xy.2)) =
        2 * ∑ s ∈ pairS, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k) := by
      let sh : ℕ × ℕ → ℕ × ℕ := fun xy => (xy.1 + G.k, xy.2 + G.k)
      have hsh_inj : Function.Injective sh := fun a b h =>
        Prod.ext (by have := congrArg Prod.fst h; dsimp [sh] at this; omega)
          (by have := congrArg Prod.snd h; dsimp [sh] at this; omega)
      have hsub : G.Pprime.offDiag.image sh ⊆ G.Bsmall.offDiag := by
        intro xy hxy
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hxy
        rw [Finset.mem_offDiag] at hab ⊢
        exact ⟨G.hP_shift_sub ab.1 hab.1, G.hP_shift_sub ab.2 hab.2.1,
          fun h => hab.2.2 (by dsimp [sh] at h; omega)⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h => hsh_inj h)]
        have h1 : (∑ xy ∈ G.Pprime.offDiag,
            Polynomial.C ((z_j j0 (sh xy).1 : K) * (z_j j0 (sh xy).2 : K)) *
              (Polynomial.X : K[X]) ^ ((sh xy).1 + (sh xy).2)) =
            ∑ xy ∈ G.Pprime.offDiag, Polynomial.C ((Z xy.1 : K) * (Z xy.2 : K)) *
              (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + 2 * G.k) := by
          refine Finset.sum_congr rfl fun xy hxy => ?_
          rw [Finset.mem_offDiag] at hxy
          have h1' : xy.1 + G.k - G.k = xy.1 := Nat.add_sub_cancel xy.1 G.k
          have h2' : xy.2 + G.k - G.k = xy.2 := Nat.add_sub_cancel xy.2 G.k
          simp only [sh, z_j, j0, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, h1', h2',
            hxy.1, hxy.2.1, and_self, Int.cast_neg, neg_mul_neg]
          rw [show xy.1 + G.k + (xy.2 + G.k) = xy.1 + xy.2 + 2 * G.k by omega]
        rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun xy : ℕ × ℕ => xy.1 + xy.2)
          (fun xy hxy => Finset.mem_image_of_mem _ hxy), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hf : (∑ xy ∈ G.Pprime.offDiag.filter (fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
            Polynomial.C ((Z xy.1 : K) * (Z xy.2 : K)) * (Polynomial.X : K[X]) ^ (xy.1 + xy.2 + 2 * G.k)) =
            Polynomial.C ((∑ xy ∈ G.Pprime.offDiag.filter (fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
              (Z xy.1 : K) * (Z xy.2 : K))) * (Polynomial.X : K[X]) ^ (s + 2 * G.k) := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xy hxy => by rw [(Finset.mem_filter.mp hxy).2]
        rw [hf]
        have hd : (∑ xy ∈ G.Pprime.offDiag.filter (fun xy : ℕ × ℕ => xy.1 + xy.2 = s),
            (Z xy.1 : K) * (Z xy.2 : K)) = 2 * (dSum s : K) := by
          have := congrArg (Int.castRingHom K) (hdSum_mul2 s)
          simpa using this.symm
        rw [hd, C_mul, map_ofNat]; ring
      · intro xy hxy hnot
        rw [Finset.mem_offDiag] at hxy
        by_cases h1 : xy.1 - G.k ∈ G.Pprime ∧ xy.1 = (xy.1 - G.k) + G.k
        · have h2 : ¬ (xy.2 - G.k ∈ G.Pprime ∧ xy.2 = (xy.2 - G.k) + G.k) := by
            rintro ⟨hu2, heq2⟩
            refine hnot (Finset.mem_image.mpr ⟨(xy.1 - G.k, xy.2 - G.k),
              Finset.mem_offDiag.mpr ⟨h1.1, hu2, fun heq => hxy.2.2 (by omega)⟩, ?_⟩)
            ext <;> dsimp [sh] <;> omega
          simp [z_j, j0, h2]
        · simp [z_j, j0, h1]
    rw [hQ0, hQ1]
    have h2inv : Polynomial.C (2 : K)⁻¹ * (2 : K[X]) = 1 := by
      rw [← map_ofNat (Polynomial.C : K →+* K[X]) 2, ← C_mul, inv_mul_cancel₀ (by norm_num), map_one]
    set S1 : K[X] := ∑ s ∈ pairS, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k)
    set S2 : K[X] := ∑ s ∈ pairS, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)
    calc Polynomial.C (2 : K)⁻¹ * (2 * S2 + 2 * S1)
        = (Polynomial.C (2 : K)⁻¹ * 2) * S2 + (Polynomial.C (2 : K)⁻¹ * 2) * S1 := by ring
      _ = S1 + S2 := by rw [h2inv, one_mul, one_mul]; ring
  rw [hlin_cancel, zero_add, hW_eval, hQ_eval]
  have hpart1 : (∑ s ∈ pairS, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k)) =
      (∑ s ∈ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k)) +
      (∑ s ∈ pairS \ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset G.hI_sub]
  have hpart2 : (∑ s ∈ pairS, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)) =
      (∑ s ∈ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)) +
      (∑ s ∈ pairS \ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + 2 * G.k)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset G.hI_sub]
  rw [hpart1, hpart2]
  have hIeq : (∑ s ∈ G.Iprime, Polynomial.C (dSum s : K) * (Polynomial.X : K[X]) ^ (s + G.k)) =
      ∑ s ∈ G.Iprime, Polynomial.C (G.cVal e s : K) * Polynomial.X ^ (s + G.k) :=
    Finset.sum_congr rfl fun s hs => by rw [hdSum_I s hs]
  rw [hIeq]; ring

lemma core_backward {W : ℕ → Prop} {n0 : ℕ} (G : PrimeGrid W n0)
    (K : Type) [Field K] [CharZero K]
    {t : ℕ} (ht1 : 1 ≤ t) (_htn : t + 2 ≤ n0) {e : ℕ} (hWe : W e) :
    let B : Finset ℕ := insert G.pStar G.Bsmall
    ∃ (Xbase : Fin (t + 1) → RatFunc K),
      (∀ j, Xbase j ∈ Lring K (B : Set ℕ) ∧ (Xbase j)⁻¹ ∈ Lring K (B : Set ℕ)) ∧
      ∀ exps : Fin (t + 1) → ℤ,
        let T : RatFunc K := RatFunc.X
        let Xv : Fin (t + 1) → RatFunc K := fun j => Xbase j * (1 - T ^ G.pStar) ^ (exps j)
        let x : Fin t → RatFunc K := fun i => Xv i.succ
        let y : RatFunc K := (∏ j : Fin (t + 1), Xv j)⁻¹
        ∃ z : RatFunc K,
          (∀ i, x i ∈ Lring K (B : Set ℕ)) ∧
          y ∈ Lring K (B : Set ℕ) ∧
          z ∈ Lring K (B : Set ℕ) ∧
          solArity G t e x y z ∧
          (Polynomial.aeval T G.cPoly + (e : RatFunc K) * T ^ G.m +
            (∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) * (1 - x i)) + T ^ (2 * G.r) * z = Xv 0) := by
  classical
  intro B
  have hB_prime : ∀ p ∈ (B : Set ℕ), Nat.Prime p ∧ Odd p := by
    intro p hp; rw [Finset.mem_coe, Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · exact G.hpStar_prime
    · exact G.hB_prime p hpS
  have hB_pos : ∀ p ∈ (B : Set ℕ), 0 < p := fun p hp => (hB_prime p hp).1.pos
  have hBsB : (G.Bsmall : Set ℕ) ⊆ (B : Set ℕ) := fun p hp =>
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp)
  have hB_split : ∀ p ∈ B, p ∉ G.Bsmall → 2 * G.r < p := by
    intro p hp hpNot
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · exact G.hpStar_gt
    · exact (hpNot hpS).elim
  obtain ⟨Z, hZ⟩ := (G.hW_iff e).mp hWe
  let pairS : Finset ℕ := G.Pprime.offDiag.image (fun xy => xy.1 + xy.2)
  let dSum : ℕ → ℤ := fun s =>
    (∑ xy ∈ (G.Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s), Z xy.1 * Z xy.2) / 2
  have hdSum_mul2 : ∀ s, 2 * dSum s =
      ∑ xy ∈ (G.Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s), Z xy.1 * Z xy.2 := by
    intro s
    obtain ⟨q, hq⟩ := offDiag_sum_even G.Pprime Z s
    dsimp [dSum]; rw [hq]; omega
  have hdSum_I : ∀ s ∈ G.Iprime, dSum s = G.cVal e s := by
    intro s hs; have h1 := hdSum_mul2 s; rw [hZ s hs] at h1; omega
  let z_j : Fin (t + 1) → ℕ → ℤ := fun j p =>
    if j.val = 1 then (if p ∈ G.Pprime then Z p else 0)
    else if j.val = 0 then (if p - G.k ∈ G.Pprime ∧ p = (p - G.k) + G.k then -Z (p - G.k) else 0)
    else 0
  let w_j : Fin (t + 1) → ℕ → ℤ := fun j p =>
    if j.val = 0 then
      (if h : ∃ s ∈ pairS, G.qOfSum s = p then -(dSum (Classical.choose h)) else 0)
    else if j.val = 1 then
      (if h : ∃ s ∈ pairS, s ∉ G.Iprime ∧ G.qOfSum s = p then -(dSum (Classical.choose h)) else 0)
    else 0
  let a_j : Fin (t + 1) → ℕ → ℤ := fun j p => aOfZW (z_j j p) (w_j j p)
  let b_j : Fin (t + 1) → ℕ → ℤ := fun j p => bOfZW (z_j j p) (w_j j p)
  let T : RatFunc K := RatFunc.X
  let Xbase : Fin (t + 1) → RatFunc K := fun j =>
    ∏ p ∈ G.Bsmall, (1 - T ^ p) ^ (a_j j p) * (1 + T ^ p) ^ (b_j j p)
  have hXbase_L : ∀ j, Xbase j ∈ Lring K (B : Set ℕ) ∧ (Xbase j)⁻¹ ∈ Lring K (B : Set ℕ) :=
    fun j => prod_unit_mem_Lring hB_pos G.Bsmall hBsB (a_j j) (b_j j)
  refine ⟨Xbase, hXbase_L, fun exps => ?_⟩
  intro T' Xv x y
  have hT_L : T ∈ Lring K (B : Set ℕ) := Algebra.subset_adjoin (Or.inl rfl)
  have hT_D : T ∈ Dring K (B : Set ℕ) := Lring_le_Dring K _ hT_L
  have hpStar_memB : G.pStar ∈ (B : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hfac_pStar : ∀ n : ℤ, (1 - T ^ G.pStar) ^ n ∈ Lring K (B : Set ℕ) ∧
      ((1 - T ^ G.pStar) ^ n)⁻¹ ∈ Lring K (B : Set ℕ) := by
    intro n
    have h1 := prod_unit_mem_Lring (K := K) hB_pos {G.pStar} (by simpa using hpStar_memB)
      (fun _ => n) (fun _ => 0)
    simpa [T] using h1
  have hXv_L : ∀ j, Xv j ∈ Lring K (B : Set ℕ) ∧ (Xv j)⁻¹ ∈ Lring K (B : Set ℕ) := fun j =>
    ⟨(Lring K _).mul_mem (hXbase_L j).1 (hfac_pStar (exps j)).1,
      by dsimp [Xv]; rw [mul_inv]; exact (Lring K _).mul_mem (hXbase_L j).2 (hfac_pStar (exps j)).2⟩
  have hXv_ne : ∀ j, Xv j ≠ 0 := fun j => by
    have h1 : Xbase j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
      have hp0 := hB_pos p (hBsB hp)
      have hfac : (1 - T ^ p) * (1 + T ^ p) = 1 - T ^ (2 * p) := by rw [mul_comm 2 p, pow_mul]; ring
      have hne := one_sub_T_pow_ne_zero K (show 0 < 2 * p by omega)
      exact mul_ne_zero (zpow_ne_zero _ (left_ne_zero_of_mul (hfac.symm ▸ hne)))
        (zpow_ne_zero _ (right_ne_zero_of_mul (hfac.symm ▸ hne)))
    have h2 : (1 - T ^ G.pStar) ^ (exps j) ≠ 0 :=
      zpow_ne_zero _ (one_sub_T_pow_ne_zero K (hB_pos G.pStar hpStar_memB))
    exact mul_ne_zero h1 h2
  have hxL : ∀ i : Fin t, x i ∈ Lring K (B : Set ℕ) := fun i => (hXv_L i.succ).1
  have hyL : y ∈ Lring K (B : Set ℕ) := by
    dsimp [y]; rw [← Finset.prod_inv_distrib]
    exact (Lring K _).prod_mem fun j _ => (hXv_L j).2
  let cTot : ℤ[X] := G.cPoly + Polynomial.C (e : ℤ) * Polynomial.X ^ G.m
  have hcTot_aeval : Polynomial.aeval T cTot =
      Polynomial.aeval T G.cPoly + (e : RatFunc K) * T ^ G.m := by
    dsimp [cTot]; rw [map_add, map_mul, map_pow, aeval_C, aeval_X]; simp
  let num : RatFunc K := (∑ j : Fin (t + 1), T ^ (shiftK G.k j.val) * Xv j) -
    (Polynomial.aeval T cTot + ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)))
  have hnum_L : num ∈ Lring K (B : Set ℕ) :=
    (Lring K _).sub_mem
      ((Lring K _).sum_mem fun j _ => (Lring K _).mul_mem ((Lring K _).pow_mem hT_L _) (hXv_L j).1)
      ((Lring K _).add_mem
        (Algebra.adjoin_mono Set.subset_union_left (Polynomial.aeval_mem_adjoin_singleton ℤ T))
        ((Lring K _).sum_mem fun i _ => (Lring K _).pow_mem hT_L _))
  have hnum_D : num ∈ Dring K (B : Set ℕ) := Lring_le_Dring K _ hnum_L
  -- Show jetMap K B hB_pos (2 * G.r) num = 0!
  let φ := jetMap K (B : Set ℕ) hB_pos (2 * G.r)
  have hφ_T : φ ⟨T, hT_D⟩ = mkJ K (2 * G.r) Polynomial.X := jetMap_T hB_pos (2 * G.r) hT_D
  have hφ_Xv : ∀ j : Fin (t + 1), φ ⟨Xv j, Lring_le_Dring K _ (hXv_L j).1⟩ =
      mkJ K (2 * G.r) (1 + (∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ p) +
        (∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p)) +
        Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
          Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)) := by
    intro j
    obtain ⟨hbaseD, hjetB⟩ := jetMap_unit_prod_expand (K := K) hB_pos hBsB hBsB G.hB_lo
      (fun _ hp hnot => (hnot hp).elim) (a_j j) (b_j j)
    obtain ⟨hstarD, hjetS⟩ := jetMap_factor_gt (K := K) hB_pos (2 * G.r) hpStar_memB G.hpStar_gt.le (exps j) 0
    have hstar_eq : (1 - T ^ G.pStar) ^ (exps j) * (1 + T ^ G.pStar) ^ (0 : ℤ) = (1 - T ^ G.pStar) ^ (exps j) := by
      rw [zpow_zero, mul_one]
    have heq : (⟨Xv j, Lring_le_Dring K _ (hXv_L j).1⟩ : Dring K (B : Set ℕ)) =
        ⟨Xbase j, hbaseD⟩ * ⟨_, hstarD⟩ := Subtype.ext (by dsimp [Xv]; rw [hstar_eq])
    rw [heq, map_mul, hjetS, mul_one, hjetB]
    congr 1
    have hzw : ∀ p ∈ G.Bsmall, zOfAB (a_j j p) (b_j j p) = z_j j p ∧ wOfAB (a_j j p) (b_j j p) = w_j j p :=
      fun p _ => zw_of_ab_inv (z_j j p) (w_j j p)
    have h1 : (∑ p ∈ G.Bsmall, Polynomial.C (((if p ∈ G.Bsmall then zOfAB (a_j j p) (b_j j p) else 0) : ℤ) : K) * Polynomial.X ^ p) =
        ∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ p :=
      Finset.sum_congr rfl fun p hp => by simp only [hp, ↓reduceIte, (hzw p hp).1]
    have h2 : (∑ p ∈ G.Bsmall, Polynomial.C (((if p ∈ G.Bsmall then wOfAB (a_j j p) (b_j j p) else 0) : ℤ) : K) * Polynomial.X ^ (2 * p)) =
        ∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p) :=
      Finset.sum_congr rfl fun p hp => by simp only [hp, ↓reduceIte, (hzw p hp).2]
    have h3 : (∑ xy ∈ G.Bsmall.offDiag,
        Polynomial.C ((((if xy.1 ∈ G.Bsmall then zOfAB (a_j j xy.1) (b_j j xy.1) else 0) : ℤ) : K) *
          (((if xy.2 ∈ G.Bsmall then zOfAB (a_j j xy.2) (b_j j xy.2) else 0) : ℤ) : K)) *
          Polynomial.X ^ (xy.1 + xy.2)) =
        ∑ xy ∈ G.Bsmall.offDiag, Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2) :=
      Finset.sum_congr rfl fun xy hxy => by
        rw [Finset.mem_offDiag] at hxy
        simp only [hxy.1, hxy.2.1, ↓reduceIte, (hzw xy.1 hxy.1).1, (hzw xy.2 hxy.2.1).1]
    rw [h1, h2, h3]
  have hnum_jet0 : φ ⟨num, hnum_D⟩ = 0 := by
    let LHS_poly : K[X] :=
      (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
          Polynomial.C (z_j j p : K) * Polynomial.X ^ (p + shiftK G.k j.val)) +
      (∑ j : Fin (t + 1), ∑ p ∈ G.Bsmall,
          Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p + shiftK G.k j.val)) +
      Polynomial.C (2 : K)⁻¹ * ∑ j : Fin (t + 1), ∑ xy ∈ G.Bsmall.offDiag,
          Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
            Polynomial.X ^ (xy.1 + xy.2 + shiftK G.k j.val)
    let RHS_poly : K[X] :=
      ∑ s ∈ G.Iprime, Polynomial.C (G.cVal e s : K) * Polynomial.X ^ (s + G.k)
    have hφ_num : φ ⟨num, hnum_D⟩ = mkJ K (2 * G.r) (LHS_poly - RHS_poly) := by
      have hcTot_D : Polynomial.aeval T cTot ∈ Dring K (B : Set ℕ) :=
        Lring_le_Dring K _ (Algebra.adjoin_mono Set.subset_union_left (Polynomial.aeval_mem_adjoin_singleton ℤ T))
      have heq : (⟨num, hnum_D⟩ : Dring K (B : Set ℕ)) =
          (∑ j : Fin (t + 1), ⟨T, hT_D⟩ ^ (shiftK G.k j.val) * ⟨Xv j, Lring_le_Dring K _ (hXv_L j).1⟩) -
          (⟨Polynomial.aeval T cTot, hcTot_D⟩ + ∑ i : Fin t, ⟨T, hT_D⟩ ^ (shiftK G.k (i.val + 1))) := by
        apply Subtype.ext
        simp only [num, Subalgebra.coe_sub, Subalgebra.coe_add, subalg_val_sum,
          Subalgebra.coe_mul, Subalgebra.coe_pow]
      rw [heq, φ.map_sub, φ.map_add, ringHom_map_sum φ, ringHom_map_sum φ]
      have hterm : ∀ j : Fin (t + 1),
          φ (⟨T, hT_D⟩ ^ (shiftK G.k j.val) * ⟨Xv j, Lring_le_Dring K _ (hXv_L j).1⟩) =
          mkJ K (2 * G.r) ((Polynomial.X : K[X]) ^ (shiftK G.k j.val) +
            (∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ (p + shiftK G.k j.val)) +
            (∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p + shiftK G.k j.val)) +
            Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
              Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
                Polynomial.X ^ (xy.1 + xy.2 + shiftK G.k j.val)) := by
        intro j
        rw [φ.map_mul, map_pow φ, hφ_T, ← map_pow, hφ_Xv j, ← map_mul]
        congr 1
        have h1 : (Polynomial.X : K[X]) ^ shiftK G.k j.val *
            (∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ p) =
            ∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ (p + shiftK G.k j.val) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
        have h2 : (Polynomial.X : K[X]) ^ shiftK G.k j.val *
            (∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p)) =
            ∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p + shiftK G.k j.val) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
        have h3 : (Polynomial.X : K[X]) ^ shiftK G.k j.val *
            (Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
              Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)) =
            Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
              Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) *
                Polynomial.X ^ (xy.1 + xy.2 + shiftK G.k j.val) := by
          rw [← mul_assoc, mul_comm ((Polynomial.X : K[X]) ^ _), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun xy _ => by rw [pow_add]; ring
        calc (Polynomial.X : K[X]) ^ shiftK G.k j.val * _
            = (Polynomial.X : K[X]) ^ shiftK G.k j.val * 1 +
              (Polynomial.X : K[X]) ^ shiftK G.k j.val *
                (∑ p ∈ G.Bsmall, Polynomial.C (z_j j p : K) * Polynomial.X ^ p) +
              (Polynomial.X : K[X]) ^ shiftK G.k j.val *
                (∑ p ∈ G.Bsmall, Polynomial.C (w_j j p : K) * Polynomial.X ^ (2 * p)) +
              (Polynomial.X : K[X]) ^ shiftK G.k j.val *
                (Polynomial.C (2 : K)⁻¹ * ∑ xy ∈ G.Bsmall.offDiag,
                  Polynomial.C ((z_j j xy.1 : K) * (z_j j xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)) := by ring
          _ = _ := by rw [mul_one, h1, h2, h3]
      simp_rw [hterm]
      rw [← map_sum, jetMap_aeval_int hB_pos (2 * G.r) cTot hcTot_D]
      have hcTot_sum : cTot = 1 + ∑ s ∈ G.Iprime, Polynomial.C (G.cVal e s) * Polynomial.X ^ (s + G.k) :=
        G.hcPoly_eq e
      rw [hcTot_sum, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum]
      have htsum : (∑ i : Fin t, φ (⟨T, hT_D⟩ ^ (shiftK G.k (i.val + 1)))) =
          mkJ K (2 * G.r) (∑ i : Fin t, (Polynomial.X : K[X]) ^ (shiftK G.k (i.val + 1))) := by
        rw [ringHom_map_sum (mkJ K (2 * G.r))]
        refine Finset.sum_congr rfl fun i _ => by rw [map_pow φ, hφ_T, ← map_pow]
      rw [htsum, ← map_add, ← map_sub]
      congr 1
      have hmap_R : (∑ s ∈ G.Iprime,
            (Polynomial.C (G.cVal e s) * Polynomial.X ^ (s + G.k)).map (Int.castRingHom K)) = RHS_poly := by
        dsimp [RHS_poly]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Int.coe_castRingHom]
      rw [hmap_R]
      dsimp [LHS_poly]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Fin.sum_univ_succ, Fin.val_zero, show shiftK G.k 0 = 0 by rfl, pow_zero]
      have hsucc : (∑ i : Fin t, (Polynomial.X : K[X]) ^ (shiftK G.k i.succ.val)) =
          ∑ i : Fin t, (Polynomial.X : K[X]) ^ (shiftK G.k (i.val + 1)) := rfl
      rw [hsucc]; ring
    rw [hφ_num]
    have hpoly_eq : LHS_poly = RHS_poly := core_backward_poly_cancel G K ht1 Z hZ
    rw [hpoly_eq, sub_self, map_zero]
  obtain ⟨z, hzD, hz_eq⟩ := (jetMap_eq_zero_iff_dvd hB_pos (2 * G.r) ⟨num, hnum_D⟩).mp hnum_jet0
  have hzL : z ∈ Lring K (B : Set ℕ) := Lring_div_T_pow hB_pos (2 * G.r) hnum_L hzD hz_eq
  refine ⟨z, hxL, hyL, hzL, ?_, ?_⟩
  · have hX0_eq : Polynomial.aeval T G.cPoly + (e : RatFunc K) * T ^ G.m +
        (∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) * (1 - x i)) + T ^ (2 * G.r) * z = Xv 0 := by
      have h1 : T ^ (2 * G.r) * z = num := hz_eq.symm
      rw [h1]; dsimp [num]
      rw [Fin.sum_univ_succ, Fin.val_zero, show shiftK G.k 0 = 0 by rfl, pow_zero, one_mul, hcTot_aeval]
      have hsub : (∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) * (1 - x i)) +
          (∑ i : Fin t, T ^ (shiftK G.k i.succ.val) * Xv i.succ) =
          ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [x]; ring
      linear_combination hsub
    dsimp [solArity]
    rw [hX0_eq]
    have hprod_eq : (∏ i : Fin t, x i) * Xv 0 = ∏ j : Fin (t + 1), Xv j := by
      rw [Fin.prod_univ_succ]; dsimp [x]; ring
    dsimp [y]
    rw [mul_assoc, hprod_eq, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ => hXv_ne j)]
  · have h1 : T ^ (2 * G.r) * z = num := hz_eq.symm
    rw [h1]; dsimp [num]
    rw [Fin.sum_univ_succ, Fin.val_zero, show shiftK G.k 0 = 0 by rfl, pow_zero, one_mul, hcTot_aeval]
    have hsub : (∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) * (1 - x i)) +
        (∑ i : Fin t, T ^ (shiftK G.k i.succ.val) * Xv i.succ) =
        ∑ i : Fin t, T ^ (shiftK G.k (i.val + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by dsimp [x]; ring
    linear_combination hsub

end

end Punc
