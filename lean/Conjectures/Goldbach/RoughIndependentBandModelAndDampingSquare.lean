import Mathlib
open Finset
private noncomputable def bandμ (P S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) * (∏ p ∈ P \ S, (1 - (1 : ℝ) / (p : ℝ)))
private theorem band_union (P Q X Y : Finset ℕ) (hPQ : Disjoint P Q) (hX : X ⊆ P) (hY : Y ⊆ Q) :
    bandμ (P ∪ Q) (X ∪ Y) = bandμ P X * bandμ Q Y := by
  have hd : Disjoint X Y := hPQ.mono hX hY
  have hs : (P ∪ Q) \ (X ∪ Y) = (P \ X) ∪ (Q \ Y) := by
    ext i
    simp only [mem_sdiff, mem_union]
    have hdisj : i ∈ P → i ∈ Q → False := fun hp hq => Finset.disjoint_left.mp hPQ hp hq
    have hx : i ∈ X → i ∈ P := fun h => hX h
    have hy : i ∈ Y → i ∈ Q := fun h => hY h
    tauto
  unfold bandμ
  rw [prod_union hd, hs, prod_union (hPQ.mono (sdiff_subset : P \ X ⊆ P) (sdiff_subset : Q \ Y ⊆ Q))]
  ring
private theorem band_union_sum (P Q : Finset ℕ) (hPQ : Disjoint P Q) (w v : Finset ℕ → ℝ) :
    (∑ X ∈ (P ∪ Q).powerset, bandμ (P ∪ Q) X * w (X ∩ P) * v (X ∩ Q)) =
      (∑ X ∈ P.powerset, bandμ P X * w X) * (∑ Y ∈ Q.powerset, bandμ Q Y * v Y) := by
  classical
  have hsplit (X : Finset ℕ) (hX : X ⊆ P ∪ Q) : X = (X ∩ P) ∪ (X ∩ Q) := by
    ext i
    simp only [mem_union,mem_inter]
    have h : i ∈ X → i ∈ P ∪ Q := fun h => hX h
    simp only [mem_union] at h
    tauto
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product P.powerset Q.powerset (fun p => bandμ P p.1 * w p.1 * (bandμ Q p.2 * v p.2))]
  apply sum_nbij (fun X => (X ∩ P, X ∩ Q))
  · intro X hX
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro X hX Y hY H
    have HX := hsplit X (mem_powerset.mp hX)
    have HY := hsplit Y (mem_powerset.mp hY)
    rw [HX, HY]
    exact congrArg (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) H
  · intro p hp
    obtain ⟨hX,hY⟩ := mem_product.mp hp
    have hXS := mem_powerset.mp hX
    have hYS := mem_powerset.mp hY
    refine ⟨p.1 ∪ p.2, mem_powerset.mpr (union_subset (hXS.trans subset_union_left) (hYS.trans subset_union_right)), ?_⟩
    apply Prod.ext
    · ext i; simp only [mem_inter,mem_union]
      have hx : i ∈ p.1 → i ∈ P := fun h => hXS h
      have hy : i ∈ p.2 → i ∈ Q := fun h => hYS h
      have hdisj : i ∈ P → i ∈ Q → False := fun hp hq => Finset.disjoint_left.mp hPQ hp hq
      tauto
    · ext i; simp only [mem_inter,mem_union]
      have hx : i ∈ p.1 → i ∈ P := fun h => hXS h
      have hy : i ∈ p.2 → i ∈ Q := fun h => hYS h
      have hdisj : i ∈ P → i ∈ Q → False := fun hp hq => Finset.disjoint_left.mp hPQ hp hq
      tauto
  · intro X hX
    conv_lhs => rw [hsplit X (mem_powerset.mp hX)]
    have hsplitP : ((X ∩ P) ∪ (X ∩ Q)) ∩ P = X ∩ P := by
      ext i; simp only [mem_inter,mem_union]
      have hdisj : i ∈ P → i ∈ Q → False := fun hp hq => Finset.disjoint_left.mp hPQ hp hq
      tauto
    have hsplitQ : ((X ∩ P) ∪ (X ∩ Q)) ∩ Q = X ∩ Q := by
      ext i; simp only [mem_inter,mem_union]
      have hdisj : i ∈ P → i ∈ Q → False := fun hp hq => Finset.disjoint_left.mp hPQ hp hq
      tauto
    rw [hsplitP,hsplitQ,band_union P Q _ _ hPQ inter_subset_right inter_subset_right]
    ring
private theorem band_factor {ι : Type} [DecidableEq ι] (I : Finset ι)
    (P : ι → Finset ℕ) (w : ι → Finset ℕ → ℝ)
    (hP : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j)) :
    (∑ X ∈ (I.biUnion P).powerset, bandμ (I.biUnion P) X * ∏ i ∈ I, w i (X ∩ P i)) =
      ∏ i ∈ I, ∑ X ∈ (P i).powerset, bandμ (P i) X * w i X := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [bandμ]
  | insert i I hi ih =>
    have hd : Disjoint (P i) (I.biUnion P) := (disjoint_biUnion_right _ _ _).mpr fun j hj => hP i (mem_insert_self ..) j (mem_insert_of_mem hj) (by aesop)
    have hPi : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → Disjoint (P j) (P k) :=
      fun j hj k hk h => hP j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) h
    rw [biUnion_insert, prod_insert hi, ← ih hPi, ← band_union_sum _ _ hd]
    apply sum_congr rfl
    intro X hX
    rw [prod_insert hi]
    have hE : (∏ j ∈ I,w j (X ∩ P j)) = ∏ j ∈ I, w j ((X ∩ I.biUnion P) ∩ P j) := by
      apply prod_congr rfl
      intro j hj
      congr 1
      ext k
      simp only [mem_inter,mem_biUnion]
      exact ⟨fun h => ⟨⟨h.1, ⟨j,hj,h.2⟩⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    rw [hE]
    ring

theorem Conjectures.Goldbach.RoughIndependentBandModelAndDampingSquare : (by
  classical
  exact
    (let μ : Finset ℕ → Finset ℕ → ℝ := fun P S =>
        (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) * (∏ p ∈ P \ S, (1 - (1 : ℝ) / (p : ℝ)));
      (∀ P : Finset ℕ, (∀ p ∈ P, 2 ≤ p) →
        (∑ S ∈ P.powerset, μ P S) = 1 ∧
        (∑ S ∈ P.powerset.filter (fun S => S.card = 1), μ P S) =
          (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)) ∧
        (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤
          ∑ S ∈ P.powerset.filter (fun S => S.card = 1), μ P S) ∧
      (∀ (q : ℝ) (j : ℕ), 0 < q → q < 1 →
        (if j = 0 then (0 : ℝ) else (j : ℝ) * q ^ (j - 1)) ≤ 1 / (1 - q) ^ 2) ∧
      (∀ (P S : Finset ℕ) (q : ℝ) (a : ℕ), (∀ p ∈ P, 2 ≤ p) → S ⊆ P →
        (∑ X ∈ P.powerset.filter (fun X => S ⊆ X), μ P X * q ^ (a * (X \ S).card)) =
          (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) * ∏ p ∈ P \ S, (1 - (1 - q ^ a) / (p : ℝ))) ∧
      (∀ (K : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → Finset ℕ → ℝ),
        (∀ i, ∀ p ∈ P i, 2 ≤ p) →
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
        let Pfull : Finset ℕ := Finset.univ.biUnion P
        (∑ X ∈ Pfull.powerset, μ Pfull X * ∏ i : Fin K, w i (X ∩ P i)) =
          ∏ i : Fin K, ∑ Y ∈ (P i).powerset, μ (P i) Y * w i Y ∧
        (∑ X ∈ Pfull.powerset, μ Pfull X * (∏ i : Fin K, w i (X ∩ P i)) ^ 2) =
          ∏ i : Fin K, ∑ Y ∈ (P i).powerset, μ (P i) Y * (w i Y) ^ 2))) := by
  classical
  dsimp only
  change (∀ P : Finset ℕ, _ → (∑ S ∈ P.powerset, bandμ P S) = 1 ∧
      (∑ S ∈ P.powerset.filter (fun S => S.card = 1), bandμ P S) = _ ∧ _) ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP
    have hsum : (∑ S ∈ P.powerset, bandμ P S) = 1 := by
      unfold bandμ
      rw [← prod_add]
      simp
    refine ⟨hsum, ?_, ?_⟩
    · have hsingle : P.powerset.filter (fun S => S.card = 1) = P.powersetCard 1 := by
        ext S; simp [mem_powersetCard]
      rw [hsingle,powersetCard_one,sum_map]
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
      have hz : (p : ℝ) ≠ 0 := by linarith
      have hz1 : (p : ℝ) - 1 ≠ 0 := by linarith
      simp only [bandμ,Function.Embedding.coeFn_mk,prod_singleton,sdiff_singleton_eq_erase]
      rw [← prod_erase_mul _ _ hp]
      field_simp
    · have hsingle : P.powerset.filter (fun S => S.card = 1) = P.powersetCard 1 := by
        ext S; simp [mem_powersetCard]
      rw [hsingle,powersetCard_one,sum_map,mul_sum]
      apply sum_le_sum
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
      have hp0 : 0 < (p : ℝ) := by linarith
      simp only [Function.Embedding.coeFn_mk,prod_singleton,sdiff_singleton_eq_erase]
      rw [← prod_erase_mul _ _ hp]
      have hprod : 0 ≤ ∏ q ∈ P.erase p, (1 - (1 : ℝ) / q) := by
        apply prod_nonneg
        intro q hq
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hP q (mem_of_mem_erase hq)
        have hq0 : 0 < (q : ℝ) := by linarith
        rw [sub_nonneg,div_le_iff₀ hq0,one_mul]
        linarith
      have hfac : 1 - (1 : ℝ) / p ≤ 1 := by linarith [show 0 ≤ (1 : ℝ) / p by positivity]
      have H := mul_le_mul_of_nonneg_left hfac hprod
      have H2 := mul_le_mul_of_nonneg_right H (show 0 ≤ (1 : ℝ) / p by positivity)
      nlinarith
  · intro q j hq hq1
    split_ifs with hj
    · positivity
    · have hm : j ≠ 0 := hj
      have hsum : (j : ℝ) * q ^ (j - 1) ≤ ∑ i ∈ range j, q ^ i := by
        calc
          _ = ∑ _i ∈ range j, q ^ (j - 1) := by simp [sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum fun i hi => by
            have hip : i ≤ j - 1 := by have := mem_range.mp hi; omega
            calc
              q ^ (j - 1) = q ^ (j - 1 - i) * q ^ i := by rw [← pow_add, Nat.sub_add_cancel hip]
              _ ≤ q ^ i := by nlinarith [pow_le_one₀ hq.le hq1.le (n := j - 1 - i), pow_nonneg hq.le i]
      have hf : (∑ i ∈ range j, q ^ i) ≤ 1 / (1 - q) := by
        have hg' (n : ℕ) : (∑ i ∈ range n, q ^ i) * (1 - q) = 1 - q ^ n := by
          induction n with
          | zero => simp
          | succ n ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
        have hg := hg' j
        have hden : 0 < 1-q := by linarith
        apply (le_div_iff₀ hden).2
        nlinarith [pow_nonneg hq.le j]
      have H : 1 / (1 - q) ≤ 1 / (1 - q)^2 := by
        have hden : 0 < 1 - q := by linarith
        apply (div_le_div_iff₀ hden (sq_pos_of_pos hden)).2
        nlinarith
      exact hsum.trans (hf.trans H)
  · intro P S q a hP hS
    let Q := P \ S
    have hPQ : Disjoint S Q := disjoint_sdiff
    have hU : S ∪ Q = P := union_sdiff_of_subset hS
    have hbij : (∑ X ∈ P.powerset.filter (fun X => S ⊆ X), bandμ P X * q ^ (a * (X \ S).card)) =
        ∑ Y ∈ Q.powerset, bandμ S S * bandμ Q Y * q ^ (a * Y.card) := by
      apply sum_nbij (fun X => X \ S)
      · intro X hX
        exact mem_powerset.mpr (sdiff_subset_sdiff_left S (mem_powerset.mp (mem_filter.mp hX).1))
      · intro X hX Y hY H
        have hx := union_sdiff_of_subset (mem_filter.mp hX).2
        have hy := union_sdiff_of_subset (mem_filter.mp hY).2
        change X \ S = Y \ S at H
        rw [← hx,← hy,H]
      · intro Y hY
        have hy := mem_powerset.mp hY
        refine ⟨S ∪ Y,mem_filter.mpr ⟨mem_powerset.mpr (union_subset hS (hy.trans sdiff_subset)),subset_union_left⟩, ?_⟩
        ext i; simp only [mem_sdiff,mem_union]
        have H : i ∈ Y → i ∉ S := fun h => (mem_sdiff.mp (hy h)).2
        tauto
      · intro X hx
        have hXS := (mem_filter.mp hx).2
        have hX := mem_powerset.mp (mem_filter.mp hx).1
        have hY : X \ S ⊆ Q := sdiff_subset_sdiff_left S hX
        conv_lhs => rw [← hU,← union_sdiff_of_subset hXS]
        rw [band_union S Q S (X \ S) hPQ Subset.rfl hY]
        have he : (S ∪ X \ S) \ S = X \ S := by rw [union_sdiff_of_subset hXS]
        rw [he]
    change (∑ X ∈ P.powerset.filter (fun X => S ⊆ X), bandμ P X * q ^ (a * (X \ S).card)) = _
    rw [hbij]
    simp_rw [mul_assoc]
    rw [← mul_sum]
    have hsum : (∑ Y ∈ Q.powerset, bandμ Q Y * q ^ (a * Y.card)) =
        ∏ p ∈ Q, (1 - (1 - q ^ a) / (p : ℝ)) := by
      calc
        _ = ∑ Y ∈ Q.powerset, (∏ p ∈ Y, (1 / (p : ℝ)) * q ^ a) * ∏ p ∈ Q \ Y, (1 - (1 : ℝ) / p) := by
          apply sum_congr rfl
          intro Y _
          unfold bandμ
          rw [prod_mul_distrib,prod_const,← pow_mul]
          ring
        _ = _ := by
          rw [← prod_add]
          apply prod_congr rfl
          intro p hp
          ring
    rw [hsum]
    simp [bandμ,Q]
  · intro K P w hP hdisj
    have hdisj' : ∀ i ∈ (univ : Finset (Fin K)), ∀ j ∈ (univ : Finset (Fin K)), i ≠ j → Disjoint (P i) (P j) :=
      fun i _ j _ h => hdisj i j h
    constructor
    · exact band_factor univ P w hdisj'
    · change (∑ X ∈ (univ.biUnion P).powerset, bandμ (univ.biUnion P) X * (∏ i, w i (X ∩ P i)) ^ 2) = ∏ i, ∑ Y ∈ (P i).powerset, bandμ (P i) Y * (w i Y)^2
      rw [← band_factor univ P (fun i X => (w i X)^2) hdisj']
      apply sum_congr rfl
      intro X _
      rw [prod_pow]
