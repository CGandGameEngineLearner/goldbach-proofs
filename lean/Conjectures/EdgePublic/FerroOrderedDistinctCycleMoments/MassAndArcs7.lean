import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.MassAndArcs6

/-
Main theorem: ordered distinct cycle moments under positive magnetization
and periodic total-spin saturation.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section MassAndArcs7

private def odcmF (l p q : ℕ) (σ : Perm (Tor l)) : ℝ :=
  (∑ x : Tor l, ∑ y : Tor l, if σ.SameCycle x y then (0 : ℝ)
    else (len σ x : ℝ) ^ (p - 1) * (len σ y : ℝ) ^ (q - 1)) / (Vol l : ℝ) ^ (p + q)

private lemma pow_le_self_of_le1 {x : ℝ} {n : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hn : 1 ≤ n) :
    x ^ n ≤ x := by
  simpa using pow_le_pow_of_le_one hx0 hx1 hn

private lemma pV_nonneg {l : ℕ} (C : Finset (Tor l)) : 0 ≤ pV C :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma pV_le_one {l : ℕ} (C : Finset (Tor l)) : pV C ≤ 1 :=
  (div_le_one (by exact_mod_cast vol_pos l)).mpr
    (by exact_mod_cast (Finset.card_le_univ C).trans_eq (card_tor l))

private lemma numCyc_mul_comm' {X : Type*} [Fintype X] [DecidableEq X] (a b : Perm X) :
    numCyc (a * b) = numCyc (b * a) := by
  have heq : b.permCongr (a * b) = b * a := by
    apply Perm.ext; intro x; simp [Perm.mul_apply]
  rw [← heq, numCyc_conj]

private lemma odcm_cpq_le_one {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have h1 : (p - 1).factorial * (q - 1).factorial ≤ (p + q - 2).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ p + q - 2 by omega)
    rw [show p + q - 2 - (p - 1) = q - 1 by omega] at this
    have hcpos : 1 ≤ (p + q - 2).choose (p - 1) := Nat.choose_pos (by omega)
    nlinarith
  have h2 : 4 * (p + q - 2).factorial ≤ (p + q + 1).factorial := by
    set mm := p + q - 2
    have h1' : p + q + 1 = mm + 3 := by omega
    rw [h1', Nat.factorial_succ (mm + 2), Nat.factorial_succ (mm + 1), Nat.factorial_succ mm]
    have hc : 4 ≤ (mm + 3) * (mm + 2) * (mm + 1) :=
      calc 4 ≤ 5 * 4 * 3 := by omega
        _ ≤ (mm + 3) * (mm + 2) * (mm + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    nlinarith
  exact_mod_cast (by nlinarith : 4 * (p - 1).factorial * (q - 1).factorial ≤ (p + q + 1).factorial)

private lemma odcm_F_eq {l p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (σ : Perm (Tor l)) :
    odcmF l p q σ = ∑ C₁ ∈ cycRep σ, ∑ C₂ ∈ cycRep σ,
      if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q := by
  have hdj := cycRep_pairwiseDisjoint σ
  have hun : (cycRep σ).biUnion id = univ := by
    ext x; simp only [mem_biUnion, id_eq, cycRep, mem_image, mem_univ, true_and, iff_true]
    exact ⟨cycSet σ x, ⟨x, rfl⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
  unfold odcmF
  have hsum_eq : ∑ x : Tor l, ∑ y : Tor l, (if σ.SameCycle x y then (0 : ℝ)
        else (len σ x : ℝ) ^ (p - 1) * (len σ y : ℝ) ^ (q - 1)) =
      ∑ C₁ ∈ cycRep σ, ∑ x ∈ C₁, ∑ C₂ ∈ cycRep σ, ∑ y ∈ C₂,
        if σ.SameCycle x y then (0 : ℝ) else (len σ x : ℝ) ^ (p - 1) * (len σ y : ℝ) ^ (q - 1) := by
    have h1 : ∀ f : Tor l → ℝ, ∑ x : Tor l, f x = ∑ C ∈ cycRep σ, ∑ x ∈ C, f x := fun f => by
      conv_lhs => rw [← hun]
      exact Finset.sum_biUnion hdj
    rw [h1]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h1 _
  rw [hsum_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun C₂ hC₂ => ?_
  obtain ⟨x₁, _, hx₁⟩ := mem_image.mp hC₁; obtain ⟨x₂, _, hx₂⟩ := mem_image.mp hC₂
  have hl1 : ∀ x ∈ C₁, len σ x = C₁.card := fun x hx => by
    rw [← hx₁] at hx ⊢; rw [card_cycSet, ← len_eq_minimalPeriod, len_same ((mem_cycSet σ x₁ x).mp hx)]
  have hl2 : ∀ y ∈ C₂, len σ y = C₂.card := fun y hy => by
    rw [← hx₂] at hy ⊢; rw [card_cycSet, ← len_eq_minimalPeriod, len_same ((mem_cycSet σ x₂ y).mp hy)]
  by_cases heq : C₁ = C₂
  · subst heq; simp only [ite_true]
    refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun x hx =>
      Finset.sum_eq_zero fun y hy => ite_eq_left (by
        rw [← hx₁] at hx hy
        exact ((mem_cycSet σ x₁ x).mp hx).symm.trans ((mem_cycSet σ x₁ y).mp hy))))
  · rw [ite_eq_right heq]
    have hns : ∀ x ∈ C₁, ∀ y ∈ C₂, ¬σ.SameCycle x y := fun x hx y hy hs => heq (by
      rw [← hx₁] at hx ⊢; rw [← hx₂] at hy ⊢
      exact cycSet_eq_of_sameCycle (((mem_cycSet σ x₁ x).mp hx).trans (hs.trans ((mem_cycSet σ x₂ y).mp hy).symm)))
    have hsum : ∑ x ∈ C₁, ∑ y ∈ C₂, (if σ.SameCycle x y then (0 : ℝ)
          else (len σ x : ℝ) ^ (p - 1) * (len σ y : ℝ) ^ (q - 1)) =
        (C₁.card : ℝ) ^ p * (C₂.card : ℝ) ^ q := by
      calc _ = ∑ _x ∈ C₁, ∑ _y ∈ C₂, (C₁.card : ℝ) ^ (p - 1) * (C₂.card : ℝ) ^ (q - 1) :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
              rw [ite_eq_right (hns x hx y hy), hl1 x hx, hl2 y hy]
        _ = (C₁.card : ℝ) * (C₂.card : ℝ) * ((C₁.card : ℝ) ^ (p - 1) * (C₂.card : ℝ) ^ (q - 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ = _ := by
            have h1 : (C₁.card : ℝ) * (C₁.card : ℝ) ^ (p - 1) = (C₁.card : ℝ) ^ p := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            have h2 : (C₂.card : ℝ) * (C₂.card : ℝ) ^ (q - 1) = (C₂.card : ℝ) ^ q := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            linear_combination (C₂.card : ℝ) ^ q * h1 + (C₁.card : ℝ) * (C₁.card : ℝ) ^ (p - 1) * h2
    rw [hsum]; unfold pV; rw [div_pow, div_pow, pow_add]; field_simp

private lemma odcm_F_bd {l p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (σ : Perm (Tor l)) :
    |odcmF l p q σ| ≤ 1 := by
  have hnn : 0 ≤ odcmF l p q σ := by
    rw [odcm_F_eq hp hq]
    exact Finset.sum_nonneg fun C₁ _ => Finset.sum_nonneg fun C₂ _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (pow_nonneg (pV_nonneg C₁) p) (pow_nonneg (pV_nonneg C₂) q)
  rw [abs_of_nonneg hnn, odcm_F_eq hp hq]
  calc _ ≤ ∑ C₁ ∈ cycRep σ, ∑ C₂ ∈ cycRep σ, pV C₁ * pV C₂ :=
        Finset.sum_le_sum fun C₁ _ => Finset.sum_le_sum fun C₂ _ => by
          split_ifs
          · exact mul_nonneg (pV_nonneg C₁) (pV_nonneg C₂)
          · exact mul_le_mul (pow_le_self_of_le1 (pV_nonneg C₁) (pV_le_one C₁) (by omega))
              (pow_le_self_of_le1 (pV_nonneg C₂) (pV_le_one C₂) (by omega))
              (pow_nonneg (pV_nonneg C₂) q) (pV_nonneg C₁)
    _ = (∑ C ∈ cycRep σ, pV C) * (∑ C ∈ cycRep σ, pV C) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = 1 := by rw [sum_cycRep_pV σ, one_mul]

private def odcmFmeet (l p q : ℕ) (S : Finset (Tor l)) (ρ : Perm (Tor l)) : ℝ :=
  ∑ C₁ ∈ (cycRep ρ).filter (fun C => ¬Disjoint C S),
  ∑ C₂ ∈ (cycRep ρ).filter (fun C => ¬Disjoint C S),
    if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q

private lemma odcm_unhit_pow_le {l k p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (π : Perm (Tor l)) (fx : Fin k → Tor l) :
    ∑ C ∈ (cycRep π).filter (fun C => Disjoint C (univ.image fx)), pV C ^ p ≤
      unhitBigMass δ π fx + δ := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have heq_u : (cycRep π).filter (fun C => Disjoint C (univ.image fx)) =
      (cycRep π).filter (fun C => C ∉ hitCycs π fx) := by
    ext C; simp only [mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (unhitBigMass_eq_disjoint δ π fx C h1).mpr h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, (unhitBigMass_eq_disjoint δ π fx C h1).mp h2⟩⟩
  rw [heq_u]
  calc _ ≤ ∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π fx),
          ((if δ * (Vol l : ℝ) ≤ (C.card : ℝ) then pV C else 0) + δ * pV C) := by
        refine Finset.sum_le_sum fun C _ => ?_
        by_cases hb : δ * (Vol l : ℝ) ≤ (C.card : ℝ)
        · rw [ite_eq_left hb]
          have := pow_le_self_of_le1 (pV_nonneg C) (pV_le_one C) (by omega : 1 ≤ p)
          linarith only [this, mul_nonneg hδ.le (pV_nonneg C)]
        · rw [ite_eq_right hb, zero_add]; push Not at hb
          have hlt : pV C ≤ δ := (div_le_iff₀ hVpos).mpr hb.le
          have hp2 : pV C ^ p ≤ pV C ^ 2 := pow_le_pow_of_le_one (pV_nonneg C) (pV_le_one C) hp
          nlinarith only [hlt, hp2, pV_nonneg C]
    _ = unhitBigMass δ π fx + δ * ∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π fx), pV C := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
        rw [← Finset.sum_filter]; unfold unhitBigMass; congr 1; ext C; simp [mem_filter]; tauto
    _ ≤ unhitBigMass δ π fx + δ := by
        have hs1 : ∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π fx), pV C ≤ 1 := by
          rw [← sum_cycRep_pV π]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C _ _ => pV_nonneg C
        nlinarith only [hs1, hδ]

private lemma odcm_F_diff_meet {l k p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ)
    (π : Perm (Tor l)) (fx : Fin k → Tor l) (hfx_inj : Function.Injective fx) (τ : Perm (Fin k)) :
    0 ≤ odcmF l p q (π * embPerm fx hfx_inj τ) - odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ) ∧
    odcmF l p q (π * embPerm fx hfx_inj τ) - odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ) ≤
      2 * unhitBigMass δ π fx + 2 * δ := by
  set S : Finset (Tor l) := univ.image fx
  set ρ := π * embPerm fx hfx_inj τ
  have hfix : ∀ x, x ∉ S → ρ x = π x := fun x hx => by
    change π (embPerm fx hfx_inj τ x) = π x
    have hne : ∀ i : Fin k, fx i ≠ x := fun i he => hx (mem_image.mpr ⟨i, mem_univ i, he⟩)
    rw [embPerm_apply_notMem hfx_inj τ hne]
  have hdisj_same : (cycRep ρ).filter (fun C => Disjoint C S) =
      (cycRep π).filter (fun C => Disjoint C S) := by
    have hcyc_fix : ∀ x0 : Tor l, Disjoint (cycSet π x0) S → cycSet ρ x0 = cycSet π x0 := fun x0 hd => by
      have hpow : ∀ n : ℕ, (ρ ^ n) x0 = (π ^ n) x0 := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
          exact hfix _ (Finset.disjoint_left.mp hd ((mem_cycSet π x0 _).mpr ⟨n, by simp⟩))
      ext y; simp only [mem_cycSet]; constructor
      · intro hy; obtain ⟨n, hn⟩ := sameCycle_exists_nat ρ x0 y hy
        rw [hpow n] at hn; exact ⟨n, by simp [hn]⟩
      · intro hy; obtain ⟨n, hn⟩ := sameCycle_exists_nat π x0 y hy
        rw [← hpow n] at hn; exact ⟨n, by simp [hn]⟩
    have hcyc_fix_r : ∀ x0 : Tor l, Disjoint (cycSet ρ x0) S → cycSet π x0 = cycSet ρ x0 := fun x0 hd => by
      have hpow : ∀ n : ℕ, (π ^ n) x0 = (ρ ^ n) x0 := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
          exact (hfix _ (Finset.disjoint_left.mp hd ((mem_cycSet ρ x0 _).mpr ⟨n, by simp⟩))).symm
      ext y; simp only [mem_cycSet]; constructor
      · intro hy; obtain ⟨n, hn⟩ := sameCycle_exists_nat π x0 y hy
        rw [hpow n] at hn; exact ⟨n, by simp [hn]⟩
      · intro hy; obtain ⟨n, hn⟩ := sameCycle_exists_nat ρ x0 y hy
        rw [← hpow n] at hn; exact ⟨n, by simp [hn]⟩
    ext C; simp only [mem_filter, cycRep, mem_image, mem_univ, true_and]; constructor
    · rintro ⟨⟨x0, rfl⟩, hd⟩; exact ⟨⟨x0, hcyc_fix_r x0 hd⟩, hd⟩
    · rintro ⟨⟨x0, rfl⟩, hd⟩; exact ⟨⟨x0, hcyc_fix x0 hd⟩, hd⟩
  let M := (cycRep ρ).filter (fun C => ¬Disjoint C S)
  let U := (cycRep ρ).filter (fun C => Disjoint C S)
  have hMU_d : Disjoint M U := Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hMU_u : M ∪ U = cycRep ρ := by ext C; simp [M, U]; tauto
  have hsub_eq : odcmF l p q ρ - odcmFmeet l p q S ρ =
      (∑ C₁ ∈ U, ∑ C₂ ∈ cycRep ρ, if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) +
      (∑ C₁ ∈ M, ∑ C₂ ∈ U, if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) := by
    rw [odcm_F_eq hp hq ρ]; dsimp only [odcmFmeet]
    have hsplit1 : ∑ C₁ ∈ cycRep ρ, ∑ C₂ ∈ cycRep ρ, (if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) =
        (∑ C₁ ∈ M, ∑ C₂ ∈ cycRep ρ, if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) +
        (∑ C₁ ∈ U, ∑ C₂ ∈ cycRep ρ, if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) := by
      rw [← hMU_u, Finset.sum_union hMU_d]
    have hm_split : ∑ C₁ ∈ M, ∑ C₂ ∈ cycRep ρ, (if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) =
        (∑ C₁ ∈ M, ∑ C₂ ∈ M, if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) +
        (∑ C₁ ∈ M, ∑ C₂ ∈ U, if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← hMU_u, Finset.sum_union hMU_d]
    rw [hsplit1, hm_split]; change _ + _ + _ - _ = _; ring
  have hU_p : ∑ C ∈ U, pV C ^ p ≤ unhitBigMass δ π fx + δ := by
    rw [show U = (cycRep π).filter (fun C => Disjoint C S) from hdisj_same]
    exact odcm_unhit_pow_le hp hδ π fx
  have hU_q : ∑ C ∈ U, pV C ^ q ≤ unhitBigMass δ π fx + δ := by
    rw [show U = (cycRep π).filter (fun C => Disjoint C S) from hdisj_same]
    exact odcm_unhit_pow_le hq hδ π fx
  have hsum_q : ∑ C ∈ cycRep ρ, pV C ^ q ≤ 1 :=
    (Finset.sum_le_sum fun C _ => pow_le_self_of_le1 (pV_nonneg C) (pV_le_one C) (by omega)).trans_eq (sum_cycRep_pV ρ)
  have hsum_p : ∑ C ∈ M, pV C ^ p ≤ 1 :=
    (Finset.sum_le_sum fun C _ => pow_le_self_of_le1 (pV_nonneg C) (pV_le_one C) (by omega)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C _ _ => pV_nonneg C).trans_eq (sum_cycRep_pV ρ))
  have hterm_nn : ∀ C₁ C₂ : Finset (Tor l), 0 ≤ if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q := fun C₁ C₂ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg (pV_nonneg C₁) p) (pow_nonneg (pV_nonneg C₂) q)
  rw [hsub_eq]; constructor
  · exact add_nonneg (Finset.sum_nonneg fun C₁ _ => Finset.sum_nonneg fun C₂ _ => hterm_nn C₁ C₂)
      (Finset.sum_nonneg fun C₁ _ => Finset.sum_nonneg fun C₂ _ => hterm_nn C₁ C₂)
  · have t1 : ∑ C₁ ∈ U, ∑ C₂ ∈ cycRep ρ, (if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) ≤
        (∑ C₁ ∈ U, pV C₁ ^ p) * (∑ C₂ ∈ cycRep ρ, pV C₂ ^ q) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun C₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun C₂ _ => ?_
      split_ifs
      · exact mul_nonneg (pow_nonneg (pV_nonneg C₁) p) (pow_nonneg (pV_nonneg C₂) q)
      · exact le_rfl
    have t2 : ∑ C₁ ∈ M, ∑ C₂ ∈ U, (if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) ≤
        (∑ C₁ ∈ M, pV C₁ ^ p) * (∑ C₂ ∈ U, pV C₂ ^ q) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun C₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun C₂ _ => ?_
      split_ifs
      · exact mul_nonneg (pow_nonneg (pV_nonneg C₁) p) (pow_nonneg (pV_nonneg C₂) q)
      · exact le_rfl
    nlinarith only [t1, t2, hU_p, hU_q, hsum_q, hsum_p,
      Finset.sum_nonneg fun C (_ : C ∈ U) => pow_nonneg (pV_nonneg C) p,
      Finset.sum_nonneg fun C (_ : C ∈ U) => pow_nonneg (pV_nonneg C) q]

private lemma odcm_emb_eq_of_equiv {l k : ℕ} (fx : Fin k → Tor l) (hfx_inj : Function.Injective fx)
    (eS : Fin k ≃ univ.image fx) (heS : ∀ i, (eS i).1 = fx i) (τ : Perm (Fin k)) :
    embPerm fx hfx_inj τ = extendPerm (univ.image fx) (eS.permCongr τ) := by
  apply Perm.ext; intro x
  by_cases hx : x ∈ univ.image fx
  · obtain ⟨i, _, hi_eq⟩ := mem_image.mp hx
    have hi : eS i = ⟨x, hx⟩ := Subtype.ext ((heS i).trans hi_eq)
    have h1 : eS.symm ⟨x, hx⟩ = i := eS.symm_apply_eq.mpr hi.symm
    subst hi_eq
    rw [embPerm_apply_mem, extendPerm_mem (univ.image fx) _ ⟨fx i, hx⟩]
    change fx (τ i) = (eS (τ (eS.symm ⟨fx i, hx⟩))).1
    rw [h1, heS]
  · have hne : ∀ i : Fin k, fx i ≠ x := fun i he => hx (mem_image.mpr ⟨i, mem_univ i, he⟩)
    rw [embPerm_apply_notMem hfx_inj τ hne, extendPerm_notMem (univ.image fx) _ hx]

private lemma odcm_Fmeet_eq {l k p q : ℕ} (π : Perm (Tor l))
    (fx : Fin k → Tor l) (hfx_inj : Function.Injective fx)
    (eS : Fin k ≃ univ.image fx) (heS : ∀ i, (eS i).1 = fx i) (τ : Perm (Fin k)) :
    let s : Fin k → ℝ := fun i => (retTime π (univ.image fx) (eS i) : ℝ) / (Vol l : ℝ)
    odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ) =
      pairMom (eS.symm.permCongr (eS.permCongr τ * retPerm π (univ.image fx))) s p q := by
  intro s
  have hemb_eq := odcm_emb_eq_of_equiv fx hfx_inj eS heS τ
  let σ : Perm ↥(univ.image fx) := eS.permCongr τ
  have hpm := pairMom_mul_extend_meeting π (univ.image fx) σ p q
  dsimp only [odcmFmeet]; rw [hemb_eq]
  have hlhs : ∑ C₁ ∈ (cycRep (π * extendPerm (univ.image fx) σ)).filter (fun C => ¬Disjoint C (univ.image fx)),
      ∑ C₂ ∈ (cycRep (π * extendPerm (univ.image fx) σ)).filter (fun C => ¬Disjoint C (univ.image fx)),
        (if C₁ = C₂ then (0 : ℝ) else pV C₁ ^ p * pV C₂ ^ q) =
      (∑ C₁ ∈ (cycRep (π * extendPerm (univ.image fx) σ)).filter (fun C => ¬Disjoint C (univ.image fx)),
       ∑ C₂ ∈ (cycRep (π * extendPerm (univ.image fx) σ)).filter (fun C => ¬Disjoint C (univ.image fx)),
         if C₁ = C₂ then (0 : ℝ) else (C₁.card : ℝ) ^ p * (C₂.card : ℝ) ^ q) / (Vol l : ℝ) ^ (p + q) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun C₁ _ => ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun C₂ _ => ?_
    split_ifs
    · simp
    · unfold pV; rw [div_pow, div_pow, pow_add]; field_simp
  rw [hlhs, hpm]; unfold pairMom
  have hbij_mem : ∀ D ∈ cycRep (σ * retPerm π (univ.image fx)),
      D.image eS.symm ∈ cycRep (eS.symm.permCongr (σ * retPerm π (univ.image fx))) := by
    intro D hD; obtain ⟨y, _, rfl⟩ := mem_image.mp hD
    refine mem_image.mpr ⟨eS.symm y, mem_univ _, ?_⟩
    symm; ext i; rw [mem_image]; constructor
    · rintro ⟨a, ha, ha_eq⟩
      rw [mem_cycSet] at ha ⊢
      rw [← ha_eq]
      exact (sameCycle_conj eS.symm (σ * retPerm π (univ.image fx)) y a).mpr ha
    · intro hi
      rw [mem_cycSet] at hi
      refine ⟨eS i, (mem_cycSet _ _ _).mpr ((sameCycle_conj eS.symm (σ * retPerm π (univ.image fx)) y (eS i)).mp ?_),
        eS.symm_apply_apply i⟩
      simpa [eS.symm_apply_apply i] using hi
  have hbij_inj : ∀ D1 ∈ cycRep (σ * retPerm π (univ.image fx)), ∀ D2 ∈ cycRep (σ * retPerm π (univ.image fx)),
      D1.image eS.symm = D2.image eS.symm → D1 = D2 := fun _ _ _ _ he => by
    ext y; have := congrArg (eS.symm y ∈ ·) he; simpa [mem_image] using this
  have hbij_surj : ∀ E ∈ cycRep (eS.symm.permCongr (σ * retPerm π (univ.image fx))),
      ∃ D, ∃ (_ : D ∈ cycRep (σ * retPerm π (univ.image fx))), D.image eS.symm = E := by
    intro E hE; obtain ⟨i, _, rfl⟩ := mem_image.mp hE
    refine ⟨cycSet (σ * retPerm π (univ.image fx)) (eS i), mem_image_of_mem _ (mem_univ _), ?_⟩
    ext j; rw [mem_image]; constructor
    · rintro ⟨a, ha, ha_eq⟩
      rw [mem_cycSet] at ha ⊢
      rw [← ha_eq]
      have h1 := (sameCycle_conj eS.symm (σ * retPerm π (univ.image fx)) (eS i) a).mpr ha
      simpa [eS.symm_apply_apply i] using h1
    · intro hj
      rw [mem_cycSet] at hj
      refine ⟨eS j, (mem_cycSet _ _ _).mpr ((sameCycle_conj eS.symm (σ * retPerm π (univ.image fx)) (eS i) (eS j)).mp ?_),
        eS.symm_apply_apply j⟩
      simpa [eS.symm_apply_apply i, eS.symm_apply_apply j] using hj
  rw [Finset.sum_div]; refine Finset.sum_bij (fun D _ => D.image eS.symm) hbij_mem hbij_inj hbij_surj ?_
  intro D1 _
  rw [Finset.sum_div]; refine Finset.sum_bij (fun D _ => D.image eS.symm) hbij_mem hbij_inj hbij_surj ?_
  intro D2 _
  have heq_iff : D1 = D2 ↔ D1.image eS.symm = D2.image eS.symm :=
    ⟨fun h => by rw [h], fun h => by ext y; have := congrArg (eS.symm y ∈ ·) h; simpa [mem_image] using this⟩
  rw [if_congr heq_iff rfl rfl]; split_ifs
  · simp
  · have hs1 : ∑ i ∈ D1.image eS.symm, s i = (∑ y ∈ D1, (retTime π (univ.image fx) y : ℝ)) / (Vol l : ℝ) := by
      rw [Finset.sum_image (fun _ _ _ _ h => eS.symm.injective h), Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by simp [s]
    have hs2 : ∑ i ∈ D2.image eS.symm, s i = (∑ y ∈ D2, (retTime π (univ.image fx) y : ℝ)) / (Vol l : ℝ) := by
      rw [Finset.sum_image (fun _ _ _ _ h => eS.symm.injective h), Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by simp [s]
    rw [hs1, hs2, div_pow, div_pow, pow_add]; field_simp

private lemma odcm_num_eq {l k : ℕ} (π : Perm (Tor l))
    (fx : Fin k → Tor l) (hfx_inj : Function.Injective fx)
    (eS : Fin k ≃ univ.image fx) (heS : ∀ i, (eS i).1 = fx i) (τ : Perm (Fin k)) :
    (2 : ℝ) ^ ((numCyc (π * embPerm fx hfx_inj τ) : ℤ) - (numCyc π : ℤ)) =
      (2 : ℝ) ^ (-((hitCycs π fx).card : ℤ)) *
        (2 : ℝ) ^ numCyc (eS.symm.permCongr (eS.permCongr τ * retPerm π (univ.image fx))) := by
  have hemb_eq := odcm_emb_eq_of_equiv fx hfx_inj eS heS τ
  rw [hemb_eq, numCyc_mul_extend]
  have h1 : numCyc (eS.symm.permCongr (eS.permCongr τ * retPerm π (univ.image fx))) =
      numCyc (retPerm π (univ.image fx) * eS.permCongr τ) := by
    rw [numCyc_conj eS.symm, numCyc_mul_comm']
  have h2 : numCyc (retPerm π (univ.image fx)) = (hitCycs π fx).card := by
    unfold numCyc cycRep hitCycs
    refine Finset.card_bij (fun C hC => cycSet π (mem_image.mp hC).choose.1) ?_ ?_ ?_
    · intro C hC; obtain ⟨i, _, hi⟩ := mem_image.mp (mem_image.mp hC).choose.2
      exact mem_image.mpr ⟨i, mem_univ i, congrArg (cycSet π) hi⟩
    · intro C1 hC1 C2 hC2 heq
      have h1' := (mem_image.mp hC1).choose_spec.2
      have h2' := (mem_image.mp hC2).choose_spec.2
      rw [← h1', ← h2']; ext y; simp only [mem_cycSet, sameCycle_retPerm_iff]
      simpa [mem_cycSet] using congrArg (y.1 ∈ ·) heq
    · intro C hC; obtain ⟨i, _, rfl⟩ := mem_image.mp hC
      refine ⟨cycSet (retPerm π (univ.image fx)) (eS i), mem_image_of_mem _ (mem_univ _), ?_⟩
      have hsp := (mem_image.mp (mem_image_of_mem (cycSet (retPerm π (univ.image fx))) (mem_univ (eS i)))).choose_spec.2
      have hsc : (retPerm π (univ.image fx)).SameCycle
          (mem_image.mp (mem_image_of_mem (cycSet (retPerm π (univ.image fx))) (mem_univ (eS i)))).choose (eS i) :=
        (mem_cycSet _ _ _).mp (by rw [hsp]; exact (mem_cycSet _ _ _).mpr SameCycle.rfl)
      have hsc' := (sameCycle_retPerm_iff π (univ.image fx) _ _).mp hsc
      rw [heS i] at hsc'
      exact cycSet_eq_of_sameCycle hsc'
  rw [h1, ← h2, ← zpow_natCast (2 : ℝ) (numCyc _), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

private lemma odcm_Stot_eq_and_diff {l k : ℕ} {δ η : ℝ} (hδ : 0 < δ)
    (π : Perm (Tor l)) (fx : Fin k → Tor l) (eS : Fin k ≃ univ.image fx) :
    let Stot : ℝ := ∑ i : Fin k, (retTime π (univ.image fx) (eS i) : ℝ) / (Vol l : ℝ)
    0 ≤ Stot ∧ Stot ≤ 1 ∧ |Stot - η| ≤ |bigMass δ π - η| + unhitBigMass δ π fx + (k : ℝ) * δ := by
  intro Stot
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hStot_eq : Stot = ∑ C ∈ (cycRep π).filter (fun C => C ∈ hitCycs π fx), pV C := by
    have hsub_s : Stot = (∑ a : univ.image fx, (retTime π (univ.image fx) a : ℝ)) / (Vol l : ℝ) := by
      dsimp only [Stot]; rw [← Finset.sum_div]
      exact congrArg (· / (Vol l : ℝ)) (eS.sum_comp (fun a => (retTime π (univ.image fx) a : ℝ)))
    rw [hsub_s]; unfold pV; rw [← Finset.sum_div]; congr 1
    let Hhit := (cycRep π).filter (fun C => C ∈ hitCycs π fx)
    have hpart := arc_partition π (univ.image fx)
    have hcard_H : ∑ C ∈ Hhit, C.card = ∑ a : univ.image fx, retTime π (univ.image fx) a := by
      have hdj : Set.PairwiseDisjoint (Hhit : Set (Finset (Tor l))) id :=
        (cycRep_pairwiseDisjoint π).subset (Finset.filter_subset _ _)
      rw [show ∑ C ∈ Hhit, C.card = (Hhit.biUnion id).card from (Finset.card_biUnion hdj).symm]
      have hun : Hhit.biUnion id = (univ.sigma fun a : univ.image fx => Finset.range (retTime π (univ.image fx) a)).image
          (fun p => (π ^ p.2) p.1.1) := by
        ext x; simp only [mem_biUnion, id_eq, Hhit, mem_filter, cycRep, mem_image, mem_univ,
          true_and, mem_sigma, mem_range]; constructor
        · rintro ⟨_, ⟨⟨x0, rfl⟩, hhit⟩, hx⟩
          obtain ⟨i, _, hi⟩ := mem_image.mp hhit
          have hx' : x ∈ cycSet π (fx i) := hi.symm ▸ hx
          have hsc : π.SameCycle (fx i) x := (mem_cycSet π (fx i) x).mp hx'
          obtain ⟨p, hp, _⟩ := hpart x ⟨⟨fx i, mem_image_of_mem fx (mem_univ i)⟩, hsc⟩
          exact ⟨⟨p.1, p.2.1⟩, p.2.2, hp⟩
        · rintro ⟨⟨a, t⟩, ht, rfl⟩
          obtain ⟨i, _, hi⟩ := mem_image.mp a.2
          refine ⟨cycSet π a.1, ⟨⟨a.1, rfl⟩, mem_image.mpr ⟨i, mem_univ i, by rw [hi]⟩⟩,
            (mem_cycSet _ _ _).mpr ⟨t, by simp⟩⟩
      rw [hun, Finset.card_image_of_injOn]
      · simp [Finset.card_sigma]
      · rintro ⟨a1, t1⟩ hp1 ⟨a2, t2⟩ hp2 heq
        have h1 : t1 < retTime π (univ.image fx) a1 := mem_range.mp (mem_sigma.mp hp1).2
        have h2 : t2 < retTime π (univ.image fx) a2 := mem_range.mp (mem_sigma.mp hp2).2
        have huniq := (hpart ((π ^ t1) a1.1) ⟨a1, ⟨t1, by simp⟩⟩).unique
          (y₁ := ⟨a1, ⟨t1, h1⟩⟩) (y₂ := ⟨a2, ⟨t2, h2⟩⟩) rfl heq.symm
        obtain ⟨ha, ht⟩ := Sigma.mk.inj_iff.mp huniq
        subst ha
        have ht' : t1 = t2 := congrArg Fin.val (eq_of_heq ht)
        subst ht'; rfl
    exact_mod_cast hcard_H.symm
  have hStot_0 : 0 ≤ Stot := Finset.sum_nonneg fun _ _ => by positivity
  have hStot_1 : Stot ≤ 1 := by
    rw [hStot_eq, ← sum_cycRep_pV π]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C _ _ => pV_nonneg C
  have hlo : bigMass δ π - unhitBigMass δ π fx ≤ Stot := by
    rw [bigMass_eq_sum_cycRep, hStot_eq]; unfold unhitBigMass
    have hsub : (cycRep π).filter (fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)) \
        (cycRep π).filter (fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ) ∧ C ∉ hitCycs π fx) ⊆
        (cycRep π).filter (fun C => C ∈ hitCycs π fx) := by
      intro C hC; obtain ⟨h1, h2⟩ := mem_sdiff.mp hC
      simp only [mem_filter] at h1 h2 ⊢; exact ⟨h1.1, by tauto⟩
    have hsd := Finset.sum_sdiff
      (s₁ := (cycRep π).filter (fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ) ∧ C ∉ hitCycs π fx))
      (s₂ := (cycRep π).filter (fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)))
      (f := pV) (fun C hC => mem_filter.mpr ⟨(mem_filter.mp hC).1, (mem_filter.mp hC).2.1⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun C _ _ => pV_nonneg C
    linarith only [hsd, hle]
  have hhi : Stot ≤ bigMass δ π + (k : ℝ) * δ := by
    rw [hStot_eq, bigMass_eq_sum_cycRep]
    let Hsm := (cycRep π).filter (fun C => C ∈ hitCycs π fx ∧ (C.card : ℝ) < δ * (Vol l : ℝ))
    have hle : ∑ C ∈ (cycRep π).filter (fun C => C ∈ hitCycs π fx), pV C ≤
        ∑ C ∈ (cycRep π).filter (fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)), pV C +
        ∑ C ∈ Hsm, pV C := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun C h1 h2 =>
        not_lt.mpr (mem_filter.mp h1).2 (mem_filter.mp h2).2.2)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC => by
        rcases le_or_gt (δ * (Vol l : ℝ)) (C.card : ℝ) with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hC).1, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hC).1, (mem_filter.mp hC).2, h⟩))
        fun C _ _ => pV_nonneg C
    have hsm : ∑ C ∈ Hsm, pV C ≤ (k : ℝ) * δ := by
      have hc : Hsm.card ≤ k :=
        (Finset.card_le_card fun C hC => (mem_filter.mp hC).2.1).trans
          (Finset.card_image_le.trans_eq (Fintype.card_fin k))
      calc _ ≤ ∑ _C ∈ Hsm, δ := Finset.sum_le_sum fun C hC =>
            (div_le_iff₀ hVpos).mpr (mem_filter.mp hC).2.2.le
        _ = (Hsm.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ.le
    linarith only [hle, hsm]
  refine ⟨hStot_0, hStot_1, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hlo, neg_abs_le (bigMass δ π - η), (unhitBigMass_mem_Icc δ π fx).1, show 0 ≤ (k : ℝ) * δ by positivity]
  · linarith only [hhi, le_abs_self (bigMass δ π - η), (unhitBigMass_mem_Icc δ π fx).1]

private lemma odcm_retTime_le_len {l : ℕ} (π : Perm (Tor l)) (S : Finset (Tor l)) (a : S) :
    retTime π S a ≤ len π a.1 := by
  have hlen_pos : 0 < len π a.1 := by
    rw [len_eq_minimalPeriod]; refine Function.minimalPeriod_pos_of_mem_periodicPts ?_
    have hf : ¬Function.Injective (fun n : ℕ => (π ^ n) a.1) := not_injective_infinite_finite _
    rw [Function.Injective] at hf; push Not at hf
    obtain ⟨m1, m2, hm, hne⟩ := hf
    rcases lt_or_gt_of_ne hne with h1 | h2
    · refine ⟨m2 - m1, by omega, ?_⟩
      change (π ^ (m2 - m1)) a.1 = a.1
      exact (π ^ m1).injective (by rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h1.le]; exact hm.symm)
    · refine ⟨m1 - m2, by omega, ?_⟩
      change (π ^ (m1 - m2)) a.1 = a.1
      exact (π ^ m2).injective (by rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h2.le]; exact hm)
  have hper : (π ^ len π a.1) a.1 = a.1 := by
    rw [len_eq_minimalPeriod]
    exact (congrFun (Perm.coe_pow π _) a.1).symm.trans (Function.isPeriodicPt_minimalPeriod π a.1)
  by_contra hgt; push Not at hgt
  exact retTime_min π S a hlen_pos hgt (hper.symm ▸ a.2)

private lemma odcm_ew_bd {l k p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {δ η ε' : ℝ} (hδ : 0 < δ) (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (hε'_pos : 0 < ε') (hε'V : 8 ≤ ε' * (Vol l : ℝ))
    (π : Perm (Tor l)) (fx : Fin k → Tor l) (eS : Fin k ≃ univ.image fx) :
    let Mpq : ℝ := (p + q : ℕ) + 4
    let c_pq : ℝ := 4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ)
    let s : Fin k → ℝ := fun i => (retTime π (univ.image fx) (eS i) : ℝ) / (Vol l : ℝ)
    |(∑ τ' : Perm (Fin k), (2 : ℝ) ^ numCyc τ' * pairMom τ' s p q) / ((k + 1).factorial : ℝ) -
      η ^ (p + q) * c_pq| ≤
      2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') +
      Mpq * (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, fx i ∉ I then (1 : ℝ) else 0) +
      ((p + q : ℕ) : ℝ) * (|bigMass δ π - η| + unhitBigMass δ π fx + (k : ℝ) * δ) := by
  intro Mpq c_pq s
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hc_nn : 0 ≤ c_pq := by positivity
  have hc_le1 : c_pq ≤ 1 := odcm_cpq_le_one hp hq
  have hs0 : ∀ i, 0 ≤ s i := fun _ => div_nonneg (Nat.cast_nonneg _) hVpos.le
  set Stot : ℝ := ∑ i : Fin k, s i
  obtain ⟨hStot_0, hStot_1, hStot_diff⟩ := odcm_Stot_eq_and_diff (η := η) hδ π fx eS
  by_cases hmiss : ∃ I ∈ bigArcs π ε', ∀ i : Fin k, fx i ∉ I
  · rw [ite_eq_left hmiss, mul_one]
    have hpm_bd : |(∑ τ' : Perm (Fin k), (2 : ℝ) ^ numCyc τ' * pairMom τ' s p q) / ((k + 1).factorial : ℝ)| ≤ 1 := by
      have hnn : 0 ≤ (∑ τ' : Perm (Fin k), (2 : ℝ) ^ numCyc τ' * pairMom τ' s p q) / ((k + 1).factorial : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun τ' _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)) (by positivity)
      rw [abs_of_nonneg hnn]
      have hpm_le1 : ∀ τ' : Perm (Fin k), pairMom τ' s p q ≤ 1 := fun τ' => by
        unfold pairMom
        calc _ ≤ ∑ D1 ∈ cycRep τ', ∑ D2 ∈ cycRep τ', (∑ a ∈ D1, s a) * (∑ b ∈ D2, s b) :=
              Finset.sum_le_sum fun D1 _ => Finset.sum_le_sum fun D2 _ => by
                have hd1 : 0 ≤ ∑ a ∈ D1, s a := Finset.sum_nonneg fun _ _ => hs0 _
                have hd2 : 0 ≤ ∑ b ∈ D2, s b := Finset.sum_nonneg fun _ _ => hs0 _
                have hle1 : ∀ D : Finset (Fin k), ∑ a ∈ D, s a ≤ 1 := fun D =>
                  (Finset.sum_le_univ_sum_of_nonneg hs0).trans hStot_1
                split_ifs
                · exact mul_nonneg hd1 hd2
                · exact mul_le_mul (pow_le_self_of_le1 hd1 (hle1 D1) (by omega))
                    (pow_le_self_of_le1 hd2 (hle1 D2) (by omega)) (pow_nonneg hd2 q) hd1
          _ = (∑ D ∈ cycRep τ', ∑ a ∈ D, s a) * (∑ D ∈ cycRep τ', ∑ a ∈ D, s a) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = Stot * Stot := by
              have hsum_s : ∑ D ∈ cycRep τ', ∑ a ∈ D, s a = Stot := by
                have hbi := Finset.sum_biUnion (s := cycRep τ') (t := id) (f := s) (cycRep_pairwiseDisjoint τ')
                have hun : (cycRep τ').biUnion id = univ := by
                  ext i; simp only [mem_biUnion, id_eq, cycRep, mem_image, mem_univ, true_and, iff_true]
                  exact ⟨cycSet τ' i, ⟨i, rfl⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
                rw [hun] at hbi; exact hbi.symm
              rw [hsum_s]
          _ ≤ 1 := by nlinarith only [hStot_0, hStot_1]
      have hsum2 := ewens_sum_two k
      calc _ ≤ (∑ τ' : Perm (Fin k), (2 : ℝ) ^ numCyc τ') / ((k + 1).factorial : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ' _ =>
              (mul_le_mul_of_nonneg_left (hpm_le1 τ') (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)).trans_eq (mul_one _))
              (by positivity)
        _ = 1 := by rw [hsum2, div_self (by positivity)]
    have hL_bd : |η ^ (p + q) * c_pq| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hη_pos.le _) hc_nn)]
      nlinarith only [pow_le_one₀ hη_pos.le hη_le1 (n := p + q), hc_le1, hc_nn]
    have hMpq2 : 2 ≤ Mpq := by dsimp only [Mpq]; linarith only [Nat.cast_nonneg (α := ℝ) (p + q)]
    have htri := abs_sub ((∑ τ' : Perm (Fin k), (2 : ℝ) ^ numCyc τ' * pairMom τ' s p q) / ((k + 1).factorial : ℝ))
      (η ^ (p + q) * c_pq)
    have hbm_nn : 0 ≤ |bigMass δ π - η| + unhitBigMass δ π fx + (k : ℝ) * δ := add_nonneg (add_nonneg (abs_nonneg _) (unhitBigMass_mem_Icc δ π fx).1) (mul_nonneg (Nat.cast_nonneg k) hδ.le)
    linarith only [htri, hpm_bd, hL_bd, hMpq2,
      show 0 ≤ 2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') by positivity,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (p + q)) hbm_nn]
  · rw [ite_eq_right hmiss, mul_zero, add_zero]
    push Not at hmiss
    have hs_max : ∀ i : Fin k, s i ≤ 2 * ε' := fun i => by
      dsimp only [s]; rw [div_le_iff₀ hVpos]
      by_cases hb : ε' * (Vol l : ℝ) ≤ (len π (eS i).1 : ℝ)
      · refine retTime_le_of_hit_all_bigArcs hε'_pos hε'V (fun I hI => ?_) (eS i) hb
        obtain ⟨j, hjI⟩ := hmiss I hI
        exact Finset.not_disjoint_iff.mpr ⟨fx j, hjI, mem_image_of_mem fx (mem_univ j)⟩
      · push Not at hb
        have : (retTime π (univ.image fx) (eS i) : ℝ) ≤ (len π (eS i).1 : ℝ) := by
          exact_mod_cast odcm_retTime_le_len π (univ.image fx) (eS i)
        linarith only [this, hb, mul_pos hε'_pos hVpos]
    have hew := ewens_arc_moment hp hq s (2 * ε') Stot hs0 (by positivity) hs_max rfl
    have hS_pow : Stot ^ (p + q - 1) ≤ 1 := pow_le_one₀ hStot_0 hStot_1
    have hdiff_L : |Stot ^ (p + q) * c_pq - η ^ (p + q) * c_pq| ≤ ((p + q : ℕ) : ℝ) * |Stot - η| := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hc_nn]
      calc _ ≤ ((p + q : ℕ) : ℝ) * |Stot - η| * 1 :=
            mul_le_mul (pow_sub_pow_abs_le hStot_0 hStot_1 hη_pos.le hη_le1 (p + q)) hc_le1 hc_nn (by positivity)
        _ = _ := mul_one _
    have htri := abs_sub_le ((∑ τ' : Perm (Fin k), (2 : ℝ) ^ numCyc τ' * pairMom τ' s p q) / ((k + 1).factorial : ℝ))
      (Stot ^ (p + q) * c_pq) (η ^ (p + q) * c_pq)
    have h1' : 2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') * Stot ^ (p + q - 1) ≤
        2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') := by
      nlinarith only [hS_pow, show 0 ≤ 2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') by positivity]
    have h2' := mul_le_mul_of_nonneg_left hStot_diff (Nat.cast_nonneg (α := ℝ) (p + q))
    linarith only [htri, hew, hdiff_L, h1', h2']

private lemma odcm_inner_bd {l r k p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {δ η ε' : ℝ} (hδ : 0 < δ) (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (hε'_pos : 0 < ε') (hε'V : 8 ≤ ε' * (Vol l : ℝ))
    (π : Perm (Tor l)) (z : Tor l)
    (f : {f : Fin k → boxSet l r z // f ∈ injTuples k (boxSet l r z)}) :
    let Mpq : ℝ := (p + q : ℕ) + 4
    let c_pq : ℝ := 4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ)
    let L_val : ℝ := η ^ (p + q) * c_pq
    let fx : Fin k → Tor l := fun i => (f.1 i).1
    let D : ℝ := (2 : ℝ) ^ (-((hitCycs π fx).card : ℤ))
    |(k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
        (2 : ℝ) ^ ((numCyc (π * embPerm fx (fun _i _j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) : ℤ) - (numCyc π : ℤ)) *
          odcmF l p q (π * embPerm fx (fun _i _j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) -
      ((k + 1 : ℕ) : ℝ) * D * L_val| ≤
    ((k + 1 : ℕ) : ℝ) * D *
      (Mpq * unhitBigMass δ π fx +
       Mpq * (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, fx i ∉ I then (1 : ℝ) else 0) +
       2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') +
       Mpq * |bigMass δ π - η| + Mpq * (k : ℝ) * δ + 2 * δ) := by
  intro Mpq c_pq L_val fx D
  have hfx_inj : Function.Injective fx := fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)
  let eS : Fin k ≃ univ.image fx := Equiv.ofBijective (fun i => ⟨fx i, mem_image_of_mem fx (mem_univ i)⟩)
    ⟨fun _ _ h => hfx_inj (Subtype.mk.inj h),
     fun ⟨x, hx⟩ => by obtain ⟨i, _, hi⟩ := mem_image.mp hx; exact ⟨i, Subtype.ext hi⟩⟩
  have heS : ∀ i, (eS i).1 = fx i := fun _ => rfl
  let s : Fin k → ℝ := fun i => (retTime π (univ.image fx) (eS i) : ℝ) / (Vol l : ℝ)
  have havg_meet : (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
      (2 : ℝ) ^ ((numCyc (π * embPerm fx hfx_inj τ) : ℤ) - (numCyc π : ℤ)) *
        odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ) =
      ((k + 1 : ℕ) : ℝ) * D *
        ((∑ τ' : Perm (Fin k), (2 : ℝ) ^ numCyc τ' * pairMom τ' s p q) / ((k + 1).factorial : ℝ)) := by
    simp_rw [odcm_num_eq π fx hfx_inj eS heS, odcm_Fmeet_eq π fx hfx_inj eS heS, mul_assoc, ← Finset.mul_sum]
    let τ0 : Perm (Fin k) := eS.symm.permCongr (retPerm π (univ.image fx))
    have hre : ∀ τ : Perm (Fin k), eS.symm.permCongr (eS.permCongr τ * retPerm π (univ.image fx)) = τ * τ0 :=
      fun τ => by ext i; simp [τ0, Equiv.permCongr_apply, Perm.mul_apply]
    simp_rw [hre]
    have hbij : ∑ τ : Perm (Fin k), (2 : ℝ) ^ numCyc (τ * τ0) * pairMom (τ * τ0) s p q =
        ∑ τ' : Perm (Fin k), (2 : ℝ) ^ numCyc τ' * pairMom τ' s p q :=
      Fintype.sum_equiv (Equiv.mulRight τ0) _ _ (fun _ => rfl)
    rw [hbij, Nat.factorial_succ k]; push_cast
    field_simp; ring
  have hwt_avg : (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
      (2 : ℝ) ^ ((numCyc (π * embPerm fx hfx_inj τ) : ℤ) - (numCyc π : ℤ)) =
      ((k + 1 : ℕ) : ℝ) * D := avg_embPerm_weight π fx hfx_inj
  have hdiff_avg : |(k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
      (2 : ℝ) ^ ((numCyc (π * embPerm fx hfx_inj τ) : ℤ) - (numCyc π : ℤ)) *
        odcmF l p q (π * embPerm fx hfx_inj τ) -
      (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
        (2 : ℝ) ^ ((numCyc (π * embPerm fx hfx_inj τ) : ℤ) - (numCyc π : ℤ)) *
          odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ)| ≤
      ((k + 1 : ℕ) : ℝ) * D * (2 * unhitBigMass δ π fx + 2 * δ) := by
    let wt : Perm (Fin k) → ℝ := fun τ => (2 : ℝ) ^ ((numCyc (π * embPerm fx hfx_inj τ) : ℤ) - (numCyc π : ℤ))
    have hrew_sum : (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k), wt τ * odcmF l p q (π * embPerm fx hfx_inj τ) -
        (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k), wt τ * odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ) =
        (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
          wt τ * (odcmF l p q (π * embPerm fx hfx_inj τ) - odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    change |(k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k), wt τ * odcmF l p q (π * embPerm fx hfx_inj τ) -
      (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k), wt τ * odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ)| ≤ _
    rw [hrew_sum, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Finset.sum_nonneg fun τ _ =>
        mul_nonneg (by dsimp only [wt]; positivity) (odcm_F_diff_meet hp hq hδ π fx hfx_inj τ).1)]
    calc _ ≤ (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k), wt τ * (2 * unhitBigMass δ π fx + 2 * δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ =>
            mul_le_mul_of_nonneg_left (odcm_F_diff_meet hp hq hδ π fx hfx_inj τ).2 (by dsimp only [wt]; positivity))
            (by positivity)
      _ = ((k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k), wt τ) * (2 * unhitBigMass δ π fx + 2 * δ) := by
          rw [← Finset.sum_mul, mul_assoc]
      _ = _ := by rw [hwt_avg]
  have hew := odcm_ew_bd hp hq hδ hη_pos hη_le1 hε'_pos hε'V π fx eS
  have hD_pos : 0 ≤ ((k + 1 : ℕ) : ℝ) * D := by positivity
  have htri := abs_sub_le ((k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
      (2 : ℝ) ^ ((numCyc (π * embPerm fx hfx_inj τ) : ℤ) - (numCyc π : ℤ)) * odcmF l p q (π * embPerm fx hfx_inj τ))
    ((k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
      (2 : ℝ) ^ ((numCyc (π * embPerm fx hfx_inj τ) : ℤ) - (numCyc π : ℤ)) *
        odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ))
    (((k + 1 : ℕ) : ℝ) * D * L_val)
  have hmeet_sub : |(k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
      (2 : ℝ) ^ ((numCyc (π * embPerm fx hfx_inj τ) : ℤ) - (numCyc π : ℤ)) *
        odcmFmeet l p q (univ.image fx) (π * embPerm fx hfx_inj τ) -
      ((k + 1 : ℕ) : ℝ) * D * L_val| ≤
      ((k + 1 : ℕ) : ℝ) * D *
        (2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') +
         Mpq * (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, fx i ∉ I then (1 : ℝ) else 0) +
         ((p + q : ℕ) : ℝ) * (|bigMass δ π - η| + unhitBigMass δ π fx + (k : ℝ) * δ)) := by
    rw [havg_meet, ← mul_sub, abs_mul, abs_of_nonneg hD_pos]
    exact mul_le_mul_of_nonneg_left hew hD_pos
  have hcomb : (2 * unhitBigMass δ π fx + 2 * δ) +
      (2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') +
       Mpq * (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, fx i ∉ I then (1 : ℝ) else 0) +
       ((p + q : ℕ) : ℝ) * (|bigMass δ π - η| + unhitBigMass δ π fx + (k : ℝ) * δ)) ≤
      Mpq * unhitBigMass δ π fx +
      Mpq * (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, fx i ∉ I then (1 : ℝ) else 0) +
      2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') +
      Mpq * |bigMass δ π - η| + Mpq * (k : ℝ) * δ + 2 * δ := by
    have hpq_le : ((p + q : ℕ) : ℝ) + 2 ≤ Mpq := by dsimp only [Mpq]; linarith
    have hu0 : 0 ≤ unhitBigMass δ π fx := (unhitBigMass_mem_Icc δ π fx).1
    have hb0 : 0 ≤ |bigMass δ π - η| := abs_nonneg _
    have hk0 : 0 ≤ (k : ℝ) * δ := by positivity
    nlinarith only [hpq_le, hu0, hb0, hk0]
  have hcmul := mul_le_mul_of_nonneg_left hcomb hD_pos
  linarith only [htri, hdiff_avg, hmeet_sub, hcmul]

private lemma odcm_jensen_sqrt_Z9 {l r : ℕ} {β δ Z9_bd : ℝ} (hβ : 0 < β) (hδ_pos : 0 < δ)
    (h2_z9 : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) < Z9_bd) :
    av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt (Z9Of (r := r) z π / δ)) ≤
      Real.sqrt (Z9_bd / δ) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hVne : (Vol l : ℝ) ≠ 0 := hVpos.ne'
  have hZ9_nn : ∀ (π : Perm (Tor l)) (z : Tor l), 0 ≤ Z9Of (r := r) z π :=
    fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set μ := av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π)
  have hμ_nn : 0 ≤ μ := by
    dsimp only [μ]; rw [av_eq_sum_prob]
    exact Finset.sum_nonneg fun π _ => mul_nonneg (prob_nonneg hβ.le π)
      (mul_nonneg (inv_nonneg.mpr hVpos.le) (Finset.sum_nonneg fun z _ => hZ9_nn π z))
  have hsq : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt (Z9Of (r := r) z π / δ)) ≤
      Real.sqrt (μ / δ) := by
    by_cases hμ0 : μ = 0
    · have hsum_z0 : ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) = 0 := by
        simpa [μ, av_eq_sum_prob] using hμ0
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun π _ =>
        mul_nonneg (prob_nonneg hβ.le π) (mul_nonneg (inv_nonneg.mpr hVpos.le)
          (Finset.sum_nonneg fun z _ => hZ9_nn π z))).mp hsum_z0
      have h0 : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt (Z9Of (r := r) z π / δ)) = 0 := by
        rw [av_eq_sum_prob]; refine Finset.sum_eq_zero fun π hπ => ?_
        rcases mul_eq_zero.mp (hterm0 π hπ) with hp0 | hrest
        · rw [hp0, zero_mul]
        · have hzs : ∑ z : Tor l, Z9Of (r := r) z π = 0 :=
            (mul_eq_zero.mp hrest).resolve_left (inv_ne_zero hVne)
          have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hZ9_nn π z).mp hzs
          have hs0 : ∑ z : Tor l, Real.sqrt (Z9Of (r := r) z π / δ) = 0 :=
            Finset.sum_eq_zero fun z hz => by rw [hz0 z hz, zero_div, Real.sqrt_zero]
          rw [hs0, mul_zero, mul_zero]
      rw [h0]; exact Real.sqrt_nonneg _
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
      set b := Real.sqrt (μ / δ)
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos hμ_pos hδ_pos)
      have hpt_j : ∀ π z, Real.sqrt (Z9Of (r := r) z π / δ) ≤
          (Z9Of (r := r) z π / δ) / (2 * b) + b / 2 := fun π z => by
        set a := Real.sqrt (Z9Of (r := r) z π / δ)
        have ha2 : a ^ 2 = Z9Of (r := r) z π / δ :=
          Real.sq_sqrt (div_nonneg (hZ9_nn π z) hδ_pos.le)
        have hdiff : a ^ 2 / (2 * b) + b / 2 - a = (a - b) ^ 2 / (2 * b) := by field_simp; ring
        have hnn : 0 ≤ (a - b) ^ 2 / (2 * b) := by positivity
        rw [← ha2]; linarith only [hdiff, hnn]
      calc _ ≤ av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
              ((Z9Of (r := r) z π / δ) / (2 * b) + b / 2)) := by
            simp_rw [av_eq_sum_prob]
            exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hpt_j π z) (inv_nonneg.mpr hVpos.le))
              (prob_nonneg hβ.le π)
        _ = (μ / δ) / (2 * b) + b / 2 := by
            have hstep : ∀ π : Perm (Tor l), (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
                ((Z9Of (r := r) z π / δ) / (2 * b) + b / 2) =
                ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) / (δ * (2 * b)) + b / 2 := fun π => by
              rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul,
                mul_add, ← Finset.sum_div, ← Finset.sum_div]
              field_simp
            simp_rw [av_eq_sum_prob, hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              prob_sum_one hβ.le, one_mul, ← mul_div_assoc, ← Finset.sum_div]
            dsimp only [μ]; rw [av_eq_sum_prob]; field_simp
        _ = b := by
            have hsq' : δ * b ^ 2 = μ := by
              have h1 : b ^ 2 = μ / δ := Real.sq_sqrt (div_nonneg hμ_nn hδ_pos.le)
              rw [h1]; field_simp
            field_simp; nlinarith only [hsq']
  exact hsq.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h2_z9.le hδ_pos.le))

private lemma odcm_unh_diff_le {l r k : ℕ} {β δ Z9_bd : ℝ} (hβ : 0 < β)
    (hr_le : r ≤ l + 2) (hk_le : k ≤ (r + 1) ^ 3) (hδ_pos : 0 < δ)
    (h2_z9 : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) < Z9_bd) :
    av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
        (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) * unhitBigMass δ π (fun i => (f i).1)) -
    av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
      (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f) ≤
      (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
      2 * (k : ℝ) * Real.sqrt (Z9_bd / δ) +
      (k : ℝ) ^ 2 * (3 * δ + 2 * Z9_bd) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hVne : (Vol l : ℝ) ≠ 0 := hVpos.ne'
  have hjens := odcm_jensen_sqrt_Z9 hβ hδ_pos h2_z9
  simp_rw [av_eq_sum_prob, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l,
          ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
           2 * (k : ℝ) * Real.sqrt (Z9Of (r := r) z π / δ) +
           (k : ℝ) ^ 2 * (3 * δ + 2 * Z9Of (r := r) z π))) := by
        refine Finset.sum_le_sum fun π _ => ?_
        rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg hβ.le π)
        have hc : (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
            (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f =
            (Vol l : ℝ)⁻¹ * ∑ _z : Tor l, (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
              (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f := by
          rw [Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, inv_mul_cancel_left₀ hVne]
        conv_lhs => arg 2; rw [hc]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
          (le_abs_self _).trans (unhit_box_vs_iid hr_le hk_le hδ_pos π z)) (inv_nonneg.mpr hVpos.le)
    _ = ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + (k : ℝ) ^ 2 * (3 * δ)) +
        2 * (k : ℝ) * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt (Z9Of (r := r) z π / δ)) +
        2 * (k : ℝ) ^ 2 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) := by
        have hstep : ∀ π : Perm (Tor l), (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
            ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
             2 * (k : ℝ) * Real.sqrt (Z9Of (r := r) z π / δ) +
             (k : ℝ) ^ 2 * (3 * δ + 2 * Z9Of (r := r) z π)) =
            ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + (k : ℝ) ^ 2 * (3 * δ)) +
            2 * (k : ℝ) * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt (Z9Of (r := r) z π / δ)) +
            2 * (k : ℝ) ^ 2 * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) := fun π => by
          have hrw : ∀ z : Tor l,
              (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
              2 * (k : ℝ) * Real.sqrt (Z9Of (r := r) z π / δ) +
              (k : ℝ) ^ 2 * (3 * δ + 2 * Z9Of (r := r) z π) =
              ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + (k : ℝ) ^ 2 * (3 * δ)) +
              2 * (k : ℝ) * Real.sqrt (Z9Of (r := r) z π / δ) +
              2 * (k : ℝ) ^ 2 * Z9Of (r := r) z π := fun _ => by ring
          simp_rw [hrw, Finset.sum_add_distrib, Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul,
            ← Finset.mul_sum, mul_add]
          field_simp
        simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, prob_sum_one hβ.le, one_mul,
          av_eq_sum_prob]
        have hs1 : ∑ π : Perm (Tor l), prob l β π * (2 * (k : ℝ) * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt (Z9Of (r := r) z π / δ))) =
            2 * (k : ℝ) * ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Real.sqrt (Z9Of (r := r) z π / δ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hs2 : ∑ π : Perm (Tor l), prob l β π * (2 * (k : ℝ) ^ 2 * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π)) =
            2 * (k : ℝ) ^ 2 * ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hs1, hs2]
    _ ≤ _ := by nlinarith only [hjens, h2_z9, sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

private lemma odcm_box_err_le {l r k p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {δ η ε' : ℝ} (hδ_pos : 0 < δ) (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (hε'_pos : 0 < ε') (hε'V : 8 ≤ ε' * (Vol l : ℝ))
    (π : Perm (Tor l)) (z : Tor l) (ε : ℝ) (hε : 0 < ε) :
    let Mpq : ℝ := (p + q : ℕ) + 4
    let L_val : ℝ := η ^ (p + q) * (4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ))
    let bI : ℝ := if ε / (64 * Mpq) < |bigMass δ π - η| then (1 : ℝ) else 0
    let Cconst : ℝ := 2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') + Mpq * (ε / (64 * Mpq)) + Mpq * (k : ℝ) * δ + 2 * δ
    |swapAvg l r k z (odcmF l p q) π -
      ((k + 1 : ℕ) : ℝ) * L_val * (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
        ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))| ≤
    ((k + 1 : ℕ) : ℝ) * (
      Mpq * (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
        (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) * unhitBigMass δ π (fun i => (f i).1)) +
      Mpq * (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
        (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
          (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)) +
      Mpq * bI +
      Cconst * (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
        (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))) := by
  intro Mpq L_val bI Cconst
  have hMpq_pos : 0 < Mpq := by positivity
  set T := injTuples k (boxSet l r z)
  set cT : ℝ := (T.card : ℝ)⁻¹
  have hcT_nn : 0 ≤ cT := by positivity
  unfold swapAvg
  have hrew : cT * ∑ f ∈ T.attach, (k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
          (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) : ℤ) - (numCyc π : ℤ)) *
            odcmF l p q (π * embPerm (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) -
      ((k + 1 : ℕ) : ℝ) * L_val * (cT * ∑ f ∈ T, (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) =
      cT * ∑ f ∈ T.attach,
        ((k.factorial : ℝ)⁻¹ * ∑ τ : Perm (Fin k),
          (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) : ℤ) - (numCyc π : ℤ)) *
            odcmF l p q (π * embPerm (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) -
         ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((hitCycs π (fun i => (f.1 i).1)).card : ℤ)) * L_val) := by
    rw [← Finset.sum_attach T (fun f => (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))]
    rw [← mul_assoc, mul_comm _ cT, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hbm_split : |bigMass δ π - η| ≤ bI + ε / (64 * Mpq) := by
    dsimp only [bI]
    by_cases hgt : ε / (64 * Mpq) < |bigMass δ π - η|
    · rw [ite_eq_left hgt]
      have h1_abs : |bigMass δ π - η| ≤ 1 := abs_le.mpr
        ⟨by linarith only [(bigMass_mem_Icc δ π).1, hη_le1],
         by linarith only [(bigMass_mem_Icc δ π).2, hη_pos]⟩
      linarith only [h1_abs, show 0 ≤ ε / (64 * Mpq) by positivity]
    · rw [ite_eq_right hgt, zero_add]; exact not_lt.mp hgt
  have hD_le1 : ∀ fx : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π fx).card : ℤ)) ≤ 1 := fun _ =>
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hconst_b : cT * ∑ _f ∈ T, (Mpq * bI) ≤ Mpq * bI := by
    have hb_nn : 0 ≤ Mpq * bI := mul_nonneg hMpq_pos.le (by dsimp only [bI]; split_ifs <;> norm_num)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    by_cases h0 : T.card = 0
    · simp [cT, h0, hb_nn]
    · rw [inv_mul_cancel₀ (by exact_mod_cast h0), one_mul]
  rw [hrew, abs_mul, abs_of_nonneg hcT_nn]
  calc _ ≤ cT * ∑ f ∈ T.attach,
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((hitCycs π (fun i => (f.1 i).1)).card : ℤ)) *
            (Mpq * unhitBigMass δ π (fun i => (f.1 i).1) +
             Mpq * (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f.1 i).1 ∉ I then (1 : ℝ) else 0) +
             Mpq * bI + Cconst) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => by
          have hin := odcm_inner_bd hp hq hδ_pos hη_pos hη_le1 hε'_pos hε'V π z f
          have hbm' := mul_le_mul_of_nonneg_left hbm_split hMpq_pos.le
          have hD0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((hitCycs π (fun i => (f.1 i).1)).card : ℤ)) := by positivity
          exact hin.trans (mul_le_mul_of_nonneg_left (by dsimp only [Cconst]; linarith only [hbm']) hD0))) hcT_nn
    _ ≤ cT * ∑ f ∈ T,
          ((k + 1 : ℕ) : ℝ) * (
            Mpq * ((2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) * unhitBigMass δ π (fun i => (f i).1)) +
            Mpq * ((2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
              (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)) +
            Mpq * bI +
            Cconst * (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) := by
        rw [← Finset.sum_attach T]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => ?_) hcT_nn
        have hb_nn : 0 ≤ Mpq * bI := mul_nonneg hMpq_pos.le (by dsimp only [bI]; split_ifs <;> norm_num)
        have hd1 := hD_le1 (fun i => (f.1 i).1)
        have hstep : (2 : ℝ) ^ (-((hitCycs π (fun i => (f.1 i).1)).card : ℤ)) * (Mpq * bI) ≤ Mpq * bI :=
          (mul_le_mul_of_nonneg_right hd1 hb_nn).trans_eq (one_mul _)
        exact (by ring_nf : _ = ((k + 1 : ℕ) : ℝ) * (
            Mpq * ((2 : ℝ) ^ (-((hitCycs π (fun i => (f.1 i).1)).card : ℤ)) * unhitBigMass δ π (fun i => (f.1 i).1)) +
            Mpq * ((2 : ℝ) ^ (-((hitCycs π (fun i => (f.1 i).1)).card : ℤ)) *
              (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f.1 i).1 ∉ I then (1 : ℝ) else 0)) +
            (2 : ℝ) ^ (-((hitCycs π (fun i => (f.1 i).1)).card : ℤ)) * (Mpq * bI) +
            Cconst * (2 : ℝ) ^ (-((hitCycs π (fun i => (f.1 i).1)).card : ℤ)))).le.trans
          (mul_le_mul_of_nonneg_left (by linarith only [hstep]) (by positivity))
    _ ≤ _ := by
        have hsplit : cT * ∑ f ∈ T, ((k + 1 : ℕ) : ℝ) * (
            Mpq * ((2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) * unhitBigMass δ π (fun i => (f i).1)) +
            Mpq * ((2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
              (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)) +
            Mpq * bI +
            Cconst * (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) =
            ((k + 1 : ℕ) : ℝ) * (
              Mpq * (cT * ∑ f ∈ T, (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) * unhitBigMass δ π (fun i => (f i).1)) +
              Mpq * (cT * ∑ f ∈ T, (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
                (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)) +
              (cT * ∑ _f ∈ T, (Mpq * bI)) +
              Cconst * (cT * ∑ f ∈ T, (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        rw [hsplit]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hconst_b' : cT * ∑ _f ∈ T, Mpq * bI = cT * Mpq * ∑ _f ∈ T, bI := by
          rw [← Finset.mul_sum]; ring
        have hconst_b'' : cT * ((k + 1 : ℕ) : ℝ) * Mpq * ∑ _f ∈ T, bI ≤ ((k + 1 : ℕ) : ℝ) * (Mpq * bI) := by
          have : cT * ((k + 1 : ℕ) : ℝ) * Mpq * ∑ _f ∈ T, bI = ((k + 1 : ℕ) : ℝ) * (cT * ∑ _f ∈ T, (Mpq * bI)) := by
            rw [← Finset.mul_sum]; ring
          rw [this]; exact mul_le_mul_of_nonneg_left hconst_b (by positivity)
        linarith only [hconst_b]

private lemma odcm_step_combine {l r k p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hk_ge1 : 1 ≤ k)
    {β m ε δ ε' ε_bm_hi Z9_bd : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hε_le1 : ε ≤ 1)
    (hη_pos : 0 < 2 * m) (hη_le1 : 2 * m ≤ 1)
    (hδ_pos : 0 < δ) (hε'_pos : 0 < ε') (hε'V : 8 ≤ ε' * (Vol l : ℝ))
    (hr_le : r ≤ l + 2) (hk_le : k ≤ (r + 1) ^ 3)
    (hε'_eq : ε' = ε / (32 * ((p + q : ℕ) : ℝ) ^ 2 + 1))
    (hδ_hi : δ ≤ ε * ak k (2 * m) / (640 * ((p + q : ℕ) + 4) * ((k : ℝ) ^ 2 + 1)))
    (hbm_hi1 : ε_bm_hi ≤ ε / (64 * ((p + q : ℕ) + 4)))
    (hbm_hi2 : ε_bm_hi ≤ (ε / (64 * ((p + q : ℕ) + 4))) * ak k (2 * m))
    (hZ9_1 : Z9_bd ≤ δ * (ε * ak k (2 * m) / (128 * ((p + q : ℕ) + 4) * ((k : ℝ) + 1))) ^ 2)
    (hZ9_2 : Z9_bd ≤ ε * ak k (2 * m) / (1280 * ((p + q : ℕ) + 4) * ((k : ℝ) ^ 2 + 1)))
    (hr_big : 128 * ((p + q : ℕ) + 4) * ((k : ℝ) ^ 2 + 1) / (ε * ak k (2 * m)) ≤ (r + 1 : ℝ) ^ 3)
    (hswap : ∀ F : Perm (Tor l) → ℝ, (∀ π, |F π| ≤ 1) →
      |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F π) -
        ((k + 1 : ℕ) : ℝ) * ak k (2 * m) * av l β 0 F| <
        (ε / 8) * (((k + 1 : ℕ) : ℝ) * ak k (2 * m)))
    (h2_z9 : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) < Z9_bd)
    (h_arc : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
        (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
          (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)) <
      (ε / (32 * ((p + q : ℕ) + 4))) * ak k (2 * m))
    (h_unh : av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
      (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f) ≤
      (ε / (32 * ((p + q : ℕ) + 4))) * ak k (2 * m))
    (h_blo : av l β 0 (fun π => if bigMass δ π < 2 * m - ε / (64 * ((p + q : ℕ) + 4)) then (1 : ℝ) else 0) <
      (ε / (64 * ((p + q : ℕ) + 4))) * ak k (2 * m))
    (h_bhi : av l β 0 (fun π => if 2 * m + ε_bm_hi < bigMass δ π then (1 : ℝ) else 0) < ε_bm_hi) :
    |av l β 0 (odcmF l p q) - (2 * m) ^ (p + q) *
      (4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ))| < ε := by
  let Mpq : ℝ := (p + q : ℕ) + 4
  let c_pq : ℝ := 4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ)
  let L_val : ℝ := (2 * m) ^ (p + q) * c_pq
  let ck : ℝ := ((k + 1 : ℕ) : ℝ) * ak k (2 * m)
  have hMpq_pos : 0 < Mpq := by positivity
  have hak_pos : 0 < ak k (2 * m) := ak_pos_of_pos k hη_pos hη_le1
  have hck_pos : 0 < ck := by positivity
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hVne : (Vol l : ℝ) ≠ 0 := hVpos.ne'
  have hc_nn : 0 ≤ c_pq := by positivity
  have hc_le1 : c_pq ≤ 1 := odcm_cpq_le_one hp hq
  have h10 := hswap (odcmF l p q) (odcm_F_bd hp hq)
  have h1_swap := hswap (fun _ => 1) (fun _ => by norm_num)
  rw [show av l β 0 (fun _ => (1 : ℝ)) = 1 by simp [av_eq_sum_prob, prob_sum_one hβ.le], mul_one] at h1_swap
  have hD_avg_eq : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (fun _ => 1) π) =
      ((k + 1 : ℕ) : ℝ) * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
          (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) := by
    simp_rw [avg_box_hitCycs_eq_swapAvg, av_eq_sum_prob, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hD_avg_le : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
        (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) ≤ 2 * ak k (2 * m) := by
    rw [hD_avg_eq] at h1_swap
    have hhi := (abs_lt.mp h1_swap).2
    have hle1 : ((k + 1 : ℕ) : ℝ) * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
          (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))) ≤
        ((k + 1 : ℕ) : ℝ) * (2 * ak k (2 * m)) := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hε_ck : (ε / 8) * (((k + 1 : ℕ) : ℝ) * ak k (2 * m)) ≤ ((k + 1 : ℕ) : ℝ) * ak k (2 * m) := by
        nlinarith only [hε_le1, mul_pos hk1 hak_pos]
      rw [show ((k + 1 : ℕ) : ℝ) * (2 * ak k (2 * m)) = 2 * (((k + 1 : ℕ) : ℝ) * ak k (2 * m)) by ring]
      linarith only [hhi, hε_ck]
    exact le_of_mul_le_mul_left hle1 (by positivity)
  let bInd : Perm (Tor l) → ℝ := fun π => if ε / (64 * Mpq) < |bigMass δ π - 2 * m| then (1 : ℝ) else 0
  have hbm_ind : av l β 0 bInd ≤ (ε / (32 * Mpq)) * ak k (2 * m) := by
    have hbm_hi1' : ε_bm_hi ≤ ε / (64 * Mpq) := hbm_hi1
    have hbm_hi2' : ε_bm_hi ≤ (ε / (64 * Mpq)) * ak k (2 * m) := hbm_hi2
    have h_blo' : av l β 0 (fun π => if bigMass δ π < 2 * m - ε / (64 * Mpq) then (1 : ℝ) else 0) <
        (ε / (64 * Mpq)) * ak k (2 * m) := h_blo
    have hpt : ∀ π : Perm (Tor l), bInd π ≤
        (if bigMass δ π < 2 * m - ε / (64 * Mpq) then (1 : ℝ) else 0) +
        (if 2 * m + ε_bm_hi < bigMass δ π then (1 : ℝ) else 0) := fun π => by
      dsimp only [bInd]
      by_cases h : ε / (64 * Mpq) < |bigMass δ π - 2 * m|
      · rw [ite_eq_left h]
        rcases lt_abs.mp h with hpos | hneg
        · have h2 : 2 * m + ε_bm_hi < bigMass δ π := by linarith only [hpos, hbm_hi1']
          rw [ite_eq_left h2]
          linarith only [show 0 ≤ if bigMass δ π < 2 * m - ε / (64 * Mpq) then (1 : ℝ) else 0 by split_ifs <;> norm_num]
        · have h1 : bigMass δ π < 2 * m - ε / (64 * Mpq) := by linarith only [hneg]
          rw [ite_eq_left h1]
          linarith only [show 0 ≤ if 2 * m + ε_bm_hi < bigMass δ π then (1 : ℝ) else 0 by split_ifs <;> norm_num]
      · rw [ite_eq_right h]; positivity
    have hsum_bm : av l β 0 bInd ≤
        av l β 0 (fun π => if bigMass δ π < 2 * m - ε / (64 * Mpq) then (1 : ℝ) else 0) +
        av l β 0 (fun π => if 2 * m + ε_bm_hi < bigMass δ π then (1 : ℝ) else 0) := by
      simp_rw [av_eq_sum_prob, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hpt π) (prob_nonneg hβ.le π)
    have hhalf : (ε / (64 * Mpq)) * ak k (2 * m) + (ε / (64 * Mpq)) * ak k (2 * m) =
        (ε / (32 * Mpq)) * ak k (2 * m) := by ring
    linarith only [hsum_bm, h_blo', h_bhi, hbm_hi2', hhalf]
  let Cconst : ℝ := 2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') + Mpq * (ε / (64 * Mpq)) + Mpq * (k : ℝ) * δ + 2 * δ
  let uBox : Perm (Tor l) → ℝ := fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
    ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
      (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) * unhitBigMass δ π (fun i => (f i).1)
  let aBox : Perm (Tor l) → ℝ := fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
    ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
      (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
        (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)
  let dBox : Perm (Tor l) → ℝ := fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
    ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
      (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))
  have hmid_eq : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (odcmF l p q) π) -
      L_val * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (fun _ => 1) π) =
      av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, (swapAvg l r k z (odcmF l p q) π -
        ((k + 1 : ℕ) : ℝ) * L_val * (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ))))) := by
    rw [hD_avg_eq]; simp_rw [av_eq_sum_prob]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hmid_le : |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, (swapAvg l r k z (odcmF l p q) π -
      ((k + 1 : ℕ) : ℝ) * L_val * (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
        ∑ f ∈ injTuples k (boxSet l r z), (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))))| ≤
      ((k + 1 : ℕ) : ℝ) * (Mpq * av l β 0 uBox + Mpq * av l β 0 aBox + Mpq * av l β 0 bInd +
        Cconst * av l β 0 dBox) := by
    rw [av_eq_sum_prob]
    calc _ ≤ ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l,
            |swapAvg l r k z (odcmF l p q) π - ((k + 1 : ℕ) : ℝ) * L_val *
              (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * ∑ f ∈ injTuples k (boxSet l r z),
                (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)))|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => by
            rw [abs_mul, abs_of_nonneg (prob_nonneg hβ.le π)]
            exact mul_le_mul_of_nonneg_left (by
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hVpos.le)]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hVpos.le))
              (prob_nonneg hβ.le π))
      _ ≤ ∑ π : Perm (Tor l), prob l β π * (((k + 1 : ℕ) : ℝ) *
            (Mpq * uBox π + Mpq * aBox π + Mpq * bInd π + Cconst * dBox π)) := by
          refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg hβ.le π)
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
            odcm_box_err_le hp hq hδ_pos hη_pos hη_le1 hε'_pos hε'V π z ε hε) (inv_nonneg.mpr hVpos.le)).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul]
          rw [← mul_assoc, mul_comm (Vol l : ℝ)⁻¹ ((k + 1 : ℕ) : ℝ), mul_assoc]
          congr 1
          rw [mul_add, mul_add, mul_add]
          congr 1
          · congr 1
            · congr 1
              · change (Vol l : ℝ)⁻¹ * (Mpq * _) = Mpq * ((Vol l : ℝ)⁻¹ * _); ring
              · change (Vol l : ℝ)⁻¹ * (Mpq * _) = Mpq * ((Vol l : ℝ)⁻¹ * _); ring
            · change (Vol l : ℝ)⁻¹ * (Mpq * ((Vol l : ℝ) * bInd π)) = Mpq * bInd π
              rw [← mul_assoc, mul_comm (Vol l : ℝ)⁻¹ Mpq, mul_assoc, inv_mul_cancel_left₀ hVne]
          · rw [← Finset.mul_sum]
            change (Vol l : ℝ)⁻¹ * (Cconst * _) = Cconst * ((Vol l : ℝ)⁻¹ * _); ring
      _ = _ := by
          simp_rw [av_eq_sum_prob]
          have hrew : ∀ π : Perm (Tor l), prob l β π * (((k + 1 : ℕ) : ℝ) *
              (Mpq * uBox π + Mpq * aBox π + Mpq * bInd π + Cconst * dBox π)) =
              ((k + 1 : ℕ) : ℝ) * (Mpq * (prob l β π * uBox π) + Mpq * (prob l β π * aBox π) +
                Mpq * (prob l β π * bInd π) + Cconst * (prob l β π * dBox π)) := fun _ => by ring
          simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hD_avg_bd : |L_val * (av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (fun _ => 1) π) - ck)| ≤
      (ε / 8) * ck := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hη_pos.le _) hc_nn)]
    have hL1 : L_val ≤ 1 := by
      dsimp only [L_val]; nlinarith only [pow_le_one₀ hη_pos.le hη_le1 (n := p + q), hc_le1, hc_nn]
    exact (mul_le_mul hL1 h1_swap.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have havg_swap : |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (odcmF l p q) π) - ck * L_val| ≤
      (ε / 8) * ck + ((k + 1 : ℕ) : ℝ) *
        (Mpq * av l β 0 uBox + Mpq * av l β 0 aBox + Mpq * av l β 0 bInd + Cconst * av l β 0 dBox) := by
    have htri := abs_sub_le (av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (odcmF l p q) π))
      (L_val * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (fun _ => 1) π))
      (ck * L_val)
    rw [hmid_eq] at htri
    have hD_rew : |L_val * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (fun _ => 1) π) - ck * L_val| =
        |L_val * (av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (fun _ => 1) π) - ck)| := by
      congr 1; ring
    rw [hD_rew] at htri; linarith only [htri, hmid_le, hD_avg_bd]
  have hunh_box_le : av l β 0 uBox ≤ (ε / (16 * Mpq)) * ak k (2 * m) := by
    have hdiff := odcm_unh_diff_le hβ hr_le hk_le hδ_pos h2_z9
    have ht1 : (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) ≤ ε * ak k (2 * m) / (128 * Mpq) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := (div_le_iff₀ (mul_pos hε hak_pos)).mp hr_big
      nlinarith only [hmul, hMpq_pos, sq_nonneg (k : ℝ)]
    have ht2 : 2 * (k : ℝ) * Real.sqrt (Z9_bd / δ) ≤ ε * ak k (2 * m) / (64 * Mpq) := by
      have hs : Real.sqrt (Z9_bd / δ) ≤ ε * ak k (2 * m) / (128 * Mpq * ((k : ℝ) + 1)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hδ_pos).mpr (by linarith only [hZ9_1])⟩
      calc _ ≤ 2 * (k : ℝ) * (ε * ak k (2 * m) / (128 * Mpq * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (ε * ak k (2 * m) / (64 * Mpq)) * ((k : ℝ) / ((k : ℝ) + 1)) := by field_simp; ring
        _ ≤ ε * ak k (2 * m) / (64 * Mpq) :=
            (mul_le_mul_of_nonneg_left ((div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith))
              (by positivity)).trans_eq (mul_one _)
    have ht3 : (k : ℝ) ^ 2 * (3 * δ + 2 * Z9_bd) ≤ ε * ak k (2 * m) / (128 * Mpq) := by
      have hk2_le : (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hd1 : (k : ℝ) ^ 2 * δ ≤ ε * ak k (2 * m) / (640 * Mpq) := by
        calc _ ≤ (k : ℝ) ^ 2 * (ε * ak k (2 * m) / (640 * Mpq * ((k : ℝ) ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left hδ_hi (sq_nonneg _)
          _ = (ε * ak k (2 * m) / (640 * Mpq)) * ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + 1)) := by field_simp
          _ ≤ ε * ak k (2 * m) / (640 * Mpq) :=
              (mul_le_mul_of_nonneg_left hk2_le (by positivity)).trans_eq (mul_one _)
      have hz1 : (k : ℝ) ^ 2 * Z9_bd ≤ ε * ak k (2 * m) / (1280 * Mpq) := by
        calc _ ≤ (k : ℝ) ^ 2 * (ε * ak k (2 * m) / (1280 * Mpq * ((k : ℝ) ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left hZ9_2 (sq_nonneg _)
          _ = (ε * ak k (2 * m) / (1280 * Mpq)) * ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + 1)) := by field_simp
          _ ≤ ε * ak k (2 * m) / (1280 * Mpq) :=
              (mul_le_mul_of_nonneg_left hk2_le (by positivity)).trans_eq (mul_one _)
      have hpos : 0 ≤ ε * ak k (2 * m) / Mpq := by positivity
      have hfrac : 3 * (ε * ak k (2 * m) / (640 * Mpq)) + 2 * (ε * ak k (2 * m) / (1280 * Mpq)) ≤
          ε * ak k (2 * m) / (128 * Mpq) := by
        have heq1 : 3 * (ε * ak k (2 * m) / (640 * Mpq)) + 2 * (ε * ak k (2 * m) / (1280 * Mpq)) =
            (1 / 160 : ℝ) * (ε * ak k (2 * m) / Mpq) := by field_simp; ring
        have heq2 : ε * ak k (2 * m) / (128 * Mpq) = (1 / 128 : ℝ) * (ε * ak k (2 * m) / Mpq) := by ring
        rw [heq1, heq2]; linarith only [hpos]
      linarith only [hd1, hz1, hfrac]
    have hsum_eq : (ε / (32 * Mpq)) * ak k (2 * m) + ε * ak k (2 * m) / (128 * Mpq) +
        ε * ak k (2 * m) / (64 * Mpq) + ε * ak k (2 * m) / (128 * Mpq) =
        (ε / (16 * Mpq)) * ak k (2 * m) := by ring
    linarith only [hdiff, h_unh, ht1, ht2, ht3, hsum_eq]
  have hε'_bd : 2 * ((p + q : ℕ) : ℝ) ^ 2 * (2 * ε') ≤ ε / 8 := by
    rw [hε'_eq]
    calc _ = ε * (4 * ((p + q : ℕ) : ℝ) ^ 2) / (32 * ((p + q : ℕ) : ℝ) ^ 2 + 1) := by ring
      _ ≤ ε * (4 * ((p + q : ℕ) : ℝ) ^ 2 + 1 / 8) / (32 * ((p + q : ℕ) : ℝ) ^ 2 + 1) :=
          div_le_div_of_nonneg_right (by nlinarith only [hε]) (by positivity)
      _ = ε / 8 := by field_simp; ring
  have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by nlinarith only [sq_nonneg ((k : ℝ) - 1)]
  have hM4 : Mpq * (k : ℝ) * δ ≤ ε / 64 := by
    have hak1 : ak k (2 * m) ≤ 1 := (ak_le_pow k hη_pos.le).trans (pow_le_one₀ (by linarith) (by linarith))
    calc Mpq * (k : ℝ) * δ
        ≤ Mpq * (k : ℝ) * (ε * ak k (2 * m) / (640 * Mpq * ((k : ℝ) ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hδ_hi (by positivity)
      _ = (ε * ak k (2 * m) / 640) * ((k : ℝ) / ((k : ℝ) ^ 2 + 1)) := by field_simp
      _ ≤ (ε * 1 / 640) * 1 := mul_le_mul (by nlinarith only [hε, hak1])
          ((div_le_one (by positivity)).mpr hk_le_k2) (by positivity) (by positivity)
      _ ≤ ε / 64 := by linarith only [hε]
  have h2δ : 2 * δ ≤ ε / 32 := by
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    have h1M : (1 : ℝ) ≤ Mpq := by dsimp only [Mpq]; linarith only [Nat.cast_nonneg (α := ℝ) (p + q)]
    have h1Mk : (1 : ℝ) ≤ Mpq * (k : ℝ) := by nlinarith only [h1k, h1M]
    nlinarith only [hM4, h1Mk, hδ_pos, hε]
  have hCconst_le : Cconst ≤ 3 * ε / 16 := by
    have hM3 : Mpq * (ε / (64 * Mpq)) = ε / 64 := by field_simp
    dsimp only [Cconst]; linarith only [hε'_bd, hM3, hM4, h2δ]
  have htri_all := abs_sub_le (ck * av l β 0 (odcmF l p q))
    (av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (odcmF l p q) π)) (ck * L_val)
  rw [abs_sub_comm (ck * av l β 0 (odcmF l p q))] at htri_all
  have hfac : ck * |av l β 0 (odcmF l p q) - L_val| = |ck * L_val - ck * av l β 0 (odcmF l p q)| := by
    rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos hck_pos]
  have hM1 : Mpq * av l β 0 uBox ≤ (ε / 16) * ak k (2 * m) :=
    (mul_le_mul_of_nonneg_left hunh_box_le hMpq_pos.le).trans_eq (by field_simp [hMpq_pos.ne'])
  have hM2 : Mpq * av l β 0 aBox ≤ (ε / 32) * ak k (2 * m) :=
    (mul_le_mul_of_nonneg_left h_arc.le hMpq_pos.le).trans_eq (by dsimp only [Mpq]; field_simp)
  have hM3' : Mpq * av l β 0 bInd ≤ (ε / 32) * ak k (2 * m) :=
    (mul_le_mul_of_nonneg_left hbm_ind hMpq_pos.le).trans_eq (by field_simp [hMpq_pos.ne'])
  have hCd : Cconst * av l β 0 dBox ≤ (3 * ε / 8) * ak k (2 * m) := by
    have hd_nn : 0 ≤ av l β 0 dBox := by
      dsimp only [dBox]; rw [av_eq_sum_prob]
      exact Finset.sum_nonneg fun π _ => mul_nonneg (prob_nonneg hβ.le π)
        (mul_nonneg (inv_nonneg.mpr hVpos.le) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity)))
    calc Cconst * av l β 0 dBox ≤ (3 * ε / 16) * (2 * ak k (2 * m)) :=
          mul_le_mul hCconst_le hD_avg_le hd_nn (by positivity)
      _ = (3 * ε / 8) * ak k (2 * m) := by ring
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hcomb_ck : ck * |av l β 0 (odcmF l p q) - L_val| < ck * ε := by
    have hmul_sum := mul_le_mul_of_nonneg_left (show Mpq * av l β 0 uBox + Mpq * av l β 0 aBox +
        Mpq * av l β 0 bInd + Cconst * av l β 0 dBox ≤ (ε / 2) * ak k (2 * m) by
      linarith only [hM1, hM2, hM3', hCd]) hk1_pos.le
    have hhalf_ck : ((k + 1 : ℕ) : ℝ) * ((ε / 2) * ak k (2 * m)) = (ε / 2) * ck := by
      dsimp only [ck]; ring
    have h10' : |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z (odcmF l p q) π) -
        ck * av l β 0 (odcmF l p q)| < (ε / 8) * ck := h10
    rw [abs_sub_comm] at h10'
    have hsum_ck : (ε / 8) * ck + ((ε / 8) * ck + (ε / 2) * ck) = (3 / 4 : ℝ) * (ck * ε) := by ring
    linarith only [hfac, htri_all, h10', havg_swap, hmul_sum, hhalf_ck, hsum_ck, mul_pos hck_pos hε]
  exact lt_of_mul_lt_mul_left hcomb_ck hck_pos.le

theorem ordered_distinct_cycle_moments (β m : ℝ) (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), ∑ y : Tor (2 * j + 1),
        if σ.SameCycle x y then (0 : ℝ) else (len σ x : ℝ) ^ (p - 1) * (len σ y : ℝ) ^ (q - 1)) /
        (Vol (2 * j + 1) : ℝ) ^ (p + q)))
      atTop (nhds ((2 * m) ^ (p + q) *
        (4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ)))) := by
  have hη_pos : 0 < 2 * m := by positivity
  have hη_le1 : 2 * m ≤ 1 := eta_le_one hβ hm
  rw [Metric.tendsto_atTop]; intro ε₀ hε₀
  set ε : ℝ := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hε_le0 : ε ≤ ε₀ := min_le_left _ _
  set Mpq : ℝ := (p + q : ℕ) + 4
  have hMpq_pos : 0 < Mpq := by positivity
  set ε' : ℝ := ε / (32 * ((p + q : ℕ) : ℝ) ^ 2 + 1)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨k1, hk1⟩ := unhit_mass_bound hβ hm hm_pos hsat (ε := ε / (32 * Mpq)) (by positivity)
  obtain ⟨k2, hk2⟩ := max_arc_bound_box hβ hm hm_pos hsat hε'_pos (α := ε / (32 * Mpq)) (by positivity)
  set k : ℕ := max (max k1 k2) 1
  have hk_ge1 : 1 ≤ k := le_max_right _ _
  have hak_pos : 0 < ak k (2 * m) := ak_pos_of_pos k hη_pos hη_le1
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hk1 k (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hk2 k (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨δ_lo_pos, hδ_lo_pos, hδ_lo_ex⟩ := bigMass_ge_eta hβ hm hm_pos hsat (ε := ε / (64 * Mpq))
    (α := (ε / (64 * Mpq)) * ak k (2 * m)) (by positivity) (by positivity)
  set δ : ℝ := min (min (min δ1 δ2) δ_lo_pos) (ε * ak k (2 * m) / (640 * Mpq * ((k : ℝ) ^ 2 + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min (lt_min hδ1_pos hδ2_pos) hδ_lo_pos) (by positivity)
  have hev_unhit := hδ1 δ hδ_pos (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  obtain ⟨r_arc, hr_arc⟩ := hδ2 δ hδ_pos (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hev_bm_lo := hδ_lo_ex δ hδ_pos ((min_le_left _ _).trans (min_le_right _ _))
  set ε_bm_hi : ℝ := min (ε / (64 * Mpq)) ((ε / (64 * Mpq)) * ak k (2 * m))
  have hev_bm_hi := bigMass_le_eta hβ hm hm_pos hsat hδ_pos (ε := ε_bm_hi) (lt_min (by positivity) (by positivity))
  obtain ⟨r1, hr1⟩ := local_swap_Z10 hβ hm hm_pos hsat k ((ε / 8) * (((k + 1 : ℕ) : ℝ) * ak k (2 * m))) (by positivity)
  set Z9_bd : ℝ := min (δ * (ε * ak k (2 * m) / (128 * Mpq * ((k : ℝ) + 1))) ^ 2)
    (ε * ak k (2 * m) / (1280 * Mpq * ((k : ℝ) ^ 2 + 1)))
  obtain ⟨r2, hr2⟩ := block_spin_Z9 hβ hm hm_pos hsat Z9_bd (lt_min (by positivity) (by positivity))
  set M_r : ℝ := 128 * Mpq * ((k : ℝ) ^ 2 + 1) / (ε * ak k (2 * m))
  set r := max (max (max r1 r2) r_arc) (max k (Nat.ceil M_r + 1))
  have hr_big : M_r ≤ (r + 1 : ℝ) ^ 3 := by
    have ha : Nat.ceil M_r + 1 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1' : M_r ≤ (r : ℝ) :=
      (Nat.le_ceil M_r).trans (by exact_mod_cast (by omega : Nat.ceil M_r ≤ r))
    have h2' : (1 : ℝ) ≤ (r + 1 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) r]
    nlinarith only [h1', h2', sq_nonneg (r + 1 : ℝ)]
  obtain ⟨j1, hj1⟩ := hr1 r (le_trans (le_max_left r1 r2) (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨j2, hj2⟩ := hr2 r (le_trans (le_max_right r1 r2) (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨j_arc, hj_arc⟩ := hr_arc r (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨j3, hj3⟩ := eventually_atTop.mp (hev_unhit.and (hev_bm_lo.and hev_bm_hi))
  set jV := Nat.ceil (8 / ε') + 1
  refine ⟨max (max (max j1 j2) j_arc) (max j3 (max r jV)), fun j hj => ?_⟩
  rw [Real.dist_eq]
  have hjr : max r jV ≤ j := le_trans (le_max_right j3 _) (le_trans (le_max_right _ _) hj)
  have hr_le : r ≤ (2 * j + 1) + 2 := by have := le_trans (le_max_left r jV) hjr; omega
  have hk_le : k ≤ (r + 1) ^ 3 := by
    have : k ≤ r := le_trans (le_max_left _ _) (le_max_right _ _); nlinarith only [this, sq_nonneg (r + 1)]
  have hε'V : 8 ≤ ε' * (Vol (2 * j + 1) : ℝ) := by
    have h1' : jV ≤ j := le_trans (le_max_right r jV) hjr
    have h2' : (8 / ε' : ℝ) ≤ (jV : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h3' : (jV : ℝ) ≤ (Vol (2 * j + 1) : ℝ) := by
      unfold Vol; exact_mod_cast (by nlinarith only [h1', sq_nonneg j] : jV ≤ (2 * j + 4) ^ 3)
    linarith only [(div_le_iff₀ hε'_pos).mp (h2'.trans h3')]
  obtain ⟨h_unh, h_blo, h_bhi⟩ := hj3 j (le_trans (le_max_left j3 _) (le_trans (le_max_right _ _) hj))
  have hz9_avg := (av_avg_Z9Of_eq_zero (2 * j + 1) r β).trans_lt
    (hj2 j (le_trans (le_trans (le_max_right j1 j2) (le_max_left _ _)) (le_trans (le_max_left _ _) hj)))
  exact (odcm_step_combine hp hq hk_ge1 hβ hε hε_le1 hη_pos hη_le1 hδ_pos hε'_pos hε'V hr_le hk_le
    rfl (min_le_right _ _) (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _) hr_big
    (hj1 j (le_trans (le_trans (le_max_left j1 j2) (le_max_left _ _)) (le_trans (le_max_left _ _) hj)))
    hz9_avg
    (hj_arc j (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj)))
    h_unh h_blo h_bhi).trans_le hε_le0

end MassAndArcs7

end FerroODCM
end
