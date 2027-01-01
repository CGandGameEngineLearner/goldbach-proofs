import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.MassAndArcs4

/-
Unhit large mass bound, maximum arc length bound on boxes,
and the main theorem ordered_distinct_cycle_moments.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section MassAndArcs5

/-! ### Helper: pairwise disjointness of `cycRep` and cycle-mass partition -/

lemma cycRep_pairwiseDisjoint {X : Type*} [Fintype X] [DecidableEq X] (π : Perm X) :
    Set.PairwiseDisjoint (cycRep π : Set (Finset X)) id := by
  intro C1 h1 C2 h2 hne
  obtain ⟨x1, _, rfl⟩ := mem_image.mp h1
  obtain ⟨x2, _, rfl⟩ := mem_image.mp h2
  refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
  have hs1 := (mem_cycSet π x1 y).mp hy1
  have hs2 := (mem_cycSet π x2 y).mp hy2
  exact cycSet_eq_of_sameCycle (hs1.trans hs2.symm)

lemma sum_cycRep_pV {l : ℕ} (π : Perm (Tor l)) :
    ∑ C ∈ cycRep π, pV C = 1 := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hun : (cycRep π).biUnion id = univ := by
    ext x; simp only [mem_biUnion, id_eq, cycRep, mem_image, mem_univ, true_and, iff_true]
    exact ⟨cycSet π x, ⟨x, rfl⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
  unfold pV
  rw [← Finset.sum_div, ← Nat.cast_sum,
    show ∑ C ∈ cycRep π, C.card = ((cycRep π).biUnion id).card from (Finset.card_biUnion (cycRep_pairwiseDisjoint π)).symm,
    hun, card_univ, card_tor l, div_self hVpos.ne']

lemma sum_cycRep_inter_pB {l r : ℕ} (hr : r ≤ l + 2) (π : Perm (Tor l)) (z : Tor l) :
    ∑ C ∈ cycRep π, pB (r := r) z C = 1 := by
  have hBpos : (0 : ℝ) < (boxSet l r z).card := by rw [card_boxSet hr z]; positivity
  have hdj : Set.PairwiseDisjoint (cycRep π : Set (Finset (Tor l))) (fun C => C ∩ boxSet l r z) :=
    fun C1 h1 C2 h2 hne => (cycRep_pairwiseDisjoint π h1 h2 hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hb : (cycRep π).biUnion (fun C => C ∩ boxSet l r z) = boxSet l r z := by
    ext y; simp only [mem_biUnion, mem_inter, cycRep, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨_, _, _, hy⟩ => hy, fun hy =>
      ⟨cycSet π y, ⟨y, rfl⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl, hy⟩⟩
  unfold pB
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion hdj, hb, div_self hBpos.ne']

lemma bigMass_eq_sum_cycRep {l : ℕ} (δ : ℝ) (π : Perm (Tor l)) :
    bigMass δ π = ∑ C ∈ (cycRep π).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ), pV C := by
  unfold bigMass pV
  rw [← Finset.sum_div]; congr 1
  let H := (cycRep π).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)
  have hdj : Set.PairwiseDisjoint (H : Set (Finset (Tor l))) id :=
    (cycRep_pairwiseDisjoint π).subset (Finset.filter_subset _ _)
  have heq : H.biUnion id = univ.filter (fun x : Tor l => δ * (Vol l : ℝ) ≤ (len π x : ℝ)) := by
    ext x; simp only [mem_biUnion, id_eq, H, mem_filter, cycRep, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨x0, rfl⟩, hle⟩, hx⟩
      have hsc := (mem_cycSet π x0 x).mp hx
      have hc : (cycSet π x0).card = len π x := by
        rw [card_cycSet, ← len_eq_minimalPeriod, len_same hsc]
      rwa [← hc]
    · intro hle
      refine ⟨cycSet π x, ⟨⟨x, rfl⟩, ?_⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
      rwa [card_cycSet, ← len_eq_minimalPeriod]
  rw [Finset.sum_boole, ← heq, Finset.card_biUnion hdj, Nat.cast_sum]; rfl

lemma card_bigCyc_le {l : ℕ} {π : Perm (Tor l)} {δ : ℝ} (hδ : 0 < δ) :
    (((cycRep π).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)).card : ℝ) ≤ 1 / δ := by
  let H := (cycRep π).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have h1 : (H.card : ℝ) * δ ≤ ∑ C ∈ H, pV C := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun C hC => (le_div_iff₀ hVpos).mpr (mem_filter.mp hC).2
  have h2 : ∑ C ∈ H, pV C ≤ 1 := by
    rw [← sum_cycRep_pV π]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
      unfold pV; positivity
  exact (le_div_iff₀ hδ).mpr (h1.trans h2)

lemma two_zpow_neg_card_le_one (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
  have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -(n : ℤ) ≤ 0 by omega)
  simpa using this

lemma pow_sub_pow_abs_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) : |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [hsplit]
    have hyn : |y ^ n| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hy0 n)]; exact pow_le_one₀ hy0 hy1
    calc |x * (x ^ n - y ^ n) + (x - y) * y ^ n|
        ≤ |x * (x ^ n - y ^ n)| + |(x - y) * y ^ n| := abs_add_le _ _
      _ = x * |x ^ n - y ^ n| + |x - y| * |y ^ n| := by rw [abs_mul, abs_mul, abs_of_nonneg hx0]
      _ ≤ 1 * ((n : ℝ) * |x - y|) + |x - y| * 1 := add_le_add
          (mul_le_mul hx1 ih (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left hyn (abs_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

/-! ### Step 6b: Unhit large mass bound (`unhit_mass_bound` and `unhit_box_vs_iid`) -/

/-- Total normalized mass of cycles of size `≥ δ * Vol l` missed by `f`. -/
def unhitBigMass {l k : ℕ} (δ : ℝ) (π : Perm (Tor l)) (f : Fin k → Tor l) : ℝ :=
  ∑ C ∈ (cycRep π).filter (fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ) ∧ C ∉ hitCycs π f), pV C

lemma unhitBigMass_mem_Icc {l k : ℕ} (δ : ℝ) (π : Perm (Tor l)) (f : Fin k → Tor l) :
    unhitBigMass δ π f ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => by unfold pV; positivity, ?_⟩
  calc unhitBigMass δ π f
      ≤ ∑ C ∈ cycRep π, pV C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by unfold pV; positivity
    _ = 1 := sum_cycRep_pV π

lemma unhitBigMass_eq_disjoint {l k : ℕ} (_δ : ℝ) (π : Perm (Tor l)) (f : Fin k → Tor l)
    (C : Finset (Tor l)) (hC : C ∈ cycRep π) :
    C ∉ hitCycs π f ↔ Disjoint C (univ.image f) := by
  obtain ⟨x0, _, rfl⟩ := mem_image.mp hC
  simp only [hitCycs, mem_image, mem_univ, true_and, not_exists, Finset.disjoint_right]
  constructor
  · intro h y ⟨i, hi⟩ hmem; subst hi
    exact h i (cycSet_eq_of_sameCycle ((mem_cycSet π x0 (f i)).mp hmem)).symm
  · intro h i heq
    exact h ⟨i, rfl⟩ (by rw [← heq]; exact (mem_cycSet _ _ _).mpr SameCycle.rfl)

/-- Exact identity relating `E_iid[2^{-|hitCycs|} * unhitMass]` to `E_k - E_{k+1}`. -/
lemma iid_unhitMass_eq {l k : ℕ} (π : Perm (Tor l)) :
    (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
      (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) *
        ∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π f), pV C =
    2 * ((Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) -
         (Vol l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) *
           ∑ g : Fin (k + 1) → Tor l, (2 : ℝ) ^ (-((hitCycs π g).card : ℤ))) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hunhit_eq : ∀ f : Fin k → Tor l,
      ∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π f), pV C =
      (Vol l : ℝ)⁻¹ * ∑ x : Tor l, if cycSet π x ∉ hitCycs π f then (1 : ℝ) else 0 := by
    intro f; let U := (cycRep π).filter (fun C => C ∉ hitCycs π f)
    have hdj : Set.PairwiseDisjoint (U : Set (Finset (Tor l))) id :=
      (cycRep_pairwiseDisjoint π).subset (Finset.filter_subset _ _)
    have heq : U.biUnion id = univ.filter (fun x : Tor l => cycSet π x ∉ hitCycs π f) := by
      ext x; simp only [mem_biUnion, id_eq, U, mem_filter, cycRep, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨⟨x0, rfl⟩, hnot⟩, hx⟩
        rwa [cycSet_eq_of_sameCycle ((mem_cycSet π x0 x).mp hx).symm]
      · intro hnot
        exact ⟨cycSet π x, ⟨⟨x, rfl⟩, hnot⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
    unfold pV
    rw [← Finset.sum_div, div_eq_inv_mul, Finset.sum_boole, ← heq,
      Finset.card_biUnion hdj, Nat.cast_sum]; rfl
  have hsnoc_step : ∀ (f : Fin k → Tor l) (x : Tor l),
      (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * (if cycSet π x ∉ hitCycs π f then (1 : ℝ) else 0) =
      2 * ((2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) -
           (2 : ℝ) ^ (-((hitCycs π (Fin.snoc f x)).card : ℤ))) := by
    intro f x
    have hhit_snoc : hitCycs π (Fin.snoc f x) = insert (cycSet π x) (hitCycs π f) := by
      ext C; simp only [hitCycs, mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · left; simp
        · right; exact ⟨j, by simp⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last k, by simp⟩
        · exact ⟨j.castSucc, by simp⟩
    rw [hhit_snoc]
    by_cases hmem : cycSet π x ∈ hitCycs π f
    · simp [hmem, Finset.insert_eq_of_mem hmem]
    · rw [ite_eq_left hmem, mul_one, Finset.card_insert_of_notMem hmem]
      have hpow : (2 : ℝ) ^ (-(((hitCycs π f).card + 1 : ℕ) : ℤ)) =
          (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) := by
        rw [show -(((hitCycs π f).card + 1 : ℕ) : ℤ) = (-1 : ℤ) + -((hitCycs π f).card : ℤ) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [hpow]; ring
  let e : ((Fin k → Tor l) × Tor l) ≃ (Fin (k + 1) → Tor l) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun g => (Fin.init g, g (Fin.last k))
      left_inv := fun ⟨f, x⟩ => Prod.ext (by simp) (by simp)
      right_inv := fun g => Fin.snoc_init_self g }
  have hsum_g : ∑ g : Fin (k + 1) → Tor l, (2 : ℝ) ^ (-((hitCycs π g).card : ℤ)) =
      ∑ f : Fin k → Tor l, ∑ x : Tor l, (2 : ℝ) ^ (-((hitCycs π (Fin.snoc f x)).card : ℤ)) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]; rfl
  have hsum_lhs : ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) *
      ∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π f), pV C =
      2 * ((∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))) -
           (Vol l : ℝ)⁻¹ * ∑ g : Fin (k + 1) → Tor l, (2 : ℝ) ^ (-((hitCycs π g).card : ℤ))) := by
    simp_rw [hunhit_eq, ← mul_assoc, mul_comm _ ((Vol l : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
    simp_rw [hsnoc_step, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      card_univ, card_tor l, nsmul_eq_mul, mul_sub]
    rw [hsum_g, ← Finset.mul_sum]
    have hVne : (Vol l : ℝ) ≠ 0 := hVpos.ne'
    field_simp
  rw [hsum_lhs]
  have hp : (Vol l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (Vol l : ℝ) ^ (-(k : ℤ)) * (Vol l : ℝ)⁻¹ := by
    rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1 : ℤ) by omega,
      zpow_add₀ hVpos.ne', r_zpow_neg_one]
  rw [hp]; ring

lemma unhit_mass_bound {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ j : ℕ in atTop,
        av (2 * j + 1) β 0 (fun π => (Vol (2 * j + 1) : ℝ) ^ (-(k : ℤ)) *
          ∑ f : Fin k → Tor (2 * j + 1),
            (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f) ≤
        ε * ak k (2 * m) := by
  set η := 2 * m
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := eta_le_one hβ hm
  obtain ⟨k₀, hk₀⟩ := unhit_ak_ratio_le hη_pos hη_le1 (ε / 4) (by linarith)
  refine ⟨k₀, fun k hk => ?_⟩
  have hak_pos : 0 < ak k η := ak_pos_of_pos k hη_pos hη_le1
  have hrat := (div_le_iff₀ hak_pos).mp (hk₀ k hk)
  set δ₀ : ℝ := ε * ak k η / (4 * ((k : ℝ) + 1))
  refine ⟨δ₀, by positivity, fun δ hδ hδ_le => ?_⟩
  set ε_m : ℝ := min (min (ε / 8) (1 / 2)) (ε * ak k η / 16)
  have hεm_pos : 0 < ε_m := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  have hev_k : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun π => (Vol (2 * j + 1) : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor (2 * j + 1),
        (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)))) atTop (nhds (ak k η)) :=
    av_iid_hitCycs_tendsto hβ hm hm_pos hsat k
  have hev_k1 : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun π => (Vol (2 * j + 1) : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ∑ f : Fin (k + 1) → Tor (2 * j + 1),
        (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)))) atTop (nhds (ak (k + 1) η)) :=
    av_iid_hitCycs_tendsto hβ hm hm_pos hsat (k + 1)
  have hev_bm : ∀ᶠ j : ℕ in atTop,
      av (2 * j + 1) β 0 (fun π => if η + ε_m < bigMass δ π then (1 : ℝ) else 0) < ε_m :=
    bigMass_le_eta hβ hm hm_pos hsat hδ hεm_pos
  have hεa : 0 < ε * ak k η / 32 := by positivity
  have he1 := (tendsto_order.mp hev_k).2 (ak k η + ε * ak k η / 32) (by linarith)
  have he2 := (tendsto_order.mp hev_k).1 (ak k η - ε * ak k η / 32) (by linarith)
  have he3 := (tendsto_order.mp hev_k1).1 (ak (k + 1) η - ε * ak k η / 32) (by linarith)
  refine (he1.and (he2.and (he3.and hev_bm))).mono fun j ⟨h1, h2, h3, hbm⟩ => ?_
  set l := 2 * j + 1
  have hpt : ∀ π : Perm (Tor l),
      (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
        (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f ≤
      (1 + η + ε_m) * ((Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))) -
      2 * ((Vol l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ∑ g : Fin (k + 1) → Tor l, (2 : ℝ) ^ (-((hitCycs π g).card : ℤ))) +
      (k : ℝ) * δ + (if η + ε_m < bigMass δ π then (2 : ℝ) else 0) := by
    intro π
    set Ek := (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))
    set Ek1 := (Vol l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ∑ g : Fin (k + 1) → Tor l, (2 : ℝ) ^ (-((hitCycs π g).card : ℤ))
    have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
    have hsum_split : ∀ f : Fin k → Tor l,
        unhitBigMass δ π f ≤
        (∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π f), pV C) -
        (1 - bigMass δ π) + (k : ℝ) * δ := by
      intro f
      let S_all := (cycRep π).filter (fun C => C ∉ hitCycs π f)
      let S_big := (cycRep π).filter (fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ) ∧ C ∉ hitCycs π f)
      let S_sm := (cycRep π).filter (fun C => (C.card : ℝ) < δ * (Vol l : ℝ) ∧ C ∉ hitCycs π f)
      let H_sm := (cycRep π).filter (fun C => (C.card : ℝ) < δ * (Vol l : ℝ) ∧ C ∈ hitCycs π f)
      have hpart1 : ∑ C ∈ S_big, pV C + ∑ C ∈ S_sm, pV C = ∑ C ∈ S_all, pV C := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun C h1 h2 =>
          not_lt.mpr (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1)]
        refine Finset.sum_congr (by ext C; simp only [S_big, S_sm, S_all, mem_union, mem_filter]
                                    exact ⟨fun h => by rcases h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> exact ⟨h1, h3⟩,
                                           fun ⟨h1, h3⟩ => by rcases le_or_gt (δ * (Vol l : ℝ)) (C.card : ℝ) with h | h
                                                              · left; exact ⟨h1, h, h3⟩
                                                              · right; exact ⟨h1, h, h3⟩⟩) fun _ _ => rfl
      have hpart2 : ∑ C ∈ S_sm, pV C + ∑ C ∈ H_sm, pV C = 1 - bigMass δ π := by
        have ht : bigMass δ π + (∑ C ∈ S_sm, pV C + ∑ C ∈ H_sm, pV C) = 1 := by
          rw [bigMass_eq_sum_cycRep, ← Finset.sum_union (Finset.disjoint_left.mpr fun C h1 h2 =>
            (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2), ← Finset.sum_union
            (Finset.disjoint_left.mpr fun C h1 h2 => by
              simp only [mem_union, mem_filter, S_sm, H_sm] at h2
              rcases h2 with ⟨_, hlt, _⟩ | ⟨_, hlt, _⟩ <;> exact not_lt.mpr (mem_filter.mp h1).2 hlt)]
          rw [← sum_cycRep_pV π]
          refine Finset.sum_congr (by ext C; simp only [mem_union, mem_filter, S_sm, H_sm]
                                      exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
                                             fun h1 => by rcases le_or_gt (δ * (Vol l : ℝ)) (C.card : ℝ) with h | h
                                                          · left; exact ⟨h1, h⟩
                                                          · by_cases hm' : C ∈ hitCycs π f
                                                            · right; right; exact ⟨h1, h, hm'⟩
                                                            · right; left; exact ⟨h1, h, hm'⟩⟩)
            fun _ _ => rfl
        linarith
      have hHsm_le : ∑ C ∈ H_sm, pV C ≤ (k : ℝ) * δ := by
        have hc : H_sm.card ≤ k := by
          calc H_sm.card ≤ (hitCycs π f).card := Finset.card_le_card fun C hC => (mem_filter.mp hC).2.2
            _ ≤ (univ : Finset (Fin k)).card := Finset.card_image_le
            _ = k := Fintype.card_fin k
        calc ∑ C ∈ H_sm, pV C ≤ ∑ _C ∈ H_sm, δ := Finset.sum_le_sum fun C hC =>
              (div_le_iff₀ hVpos).mpr (mem_filter.mp hC).2.1.le
          _ = (H_sm.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ.le
      change ∑ C ∈ S_big, pV C ≤ ∑ C ∈ S_all, pV C - (1 - bigMass δ π) + (k : ℝ) * δ
      linarith
    have hEk_le1 : Ek ≤ 1 := by
      calc Ek ≤ (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ _f : Fin k → Tor l, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => two_zpow_neg_card_le_one _) (by positivity)
        _ = (Vol l : ℝ) ^ (-(k : ℤ)) * (Vol l : ℝ) ^ k := by
            congr 1; simp [card_tor l]
        _ = 1 := by rw [r_zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hVpos k).ne']
    have hbase : (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
        (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f ≤
        (1 + bigMass δ π) * Ek - 2 * Ek1 + (k : ℝ) * δ := by
      calc _ ≤ (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
            (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) *
              ((∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π f), pV C) -
               (1 - bigMass δ π) + (k : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ =>
              mul_le_mul_of_nonneg_left (hsum_split f) (by positivity)) (by positivity)
        _ = (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
              (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) *
                ∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π f), pV C -
            (1 - bigMass δ π) * Ek + (k : ℝ) * δ * Ek := by
            have hrew : ∀ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) *
                ((∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π f), pV C) -
                 (1 - bigMass δ π) + (k : ℝ) * δ) =
                (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) *
                  ∑ C ∈ (cycRep π).filter (fun C => C ∉ hitCycs π f), pV C -
                (1 - bigMass δ π) * (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) +
                (k : ℝ) * δ * (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) := fun f => by ring
            simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            dsimp only [Ek]; ring
        _ = 2 * (Ek - Ek1) - (1 - bigMass δ π) * Ek + (k : ℝ) * δ * Ek := by
            rw [iid_unhitMass_eq π]
        _ ≤ (1 + bigMass δ π) * Ek - 2 * Ek1 + (k : ℝ) * δ := by
            nlinarith [show 0 ≤ (k : ℝ) * δ by positivity]
    have hEk_nn : 0 ≤ Ek := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    by_cases hgt : η + ε_m < bigMass δ π
    · rw [ite_eq_left hgt]
      have hbm1 := (bigMass_mem_Icc δ π).2
      nlinarith
    · push Not at hgt; rw [ite_eq_right (not_lt.mpr hgt), add_zero]; nlinarith
  have hav_le : av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
        (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f) ≤
      (1 + η + ε_m) * av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) *
        ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))) -
      2 * av l β 0 (fun π => (Vol l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) *
        ∑ g : Fin (k + 1) → Tor l, (2 : ℝ) ^ (-((hitCycs π g).card : ℤ))) +
      (k : ℝ) * δ +
      2 * av l β 0 (fun π => if η + ε_m < bigMass δ π then (1 : ℝ) else 0) := by
    let Fk : Perm (Tor l) → ℝ := fun π => (Vol l : ℝ) ^ (-(k : ℤ)) *
      ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))
    let Fk1 : Perm (Tor l) → ℝ := fun π => (Vol l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) *
      ∑ g : Fin (k + 1) → Tor l, (2 : ℝ) ^ (-((hitCycs π g).card : ℤ))
    let Fbm : Perm (Tor l) → ℝ := fun π => if η + ε_m < bigMass δ π then (1 : ℝ) else 0
    have hpt' : ∀ π : Perm (Tor l),
        (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
          (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f ≤
        (1 + η + ε_m) * Fk π - 2 * Fk1 π + (k : ℝ) * δ + 2 * Fbm π := fun π => by
      have hp := hpt π
      have hb : (if η + ε_m < bigMass δ π then (2 : ℝ) else 0) = 2 * Fbm π := by
        dsimp only [Fbm]; split_ifs <;> ring
      linarith
    have h1s : ∑ π : Perm (Tor l), prob l β π * ((1 + η + ε_m) * Fk π) = (1 + η + ε_m) * av l β 0 Fk := by
      rw [av_eq_sum_prob, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2s : ∑ π : Perm (Tor l), prob l β π * (2 * Fk1 π) = 2 * av l β 0 Fk1 := by
      rw [av_eq_sum_prob, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h3s : ∑ π : Perm (Tor l), prob l β π * ((k : ℝ) * δ) = (k : ℝ) * δ := by
      rw [← Finset.sum_mul, prob_sum_one hβ.le, one_mul]
    have h4s : ∑ π : Perm (Tor l), prob l β π * (2 * Fbm π) = 2 * av l β 0 Fbm := by
      rw [av_eq_sum_prob, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    calc av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
            (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f)
        ≤ ∑ π : Perm (Tor l), prob l β π * ((1 + η + ε_m) * Fk π - 2 * Fk1 π + (k : ℝ) * δ + 2 * Fbm π) := by
          rw [av_eq_sum_prob]
          exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hpt' π) (prob_nonneg hβ.le π)
      _ = ∑ π : Perm (Tor l), prob l β π * ((1 + η + ε_m) * Fk π) -
          ∑ π : Perm (Tor l), prob l β π * (2 * Fk1 π) +
          ∑ π : Perm (Tor l), prob l β π * ((k : ℝ) * δ) +
          ∑ π : Perm (Tor l), prob l β π * (2 * Fbm π) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (1 + η + ε_m) * av l β 0 Fk - 2 * av l β 0 Fk1 + (k : ℝ) * δ + 2 * av l β 0 Fbm := by
          rw [h1s, h2s, h3s, h4s]
  have hkd : (k : ℝ) * δ ≤ ε * ak k η / 4 := by
    have : (k : ℝ) * δ₀ ≤ ε * ak k η / 4 := by
      dsimp only [δ₀]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos hε hak_pos]
    exact (mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg k)).trans this
  have hεm1 : ε_m ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hεm_half : ε_m ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεm2 : ε_m ≤ ε * ak k η / 16 := min_le_right _ _
  have h1' : av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) *
      ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))) < ak k η + ε * ak k η / 32 := h1
  have h2' : ak k η - ε * ak k η / 32 < av l β 0 (fun π => (Vol l : ℝ) ^ (-(k : ℤ)) *
      ∑ f : Fin k → Tor l, (2 : ℝ) ^ (-((hitCycs π f).card : ℤ))) := h2
  have h3' : ak (k + 1) η - ε * ak k η / 32 < av l β 0 (fun π => (Vol l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) *
      ∑ g : Fin (k + 1) → Tor l, (2 : ℝ) ^ (-((hitCycs π g).card : ℤ))) := h3
  have hbm' : av l β 0 (fun π => if η + ε_m < bigMass δ π then (1 : ℝ) else 0) < ε_m := hbm
  have hεm_a : ε_m * (ak k η + ε * ak k η / 32) ≤ ε * ak k η / 8 + ε * ak k η / 64 := by
    have h1'' : ε_m * ak k η ≤ ε * ak k η / 8 := by nlinarith
    have h2'' : ε_m * (ε * ak k η / 32) ≤ ε * ak k η / 64 := by nlinarith
    linarith
  have hη1' : 1 + η ≤ 2 := by linarith
  nlinarith

private lemma unhit_inj_vs_all {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (B : Finset X) (hBpos : 0 < B.card) (hk : k ≤ B.card) (gB : (Fin k → B) → ℝ)
    (hg0 : ∀ f, 0 ≤ gB f) (hg1 : ∀ f, gB f ≤ 1) :
    |((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B, gB f -
      ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f| ≤ (k : ℝ) ^ 2 / (B.card : ℝ) := by
  have hBposR : (0 : ℝ) < B.card := by exact_mod_cast hBpos
  have hinj_pos : 0 < (injTuples k B).card := by
    rw [card_injTuples]; exact Nat.descFactorial_pos.mpr hk
  have hinj_posR : (0 : ℝ) < (injTuples k B).card := by exact_mod_cast hinj_pos
  set S := injTuples k B
  set T := (univ : Finset (Fin k → B))
  have hTcard : (T.card : ℝ) = (B.card : ℝ) ^ k := by simp [T, Fintype.card_fin]
  have hST : S ⊆ T := Finset.subset_univ S
  have hdiff_eq : (S.card : ℝ)⁻¹ * ∑ f ∈ S, gB f - (T.card : ℝ)⁻¹ * ∑ f ∈ T, gB f =
      ((T.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T.card : ℝ)) * ∑ f ∈ S, gB f -
      (T.card : ℝ)⁻¹ * ∑ f ∈ T \ S, gB f := by
    rw [← Finset.sum_sdiff hST]
    have h1 : (S.card : ℝ) ≠ 0 := hinj_posR.ne'
    have h2 : (T.card : ℝ) ≠ 0 := by rw [hTcard]; positivity
    field_simp; ring
  have hs1_nn : 0 ≤ ∑ f ∈ S, gB f := Finset.sum_nonneg fun _ _ => hg0 _
  have hs1_le : ∑ f ∈ S, gB f ≤ S.card := (Finset.sum_le_sum fun _ _ => hg1 _).trans_eq (by simp)
  have hs2_nn : 0 ≤ ∑ f ∈ T \ S, gB f := Finset.sum_nonneg fun _ _ => hg0 _
  have hs2_le : ∑ f ∈ T \ S, gB f ≤ (T.card : ℝ) - (S.card : ℝ) := by
    calc _ ≤ ∑ _f ∈ T \ S, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hg1 _
      _ = (T.card : ℝ) - (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hST,
            Nat.cast_sub (Finset.card_le_card hST)]
  have hTpos : (0 : ℝ) < T.card := by rw [hTcard]; positivity
  have hTS_nn : 0 ≤ (T.card : ℝ) - (S.card : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hST)
  have hnoninj : (T.card : ℝ) - (S.card : ℝ) ≤ (k : ℝ) ^ 2 * (B.card : ℝ) ^ (k - 1) := by
    have hsub : T \ S ⊆ (univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).biUnion
        (fun p => univ.filter fun f : Fin k → B => f p.1 = f p.2) := by
      intro f hf
      have hn : ¬Function.Injective f := by
        have := (Finset.mem_sdiff.mp hf).2; simp [S, injTuples] at this; exact this
      unfold Function.Injective at hn; push Not at hn
      obtain ⟨i, j, heq, hne⟩ := hn
      exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hne⟩, mem_filter.mpr ⟨mem_univ _, heq⟩⟩
    have hpair : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
        (univ.filter fun f : Fin k → B => f p.1 = f p.2).card = B.card ^ (k - 1) := by
      intro ⟨i, j⟩ hne
      rw [← Fintype.card_subtype]
      let e : {f : Fin k → B // f i = f j} ≃ ({t : Fin k // t ≠ j} → B) :=
        { toFun := fun ⟨f, _⟩ t => f t.1
          invFun := fun g => ⟨fun t => if ht : t = j then g ⟨i, hne⟩ else g ⟨t, ht⟩, by simp [hne]⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun t => by
            by_cases ht : t = j
            · subst ht; simp [hf]
            · simp [ht])
          right_inv := fun g => funext fun ⟨t, ht⟩ => by simp [ht] }
      rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
        Fintype.card_fin, show Fintype.card {x : Fin k // x = j} = 1 by simp, Fintype.card_coe]
    have hnat : (T \ S).card ≤ k ^ 2 * B.card ^ (k - 1) :=
      calc (T \ S).card
          ≤ ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
              (univ.filter fun f : Fin k → B => f p.1 = f p.2).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = ∑ _p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), B.card ^ (k - 1) :=
            Finset.sum_congr rfl fun p hp => hpair p (mem_filter.mp hp).2
        _ ≤ (univ : Finset (Fin k × Fin k)).card * B.card ^ (k - 1) := by
            rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
        _ = k ^ 2 * B.card ^ (k - 1) := by simp [sq]
    rw [← Nat.cast_sub (Finset.card_le_card hST), ← Finset.card_sdiff_of_subset hST]
    exact_mod_cast hnat
  have hA_bd : ((T.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T.card : ℝ)) * ∑ f ∈ S, gB f ≤
      ((T.card : ℝ) - (S.card : ℝ)) / (T.card : ℝ) := by
    calc _ ≤ ((T.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T.card : ℝ)) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hs1_le (by positivity)
      _ = ((T.card : ℝ) - (S.card : ℝ)) / (T.card : ℝ) := by
          have hS0 : (S.card : ℝ) ≠ 0 := hinj_posR.ne'
          field_simp
  have hB_bd : (T.card : ℝ)⁻¹ * ∑ f ∈ T \ S, gB f ≤ ((T.card : ℝ) - (S.card : ℝ)) / (T.card : ℝ) := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hs2_le (by positivity)
  rw [← hTcard, hdiff_eq]
  refine (abs_le.mpr ⟨by linarith [mul_nonneg (by positivity : 0 ≤ ((T.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T.card : ℝ))) hs1_nn],
    by linarith [mul_nonneg (inv_nonneg.mpr hTpos.le) hs2_nn]⟩).trans ?_
  cases k with
  | zero =>
    have hST_eq : S = T := by ext f; simp [S, T, injTuples, Function.Injective]
    have hce : (S.card : ℝ) = (T.card : ℝ) := by rw [hST_eq]
    rw [hce, sub_self, zero_div]; positivity
  | succ k =>
    have hpow : (B.card : ℝ) ^ (k + 1) = (B.card : ℝ) * (B.card : ℝ) ^ k := by ring
    rw [hTcard, hpow] at hnoninj ⊢; simp only [Nat.add_sub_cancel] at hnoninj
    calc ((B.card : ℝ) * (B.card : ℝ) ^ k - (S.card : ℝ)) / ((B.card : ℝ) * (B.card : ℝ) ^ k)
        ≤ ((k + 1 : ℝ) ^ 2 * (B.card : ℝ) ^ k) / ((B.card : ℝ) * (B.card : ℝ) ^ k) :=
          div_le_div_of_nonneg_right (by push_cast at hnoninj; linarith) (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) ^ 2 / (B.card : ℝ) := by push_cast; field_simp

private lemma unhit_law_map {l k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (lbl : Tor l → α) (ψ : (Fin k → α) → ℝ)
    (S : Finset (Tor l)) (w : α → ℝ) (hSposN : 0 < S.card)
    (hw : ∀ o, ∑ x ∈ S, (if lbl x = o then (1 : ℝ) else 0) = (S.card : ℝ) * w o) :
    ((S.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → S, ψ (lbl ∘ fun i => (f i).1) =
    ∑ o : Fin k → α, (∏ i, w (o i)) * ψ o := by
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSposN
  rw [show ∑ f : Fin k → S, ψ (lbl ∘ fun i => (f i).1) =
      ∑ o : Fin k → α, (∑ f : Fin k → S, if (lbl ∘ fun i => (f i).1) = o then (1 : ℝ) else 0) * ψ o by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_eq_single (lbl ∘ fun i => (f i).1) (fun _ _ hne => by simp [hne.symm])
      (fun hn => (hn (mem_univ _)).elim)]; simp]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_
  have hcnt : ∑ f : Fin k → S, (if (lbl ∘ fun i => (f i).1) = o then (1 : ℝ) else 0) =
      ∏ i : Fin k, ∑ x ∈ S, (if lbl x = o i then (1 : ℝ) else 0) := by
    have hprod : ∀ f : Fin k → S, (if (lbl ∘ fun i => (f i).1) = o then (1 : ℝ) else 0) =
        ∏ i : Fin k, (if lbl (f i).1 = o i then (1 : ℝ) else 0) := fun f => by
      by_cases h : (lbl ∘ fun i => (f i).1) = o
      · rw [ite_eq_left h]; exact (Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
      · rw [ite_eq_right h]
        have : ∃ i, lbl (f i).1 ≠ o i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i, hi⟩ := this
        exact (Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    simp_rw [hprod]
    exact (Fintype.prod_sum (fun (i : Fin k) (x : S) => if lbl x.1 = o i then (1 : ℝ) else 0)).symm.trans
      (Finset.prod_congr rfl fun i _ => Finset.sum_coe_sort S (fun x => if lbl x = o i then (1 : ℝ) else 0))
  rw [hcnt]; simp_rw [hw, Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
  have hne : (S.card : ℝ) ^ k ≠ 0 := (pow_pos hSpos k).ne'
  field_simp

private lemma unhit_coll_sum {l k : ℕ} (π : Perm (Tor l)) (T : Finset (Finset (Tor l)))
    (hTsub : T ⊆ cycRep π) (S : Finset (Tor l)) (wC : Finset (Tor l) → ℝ)
    (hwC : ∀ C ∈ cycRep π, ∑ x ∈ S, (if x ∈ C then (1 : ℝ) else 0) = (S.card : ℝ) * wC C)
    (hSpos : 0 < S.card) :
    ((S.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → S,
      ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
        (if cycSet π (f p.1).1 ∈ T ∧ cycSet π (f p.1).1 = cycSet π (f p.2).1 then (1 : ℝ) else 0) ≤
    (k : ℝ) ^ 2 * ∑ C ∈ T, wC C ^ 2 := by
  have hSposR : (0 : ℝ) < S.card := by exact_mod_cast hSpos
  rw [Finset.sum_comm, Finset.mul_sum]
  calc _ ≤ ∑ _p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), ∑ C ∈ T, wC C ^ 2 := by
        refine Finset.sum_le_sum fun ⟨i, j⟩ hp => ?_
        have hne : i ≠ j := (mem_filter.mp hp).2
        have hind : ∀ f : Fin k → S,
            (if cycSet π (f i).1 ∈ T ∧ cycSet π (f i).1 = cycSet π (f j).1 then (1 : ℝ) else 0) =
            ∑ C ∈ T, (if (f i).1 ∈ C then (1 : ℝ) else 0) * (if (f j).1 ∈ C then (1 : ℝ) else 0) := by
          intro f; by_cases ht : cycSet π (f i).1 ∈ T
          · rw [Finset.sum_eq_single (cycSet π (f i).1)]
            · have h1 : (f i).1 ∈ cycSet π (f i).1 := (mem_cycSet _ _ _).mpr SameCycle.rfl
              have h2 : (f j).1 ∈ cycSet π (f i).1 ↔ cycSet π (f i).1 = cycSet π (f j).1 :=
                ⟨fun hm => cycSet_eq_of_sameCycle ((mem_cycSet π (f i).1 (f j).1).mp hm),
                 fun he => he ▸ (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
              simp [ht, h1, h2]
            · intro C hCT hCne
              have hnot : (f i).1 ∉ C := fun hm => hCne (by
                obtain ⟨x0, _, rfl⟩ := mem_image.mp (hTsub hCT)
                exact cycSet_eq_of_sameCycle ((mem_cycSet π x0 (f i).1).mp hm))
              simp [hnot]
            · intro hn; exact (hn ht).elim
          · rw [ite_eq_right (fun h => ht h.1)]; symm
            refine Finset.sum_eq_zero fun C hCT => ?_
            have hnot : (f i).1 ∉ C := fun hm => ht (by
              obtain ⟨x0, _, rfl⟩ := mem_image.mp (hTsub hCT)
              exact (cycSet_eq_of_sameCycle ((mem_cycSet π x0 (f i).1).mp hm)).symm ▸ hCT)
            simp [hnot]
        simp_rw [hind]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun C hCT => ?_
        have hk2 : 2 ≤ k := by
          have : 1 < Fintype.card (Fin k) := Fintype.one_lt_card_iff.mpr ⟨i, j, hne⟩
          exact Nat.succ_le_of_lt (by simpa [Fintype.card_fin] using this)
        have hpair_eq : ∑ f : Fin k → S, (if (f i).1 ∈ C then (1 : ℝ) else 0) * (if (f j).1 ∈ C then (1 : ℝ) else 0) =
            ((S.card : ℝ) * wC C) ^ 2 * (S.card : ℝ) ^ (k - 2) := by
          let e : (Fin k → S) ≃ (S × S) × ({t : Fin k // t ≠ i ∧ t ≠ j} → S) :=
            { toFun := fun f => ((f i, f j), fun t => f t.1)
              invFun := fun ⟨⟨a, b⟩, r⟩ t =>
                if ht1 : t = i then a else if ht2 : t = j then b else r ⟨t, ht1, ht2⟩
              left_inv := fun f => funext fun t => by
                by_cases ht1 : t = i
                · subst ht1; simp
                · by_cases ht2 : t = j
                  · subst ht2; simp [ht1]
                  · simp [ht1, ht2]
              right_inv := fun ⟨⟨a, b⟩, r⟩ => Prod.ext
                (Prod.ext (by simp) (by simp [hne.symm]))
                (funext fun ⟨t, h1, h2⟩ => by simp [h1, h2]) }
          rw [← e.symm.sum_comp, Fintype.sum_prod_type]
          have hrem : Fintype.card ({t : Fin k // t ≠ i ∧ t ≠ j} → S) = S.card ^ (k - 2) := by
            rw [Fintype.card_fun]
            have h2card : Fintype.card {t : Fin k // t = i ∨ t = j} = 2 := by
              have heq : univ.filter (fun t : Fin k => t = i ∨ t = j) = {i, j} := by ext t; simp
              rw [Fintype.card_subtype, heq, Finset.card_pair hne]
            have hsubc : Fintype.card {t : Fin k // t ≠ i ∧ t ≠ j} =
                Fintype.card {t : Fin k // ¬(t = i ∨ t = j)} :=
              Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_or.symm)
            rw [hsubc, Fintype.card_subtype_compl, h2card, Fintype.card_fin, Fintype.card_coe]
          have hsC : ∑ x : S, (if x.1 ∈ C then (1 : ℝ) else 0) = (S.card : ℝ) * wC C := by
            rw [Finset.sum_coe_sort S (fun x => if x ∈ C then (1 : ℝ) else 0)]; exact hwC C (hTsub hCT)
          simp only [e, Equiv.coe_fn_symm_mk, dite_true, hne.symm, dite_false,
            Finset.sum_const, card_univ, nsmul_eq_mul, hrem, Fintype.sum_prod_type]
          rw [show ∑ a : S, ∑ b : S, (↑(S.card ^ (k - 2)) *
              ((if a.1 ∈ C then (1 : ℝ) else 0) * (if b.1 ∈ C then (1 : ℝ) else 0))) =
              (S.card : ℝ) ^ (k - 2) *
                ((∑ a : S, if a.1 ∈ C then (1 : ℝ) else 0) * (∑ b : S, if b.1 ∈ C then (1 : ℝ) else 0)) by
            push_cast; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]]
          rw [hsC]; ring
        rw [hpair_eq]
        have hpow : (S.card : ℝ) ^ k = (S.card : ℝ) ^ 2 * (S.card : ℝ) ^ (k - 2) := by
          rw [← pow_add, Nat.add_sub_cancel' hk2]
        rw [hpow]; have h1 : (S.card : ℝ) ≠ 0 := hSposR.ne'; field_simp; exact le_rfl
    _ ≤ (k : ℝ) ^ 2 * ∑ C ∈ T, wC C ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [sq])

private lemma unhit_hw_some {l : ℕ} (π : Perm (Tor l))
    (H : Finset (Finset (Tor l))) (hHsub : H ⊆ cycRep π)
    (lbl : Tor l → Option H)
    (hlbl : ∀ x, lbl x = if hx : cycSet π x ∈ H then some ⟨cycSet π x, hx⟩ else none)
    (S : Finset (Tor l)) (C : H) :
    S.filter (fun x => lbl x = some C) = C.1 ∩ S := by
  ext x; simp only [mem_filter, mem_inter, hlbl]
  constructor
  · rintro ⟨hxS, hl⟩
    by_cases hm : cycSet π x ∈ H
    · rw [dite_eq_left hm] at hl
      have hce : cycSet π x = C.1 := congrArg Subtype.val (Option.some.inj hl)
      exact ⟨hce ▸ (mem_cycSet _ _ _).mpr SameCycle.rfl, hxS⟩
    · rw [dite_eq_right hm] at hl; cases hl
  · rintro ⟨hxC, hxS⟩; refine ⟨hxS, ?_⟩
    obtain ⟨x0, _, hx0⟩ := mem_image.mp (hHsub C.2)
    have hce : cycSet π x = C.1 := by
      rw [← hx0] at hxC ⊢; exact cycSet_eq_of_sameCycle ((mem_cycSet π x0 x).mp hxC).symm
    rw [dite_eq_left (hce ▸ C.2)]; congr 1; exact Subtype.ext hce

private lemma unhit_hw_none {l : ℕ} (π : Perm (Tor l))
    (H : Finset (Finset (Tor l))) (lbl : Tor l → Option H)
    (hlbl : ∀ x, lbl x = if hx : cycSet π x ∈ H then some ⟨cycSet π x, hx⟩ else none)
    (S : Finset (Tor l)) :
    ((cycRep π) \ H).biUnion (fun C => C ∩ S) = S.filter (fun x => lbl x = none) := by
  ext x; simp only [mem_biUnion, mem_inter, mem_filter, Finset.mem_sdiff, hlbl]
  constructor
  · rintro ⟨C, ⟨hC1, hC2⟩, hxC, hxS⟩
    obtain ⟨x0, _, rfl⟩ := mem_image.mp hC1
    have hce : cycSet π x = cycSet π x0 :=
      cycSet_eq_of_sameCycle ((mem_cycSet π x0 x).mp hxC).symm
    exact ⟨hxS, by rw [dite_eq_right (hce ▸ hC2)]⟩
  · rintro ⟨hxS, hl⟩
    by_cases hm : cycSet π x ∈ H
    · rw [dite_eq_left hm] at hl; cases hl
    · exact ⟨cycSet π x, ⟨mem_image_of_mem _ (mem_univ x), hm⟩,
        (mem_cycSet _ _ _).mpr SameCycle.rfl, hxS⟩

private lemma unhit_happrox {l k : ℕ} (π : Perm (Tor l)) (δ : ℝ)
    (H : Finset (Finset (Tor l)))
    (hH_def : H = (cycRep π).filter fun C => δ ≤ pV C)
    (lbl : Tor l → Option H)
    (hlbl : ∀ x, lbl x = if hx : cycSet π x ∈ H then some ⟨cycSet π x, hx⟩ else none)
    (f : Fin k → Tor l) :
    let T := cycRep π \ H
    let ψ : (Fin k → Option H) → ℝ := fun o =>
      (2 : ℝ) ^ (-(((univ.image o).filter fun x => x.isSome = true).card +
        (univ.filter fun i : Fin k => o i = none).card : ℤ)) *
      ∑ C : H, if some C ∉ univ.image o then pV C.1 else 0
    |(2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f - ψ (lbl ∘ f)| ≤
    ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
      if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0 := by
  intro T ψ
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hψ_bd : |ψ (lbl ∘ f)| ≤ 1 := by
    have hs_nn : 0 ≤ ∑ C : H, (if some C ∉ univ.image (lbl ∘ f) then pV C.1 else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact le_rfl | (unfold pV; positivity)
    rw [abs_of_nonneg (mul_nonneg (by positivity) hs_nn)]
    have h1 : (2 : ℝ) ^ (-(((univ.image (lbl ∘ f)).filter fun x => x.isSome = true).card +
        (univ.filter fun i : Fin k => (lbl ∘ f) i = none).card : ℤ)) ≤ 1 :=
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (zpow_zero 2)
    have h2 : ∑ C : H, (if some C ∉ univ.image (lbl ∘ f) then pV C.1 else 0) ≤ 1 :=
      calc _ ≤ ∑ C : H, pV C.1 := Finset.sum_le_sum fun _ _ => by
            split_ifs <;> first | exact le_rfl | (unfold pV; positivity)
        _ = ∑ C ∈ H, pV C := Finset.sum_coe_sort H pV
        _ ≤ ∑ C ∈ cycRep π, pV C := Finset.sum_le_sum_of_subset_of_nonneg
            (hH_def ▸ Finset.filter_subset _ _) fun _ _ _ => by unfold pV; positivity
        _ = 1 := sum_cycRep_pV π
    exact (mul_le_mul h1 h2 hs_nn zero_le_one).trans_eq (one_mul 1)
  have hunh_eq : unhitBigMass δ π f = ∑ C : H, if some C ∉ univ.image (lbl ∘ f) then pV C.1 else 0 := by
    unfold unhitBigMass
    have hH_eq : (cycRep π).filter (fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ) ∧ C ∉ hitCycs π f) =
        H.filter (fun C => C ∉ hitCycs π f) := by
      ext C; simp only [hH_def, mem_filter, pV, le_div_iff₀ hVpos, and_assoc]
    rw [hH_eq, Finset.sum_filter, ← Finset.sum_coe_sort H (fun C => if C ∉ hitCycs π f then pV C else 0)]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hiff : C.1 ∉ hitCycs π f ↔ some C ∉ univ.image (lbl ∘ f) := by
      simp only [hitCycs, mem_image, mem_univ, true_and, Function.comp_apply]
      constructor
      · intro h ⟨i, hi⟩; apply h; refine ⟨i, ?_⟩
        rw [hlbl] at hi
        by_cases hmem : cycSet π (f i) ∈ H
        · rw [dite_eq_left hmem] at hi; exact congrArg Subtype.val (Option.some.inj hi)
        · rw [dite_eq_right hmem] at hi; cases hi
      · intro h ⟨i, hi⟩; apply h; refine ⟨i, ?_⟩
        rw [hlbl, dite_eq_left (hi ▸ C.2)]; congr 1; exact Subtype.ext hi
    rw [if_congr hiff rfl rfl]
  by_cases hcoll : ∃ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
      cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2)
  · obtain ⟨p0, hp0, hc0⟩ := hcoll
    have h1 := Finset.single_le_sum (s := univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2)
      (f := fun p : Fin k × Fin k =>
        if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) hp0
    rw [ite_eq_left hc0] at h1
    have hψ0 : 0 ≤ ψ (lbl ∘ f) := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact le_rfl | (unfold pV; positivity))
    have hψ1 : ψ (lbl ∘ f) ≤ 1 := (le_abs_self _).trans hψ_bd
    have hg0 : 0 ≤ (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f :=
      mul_nonneg (by positivity) (unhitBigMass_mem_Icc δ π f).1
    have hg1 : (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f ≤ 1 :=
      (mul_le_mul (two_zpow_neg_card_le_one _) (unhitBigMass_mem_Icc δ π f).2
        (unhitBigMass_mem_Icc δ π f).1 zero_le_one).trans_eq (one_mul 1)
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans h1
  · push Not at hcoll
    have hcard_eq : (hitCycs π f).card =
        ((univ.image (lbl ∘ f)).filter fun x => x.isSome = true).card +
        (univ.filter fun i : Fin k => (lbl ∘ f) i = none).card := by
      let big := (hitCycs π f).filter (· ∈ H)
      let sm := (hitCycs π f).filter (· ∉ H)
      have hsp : (hitCycs π f).card = big.card + sm.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun C h1 h2 => by
          have h1' : C ∈ H := (mem_filter.mp h1).2
          have h2' : C ∉ H := (mem_filter.mp h2).2
          exact h2' h1')]
        congr 1; ext C; simp [big, sm]; tauto
      have hbig : big.card = ((univ.image (lbl ∘ f)).filter fun x => x.isSome = true).card := by
        refine Finset.card_bij (fun C hC => some ⟨C, (mem_filter.mp hC).2⟩) ?_ ?_ ?_
        · intro C hC; obtain ⟨hC1, hC2⟩ := mem_filter.mp hC
          obtain ⟨i, _, rfl⟩ := mem_image.mp hC1
          refine mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, ?_⟩, rfl⟩
          simp [Function.comp_apply, hlbl, hC2]
        · intro C1 _ C2 _ he; exact congrArg Subtype.val (Option.some.inj he)
        · intro o ho; obtain ⟨ho1, ho2⟩ := mem_filter.mp ho
          obtain ⟨i, _, hi⟩ := mem_image.mp ho1
          rw [Function.comp_apply, hlbl] at hi
          by_cases hmem : cycSet π (f i) ∈ H
          · rw [dite_eq_left hmem] at hi; subst hi
            exact ⟨cycSet π (f i), mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), hmem⟩, rfl⟩
          · rw [dite_eq_right hmem] at hi; subst hi; simp at ho2
      have hsm : sm.card = (univ.filter fun i : Fin k => (lbl ∘ f) i = none).card := by
        have hinj : Set.InjOn (fun i : Fin k => cycSet π (f i)) (univ.filter fun i : Fin k => (lbl ∘ f) i = none) := by
          intro i hi j hj heq; by_contra hne
          have hni : cycSet π (f i) ∉ H := by
            have hnone := (mem_filter.mp hi).2
            rw [Function.comp_apply, hlbl] at hnone
            by_cases hm : cycSet π (f i) ∈ H
            · rw [dite_eq_left hm] at hnone; cases hnone
            · exact hm
          exact hcoll (i, j) (mem_filter.mpr ⟨mem_univ _, hne⟩)
            (Finset.mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), hni⟩) heq
        have himg : (univ.filter fun i : Fin k => (lbl ∘ f) i = none).image (fun i => cycSet π (f i)) = sm := by
          ext C; simp only [sm, hitCycs, mem_filter, mem_image, mem_univ, true_and, Function.comp_apply, hlbl]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases hm : cycSet π (f i) ∈ H
            · rw [dite_eq_left hm] at hi; cases hi
            · exact ⟨⟨i, rfl⟩, hm⟩
          · rintro ⟨⟨i, rfl⟩, hm⟩; exact ⟨i, by rw [dite_eq_right hm], rfl⟩
        rw [← himg, Finset.card_image_of_injOn hinj]
      rw [hsp, hbig, hsm]
    have heq : (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f = ψ (lbl ∘ f) := by
      dsimp only [ψ]; rw [hunh_eq, hcard_eq]; push_cast; rfl
    rw [heq, sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Compare box sampling vs i.i.d. sampling for `2^{-|hitCycs π f|} * unhitBigMass δ π f`. -/
lemma unhit_box_vs_iid {l r k : ℕ} (hr : r ≤ l + 2) (hk : k ≤ (r + 1) ^ 3)
    {δ : ℝ} (hδ : 0 < δ) (π : Perm (Tor l)) (z : Tor l) :
    |((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ injTuples k (boxSet l r z),
        (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
          unhitBigMass δ π (fun i => (f i).1) -
      (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l,
        (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f| ≤
    (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
    2 * (k : ℝ) * Real.sqrt (Z9Of (r := r) z π / δ) +
    (k : ℝ) ^ 2 * (3 * δ + 2 * Z9Of (r := r) z π) := by
  set B := boxSet l r z
  have hBcard : B.card = (r + 1) ^ 3 := card_boxSet hr z
  have hBpos : 0 < B.card := by rw [hBcard]; positivity
  have hBne : (B.card : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  let gV : (Fin k → Tor l) → ℝ := fun f =>
    (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) * unhitBigMass δ π f
  let gB : (Fin k → B) → ℝ := fun f => gV (fun i => (f i).1)
  have hgV0 : ∀ f, 0 ≤ gV f := fun f => mul_nonneg (by positivity) (unhitBigMass_mem_Icc δ π f).1
  have hgV1 : ∀ f, gV f ≤ 1 := fun f =>
    (mul_le_mul (two_zpow_neg_card_le_one _) (unhitBigMass_mem_Icc δ π f).2
      (unhitBigMass_mem_Icc δ π f).1 zero_le_one).trans_eq (one_mul 1)
  have hstep1 : |((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B, gB f -
      ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f| ≤ (k : ℝ) ^ 2 / (B.card : ℝ) :=
    unhit_inj_vs_all B hBpos (hBcard ▸ hk) gB (fun f => hgV0 _) (fun f => hgV1 _)
  let H : Finset (Finset (Tor l)) := (cycRep π).filter fun C => δ ≤ pV C
  let T : Finset (Finset (Tor l)) := cycRep π \ H
  have hH_card : (H.card : ℝ) ≤ 1 / δ := by
    have heq : H = (cycRep π).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ) := by
      ext C; simp only [H, mem_filter, pV, le_div_iff₀ hVpos]
    rw [heq]; exact card_bigCyc_le hδ
  let q : Option H → ℝ
    | some C => pV C.1
    | none => ∑ C ∈ T, pV C
  let qB : Option H → ℝ
    | some C => pB (r := r) z C.1
    | none => ∑ C ∈ T, pB (r := r) z C
  have hq0 : ∀ o, 0 ≤ q o := fun o => by
    cases o with
    | none => exact Finset.sum_nonneg fun _ _ => by unfold pV; positivity
    | some C => dsimp only [q]; unfold pV; positivity
  have hqB0 : ∀ o, 0 ≤ qB o := fun o => by
    cases o with
    | none => exact Finset.sum_nonneg fun _ _ => by unfold pB; positivity
    | some C => dsimp only [qB]; unfold pB; positivity
  have hsq : ∑ o : Option H, q o = 1 := by
    rw [Fintype.sum_option]; dsimp only [q]
    rw [Finset.sum_coe_sort H pV, Finset.sum_sdiff (Finset.filter_subset _ _), sum_cycRep_pV π]
  have hsqB : ∑ o : Option H, qB o = 1 := by
    rw [Fintype.sum_option]; dsimp only [qB]
    rw [Finset.sum_coe_sort H (pB (r := r) z), Finset.sum_sdiff (Finset.filter_subset _ _),
      sum_cycRep_inter_pB hr π z]
  let lbl : Tor l → Option H := fun x =>
    if hx : cycSet π x ∈ H then some ⟨cycSet π x, hx⟩ else none
  let ψ : (Fin k → Option H) → ℝ := fun o =>
    (2 : ℝ) ^ (-(((univ.image o).filter fun x => x.isSome = true).card +
      (univ.filter fun i : Fin k => o i = none).card : ℤ)) *
    ∑ C : H, if some C ∉ univ.image o then pV C.1 else 0
  have hψ_bd : ∀ o, |ψ o| ≤ 1 := fun o => by
    have hs_nn : 0 ≤ ∑ C : H, (if some C ∉ univ.image o then pV C.1 else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact le_rfl | (unfold pV; positivity)
    rw [abs_of_nonneg (mul_nonneg (by positivity) hs_nn)]
    have h1 : (2 : ℝ) ^ (-(((univ.image o).filter fun x => x.isSome = true).card +
        (univ.filter fun i : Fin k => o i = none).card : ℤ)) ≤ 1 :=
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans_eq (zpow_zero 2)
    have h2 : ∑ C : H, (if some C ∉ univ.image o then pV C.1 else 0) ≤ 1 :=
      calc _ ≤ ∑ C : H, pV C.1 := Finset.sum_le_sum fun _ _ => by
            split_ifs <;> first | exact le_rfl | (unfold pV; positivity)
        _ = ∑ C ∈ H, pV C := Finset.sum_coe_sort H pV
        _ ≤ ∑ C ∈ cycRep π, pV C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by unfold pV; positivity
        _ = 1 := sum_cycRep_pV π
    exact (mul_le_mul h1 h2 hs_nn zero_le_one).trans_eq (one_mul 1)
  have hwB : ∀ o, ∑ x ∈ B, (if lbl x = o then (1 : ℝ) else 0) = (B.card : ℝ) * qB o := fun o => by
    cases o with
    | some C =>
      rw [Finset.sum_boole, unhit_hw_some π H (Finset.filter_subset _ _) lbl (fun _ => rfl) B C]
      dsimp only [qB, pB]; change ((C.1 ∩ B).card : ℝ) = (B.card : ℝ) * (((C.1 ∩ B).card : ℝ) / (B.card : ℝ))
      exact (mul_div_cancel₀ _ hBne).symm
    | none =>
      have hdj : Set.PairwiseDisjoint (T : Set (Finset (Tor l))) (fun C => C ∩ B) :=
        fun C1 h1 C2 h2 hne => (cycRep_pairwiseDisjoint π (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1 hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
      rw [Finset.sum_boole, ← unhit_hw_none π H lbl (fun _ => rfl) B, Finset.card_biUnion hdj, Nat.cast_sum]
      dsimp only [qB, pB]; rw [← Finset.sum_div]
      change ∑ C ∈ T, ((C ∩ B).card : ℝ) = (B.card : ℝ) * ((∑ C ∈ T, ((C ∩ B).card : ℝ)) / (B.card : ℝ))
      exact (mul_div_cancel₀ _ hBne).symm
  have hwV : ∀ o, ∑ x ∈ (univ : Finset (Tor l)), (if lbl x = o then (1 : ℝ) else 0) =
      ((univ : Finset (Tor l)).card : ℝ) * q o := fun o => by
    simp only [card_univ, card_tor l]; cases o with
    | some C =>
      rw [Finset.sum_boole, unhit_hw_some π H (Finset.filter_subset _ _) lbl (fun _ => rfl) univ C,
        Finset.inter_univ]
      dsimp only [q, pV]; exact (mul_div_cancel₀ _ hVpos.ne').symm
    | none =>
      have hdj : Set.PairwiseDisjoint (T : Set (Finset (Tor l))) id :=
        (cycRep_pairwiseDisjoint π).subset (fun C hC => (Finset.mem_sdiff.mp hC).1)
      have heq := unhit_hw_none π H lbl (fun _ => rfl) univ
      simp_rw [Finset.inter_univ] at heq
      rw [Finset.sum_boole, ← heq,
        show (T.biUnion fun C => C).card = ∑ C ∈ T, C.card from Finset.card_biUnion hdj,
        Nat.cast_sum]
      dsimp only [q, pV]; rw [← Finset.sum_div]; exact (mul_div_cancel₀ _ hVpos.ne').symm
  have hcoll_B := unhit_coll_sum (k := k) π T Finset.sdiff_subset B (pB (r := r) z) (fun C _ => by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
    dsimp only [pB]; change ((C ∩ B).card : ℝ) = (B.card : ℝ) * (((C ∩ B).card : ℝ) / (B.card : ℝ))
    exact (mul_div_cancel₀ _ hBne).symm) hBpos
  have hcoll_V := unhit_coll_sum (k := k) π T Finset.sdiff_subset univ pV (fun C _ => by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, univ_inter, card_univ, card_tor l]
    dsimp only [pV]; exact (mul_div_cancel₀ _ hVpos.ne').symm) (by rw [card_univ, card_tor l]; exact vol_pos l)
  have hT_pV2 : ∑ C ∈ T, pV C ^ 2 ≤ δ := by
    calc ∑ C ∈ T, pV C ^ 2 ≤ ∑ C ∈ T, δ * pV C := Finset.sum_le_sum fun C hC => by
          have hlt : pV C < δ := by
            have := (Finset.mem_sdiff.mp hC).2
            simp only [H, mem_filter, (Finset.mem_sdiff.mp hC).1, true_and, not_le] at this
            exact this
          have h0 : 0 ≤ pV C := by unfold pV; positivity
          nlinarith
      _ = δ * ∑ C ∈ T, pV C := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by
          rw [← sum_cycRep_pV π]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by unfold pV; positivity) hδ.le
      _ = δ := mul_one δ
  have hT_pB2 : ∑ C ∈ T, pB (r := r) z C ^ 2 ≤ 2 * δ + 2 * Z9Of (r := r) z π := by
    have hpt : ∀ C ∈ T, pB (r := r) z C ^ 2 ≤ 2 * pV C ^ 2 + 2 * (pB (r := r) z C - pV C) ^ 2 :=
      fun C _ => by nlinarith [sq_nonneg (pB (r := r) z C - 2 * pV C)]
    have hZ : ∑ C ∈ T, (pB (r := r) z C - pV C) ^ 2 ≤ Z9Of (r := r) z π :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
    calc ∑ C ∈ T, pB (r := r) z C ^ 2
        ≤ ∑ C ∈ T, (2 * pV C ^ 2 + 2 * (pB (r := r) z C - pV C) ^ 2) := Finset.sum_le_sum hpt
      _ = 2 * ∑ C ∈ T, pV C ^ 2 + 2 * ∑ C ∈ T, (pB (r := r) z C - pV C) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * δ + 2 * Z9Of (r := r) z π := by linarith
  have htv := tv_prod_bound k qB q hqB0 hq0 hsqB hsq ψ hψ_bd
  have hL1 : ∑ o : Option H, |qB o - q o| ≤ 2 * Real.sqrt (Z9Of (r := r) z π / δ) := by
    rw [Fintype.sum_option]
    have hH_sum : ∑ C : H, |qB (some C) - q (some C)| ≤ Real.sqrt (Z9Of (r := r) z π / δ) := by
      rw [Finset.sum_coe_sort H (fun C => |pB (r := r) z C - pV C|)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq H (fun _ => (1 : ℝ)) (fun C => |pB (r := r) z C - pV C|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hZ_sub : ∑ C ∈ H, (pB (r := r) z C - pV C) ^ 2 ≤ Z9Of (r := r) z π :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hZ_nn : 0 ≤ Z9Of (r := r) z π := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (div_nonneg hZ_nn hδ.le)]
                               calc _ ≤ (H.card : ℝ) * ∑ C ∈ H, (pB (r := r) z C - pV C) ^ 2 := hcs
                                 _ ≤ (1 / δ) * Z9Of (r := r) z π := mul_le_mul hH_card hZ_sub
                                     (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                                 _ = Z9Of (r := r) z π / δ := by ring) (Real.sqrt_nonneg _)
    have hnone_eq : |qB none - q none| ≤ ∑ C : H, |qB (some C) - q (some C)| := by
      have : qB none - q none = -(∑ C : H, (qB (some C) - q (some C))) := by
        rw [Fintype.sum_option] at hsq hsqB
        rw [Finset.sum_sub_distrib]; linarith
      rw [this, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
    linarith
  have hstepB : |((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f -
      ∑ o : Fin k → Option H, (∏ i, qB (o i)) * ψ o| ≤ (k : ℝ) ^ 2 * (2 * δ + 2 * Z9Of (r := r) z π) := by
    have hmap := unhit_law_map (k := k) lbl ψ B qB hBpos hwB
    have h1 : ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f -
        ∑ o : Fin k → Option H, (∏ i, qB (o i)) * ψ o =
        ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, (gB f - ψ (lbl ∘ fun i => (f i).1)) := by
      rw [← hmap, ← mul_sub, Finset.sum_sub_distrib]
    rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    have habs : |∑ f : Fin k → B, (gB f - ψ (lbl ∘ fun i => (f i).1))| ≤
        ∑ f : Fin k → B, ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
          if cycSet π (f p.1).1 ∈ T ∧ cycSet π (f p.1).1 = cycSet π (f p.2).1 then (1 : ℝ) else 0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun f _ => unhit_happrox π δ H rfl lbl (fun _ => rfl) (fun i => (f i).1))
    exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans
      (hcoll_B.trans (mul_le_mul_of_nonneg_left hT_pB2 (sq_nonneg _)))
  have hstepV : |(Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, gV f -
      ∑ o : Fin k → Option H, (∏ i, q (o i)) * ψ o| ≤ (k : ℝ) ^ 2 * δ := by
    have hUpos : 0 < (univ : Finset (Tor l)).card := by rw [card_univ, card_tor l]; exact vol_pos l
    have heqV : (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, gV f =
        (((univ : Finset (Tor l)).card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → (univ : Finset (Tor l)), gV (fun i => (f i).1) := by
      simp only [card_univ, card_tor l, r_zpow_neg, zpow_natCast]; congr 1
      let eU : (Fin k → (univ : Finset (Tor l))) ≃ (Fin k → Tor l) :=
        { toFun := fun f i => (f i).1, invFun := fun f i => ⟨f i, mem_univ _⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact (eU.sum_comp gV).symm
    have hmap := unhit_law_map (k := k) lbl ψ univ q hUpos hwV
    have h1 : (((univ : Finset (Tor l)).card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → (univ : Finset (Tor l)), gV (fun i => (f i).1) -
        ∑ o : Fin k → Option H, (∏ i, q (o i)) * ψ o =
        (((univ : Finset (Tor l)).card : ℝ) ^ k)⁻¹ *
          ∑ f : Fin k → (univ : Finset (Tor l)), (gV (fun i => (f i).1) - ψ (lbl ∘ fun i => (f i).1)) := by
      rw [← hmap, ← mul_sub, Finset.sum_sub_distrib]
    rw [heqV, h1, abs_mul, abs_of_nonneg (by positivity)]
    have habs : |∑ f : Fin k → (univ : Finset (Tor l)), (gV (fun i => (f i).1) - ψ (lbl ∘ fun i => (f i).1))| ≤
        ∑ f : Fin k → (univ : Finset (Tor l)), ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
          if cycSet π (f p.1).1 ∈ T ∧ cycSet π (f p.1).1 = cycSet π (f p.2).1 then (1 : ℝ) else 0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun f _ => unhit_happrox π δ H rfl lbl (fun _ => rfl) (fun i => (f i).1))
    exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans
      (hcoll_V.trans (mul_le_mul_of_nonneg_left hT_pV2 (sq_nonneg _)))
  have htv_eq : |∑ o : Fin k → Option H, (∏ i, qB (o i)) * ψ o -
      ∑ o : Fin k → Option H, (∏ i, q (o i)) * ψ o| ≤ 2 * (k : ℝ) * Real.sqrt (Z9Of (r := r) z π / δ) := by
    rw [← Finset.sum_sub_distrib]
    have : ∑ o : Fin k → Option H, ((∏ i, qB (o i)) * ψ o - (∏ i, q (o i)) * ψ o) =
        ∑ o : Fin k → Option H, ((∏ i, qB (o i)) - (∏ i, q (o i))) * ψ o :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; exact htv.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have h1 := abs_sub_le (((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B, gB f)
    (((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f)
    ((Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, gV f)
  have h2 := abs_sub_le (((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f)
    (∑ o : Fin k → Option H, (∏ i, qB (o i)) * ψ o)
    ((Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, gV f)
  have h3 := abs_sub_le (∑ o : Fin k → Option H, (∏ i, qB (o i)) * ψ o)
    (∑ o : Fin k → Option H, (∏ i, q (o i)) * ψ o)
    ((Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, gV f)
  rw [abs_sub_comm (∑ o : Fin k → Option H, (∏ i, q (o i)) * ψ o)] at h3
  have hstep1' : |((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B, gB f -
      ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, gB f| ≤ (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) :=
    hstep1.trans_eq (by rw [hBcard]; push_cast; rfl)
  change |((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B, gB f -
      (Vol l : ℝ) ^ (-(k : ℤ)) * ∑ f : Fin k → Tor l, gV f| ≤ _
  linarith [h1, h2, h3, hstep1', hstepB, hstepV, htv_eq]

/-! ### Step 6c: Direct box bound on missing any arc in `bigArcs π ε'` -/


end MassAndArcs5

end FerroODCM
end
