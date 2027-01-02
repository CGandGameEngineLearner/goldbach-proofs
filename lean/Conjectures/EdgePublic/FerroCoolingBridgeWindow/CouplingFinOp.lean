import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingMeasure
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingIdeal

/-
Bridge between finite-permutation cycle structure and `RefreshPath.State`,
exact cycle merge and split formulas for `ranks l (π * Equiv.swap x y)`,
deterministic O(1 / V l) comparison of `finOp` against `K_plus`/`K_minus`,
and growth of `V l` and `Dval β l` from `Ar β`.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory
open scoped Classical ENNReal

/-! ### Cycle structure of `ranks l σ`, merge/split algebra, and `RefreshPath.State` -/

lemma ranks_eq_enum (l : ℕ) (σ : Equiv.Perm (X l)) :
    ranks l σ = @RankPerm.enum (X l) _ σ := by
  funext i
  unfold ranks RankPerm.enum
  simp only [len_eq_minimalPeriod, ← card_X l]

lemma rank_eq_ranks (l : ℕ) (w : Z l) : rank l w = ranks l (perm l w) := by
  funext i
  unfold rank
  simp

private lemma rank_eq_self_of_state {x : Y} (hx : RefreshPath.State x) : RefreshPath.rank x = x := by
  funext n
  by_contra hne
  have hrx := RefreshPath.rank_state hx.2.1 hx.2.2
  have hlt_iff : ∀ t : ℝ, 0 < t → (t < RefreshPath.rank x n ↔ t < x n) := by
    intro t ht
    rw [TothMixing.lt_rank_iff_lt_ncard hx.2.1 hx.2.2.summable ht n]
    have hfin : {k : ℕ | t < x k}.Finite := by
      have h0 : Tendsto x atTop (nhds 0) := hx.2.2.summable.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) t ht
      refine (Finset.range N).finite_toSet.subset fun k hk => ?_
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hle := hN k (Nat.le_of_not_lt hge)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx.2.1 k)] at hle
      exact not_lt_of_ge hle.le hk
    constructor
    · intro hcard
      by_contra hle
      have hsub : {k : ℕ | t < x k} ⊆ ((Finset.range n : Finset ℕ) : Set ℕ) := fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_range]
        have htk : t < x k := hk
        by_contra hge
        have := hx.1 (Nat.le_of_not_lt hge)
        linarith
      have hc := Set.ncard_le_ncard hsub (Finset.range n).finite_toSet
      rw [Set.ncard_coe_finset, Finset.card_range] at hc
      omega
    · intro htx
      have hsub : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) ⊆ {k : ℕ | t < x k} := fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hk
        exact lt_of_lt_of_le htx (hx.1 hk)
      have hc := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, Finset.card_range] at hc
      omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : 0 < (RefreshPath.rank x n + x n) / 2 := by linarith [hrx.2.1 n, hx.2.1 n]
    have := (hlt_iff _ hm).mpr (by linarith)
    linarith
  · have hm : 0 < (RefreshPath.rank x n + x n) / 2 := by linarith [hrx.2.1 n, hx.2.1 n]
    have := (hlt_iff _ hm).mp (by linarith)
    linarith

private lemma sameCycle_pow_right {l : ℕ} (π : Equiv.Perm (X l)) (k : ℕ) (x : X l) :
    π.SameCycle x ((π ^ k) x) :=
  ⟨(k : ℤ), by simp [zpow_natCast]⟩

private lemma sameCycle_nat_of_finite {l : ℕ} {π : Equiv.Perm (X l)} {x y : X l}
    (h : π.SameCycle x y) : ∃ k : ℕ, (π ^ k) x = y := by
  obtain ⟨n, rfl⟩ := h
  have hpos : 0 < orderOf π := orderOf_pos π
  have hnn : 0 ≤ n % (orderOf π : ℤ) := Int.emod_nonneg n (by exact_mod_cast hpos.ne')
  refine ⟨(n % (orderOf π : ℤ)).toNat, ?_⟩
  have hdiv : n = (orderOf π : ℤ) * (n / (orderOf π : ℤ)) + n % (orderOf π : ℤ) :=
    (Int.mul_ediv_add_emod n (orderOf π : ℤ)).symm
  have hord : π ^ (orderOf π : ℤ) = 1 := by rw [zpow_natCast]; exact pow_orderOf_eq_one π
  calc (π ^ (n % (orderOf π : ℤ)).toNat) x
      = (π ^ (n % (orderOf π : ℤ))) x := by rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    _ = ((π ^ (orderOf π : ℤ)) ^ (n / (orderOf π : ℤ)) * π ^ (n % (orderOf π : ℤ))) x := by
        rw [hord, one_zpow, one_mul]
    _ = (π ^ n) x := by rw [← zpow_mul, ← zpow_add, ← hdiv]

private lemma orbit_eq_iff {l : ℕ} (π : Equiv.Perm (X l)) (x y : X l) :
    Cooling.orbit π x = Cooling.orbit π y ↔ π.SameCycle x y := by
  constructor
  · intro h
    have hy : y ∈ Cooling.orbit π x :=
      h ▸ ((Cooling.mem_orbit π y y).mpr (Equiv.Perm.SameCycle.refl π y))
    exact (Cooling.mem_orbit π x y).mp hy
  · intro h
    ext z
    rw [Cooling.mem_orbit, Cooling.mem_orbit]
    exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩

private lemma minimalPeriod_dvd_iff {l : ℕ} (π : Equiv.Perm (X l)) (x : X l) (k : ℕ) :
    Function.minimalPeriod π x ∣ k ↔ (π ^ k) x = x := by
  constructor
  · rintro ⟨m, rfl⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply,
        show (π ^ Function.minimalPeriod π x) x = x from Function.isPeriodicPt_minimalPeriod π x, ih]
  · intro h
    exact Function.IsPeriodicPt.minimalPeriod_dvd (f := ⇑π) (n := k) (x := x)
      (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using h)

lemma ranks_state (l : ℕ) (σ : Equiv.Perm (X l)) : RefreshPath.State (ranks l σ) := by
  rw [ranks_eq_enum]
  have hg := RankPerm.good σ
  refine ⟨hg.1, hg.2.1, ?_⟩
  let N := (RankPerm.circles σ).card
  have hfin : (∑ i ∈ Finset.range N, @RankPerm.enum (X l) _ σ i) = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    trans (∑ i : Fin N, ((RankPerm.arrange σ i).val.card : ℝ) / (Fintype.card (X l) : ℝ))
    · exact Finset.sum_congr rfl fun i _ => RankPerm.enum_eq σ i
    · rw [← Finset.sum_div, ← Nat.cast_sum, RankPerm.arrange_sum]
      have hV : (Fintype.card (X l) : ℝ) ≠ 0 := by rw [card_X]; exact_mod_cast (V_pos l).ne'
      exact div_self hV
  rw [← hfin]
  exact hasSum_sum_of_ne_finset_zero fun i hi =>
    RankPerm.enum_zero σ (Nat.le_of_not_lt (by simpa using hi))

lemma rank_state (l : ℕ) (w : Z l) : RefreshPath.State (rank l w) := by
  rw [rank_eq_ranks]; exact ranks_state l (perm l w)

lemma ranks_conj (l : ℕ) (γ σ : Equiv.Perm (X l)) : ranks l (γ * σ * γ⁻¹) = ranks l σ := by
  funext i
  unfold ranks
  have hlen (x : X l) : len (γ * σ * γ⁻¹) (γ x) = len σ x := by
    rw [len_eq_minimalPeriod, len_eq_minimalPeriod]
    have hpow : ∀ k : ℕ, ((γ * σ * γ⁻¹) ^ k) (γ x) = γ ((σ ^ k) x) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          show γ⁻¹ (γ ((σ ^ k) x)) = (σ ^ k) x from γ.symm_apply_apply _, pow_succ',
          Equiv.Perm.mul_apply]
    have hiff : ∀ k : ℕ, ((γ * σ * γ⁻¹) ^ k) (γ x) = γ x ↔ (σ ^ k) x = x := fun k => by
      rw [hpow k]; exact γ.injective.eq_iff
    apply Nat.dvd_antisymm
    · exact (minimalPeriod_dvd_iff _ _ _).mpr ((hiff _).mpr ((minimalPeriod_dvd_iff _ _ _).mp dvd_rfl))
    · exact (minimalPeriod_dvd_iff _ _ _).mpr ((hiff _).mp ((minimalPeriod_dvd_iff _ _ _).mp dvd_rfl))
  have habove (k : ℕ) :
      (∑ x : X l, if k ≤ len (γ * σ * γ⁻¹) x then (1 : ℝ) / len (γ * σ * γ⁻¹) x else 0) =
      ∑ x : X l, if k ≤ len σ x then (1 : ℝ) / len σ x else 0 := by
    refine Fintype.sum_equiv γ.symm _ _ fun x => ?_
    have hx := hlen (γ.symm x)
    simp only [Equiv.apply_symm_apply] at hx
    rw [hx]
  simp_rw [habove]

lemma rank_meas (l : ℕ) : Measurable (rank l) := by
  rw [show rank l = fun w => ranks l (perm l w) from funext (rank_eq_ranks l)]
  exact Measurable.of_eval fun i => permAnyMeas (fun σ => ranks l σ i)

lemma ncard_gt_eq_card_filter_circles (l : ℕ) (σ : Equiv.Perm (X l)) {t : ℝ} (ht : 0 < t) :
    {i : ℕ | t < ranks l σ i}.ncard =
      ((RankPerm.circles σ).filter (fun C : Finset (X l) => t < (C.card : ℝ) / V l)).card := by
  rw [ranks_eq_enum]
  let N := (RankPerm.circles σ).card
  have hsub : {i : ℕ | t < @RankPerm.enum (X l) _ σ i} =
      (((Finset.univ.filter (fun j : Fin N => t < ((RankPerm.arrange σ j).val.card : ℝ) / V l)).image
        Fin.val : Finset ℕ) : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have hlt : i < N := by
        by_contra hge
        have hz := RankPerm.enum_zero (σ := σ) (Nat.le_of_not_lt hge)
        linarith
      refine ⟨⟨i, hlt⟩, ?_, rfl⟩
      have heq := RankPerm.enum_eq (σ := σ) ⟨i, hlt⟩
      rw [card_X l] at heq
      rwa [← heq]
    · rintro ⟨j, hj, rfl⟩
      have heq := RankPerm.enum_eq (σ := σ) j
      rw [card_X l] at heq
      rwa [heq]
  rw [hsub, Set.ncard_coe_finset, Finset.card_image_of_injective _ Fin.val_injective]
  refine Finset.card_bij (fun j _ => (RankPerm.arrange σ j).val) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨(RankPerm.arrange σ j).2, hj⟩
  · intro j₁ _ j₂ _ h
    exact (RankPerm.arrange σ).injective (Subtype.ext h)
  · intro C hC
    simp only [Finset.mem_filter] at hC
    refine ⟨(RankPerm.arrange σ).symm ⟨C, hC.1⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact hC.2

lemma eq_of_gt_iff_gt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → (t < a ↔ t < b)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : 0 < (a + b) / 2 := by linarith
    have h2 : (a + b) / 2 < b := by linarith
    have h1 := (h ((a + b) / 2) hm).mpr h2
    linarith
  · have hm : 0 < (a + b) / 2 := by linarith
    have h1 : (a + b) / 2 < a := by linarith
    have h2 := (h ((a + b) / 2) hm).mp h1
    linarith

lemma ranks_eq_rank_of_ncard {l : ℕ} {σ : Equiv.Perm (X l)} {y : Y}
    (hy : ∀ i, 0 ≤ y i) (hys : HasSum y 1)
    (hcard : ∀ t : ℝ, 0 < t →
      ((RankPerm.circles σ).filter (fun C : Finset (X l) => t < (C.card : ℝ) / V l)).card =
      {i : ℕ | t < y i}.ncard) :
    ranks l σ = RefreshPath.rank y := by
  have hs1 := ranks_state l σ
  have hs2 := RefreshPath.rank_state hy hys
  funext k
  refine eq_of_gt_iff_gt (hs1.2.1 k) (hs2.2.1 k) fun t ht => ?_
  have h1 : t < ranks l σ k ↔ k < {i : ℕ | t < ranks l σ i}.ncard := by
    have hrr := TothMixing.lt_rank_iff_lt_ncard hs1.2.1 hs1.2.2.summable ht k
    rwa [rank_eq_self_of_state hs1] at hrr
  have h2 := TothMixing.lt_rank_iff_lt_ncard hy hys.summable ht k
  rw [h1, h2, ncard_gt_eq_card_filter_circles l σ ht, hcard t ht]

/-! ### Orbit descriptions of `π * Equiv.swap x y` (merge and split) -/

private lemma orbit_eq_of_disjoint_swap {l : ℕ} (π : Equiv.Perm (X l)) {x y z : X l}
    (hzx : ¬ π.SameCycle z x) (hzy : ¬ π.SameCycle z y) :
    Cooling.orbit (π * Equiv.swap x y) z = Cooling.orbit π z := by
  have hpow : ∀ k : ℕ, ((π * Equiv.swap x y) ^ k) z = (π ^ k) z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
      have hne1 : (π ^ k) z ≠ x := fun h => hzx (h ▸ sameCycle_pow_right π k z)
      have hne2 : (π ^ k) z ≠ y := fun h => hzy (h ▸ sameCycle_pow_right π k z)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, pow_succ', Equiv.Perm.mul_apply]
  have hsc : ∀ w : X l, (π * Equiv.swap x y).SameCycle z w ↔ π.SameCycle z w := by
    intro w
    constructor
    · intro h
      obtain ⟨k, hk⟩ := sameCycle_nat_of_finite h
      rw [hpow k] at hk
      exact hk ▸ (sameCycle_pow_right π k z)
    · intro h
      obtain ⟨k, hk⟩ := sameCycle_nat_of_finite h
      rw [← hpow k] at hk
      exact hk ▸ (sameCycle_pow_right (π * Equiv.swap x y) k z)
  ext w
  rw [Cooling.mem_orbit, Cooling.mem_orbit]
  exact hsc w

private lemma orbit_merge {l : ℕ} (π : Equiv.Perm (X l)) {x y : X l}
    (hxy : ¬ π.SameCycle x y) :
    Cooling.orbit (π * Equiv.swap x y) x = Cooling.orbit π x ∪ Cooling.orbit π y := by
  let π' := π * Equiv.swap x y
  let a := Function.minimalPeriod π x
  let b := Function.minimalPeriod π y
  have ha : 0 < a := by dsimp only [a]; rw [← len_eq_minimalPeriod]; exact len_pos π x
  have hb : 0 < b := by dsimp only [b]; rw [← len_eq_minimalPeriod]; exact len_pos π y
  have hstep1 : ∀ m : ℕ, 1 ≤ m → m ≤ b → (π' ^ m) x = (π ^ m) y := by
    intro m hm1 hmb
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [π', Equiv.Perm.mul_apply]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkb : k < b := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih hk1 hkb.le]
        have hne_y : (π ^ k) y ≠ y := fun h => by
          have hdvd : b ∣ k := (minimalPeriod_dvd_iff π y k).mpr h
          exact Nat.not_dvd_of_pos_of_lt hk1 hkb hdvd
        have hne_x : (π ^ k) y ≠ x := fun h =>
          hxy (h ▸ (sameCycle_pow_right π k y).symm)
        simp only [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_x hne_y,
          pow_succ', Equiv.Perm.mul_apply]
  have hstep_b : (π' ^ b) x = y := by
    rw [hstep1 b hb le_rfl]
    exact Function.isPeriodicPt_minimalPeriod π y
  have hstep2 : ∀ m : ℕ, 1 ≤ m → m ≤ a → (π' ^ (b + m)) x = (π ^ m) x := by
    intro m hm1 hma
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [add_comm b 1, pow_add, pow_one, Equiv.Perm.mul_apply, hstep_b]
        simp [π', Equiv.Perm.mul_apply]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hka : k < a := by omega
        rw [← add_assoc, pow_succ', Equiv.Perm.mul_apply, ih hk1 hka.le]
        have hne_x : (π ^ k) x ≠ x := fun h => by
          have hdvd : a ∣ k := (minimalPeriod_dvd_iff π x k).mpr h
          exact Nat.not_dvd_of_pos_of_lt hk1 hka hdvd
        have hne_y : (π ^ k) x ≠ y := fun h =>
          hxy (h ▸ sameCycle_pow_right π k x)
        simp only [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_x hne_y,
          pow_succ', Equiv.Perm.mul_apply]
  ext z
  rw [Cooling.mem_orbit, Finset.mem_union, Cooling.mem_orbit, Cooling.mem_orbit]
  constructor
  · intro hz
    obtain ⟨k, rfl⟩ := sameCycle_nat_of_finite hz
    have hclosed : ∀ n : ℕ, π.SameCycle x ((π' ^ n) x) ∨ π.SameCycle y ((π' ^ n) x) := by
      intro n
      induction n with
      | zero => left; exact Equiv.Perm.SameCycle.refl π x
      | succ n ihn =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        dsimp only [π']
        rw [Equiv.Perm.mul_apply]
        by_cases h1 : (π' ^ n) x = x
        · rw [h1, Equiv.swap_apply_left]; right; exact sameCycle_pow_right π 1 y
        · by_cases h2 : (π' ^ n) x = y
          · rw [h2, Equiv.swap_apply_right]; left; exact sameCycle_pow_right π 1 x
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            rcases ihn with hx' | hy'
            · left; exact hx'.trans (sameCycle_pow_right π 1 _)
            · right; exact hy'.trans (sameCycle_pow_right π 1 _)
    exact hclosed k
  · rintro (hz | hz)
    · obtain ⟨k, rfl⟩ := sameCycle_nat_of_finite hz
      set r := k % a
      have hr : (π ^ k) x = (π ^ r) x := by
        have hdiv : k = a * (k / a) + r := (Nat.div_add_mod k a).symm
        rw [hdiv, pow_add, Equiv.Perm.mul_apply]
        have hfix : (π ^ (a * (k / a))) x = x := by
          have : a ∣ a * (k / a) := dvd_mul_right a _
          exact (minimalPeriod_dvd_iff π x _).mp this
        have hfix2 : (π ^ (a * (k / a))) ((π ^ r) x) = (π ^ r) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hfix]
        exact hfix2
      rw [hr]
      by_cases hr0 : r = 0
      · rw [hr0]; exact Equiv.Perm.SameCycle.refl π' x
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hra : r ≤ a := (Nat.mod_lt k ha).le
        rw [← hstep2 r hr1 hra]
        exact sameCycle_pow_right π' (b + r) x
    · obtain ⟨k, rfl⟩ := sameCycle_nat_of_finite hz
      set r := k % b
      have hr : (π ^ k) y = (π ^ r) y := by
        have hdiv : k = b * (k / b) + r := (Nat.div_add_mod k b).symm
        rw [hdiv, pow_add, Equiv.Perm.mul_apply]
        have hfix : (π ^ (b * (k / b))) y = y :=
          (minimalPeriod_dvd_iff π y _).mp (dvd_mul_right b _)
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hfix]
      rw [hr]
      by_cases hr0 : r = 0
      · rw [hr0, pow_zero, Equiv.Perm.one_apply]
        exact Eq.mp (congrArg (π'.SameCycle x) hstep_b) (sameCycle_pow_right π' b x)
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hrb : r ≤ b := (Nat.mod_lt k hb).le
        rw [← hstep1 r hr1 hrb]
        exact sameCycle_pow_right π' r x

lemma ranks_mul_swap_merge {l : ℕ} (π : Equiv.Perm (X l)) {x y : X l}
    (hxy : ¬ π.SameCycle x y) :
    let i := ((RankPerm.arrange π).symm ⟨Cooling.orbit π x, RankPerm.in_circles π x⟩).val
    let j := ((RankPerm.arrange π).symm ⟨Cooling.orbit π y, RankPerm.in_circles π y⟩).val
    ranks l (π * Equiv.swap x y) = RefreshPath.rank (RefreshPath.join (ranks l π) i j) := by
  intro i j
  let π' := π * Equiv.swap x y
  let Ox := Cooling.orbit π x
  let Oy := Cooling.orbit π y
  have hdisj : Disjoint Ox Oy := Finset.disjoint_left.mpr fun z hzx hzy =>
    hxy (((Cooling.mem_orbit π x z).mp hzx).trans ((Cooling.mem_orbit π y z).mp hzy).symm)
  have hOx_ne_Oy : Ox ≠ Oy := fun h => hxy ((orbit_eq_iff π x y).mp h)
  have hi_ne_j : i ≠ j := by
    intro hij
    have heq : (RankPerm.arrange π).symm ⟨Ox, RankPerm.in_circles π x⟩ =
        (RankPerm.arrange π).symm ⟨Oy, RankPerm.in_circles π y⟩ := Fin.ext hij
    have := (RankPerm.arrange π).symm.injective heq
    exact hOx_ne_Oy (congrArg Subtype.val this)
  have horb_merge : Cooling.orbit π' x = Ox ∪ Oy := orbit_merge π hxy
  have hcircles : RankPerm.circles π' = insert (Ox ∪ Oy) (((RankPerm.circles π).erase Ox).erase Oy) := by
    ext C
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hC
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC
      by_cases hzx : π.SameCycle z x
      · left
        have hzmem : z ∈ Cooling.orbit π' x := by
          rw [horb_merge, Finset.mem_union]; left; exact (Cooling.mem_orbit π x z).mpr hzx.symm
        exact ((orbit_eq_iff π' z x).mpr ((Cooling.mem_orbit π' x z).mp hzmem).symm).trans horb_merge
      · by_cases hzy : π.SameCycle z y
        · left
          have hzmem : z ∈ Cooling.orbit π' x := by
            rw [horb_merge, Finset.mem_union]; right; exact (Cooling.mem_orbit π y z).mpr hzy.symm
          exact ((orbit_eq_iff π' z x).mpr ((Cooling.mem_orbit π' x z).mp hzmem).symm).trans horb_merge
        · right
          rw [orbit_eq_of_disjoint_swap π hzx hzy]
          refine ⟨fun h => hzy ((orbit_eq_iff π z y).mp h),
            fun h => hzx ((orbit_eq_iff π z x).mp h), RankPerm.in_circles π z⟩
    · rintro (rfl | ⟨hney, hnex, hC⟩)
      · rw [← horb_merge]; exact RankPerm.in_circles π' x
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC
        have hzx : ¬ π.SameCycle z x := fun h => hnex ((orbit_eq_iff π z x).mpr h)
        have hzy : ¬ π.SameCycle z y := fun h => hney ((orbit_eq_iff π z y).mpr h)
        rw [← orbit_eq_of_disjoint_swap π hzx hzy]
        exact RankPerm.in_circles π' z
  have hnotmem : Ox ∪ Oy ∉ ((RankPerm.circles π).erase Ox).erase Oy := by
    intro hmem
    have hC := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hC
    have hx_in : x ∈ Cooling.orbit π z := by rw [hz]; exact Finset.mem_union_left _ (by rw [Cooling.mem_orbit])
    have heq_x : Cooling.orbit π z = Ox := (orbit_eq_iff π z x).mpr ((Cooling.mem_orbit π z x).mp hx_in)
    have hnex := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1
    exact hnex (hz.symm.trans heq_x)
  have hst := ranks_state l π
  refine ranks_eq_rank_of_ncard (RefreshPath.join_nn hst.2.1 i j)
    (RefreshPath.join_sum hst.2.2 hi_ne_j) fun t ht => ?_
  let N := (RankPerm.circles π).card
  have hi_lt : i < N := ((RankPerm.arrange π).symm ⟨Ox, RankPerm.in_circles π x⟩).isLt
  have hj_lt : j < N := ((RankPerm.arrange π).symm ⟨Oy, RankPerm.in_circles π y⟩).isLt
  have hri : ranks l π i = (Ox.card : ℝ) / V l := by
    rw [ranks_eq_enum, show i = ((RankPerm.arrange π).symm ⟨Ox, RankPerm.in_circles π x⟩).val from rfl,
      RankPerm.enum_eq, card_X l]; simp
  have hrj : ranks l π j = (Oy.card : ℝ) / V l := by
    rw [ranks_eq_enum, show j = ((RankPerm.arrange π).symm ⟨Oy, RankPerm.in_circles π y⟩).val from rfl,
      RankPerm.enum_eq, card_X l]; simp
  have hfin_set : {k : ℕ | t < RefreshPath.join (ranks l π) i j k} =
      (((Finset.range N).filter (fun k => t < RefreshPath.join (ranks l π) i j k) : Finset ℕ) : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hk
      refine ⟨?_, hk⟩
      by_contra hge
      have hne_i : k ≠ i := fun h => by subst h; omega
      have hne_j : k ≠ j := fun h => by subst h; omega
      have hz : RefreshPath.join (ranks l π) i j k = 0 := by
        simp only [RefreshPath.join, hne_i, hne_j, ↓reduceIte, ranks_eq_enum]
        exact RankPerm.enum_zero π (Nat.le_of_not_lt hge)
      linarith
    · exact fun h => h.2
  rw [hfin_set, Set.ncard_coe_finset, hcircles, Finset.filter_insert]
  have hcard_union : ((Ox ∪ Oy).card : ℝ) / V l = ranks l π i + ranks l π j := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div, hri, hrj]
  have hrest_eq : ((((RankPerm.circles π).erase Ox).erase Oy).filter
        (fun C : Finset (X l) => t < (C.card : ℝ) / V l)).card =
      (((Finset.range N).erase i).erase j |>.filter
        (fun k => t < RefreshPath.join (ranks l π) i j k)).card := by
    refine Finset.card_bij (fun C hC =>
        ((RankPerm.arrange π).symm ⟨C, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hC).1)⟩).val)
      ?_ ?_ ?_
    · intro C hC
      obtain ⟨hCe, htC⟩ := Finset.mem_filter.mp hC
      have hney := (Finset.mem_erase.mp hCe).1
      have hnex := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hCe)).1
      have hCmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCe)
      let idx := (RankPerm.arrange π).symm ⟨C, hCmem⟩
      have hni : idx.val ≠ i := fun h => hnex (congrArg Subtype.val ((RankPerm.arrange π).symm.injective (Fin.ext h)))
      have hnj : idx.val ≠ j := fun h => hney (congrArg Subtype.val ((RankPerm.arrange π).symm.injective (Fin.ext h)))
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      refine ⟨⟨hnj, hni, idx.isLt⟩, ?_⟩
      simp only [RefreshPath.join, hni, hnj, ↓reduceIte, ranks_eq_enum, RankPerm.enum_eq, card_X l,
        idx, Equiv.apply_symm_apply]
      exact htC
    · intro C₁ hC₁ C₂ hC₂ heq
      have h1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hC₁).1)
      have h2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hC₂).1)
      exact congrArg Subtype.val ((RankPerm.arrange π).symm.injective (Fin.ext heq))
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk
      obtain ⟨⟨hknj, hkni, hklt⟩, htk⟩ := hk
      let C := (RankPerm.arrange π ⟨k, hklt⟩).val
      have hCmem : C ∈ RankPerm.circles π := (RankPerm.arrange π ⟨k, hklt⟩).2
      have hCnx : C ≠ Ox := fun h => hkni (by
        have := congrArg (RankPerm.arrange π).symm (Subtype.ext h : (RankPerm.arrange π ⟨k, hklt⟩) = ⟨Ox, RankPerm.in_circles π x⟩)
        simpa [i] using congrArg Fin.val this)
      have hCny : C ≠ Oy := fun h => hknj (by
        have := congrArg (RankPerm.arrange π).symm (Subtype.ext h : (RankPerm.arrange π ⟨k, hklt⟩) = ⟨Oy, RankPerm.in_circles π y⟩)
        simpa [j] using congrArg Fin.val this)
      refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hCny, Finset.mem_erase.mpr ⟨hCnx, hCmem⟩⟩, ?_⟩, ?_⟩
      · simp only [RefreshPath.join, hkni, hknj, ↓reduceIte, ranks_eq_enum] at htk
        have heq := RankPerm.enum_eq (σ := π) ⟨k, hklt⟩
        rw [card_X l] at heq
        rwa [← heq]
      · have hsym : (RankPerm.arrange π).symm ⟨C, hCmem⟩ = ⟨k, hklt⟩ := by
          exact (RankPerm.arrange π).symm_apply_apply ⟨k, hklt⟩
        exact congrArg Fin.val hsym
  have hrhs_split : ((Finset.range N).filter (fun k => t < RefreshPath.join (ranks l π) i j k)) =
      (if t < ranks l π i + ranks l π j then
        insert i ((((Finset.range N).erase i).erase j).filter (fun k => t < RefreshPath.join (ranks l π) i j k))
      else
        ((((Finset.range N).erase i).erase j).filter (fun k => t < RefreshPath.join (ranks l π) i j k))) := by
    ext k
    by_cases hcond : t < ranks l π i + ranks l π j
    · simp only [hcond, ↓reduceIte, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      by_cases hki : k = i
      · subst hki; simp [RefreshPath.join, hi_lt, hcond]
      · by_cases hkj : k = j
        · subst hkj; simp [RefreshPath.join, Ne.symm hi_ne_j, not_lt.mpr ht.le]
        · simp [hki, hkj]
    · simp only [hcond, ↓reduceIte, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      by_cases hki : k = i
      · subst hki; simp [RefreshPath.join, hcond]
      · by_cases hkj : k = j
        · subst hkj; simp [RefreshPath.join, Ne.symm hi_ne_j, not_lt.mpr ht.le]
        · simp [hki, hkj]
  rw [hrhs_split, hcard_union]
  split_ifs with hcond
  · rw [Finset.card_insert_of_notMem (by simp [hnotmem]),
      Finset.card_insert_of_notMem (by simp), hrest_eq]
  · exact hrest_eq

private lemma orbit_split {l : ℕ} (π : Equiv.Perm (X l)) {x : X l} {d : ℕ}
    (hd1 : 1 ≤ d) (hdL : d < Function.minimalPeriod π x) :
    let y := (π ^ d) x
    let π' := π * Equiv.swap x y
    let L := Function.minimalPeriod π x
    Cooling.orbit π' y = (Finset.Ico 1 (d + 1)).image (fun m => (π ^ m) x) ∧
    Cooling.orbit π' x = (Finset.Ico (d + 1) (L + 1)).image (fun m => (π ^ m) x) ∧
    (Cooling.orbit π' y).card = d ∧
    (Cooling.orbit π' x).card = L - d ∧
    Disjoint (Cooling.orbit π' y) (Cooling.orbit π' x) ∧
    Cooling.orbit π' y ∪ Cooling.orbit π' x = Cooling.orbit π x := by
  intro y π' L
  have hxy_ne : x ≠ y := fun h =>
    Nat.not_dvd_of_pos_of_lt hd1 hdL ((minimalPeriod_dvd_iff π x d).mpr h.symm)
  have hpow_inj : ∀ m₁ m₂ : ℕ, m₁ < L → m₂ < L → (π ^ m₁) x = (π ^ m₂) x → m₁ = m₂ := by
    intro m₁ m₂ h1 h2 heq
    wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
    · exact (this m₂ m₁ h2 h1 heq.symm (le_of_not_ge hle)).symm
    have hdiff : (π ^ (m₂ - m₁)) x = x := by
      have hsub : m₁ + (m₂ - m₁) = m₂ := by omega
      rw [← hsub, pow_add, Equiv.Perm.mul_apply] at heq
      exact (π ^ m₁).injective heq.symm
    have hdvd : L ∣ (m₂ - m₁) := (minimalPeriod_dvd_iff π x _).mpr hdiff
    by_contra hne
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  have hpow_L : (π ^ L) x = x := Function.isPeriodicPt_minimalPeriod π x
  have hstep_y : ∀ m : ℕ, 1 ≤ m → m ≤ d → (π' ^ m) y = (π ^ m) x := by
    intro m hm1 hmd
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [π', Equiv.Perm.mul_apply]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkd : k < d := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih hk1 hkd.le]
        have hnx : (π ^ k) x ≠ x := fun h => by
          have := hpow_inj k 0 (hkd.trans hdL) (by omega) (by simpa using h); omega
        have hny : (π ^ k) x ≠ y := fun h => by
          have := hpow_inj k d (hkd.trans hdL) hdL h; omega
        simp only [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnx hny,
          pow_succ', Equiv.Perm.mul_apply]
  have hstep_x : ∀ m : ℕ, 1 ≤ m → m ≤ L - d → (π' ^ m) x = (π ^ (d + m)) x := by
    intro m hm1 hmLd
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [π', Equiv.Perm.mul_apply, y, add_comm d 1, pow_add]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkLd : k < L - d := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih hk1 hkLd.le]
        have hnx : (π ^ (d + k)) x ≠ x := fun h => by
          have := hpow_inj (d + k) 0 (by omega) (by omega) (by simpa using h); omega
        have hny : (π ^ (d + k)) x ≠ y := fun h => by
          have := hpow_inj (d + k) d (by omega) hdL h; omega
        simp only [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnx hny,
          ← add_assoc, pow_succ', Equiv.Perm.mul_apply]
  have hper_y : (π' ^ d) y = y := hstep_y d hd1 le_rfl
  have hper_x : (π' ^ (L - d)) x = x := by
    rw [hstep_x (L - d) (by omega) le_rfl, show d + (L - d) = L by omega, hpow_L]
  have horb_y : Cooling.orbit π' y = (Finset.Ico 1 (d + 1)).image (fun m => (π ^ m) x) := by
    ext z
    rw [Cooling.mem_orbit, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨k, rfl⟩ := sameCycle_nat_of_finite hz
      set r := k % d
      have hr : (π' ^ k) y = (π' ^ r) y := by
        have hdiv : k = d * (k / d) + r := (Nat.div_add_mod k d).symm
        rw [hdiv, pow_add, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm,
          pow_add, Equiv.Perm.mul_apply, pow_mul]
        have : ∀ q : ℕ, ((π' ^ d) ^ q) y = y := fun q => by
          induction q with | zero => rfl | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hper_y]
        rw [this]
      rw [hr]
      by_cases hr0 : r = 0
      · rw [hr0, pow_zero, Equiv.Perm.one_apply]
        exact ⟨d, Finset.mem_Ico.mpr ⟨hd1, by omega⟩, rfl⟩
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hrd : r < d := Nat.mod_lt k (by omega)
        exact ⟨r, Finset.mem_Ico.mpr ⟨hr1, by omega⟩, (hstep_y r hr1 hrd.le).symm⟩
    · rintro ⟨m, hm, rfl⟩
      rw [Finset.mem_Ico] at hm
      rw [← hstep_y m hm.1 (by omega)]
      exact sameCycle_pow_right π' m y
  have horb_x : Cooling.orbit π' x = (Finset.Ico (d + 1) (L + 1)).image (fun m => (π ^ m) x) := by
    ext z
    rw [Cooling.mem_orbit, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨k, rfl⟩ := sameCycle_nat_of_finite hz
      set r := k % (L - d)
      have hr : (π' ^ k) x = (π' ^ r) x := by
        have hdiv : k = (L - d) * (k / (L - d)) + r := (Nat.div_add_mod k (L - d)).symm
        rw [hdiv, pow_add, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm,
          pow_add, Equiv.Perm.mul_apply, pow_mul]
        have : ∀ q : ℕ, ((π' ^ (L - d)) ^ q) x = x := fun q => by
          induction q with | zero => rfl | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hper_x]
        rw [this]
      rw [hr]
      by_cases hr0 : r = 0
      · rw [hr0, pow_zero, Equiv.Perm.one_apply]
        exact ⟨L, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hpow_L⟩
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hrLd : r < L - d := Nat.mod_lt k (by omega)
        exact ⟨d + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (hstep_x r hr1 hrLd.le).symm⟩
    · rintro ⟨m, hm, rfl⟩
      rw [Finset.mem_Ico] at hm
      have hmr : d + (m - d) = m := by omega
      rw [← hmr, ← hstep_x (m - d) (by omega) (by omega)]
      exact sameCycle_pow_right π' (m - d) x
  have hinj_Ico : Set.InjOn (fun m : ℕ => (π ^ m) x) (Finset.Ico 1 (L + 1) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
    have hred (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ L) : (π ^ m) x = (π ^ (m % L)) x := by
      by_cases hlt : m < L
      · rw [Nat.mod_eq_of_lt hlt]
      · have he : m = L := by omega
        subst he; rw [Nat.mod_self, pow_zero, Equiv.Perm.one_apply, hpow_L]
    dsimp only at heq
    rw [hred m₁ hm₁.1 (by omega), hred m₂ hm₂.1 (by omega)] at heq
    have hmod := hpow_inj (m₁ % L) (m₂ % L) (Nat.mod_lt m₁ (by omega)) (Nat.mod_lt m₂ (by omega)) heq
    by_cases h1 : m₁ < L <;> by_cases h2 : m₂ < L
    · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    · have : m₂ = L := by omega
      subst this; rw [Nat.mod_eq_of_lt h1, Nat.mod_self] at hmod; omega
    · have : m₁ = L := by omega
      subst this; rw [Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
    · omega
  have hcard_y : (Cooling.orbit π' y).card = d := by
    rw [horb_y, Finset.card_image_of_injOn (hinj_Ico.mono fun m hm => by
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm ⊢; omega)]
    simp
  have hcard_x : (Cooling.orbit π' x).card = L - d := by
    rw [horb_x, Finset.card_image_of_injOn (hinj_Ico.mono fun m hm => by
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm ⊢; omega)]
    simp
  have hdisj : Disjoint (Cooling.orbit π' y) (Cooling.orbit π' x) := by
    rw [horb_y, horb_x, Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_Ico] at hm₁ hm₂
    have := hinj_Ico (by simp; omega) (by simp; omega) heq.symm
    omega
  have hunion : Cooling.orbit π' y ∪ Cooling.orbit π' x = Cooling.orbit π x := by
    rw [horb_y, horb_x, ← Finset.image_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    ext z
    rw [Finset.mem_image, Cooling.mem_orbit]
    constructor
    · rintro ⟨m, _, rfl⟩; exact sameCycle_pow_right π m x
    · intro hz
      obtain ⟨k, rfl⟩ := sameCycle_nat_of_finite hz
      set r := k % L
      have hr : (π ^ k) x = (π ^ r) x := by
        have hdiv : k = L * (k / L) + r := (Nat.div_add_mod k L).symm
        rw [hdiv, pow_add, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm,
          pow_add, Equiv.Perm.mul_apply]
        congr 1
        exact (minimalPeriod_dvd_iff π x _).mp (dvd_mul_right L _)
      rw [hr]
      by_cases hr0 : r = 0
      · exact ⟨L, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rw [hr0, pow_zero, Equiv.Perm.one_apply, hpow_L]⟩
      · exact ⟨r, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hr0, by have := Nat.mod_lt k (by omega : 0 < L); omega⟩, rfl⟩
  exact ⟨horb_y, horb_x, hcard_y, hcard_x, hdisj, hunion⟩

lemma ranks_mul_swap_split {l : ℕ} (π : Equiv.Perm (X l)) {x : X l} {d : ℕ}
    (hd1 : 1 ≤ d) (hdL : d < Function.minimalPeriod π x) :
    let i := ((RankPerm.arrange π).symm ⟨Cooling.orbit π x, RankPerm.in_circles π x⟩).val
    let L := Function.minimalPeriod π x
    ranks l (π * Equiv.swap x ((π ^ d) x)) =
      RefreshPath.rank (RefreshPath.cut (ranks l π) i ((d : ℝ) / L)) := by
  intro i L
  let y := (π ^ d) x
  let π' := π * Equiv.swap x y
  let Ox := Cooling.orbit π x
  obtain ⟨_, _, hcy, hcx, hdisj, hunion⟩ := orbit_split π hd1 hdL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hOx_card : Ox.card = L := Cooling.orbit_card π x
  have hOy_ne_Ox' : Cooling.orbit π' y ≠ Cooling.orbit π' x := by
    intro h
    have hy_in : y ∈ Cooling.orbit π' y := by rw [Cooling.mem_orbit]
    exact Finset.disjoint_left.mp hdisj hy_in (h ▸ hy_in)
  have hcircles : RankPerm.circles π' =
      insert (Cooling.orbit π' y) (insert (Cooling.orbit π' x) ((RankPerm.circles π).erase Ox)) := by
    ext C
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hC
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC
      by_cases hzx : π.SameCycle z x
      · have hz_in : z ∈ Cooling.orbit π' y ∪ Cooling.orbit π' x := by
          rw [hunion, Cooling.mem_orbit]; exact hzx.symm
        rcases Finset.mem_union.mp hz_in with h1 | h2
        · left; exact (orbit_eq_iff π' z y).mpr ((Cooling.mem_orbit π' y z).mp h1).symm
        · right; left; exact (orbit_eq_iff π' z x).mpr ((Cooling.mem_orbit π' x z).mp h2).symm
      · have hzy : ¬ π.SameCycle z y := fun h =>
          hzx (h.trans (sameCycle_pow_right π d x).symm)
        right; right
        rw [orbit_eq_of_disjoint_swap π hzx hzy]
        exact ⟨fun h => hzx ((orbit_eq_iff π z x).mp h), RankPerm.in_circles π z⟩
    · rintro (rfl | rfl | ⟨hnex, hC⟩)
      · exact RankPerm.in_circles π' y
      · exact RankPerm.in_circles π' x
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC
        have hzx : ¬ π.SameCycle z x := fun h => hnex ((orbit_eq_iff π z x).mpr h)
        have hzy : ¬ π.SameCycle z y := fun h =>
          hzx (h.trans (sameCycle_pow_right π d x).symm)
        rw [← orbit_eq_of_disjoint_swap π hzx hzy]
        exact RankPerm.in_circles π' z
  have hnotmem_x : Cooling.orbit π' x ∉ (RankPerm.circles π).erase Ox := by
    intro hmem
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hmem)
    have hx_in : x ∈ Cooling.orbit π z := by rw [hz, Cooling.mem_orbit]
    exact (Finset.mem_erase.mp hmem).1 (hz.symm.trans ((orbit_eq_iff π z x).mpr ((Cooling.mem_orbit π z x).mp hx_in)))
  have hnotmem_y : Cooling.orbit π' y ∉ insert (Cooling.orbit π' x) ((RankPerm.circles π).erase Ox) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨hOy_ne_Ox', fun hmem => ?_⟩
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hmem)
    have hy_in : y ∈ Cooling.orbit π z := by rw [hz, Cooling.mem_orbit]
    have hzx : π.SameCycle z x := ((Cooling.mem_orbit π z y).mp hy_in).trans
      (sameCycle_pow_right π d x).symm
    exact (Finset.mem_erase.mp hmem).1 (hz.symm.trans ((orbit_eq_iff π z x).mpr hzx))
  have hst := ranks_state l π
  have ht01 : (d : ℝ) / L ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hLpos).mpr (by exact_mod_cast hdL.le)⟩
  refine ranks_eq_rank_of_ncard (RefreshPath.cut_nn hst.2.1 i ht01)
    (RefreshPath.cut_sum hst.2.2 i ((d : ℝ) / L)) fun t ht => ?_
  let N := (RankPerm.circles π).card
  have hi_lt : i < N := ((RankPerm.arrange π).symm ⟨Ox, RankPerm.in_circles π x⟩).isLt
  have hri : ranks l π i = (L : ℝ) / V l := by
    rw [ranks_eq_enum, show i = ((RankPerm.arrange π).symm ⟨Ox, RankPerm.in_circles π x⟩).val from rfl,
      RankPerm.enum_eq, card_X l]; simp [Ox, hOx_card]
  have hcut0 : RefreshPath.cut (ranks l π) i ((d : ℝ) / L) 0 = ((Cooling.orbit π' y).card : ℝ) / V l := by
    simp only [RefreshPath.cut, ↓reduceIte, hri]
    have hcy' : (Cooling.orbit π' y).card = d := hcy
    rw [hcy']; field_simp [hLpos.ne']
  have hcuti : RefreshPath.cut (ranks l π) i ((d : ℝ) / L) (i + 1) = ((Cooling.orbit π' x).card : ℝ) / V l := by
    simp only [RefreshPath.cut, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hri]
    have hcx' : (Cooling.orbit π' x).card = L - d := hcx
    rw [hcx', Nat.cast_sub hdL.le]; field_simp [hLpos.ne']; rfl
  have hfin_set : {k : ℕ | t < RefreshPath.cut (ranks l π) i ((d : ℝ) / L) k} =
      (((Finset.range (N + 1)).filter
        (fun k => t < RefreshPath.cut (ranks l π) i ((d : ℝ) / L) k) : Finset ℕ) : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hk
      refine ⟨?_, hk⟩
      by_contra hge
      have hk0 : k ≠ 0 := by omega
      have hki : k - 1 ≠ i := by omega
      have hz : RefreshPath.cut (ranks l π) i ((d : ℝ) / L) k = 0 := by
        simp only [RefreshPath.cut, hk0, hki, ↓reduceIte, ranks_eq_enum]
        exact RankPerm.enum_zero π (by omega)
      linarith
    · exact fun h => h.2
  rw [hfin_set, Set.ncard_coe_finset, hcircles, Finset.filter_insert, Finset.filter_insert]
  have hrest_eq : (((RankPerm.circles π).erase Ox).filter
        (fun C : Finset (X l) => t < (C.card : ℝ) / V l)).card =
      ((((Finset.range (N + 1)).erase 0).erase (i + 1)).filter
        (fun k => t < RefreshPath.cut (ranks l π) i ((d : ℝ) / L) k)).card := by
    refine Finset.card_bij (fun C hC =>
        ((RankPerm.arrange π).symm ⟨C, Finset.mem_of_mem_erase (Finset.mem_filter.mp hC).1⟩).val + 1)
      ?_ ?_ ?_
    · intro C hC
      obtain ⟨hCe, htC⟩ := Finset.mem_filter.mp hC
      have hnex := (Finset.mem_erase.mp hCe).1
      have hCmem := Finset.mem_of_mem_erase hCe
      let idx := (RankPerm.arrange π).symm ⟨C, hCmem⟩
      have hni : idx.val ≠ i := fun h => hnex (congrArg Subtype.val ((RankPerm.arrange π).symm.injective (Fin.ext h)))
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      simp only [RefreshPath.cut, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hni,
        ranks_eq_enum, RankPerm.enum_eq, card_X l, idx, Equiv.apply_symm_apply]
      exact htC
    · intro C₁ hC₁ C₂ hC₂ heq
      have hval : ((RankPerm.arrange π).symm ⟨C₁, Finset.mem_of_mem_erase (Finset.mem_filter.mp hC₁).1⟩).val =
          ((RankPerm.arrange π).symm ⟨C₂, Finset.mem_of_mem_erase (Finset.mem_filter.mp hC₂).1⟩).val := by omega
      exact congrArg Subtype.val ((RankPerm.arrange π).symm.injective (Fin.ext hval))
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk
      obtain ⟨⟨hkni1, hkn0, hklt⟩, htk⟩ := hk
      have hk1_lt : k - 1 < N := by omega
      have hk1_ni : k - 1 ≠ i := by omega
      let C := (RankPerm.arrange π ⟨k - 1, hk1_lt⟩).val
      have hCmem : C ∈ RankPerm.circles π := (RankPerm.arrange π ⟨k - 1, hk1_lt⟩).2
      have hCnx : C ≠ Ox := fun h => hk1_ni (by
        have := congrArg (RankPerm.arrange π).symm (Subtype.ext h : (RankPerm.arrange π ⟨k - 1, hk1_lt⟩) = ⟨Ox, RankPerm.in_circles π x⟩)
        simpa [i] using congrArg Fin.val this)
      refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hCnx, hCmem⟩, ?_⟩, ?_⟩
      · simp only [RefreshPath.cut, hkn0, hk1_ni, ↓reduceIte, ranks_eq_enum] at htk
        have heq := RankPerm.enum_eq (σ := π) ⟨k - 1, hk1_lt⟩
        rw [card_X l] at heq
        rwa [← heq]
      · have hsym : (RankPerm.arrange π).symm ⟨C, hCmem⟩ = ⟨k - 1, hk1_lt⟩ :=
          (RankPerm.arrange π).symm_apply_apply ⟨k - 1, hk1_lt⟩
        rw [hsym]; dsimp; omega
  let baseR := (((Finset.range (N + 1)).erase 0).erase (i + 1)).filter
    (fun k => t < RefreshPath.cut (ranks l π) i ((d : ℝ) / L) k)
  let baseL := ((RankPerm.circles π).erase Ox).filter (fun C : Finset (X l) => t < (C.card : ℝ) / V l)
  have hRHS_eq : ((Finset.range (N + 1)).filter
        (fun k => t < RefreshPath.cut (ranks l π) i ((d : ℝ) / L) k)).card =
      (if t < ((Cooling.orbit π' y).card : ℝ) / V l then 1 else 0) +
      (if t < ((Cooling.orbit π' x).card : ℝ) / V l then 1 else 0) + baseR.card := by
    have hsplit : (Finset.range (N + 1)).filter
          (fun k => t < RefreshPath.cut (ranks l π) i ((d : ℝ) / L) k) =
        (if t < ((Cooling.orbit π' y).card : ℝ) / V l then
          insert 0 (if t < ((Cooling.orbit π' x).card : ℝ) / V l then insert (i + 1) baseR else baseR)
        else
          (if t < ((Cooling.orbit π' x).card : ℝ) / V l then insert (i + 1) baseR else baseR)) := by
      ext k
      by_cases h0 : k = 0
      · subst h0
        by_cases hy' : t < ((Cooling.orbit π' y).card : ℝ) / V l <;>
          by_cases hx' : t < ((Cooling.orbit π' x).card : ℝ) / V l <;>
          simp [hcut0, hy', hx', baseR]
      · by_cases hi1 : k = i + 1
        · subst hi1
          by_cases hy' : t < ((Cooling.orbit π' y).card : ℝ) / V l <;>
            by_cases hx' : t < ((Cooling.orbit π' x).card : ℝ) / V l <;>
            simp [hcuti, hy', hx', hi_lt, baseR]
        · by_cases hy' : t < ((Cooling.orbit π' y).card : ℝ) / V l <;>
            by_cases hx' : t < ((Cooling.orbit π' x).card : ℝ) / V l <;>
            simp [h0, hi1, hy', hx', baseR]
    rw [hsplit]
    split_ifs with hy hx
    · rw [Finset.card_insert_of_notMem (by simp [baseR]),
        Finset.card_insert_of_notMem (by simp [baseR])]; omega
    · rw [Finset.card_insert_of_notMem (by simp [baseR])]; omega
    · rw [Finset.card_insert_of_notMem (by simp [baseR])]; omega
    · omega
  have hnm_x : Cooling.orbit π' x ∉ ((RankPerm.circles π).erase Ox).filter
      (fun C : Finset (X l) => t < (C.card : ℝ) / V l) :=
    fun h => hnotmem_x (Finset.mem_filter.mp h).1
  have hnm_y1 : Cooling.orbit π' y ∉ insert (Cooling.orbit π' x)
      (((RankPerm.circles π).erase Ox).filter (fun C : Finset (X l) => t < (C.card : ℝ) / V l)) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hOy_ne_Ox', fun h => hnotmem_y (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)⟩
  have hnm_y2 : Cooling.orbit π' y ∉ ((RankPerm.circles π).erase Ox).filter
      (fun C : Finset (X l) => t < (C.card : ℝ) / V l) :=
    fun h => hnotmem_y (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
  rw [hRHS_eq, ← hrest_eq]
  split_ifs with hy hx
  · rw [Finset.card_insert_of_notMem hnm_y1, Finset.card_insert_of_notMem hnm_x]; omega
  · rw [Finset.card_insert_of_notMem hnm_y2]; omega
  · rw [Finset.card_insert_of_notMem hnm_x]; omega
  · omega

/-! ### Finite uniform-root operator `finOp` and deterministic O(1 / V l) comparison -/

def fPlus (l : ℕ) (α : ℝ) (h : Y → ℝ) (π π' : Equiv.Perm (X l)) : ℝ :=
  (if cycCount π < cycCount π' then (2 : ℝ) ^ α else (2 : ℝ) ^ (-α)) * h (ranks l π')

def fMinus (l : ℕ) (α : ℝ) (h : Y → ℝ) (π π' : Equiv.Perm (X l)) : ℝ :=
  (if cycCount π < cycCount π' then (2 : ℝ) ^ (1 - α) else (2 : ℝ) ^ (α - 1)) * h (ranks l π')

def finOp (l : ℕ) (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ) (π : Equiv.Perm (X l)) : ℝ :=
  (1 / (V l : ℝ) ^ 2) * ∑ r : Fin 2 → X l, f π (π * Equiv.swap (r 0) (r 1))

lemma fPlus_conj (l : ℕ) (α : ℝ) (h : Y → ℝ) (γ π π' : Equiv.Perm (X l)) :
    fPlus l α h (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = fPlus l α h π π' := by
  unfold fPlus
  rw [cycCount_conj, cycCount_conj, ranks_conj]

lemma fMinus_conj (l : ℕ) (α : ℝ) (h : Y → ℝ) (γ π π' : Equiv.Perm (X l)) :
    fMinus l α h (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = fMinus l α h π π' := by
  unfold fMinus
  rw [cycCount_conj, cycCount_conj, ranks_conj]

private lemma swap_conj_eq' {l : ℕ} (γ : Equiv.Perm (X l)) (a b : X l) :
    γ * Equiv.swap a b * γ⁻¹ = Equiv.swap (γ a) (γ b) := by
  refine Equiv.ext fun z => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
  by_cases h1 : γ.symm z = a
  · have hz : z = γ a := by rw [← h1, Equiv.apply_symm_apply]
    simp [hz]
  · by_cases h2 : γ.symm z = b
    · have hz : z = γ b := by rw [← h2, Equiv.apply_symm_apply]
      have hne : γ b ≠ γ a := fun h => h1 (h2.trans (γ.injective h))
      have hba : b ≠ a := fun h => h1 (h2.trans h)
      simp [hz, hne, hba]
    · have hne1 : z ≠ γ a := fun h => h1 (by rw [h, Equiv.symm_apply_apply])
      have hne2 : z ≠ γ b := fun h => h2 (by rw [h, Equiv.symm_apply_apply])
      simp [h1, h2, hne1, hne2]

lemma finOp_conj (l : ℕ) (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ)
    (hconj : ∀ γ π π', f (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = f π π')
    (γ π : Equiv.Perm (X l)) :
    finOp l f (γ * π * γ⁻¹) = finOp l f π := by
  unfold finOp
  congr 1
  let eqv : (Fin 2 → X l) ≃ (Fin 2 → X l) := Equiv.arrowCongr (Equiv.refl (Fin 2)) γ
  refine (Fintype.sum_equiv eqv _ _ fun r => ?_).symm
  have h1 : γ * π * γ⁻¹ * Equiv.swap (eqv r 0) (eqv r 1) =
      γ * (π * Equiv.swap (r 0) (r 1)) * γ⁻¹ := by
    have hs : Equiv.swap (γ (r 0)) (γ (r 1)) = γ * Equiv.swap (r 0) (r 1) * γ⁻¹ :=
      (swap_conj_eq' γ (r 0) (r 1)).symm
    change γ * π * γ⁻¹ * Equiv.swap (γ (r 0)) (γ (r 1)) = _
    rw [hs]; group
  rw [h1, hconj]

lemma finOp_bound (l : ℕ) {f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ} {M : ℝ}
    (_hM : 0 ≤ M) (hf : ∀ π π', |f π π'| ≤ M) (π : Equiv.Perm (X l)) :
    |finOp l f π| ≤ M := by
  unfold finOp
  have hV : (0 : ℝ) < V l := by exact_mod_cast V_pos l
  rw [abs_mul, abs_of_pos (by positivity)]
  have hcard : (Fintype.card (Fin 2 → X l) : ℝ) = (V l : ℝ) ^ 2 := by
    rw [Fintype.card_fun, card_X l, Fintype.card_fin]; norm_cast
  have hsum : |∑ r : Fin 2 → X l, f π (π * Equiv.swap (r 0) (r 1))| ≤ (V l : ℝ) ^ 2 * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => M) fun _ _ => hf _ _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  calc 1 / (V l : ℝ) ^ 2 * |∑ r : Fin 2 → X l, _|
      ≤ 1 / (V l : ℝ) ^ 2 * ((V l : ℝ) ^ 2 * M) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M := by field_simp [hV.ne']

lemma finOp_one (l : ℕ) (π : Equiv.Perm (X l)) : finOp l (fun _ _ => 1) π = 1 := by
  unfold finOp
  have hV : (0 : ℝ) < V l := by exact_mod_cast V_pos l
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, card_X l,
    Fintype.card_fin]
  push_cast
  field_simp [hV.ne']

set_option maxHeartbeats 600000 in
private lemma finOp_split_merge_close (l : ℕ) (aS aM : ℝ) (haS : 0 ≤ aS) (haM : 0 ≤ aM)
    {h : Y → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w)
    (π : Equiv.Perm (X l)) :
    let f := fun (σ σ' : Equiv.Perm (X l)) =>
      (if cycCount σ < cycCount σ' then aS else aM) * h (ranks l σ')
    |finOp l f π - (aS * K_split h (ranks l π) + aM * K_merge h (ranks l π))| ≤
      (aS * (C + 2 * L) + aM * C) / (V l : ℝ) := by
  intro f
  have hV : (0 : ℝ) < V l := by exact_mod_cast V_pos l
  have hst := ranks_state l π
  let N := (RankPerm.circles π).card
  let C_of (i : Fin N) : Finset (X l) := (RankPerm.arrange π i).val
  let idx (x : X l) : Fin N := (RankPerm.arrange π).symm ⟨Cooling.orbit π x, RankPerm.in_circles π x⟩
  have hidx_mem (x : X l) : x ∈ C_of (idx x) := by
    simp only [C_of, idx, Equiv.apply_symm_apply, Cooling.mem_orbit]
    exact Equiv.Perm.SameCycle.refl π x
  have hidx_eq (x y : X l) : idx x = idx y ↔ π.SameCycle x y := by
    constructor
    · intro h
      have := congrArg Subtype.val ((RankPerm.arrange π).symm.injective h)
      exact (orbit_eq_iff π x y).mp this
    · intro h
      exact congrArg (RankPerm.arrange π).symm (Subtype.ext ((orbit_eq_iff π x y).mpr h))
  have hcard_C (i : Fin N) : (C_of i).card / (V l : ℝ) = ranks l π i.val := by
    rw [ranks_eq_enum, RankPerm.enum_eq, card_X l]
  have hpart : ∀ g : X l → X l → ℝ,
      (∑ r : Fin 2 → X l, g (r 0) (r 1)) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ x ∈ C_of i, ∑ y ∈ C_of j, g x y := by
    intro g
    let e2 : (Fin 2 → X l) ≃ X l × X l :=
      { toFun := fun r => (r 0, r 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun r => by funext k; fin_cases k <;> rfl
        right_inv := fun p => rfl }
    trans (∑ p : X l × X l, g p.1 p.2)
    · exact Fintype.sum_equiv e2 _ (fun p => g p.1 p.2) (fun _ => rfl)
    rw [Fintype.sum_prod_type]
    have h1D : ∀ q : X l → ℝ, (∑ x : X l, q x) = ∑ i : Fin N, ∑ x ∈ C_of i, q x := by
      intro q
      rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi; rw [← hi]; exact hidx_mem x
      · intro hx
        have heq : Cooling.orbit π x = C_of i := by
          obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (RankPerm.arrange π i).2
          have hzx : π.SameCycle z x := (Cooling.mem_orbit π z x).mp (hz.symm ▸ hx)
          exact ((orbit_eq_iff π z x).mpr hzx).symm.trans hz
        exact (RankPerm.arrange π).symm_apply_eq.mpr (Subtype.ext heq)
    rw [h1D]
    refine Finset.sum_congr rfl fun i _ => ?_
    trans (∑ x ∈ C_of i, ∑ j : Fin N, ∑ y ∈ C_of j, g x y)
    · exact Finset.sum_congr rfl fun x _ => h1D (g x)
    · exact Finset.sum_comm
  have hfin_split : finOp l f π =
      (1 / (V l : ℝ) ^ 2) * (∑ i : Fin N, ∑ x ∈ C_of i, ∑ y ∈ C_of i, f π (π * Equiv.swap x y)) +
      (1 / (V l : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else
        ∑ x ∈ C_of i, ∑ y ∈ C_of j, f π (π * Equiv.swap x y)) := by
    unfold finOp
    rw [hpart (fun x y => f π (π * Equiv.swap x y)), ← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    have hfilt : Finset.univ.filter (fun j : Fin N => ¬ i = j) = Finset.univ.erase i := by
      ext j; simp [ne_comm]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
  have hmerge_exact :
      (1 / (V l : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else
        ∑ x ∈ C_of i, ∑ y ∈ C_of j, f π (π * Equiv.swap x y)) =
      aM * K_merge h (ranks l π) := by
    have hKM_fin : K_merge h (ranks l π) =
        ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else
          ranks l π i.val * ranks l π j.val * h (RefreshPath.rank (RefreshPath.join (ranks l π) i.val j.val)) := by
      unfold K_merge
      have houter : (∑' i : ℕ, ∑' j : ℕ, if i = j then 0 else
          ranks l π i * ranks l π j * h (RefreshPath.rank (RefreshPath.join (ranks l π) i j))) =
          ∑ i ∈ Finset.range N, ∑' j : ℕ, if i = j then 0 else
            ranks l π i * ranks l π j * h (RefreshPath.rank (RefreshPath.join (ranks l π) i j)) := by
        refine tsum_eq_sum fun i hi => ?_
        have hge : N ≤ i := Nat.le_of_not_lt (by simpa using hi)
        have hz : ranks l π i = 0 := by rw [ranks_eq_enum]; exact RankPerm.enum_zero π hge
        simp [hz]
      rw [houter, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : (∑' j : ℕ, if i.val = j then 0 else
          ranks l π i.val * ranks l π j * h (RefreshPath.rank (RefreshPath.join (ranks l π) i.val j))) =
          ∑ j ∈ Finset.range N, if i.val = j then 0 else
            ranks l π i.val * ranks l π j * h (RefreshPath.rank (RefreshPath.join (ranks l π) i.val j)) := by
        refine tsum_eq_sum fun j hj => ?_
        have hge : N ≤ j := Nat.le_of_not_lt (by simpa using hj)
        have hz : ranks l π j = 0 := by rw [ranks_eq_enum]; exact RankPerm.enum_zero π hge
        simp [hz]
      rw [hinner, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by
        by_cases hij : i = j
        · subst hij; simp
        · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [hij, hval]
    rw [hKM_fin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hterm : ∀ x ∈ C_of i, ∀ y ∈ C_of j,
          f π (π * Equiv.swap x y) = aM * h (RefreshPath.rank (RefreshPath.join (ranks l π) i.val j.val)) := by
        intro x hx y hy
        have hix : idx x = i := by
          obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (RankPerm.arrange π i).2
          have hzx : π.SameCycle z x := (Cooling.mem_orbit π z x).mp (hz.symm ▸ hx)
          exact (RankPerm.arrange π).symm_apply_eq.mpr (Subtype.ext (((orbit_eq_iff π z x).mpr hzx).symm.trans hz))
        have hjy : idx y = j := by
          obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (RankPerm.arrange π j).2
          have hzy : π.SameCycle z y := (Cooling.mem_orbit π z y).mp (hz.symm ▸ hy)
          exact (RankPerm.arrange π).symm_apply_eq.mpr (Subtype.ext (((orbit_eq_iff π z y).mpr hzy).symm.trans hz))
        have hnsc : ¬ π.SameCycle x y := fun h => hij (hix.symm.trans (((hidx_eq x y).mpr h).trans hjy))
        have hne_xy : x ≠ y := fun h => hnsc (h ▸ Equiv.Perm.SameCycle.refl π x)
        have hlt : ¬ cycCount π < cycCount (π * Equiv.swap x y) := by
          have hcs := (cycCount_mul_swap π hne_xy).2 hnsc
          omega
        have hrm := ranks_mul_swap_merge π hnsc
        have hi_eq : ((RankPerm.arrange π).symm ⟨Cooling.orbit π x, RankPerm.in_circles π x⟩).val = i.val :=
          congrArg Fin.val hix
        have hj_eq : ((RankPerm.arrange π).symm ⟨Cooling.orbit π y, RankPerm.in_circles π y⟩).val = j.val :=
          congrArg Fin.val hjy
        dsimp only [f]
        rw [ite_eq_right hlt, hrm, hi_eq, hj_eq]
      have hsum_xy : (∑ x ∈ C_of i, ∑ y ∈ C_of j, f π (π * Equiv.swap x y)) =
          ((C_of i).card : ℝ) * ((C_of j).card : ℝ) *
            (aM * h (RefreshPath.rank (RefreshPath.join (ranks l π) i.val j.val))) := by
        trans (∑ _x ∈ C_of i, ∑ _y ∈ C_of j,
          aM * h (RefreshPath.rank (RefreshPath.join (ranks l π) i.val j.val)))
        · exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
        · simp only [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum_xy, ← hcard_C i, ← hcard_C j]
      ring
  have hKS_fin : K_split h (ranks l π) =
      ∑ i : Fin N, ranks l π i.val ^ 2 *
        ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut (ranks l π) i.val t)) := by
    unfold K_split
    have houter : (∑' i : ℕ, ranks l π i ^ 2 *
        ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut (ranks l π) i t))) =
        ∑ i ∈ Finset.range N, ranks l π i ^ 2 *
          ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut (ranks l π) i t)) := by
      refine tsum_eq_sum fun i hi => ?_
      have hz : ranks l π i = 0 := by rw [ranks_eq_enum]; exact RankPerm.enum_zero π (Nat.le_of_not_lt (by simpa using hi))
      simp [hz]
    rw [houter, ← Fin.sum_univ_eq_sum_range]
  rw [hfin_split, hmerge_exact, show _ - (aS * K_split h (ranks l π) + aM * K_merge h (ranks l π)) =
    (1 / (V l : ℝ) ^ 2) * (∑ i : Fin N, ∑ x ∈ C_of i, ∑ y ∈ C_of i, f π (π * Equiv.swap x y)) -
      aS * K_split h (ranks l π) by ring, hKS_fin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcycle_bd (i : Fin N) :
      |(1 / (V l : ℝ) ^ 2) * (∑ x ∈ C_of i, ∑ y ∈ C_of i, f π (π * Equiv.swap x y)) -
        aS * (ranks l π i.val ^ 2 *
          ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut (ranks l π) i.val t)))| ≤
      (aM + aS) * C * ((C_of i).card : ℝ) / (V l : ℝ) ^ 2 +
        aS * (2 * L / (V l : ℝ)) * (ranks l π i.val ^ 2) := by
    let k := (C_of i).card
    have hk_pos : 0 < k := by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (RankPerm.arrange π i).2
      have hmem : z ∈ C_of i := by rw [show C_of i = Cooling.orbit π z from hz.symm, Cooling.mem_orbit]
      exact Finset.card_pos.mpr ⟨z, hmem⟩
    have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    let g (t : ℝ) : ℝ := h (RefreshPath.rank (RefreshPath.cut (ranks l π) i.val t))
    have hinner_x : ∀ x ∈ C_of i,
        (∑ y ∈ C_of i, f π (π * Equiv.swap x y)) =
        aM * h (ranks l π) + ∑ d ∈ Finset.Ico 1 k, aS * g ((d : ℝ) / (k : ℝ)) := by
      intro x hx
      have hix : idx x = i := by
        obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (RankPerm.arrange π i).2
        have hzx : π.SameCycle z x := (Cooling.mem_orbit π z x).mp (hz.symm ▸ hx)
        exact (RankPerm.arrange π).symm_apply_eq.mpr (Subtype.ext (((orbit_eq_iff π z x).mpr hzx).symm.trans hz))
      have hCx : C_of i = Cooling.orbit π x := by
        have := congrArg (fun j => (RankPerm.arrange π j).val) hix
        simpa [C_of, idx] using this.symm
      have hk_per : Function.minimalPeriod π x = k := by rw [← Cooling.orbit_card π x, ← hCx]
      have hbij : (∑ y ∈ C_of i, f π (π * Equiv.swap x y)) =
          ∑ d ∈ Finset.range k, f π (π * Equiv.swap x ((π ^ d) x)) := by
        symm
        refine Finset.sum_bij (fun d _ => (π ^ d) x) ?_ ?_ ?_ ?_
        · intro d _; rw [hCx, Cooling.mem_orbit]; exact sameCycle_pow_right π d x
        · intro d₁ hd₁ d₂ hd₂ heq
          rw [Finset.mem_range] at hd₁ hd₂
          wlog hle : d₁ ≤ d₂ generalizing d₁ d₂
          · exact (this d₂ hd₂ d₁ hd₁ heq.symm (le_of_not_ge hle)).symm
          have hsub : d₁ + (d₂ - d₁) = d₂ := by omega
          rw [← hsub, pow_add, Equiv.Perm.mul_apply] at heq
          have hper : (π ^ (d₂ - d₁)) x = x := (π ^ d₁).injective heq.symm
          have hdvd : k ∣ (d₂ - d₁) := hk_per ▸ (minimalPeriod_dvd_iff π x _).mpr hper
          by_contra hne; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
        · intro y hy
          rw [hCx, Cooling.mem_orbit] at hy
          obtain ⟨m, rfl⟩ := sameCycle_nat_of_finite hy
          refine ⟨m % k, Finset.mem_range.mpr (Nat.mod_lt m hk_pos), ?_⟩
          have hdiv : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
          have hfix : (π ^ (k * (m / k))) x = x :=
            (minimalPeriod_dvd_iff π x _).mp (hk_per.symm ▸ dvd_mul_right k _)
          conv_rhs =>
            rw [hdiv, pow_add, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm,
              pow_add, Equiv.Perm.mul_apply, hfix]
        · intro _ _; rfl
      rw [hbij]
      have hsplit0 : (Finset.range k) = insert 0 (Finset.Ico 1 k) := by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit0, Finset.sum_insert (by simp)]
      congr 1
      · have h0eq : π * Equiv.swap x ((π ^ 0) x) = π := by ext z; simp
        rw [h0eq]; simp [f]
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Ico] at hd
        have hdL : d < Function.minimalPeriod π x := by omega
        have hne_xy : x ≠ (π ^ d) x := fun h =>
          Nat.not_dvd_of_pos_of_lt hd.1 hdL ((minimalPeriod_dvd_iff π x d).mpr h.symm)
        have hsc : π.SameCycle x ((π ^ d) x) := sameCycle_pow_right π d x
        have hlt_cyc : cycCount π < cycCount (π * Equiv.swap x ((π ^ d) x)) := by
          have hcs := (cycCount_mul_swap π hne_xy).1 hsc
          omega
        have hrm := ranks_mul_swap_split π hd.1 hdL
        have hi_eq : ((RankPerm.arrange π).symm ⟨Cooling.orbit π x, RankPerm.in_circles π x⟩).val = i.val :=
          congrArg Fin.val hix
        dsimp only [f, g]
        rw [ite_eq_left hlt_cyc, hrm, hi_eq, hk_per]
    have hsum_i : (1 / (V l : ℝ) ^ 2) * (∑ x ∈ C_of i, ∑ y ∈ C_of i, f π (π * Equiv.swap x y)) =
        aM * h (ranks l π) * ((k : ℝ) / (V l : ℝ) ^ 2) +
        aS * (ranks l π i.val ^ 2 * ((1 / (k : ℝ)) * ∑ d ∈ Finset.Ico 1 k, g ((d : ℝ) / (k : ℝ)))) := by
      have hconst : (∑ x ∈ C_of i, ∑ y ∈ C_of i, f π (π * Equiv.swap x y)) =
          (k : ℝ) * (aM * h (ranks l π) + ∑ d ∈ Finset.Ico 1 k, aS * g ((d : ℝ) / (k : ℝ))) := by
        trans (∑ _x ∈ C_of i, (aM * h (ranks l π) + ∑ d ∈ Finset.Ico 1 k, aS * g ((d : ℝ) / (k : ℝ))))
        · exact Finset.sum_congr rfl hinner_x
        · rw [Finset.sum_const, nsmul_eq_mul]
      have hck : ((C_of i).card : ℝ) = (k : ℝ) := rfl
      rw [hconst, ← Finset.mul_sum, ← hcard_C i, hck]
      field_simp [hV.ne', hk_real.ne']
    have hg_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable g volume a b := by
      have hI : IntervalIntegrable g volume 0 1 := cut_int_of_lip hL hhL hst i.val
      refine hI.mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc ha hb
    have hint_split : (∫ t in (0 : ℝ)..1, g t) =
        ∑ d ∈ Finset.range k, ∫ t in ((d : ℝ) / (k : ℝ))..(((d + 1 : ℕ) : ℝ) / (k : ℝ)), g t := by
      have hsub := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun d : ℕ => (d : ℝ) / (k : ℝ)) (f := g) (n := k) (μ := volume) fun d hd =>
          hg_int _ _ (by positivity)
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ d) hk_real.le)
            ((div_le_one hk_real).mpr (by exact_mod_cast (show d + 1 ≤ k by omega)))
      simpa [div_self hk_real.ne'] using hsub.symm
    have hriemann : |(1 / (k : ℝ)) * (∑ d ∈ Finset.Ico 1 k, g ((d : ℝ) / (k : ℝ))) -
        ∫ t in (0 : ℝ)..1, g t| ≤
        C / (k : ℝ) + 2 * L / (V l : ℝ) := by
      rw [hint_split]
      have hsplit0 : (Finset.range k) = insert 0 (Finset.Ico 1 k) := by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit0, Finset.sum_insert (by simp)]
      have hrew : (1 / (k : ℝ)) * (∑ d ∈ Finset.Ico 1 k, g ((d : ℝ) / (k : ℝ))) -
          ((∫ t in ((0 : ℕ) : ℝ) / (k : ℝ)..((1 : ℕ) : ℝ) / (k : ℝ), g t) +
            ∑ d ∈ Finset.Ico 1 k, ∫ t in ((d : ℝ) / (k : ℝ))..(((d + 1 : ℕ) : ℝ) / (k : ℝ)), g t) =
          -(∫ t in (0 : ℝ)..(1 / (k : ℝ)), g t) +
          ∑ d ∈ Finset.Ico 1 k,
            ∫ t in ((d : ℝ) / (k : ℝ))..(((d + 1 : ℕ) : ℝ) / (k : ℝ)), (g ((d : ℝ) / (k : ℝ)) - g t) := by
        have hterm (d : ℕ) (hd : d ∈ Finset.Ico 1 k) :
            (1 / (k : ℝ)) * g ((d : ℝ) / (k : ℝ)) -
              (∫ t in ((d : ℝ) / (k : ℝ))..(((d + 1 : ℕ) : ℝ) / (k : ℝ)), g t) =
            ∫ t in ((d : ℝ) / (k : ℝ))..(((d + 1 : ℕ) : ℝ) / (k : ℝ)), (g ((d : ℝ) / (k : ℝ)) - g t) := by
          rw [Finset.mem_Ico] at hd
          rw [intervalIntegral.integral_sub intervalIntegrable_const
            (hg_int _ _ (by positivity)
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ d) hk_real.le)
              ((div_le_one hk_real).mpr (by exact_mod_cast (show d + 1 ≤ k by omega)))),
            intervalIntegral.integral_const, smul_eq_mul]
          have hlen : (((d + 1 : ℕ) : ℝ) / (k : ℝ)) - (d : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
            push_cast; field_simp [hk_real.ne']; ring
          rw [hlen]
        rw [Finset.mul_sum]
        have hdiff_s : (∑ d ∈ Finset.Ico 1 k, (1 / (k : ℝ)) * g ((d : ℝ) / (k : ℝ))) -
            ∑ d ∈ Finset.Ico 1 k, ∫ t in ((d : ℝ) / (k : ℝ))..(((d + 1 : ℕ) : ℝ) / (k : ℝ)), g t =
            ∑ d ∈ Finset.Ico 1 k, ∫ t in ((d : ℝ) / (k : ℝ))..(((d + 1 : ℕ) : ℝ) / (k : ℝ)),
              (g ((d : ℝ) / (k : ℝ)) - g t) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl hterm
        have h00 : ((0 : ℕ) : ℝ) / (k : ℝ) = 0 := by simp
        have h11 : ((1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by simp
        rw [h00, h11]
        linarith
      rw [hrew]
      have h0_bd : |∫ t in (0 : ℝ)..(1 / (k : ℝ)), g t| ≤ C / (k : ℝ) := by
        rw [← Real.norm_eq_abs]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1 / (k : ℝ)) (C := C)
          fun t ht => by
            rw [Set.uIoc_of_le (by positivity)] at ht
            rw [Real.norm_eq_abs]
            have h1 : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_real).mpr (by exact_mod_cast hk_pos)
            exact hh _ (RefreshPath.rank_state (RefreshPath.cut_nn hst.2.1 i.val ⟨ht.1.le, ht.2.trans h1⟩)
              (RefreshPath.cut_sum hst.2.2 i.val t))
        simpa [abs_of_pos (div_pos one_pos hk_real), div_eq_mul_inv, mul_comm] using hle
      have hsum_bd : |∑ d ∈ Finset.Ico 1 k,
          ∫ t in ((d : ℝ) / (k : ℝ))..(((d + 1 : ℕ) : ℝ) / (k : ℝ)), (g ((d : ℝ) / (k : ℝ)) - g t)| ≤
          2 * L / (V l : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm_bd (d : ℕ) (hd : d ∈ Finset.Ico 1 k) :
            |∫ t in ((d : ℝ) / (k : ℝ))..(((d + 1 : ℕ) : ℝ) / (k : ℝ)), (g ((d : ℝ) / (k : ℝ)) - g t)| ≤
            (1 / (k : ℝ)) * (2 * L / (V l : ℝ)) := by
          rw [Finset.mem_Ico] at hd
          rw [← Real.norm_eq_abs]
          have hlo_le : (d : ℝ) / (k : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ d) hk_real.le
          have hhi_le1 : ((d + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 :=
            (div_le_one hk_real).mpr (by exact_mod_cast (show d + 1 ≤ k by omega))
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * L / (V l : ℝ)) fun t ht => by
            rw [Set.uIoc_of_le hlo_le] at ht
            rw [Real.norm_eq_abs]
            have hst1 := RefreshPath.rank_state (RefreshPath.cut_nn hst.2.1 i.val ⟨by positivity, hlo_le.trans hhi_le1⟩)
              (RefreshPath.cut_sum hst.2.2 i.val _)
            have hst2 := RefreshPath.rank_state (RefreshPath.cut_nn hst.2.1 i.val ⟨(by positivity : (0 : ℝ) ≤ (d : ℝ) / k).trans ht.1.le, ht.2.trans hhi_le1⟩)
              (RefreshPath.cut_sum hst.2.2 i.val t)
            have hd1 : TothMixing.d1 (RefreshPath.rank (RefreshPath.cut (ranks l π) i.val ((d : ℝ) / (k : ℝ))))
                (RefreshPath.rank (RefreshPath.cut (ranks l π) i.val t)) ≤
                2 * ranks l π i.val * |(d : ℝ) / (k : ℝ) - t| := by
              refine (TothMixing.rank_l1_contr (RefreshPath.cut_nn hst.2.1 i.val ⟨by positivity, hlo_le.trans hhi_le1⟩)
                (RefreshPath.cut_nn hst.2.1 i.val ⟨(by positivity : (0 : ℝ) ≤ (d : ℝ) / k).trans ht.1.le, ht.2.trans hhi_le1⟩)
                (RefreshPath.cut_sum hst.2.2 i.val _).summable
                (RefreshPath.cut_sum hst.2.2 i.val t).summable).trans ?_
              have := TothMixing.d1_cut_diff_t hst.2.1 i.val ((d : ℝ) / (k : ℝ)) t; linarith
            have hdt : |(d : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
              rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub]
              have hlen : (((d + 1 : ℕ) : ℝ) / (k : ℝ)) - (d : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
                push_cast; field_simp [hk_real.ne']; ring
              linarith [ht.2]
            have hprod : 2 * ranks l π i.val * |(d : ℝ) / (k : ℝ) - t| ≤ 2 / (V l : ℝ) := by
              rw [← hcard_C i]
              calc 2 * ((k : ℝ) / (V l : ℝ)) * |(d : ℝ) / (k : ℝ) - t|
                  ≤ 2 * ((k : ℝ) / (V l : ℝ)) * (1 / (k : ℝ)) :=
                    mul_le_mul_of_nonneg_left hdt (by positivity)
                _ = 2 / (V l : ℝ) := by field_simp [hk_real.ne']
            calc |g ((d : ℝ) / (k : ℝ)) - g t|
                ≤ L * TothMixing.d1 _ _ := hhL _ _ hst1 hst2
              _ ≤ L * (2 / (V l : ℝ)) := mul_le_mul_of_nonneg_left (hd1.trans hprod) hL
              _ = 2 * L / (V l : ℝ) := by ring
          have hlen : |(((d + 1 : ℕ) : ℝ) / (k : ℝ)) - (d : ℝ) / (k : ℝ)| = 1 / (k : ℝ) := by
            rw [show (((d + 1 : ℕ) : ℝ) / (k : ℝ)) - (d : ℝ) / (k : ℝ) = 1 / (k : ℝ) by
              push_cast; field_simp [hk_real.ne']; ring, abs_of_pos (div_pos one_pos hk_real)]
          rw [hlen, mul_comm] at hle
          exact hle
        refine (Finset.sum_le_sum hterm_bd).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hksub : ((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
          rw [mul_one_div, div_le_one hk_real]; exact_mod_cast Nat.sub_le k 1
        calc ((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ) * (2 * L / (V l : ℝ)))
            = (((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ))) * (2 * L / (V l : ℝ)) := by ring
          _ ≤ 1 * (2 * L / (V l : ℝ)) := mul_le_mul_of_nonneg_right hksub (by positivity)
          _ = 2 * L / (V l : ℝ) := one_mul _
      calc |-(∫ t in (0 : ℝ)..(1 / (k : ℝ)), g t) + _|
          ≤ |-(∫ t in (0 : ℝ)..(1 / (k : ℝ)), g t)| + |_| := abs_add_le _ _
        _ = |∫ t in (0 : ℝ)..(1 / (k : ℝ)), g t| + |_| := by rw [abs_neg]
        _ ≤ C / (k : ℝ) + 2 * L / (V l : ℝ) := add_le_add h0_bd hsum_bd
    rw [hsum_i, show aM * h (ranks l π) * ((k : ℝ) / (V l : ℝ) ^ 2) +
        aS * (ranks l π i.val ^ 2 * (1 / (k : ℝ) * ∑ d ∈ Finset.Ico 1 k, g ((d : ℝ) / (k : ℝ)))) -
        aS * (ranks l π i.val ^ 2 * ∫ t in (0 : ℝ)..1, g t) =
        aM * h (ranks l π) * ((k : ℝ) / (V l : ℝ) ^ 2) +
        aS * ranks l π i.val ^ 2 * ((1 / (k : ℝ)) * (∑ d ∈ Finset.Ico 1 k, g ((d : ℝ) / (k : ℝ))) -
          ∫ t in (0 : ℝ)..1, g t) by ring]
    have h1 : |aM * h (ranks l π) * ((k : ℝ) / (V l : ℝ) ^ 2)| ≤ aM * C * (k : ℝ) / (V l : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg haM,
        abs_of_nonneg (a := (k : ℝ) / (V l : ℝ) ^ 2) (by positivity)]
      calc aM * |h (ranks l π)| * ((k : ℝ) / (V l : ℝ) ^ 2)
          ≤ aM * C * ((k : ℝ) / (V l : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh _ hst) haM) (by positivity)
        _ = aM * C * (k : ℝ) / (V l : ℝ) ^ 2 := by ring
    have h2 : |aS * ranks l π i.val ^ 2 * ((1 / (k : ℝ)) * (∑ d ∈ Finset.Ico 1 k, g ((d : ℝ) / (k : ℝ))) -
          ∫ t in (0 : ℝ)..1, g t)| ≤
        aS * C * (k : ℝ) / (V l : ℝ) ^ 2 + aS * (2 * L / (V l : ℝ)) * ranks l π i.val ^ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg haS (sq_nonneg _))]
      calc aS * ranks l π i.val ^ 2 * |_|
          ≤ aS * ranks l π i.val ^ 2 * (C / (k : ℝ) + 2 * L / (V l : ℝ)) :=
            mul_le_mul_of_nonneg_left hriemann (mul_nonneg haS (sq_nonneg _))
        _ = aS * C * (k : ℝ) / (V l : ℝ) ^ 2 + aS * (2 * L / (V l : ℝ)) * ranks l π i.val ^ 2 := by
            rw [← hcard_C i]; field_simp [hV.ne', hk_real.ne']; ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ aM * C * (k : ℝ) / (V l : ℝ) ^ 2 +
            (aS * C * (k : ℝ) / (V l : ℝ) ^ 2 + aS * (2 * L / (V l : ℝ)) * ranks l π i.val ^ 2) := by
          exact add_le_add h1 h2
      _ = (aM + aS) * C * (k : ℝ) / (V l : ℝ) ^ 2 + aS * (2 * L / (V l : ℝ)) * ranks l π i.val ^ 2 := by
          ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hcycle_bd i).trans ?_)
  rw [Finset.sum_add_distrib]
  have hsum_card : (∑ i : Fin N, ((C_of i).card : ℝ)) = (V l : ℝ) := by
    rw [← Nat.cast_sum, RankPerm.arrange_sum, card_X l]
  have hsum_sq : (∑ i : Fin N, ranks l π i.val ^ 2) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ranks l π i ^ 2) N]
    exact (sum_le_hasSum (Finset.range N) (fun _ _ => sq_nonneg _)
      (state_sq_summable hst).1.hasSum).trans (state_sq_summable hst).2
  have hpart1 : (∑ i : Fin N, (aM + aS) * C * ((C_of i).card : ℝ) / (V l : ℝ) ^ 2) =
      (aM + aS) * C / (V l : ℝ) := by
    simp_rw [mul_div_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_div, hsum_card]
    field_simp [hV.ne']
  have hpart2 : (∑ i : Fin N, aS * (2 * L / (V l : ℝ)) * ranks l π i.val ^ 2) ≤
      aS * (2 * L / (V l : ℝ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) hsum_sq
  rw [hpart1]
  have hrew : (aM + aS) * C / (V l : ℝ) + aS * (2 * L / (V l : ℝ)) =
      (aS * (C + 2 * L) + aM * C) / (V l : ℝ) := by ring
  linarith

lemma finOp_plus_close (l : ℕ) {α : ℝ} (hα : 0 < α) {h : Y → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w)
    (π : Equiv.Perm (X l)) :
    |finOp l (fPlus l α h) π - K_plus α h (ranks l π)| ≤
      (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ) := by
  have h1 := finOp_split_merge_close l ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α))
    (Real.rpow_pos_of_pos (by norm_num) _).le (Real.rpow_pos_of_pos (by norm_num) _).le
    hC hL hh hhL π
  have ha1 : (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (α + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ha2 : (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (α + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  nlinarith

lemma finOp_minus_close (l : ℕ) {α : ℝ} (hα : 0 < α) {h : Y → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w)
    (π : Equiv.Perm (X l)) :
    |finOp l (fMinus l α h) π - K_minus α h (ranks l π)| ≤
      (2 : ℝ) ^ (α + 1) * (2 * C + 2 * L) / (V l : ℝ) := by
  have h1 := finOp_split_merge_close l ((2 : ℝ) ^ (1 - α)) ((2 : ℝ) ^ (α - 1))
    (Real.rpow_pos_of_pos (by norm_num) _).le (Real.rpow_pos_of_pos (by norm_num) _).le
    hC hL hh hhL π
  have ha1 : (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (α + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ha2 : (2 : ℝ) ^ (α - 1) ≤ (2 : ℝ) ^ (α + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  nlinarith

/-! ### Growth of `V l` and `Dval β l` from `Ar β` -/

lemma V_tendsto_atTop : Tendsto (fun l : ℕ => (V l : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun l : ℕ => ((l : ℝ) + 3)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : (fun l : ℕ => (V l : ℝ)) = (fun x : ℝ => x ^ 3) ∘ (fun l : ℕ => ((l : ℝ) + 3)) := by
    funext l; unfold V; push_cast; rfl
  rw [h2]
  exact (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp h1

lemma Ar_Dval_tendsto_atTop {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (hAr : Ar β) :
    Tendsto (fun l => Dval β l) atTop atTop := by
  have hev : ∀ᶠ l in atTop, (min 1 (β l / R l ^ 2)) ^ (-(11 : ℝ) / 2) * (Real.log (V l)) ^ 8 / V l < 1 :=
    hAr.eventually (gt_mem_nhds zero_lt_one)
  have hR_lim : Tendsto (fun l : ℕ => R l) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hR_lim
  filter_upwards [hev] with l hl
  have hR : (3 : ℝ) ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
  have hR_pos : 0 < R l := by linarith
  have hV_eq : (V l : ℝ) = R l ^ 3 := by unfold V R; push_cast; rfl
  have hV_ge : Real.exp 1 ≤ (V l : ℝ) := by
    have h27 : (27 : ℝ) ≤ (V l : ℝ) := by rw [hV_eq]; nlinarith
    linarith [Real.exp_one_lt_d9]
  have hlog_ge : 1 ≤ Real.log (V l) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hV_ge
  have hV_pos : (0 : ℝ) < V l := by exact_mod_cast V_pos l
  have hu_pos : 0 < min 1 (β l / R l ^ 2) := lt_min zero_lt_one (div_pos (hβ l) (sq_pos_of_pos hR_pos))
  have h1 : (min 1 (β l / R l ^ 2)) ^ (-(11 : ℝ) / 2) ≤ (V l : ℝ) := by
    have hlog8 : 1 ≤ (Real.log (V l)) ^ 8 := one_le_pow₀ hlog_ge
    have hmul := (div_lt_one hV_pos).mp hl
    have hnn : 0 ≤ (min 1 (β l / R l ^ 2)) ^ (-(11 : ℝ) / 2) := (Real.rpow_pos_of_pos hu_pos _).le
    nlinarith
  have h2 : (V l : ℝ) ^ (-(2 : ℝ) / 11) ≤ min 1 (β l / R l ^ 2) := by
    have hinv := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu_pos _) h1 (by norm_num : -(2 : ℝ) / 11 ≤ 0)
    have hexp : -(11 : ℝ) / 2 * (-(2 : ℝ) / 11) = 1 := by norm_num
    rw [← Real.rpow_mul hu_pos.le, hexp, Real.rpow_one] at hinv
    exact hinv
  have h3 : (V l : ℝ) ^ (-(2 : ℝ) / 11) ≤ β l / R l ^ 2 := h2.trans (min_le_right _ _)
  have hβ_lo : R l ^ 2 * (V l : ℝ) ^ (-(2 : ℝ) / 11) ≤ β l := by
    rw [mul_comm]; exact (le_div_iff₀ (sq_pos_of_pos hR_pos)).mp h3
  have hV_rpow : (1 : ℝ) ≤ (V l : ℝ) ^ ((9 : ℝ) / 11) :=
    Real.one_le_rpow (by linarith [Real.exp_one_gt_d9]) (by norm_num)
  have hprod : R l ^ 2 ≤ β l * (V l : ℝ) := by
    calc R l ^ 2 = R l ^ 2 * 1 := (mul_one _).symm
      _ ≤ R l ^ 2 * (V l : ℝ) ^ ((9 : ℝ) / 11) := mul_le_mul_of_nonneg_left hV_rpow (sq_nonneg _)
      _ = (R l ^ 2 * (V l : ℝ) ^ (-(2 : ℝ) / 11)) * (V l : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hV_pos.ne']; norm_num
      _ ≤ β l * (V l : ℝ) := mul_le_mul_of_nonneg_right hβ_lo hV_pos.le
  unfold Dval
  nlinarith

end FerroBridge
