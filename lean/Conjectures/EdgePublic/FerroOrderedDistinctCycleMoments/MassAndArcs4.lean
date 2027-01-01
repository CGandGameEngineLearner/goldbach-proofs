import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.MassAndArcs3

/-
Cycle arc partition (bigArcs), arc-partition variance (arc_partition_Z9),
unhit large mass bound (unhit_mass_bound), maximum arc length bound
(max_arc_bound), and the main theorem ordered_distinct_cycle_moments.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section MassAndArcs4

/-! ### Cycle arc partition `bigArcs` -/

/-- Canonical basepoint of a nonempty cycle `C`. -/
def cycBase {l : ℕ} (C : Finset (Tor l)) : Tor l :=
  if h : C.Nonempty then h.choose else 0

lemma cycBase_mem {l : ℕ} {C : Finset (Tor l)} (h : C.Nonempty) : cycBase C ∈ C := by
  simp only [cycBase, dite_eq_left h]; exact h.choose_spec

/-- Number of consecutive arcs into which a cycle of size `n` is split at scale `ε`. -/
def arcCount (V : ℕ) (ε : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) / (ε * (V : ℝ) / 2))

/-- The `i`-th consecutive arc of cycle `C` under `π`. -/
def cycArc {l : ℕ} (π : Perm (Tor l)) (C : Finset (Tor l)) (m i : ℕ) : Finset (Tor l) :=
  (Finset.Ico ((i * C.card) / m) (((i + 1) * C.card) / m)).image
    (fun t => (π ^ t) (cycBase C))

/-- All consecutive arcs of all cycles of length `≥ ε * Vol l`. -/
def bigArcs {l : ℕ} (π : Perm (Tor l)) (ε : ℝ) : Finset (Finset (Tor l)) :=
  ((univ.image (cycSet π)).filter fun C => ε * (Vol l : ℝ) ≤ (C.card : ℝ)).biUnion
    (fun C => (Finset.range (arcCount (Vol l) ε C.card)).image
      (fun i => cycArc π C (arcCount (Vol l) ε C.card) i))

lemma cycArc_subset_cycSet {l : ℕ} {π : Perm (Tor l)} {C : Finset (Tor l)}
    (hC : C ∈ univ.image (cycSet π)) (m i : ℕ) :
    cycArc π C m i ⊆ C := by
  obtain ⟨x0, _, rfl⟩ := mem_image.mp hC
  have hne : (cycSet π x0).Nonempty := ⟨x0, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
  have hbase := (mem_cycSet π x0 (cycBase (cycSet π x0))).mp (cycBase_mem hne)
  intro w hw; obtain ⟨t, _, rfl⟩ := mem_image.mp hw
  exact (mem_cycSet π x0 _).mpr (hbase.trans ⟨t, by simp⟩)

lemma pow_inj_on_cyc {l : ℕ} {π : Perm (Tor l)} {x0 : Tor l} {a b : ℕ}
    (ha : a < (cycSet π x0).card) (hb : b < (cycSet π x0).card)
    (heq : (π ^ a) x0 = (π ^ b) x0) : a = b := by
  rw [card_cycSet, ← len_eq_minimalPeriod, len_eq_minimalPeriod] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have hp : IsPeriodicPt π (b - a) x0 := by
      rw [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow]
      apply (π ^ a).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h1.le]; exact heq.symm
    have := hp.minimalPeriod_le (by omega); omega
  · have hp : IsPeriodicPt π (a - b) x0 := by
      rw [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow]
      apply (π ^ b).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h2.le]; exact heq
    have := hp.minimalPeriod_le (by omega); omega

lemma card_cycArc {l : ℕ} {π : Perm (Tor l)} {C : Finset (Tor l)}
    (hC : C ∈ univ.image (cycSet π)) {m i : ℕ} (hi : i < m) :
    (cycArc π C m i).card = ((i + 1) * C.card) / m - (i * C.card) / m := by
  obtain ⟨x0, _, rfl⟩ := mem_image.mp hC
  have hne : (cycSet π x0).Nonempty := ⟨x0, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
  have hbase_mem := cycBase_mem hne
  have hcyc_eq : cycSet π (cycBase (cycSet π x0)) = cycSet π x0 :=
    cycSet_eq_of_sameCycle ((mem_cycSet π x0 _).mp hbase_mem).symm
  unfold cycArc
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    have hlt_a : a < (cycSet π (cycBase (cycSet π x0))).card := by
      rw [hcyc_eq]; exact lt_of_lt_of_le (mem_Ico.mp ha).2
        (Nat.div_le_of_le_mul (by nlinarith [Nat.succ_le_of_lt hi]))
    have hlt_b : b < (cycSet π (cycBase (cycSet π x0))).card := by
      rw [hcyc_eq]; exact lt_of_lt_of_le (mem_Ico.mp hb).2
        (Nat.div_le_of_le_mul (by nlinarith [Nat.succ_le_of_lt hi]))
    exact pow_inj_on_cyc hlt_a hlt_b hab

lemma arcCount_ge_two {V n : ℕ} {ε : ℝ} (hε : 0 < ε) (hV : 0 < V)
    (hn : ε * (V : ℝ) ≤ (n : ℝ)) : 2 ≤ arcCount V ε n := by
  refine Nat.le_floor ?_
  have : 0 < ε * (V : ℝ) / 2 := by positivity
  rw [le_div_iff₀ this]; push_cast; linarith

lemma cycArc_bounds {V n m i : ℕ} {ε : ℝ} (hε : 0 < ε) (hV : 0 < V)
    (hεV : 8 ≤ ε * (V : ℝ)) (hn : ε * (V : ℝ) ≤ (n : ℝ))
    (hm : m = arcCount V ε n) (_hi : i < m) :
    let L := ((i + 1) * n) / m - (i * n) / m
    ε * (V : ℝ) / 4 ≤ (L : ℝ) ∧ (L : ℝ) ≤ 7 * ε * (V : ℝ) / 8 := by
  intro L
  have hm2 : 2 ≤ m := hm ▸ arcCount_ge_two hε hV hn
  have hm_pos : 0 < m := by omega
  have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hhalf_pos : 0 < ε * (V : ℝ) / 2 := by positivity
  have hm_le : (m : ℝ) ≤ (n : ℝ) / (ε * (V : ℝ) / 2) := by
    rw [hm]; exact Nat.floor_le (by positivity)
  have hm1_gt : (n : ℝ) / (ε * (V : ℝ) / 2) < (m : ℝ) + 1 := by
    rw [hm]; exact Nat.lt_floor_add_one _
  have hL_nat_lo : n / m ≤ L := by
    have h1 := Nat.div_add_mod (i * n) m
    have h2 := Nat.div_add_mod ((i + 1) * n) m
    have h3 : ((i + 1) * n) % m < m := Nat.mod_lt _ hm_pos
    have h4 : (i + 1) * n = i * n + n := by ring
    have h5 : m * (n / m) ≤ n := Nat.mul_div_le n m
    have hle : i * n / m + n / m ≤ (i + 1) * n / m := by
      by_contra hgt; push Not at hgt
      have hsucc : (i + 1) * n / m + 1 ≤ i * n / m + n / m := hgt
      have hm_le1 : m * ((i + 1) * n / m + 1) ≤ m * (i * n / m + n / m) :=
        Nat.mul_le_mul_left m hsucc
      rw [mul_add, mul_one, mul_add] at hm_le1
      have hlow : m * ((i + 1) * n / m) + m > (i + 1) * n := by omega
      have hhigh : m * (i * n / m) + m * (n / m) ≤ i * n + n := by omega
      omega
    dsimp only [L]; omega
  have hL_nat_hi : L ≤ n / m + 1 := by
    have h1 := Nat.div_add_mod (i * n) m
    have h2 := Nat.div_add_mod ((i + 1) * n) m
    have h3 : (i * n) % m < m := Nat.mod_lt _ hm_pos
    have h4 : n % m < m := Nat.mod_lt _ hm_pos
    have h5 := Nat.div_add_mod n m
    have h6 : (i + 1) * n = i * n + n := by ring
    have hlt : (i + 1) * n / m < i * n / m + n / m + 2 := by
      by_contra hge; push Not at hge
      have hm_le1 : m * (i * n / m + n / m + 2) ≤ m * ((i + 1) * n / m) :=
        Nat.mul_le_mul_left m hge
      rw [mul_add, mul_add, mul_two] at hm_le1
      have hhigh : m * ((i + 1) * n / m) ≤ (i + 1) * n := by omega
      have hlow : i * n + n < m * (i * n / m) + m * (n / m) + (m + m) := by omega
      omega
    have hle : (i + 1) * n / m ≤ i * n / m + (n / m + 1) := by omega
    dsimp only [L]; exact Nat.sub_le_iff_le_add.mpr (by linarith)
  constructor
  · have hq_ge : ε * (V : ℝ) / 2 ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_posR]; have := (le_div_iff₀ hhalf_pos).mp hm_le; linarith
    have hfloor : (n : ℝ) / (m : ℝ) - 1 ≤ ((n / m : ℕ) : ℝ) := by
      have h1 := Nat.div_add_mod n m
      have h2 : n % m < m := Nat.mod_lt _ hm_pos
      have h3 : n < (n / m + 1) * m := by nlinarith
      have h4 : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h3
      have := (div_lt_iff₀ hm_posR).mpr h4; linarith
    have hL_ge : ((n / m : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_nat_lo
    linarith
  · have hq_le : (n : ℝ) / (m : ℝ) ≤ 3 * ε * (V : ℝ) / 4 := by
      have h1 : (n : ℝ) < ((m : ℝ) + 1) * (ε * (V : ℝ) / 2) := (div_lt_iff₀ hhalf_pos).mp hm1_gt
      have h2 : (m : ℝ) + 1 ≤ (3 / 2 : ℝ) * (m : ℝ) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      rw [div_le_iff₀ hm_posR]; nlinarith
    have hfloor : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_posR]; exact_mod_cast Nat.mul_div_le n m |>.trans_eq' (by ring)
    have hL_le : (L : ℝ) ≤ ((n / m : ℕ) : ℝ) + 1 := by exact_mod_cast hL_nat_hi
    linarith

lemma card_bigArcs_le {l : ℕ} {π : Perm (Tor l)} {ε : ℝ} (hε : 0 < ε) :
    ((bigArcs π ε).card : ℝ) ≤ 2 / ε := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  set H := (univ.image (cycSet π)).filter fun C => ε * (Vol l : ℝ) ≤ (C.card : ℝ)
  have hdisj : Set.PairwiseDisjoint (H : Set (Finset (Tor l))) id := by
    intro C1 h1 C2 h2 hne
    obtain ⟨x1, _, rfl⟩ := mem_image.mp (mem_filter.mp h1).1
    obtain ⟨x2, _, rfl⟩ := mem_image.mp (mem_filter.mp h2).1
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
    have hs1 := (mem_cycSet π x1 y).mp hy1; have hs2 := (mem_cycSet π x2 y).mp hy2
    ext w; simp only [mem_cycSet]
    exact ⟨fun hw => hs2.trans (hs1.symm.trans hw), fun hw => hs1.trans (hs2.symm.trans hw)⟩
  calc ((bigArcs π ε).card : ℝ)
      ≤ ∑ C ∈ H, (((Finset.range (arcCount (Vol l) ε C.card)).image _).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ C ∈ H, (arcCount (Vol l) ε C.card : ℝ) := Finset.sum_le_sum fun C _ => by
        exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)
    _ ≤ ∑ C ∈ H, (C.card : ℝ) / (ε * (Vol l : ℝ) / 2) := Finset.sum_le_sum fun C _ =>
        Nat.floor_le (by positivity)
    _ = (∑ C ∈ H, (C.card : ℝ)) / (ε * (Vol l : ℝ) / 2) := (Finset.sum_div _ _ _).symm
    _ ≤ (Vol l : ℝ) / (ε * (Vol l : ℝ) / 2) := div_le_div_of_nonneg_right (by
        rw [← Nat.cast_sum, show ∑ C ∈ H, C.card = (H.biUnion id).card from (Finset.card_biUnion hdisj).symm]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (card_tor l)) (by positivity)
    _ = 2 / ε := by field_simp

lemma bigArcs_card_bounds {l : ℕ} {π : Perm (Tor l)} {ε : ℝ} (hε : 0 < ε)
    (hεV : 8 ≤ ε * (Vol l : ℝ)) {I : Finset (Tor l)} (hI : I ∈ bigArcs π ε) :
    ε / 4 ≤ pV I ∧ pV I ≤ ε := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  obtain ⟨C, hCH, hI_in⟩ := mem_biUnion.mp hI
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hI_in
  have hc := card_cycArc (mem_filter.mp hCH).1 (mem_range.mp hi)
  obtain ⟨hlo, hhi⟩ := cycArc_bounds hε (vol_pos l) hεV (mem_filter.mp hCH).2 rfl (mem_range.mp hi)
  unfold pV; rw [hc]
  exact ⟨(le_div_iff₀ hVpos).mpr (by linarith), (div_le_iff₀ hVpos).mpr (by linarith)⟩

lemma bigArcs_subset_bigCyc {l : ℕ} {π : Perm (Tor l)} {ε : ℝ}
    {I : Finset (Tor l)} (hI : I ∈ bigArcs π ε) :
    ∃ C ∈ (univ.image (cycSet π)).filter fun C => ε * (Vol l : ℝ) ≤ (C.card : ℝ), I ⊆ C := by
  obtain ⟨C, hCH, hI_in⟩ := mem_biUnion.mp hI
  obtain ⟨i, _, rfl⟩ := mem_image.mp hI_in
  exact ⟨C, hCH, cycArc_subset_cycSet (mem_filter.mp hCH).1 _ i⟩

lemma retTime_le_of_hit_all_bigArcs {l : ℕ} {π : Perm (Tor l)} {S : Finset (Tor l)}
    {ε : ℝ} (hε : 0 < ε) (hεV : 8 ≤ ε * (Vol l : ℝ))
    (hhit : ∀ I ∈ bigArcs π ε, ¬Disjoint I S)
    (a : S) (hbig : ε * (Vol l : ℝ) ≤ (len π a.1 : ℝ)) :
    (retTime π S a : ℝ) ≤ 2 * ε * (Vol l : ℝ) := by
  set C := cycSet π a.1
  have hCH : C ∈ (univ.image (cycSet π)).filter fun C => ε * (Vol l : ℝ) ≤ (C.card : ℝ) :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ a.1), by rwa [card_cycSet, ← len_eq_minimalPeriod]⟩
  set m := arcCount (Vol l) ε C.card
  have hm2 : 2 ≤ m := arcCount_ge_two hε (vol_pos l) (mem_filter.mp hCH).2
  have hm_pos : 0 < m := by omega
  have hne : C.Nonempty := ⟨a.1, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
  set x0 := cycBase C
  have hbase_sc : π.SameCycle x0 a.1 := by
    have := (mem_cycSet π a.1 x0).mp (cycBase_mem hne); exact this.symm
  set t0 := arcLen π x0 a.1
  have hC_mp : C.card = Function.minimalPeriod π x0 := by
    dsimp only [C]; rw [cycSet_eq_of_sameCycle hbase_sc.symm, card_cycSet]
  have ht0_lt : t0 < C.card := (arcLen_lt_len hbase_sc).trans_eq hC_mp.symm
  have ha_eq : (π ^ t0) x0 = a.1 := arcLen_spec hbase_sc
  -- Partition [0, C.card) gives i < m with s_i ≤ t0 < s_{i+1}
  have hex_i : ∃ i < m, (i * C.card) / m ≤ t0 ∧ t0 < ((i + 1) * C.card) / m := by
    have hC_pos : 0 < C.card := by omega
    have h1le : 1 ≤ (t0 + 1) * m := Nat.mul_pos (Nat.succ_pos _) hm_pos
    have hnum_lt : (t0 + 1) * m - 1 < C.card * m := by
      have : (t0 + 1) * m ≤ C.card * m := Nat.mul_le_mul_right m (by omega)
      omega
    set i := ((t0 + 1) * m - 1) / C.card
    refine ⟨i, Nat.div_lt_of_lt_mul (by linarith), ?_, ?_⟩
    · have hi_le : i * C.card < (t0 + 1) * m := by
        have hdm : i * C.card ≤ (t0 + 1) * m - 1 := Nat.div_mul_le_self ((t0 + 1) * m - 1) C.card
        omega
      have : (i * C.card) / m < t0 + 1 := Nat.div_lt_of_lt_mul (by linarith)
      omega
    · have hi_ge : (t0 + 1) * m ≤ (i + 1) * C.card := by
        have hdm : C.card * i + ((t0 + 1) * m - 1) % C.card = (t0 + 1) * m - 1 :=
          Nat.div_add_mod ((t0 + 1) * m - 1) C.card
        have hrm := Nat.mod_lt ((t0 + 1) * m - 1) hC_pos
        calc (t0 + 1) * m = ((t0 + 1) * m - 1) + 1 := by omega
          _ = C.card * i + (((t0 + 1) * m - 1) % C.card + 1) := by omega
          _ ≤ C.card * i + C.card := Nat.add_le_add_left (by omega) _
          _ = (i + 1) * C.card := by ring
      have : t0 + 1 ≤ ((i + 1) * C.card) / m :=
        (Nat.le_div_iff_mul_le hm_pos).mpr hi_ge
      omega
  obtain ⟨i, hi, hi_lo, hi_hi⟩ := hex_i
  set i' := (i + 1) % m
  have hi'_lt : i' < m := Nat.mod_lt _ hm_pos
  have hI'_mem : cycArc π C m i' ∈ bigArcs π ε :=
    mem_biUnion.mpr ⟨C, hCH, mem_image.mpr ⟨i', mem_range.mpr hi'_lt, rfl⟩⟩
  obtain ⟨y, hyI', hyS⟩ := Finset.not_disjoint_iff.mp (hhit _ hI'_mem)
  obtain ⟨t1, ht1, rfl⟩ := mem_image.mp hyI'
  have ht1_lo := (mem_Ico.mp ht1).1
  have ht1_hi := (mem_Ico.mp ht1).2
  have hper : (π ^ C.card) x0 = x0 := by
    rw [hC_mp]
    exact (congrFun (Perm.coe_pow π _) x0).trans (Function.isPeriodicPt_minimalPeriod π x0)
  have hbd_i := (cycArc_bounds hε (vol_pos l) hεV (mem_filter.mp hCH).2 rfl hi).2
  have hbd_i' := (cycArc_bounds hε (vol_pos l) hεV (mem_filter.mp hCH).2 rfl hi'_lt).2
  set d : ℕ := if i + 1 < m then t1 - t0 else (C.card - t0) + t1
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with hlt
    · have : i' = i + 1 := Nat.mod_eq_of_lt hlt; rw [this] at ht1_lo; omega
    · omega
  have hd_hit : (π ^ d) a.1 ∈ S := by
    rw [← ha_eq, ← Perm.mul_apply, ← pow_add]
    dsimp only [d]; split_ifs with hlt
    · have hle : t0 ≤ t1 := by
        have : i' = i + 1 := Nat.mod_eq_of_lt hlt; rw [this] at ht1_lo; omega
      rw [Nat.sub_add_cancel hle]; exact hyS
    · rw [show (C.card - t0 + t1) + t0 = t1 + C.card by omega, pow_add, Perm.mul_apply, hper]
      exact hyS
  have hret_le : retTime π S a ≤ d := by
    by_contra hgt; push Not at hgt
    exact retTime_min π S a hd_pos hgt hd_hit
  have hd_le : d ≤ (((i + 1) * C.card) / m - (i * C.card) / m) +
      (((i' + 1) * C.card) / m - (i' * C.card) / m) := by
    dsimp only [d]; split_ifs with hlt
    · have hi'_eq : i' = i + 1 := Nat.mod_eq_of_lt hlt
      rw [hi'_eq] at ht1_hi ⊢
      omega
    · have heq : i + 1 = m := by omega
      have : i' = 0 := by dsimp only [i']; rw [heq, Nat.mod_self]
      rw [heq, Nat.mul_div_cancel_left _ hm_pos] at hi_hi ⊢
      rw [this] at ht1_hi ⊢; simp only [zero_mul, Nat.zero_div, Nat.sub_zero] at ht1_hi ⊢
      omega
  have hreal : (retTime π S a : ℝ) ≤ (d : ℝ) := by exact_mod_cast hret_le
  have hd_real : (d : ℝ) ≤ ((((i + 1) * C.card) / m - (i * C.card) / m : ℕ) : ℝ) +
      ((((i' + 1) * C.card) / m - (i' * C.card) / m : ℕ) : ℝ) := by exact_mod_cast hd_le
  linarith

/-! ### Step 6a: `arc_partition_Z9` (box equidistribution on all arcs in `bigArcs`) -/

private lemma pow_period_mod {l : ℕ} {π : Perm (Tor l)} {x0 : Tor l} {n : ℕ}
    (hper : (π ^ n) x0 = x0) (t : ℕ) : (π ^ t) x0 = (π ^ (t % n)) x0 := by
  have hd : t = n * (t / n) + t % n := (Nat.div_add_mod t n).symm
  have hr_pow : ∀ q : ℕ, (π ^ (n * q)) x0 = x0 := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ih]
  conv_lhs => rw [hd, add_comm, pow_add, Perm.mul_apply, hr_pow]

private lemma arc_eq_Icc_image {l : ℕ} {π : Perm (Tor l)} {x0 : Tor l} {n : ℕ}
    (hn_eq : n = (cycSet π x0).card) (hper : (π ^ n) x0 = x0)
    (a L : ℕ) (hL0 : 0 < L) (hLn : L < n) :
    arc π ((π ^ a) x0) ((π ^ (a + L)) x0) =
      (Finset.Icc 1 L).image (fun d => (π ^ (a + d)) x0) := by
  have hmod := pow_period_mod hper
  have hsc : π.SameCycle ((π ^ a) x0) ((π ^ (a + L)) x0) :=
    ⟨(L : ℤ), by rw [← Perm.mul_apply, ← zpow_natCast π a, ← zpow_natCast π (a + L),
      ← g_zpow_add, add_comm (L : ℤ) (a : ℤ), Nat.cast_add]⟩
  have hlen_eq : arcLen π ((π ^ a) x0) ((π ^ (a + L)) x0) = L := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      exact arcLen_min hsc hgt (by rw [← Perm.mul_apply, ← pow_add, add_comm L a])
    · by_contra hlt; push Not at hlt
      set d := arcLen π ((π ^ a) x0) ((π ^ (a + L)) x0)
      have hs := arcLen_spec hsc
      rw [← Perm.mul_apply, ← pow_add] at hs
      have hpinj := pow_inj_on_cyc (x0 := x0) (a := (d + a) % n) (b := (a + L) % n)
        (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
        (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
        (by rw [← hmod, ← hmod, hs])
      have hd1 : d + a ≡ a + L [MOD n] := hpinj
      have hd2 : d ≡ L [MOD n] := Nat.ModEq.add_left_cancel' a (by rwa [add_comm d a] at hd1)
      have hde : d = L := by
        change d % n = L % n at hd2
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hLn] at hd2
      omega
  unfold arc; rw [hlen_eq]
  exact Finset.image_congr fun d _ => by rw [← Perm.mul_apply, ← pow_add, add_comm d a]

private lemma cycArc_eq_Icc_image {l : ℕ} {π : Perm (Tor l)} {C : Finset (Tor l)}
    {m i n : ℕ} (hn : n = C.card) (hn_pos : 0 < n) (hper : (π ^ n) (cycBase C) = cycBase C)
    (hse : (i * n) / m + (((i + 1) * n) / m - (i * n) / m) = ((i + 1) * n) / m) :
    let s := (i * n) / m
    let L := ((i + 1) * n) / m - s
    cycArc π C m i = (Finset.Icc 1 L).image (fun d => (π ^ (s + n - 1 + d)) (cycBase C)) := by
  intro s L
  set e := ((i + 1) * n) / m
  have hse' : s + L = e := hse
  ext y
  simp only [cycArc, ← hn, mem_image, mem_Ico, mem_Icc]
  change (∃ t, (s ≤ t ∧ t < e) ∧ (π ^ t) (cycBase C) = y) ↔
    (∃ d, (1 ≤ d ∧ d ≤ L) ∧ (π ^ (s + n - 1 + d)) (cycBase C) = y)
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨t - s + 1, ⟨by omega, ?_⟩, ?_⟩
    · have ht_sub : s + (t - s) = t := Nat.add_sub_cancel' ht1
      have : t - s < L := by linarith
      exact this
    · have ht_sub : s + (t - s) = t := Nat.add_sub_cancel' ht1
      have heq : s + n - 1 + (t - s + 1) = t + n := by
        calc s + n - 1 + (t - s + 1) = (s + n - 1 + 1) + (t - s) := by ring
          _ = (s + n) + (t - s) := by rw [Nat.sub_add_cancel (le_trans hn_pos (Nat.le_add_left n s))]
          _ = (s + (t - s)) + n := by ring
          _ = t + n := by rw [ht_sub]
      rw [heq, pow_add, Perm.mul_apply, hper]
  · rintro ⟨d, ⟨hd1, hd2⟩, rfl⟩
    have hsd1 : 1 ≤ s + d := le_trans hd1 (Nat.le_add_left d s)
    have hsn1 : 1 ≤ s + n := le_trans hn_pos (Nat.le_add_left n s)
    refine ⟨s + d - 1, ⟨by omega, ?_⟩, ?_⟩
    · calc s + d - 1 < s + d := Nat.sub_lt hsd1 Nat.one_pos
        _ ≤ s + L := Nat.add_le_add_left hd2 s
        _ = e := hse'
    · have heq : s + n - 1 + d = (s + d - 1) + n := by
        have hsd : (s + d - 1) + 1 = s + d := Nat.sub_add_cancel hsd1
        have hsn : (s + n - 1) + 1 = s + n := Nat.sub_add_cancel hsn1
        linarith
      rw [heq, pow_add, Perm.mul_apply, hper]

private lemma arc_mod_inj_pos {l : ℕ} {π : Perm (Tor l)} {x0 : Tor l} {n w a : ℕ}
    (hn_eq : n = (cycSet π x0).card) (hper : (π ^ n) x0 = x0) (hwn : w ≤ n) :
    Set.InjOn (fun u : ℕ => (π ^ (a + u)) x0) (Finset.range w) := by
  intro u1 hu1 u2 hu2 he
  dsimp only at he
  have h1 : u1 < w := mem_range.mp hu1
  have h2 : u2 < w := mem_range.mp hu2
  have hmod := pow_period_mod hper
  have hi' := pow_inj_on_cyc (x0 := x0) (a := (a + u1) % n) (b := (a + u2) % n)
    (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
    (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
    (by rw [← hmod, ← hmod, he])
  have hme : u1 ≡ u2 [MOD n] := Nat.ModEq.add_left_cancel' a hi'
  change u1 % n = u2 % n at hme
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hme

private lemma arc_mod_inj_neg {l : ℕ} {π : Perm (Tor l)} {x0 : Tor l} {n w a : ℕ}
    (hn_eq : n = (cycSet π x0).card) (hper : (π ^ n) x0 = x0) (hwn : w ≤ n) (hwa : w ≤ a) :
    Set.InjOn (fun u : ℕ => (π ^ (a - u)) x0) (Finset.range w) := by
  intro u1 hu1 u2 hu2 he
  dsimp only at he
  have h1 : u1 < w := mem_range.mp hu1
  have h2 : u2 < w := mem_range.mp hu2
  have hmod := pow_period_mod hper
  have hi' : (a - u1) % n = (a - u2) % n := pow_inj_on_cyc (x0 := x0)
    (a := (a - u1) % n) (b := (a - u2) % n)
    (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
    (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
    (by rw [← hmod, ← hmod, he])
  have hme : a - u1 ≡ a - u2 [MOD n] := hi'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h12 | h21
  · have hd : n ∣ (a - u1) - (a - u2) := (Nat.modEq_iff_dvd' (by omega)).mp hme.symm
    have hle : n ≤ (a - u1) - (a - u2) := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : n ∣ (a - u2) - (a - u1) := (Nat.modEq_iff_dvd' (by omega)).mp hme
    have hle : n ≤ (a - u2) - (a - u1) := Nat.le_of_dvd (by omega) hd
    omega

private lemma arc_outer_diff_le {l r : ℕ} {π : Perm (Tor l)} {z3 : Tor l} {C : Finset (Tor l)}
    {m i n w s L u v : ℕ} {γ : ℝ}
    (hC_mem : C ∈ univ.image (cycSet π)) (hi : i < m)
    (hn : n = C.card) (hn_eq : n = (cycSet π (cycBase C)).card)
    (hper : (π ^ n) (cycBase C) = cycBase C)
    (hs : s = (i * n) / m) (hL : L = ((i + 1) * n) / m - s)
    (hI_eq : cycArc π C m i = (Finset.Icc 1 L).image (fun d => (π ^ (s + n - 1 + d)) (cycBase C)))
    (hL_pos : 0 < L) (hL_2w : L + 2 * w + 1 < n)
    (h2w_bd : (2 * (w : ℝ) + 2) / (Vol l : ℝ) ≤ 4 * γ)
    (hu_lt : u < w) (hv_lt : v < w) :
    let A := arc π ((π ^ (s + n - 1 - u)) (cycBase C)) ((π ^ (s + n - 1 + L + v)) (cycBase C))
    pB (r := r) z3 (cycArc π C m i) - pV (cycArc π C m i) ≤ (pB (r := r) z3 A - pV A) + 4 * γ := by
  intro A
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hu_le : u ≤ s + n - 1 := by omega
  have hA_eq : A = (Finset.Icc 1 (L + u + v)).image (fun d => (π ^ (s + n - 1 - u + d)) (cycBase C)) := by
    dsimp only [A]
    rw [show s + n - 1 + L + v = (s + n - 1 - u) + (L + u + v) by omega]
    exact arc_eq_Icc_image hn_eq hper _ _ (by omega) (by omega)
  have hsub : cycArc π C m i ⊆ A := by
    rw [hI_eq, hA_eq]; intro y hy; obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
    have hdm := mem_Icc.mp hd
    exact mem_image.mpr ⟨d + u, mem_Icc.mpr ⟨by omega, by omega⟩, by congr 2; omega⟩
  have hcard_A : A.card = L + u + v := by
    rw [hA_eq, Finset.card_image_of_injOn]
    · simp
    · intro d1 hd1 d2 hd2 heq
      dsimp only at heq
      have h1 := mem_Icc.mp hd1; have h2 := mem_Icc.mp hd2
      have hmod := pow_period_mod hper
      have hi' : (s + n - 1 - u + d1) % n = (s + n - 1 - u + d2) % n := pow_inj_on_cyc
        (x0 := cycBase C) (a := (s + n - 1 - u + d1) % n) (b := (s + n - 1 - u + d2) % n)
        (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
        (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
        (by rw [← hmod, ← hmod, heq])
      have hme2 : d1 ≡ d2 [MOD n] := Nat.ModEq.add_left_cancel' (s + n - 1 - u) hi'
      change d1 % n = d2 % n at hme2
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hme2
  have hcard_I : (cycArc π C m i).card = L := by rw [card_cycArc hC_mem hi, ← hn, ← hs, ← hL]
  have hpB_le : pB (r := r) z3 (cycArc π C m i) ≤ pB (r := r) z3 A := by
    unfold pB; exact div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hsub)) (by positivity)
  have hpV_diff : pV A - pV (cycArc π C m i) ≤ 4 * γ := by
    unfold pV; rw [hcard_A, hcard_I, ← sub_div]
    have : (((L + u + v : ℕ) : ℝ) - (L : ℝ)) ≤ 2 * (w : ℝ) + 2 := by
      have hu' : (u : ℝ) ≤ w := by exact_mod_cast hu_lt.le
      have hv' : (v : ℝ) ≤ w := by exact_mod_cast hv_lt.le
      push_cast; linarith
    exact (div_le_div_of_nonneg_right this hVpos.le).trans h2w_bd
  linarith

private lemma arc_inner_diff_le {l r : ℕ} {π : Perm (Tor l)} {z3 : Tor l} {C : Finset (Tor l)}
    {m i n w s L u v : ℕ} {γ : ℝ}
    (hC_mem : C ∈ univ.image (cycSet π)) (hi : i < m)
    (hn : n = C.card) (hn_eq : n = (cycSet π (cycBase C)).card)
    (hper : (π ^ n) (cycBase C) = cycBase C)
    (hs : s = (i * n) / m) (hL : L = ((i + 1) * n) / m - s)
    (hI_eq : cycArc π C m i = (Finset.Icc 1 L).image (fun d => (π ^ (s + n - 1 + d)) (cycBase C)))
    (hL_2w : L + 2 * w + 1 < n) (hL_gt_2w : 2 * w + 2 < L)
    (h2w_bd : (2 * (w : ℝ) + 2) / (Vol l : ℝ) ≤ 4 * γ)
    (hu_lt : u < w) (hv_lt : v < w) :
    let A' := arc π ((π ^ (s + n - 1 + u)) (cycBase C)) ((π ^ (s + n - 1 + L - v)) (cycBase C))
    pV (cycArc π C m i) - pB (r := r) z3 (cycArc π C m i) ≤ (pV A' - pB (r := r) z3 A') + 4 * γ := by
  intro A'
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hA_eq : A' = (Finset.Icc 1 (L - u - v)).image (fun d => (π ^ (s + n - 1 + u + d)) (cycBase C)) := by
    dsimp only [A']
    rw [show s + n - 1 + L - v = (s + n - 1 + u) + (L - u - v) by omega]
    exact arc_eq_Icc_image hn_eq hper _ _ (by omega) (by omega)
  have hsub : A' ⊆ cycArc π C m i := by
    rw [hI_eq, hA_eq]; intro y hy; obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
    have hdm := mem_Icc.mp hd
    exact mem_image.mpr ⟨d + u, mem_Icc.mpr ⟨by omega, by omega⟩, by congr 2; omega⟩
  have hcard_A : A'.card = L - u - v := by
    rw [hA_eq, Finset.card_image_of_injOn]
    · simp
    · intro d1 hd1 d2 hd2 heq
      dsimp only at heq
      have h1 := mem_Icc.mp hd1; have h2 := mem_Icc.mp hd2
      have hmod := pow_period_mod hper
      have hi' : (s + n - 1 + u + d1) % n = (s + n - 1 + u + d2) % n := pow_inj_on_cyc
        (x0 := cycBase C) (a := (s + n - 1 + u + d1) % n) (b := (s + n - 1 + u + d2) % n)
        (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
        (by rw [← hn_eq]; exact Nat.mod_lt _ (by omega))
        (by rw [← hmod, ← hmod, heq])
      have hme2 : d1 ≡ d2 [MOD n] := Nat.ModEq.add_left_cancel' (s + n - 1 + u) hi'
      change d1 % n = d2 % n at hme2
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hme2
  have hcard_I : (cycArc π C m i).card = L := by rw [card_cycArc hC_mem hi, ← hn, ← hs, ← hL]
  have hpB_le : pB (r := r) z3 A' ≤ pB (r := r) z3 (cycArc π C m i) := by
    unfold pB; exact div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hsub)) (by positivity)
  have hpV_diff : pV (cycArc π C m i) - pV A' ≤ 4 * γ := by
    unfold pV; rw [hcard_A, hcard_I, ← sub_div]
    have : ((L : ℝ) - ((L - u - v : ℕ) : ℝ)) ≤ 2 * (w : ℝ) + 2 := by
      have hu' : (u : ℝ) ≤ w := by exact_mod_cast hu_lt.le
      have hv' : (v : ℝ) ≤ w := by exact_mod_cast hv_lt.le
      have hsub' : ((L - u - v : ℕ) : ℝ) = (L : ℝ) - (u : ℝ) - (v : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      linarith
    exact (div_le_div_of_nonneg_right this hVpos.le).trans h2w_bd
  linarith

private lemma arc_avg_sq_le {l r w : ℕ} {π : Perm (Tor l)} {z3 : Tor l} {C : Finset (Tor l)} {γ : ℝ}
    (hC_mem : C ∈ univ.image (cycSet π)) (hγ_pos : 0 < γ) (hw_pos : 1 ≤ w)
    (hw_lo : γ * (Vol l : ℝ) / 2 ≤ (w : ℝ))
    (f1 f2 : ℕ → Tor l)
    (hf1 : ∀ u ∈ Finset.range w, f1 u ∈ C) (hf2 : ∀ v ∈ Finset.range w, f2 v ∈ C)
    (hi1 : Set.InjOn f1 (Finset.range w)) (hi2 : Set.InjOn f2 (Finset.range w)) :
    ((w : ℝ) ^ 2)⁻¹ * ∑ u ∈ Finset.range w, ∑ v ∈ Finset.range w,
      (pB (r := r) z3 (arc π (f1 u) (f2 v)) - pV (arc π (f1 u) (f2 v))) ^ 2 ≤
    (4 / γ ^ 2) * arcErr (r := r) z3 π := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hsum_le : ∑ u ∈ Finset.range w, ∑ v ∈ Finset.range w,
      (pB (r := r) z3 (arc π (f1 u) (f2 v)) - pV (arc π (f1 u) (f2 v))) ^ 2 ≤
      ∑ x1 ∈ C, ∑ x2 ∈ C, (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 := by
    have h1 : ∑ u ∈ Finset.range w, ∑ v ∈ Finset.range w,
        (pB (r := r) z3 (arc π (f1 u) (f2 v)) - pV (arc π (f1 u) (f2 v))) ^ 2 =
        ∑ x1 ∈ (Finset.range w).image f1, ∑ v ∈ Finset.range w,
          (pB (r := r) z3 (arc π x1 (f2 v)) - pV (arc π x1 (f2 v))) ^ 2 :=
      (Finset.sum_image (g := f1)
        (f := fun x1 => ∑ v ∈ Finset.range w,
          (pB (r := r) z3 (arc π x1 (f2 v)) - pV (arc π x1 (f2 v))) ^ 2) hi1).symm
    rw [h1]
    calc ∑ x1 ∈ (Finset.range w).image f1, ∑ v ∈ Finset.range w,
            (pB (r := r) z3 (arc π x1 (f2 v)) - pV (arc π x1 (f2 v))) ^ 2
        ≤ ∑ x1 ∈ (Finset.range w).image f1, ∑ x2 ∈ C,
            (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 :=
          Finset.sum_le_sum fun x1 _ => by
            have h2 := (Finset.sum_image (g := f2)
              (f := fun x2 => (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2) hi2).symm
            rw [h2]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hf2) fun _ _ _ => sq_nonneg _
      _ ≤ ∑ x1 ∈ C, ∑ x2 ∈ C, (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hf1) fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC_le_err : ∑ x1 ∈ C, ∑ x2 ∈ C, (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 ≤
      (Vol l : ℝ) ^ 2 * arcErr (r := r) z3 π := by
    have hs := Finset.single_le_sum (s := univ.image (cycSet π))
      (f := fun C' => (Vol l : ℝ) ^ (-2 : ℤ) * ∑ x1 ∈ C', ∑ x2 ∈ C',
        (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2)
      (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)) hC_mem
    have hV2 : (Vol l : ℝ) ^ 2 * (Vol l : ℝ) ^ (-2 : ℤ) = 1 := by
      rw [r_zpow_neg, zpow_two, ← sq, mul_inv_cancel₀ (pow_pos hVpos 2).ne']
    have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg (Vol l : ℝ))
    rw [← mul_assoc, hV2, one_mul] at hmul; exact hmul
  have hw2_ge : γ ^ 2 * (Vol l : ℝ) ^ 2 / 4 ≤ (w : ℝ) ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity) hw_lo 2
    calc γ ^ 2 * (Vol l : ℝ) ^ 2 / 4 = (γ * (Vol l : ℝ) / 2) ^ 2 := by ring
      _ ≤ (w : ℝ) ^ 2 := hp
  have hw2_pos : 0 < (w : ℝ) ^ 2 := pow_pos (by exact_mod_cast hw_pos) 2
  have hinv_le : ((w : ℝ) ^ 2)⁻¹ * (Vol l : ℝ) ^ 2 ≤ 4 / γ ^ 2 := by
    rw [inv_mul_eq_div, div_le_div_iff₀ hw2_pos (sq_pos_of_pos hγ_pos)]; linarith
  have herr_nn : 0 ≤ arcErr (r := r) z3 π :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ((w : ℝ) ^ 2)⁻¹ * ∑ u ∈ Finset.range w, ∑ v ∈ Finset.range w,
          (pB (r := r) z3 (arc π (f1 u) (f2 v)) - pV (arc π (f1 u) (f2 v))) ^ 2
      ≤ ((w : ℝ) ^ 2)⁻¹ * ((Vol l : ℝ) ^ 2 * arcErr (r := r) z3 π) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans hC_le_err) (by positivity)
    _ = (((w : ℝ) ^ 2)⁻¹ * (Vol l : ℝ) ^ 2) * arcErr (r := r) z3 π := by ring
    _ ≤ (4 / γ ^ 2) * arcErr (r := r) z3 π := mul_le_mul_of_nonneg_right hinv_le herr_nn

private lemma sq_le_two_sq_add {d a b c : ℝ} (h1 : d ≤ a + c) (h2 : -d ≤ b + c) :
    d ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 + 8 * c ^ 2 := by
  by_cases hd0 : 0 ≤ d
  · have hstep : d ^ 2 ≤ (a + c) ^ 2 := by
      have : |d| ≤ a + c := by rw [abs_of_nonneg hd0]; exact h1
      nlinarith [sq_abs d, abs_nonneg d]
    nlinarith [sq_nonneg (a - c), sq_nonneg b, sq_nonneg c]
  · have hstep : d ^ 2 ≤ (b + c) ^ 2 := by
      have : |d| ≤ b + c := by rw [abs_of_neg (lt_of_not_ge hd0)]; exact h2
      nlinarith [sq_abs d, abs_nonneg d]
    nlinarith [sq_nonneg (b - c), sq_nonneg a, sq_nonneg c]

private lemma arc_per_I_sq_le {l r w : ℕ} {π : Perm (Tor l)} {z3 : Tor l} {ε γ : ℝ}
    (hε : 0 < ε) (hγ_pos : 0 < γ) (hεV : 32 ≤ ε * (Vol l : ℝ))
    (hw_pos : 1 ≤ w) (hw_lo : γ * (Vol l : ℝ) / 2 ≤ (w : ℝ))
    (hw_le_e : (w : ℝ) ≤ ε * (Vol l : ℝ) / 32)
    (h2w_bd : (2 * (w : ℝ) + 2) / (Vol l : ℝ) ≤ 4 * γ)
    {I : Finset (Tor l)} (hI : I ∈ bigArcs π ε) :
    (pB (r := r) z3 I - pV I) ^ 2 ≤ (16 / γ ^ 2) * arcErr (r := r) z3 π + 8 * (4 * γ) ^ 2 := by
  obtain ⟨C, hCH, hI_in⟩ := mem_biUnion.mp hI
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hI_in
  have hi_lt : i < arcCount (Vol l) ε C.card := mem_range.mp hi
  set m := arcCount (Vol l) ε C.card
  set n := C.card
  have hn_ge : ε * (Vol l : ℝ) ≤ (n : ℝ) := (mem_filter.mp hCH).2
  have hC_mem : C ∈ univ.image (cycSet π) := (mem_filter.mp hCH).1
  obtain ⟨x_rep, _, hx_rep⟩ := mem_image.mp hC_mem
  have hne : C.Nonempty := ⟨x_rep, hx_rep ▸ (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
  have hC_eq : C = cycSet π (cycBase C) := by
    rw [← hx_rep]
    exact cycSet_eq_of_sameCycle ((mem_cycSet π x_rep (cycBase (cycSet π x_rep))).mp
      (cycBase_mem (hx_rep.symm ▸ hne)))
  have hn_eq : n = (cycSet π (cycBase C)).card := by change C.card = _; congr 1
  have hper : (π ^ n) (cycBase C) = cycBase C := by
    have hc : n = Function.minimalPeriod π (cycBase C) := by rw [hn_eq, card_cycSet]
    rw [hc]
    exact (congrFun (Perm.coe_pow π _) (cycBase C)).trans (Function.isPeriodicPt_minimalPeriod π (cycBase C))
  have hpow_cyc : ∀ t : ℕ, (π ^ t) (cycBase C) ∈ C := fun t => by
    have hmem : (π ^ t) (cycBase C) ∈ cycSet π (cycBase C) := (mem_cycSet π (cycBase C) _).mpr ⟨t, by simp⟩
    exact (congrArg (fun S : Finset (Tor l) => (π ^ t) (cycBase C) ∈ S) hC_eq).mpr hmem
  set s := (i * n) / m
  set L := ((i + 1) * n) / m - s
  obtain ⟨hL_lo, hL_hi⟩ := cycArc_bounds hε (vol_pos l) (by linarith) hn_ge rfl hi_lt
  change ε * (Vol l : ℝ) / 4 ≤ (L : ℝ) at hL_lo
  change (L : ℝ) ≤ 7 * ε * (Vol l : ℝ) / 8 at hL_hi
  have hse : s + L = ((i + 1) * n) / m := by
    have := Nat.div_le_div_right (c := m) (show i * n ≤ (i + 1) * n by nlinarith)
    omega
  have hL_2w : L + 2 * w + 1 < n := by
    have hR : ((L + 2 * w + 1 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hL_gt_2w : 2 * w + 2 < L := by
    have hR : ((2 * w + 2 : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hL_pos : 0 < L := by omega
  have hn_pos : 0 < n := by omega
  have hI_eq : cycArc π C m i = (Finset.Icc 1 L).image (fun d => (π ^ (s + n - 1 + d)) (cycBase C)) :=
    cycArc_eq_Icc_image rfl hn_pos hper hse
  have hw2_pos : (0 : ℝ) < (w : ℝ) ^ 2 := pow_pos (by exact_mod_cast hw_pos) 2
  set d_val : ℝ := pB (r := r) z3 (cycArc π C m i) - pV (cycArc π C m i)
  set f1_out : ℕ → Tor l := fun u => (π ^ (s + n - 1 - u)) (cycBase C)
  set f2_out : ℕ → Tor l := fun v => (π ^ (s + n - 1 + L + v)) (cycBase C)
  set f1_in : ℕ → Tor l := fun u => (π ^ (s + n - 1 + u)) (cycBase C)
  set f2_in : ℕ → Tor l := fun v => (π ^ (s + n - 1 + L - v)) (cycBase C)
  have hsq_pt : ∀ u ∈ Finset.range w, ∀ v ∈ Finset.range w,
      d_val ^ 2 ≤
      2 * (pB (r := r) z3 (arc π (f1_out u) (f2_out v)) - pV (arc π (f1_out u) (f2_out v))) ^ 2 +
      2 * (pB (r := r) z3 (arc π (f1_in u) (f2_in v)) - pV (arc π (f1_in u) (f2_in v))) ^ 2 +
      8 * (4 * γ) ^ 2 := fun u hu v hv => by
    have hu_lt := mem_range.mp hu; have hv_lt := mem_range.mp hv
    have ho := arc_outer_diff_le (r := r) (z3 := z3) hC_mem hi_lt rfl hn_eq hper rfl rfl hI_eq hL_pos hL_2w h2w_bd hu_lt hv_lt
    have hi' := arc_inner_diff_le (r := r) (z3 := z3) hC_mem hi_lt rfl hn_eq hper rfl rfl hI_eq hL_2w hL_gt_2w h2w_bd hu_lt hv_lt
    have hsq := sq_le_two_sq_add (d := d_val)
      (a := pB (r := r) z3 (arc π (f1_out u) (f2_out v)) - pV (arc π (f1_out u) (f2_out v)))
      (b := pV (arc π (f1_in u) (f2_in v)) - pB (r := r) z3 (arc π (f1_in u) (f2_in v)))
      (c := 4 * γ) ho (by linarith)
    have hbsq : (pV (arc π (f1_in u) (f2_in v)) - pB (r := r) z3 (arc π (f1_in u) (f2_in v))) ^ 2 =
        (pB (r := r) z3 (arc π (f1_in u) (f2_in v)) - pV (arc π (f1_in u) (f2_in v))) ^ 2 := by ring
    linarith
  have hsum_ineq := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hsq_pt u hu v hv)
    (inv_nonneg.mpr hw2_pos.le)
  have hwn : w ≤ n := by omega
  have hwa1 : w ≤ s + n - 1 :=
    Nat.le_sub_one_of_lt (lt_of_lt_of_le (show w < n by omega) (Nat.le_add_left n s))
  have hwa2 : w ≤ s + n - 1 + L := le_trans hwa1 (Nat.le_add_right _ L)
  have hS_out := arc_avg_sq_le (r := r) (z3 := z3) hC_mem hγ_pos hw_pos hw_lo f1_out f2_out
    (fun _ _ => hpow_cyc _) (fun _ _ => hpow_cyc _)
    (arc_mod_inj_neg hn_eq hper hwn hwa1)
    (arc_mod_inj_pos hn_eq hper hwn)
  have hS_in := arc_avg_sq_le (r := r) (z3 := z3) hC_mem hγ_pos hw_pos hw_lo f1_in f2_in
    (fun _ _ => hpow_cyc _) (fun _ _ => hpow_cyc _)
    (arc_mod_inj_pos hn_eq hper hwn)
    (arc_mod_inj_neg hn_eq hper hwn hwa2)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, mul_add] at hsum_ineq
  have hcancel1 : ((w : ℝ) ^ 2)⁻¹ * ((w : ℝ) * ((w : ℝ) * d_val ^ 2)) = d_val ^ 2 := by field_simp
  have hcancel2 : ((w : ℝ) ^ 2)⁻¹ * ((w : ℝ) * ((w : ℝ) * (8 * (4 * γ) ^ 2))) = 8 * (4 * γ) ^ 2 := by field_simp
  rw [hcancel1, hcancel2] at hsum_ineq
  have hr1 : ∀ x : ℝ, ((w : ℝ) ^ 2)⁻¹ * (2 * x) = 2 * (((w : ℝ) ^ 2)⁻¹ * x) := fun _ => by ring
  rw [hr1, hr1] at hsum_ineq
  have hcomb : 2 * ((4 / γ ^ 2) * arcErr (r := r) z3 π) + 2 * ((4 / γ ^ 2) * arcErr (r := r) z3 π) =
      (16 / γ ^ 2) * arcErr (r := r) z3 π := by ring
  linarith [hS_out, hS_in, hcomb]

lemma arc_partition_Z9 {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l,
        ∑ I ∈ bigArcs π ε, (pB (r := r) z3 I - pV I) ^ 2) < α := by
  set γ : ℝ := min (ε / 32) (Real.sqrt (α * ε / 1024))
  have hγ_pos : 0 < γ := lt_min (by linarith) (by positivity)
  have hγ_sq : (16 / ε) * (4 * γ) ^ 2 ≤ α / 4 := by
    have h1 : γ ≤ Real.sqrt (α * ε / 1024) := min_le_right _ _
    have h2 : γ ^ 2 ≤ α * ε / 1024 := by
      have := pow_le_pow_left₀ hγ_pos.le h1 2; rwa [Real.sq_sqrt (by positivity)] at this
    calc (16 / ε) * (4 * γ) ^ 2 = (256 / ε) * γ ^ 2 := by ring
      _ ≤ (256 / ε) * (α * ε / 1024) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = α / 4 := by field_simp; ring
  set ε_arc : ℝ := α * ε * γ ^ 2 / 256
  obtain ⟨r₀, hr₀⟩ := arc_equidist hβ hm hm_pos hsat (ε := ε_arc) (by positivity)
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨j1, hj1⟩ := hr₀ r hr
  set jV : ℕ := Nat.ceil (32 / min ε γ) + 1
  refine ⟨max j1 jV, fun j hj => ?_⟩
  dsimp only
  set l := 2 * j + 1
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hmin_pos : 0 < min ε γ := lt_min hε hγ_pos
  have hV_ge : 32 ≤ min ε γ * (Vol l : ℝ) := by
    have h1 : Nat.ceil (32 / min ε γ) ≤ j := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hj)
    have h2 := Nat.le_ceil (32 / min ε γ)
    have h3 : (Nat.ceil (32 / min ε γ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h1
    have hVj : (j : ℝ) ≤ (Vol l : ℝ) := by
      unfold Vol; exact_mod_cast (by nlinarith [sq_nonneg j] : j ≤ (2 * j + 4) ^ 3)
    have h4 : 32 / min ε γ ≤ (Vol l : ℝ) := h2.trans (h3.trans hVj)
    have := (div_le_iff₀ hmin_pos).mp h4; linarith
  have hεV : 32 ≤ ε * (Vol l : ℝ) := hV_ge.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hVpos.le)
  have hγV : 32 ≤ γ * (Vol l : ℝ) := hV_ge.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hVpos.le)
  set w : ℕ := Nat.floor (γ * (Vol l : ℝ))
  have hw_lo : γ * (Vol l : ℝ) / 2 ≤ (w : ℝ) := by
    have h1 := Nat.lt_floor_add_one (γ * (Vol l : ℝ))
    linarith
  have hw_hi : (w : ℝ) ≤ γ * (Vol l : ℝ) := Nat.floor_le (by positivity)
  have hw_pos : 1 ≤ w := by
    have : (1 : ℝ) ≤ (w : ℝ) := by linarith
    exact_mod_cast this
  have hw_le_e : (w : ℝ) ≤ ε * (Vol l : ℝ) / 32 := by
    have hγe : γ ≤ ε / 32 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hγe hVpos.le]
  have h2w_bd : (2 * (w : ℝ) + 2) / (Vol l : ℝ) ≤ 4 * γ := by
    rw [div_le_iff₀ hVpos]; linarith
  have hpt : ∀ π : Perm (Tor l), ∀ z3 : Tor l,
      ∑ I ∈ bigArcs π ε, (pB (r := r) z3 I - pV I) ^ 2 ≤
      (32 / (ε * γ ^ 2)) * arcErr (r := r) z3 π + (16 / ε) * (4 * γ) ^ 2 := by
    intro π z3
    calc ∑ I ∈ bigArcs π ε, (pB (r := r) z3 I - pV I) ^ 2
        ≤ ∑ _I ∈ bigArcs π ε, ((16 / γ ^ 2) * arcErr (r := r) z3 π + 8 * (4 * γ) ^ 2) :=
          Finset.sum_le_sum fun I hI =>
            arc_per_I_sq_le hε hγ_pos hεV hw_pos hw_lo hw_le_e h2w_bd hI
      _ = ((bigArcs π ε).card : ℝ) * ((16 / γ ^ 2) * arcErr (r := r) z3 π + 8 * (4 * γ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 / ε) * ((16 / γ ^ 2) * arcErr (r := r) z3 π + 8 * (4 * γ) ^ 2) :=
          mul_le_mul_of_nonneg_right (card_bigArcs_le hε) (add_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))) (by positivity))
      _ = (32 / (ε * γ ^ 2)) * arcErr (r := r) z3 π + (16 / ε) * (4 * γ) ^ 2 := by ring
  have hav_le : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l,
        ∑ I ∈ bigArcs π ε, (pB (r := r) z3 I - pV I) ^ 2) ≤
      (32 / (ε * γ ^ 2)) * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, arcErr (r := r) z3 π) +
      (16 / ε) * (4 * γ) ^ 2 := by
    simp_rw [av_eq_sum_prob]
    calc _ ≤ ∑ π : Perm (Tor l), prob l β π * ((32 / (ε * γ ^ 2)) *
            ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, arcErr (r := r) z3 π) + (16 / ε) * (4 * γ) ^ 2) :=
          Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (by
            have hsum := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (s := (univ : Finset (Tor l))) fun z3 _ => hpt π z3)
              (by positivity : (0 : ℝ) ≤ (Vol l : ℝ)⁻¹)
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ,
              card_tor l, nsmul_eq_mul, mul_add] at hsum
            rw [show (Vol l : ℝ)⁻¹ * (16 / ε * ((Vol l : ℝ) * (4 * γ) ^ 2)) = 16 / ε * (4 * γ) ^ 2 by
              field_simp] at hsum
            linarith) (prob_nonneg hβ.le π)
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, prob_sum_one hβ.le, one_mul]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := hj1 j (le_trans (le_max_left _ _) hj)
  have hmul : (32 / (ε * γ ^ 2)) * ε_arc = α / 8 := by dsimp only [ε_arc]; field_simp; ring
  have h2 := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 32 / (ε * γ ^ 2) by positivity)
  linarith

end MassAndArcs4

end FerroODCM
end
