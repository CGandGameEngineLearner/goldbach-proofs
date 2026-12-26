import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.BlockLaws

noncomputable section
namespace BH01
open Finset
open scoped Classical

private theorem arith_prod_factor {n : ℕ} (hn : n ≠ 0) :
    (∏ i : Fin (n-1), (i.val+2) ^ n.factorization (i.val+2)) = n := by
  let g : Fin (n-1) → ℕ := fun i => i.val+2
  have hg : Set.InjOn g (↑(univ : Finset (Fin (n-1)))) := by
    intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  have hsub : n.primeFactors ⊆ univ.image g := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpn := Nat.le_of_mem_primeFactors hp
    refine mem_image.mpr ⟨⟨p-2,by omega⟩,mem_univ _,?_⟩
    exact Nat.sub_add_cancel hp2
  calc
    _ = ∏ p ∈ univ.image g, p ^ n.factorization p :=
      (prod_image (f := fun p => p ^ n.factorization p) hg).symm
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      symm
      refine prod_subset hsub ?_
      intro p _ hp
      have h : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [h,pow_zero]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem arith_coord {n : ℕ} (f : Fin (n-1) → Fin (n+1))
    (hf : (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n)
    (hp : ∀ i, (f i).val ≠ 0 → Nat.Prime (i.val+2))
    (i : Fin (n-1)) : n.factorization (i.val+2) = (f i).val := by
  let v := fun j : Fin (n-1) => (j.val+2)^(f j).val
  have hne : ∀ j ∈ (univ : Finset (Fin (n-1))), v j ≠ 0 := by
    intro j _
    unfold v
    positivity
  calc
    _ = (∏ j, v j).factorization (i.val+2) := by rw [show (∏ j, v j) = n from hf]
    _ = ∑ j, (v j).factorization (i.val+2) := Nat.factorization_prod_apply hne
    _ = (v i).factorization (i.val+2) := by
      refine sum_eq_single_of_mem i (mem_univ _) ?_
      intro j _ hji
      by_cases hz : (f j).val = 0
      · simp [v,hz]
      have h : j.val+2 ≠ i.val+2 := fun h => hji (Fin.ext (Nat.add_right_cancel h))
      have hpj := hp j hz
      unfold v
      rw [hpj.factorization_pow, Finsupp.single_apply, ite_eq_right h]
    _ = (f i).val := by
      by_cases hz : (f i).val = 0
      · simp [v,hz]
      exact Nat.factorization_pow_self (hp i hz)

theorem arith_cell {B : Blocks} {i p : ℕ} (hp : p ∈ cell B i) :
    p.Prime ∧ B.y i ≤ p ∧ p < B.y (i+1) := by
  exact ⟨(mem_filter.mp hp).2, mem_Ico.mp (mem_filter.mp hp).1⟩

theorem arith_cell_le {B : Blocks} {i p : ℕ} (hp : p ∈ cell B i) : i ≤ p :=
  (B.mono.id_le i).trans (arith_cell hp).2.1

theorem arith_cell_ne {B : Blocks} {i j p q : ℕ}
    (hi : p ∈ cell B i) (hj : q ∈ cell B j) (hne : i ≠ j) : p ≠ q := by
  obtain ⟨_,ha,hb⟩ := arith_cell hi
  obtain ⟨_,hc,hd⟩ := arith_cell hj
  rcases lt_or_gt_of_ne hne with h|h
  · exact (hb.trans_le ((B.mono.monotone h).trans hc)).ne
  · exact (hd.trans_le ((B.mono.monotone h).trans ha)).ne'

theorem count_deletion {B : Blocks} {z : ℕ → ℕ} (h : Valid B z) (n : ℕ)
    (hn : 0 < n) :
    count (deletion z) n = if ∀ j, ¬z j ∣ n then 1 else 0 := by
  rw [count, ite_eq_right hn.ne']
  by_cases hgood : ∀ j, ¬z j ∣ n
  · rw [ite_eq_left hgood, card_eq_one_iff_existsUnique]
    let f : Fin (n-1) → Fin (n+1) := fun i =>
      ⟨n.factorization (i.val+2), Nat.lt_succ_of_le (Nat.factorization_lt _ hn.ne').le⟩
    refine ⟨f, mem_filter.mpr ⟨mem_univ _,arith_prod_factor hn.ne',?_⟩,?_⟩
    · intro i hi
      have hp : Nat.Prime (i.val+2) := by
        by_contra he
        exact hi (Nat.factorization_eq_zero_of_not_prime n he)
      simp only [deletion, decide_eq_true_eq]
      refine ⟨hp, fun j hj => ?_⟩
      exact hi (Nat.factorization_eq_zero_of_not_dvd (hj.symm ▸ hgood j))
    · intro g hg
      obtain ⟨_,hv,ha⟩ := mem_filter.mp hg
      have hp : ∀ i, (g i).val ≠ 0 → Nat.Prime (i.val+2) := by
        intro i hi
        exact (of_decide_eq_true (ha i hi)).1
      funext i
      exact Fin.ext (arith_coord g hv hp i).symm
  · rw [ite_eq_right hgood, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨_, hv, ha⟩ := mem_filter.mp hf
    apply hgood
    intro j hj
    have hp := (arith_cell (h j)).1
    rw [← hv, hp.prime.dvd_finsetProd_iff] at hj
    obtain ⟨i,_,hi⟩ := hj
    have hne : (f i).val ≠ 0 := by
      intro he
      rw [he,pow_zero] at hi
      exact hp.not_dvd_one hi
    have ha' := of_decide_eq_true (ha i hne)
    have he := (Nat.dvd_prime_two_le ha'.1 hp.two_le).mp (hp.dvd_of_dvd_pow hi)
    exact ha'.2 j he.symm

theorem count_deletion_prod {B : Blocks} {z : ℕ → ℕ} (h : Valid B z) (n : ℕ)
    (hn : 0 < n) :
    (count (deletion z) n : ℝ) = ∏ j ∈ range (n+1), (if z j ∣ n then (0:ℝ) else 1) := by
  rw [count_deletion h n hn]
  by_cases hgood : ∀ j, ¬z j ∣ n
  · rw [ite_eq_left hgood, Nat.cast_one]
    exact (prod_eq_one (fun j _ => ite_eq_right (hgood j))).symm
  · rw [ite_eq_right hgood, Nat.cast_zero]
    push Not at hgood
    obtain ⟨j,hj⟩ := hgood
    have hm := (arith_cell_le (h j)).trans (Nat.le_of_dvd hn hj)
    symm
    apply prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le hm))
    exact ite_eq_left hj

end BH01
end

noncomputable section
namespace BH01
open Finset
open scoped Classical

/-- A factorization is indexed by the values of its generators. -/
def ctValue (e : ℕ →₀ ℕ) : ℕ := e.prod (fun i k => i^k)

def ctAllowed (P : ℕ → Bool) (e : ℕ →₀ ℕ) : Prop :=
  ∀ i, e i ≠ 0 → 2 ≤ i ∧ P i = true

private def ctIdx (n : ℕ) : Fin (n-1) ↪ ℕ :=
  ⟨fun i => i.val+2, fun _ _ he => Fin.ext (Nat.add_right_cancel he)⟩

private def ctLift {n : ℕ} (f : Fin (n-1) → Fin (n+1)) : ℕ →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm (fun i => (f i).val)).embDomain (ctIdx n)

private lemma ctLift_at {n : ℕ} (f : Fin (n-1) → Fin (n+1)) (i : Fin (n-1)) :
    ctLift f (ctIdx n i) = (f i).val :=
  Finsupp.embDomain_apply_self (ctIdx n) _ i

private lemma ctLift_off {n : ℕ} (f : Fin (n-1) → Fin (n+1)) {r : ℕ}
    (hr : r ∉ Set.range (ctIdx n)) : ctLift f r = 0 :=
  Finsupp.embDomain_of_notMem_range (ctIdx n) _ r hr

private lemma ctLift_inj (n : ℕ) : Function.Injective (ctLift (n := n)) := by
  intro f g h
  funext i
  apply Fin.ext
  rw [← ctLift_at f i, ← ctLift_at g i, h]

private lemma ctLift_value {n : ℕ} (f : Fin (n-1) → Fin (n+1)) :
    ctValue (ctLift f) = ∏ i : Fin (n-1), (i.val+2)^(f i).val := by
  unfold ctValue ctLift
  rw [Finsupp.prod_embDomain, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

def ctSet (P : ℕ → Bool) (n : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).image (ctLift (n := n))

variable {P Q : ℕ → Bool} {n m : ℕ} {e : ℕ →₀ ℕ}

theorem ctValue_pos (ha : ctAllowed P e) : 0 < ctValue e := by
  unfold ctValue Finsupp.prod
  apply Finset.prod_pos
  intro i hi
  have h2 := (ha i (Finsupp.mem_support_iff.mp hi)).1
  exact pow_pos (by omega) _

/-- Bounds that allow the exponent array to be truncated exactly. -/
theorem ct_index_bounds (ha : ctAllowed P e) (hv : ctValue e = n)
    (i : ℕ) (hne : e i ≠ 0) : i ≤ n ∧ e i < n := by
  have h2 := (ha i hne).1
  have hpos := ctValue_pos ha
  have hdiv : i^(e i) ∣ ctValue e :=
    Finset.dvd_prod_of_mem (fun j => j^(e j)) (Finsupp.mem_support_iff.mpr hne)
  have hm := (Nat.le_of_dvd hpos hdiv).trans_eq hv
  exact ⟨(Nat.le_self_pow hne i).trans hm, (Nat.lt_pow_self h2).trans_le hm⟩

private lemma ct_restrict (ha : ctAllowed P e) (hv : ctValue e = n) :
    ∃ f : Fin (n-1) → Fin (n+1), ctLift f = e := by
  have hb : ∀ i, e i < n+1 := by
    intro i
    by_cases h : e i = 0
    · omega
    · exact (ct_index_bounds ha hv i h).2.trans (Nat.lt_succ_self _)
  let f : Fin (n-1) → Fin (n+1) := fun i => ⟨e (ctIdx n i), hb _⟩
  refine ⟨f, Finsupp.ext ?_⟩
  intro i
  by_cases hmem : i ∈ Set.range (ctIdx n)
  · obtain ⟨j,rfl⟩ := hmem
    exact ctLift_at f j
  · rw [ctLift_off f hmem]
    by_contra hbad
    have h2 := (ha i (Ne.symm hbad)).1
    have hi := (ct_index_bounds ha hv i (Ne.symm hbad)).1
    apply hmem
    exact ⟨⟨i-2, by omega⟩, Nat.sub_add_cancel h2⟩

theorem mem_ctSet : e ∈ ctSet P n ↔ ctValue e = n ∧ ctAllowed P e := by
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨hv,ha⟩ := (mem_filter.mp hf).2
    refine ⟨(ctLift_value f).trans hv, ?_⟩
    intro i hi
    by_cases hmem : i ∈ Set.range (ctIdx n)
    · obtain ⟨j,rfl⟩ := hmem
      rw [ctLift_at] at hi
      exact ⟨Nat.le_add_left 2 j.val, ha j hi⟩
    · exact (hi (ctLift_off f hmem)).elim
  · rintro ⟨hv,ha⟩
    obtain ⟨f,rfl⟩ := ct_restrict ha hv
    refine mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩
    · exact (ctLift_value f).symm.trans hv
    · intro i hi
      exact (ha (ctIdx n i) (by rw [ctLift_at]; exact hi)).2

theorem card_ctSet (P : ℕ → Bool) (n : ℕ) : (ctSet P n).card = count P n := by
  by_cases h : n = 0
  · rw [count, ite_eq_left h, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hv,ha⟩ := mem_ctSet.mp he
    exact (ctValue_pos ha).ne' (hv.trans h)
  · rw [count, ite_eq_right h, ctSet, card_image_of_injective _ (ctLift_inj n)]

/-- All allowed products up to a real cutoff, recorded by their exponent arrays. -/
def ctAll (P : ℕ → Bool) (x : ℝ) : Finset (ℕ →₀ ℕ) :=
  (Icc 1 ⌊x⌋₊).biUnion (ctSet P)

variable {x : ℝ}

theorem mem_ctAll : e ∈ ctAll P x ↔ ctAllowed P e ∧ (ctValue e : ℝ) ≤ x := by
  constructor
  · intro he
    obtain ⟨n,hn,hem⟩ := mem_biUnion.mp he
    obtain ⟨hv,ha⟩ := mem_ctSet.mp hem
    refine ⟨ha,(Nat.le_floor_iff' (ctValue_pos ha).ne').mp ?_⟩
    rw [hv]
    exact (mem_Icc.mp hn).2
  · rintro ⟨ha,hx⟩
    have hp := ctValue_pos ha
    exact mem_biUnion.mpr ⟨ctValue e,mem_Icc.mpr ⟨hp,(Nat.le_floor_iff' hp.ne').mpr hx⟩,
      mem_ctSet.mpr ⟨rfl,ha⟩⟩

theorem ct_total (P : ℕ → Bool) (x : ℝ) : total P x = ((ctAll P x).card : ℝ) := by
  have hd : (↑(Icc 1 ⌊x⌋₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint (ctSet P) := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro e hi hj
    exact hne ((mem_ctSet.mp hi).1.symm.trans (mem_ctSet.mp hj).1)
  unfold total ctAll
  rw [card_biUnion hd, Nat.cast_sum]
  simp only [card_ctSet]

private lemma ctValue_succ (e : ℕ →₀ ℕ) (m : ℕ) :
    ctValue (e + Finsupp.single m 1) = ctValue e * m := by
  unfold ctValue
  rw [Finsupp.prod_add_index' (fun i => pow_zero i) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (pow_zero m), pow_one]

private lemma ct_succ_mem (hm : 2 ≤ m) (hq : Q m = true) :
    e + Finsupp.single m 1 ∈ ctAll Q x ↔ e ∈ ctAll Q (x/m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [mem_ctAll, mem_ctAll, ctValue_succ, Nat.cast_mul, le_div_iff₀ hm']
  apply and_congr_left
  intro _
  constructor
  · intro h i hi
    apply h i
    rw [Finsupp.add_apply]
    omega
  · intro h i hi
    by_cases hne : i = m
    · exact hne.symm ▸ And.intro hm hq
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, Nat.add_zero] at hi
      exact h i hi

private lemma ct_omit_mem (hp : P m = false) (heq : ∀ i : ℕ, i ≠ m → P i = Q i) :
    e ∈ ctAll P x ↔ e ∈ ctAll Q x ∧ e m = 0 := by
  rw [mem_ctAll,mem_ctAll]
  constructor
  · rintro ⟨ha,hx⟩
    have hz : e m = 0 := by
      by_contra hn
      have hm := (ha m hn).2
      rw [hp] at hm
      contradiction
    refine ⟨⟨?_,hx⟩,hz⟩
    intro i hi
    have hne : i ≠ m := fun h => hi (h.symm ▸ hz)
    rw [← heq i hne]
    exact ha i hi
  · rintro ⟨⟨ha,hx⟩,hz⟩
    refine ⟨?_,hx⟩
    intro i hi
    have hne : i ≠ m := fun h => hi (h.symm ▸ hz)
    rw [heq i hne]
    exact ha i hi

private def ctShift (m : ℕ) (e : ℕ →₀ ℕ) := e + Finsupp.single m 1

private lemma ctShift_inj (m : ℕ) : Function.Injective (ctShift m) :=
  fun _ _ h => add_right_cancel h

private lemma ctShift_nonzero (e : ℕ →₀ ℕ) (m : ℕ) : ctShift m e m ≠ 0 := by
  rw [ctShift, Finsupp.add_apply, Finsupp.single_eq_same]
  exact Nat.succ_ne_zero _

private lemma ct_partition (P Q : ℕ → Bool) (m : ℕ) (hm : 2 ≤ m)
    (hp : P m = false) (hq : Q m = true) (heq : ∀ n : ℕ, n ≠ m → P n = Q n)
    (x : ℝ) :
    ctAll Q x = ctAll P x ∪ (ctAll Q (x/m)).image (ctShift m) ∧
    Disjoint (ctAll P x) ((ctAll Q (x/m)).image (ctShift m)) := by
  constructor
  · ext e
    rw [mem_union, ct_omit_mem hp heq]
    constructor
    · intro he
      by_cases hz : e m = 0
      · exact Or.inl ⟨he,hz⟩
      · right
        have hle : Finsupp.single m 1 ≤ e :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
        have hu : e - Finsupp.single m 1 + Finsupp.single m 1 = e :=
          tsub_add_cancel_of_le hle
        refine mem_image.mpr ⟨e - Finsupp.single m 1, (ct_succ_mem hm hq).mp ?_, hu⟩
        rw [hu]
        exact he
    · rintro (⟨he,_⟩ | he)
      · exact he
      · obtain ⟨f,hf,rfl⟩ := mem_image.mp he
        exact (ct_succ_mem hm hq).mpr hf
  · apply disjoint_left.mpr
    intro e he hf
    obtain ⟨f,_,rfl⟩ := mem_image.mp hf
    exact ctShift_nonzero f m ((ct_omit_mem hp heq).mp he).2

theorem total_toggle (P Q : ℕ → Bool) (m : ℕ) (hm : 2 ≤ m) (hp : P m = false)
    (hq : Q m = true) (heq : ∀ n : ℕ, n ≠ m → P n = Q n) (x : ℝ) :
    total Q x - total Q (x/m) = total P x := by
  obtain ⟨hu,hd⟩ := ct_partition P Q m hm hp hq heq x
  rw [ct_total, ct_total, ct_total, hu, card_union_of_disjoint hd,
    card_image_of_injective _ (ctShift_inj m), Nat.cast_add]
  ring

end BH01
end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

theorem arith_cover_bounds (B : Blocks) (i n : ℕ) :
    0 ≤ cover B i n ∧ cover B i n ≤ 1 := by
  unfold cover
  constructor
  · exact sum_nonneg (fun p _ => by split <;> first | exact prob_nonneg B i p | exact le_rfl)
  · apply le_trans _ (prob_mass B i).le
    exact sum_le_sum (fun p _ => by split <;> first | exact le_rfl | exact prob_nonneg B i p)

theorem arith_cmean_bounds (B : Blocks) (I : Finset ℕ) (n : ℕ) :
    0 ≤ cmean B I n ∧ cmean B I n ≤ 1 := by
  have h₀ (i : ℕ) : 0 ≤ 1 - cover B i n := sub_nonneg.mpr (arith_cover_bounds B i n).2
  have h₁ (i : ℕ) : 1 - cover B i n ≤ 1 :=
    sub_le_self _ (arith_cover_bounds B i n).1
  exact ⟨prod_nonneg (fun i _ => h₀ i), prod_le_one₀ (fun i _ => h₀ i) (fun i _ => h₁ i)⟩

theorem arith_bias_bounds (B : Blocks) (i : ℕ) :
    0 ≤ bias B i ∧ bias B i ≤ 1 := by
  unfold bias
  refine ⟨sum_nonneg (fun p _ => div_nonneg (prob_nonneg B i p) (Nat.cast_nonneg _)),?_⟩
  apply le_trans _ (prob_mass B i).le
  exact sum_le_sum (fun p hp => div_le_self (prob_nonneg _ _ _)
    (Nat.one_le_cast.mpr (mem_cell.mp hp).2.pos))

def arithFac (B : Blocks) (I : Finset ℕ) (i : ℕ) :=
  if i ∈ I then (1:ℝ) else 1 - bias B i

theorem arith_fac_bounds (B : Blocks) (I : Finset ℕ) (i : ℕ) :
    0 ≤ arithFac B I i ∧ arithFac B I i ≤ 1 := by
  unfold arithFac
  split
  · exact ⟨zero_le_one, le_rfl⟩
  exact ⟨sub_nonneg.mpr (arith_bias_bounds B i).2, sub_le_self _ (arith_bias_bounds B i).1⟩

theorem arith_slope_prod (B : Blocks) (I : Finset ℕ) :
    HasProd (arithFac B I) (slope B I) := by
  have h := Finset.prod_anti_set_of_le_one₀ (fun i => (arith_fac_bounds B I i).1)
    (fun i => (arith_fac_bounds B I i).2)
  have hb : BddBelow (Set.range (fun s : Finset ℕ => ∏ i ∈ s, arithFac B I i)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,rfl⟩
    exact prod_nonneg fun i _ => (arith_fac_bounds B I i).1
  have hm : Multipliable (arithFac B I) := ⟨_,tendsto_atTop_ciInf h hb⟩
  exact hm.hasProd

theorem arith_slope_bounds (B : Blocks) (I : Finset ℕ) :
    0 ≤ slope B I ∧ slope B I ≤ 1 := by
  have ht : Tendsto (fun s : Finset ℕ => ∏ i ∈ s, arithFac B I i) atTop (𝓝 (slope B I)) :=
    arith_slope_prod B I
  exact ⟨ge_of_tendsto ht (Eventually.of_forall fun _ =>
      prod_nonneg (fun i _ => (arith_fac_bounds B I i).1)),
    le_of_tendsto ht (Eventually.of_forall fun _ =>
      prod_le_one₀ (fun i _ => (arith_fac_bounds B I i).1)
        (fun i _ => (arith_fac_bounds B I i).2))⟩

theorem arith_slope_le (B : Blocks) (I : Finset ℕ) : |slope B I| ≤ 1 := by
  rw [abs_of_nonneg (arith_slope_bounds B I).1]
  exact (arith_slope_bounds B I).2

theorem arith_slope_insert (B : Blocks) (I : Finset ℕ) {i : ℕ} (hi : i ∉ I) :
    slope B I = (1 - bias B i) * slope B (insert i I) := by
  have ht := (arith_slope_prod B I).tendsto_prod_nat
  have ht' := ((arith_slope_prod B (insert i I)).tendsto_prod_nat).const_mul (1 - bias B i)
  refine tendsto_nhds_unique ht (ht'.congr' ?_)
  filter_upwards [eventually_gt_atTop i] with n hn
  have hm := mem_range.mpr hn
  rw [← mul_prod_erase _ _ hm, ← mul_prod_erase _ (arithFac B I) hm]
  have hprod : (∏ j ∈ (range n).erase i, arithFac B (insert i I) j) =
      ∏ j ∈ (range n).erase i, arithFac B I j := by
    refine prod_congr rfl fun j hj => ?_
    simp [arithFac,(mem_erase.mp hj).1]
  rw [hprod]
  simp [arithFac,hi]

theorem E_jump (B : Blocks) (I : Finset ℕ) (x x' : ℝ) (hx : 0 < x) (h : x ≤ x') :
    |E B I x' - E B I x| ≤ (x'-x) + (if ⌊x⌋₊=⌊x'⌋₊ then 0 else 1) := by
  have hle := Nat.floor_mono h
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊x'⌋₊, cmean B I n) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cmean B I n) +
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, cmean B I n) := by
    have hs : Finset.Icc 1 ⌊x'⌋₊ = Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊ := by
      ext n
      simp only [mem_Icc,mem_union,mem_Ioc]
      omega
    rw [hs, sum_union]
    exact disjoint_left.mpr fun n h1 h2 => (not_lt.mpr (mem_Icc.mp h1).2) (mem_Ioc.mp h2).1
  have hpos := sum_nonneg (s:=Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊)
    (fun n _ => (arith_cmean_bounds B I n).1)
  have hmax : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, cmean B I n) ≤
      (⌊x'⌋₊:ℝ) - (⌊x⌋₊:ℝ) := by
    apply le_trans (sum_le_sum (fun n _ => (arith_cmean_bounds B I n).2))
    simp [Nat.card_Ioc, Nat.cast_sub hle]
  have hb := mul_nonneg (arith_slope_bounds B I).1 (sub_nonneg.mpr h)
  have hs := mul_le_of_le_one_left (sub_nonneg.mpr h) (arith_slope_bounds B I).2
  rw [E,E,hsum,abs_le]
  split
  · next he =>
      have hc : (⌊x⌋₊:ℝ) = (⌊x'⌋₊:ℝ) := congrArg Nat.cast he
      constructor <;> linarith only [hmax,hpos,hb,hs,h,hc]
  · constructor <;> linarith only [hmax,hpos,hb,hs,h,Nat.floor_le (hx.trans_le h).le,
      Nat.lt_floor_add_one x]

theorem arith_sum_dvd (f : ℕ → ℝ) {p : ℕ} (hp : 0 < p) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, if p ∣ n then f n else 0) =
      ∑ k ∈ Icc 1 ⌊x/p⌋₊, f (p*k) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun k _ => p*k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have hk0 : 0 < k := hk1
    have hle := (le_div_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ) < p)).mp
      ((Nat.le_floor_iff' hk0.ne').mp hk2)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hk0,Nat.le_floor ?_⟩,dvd_mul_right p k⟩
    rwa [Nat.cast_mul,mul_comm]
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  · intro n hn
    obtain ⟨hn',⟨k,rfl⟩⟩ := mem_filter.mp hn
    have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (show 0 < p*k from (mem_Icc.mp hn').1).ne')
    refine ⟨k,mem_Icc.mpr ⟨hk,Nat.le_floor ?_⟩,rfl⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hp)]
    have hle := (Nat.le_floor_iff' (Nat.mul_pos hp hk).ne').mp (mem_Icc.mp hn').2
    rwa [Nat.cast_mul,mul_comm] at hle

theorem arith_cmean_ext (B : Blocks) (I : Finset ℕ) {n N : ℕ} (hn : 0 < n) (h : n ≤ N) :
    cmean B I n = ∏ j ∈ range (N+1) \ I, (1 - cover B j n) := by
  refine prod_subset (sdiff_subset_sdiff (range_mono (Nat.succ_le_succ h)) (Subset.refl _))
    (fun j hj hj' => ?_)
  rw [cover, sum_eq_zero, sub_zero]
  intro p hp
  exact ite_eq_right fun hd => hj' (mem_sdiff.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ((arith_cell_le hp).trans (Nat.le_of_dvd hn hd))),
      (mem_sdiff.mp hj).2⟩)

theorem arith_dvd_mul_iff {B : Blocks} {i j p r : ℕ} (hp : p ∈ cell B i)
    (hr : r ∈ cell B j) (h : j ≠ i) (k : ℕ) : r ∣ p*k ↔ r ∣ k := by
  have hn : ¬ r ∣ p := fun hd => arith_cell_ne hr hp h
    ((Nat.dvd_prime_two_le (arith_cell hp).1 (arith_cell hr).1.two_le).mp hd)
  rw [(arith_cell hr).1.dvd_mul, or_iff_right hn]

theorem arith_cover_mul {B : Blocks} {i j p : ℕ} (hp : p ∈ cell B i)
    (h : j ≠ i) (k : ℕ) : cover B j (p*k) = cover B j k := by
  unfold cover
  exact sum_congr rfl fun _ hr => if_congr (arith_dvd_mul_iff hp hr h k) rfl rfl

theorem arith_cmean_mul {B : Blocks} {I : Finset ℕ} {i p : ℕ} (hp : p ∈ cell B i)
    (hi : i ∈ I) (k : ℕ) (hk : 0 < k) : cmean B I (p*k) = cmean B I k := by
  rw [arith_cmean_ext B I hk (Nat.le_mul_of_pos_left k (arith_cell hp).1.pos)]
  refine prod_congr rfl fun j hj => ?_
  rw [arith_cover_mul hp (show j ≠ i from fun h => (mem_sdiff.mp hj).2 (h.symm ▸ hi))]

theorem arith_cmean_step (B : Blocks) (I : Finset ℕ) {i : ℕ} (hi : i ∉ I)
    (n : ℕ) (hn : 0 < n) :
    cmean B I n = (1 - cover B i n) * cmean B (insert i I) n := by
  rw [arith_cmean_ext B I hn (le_max_left n i), arith_cmean_ext B (insert i I) hn
    (le_max_left n i)]
  have he : range (max n i+1) \ I =
      insert i (range (max n i+1) \ insert i I) := by
    ext j
    by_cases h : j = i
    · simp [h,hi, Nat.lt_succ_of_le (le_max_right n i)]
    · simp [h]
  rw [he, prod_insert (by simp)]

theorem arith_cmean_sum (B : Blocks) (I : Finset ℕ) {i : ℕ} (hi : i ∉ I) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, cmean B I n) = (∑ n ∈ Icc 1 ⌊x⌋₊, cmean B (insert i I) n) -
      ∑ p ∈ cell B i, prob B i p * ∑ k ∈ Icc 1 ⌊x/p⌋₊, cmean B (insert i I) k := by
  let f := cmean B (insert i I)
  have h1 : (∑ n ∈ Icc 1 ⌊x⌋₊, cmean B I n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, (f n - cover B i n * f n) := by
    refine sum_congr rfl (fun n hn => ?_)
    rw [arith_cmean_step B I hi n (mem_Icc.mp hn).1, sub_mul, one_mul]
  rw [h1, sum_sub_distrib]
  congr 1
  simp only [cover,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun p hp => ?_)
  have he := arith_sum_dvd f (arith_cell hp).1.pos x
  have hf : (∑ k ∈ Icc 1 ⌊x/p⌋₊, cmean B (insert i I) k) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, if p ∣ n then f n else 0 := by
    rw [he]
    exact sum_congr rfl fun k hk =>
      (arith_cmean_mul hp (mem_insert_self i I) k (mem_Icc.mp hk).1).symm
  rw [hf,mul_sum]
  exact sum_congr rfl fun n _ => by split <;> simp

theorem E_insert (B : Blocks) (I : Finset ℕ) {i : ℕ} (hi : i ∉ I)
    (x : ℝ) (_hx : 0 < x) :
    E B (insert i I) x = E B I x + ∑ p ∈ cell B i, prob B i p * E B (insert i I) (x/p) := by
  unfold E
  rw [arith_cmean_sum B I hi, arith_slope_insert B I hi]
  simp only [mul_sub, sum_sub_distrib]
  have h : (∑ p ∈ cell B i, prob B i p * (slope B (insert i I) * (x/p))) =
      bias B i * (slope B (insert i I)*x) := by
    rw [bias,sum_mul]
    exact sum_congr rfl fun p _ => by ring
  rw [h]
  ring

end BH01
end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private def acJump (B : Blocks) (I s : Finset ℕ) (z : ℕ → ℕ) (n : ℕ) :=
  cmean B I n * ∏ j ∈ s, if z j ∣ n then (0:ℝ) else 1

private def acError (B : Blocks) (I s : Finset ℕ) (z : ℕ → ℕ) (x : ℝ) :=
  (∑ n ∈ Icc 1 ⌊x⌋₊, acJump B I s z n) - slope B I * (∏ j ∈ s, (1 - 1/(z j:ℝ))) * x

private theorem acJump_reduce (B : Blocks) (I s : Finset ℕ) {z : ℕ → ℕ} (hz : Valid B z)
    {i : ℕ} (hi : i ∈ I) (hs : i ∉ s) (k : ℕ) (hk : 0 < k) :
    acJump B I s z (z i*k) = acJump B I s z k := by
  rw [acJump, acJump, arith_cmean_mul (hz i) hi k hk]
  refine congrArg (_ * ·) (prod_congr rfl fun j hj => ?_)
  have hne : j ≠ i := fun he => hs (he ▸ hj)
  exact if_congr (arith_dvd_mul_iff (hz i) (hz j) hne k) rfl rfl

private theorem acError_step (B : Blocks) (I s : Finset ℕ) {z : ℕ → ℕ} (hz : Valid B z)
    {i : ℕ} (hi : i ∈ I) (hs : i ∉ s) (x : ℝ) :
    acError B I (insert i s) z x = acError B I s z x - acError B I s z (x/z i) := by
  have hp := (arith_cell (hz i)).1.pos
  have he : (∑ n ∈ Icc 1 ⌊x⌋₊, acJump B I (insert i s) z n) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, acJump B I s z n) -
        ∑ k ∈ Icc 1 ⌊x/z i⌋₊, acJump B I s z k := by
    have h' : (∑ k ∈ Icc 1 ⌊x/z i⌋₊, acJump B I s z k) =
        ∑ k ∈ Icc 1 ⌊x/z i⌋₊, acJump B I s z (z i*k) :=
      sum_congr rfl fun k hk => (acJump_reduce B I s hz hi hs k (mem_Icc.mp hk).1).symm
    rw [h', ← arith_sum_dvd (acJump B I s z) hp, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    unfold acJump
    rw [prod_insert hs]
    split <;> simp
  unfold acError
  rw [he,prod_insert hs]
  ring

private theorem acError_sum (B : Blocks) (I s : Finset ℕ) {z : ℕ → ℕ} (hz : Valid B z)
    (hs : s ⊆ I) (x : ℝ) :
    acError B I s z x = ∑ J ∈ s.powerset, (-1:ℝ)^J.card * E B I (x/(∏ j ∈ J, z j : ℕ)) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [acError,acJump,E]
  | @insert i s hi ih =>
    obtain ⟨hI,hsub⟩ := insert_subset_iff.mp hs
    rw [acError_step B I s hz hI hi, ih hsub, ih hsub, sum_powerset_insert hi,
      sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg (_ + ·) (sum_congr rfl fun J hJ => ?_)
    have hn := notMem_mono (mem_powerset.mp hJ) hi
    rw [prod_insert hn, card_insert_of_notMem hn, pow_succ, Nat.cast_mul, div_mul_eq_div_div]
    ring

theorem condE_eq_sum (B : Blocks) (s : Finset ℕ) {z : ℕ → ℕ} (hz : Valid B z)
    (x : ℝ) (_hx : 0 < x) :
    condE B s z x = ∑ J ∈ s.powerset, (-1:ℝ)^J.card * E B s (x/(∏ j ∈ J,z j:ℕ)) :=
  acError_sum B s s hz (Subset.refl _) x

theorem condE_eq_sum_all (B : Blocks) (s : Finset ℕ) {z : ℕ → ℕ} (hz : Valid B z)
    (x : ℝ) :
    condE B s z x = ∑ J ∈ s.powerset, (-1:ℝ)^J.card * E B s (x/(∏ j ∈ J,z j:ℕ)) :=
  acError_sum B s s hz (Subset.refl _) x

end BH01
end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

theorem arith_conv_gen (f : ℕ → ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ k ∈ Icc 1 ⌊x/n⌋₊, f n k) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisorsAntidiagonal, f d.1 d.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun u _ => ⟨u.1*u.2, (u.1,u.2)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n,k⟩ hu
    obtain ⟨hn,hk⟩ := mem_sigma.mp hu
    have hn' : 0 < n := (mem_Icc.mp hn).1
    have hk' : 0 < k := (mem_Icc.mp hk).1
    have hle := (le_div_iff₀ (Nat.cast_pos.mpr hn' : (0:ℝ) < n)).mp
      ((Nat.le_floor_iff' hk'.ne').mp (mem_Icc.mp hk).2)
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hn' hk',Nat.le_floor ?_⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,(Nat.mul_pos hn' hk').ne'⟩⟩
    change ((n*k:ℕ):ℝ) ≤ x
    rwa [Nat.cast_mul,mul_comm]
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    simpa using congrArg (fun v : Σ _ : ℕ, ℕ × ℕ => v.2) he
  · rintro ⟨n,a,b⟩ hv
    obtain ⟨hn,hd⟩ := mem_sigma.mp hv
    obtain ⟨he,hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    change a*b=n at he
    subst n
    have ha := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn0)
    have hb := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn0)
    refine ⟨⟨a,b⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right a hb).trans
      (mem_Icc.mp hn).2⟩,mem_Icc.mpr ⟨hb,Nat.le_floor ?_⟩⟩,rfl⟩
    change (b:ℝ) ≤ x/a
    rw [le_div_iff₀ (Nat.cast_pos.mpr ha)]
    have hle := (Nat.le_floor_iff' hn0).mp (mem_Icc.mp hn).2
    rwa [Nat.cast_mul,mul_comm] at hle

theorem arith_conv_sum (f g : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, f n * ∑ k ∈ Icc 1 ⌊x/n⌋₊, g k) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisorsAntidiagonal, f d.1 * g d.2 := by
  simp only [mul_sum]
  exact arith_conv_gen (fun n k => f n*g k) x

def arithH (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) * q n * (⌊x/n⌋₊:ℝ)

theorem arith_q_mul (p k : ℕ) : q (p*k) = q p * q k := by
  rw [q,q,q, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

open ArithmeticFunction in
private theorem arith_mob (n : ℕ) :
    (∑ d ∈ n.divisorsAntidiagonal, (moebius d.2:ℝ)) =
      if n = 1 then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal' (fun _ y => (moebius y:ℝ)), ← Int.cast_sum,
    ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp

theorem arith_H_inv (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, q n * arithH (x/n)) = (⌊x⌋₊:ℝ) := by
  unfold arithH
  simp only [mul_sum]
  rw [arith_conv_gen (fun n k => q n * ((ArithmeticFunction.moebius k:ℝ) * q k *
    (⌊x/n/k⌋₊:ℝ))) x]
  calc
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, q n * (⌊x/n⌋₊:ℝ) *
        (if n = 1 then (1:ℝ) else 0) := by
      refine sum_congr rfl fun n hn => ?_
      rw [← arith_mob n, mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
      rw [← div_mul_eq_div_div, ← Nat.cast_mul, he, ← he, arith_q_mul]
      ring
    _ = _ := by
      by_cases h : 1 ≤ ⌊x⌋₊
      · simp [mul_ite, q, h]
      · have hz : ⌊x⌋₊ = 0 := by omega
        simp [hz]

end BH01
end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

def arithC (B : Blocks) (J : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ J, (1 - cover B j n)

def arithR (B : Blocks) (i n : ℕ) : ℝ :=
  (((cell B i).filter fun p => p ∣ n).card : ℝ) / S B i

def arithU (B : Blocks) (J : Finset ℕ) (n : ℕ) : ℝ :=
  q n * ∏ j ∈ J, (1 - arithR B j n)

theorem arithC_final (B : Blocks) {n N : ℕ} (hn : 0 < n) (h : n < N) :
    arithC B (range N) n = cmean B ∅ n := by
  simp only [arithC, cmean, sdiff_empty]
  symm
  refine prod_subset (range_mono h) (fun j _ hj => ?_)
  rw [cover, sum_eq_zero, sub_zero]
  intro p hp
  exact ite_eq_right fun hd => hj
    (mem_range.mpr (Nat.lt_succ_of_le ((arith_cell_le hp).trans (Nat.le_of_dvd hn hd))))

theorem arithU_final (B : Blocks) {n N : ℕ} (hn : 0 < n) (h : n < N) :
    arithU B (range N) n = corr B n := by
  unfold arithU corr
  symm
  refine congrArg (q n * ·) (prod_subset (range_mono h) (fun j _ hj => ?_))
  have he : ((cell B j).filter fun p => p ∣ n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact hj (mem_range.mpr (Nat.lt_succ_of_le ((arith_cell_le hp).trans (Nat.le_of_dvd hn hd))))
  simp [he]

theorem arithC_insert (B : Blocks) (J : Finset ℕ) {i : ℕ} (hi : i ∉ J)
    (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, arithC B (insert i J) n) = (∑ n ∈ Icc 1 ⌊x⌋₊, arithC B J n) -
      ∑ p ∈ cell B i, prob B i p * ∑ k ∈ Icc 1 ⌊x/p⌋₊, arithC B J k := by
  have he n : arithC B (insert i J) n = arithC B J n -
      ∑ p ∈ cell B i, prob B i p * (if p ∣ n then arithC B J n else 0) := by
    rw [arithC,prod_insert hi,sub_mul,one_mul,cover,sum_mul]
    refine congrArg (arithC B J n - ·) (sum_congr rfl fun p _ => ?_)
    change (if p ∣ n then prob B i p else 0) * arithC B J n =
      prob B i p * (if p ∣ n then arithC B J n else 0)
    split <;> simp
  simp_rw [he]
  rw [sum_sub_distrib, sum_comm]
  refine congrArg (_ - ·) (sum_congr rfl fun p hp => ?_)
  rw [← mul_sum, arith_sum_dvd (arithC B J) (arith_cell hp).1.pos]
  refine congrArg (prob B i p * ·) (sum_congr rfl fun k hk => ?_)
  apply prod_congr rfl
  intro j hj
  rw [arith_cover_mul hp (show j ≠ i from fun h => hi (h ▸ hj))]

theorem arithU_mul {B : Blocks} {J : Finset ℕ} {i p : ℕ} (hp : p ∈ cell B i)
    (hi : i ∉ J) (k : ℕ) : arithU B J (p*k) = q p * arithU B J k := by
  rw [arithU, arithU, arith_q_mul, mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun j hj => ?_))
  have he : ((cell B j).filter fun r => r ∣ p*k) =
      ((cell B j).filter fun r => r ∣ k) :=
    filter_congr (fun _ hr => arith_dvd_mul_iff hp hr (fun h => hi (h ▸ hj)) k)
  rw [arithR, arithR, he]

theorem arithR_sum (B : Blocks) (i n : ℕ) :
    arithR B i n = ∑ p ∈ cell B i, if p ∣ n then (1:ℝ)/S B i else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, arithR]
  ring

theorem arithU_insert (B : Blocks) (J : Finset ℕ) {i : ℕ} (hi : i ∉ J)
    (x : ℝ) (f : ℝ → ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, arithU B (insert i J) n * f (x/n)) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, arithU B J n * f (x/n)) -
      ∑ p ∈ cell B i, prob B i p * ∑ k ∈ Icc 1 ⌊x/p⌋₊, arithU B J k * f (x/p/k) := by
  let g := fun n : ℕ => arithU B J n * f (x/n)
  have he (n : ℕ) : arithU B (insert i J) n * f (x/n) =
      g n - ∑ p ∈ cell B i, (1:ℝ)/S B i * (if p ∣ n then g n else 0) := by
    have he' : arithU B (insert i J) n * f (x/n) = (1 - arithR B i n) * g n := by
      simp only [g,arithU,prod_insert hi]
      ring
    rw [he',sub_mul,one_mul,arithR_sum,sum_mul]
    refine congrArg (_ - ·) (sum_congr rfl fun p _ => ?_)
    split <;> simp
  simp_rw [he]
  rw [sum_sub_distrib, sum_comm]
  refine congrArg ((∑ n ∈ Icc 1 ⌊x⌋₊, g n) - ·) (sum_congr rfl fun p hp => ?_)
  rw [← mul_sum, arith_sum_dvd g (arith_cell hp).1.pos, mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change 1 / S B i * (arithU B J (p*k) * f (x/((p*k:ℕ):ℝ))) = _
  rw [arithU_mul hp hi, Nat.cast_mul, div_mul_eq_div_div,prob]
  ring

theorem arith_block_raw (B : Blocks) (J : Finset ℕ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, arithC B J n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, arithU B J n * arithH (x/n) := by
  induction J using Finset.induction_on generalizing x with
  | empty =>
    simp only [arithU, arithC, prod_empty, mul_one, arith_H_inv]
    simp [Nat.card_Icc]
  | @insert i J hi ih =>
    rw [arithC_insert B J hi, arithU_insert B J hi]
    simp_rw [ih]

theorem arith_mean_raw (B : Blocks) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, cmean B ∅ n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, corr B n * arithH (x/n) := by
  have hr := arith_block_raw B (range (⌊x⌋₊+1)) x
  refine Eq.trans (sum_congr rfl fun n hn => ?_) (hr.trans (sum_congr rfl fun n hn => ?_))
  · exact (arithC_final B (mem_Icc.mp hn).1 (Nat.lt_succ_of_le (mem_Icc.mp hn).2)).symm
  · rw [arithU_final B (mem_Icc.mp hn).1 (Nat.lt_succ_of_le (mem_Icc.mp hn).2)]

end BH01
end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

private theorem aq_cover (B : Blocks) (i n : ℕ) :
    |1 - arithR B i n| ≤
      ∏ p ∈ (cell B i).filter (fun p => p ∣ n), (p:ℝ)^(θ/2) := by
  have h : 2 ≤ (B.y i:ℝ)^(θ/2) := by
    have h' := B.big i
    rw [Real.rpow_neg (cell_pos B i).le, ← one_div] at h'
    have he := (div_le_div_iff₀ (Real.rpow_pos_of_pos (cell_pos B i) (θ/2))
      (by norm_num : (0:ℝ) < 2)).mp h'
    linarith
  let K := (cell B i).filter (fun p => p ∣ n)
  calc
    _ ≤ (2:ℝ)^K.card := by
      have h1 : 1 ≤ S B i := B.mass_lo i
      have h2 : 0 < S B i := zero_lt_one.trans_le h1
      have h3 : (K.card:ℝ)+1 ≤ (2:ℝ)^K.card := by
        exact_mod_cast (show K.card+1 ≤ (2:ℕ)^K.card from Nat.lt_pow_self (by decide))
      have h4 : arithR B i n ≤ K.card := div_le_self (by positivity) h1
      have h5 : 0 ≤ arithR B i n := div_nonneg (Nat.cast_nonneg _) h2.le
      rw [abs_le]
      constructor <;> linarith only [h3,h4,h5]
    _ = ∏ _p ∈ K, (2:ℝ) := (prod_const (s:=K) 2).symm
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
      exact h.trans (Real.rpow_le_rpow (cell_pos B i).le
        (Nat.cast_le.mpr (arith_cell (mem_filter.mp hp).1).2.1) (by norm_num [θ]))

private theorem aq_bound (B : Blocks) (J : Finset ℕ) (n : ℕ) :
    ‖arithU B J n / n‖ ≤ (n:ℝ)^(-lam+θ/2-1) := by
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, div_zero,norm_zero]
    exact Real.zero_rpow_nonneg _
  have hn' := Nat.pos_of_ne_zero hn
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  let k := fun i => (cell B i).filter (fun p => p ∣ n)
  have hs : J.biUnion k ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hi
    exact Nat.mem_primeFactors.mpr ⟨(arith_cell hp).1,hd,hn⟩
  have hd : (↑J : Set ℕ).PairwiseDisjoint k := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      (arith_cell_ne (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij) rfl
  have hu : (∏ i ∈ J, |1 - arithR B i n|) ≤ (n:ℝ)^(θ/2) := by
    calc
      _ ≤ ∏ i ∈ J, ∏ p ∈ k i, (p:ℝ)^(θ/2) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => aq_cover B i n)
      _ = (↑(∏ p ∈ J.biUnion k, p):ℝ)^(θ/2) := by
        rw [← prod_biUnion hd, Real.finsetProd_rpow _ _ (fun _ _ => by positivity),
          Nat.cast_prod]
      _ ≤ _ := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num [θ])
        exact Nat.cast_le.mpr (Nat.le_of_dvd hn'
          (dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd n)))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hnR, arithU, abs_mul, abs_prod, q,
    abs_of_pos (Real.rpow_pos_of_pos hnR _), Real.rpow_sub hnR,
    Real.rpow_add hnR, Real.rpow_one]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hnR.le _)) hnR.le

theorem arith_corr_abs (B : Blocks) :
    Summable (fun n => |corr B n| / (n:ℝ)) := by
  apply Summable.of_norm_bounded
    (Real.summable_nat_rpow.mpr (by norm_num [lam,θ] : -lam+θ/2-1 < -1))
  intro n
  by_cases hn : n=0
  · rw [hn,Nat.cast_zero,div_zero,norm_zero]
    exact Real.zero_rpow_nonneg _
  have h := aq_bound B (range (n+1)) n
  rw [arithU_final B (Nat.pos_of_ne_zero hn) (Nat.lt_succ_self n)] at h
  simpa only [Real.norm_eq_abs,abs_div,Nat.abs_cast,abs_abs] using h

private theorem aq_sum (B : Blocks) (J : Finset ℕ) :
    Summable (fun n => arithU B J n / n) :=
  Summable.of_norm_bounded
    (Real.summable_nat_rpow.mpr (by norm_num [lam,θ] : -lam+θ/2-1 < -1))
    (aq_bound B J)

private def aq (B : Blocks) (J : Finset ℕ) : ℝ :=
  ∑' n : ℕ, arithU B J n / n

private theorem aq_limit (B : Blocks) (J : Finset ℕ) :
    Tendsto (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, arithU B J n * (x/n))/x)
      atTop (𝓝 (aq B J)) := by
  have ht : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_succ ⌊x⌋₊) tendsto_nat_floor_atTop
  refine ((aq_sum B J).hasSum.tendsto_sum_nat.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Function.comp_apply,Nat.range_succ_eq_Icc_zero,
    ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp)]
  simp only [Nat.cast_zero,div_zero,zero_add,sum_div]
  exact sum_congr rfl fun n _ => by field_simp

private theorem aq_step (B : Blocks) (J : Finset ℕ) {i : ℕ} (hi : i ∉ J) :
    aq B (insert i J) = (1 - bias B i) * aq B J := by
  let f := fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, arithU B J n * (x/n))/x
  have hf : Tendsto f atTop (𝓝 (aq B J)) := aq_limit B J
  have hp : Tendsto (fun x : ℝ =>
      ∑ p ∈ cell B i, (prob B i p / p) * f (x/p)) atTop
      (𝓝 (∑ p ∈ cell B i, (prob B i p / p) * aq B J)) := by
    refine tendsto_finsetSum _ fun p h => ?_
    exact (hf.comp (tendsto_id.atTop_div_const (Nat.cast_pos.mpr (arith_cell h).1.pos))).const_mul _
  rw [← sum_mul] at hp
  rw [sub_mul, one_mul]
  refine tendsto_nhds_unique (aq_limit B (insert i J)) ((hf.sub hp).congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [arithU_insert B J hi x (fun y => y), sub_div]
  conv_rhs => rhs; rw [sum_div]
  refine congrArg (f x - ·) (sum_congr rfl fun p h => ?_)
  have h0 : (0:ℝ) < p := Nat.cast_pos.mpr (arith_cell h).1.pos
  unfold f
  field_simp

private theorem aq_general (B : Blocks) (J : Finset ℕ) :
    aq B J = (∏ i ∈ J, (1 - bias B i)) * aq B ∅ := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [aq_step B J hi, ih, prod_insert hi,mul_assoc]

private theorem aq_inf (B : Blocks) :
    (∑' n : ℕ, corr B n / n) = slope B ∅ * aq B ∅ := by
  have hl : Tendsto (fun m => aq B (range m)) atTop (𝓝 (∑' n : ℕ, corr B n / n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f:=fun m n : ℕ => arithU B (range m) n / n)
      (Real.summable_nat_rpow.mpr (by norm_num [lam,θ] : -lam+θ/2-1 < -1))
      ?_ (Eventually.of_forall fun m => aq_bound B (range m))
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with m hm
    by_cases hn : n=0
    · simp [hn]
    rw [arithU_final B (Nat.pos_of_ne_zero hn) hm]
  apply tendsto_nhds_unique hl
  have ht := ((arith_slope_prod B ∅).tendsto_prod_nat).mul_const (aq B ∅)
  refine ht.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [aq_general B (range m)]
  simp [arithFac]

private theorem arith_base (B : Blocks) :
    aq B ∅ * baseSlope = 1 := by
  let s : ℝ := 1+lam
  have hs : 1 < (s:ℂ).re := by norm_num [s,lam]
  have hs0 : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
  have hq : (aq B ∅:ℂ) = LSeries (1:ℕ → ℂ) s := by
    rw [aq, Complex.ofReal_tsum, LSeries]
    refine tsum_congr (fun n => ?_)
    rw [LSeries.term_of_ne_zero' hs0, Pi.one_apply, arithU, prod_empty,mul_one]
    by_cases hn : n=0
    · simp [hn,Complex.zero_cpow hs0]
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [q, ← Real.rpow_sub_one hn'.ne', show -lam-1 = -s by unfold s; ring,
      Complex.ofReal_cpow hn'.le, Complex.ofReal_natCast, Complex.ofReal_neg, Complex.cpow_neg,
      one_div]
  have hu : (baseSlope:ℂ) =
      LSeries (fun n => (ArithmeticFunction.moebius n:ℂ)) s := by
    rw [baseSlope, Complex.ofReal_tsum,LSeries]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_of_ne_zero' hs0, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg,
      Complex.cpow_neg, div_eq_mul_inv]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,hq,hu,Complex.ofReal_one]
  exact LSeries_one_mul_Lseries_moebius hs

theorem arith_slope_formula (B : Blocks) :
    (∑' n : ℕ, corr B n / n) * baseSlope = slope B ∅ := by
  rw [aq_inf, mul_assoc, arith_base B, mul_one]

end BH01
end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private theorem am_small (B : Blocks) (x : ℝ) (hx : 0 < x)
    (n : ℕ) (hn : n ∉ Icc 1 ⌊x⌋₊) : corr B n * arithH (x/n) = 0 := by
  have he : x / n < 1 := by
    by_cases hn0 : n = 0
    · simp [hn0]
    have hp := Nat.pos_of_ne_zero hn0
    have hn' : ⌊x⌋₊ < n := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨hp,h⟩)
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hp), one_mul]
    exact (Nat.floor_lt hx.le).mp hn'
  simp [arithH,Nat.floor_eq_zero.mpr he]

theorem E_corr_hasSum (B : Blocks) (ha : Summable (fun n => |corr B n| / (n:ℝ)))
    (x : ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ => corr B n * mother (x/n)) (E B ∅ x) := by
  have hs : Summable (fun n : ℕ => corr B n / n) := by
    apply Summable.of_norm_bounded ha
    intro n
    simp only [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact le_rfl
  have hraw : HasSum (fun n : ℕ => corr B n * arithH (x/n))
      (∑ n ∈ Icc 1 ⌊x⌋₊, corr B n * arithH (x/n)) :=
    hasSum_sum_of_ne_finset_zero (am_small B x hx)
  have ht := hraw.sub ((hs.hasSum.mul_right baseSlope).mul_right x)
  rw [arith_slope_formula, ← arith_mean_raw] at ht
  apply ht.congr_fun
  intro n
  symm
  change corr B n * arithH (x/n) - corr B n / n * baseSlope * x =
    corr B n * (arithH (x/n) - baseSlope * (x/n))
  ring

theorem E_corr (B : Blocks) (ha : Summable (fun n => |corr B n| / (n:ℝ)))
    (x : ℝ) (hx : 0 < x) :
    E B ∅ x = ∑' n : ℕ, corr B n * mother (x/n) :=
  (E_corr_hasSum B ha x hx).tsum_eq.symm

theorem E_corr_summable (B : Blocks) (ha : Summable (fun n => |corr B n| / (n:ℝ)))
    (x : ℝ) (hx : 0 < x) :
    Summable (fun n : ℕ => corr B n * mother (x/n)) :=
  (E_corr_hasSum B ha x hx).summable

end BH01
end
