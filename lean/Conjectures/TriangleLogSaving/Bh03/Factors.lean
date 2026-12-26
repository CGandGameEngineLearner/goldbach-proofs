import Conjectures.TriangleLogSaving.Bh03.Count

noncomputable section
namespace BH26
open Finset
open scoped Classical

/-- A factorization is indexed by the values of its generators. -/
private def ctValue (e : ℕ →₀ ℕ) : ℕ := e.prod (fun i k => i^k)

private def ctAllowed (P : ℕ → Bool) (e : ℕ →₀ ℕ) : Prop :=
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

private def ctSet (P : ℕ → Bool) (n : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).image (ctLift (n := n))

variable {P : ℕ → Bool} {n m : ℕ} {e : ℕ →₀ ℕ}

private theorem ctValue_pos (ha : ctAllowed P e) : 0 < ctValue e := by
  unfold ctValue Finsupp.prod
  apply Finset.prod_pos
  intro i hi
  have h2 := (ha i (Finsupp.mem_support_iff.mp hi)).1
  exact pow_pos (by omega) _

/-- Bounds that allow the exponent array to be truncated exactly. -/
private theorem ct_index_bounds (ha : ctAllowed P e) (hv : ctValue e = n)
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

private theorem mem_ctSet : e ∈ ctSet P n ↔ ctValue e = n ∧ ctAllowed P e := by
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

private theorem card_ctSet (P : ℕ → Bool) (n : ℕ) : (ctSet P n).card = count P n := by
  by_cases h : n = 0
  · rw [count, ite_eq_left h, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hv,ha⟩ := mem_ctSet.mp he
    exact (ctValue_pos ha).ne' (hv.trans h)
  · rw [count, ite_eq_right h, ctSet, card_image_of_injective _ (ctLift_inj n)]

/-- The logarithm counts every copy of a generator once. -/
private lemma ct_decompose (he : e ∈ ctSet P n) :
    Real.log n = ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, if k ≤ e m then gen P m else 0 := by
  obtain ⟨hv,ha⟩ := mem_ctSet.mp he
  have hs : e.support ⊆ Icc 2 n := by
    intro i hi
    have hn := Finsupp.mem_support_iff.mp hi
    exact mem_Icc.mpr ⟨(ha i hn).1,(ct_index_bounds ha hv i hn).1⟩
  have hv' : (∏ i ∈ Icc 2 n, (i:ℝ)^e i) = (n:ℝ) := by
    have hvnat : (∏ i ∈ Icc 2 n, i^e i) = n := by
      exact (prod_subset hs (f := fun i => i^e i)
        (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])).symm.trans hv
    exact_mod_cast hvnat
  have hpos : ∀ i ∈ Icc 2 n, (i:ℝ)^e i ≠ 0 := by
    intro i hi
    have hip : 0 < i := lt_of_lt_of_le (by decide) (mem_Icc.mp hi).1
    positivity
  rw [← hv',Real.log_prod hpos]
  refine sum_congr rfl fun m _ => ?_
  have hle : e m ≤ n := by
    by_cases hz : e m = 0
    · omega
    exact (ct_index_bounds ha hv m hz).2.le
  have hf : (Icc 1 n).filter (fun k => k ≤ e m) = Icc 1 (e m) := by
    ext k
    simp only [mem_filter, mem_Icc]
    omega
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul, Real.log_pow]
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  by_cases hz : e m = 0
  · simp [hz]
  · rw [gen, ite_eq_left (ha m hz).2]

/-- Remove exactly k copies at m; the resulting map has no multiplicity. -/
private theorem ct_peel {k y : ℕ} (hm : 2 ≤ m) (hp : P m = true) (hy : m^k * y = n) :
    ((ctSet P n).filter (fun u => k ≤ u m)).card = count P y := by
  let v := Finsupp.single m k
  have val (u : ℕ →₀ ℕ) : ctValue (u + v) = m^k * ctValue u := by
    unfold ctValue v
    rw [Finsupp.prod_add_index' (fun i => pow_zero i) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (pow_zero m), mul_comm]
  have heq :
      (ctSet P n).filter (fun u => k ≤ u m) = (ctSet P y).image (fun u => u + v) := by
    ext u
    rw [mem_filter,mem_ctSet,mem_image]
    constructor
    · rintro ⟨⟨hu,ha⟩,hle⟩
      have hsub : u - v + v = u := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hle)
      refine ⟨u-v,mem_ctSet.mpr ⟨?_,?_⟩,hsub⟩
      · have hval := val (u-v)
        rw [hsub,hu] at hval
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < m) k) (hval.symm.trans hy.symm)
      · intro i hi
        apply ha
        rw [← hsub,Finsupp.add_apply]
        omega
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨htv,hta⟩ := mem_ctSet.mp ht
      refine ⟨⟨by rw [val, htv, hy], ?_⟩, ?_⟩
      · intro i hi
        by_cases hi' : i = m
        · exact hi'.symm ▸ And.intro hm hp
        rw [Finsupp.add_apply, show v i = 0 from Finsupp.single_eq_of_ne hi', Nat.add_zero] at hi
        exact hta i hi
      · rw [Finsupp.add_apply, show v m = k from Finsupp.single_eq_same]
        exact Nat.le_add_left _ _
  rw [heq, card_image_of_injective _ (fun _ _ h => add_right_cancel h), card_ctSet]

private lemma ct_single (P : ℕ → Bool) (hn : n ≠ 0) {k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (∑ u ∈ ctSet P n, if k ≤ u m then gen P m else 0) =
      ∑ x ∈ n.divisorsAntidiagonal, (if m^k = x.1 then gen P m else 0) * (count P x.2 : ℝ) := by
  by_cases hp : P m = true
  · by_cases hd : m^k ∣ n
    · obtain ⟨y,hy⟩ := hd
      have hx : (m^k,y) ∈ n.divisorsAntidiagonal :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨hy.symm,hn⟩
      rw [← sum_filter, sum_const, nsmul_eq_mul, ct_peel hm hp hy.symm,
        sum_eq_single_of_mem (m^k,y) hx]
      · simp only [ite_true, mul_comm]
      · intro x hx' hne
        have hnk : ¬ m^k = x.1 := by
          intro heq
          apply hne
          refine Prod.ext heq.symm ?_
          have he := (Nat.mem_divisorsAntidiagonal.mp hx').1
          rw [← heq, hy] at he
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < m) k) he
        rw [ite_eq_right hnk,zero_mul]
    · have hl : (∑ u ∈ ctSet P n, if k ≤ u m then gen P m else 0) = 0 := by
        refine sum_eq_zero fun u hu => ite_eq_right fun hle => hd ?_
        have hmn : u m ≠ 0 := by omega
        rw [← (mem_ctSet.mp hu).1]
        exact dvd_trans (pow_dvd_pow m hle)
          (dvd_prod_of_mem (fun j => j^(u j)) (Finsupp.mem_support_iff.mpr hmn))
      rw [hl]
      symm
      refine sum_eq_zero fun x hx => ?_
      have hnk : ¬ m^k = x.1 := by
        intro he
        apply hd
        rw [he]
        exact (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
      rw [ite_eq_right hnk,zero_mul]
  · simp [gen,hp]

private lemma ct_extend (f : ℕ → ℝ) {x : ℕ} (hx : x ≤ n) :
    primePowers f x = ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, if m^k = x then f m else 0 := by
  calc
    _ = ∑ m ∈ Icc 2 x, ∑ k ∈ Icc 1 n, if m^k = x then f m else 0 := by
      refine sum_congr rfl fun m hm => sum_subset (Icc_subset_Icc_right hx) ?_
      intro k hk hk'
      refine ite_eq_right fun he => hk' (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,?_⟩)
      exact (Nat.lt_pow_self (mem_Icc.mp hm).1).le.trans_eq he
    _ = _ := by
      refine sum_subset (Icc_subset_Icc_right hx) ?_
      intro m hm hm'
      refine sum_eq_zero fun k hk => ite_eq_right fun he => hm' (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,?_⟩)
      exact (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1) m).trans_eq he

/-- Dirichlet convolution from the unordered multiplicities in the statement. -/
theorem d_log_eq (P : ℕ → Bool) (n : ℕ) :
    (count P n : ℝ) * Real.log n =
      ∑ x ∈ n.divisorsAntidiagonal, primePowers (gen P) x.1 * (count P x.2 : ℝ) := by
  by_cases hn : n = 0
  · simp [hn,count]
  calc
    _ = ∑ _u ∈ ctSet P n, Real.log n := by rw [sum_const, nsmul_eq_mul, card_ctSet]
    _ = ∑ u ∈ ctSet P n, ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n,
          if k ≤ u m then gen P m else 0 := sum_congr rfl fun _ hu => ct_decompose hu
    _ = ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, ∑ u ∈ ctSet P n,
          if k ≤ u m then gen P m else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, ∑ x ∈ n.divisorsAntidiagonal,
          (if m^k = x.1 then gen P m else 0) * (count P x.2 : ℝ) := by
      exact sum_congr rfl fun _ hm => sum_congr rfl fun _ hk =>
        ct_single P hn (mem_Icc.mp hm).1 (mem_Icc.mp hk).1
    _ = ∑ x ∈ n.divisorsAntidiagonal, ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n,
          (if m^k = x.1 then gen P m else 0) * (count P x.2 : ℝ) := by
      symm
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun x hx => ?_
      have he := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
      rw [ct_extend _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) he)]
      simp only [sum_mul]

end BH26
end
