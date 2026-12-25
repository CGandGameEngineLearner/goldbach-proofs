import Mathlib

namespace PrimeOracleEquivalenceAux

/-! ### Part 1: Primitive recursive & computable helper functions -/

private lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  rintro ⟨a, b⟩
  induction b with
  | zero => rfl
  | succ k ih => simpa [pow_succ'] using congrArg (a * ·) ih

private def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || !(p % d == 0))

private lemma isPrimeBool_eq_true_iff (p : ℕ) : isPrimeBool p = true ↔ Nat.Prime p := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun m hm2 hmp hdvd => ?_⟩
    have h1 := hall m hmp
    rcases h1 with hlt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hp2, hmin⟩
    refine ⟨hp2, fun d hdp => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · refine Or.inr (fun hmod => ?_)
      exact hmin d (by omega) hdp (Nat.dvd_of_mod_eq_zero hmod)

private lemma primrec_isPrimeBool : Primrec isPrimeBool := by
  unfold isPrimeBool
  refine Primrec.and.comp (Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.id) ?_
  refine Primrec.list_all Primrec.list_range ?_
  refine (Primrec.or.comp (Primrec.nat_lt.decide.comp Primrec.snd (Primrec.const 2))
    (Primrec.not.comp (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd)
      (Primrec.const 0)))).to₂

private def isOddPrimeBool (p : ℕ) : Bool :=
  isPrimeBool p && (p % 2 == 1)

private lemma isOddPrimeBool_eq_true_iff (p : ℕ) :
    isOddPrimeBool p = true ↔ Nat.Prime p ∧ Odd p := by
  simp only [isOddPrimeBool, Bool.and_eq_true, isPrimeBool_eq_true_iff, beq_iff_eq, Nat.odd_iff]

private lemma primrec_isOddPrimeBool : Primrec isOddPrimeBool :=
  Primrec.and.comp primrec_isPrimeBool
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))

private def lowerB (prev : List (ℕ × ℕ)) : ℕ :=
  (prev.reverse.head?.map Prod.snd).getD 3

private lemma primrec_lowerB : Primrec lowerB := by
  unfold lowerB
  exact Primrec.option_getD.comp
    ((Primrec.option_map₁ Primrec.snd).comp (Primrec.list_head?.comp Primrec.list_reverse))
    (Primrec.const 3)

private def okB (prev : List (ℕ × ℕ)) (p : ℕ) : Bool :=
  decide (lowerB prev < p) && isPrimeBool p && (p % 8 == 5) &&
    prev.all (fun pq => !isOddPrimeBool pq.2 || (p % pq.2 == 1))

private lemma primrec_okB : Primrec₂ okB := by
  refine (Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.nat_lt.decide.comp (primrec_lowerB.comp Primrec.fst) Primrec.snd)
        (primrec_isPrimeBool.comp Primrec.snd))
      (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 8)) (Primrec.const 5)))
    (Primrec.list_all Primrec.fst
      (Primrec.or.comp
        (Primrec.not.comp (primrec_isOddPrimeBool.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.beq.comp
          (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
          (Primrec.const 1))).to₂)).to₂

private def isBad (c : Nat.Partrec.Code) (bs : List ℕ) (p : ℕ) : Bool :=
  (List.range bs.length).any (fun i =>
    (bs[i]?.getD 0 == p) && !(c.evaln (bs.length - 1) i).isSome)

private lemma primrec_isBad (c : Nat.Partrec.Code) : Primrec₂ (isBad c) := by
  have heval : Primrec (fun x : (List ℕ × ℕ) × ℕ => (c.evaln (x.1.1.length - 1) x.2).isSome) :=
    Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.nat_sub.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.const 1))
            (Primrec.const c))
          Primrec.snd))
  exact (Primrec.list_any (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.and.comp
      (Primrec.beq.comp
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (Primrec.const 0))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.not.comp heval)).to₂).to₂

private def lastB (bs : List ℕ) : ℕ :=
  bs.reverse.head?.getD 3

private lemma primrec_lastB : Primrec lastB :=
  Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.list_reverse) (Primrec.const 3)

private def okQ (c : Nat.Partrec.Code) (bs : List ℕ) (q : ℕ) : Bool :=
  let s := bs.length - 1
  decide (lastB bs < q) && isPrimeBool q &&
    (List.range bs.length).all (fun i =>
      let p := bs[i]?.getD 0
      !(isOddPrimeBool p && !(c.evaln s i).isSome) || (q % p == 1)) &&
    (List.range (s + 1)).all (fun p =>
      !(isOddPrimeBool p && !isBad c bs p) || (q % (p ^ (s + 1)) == 2))

private lemma primrec_okQ (c : Nat.Partrec.Code) : Primrec₂ (okQ c) := by
  have hs : Primrec (fun x : List ℕ × ℕ => x.1.length - 1) :=
    Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1)
  have hpart1 : Primrec (fun x : List ℕ × ℕ => decide (lastB x.1 < x.2) && isPrimeBool x.2) :=
    Primrec.and.comp
      (Primrec.nat_lt.decide.comp (primrec_lastB.comp Primrec.fst) Primrec.snd)
      (primrec_isPrimeBool.comp Primrec.snd)
  have hpart2 : Primrec (fun x : List ℕ × ℕ =>
      (List.range x.1.length).all (fun i =>
        let p := x.1[i]?.getD 0
        !(isOddPrimeBool p && !(c.evaln (x.1.length - 1) i).isSome) || (x.2 % p == 1))) := by
    have hp : Primrec (fun y : (List ℕ × ℕ) × ℕ => y.1.1[y.2]?.getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)
    have hev : Primrec (fun y : (List ℕ × ℕ) × ℕ => (c.evaln (y.1.1.length - 1) y.2).isSome) :=
      Primrec.option_isSome.comp
        (Nat.Partrec.Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair (hs.comp Primrec.fst) (Primrec.const c)) Primrec.snd))
    refine Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) ?_
    exact (Primrec.or.comp
      (Primrec.not.comp (Primrec.and.comp (primrec_isOddPrimeBool.comp hp) (Primrec.not.comp hev)))
      (Primrec.beq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) hp)
        (Primrec.const 1))).to₂
  have hpart3 : Primrec (fun x : List ℕ × ℕ =>
      (List.range ((x.1.length - 1) + 1)).all (fun p =>
        !(isOddPrimeBool p && !isBad c x.1 p) || (x.2 % (p ^ ((x.1.length - 1) + 1)) == 2))) := by
    have hs1 : Primrec (fun x : List ℕ × ℕ => (x.1.length - 1) + 1) :=
      Primrec.succ.comp hs
    refine Primrec.list_all (Primrec.list_range.comp hs1) ?_
    exact (Primrec.or.comp
      (Primrec.not.comp
        (Primrec.and.comp
          (primrec_isOddPrimeBool.comp Primrec.snd)
          (Primrec.not.comp ((primrec_isBad c).comp (Primrec.fst.comp Primrec.fst) Primrec.snd))))
      (Primrec.beq.comp
        (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst)
          (primrec_nat_pow.comp Primrec.snd (hs1.comp Primrec.fst)))
        (Primrec.const 2))).to₂
  exact (Primrec.and.comp (Primrec.and.comp hpart1 hpart2) hpart3).to₂

/-! ### Part 2: Existence of `nextB` and `nextQ` via CRT + Dirichlet's theorem -/

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : b.Coprime m) : a.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, h.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
  exact hc

private lemma nat_finset_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℕ} {n : ℕ} (hcop : (s : Set ι).Pairwise (Function.onFun Nat.Coprime f))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ t, f i) := by
      rw [Nat.coprime_prod_right_iff]
      intro i hi
      exact hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have ht_cop : (t : Set ι).Pairwise (Function.onFun Nat.Coprime f) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih ht_cop fun i hi => hdvd i (Finset.mem_insert_of_mem hi))

private lemma exists_okB (prev : List (ℕ × ℕ)) : ∃ p : ℕ, okB prev p = true := by
  classical
  let qs : List ℕ := ((prev.map Prod.snd).filter (fun q => isOddPrimeBool q)).dedup
  have hqs_nodup : qs.Nodup := List.nodup_dedup _
  have hqs_prime : ∀ q ∈ qs, Nat.Prime q ∧ Odd q := by
    intro q hq
    rw [List.mem_dedup, List.mem_filter] at hq
    exact (isOddPrimeBool_eq_true_iff q).mp hq.2
  let mods : List ℕ := 8 :: qs
  have hmods_pw : mods.Pairwise (Function.onFun Nat.Coprime id) := by
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro q hq
      have ⟨_, hodd⟩ := hqs_prime q hq
      have h2 : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hodd)
      simpa [Function.onFun, show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_left 3
    · refine hqs_nodup.imp_of_mem ?_
      intro p q hp hq hne
      exact (Nat.coprime_primes (hqs_prime p hp).1 (hqs_prime q hq).1).mpr hne
  let rem : ℕ → ℕ := fun m => if m = 8 then 5 else 1
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfList rem id mods hmods_pw
  let M : ℕ := (mods.map id).prod
  have hM_ne : M ≠ 0 := by
    simp only [M, mods, List.map_id, ne_eq, List.prod_eq_zero_iff, List.mem_cons]
    rintro (h | h)
    · omega
    · exact (hqs_prime 0 h).1.ne_zero rfl
  have hcop : Nat.Coprime r M := by
    simp only [M, List.map_id]
    rw [Nat.coprime_list_prod_right_iff]
    intro m hm
    have hrm : r ≡ rem m [MOD m] := hr m hm
    rcases List.mem_cons.mp hm with rfl | hq
    · have h5 : Nat.Coprime 5 8 := by decide
      exact coprime_of_modEq hrm h5
    · have hne8 : m ≠ 8 := by
        intro h8
        subst h8
        exact absurd (hqs_prime 8 hq).1 (by decide)
      simp only [rem, hne8, ↓reduceIte] at hrm
      exact coprime_of_modEq hrm (Nat.coprime_one_left m)
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq (lowerB prev) hM_ne hcop
  refine ⟨p, ?_⟩
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_eq_true_iff, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨hp_gt, hp_prime⟩, ?_⟩, ?_⟩
  · have h8_dvd : 8 ∣ M := List.dvd_prod (by simp [mods])
    have hp8 : p ≡ 5 [MOD 8] := (hp_mod.of_dvd h8_dvd).trans (by simpa [rem] using hr 8 (by simp [mods]))
    simpa [Nat.ModEq] using hp8
  · intro pq hpq
    by_cases hodd : isOddPrimeBool pq.2 = true
    · refine Or.inr ?_
      have hmem_qs : pq.2 ∈ qs := by
        rw [List.mem_dedup, List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨pq, hpq, rfl⟩, hodd⟩
      have hdvd : pq.2 ∣ M := List.dvd_prod (by simp [mods, hmem_qs])
      have hne8 : pq.2 ≠ 8 := by
        intro h8
        have hp8 := ((isOddPrimeBool_eq_true_iff _).mp hodd).1
        rw [h8] at hp8
        norm_num at hp8
      have hpq_mod : p ≡ 1 [MOD pq.2] :=
        (hp_mod.of_dvd hdvd).trans (by simpa [rem, hne8] using hr pq.2 (by simp [mods, hmem_qs]))
      have hlt : 1 < pq.2 := ((isOddPrimeBool_eq_true_iff _).mp hodd).1.one_lt
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hpq_mod
    · exact Or.inl (Bool.eq_false_iff.mpr hodd)

private lemma exists_okQ (c : Nat.Partrec.Code) (bs : List ℕ) : ∃ q : ℕ, okQ c bs q = true := by
  classical
  let s := bs.length - 1
  let bads : List ℕ := bs.filter (fun p => isOddPrimeBool p && isBad c bs p)
  let goods : List ℕ := (List.range (s + 1)).filter (fun p => isOddPrimeBool p && !isBad c bs p)
  let ps : List ℕ := (bads ++ goods).dedup
  have hps_nodup : ps.Nodup := List.nodup_dedup _
  have hps_prime : ∀ p ∈ ps, Nat.Prime p ∧ Odd p := by
    intro p hp
    rw [List.mem_dedup, List.mem_append] at hp
    rcases hp with h | h <;> rw [List.mem_filter] at h
    · exact (isOddPrimeBool_eq_true_iff p).mp (Bool.and_eq_true_iff.mp h.2).1
    · exact (isOddPrimeBool_eq_true_iff p).mp (Bool.and_eq_true_iff.mp h.2).1
  let modFn : ℕ → ℕ := fun p => if isBad c bs p then p else p ^ (s + 1)
  let remFn : ℕ → ℕ := fun p => if isBad c bs p then 1 else 2
  have hpw : ps.Pairwise (Function.onFun Nat.Coprime modFn) := by
    refine hps_nodup.imp_of_mem ?_
    intro p₁ p₂ hp₁ hp₂ hne
    have hcop_base : Nat.Coprime p₁ p₂ :=
      (Nat.coprime_primes (hps_prime p₁ hp₁).1 (hps_prime p₂ hp₂).1).mpr hne
    simp only [Function.onFun, modFn]
    split_ifs
    · exact hcop_base
    · exact hcop_base.pow_right (s + 1)
    · exact hcop_base.pow_left (s + 1)
    · exact hcop_base.pow (s + 1) (s + 1)
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfList remFn modFn ps hpw
  let M : ℕ := (ps.map modFn).prod
  have hM_ne : M ≠ 0 := by
    simp only [M, ne_eq, List.prod_eq_zero_iff, List.mem_map]
    rintro ⟨p, hp, hp0⟩
    have hp_ne : p ≠ 0 := (hps_prime p hp).1.ne_zero
    simp only [modFn] at hp0
    split_ifs at hp0
    · exact hp_ne hp0
    · exact pow_ne_zero (s + 1) hp_ne hp0
  have hcop : Nat.Coprime r M := by
    simp only [M]
    rw [Nat.coprime_list_prod_right_iff]
    intro m hm
    rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    have hrp : r ≡ remFn p [MOD modFn p] := hr p hp
    have ⟨hp_pr, hp_odd⟩ := hps_prime p hp
    simp only [remFn, modFn] at hrp ⊢
    split_ifs at hrp ⊢
    · exact coprime_of_modEq hrp (Nat.coprime_one_left p)
    · have h2p : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hp_odd)
      exact coprime_of_modEq hrp (h2p.pow_right (s + 1))
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ := Nat.forall_exists_prime_gt_and_modEq (lastB bs) hM_ne hcop
  refine ⟨q, ?_⟩
  simp only [okQ, Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_eq_true_iff, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨hq_gt, hq_prime⟩, ?_⟩, ?_⟩
  · intro i hi
    by_cases hcond : (isOddPrimeBool (bs[i]?.getD 0) && !(c.evaln s i).isSome) = true
    · refine Or.inr ?_
      have ⟨hodd_b, hnot_some⟩ := Bool.and_eq_true_iff.mp hcond
      have hbad : isBad c bs (bs[i]?.getD 0) = true := by
        simp only [isBad, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
        exact ⟨i, hi, rfl, hnot_some⟩
      have hmem_bs : bs[i]?.getD 0 ∈ bs := by
        rw [List.getElem?_eq_getElem hi]
        simp
      have hmem_ps : bs[i]?.getD 0 ∈ ps := by
        rw [List.mem_dedup, List.mem_append]
        exact Or.inl (List.mem_filter.mpr ⟨hmem_bs, Bool.and_eq_true_iff.mpr ⟨hodd_b, hbad⟩⟩)
      have hdvd : modFn (bs[i]?.getD 0) ∣ M := List.dvd_prod (List.mem_map.mpr ⟨_, hmem_ps, rfl⟩)
      have hqm : q ≡ remFn (bs[i]?.getD 0) [MOD modFn (bs[i]?.getD 0)] :=
        (hq_mod.of_dvd hdvd).trans (hr _ hmem_ps)
      simp only [remFn, modFn, hbad, ↓reduceIte] at hqm
      have hgt1 : 1 < bs[i]?.getD 0 := ((isOddPrimeBool_eq_true_iff _).mp hodd_b).1.one_lt
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hgt1] using hqm
    · exact Or.inl (Bool.eq_false_iff.mpr hcond)
  · intro p hp
    by_cases hcond : (isOddPrimeBool p && !isBad c bs p) = true
    · refine Or.inr ?_
      have ⟨hodd_b, hnot_bad⟩ := Bool.and_eq_true_iff.mp hcond
      have hbad_f : isBad c bs p = false := by simpa using hnot_bad
      have hmem_ps : p ∈ ps := by
        rw [List.mem_dedup, List.mem_append]
        exact Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr hp, hcond⟩)
      have hdvd : modFn p ∣ M := List.dvd_prod (List.mem_map.mpr ⟨p, hmem_ps, rfl⟩)
      have hqm : q ≡ remFn p [MOD modFn p] := (hq_mod.of_dvd hdvd).trans (hr p hmem_ps)
      simp only [remFn, modFn, hbad_f, Bool.false_eq_true, ↓reduceIte] at hqm
      have ⟨hp_pr, hp_odd⟩ := (isOddPrimeBool_eq_true_iff p).mp hodd_b
      have hp3 : 3 ≤ p := by
        have h2 := hp_pr.two_le
        have hne2 : p ≠ 2 := by intro h; subst h; exact Nat.not_even_iff_odd.mpr hp_odd even_two
        omega
      have hgt2 : 2 < p ^ (s + 1) := by
        calc 2 < 3 := by omega
          _ ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (s + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos s)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hgt2] using hqm
    · exact Or.inl (Bool.eq_false_iff.mpr hcond)

/-! ### Part 3: The interleaved computable sequences `bSeq` and `qSeq` -/

private noncomputable def nextB (prev : List (ℕ × ℕ)) : ℕ :=
  Nat.find (exists_okB prev)

private noncomputable def nextQ (c : Nat.Partrec.Code) (bs : List ℕ) : ℕ :=
  Nat.find (exists_okQ c bs)

private lemma computable_nextB : Computable nextB := by
  unfold nextB
  refine Computable.find ?_ exists_okB
  exact ⟨inferInstance, primrec_okB.to_comp.of_eq fun _ => by simp⟩

private lemma computable_nextQ (c : Nat.Partrec.Code) : Computable (nextQ c) := by
  unfold nextQ
  refine Computable.find ?_ (exists_okQ c)
  exact ⟨inferInstance, (primrec_okQ c).to_comp.of_eq fun _ => by simp⟩

private noncomputable def hist (c : Nat.Partrec.Code) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | s + 1 =>
    let prev := hist c s
    let b := nextB prev
    let q := nextQ c (prev.map Prod.fst ++ [b])
    prev ++ [(b, q)]

private lemma computable_hist (c : Nat.Partrec.Code) : Computable (hist c) := by
  have hstep : Computable (fun prev : List (ℕ × ℕ) =>
      let b := nextB prev
      let q := nextQ c (prev.map Prod.fst ++ [b])
      prev ++ [(b, q)]) := by
    have hb : Computable (fun prev : List (ℕ × ℕ) => nextB prev) := computable_nextB
    have hmap : Computable (fun prev : List (ℕ × ℕ) => prev.map Prod.fst) :=
      (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp
    have hbs : Computable (fun prev : List (ℕ × ℕ) => prev.map Prod.fst ++ [nextB prev]) :=
      Computable.list_concat.comp hmap hb
    have hq : Computable (fun prev : List (ℕ × ℕ) => nextQ c (prev.map Prod.fst ++ [nextB prev])) :=
      (computable_nextQ c).comp hbs
    exact Computable.list_concat.comp Computable.id (Computable.pair hb hq)
  refine (Computable.nat_rec Computable.id (Computable.const ([] : List (ℕ × ℕ)))
    (hstep.comp (Computable.snd.comp Computable.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [id_eq] at ih ⊢
    simp only [hist]
    rw [ih]

private noncomputable def bSeq (c : Nat.Partrec.Code) (i : ℕ) : ℕ :=
  ((hist c (i + 1))[i]?.getD (0, 0)).1

private noncomputable def qSeq (c : Nat.Partrec.Code) (i : ℕ) : ℕ :=
  ((hist c (i + 1))[i]?.getD (0, 0)).2

private lemma computable_bSeq (c : Nat.Partrec.Code) : Computable (bSeq c) :=
  Computable.fst.comp
    (Computable.option_getD
      (Computable.list_getElem?.comp ((computable_hist c).comp Primrec.succ.to_comp) Computable.id)
      (Computable.const (0, 0)))

private lemma computable_qSeq (c : Nat.Partrec.Code) : Computable (qSeq c) :=
  Computable.snd.comp
    (Computable.option_getD
      (Computable.list_getElem?.comp ((computable_hist c).comp Primrec.succ.to_comp) Computable.id)
      (Computable.const (0, 0)))

private lemma hist_length (c : Nat.Partrec.Code) (s : ℕ) : (hist c s).length = s := by
  induction s with
  | zero => rfl
  | succ k ih => simp [hist, ih]

private lemma hist_getElem?_eq (c : Nat.Partrec.Code) {i s : ℕ} (hi : i < s) :
    (hist c s)[i]? = some (bSeq c i, qSeq c i) := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hik : i < k
    · have hlen : i < (hist c k).length := by rw [hist_length]; exact hik
      rw [hist, List.getElem?_append_left hlen]
      exact ih hik
    · have heq : i = k := by omega
      subst heq
      have hlen : (hist c i).length = i := hist_length c i
      have hget : (hist c (i + 1))[i]? =
          some (nextB (hist c i), nextQ c ((hist c i).map Prod.fst ++ [nextB (hist c i)])) := by
        simp [hist, List.getElem?_append_right (le_of_eq hlen), hlen]
      rw [bSeq, qSeq, hget]
      simp

private lemma bSeq_eq_nextB (c : Nat.Partrec.Code) (i : ℕ) :
    bSeq c i = nextB (hist c i) := by
  have hlen : (hist c i).length = i := hist_length c i
  have hget : (hist c (i + 1))[i]? =
      some (nextB (hist c i), nextQ c ((hist c i).map Prod.fst ++ [nextB (hist c i)])) := by
    simp [hist, List.getElem?_append_right (le_of_eq hlen), hlen]
  simp [bSeq, hget]

private lemma qSeq_eq_nextQ (c : Nat.Partrec.Code) (i : ℕ) :
    qSeq c i = nextQ c ((hist c i).map Prod.fst ++ [bSeq c i]) := by
  have hlen : (hist c i).length = i := hist_length c i
  have hget : (hist c (i + 1))[i]? =
      some (nextB (hist c i), nextQ c ((hist c i).map Prod.fst ++ [nextB (hist c i)])) := by
    simp [hist, List.getElem?_append_right (le_of_eq hlen), hlen]
  rw [bSeq_eq_nextB]
  simp [qSeq, hget]

private lemma okB_bSeq (c : Nat.Partrec.Code) (i : ℕ) : okB (hist c i) (bSeq c i) = true := by
  rw [bSeq_eq_nextB]
  exact Nat.find_spec (exists_okB (hist c i))

private lemma okQ_qSeq (c : Nat.Partrec.Code) (i : ℕ) :
    okQ c ((hist c i).map Prod.fst ++ [bSeq c i]) (qSeq c i) = true := by
  rw [qSeq_eq_nextQ]
  exact Nat.find_spec (exists_okQ c ((hist c i).map Prod.fst ++ [bSeq c i]))

private lemma bSeq_props (c : Nat.Partrec.Code) (i : ℕ) :
    lowerB (hist c i) < bSeq c i ∧ Nat.Prime (bSeq c i) ∧ bSeq c i % 8 = 5 ∧ Odd (bSeq c i) := by
  have h := okB_bSeq c i
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_eq_true_iff, beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, ?_⟩
  rw [Nat.odd_iff]
  omega

private lemma qSeq_gt_bSeq (c : Nat.Partrec.Code) (i : ℕ) :
    bSeq c i < qSeq c i ∧ Nat.Prime (qSeq c i) ∧ Odd (qSeq c i) := by
  have h := okQ_qSeq c i
  simp only [okQ, Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_eq_true_iff] at h
  have hlast : lastB ((hist c i).map Prod.fst ++ [bSeq c i]) = bSeq c i := by
    simp [lastB, List.reverse_append]
  have hgt : bSeq c i < qSeq c i := by simpa [hlast] using h.1.1.1
  have hpr : Nat.Prime (qSeq c i) := h.1.1.2
  have hgt3 : 3 < bSeq c i := by
    have hmod := (bSeq_props c i).2.2.1
    omega
  have hne2 : qSeq c i ≠ 2 := by omega
  exact ⟨hgt, hpr, hpr.odd_of_ne_two hne2⟩

private lemma bSeq_succ_gt_qSeq (c : Nat.Partrec.Code) (i : ℕ) : qSeq c i < bSeq c (i + 1) := by
  have hlt := (bSeq_props c (i + 1)).1
  have hlow : lowerB (hist c (i + 1)) = qSeq c i := by
    have hlen : (hist c i).length = i := hist_length c i
    have hget := hist_getElem?_eq c (show i < i + 1 by omega)
    rw [hist] at hget ⊢
    simp only [List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
    simp [lowerB, List.reverse_append, hget.2]
  simpa [hlow] using hlt

private lemma bSeq_strictMono (c : Nat.Partrec.Code) : StrictMono (bSeq c) :=
  strictMono_nat_of_lt_succ fun i => lt_trans (qSeq_gt_bSeq c i).1 (bSeq_succ_gt_qSeq c i)

private lemma qSeq_strictMono (c : Nat.Partrec.Code) : StrictMono (qSeq c) :=
  strictMono_nat_of_lt_succ fun i => lt_trans (bSeq_succ_gt_qSeq c i) (qSeq_gt_bSeq c (i + 1)).1

private lemma bSeq_ne_qSeq (c : Nat.Partrec.Code) (i j : ℕ) : bSeq c i ≠ qSeq c j := by
  by_cases h : i ≤ j
  · exact ne_of_lt (lt_of_lt_of_le (qSeq_gt_bSeq c i).1 ((qSeq_strictMono c).monotone h))
  · have hlt : j + 1 ≤ i := by omega
    exact ne_of_gt (lt_of_lt_of_le (bSeq_succ_gt_qSeq c j) ((bSeq_strictMono c).monotone hlt))

private lemma bSeq_mod_qSeq_of_lt (c : Nat.Partrec.Code) {j i : ℕ} (hji : j < i) :
    bSeq c i % qSeq c j = 1 := by
  have h := okB_bSeq c i
  simp only [okB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  have hmem : (bSeq c j, qSeq c j) ∈ hist c i := by
    have hget := hist_getElem?_eq c hji
    exact List.mem_of_getElem? hget
  have hres := h.2 (bSeq c j, qSeq c j) hmem
  rcases hres with hnot | heq
  · exfalso
    have hodd : isOddPrimeBool (qSeq c j) = true :=
      (isOddPrimeBool_eq_true_iff _).mpr ⟨(qSeq_gt_bSeq c j).2.1, (qSeq_gt_bSeq c j).2.2⟩
    rw [hodd] at hnot
    simp at hnot
  · exact heq

private lemma qSeq_mod_bSeq_of_evaln_false (c : Nat.Partrec.Code) {i s : ℕ} (his : i ≤ s)
    (heval : (c.evaln s i).isSome = false) :
    qSeq c s % bSeq c i = 1 := by
  have h := okQ_qSeq c s
  set bs := (hist c s).map Prod.fst ++ [bSeq c s]
  have hbs_len : bs.length = s + 1 := by simp [bs, hist_length]
  have hbs_get : bs[i]?.getD 0 = bSeq c i := by
    by_cases hlt : i < s
    · have hlen : i < ((hist c s).map Prod.fst).length := by simp [hist_length, hlt]
      rw [show bs[i]? = ((hist c s).map Prod.fst)[i]? from List.getElem?_append_left hlen]
      rw [List.getElem?_map, hist_getElem?_eq c hlt]
      rfl
    · have heq : i = s := by omega
      subst heq
      have hlen : ((hist c i).map Prod.fst).length = i := by simp [hist_length]
      rw [show bs[i]? = ([bSeq c i])[i - ((hist c i).map Prod.fst).length]? from
        List.getElem?_append_right (le_of_eq hlen)]
      simp [hlen]
  simp only [okQ, hbs_len, Nat.add_sub_cancel, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hres := h.1.2 i (by omega)
  rw [hbs_get] at hres
  rcases hres with hnot | heq
  · exfalso
    have hodd : isOddPrimeBool (bSeq c i) = true :=
      (isOddPrimeBool_eq_true_iff _).mpr ⟨(bSeq_props c i).2.1, (bSeq_props c i).2.2.2⟩
    simp [hodd, heval] at hnot
  · exact heq

private lemma qSeq_mod_pow_of_good (c : Nat.Partrec.Code) {s p : ℕ}
    (hps : p ≤ s) (hp_pr : Nat.Prime p) (hp_odd : Odd p)
    (hgood : ∀ i ≤ s, bSeq c i = p → (c.evaln s i).isSome = true) :
    qSeq c s % (p ^ (s + 1)) = 2 := by
  have h := okQ_qSeq c s
  set bs := (hist c s).map Prod.fst ++ [bSeq c s]
  have hbs_len : bs.length = s + 1 := by simp [bs, hist_length]
  have hbs_get : ∀ i < s + 1, bs[i]?.getD 0 = bSeq c i := by
    intro i hi
    by_cases hlt : i < s
    · have hlen : i < ((hist c s).map Prod.fst).length := by simp [hist_length, hlt]
      rw [show bs[i]? = ((hist c s).map Prod.fst)[i]? from List.getElem?_append_left hlen]
      rw [List.getElem?_map, hist_getElem?_eq c hlt]
      rfl
    · have heq : i = s := by omega
      subst heq
      have hlen : ((hist c i).map Prod.fst).length = i := by simp [hist_length]
      rw [show bs[i]? = ([bSeq c i])[i - ((hist c i).map Prod.fst).length]? from
        List.getElem?_append_right (le_of_eq hlen)]
      simp [hlen]
  have hnot_bad : isBad c bs p = false := by
    rw [Bool.eq_false_iff]
    intro hbad
    simp only [isBad, hbs_len, Nat.add_sub_cancel, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbad
    rcases hbad with ⟨i, hi, heqp, hfalse⟩
    rw [hbs_get i hi] at heqp
    have htrue := hgood i (by omega) heqp
    rw [htrue] at hfalse
    simp at hfalse
  simp only [okQ, hbs_len, Nat.add_sub_cancel, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hres := h.2 p (by omega)
  rcases hres with hnot | heq
  · exfalso
    have hodd : isOddPrimeBool p = true := (isOddPrimeBool_eq_true_iff p).mpr ⟨hp_pr, hp_odd⟩
    simp [hodd, hnot_bad] at hnot
  · exact heq

/-! ### Part 4: Algebraic & Jacobi symbol characterization of `L = ℤ[S⁻¹]` -/

private def isSNum (S : Set ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ p, Nat.Prime p → p ∣ d → p ∈ S

private lemma isSNum_one (S : Set ℕ) : isSNum S 1 :=
  ⟨Nat.one_pos, fun p hp hdvd => absurd (Nat.le_of_dvd Nat.one_pos hdvd) (not_le.mpr hp.one_lt)⟩

private lemma isSNum_mul {S : Set ℕ} {d₁ d₂ : ℕ} (h₁ : isSNum S d₁) (h₂ : isSNum S d₂) :
    isSNum S (d₁ * d₂) := by
  refine ⟨Nat.mul_pos h₁.1 h₂.1, fun p hp hdvd => ?_⟩
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact h₁.2 p hp h
  · exact h₂.2 p hp h

private lemma isSNum_of_dvd {S : Set ℕ} {d₁ d₂ : ℕ} (hpos : 0 < d₁) (hdvd : d₁ ∣ d₂)
    (h₂ : isSNum S d₂) : isSNum S d₁ :=
  ⟨hpos, fun p hp hpd => h₂.2 p hp (dvd_trans hpd hdvd)⟩

private lemma mem_adjoin_iff_frac {S : Set ℕ} (hS_prime : ∀ q ∈ S, Nat.Prime q) (z : ℚ)
    (hz : z ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)) :
    ∃ (a : ℤ) (d : ℕ), isSNum S d ∧ z = (a : ℚ) / (d : ℚ) := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨q, hqS, rfl⟩
    refine ⟨1, q, ⟨(hS_prime q hqS).pos, ?_⟩, by simp⟩
    intro p hp hpd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS_prime q hqS)).mp hpd
    rwa [heq]
  | algebraMap r =>
    exact ⟨r, 1, isSNum_one S, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨a₁, d₁, hd₁, rfl⟩
    rcases hy with ⟨a₂, d₂, hd₂, rfl⟩
    have hd₁0 : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd₁.1)
    have hd₂0 : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd₂.1)
    refine ⟨a₁ * d₂ + a₂ * d₁, d₁ * d₂, isSNum_mul hd₁ hd₂, ?_⟩
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    rcases hx with ⟨a₁, d₁, hd₁, rfl⟩
    rcases hy with ⟨a₂, d₂, hd₂, rfl⟩
    refine ⟨a₁ * a₂, d₁ * d₂, isSNum_mul hd₁ hd₂, ?_⟩
    push_cast
    ring

private lemma inv_nat_mem_adjoin_of_isSNum {S : Set ℕ} {d : ℕ} (hd : isSNum S d) :
    ((d : ℚ)⁻¹) ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S) := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      simpa using (Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)).one_mem
    · have hne1 : n ≠ 1 := hn1
      obtain ⟨p, hp_pr, hpn⟩ := Nat.exists_prime_and_dvd hne1
      obtain ⟨k, rfl⟩ := hpn
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hd; exact absurd hd.1 (by omega)
        · exact hk
      have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp_pr.one_lt
      have hpS : p ∈ S := hd.2 p hp_pr (dvd_mul_right p k)
      have hkS : isSNum S k := isSNum_of_dvd hk_pos (dvd_mul_left k p) hd
      have hpinv : (p : ℚ)⁻¹ ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S) :=
        Algebra.subset_adjoin ⟨p, hpS, rfl⟩
      have hkinv := ih k hk_lt hkS
      have heq : ((p * k : ℕ) : ℚ)⁻¹ = (p : ℚ)⁻¹ * (k : ℚ)⁻¹ := by
        push_cast; rw [mul_inv]
      rw [heq]
      exact (Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)).mul_mem hpinv hkinv

private lemma jacobiSym_eq_one_of_isSNum {p : ℕ} {S : Set ℕ} (hS : ∀ q ∈ S, jacobiSym (q : ℤ) p = 1)
    {d : ℕ} (hd : isSNum S d) : jacobiSym (d : ℤ) p = 1 := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [jacobiSym.one_left]
    · obtain ⟨q, hq_pr, hqn⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨k, rfl⟩ := hqn
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact absurd hd.1 (by simp)
        · exact hk
      have hk_lt : k < q * k := lt_mul_of_one_lt_left hk_pos hq_pr.one_lt
      have hqS : q ∈ S := hd.2 q hq_pr (dvd_mul_right q k)
      have hkS : isSNum S k := isSNum_of_dvd hk_pos (dvd_mul_left k q) hd
      rw [Nat.cast_mul, jacobiSym.mul_left, hS q hqS, ih k hk_lt hkS, one_mul]

private lemma split_S_part (S : Set ℕ) (m : ℕ) (hm : 0 < m) :
    ∃ mS m' : ℕ, m = mS * m' ∧ isSNum S mS ∧ 0 < m' ∧ ∀ p, Nat.Prime p → p ∣ m' → p ∉ S := by
  classical
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hex : ∃ p, Nat.Prime p ∧ p ∣ n ∧ p ∈ S
    · rcases hex with ⟨p, hp_pr, hpn, hpS⟩
      obtain ⟨k, rfl⟩ := hpn
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · omega
        · exact hk
      have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp_pr.one_lt
      obtain ⟨mS, m', hkm, hmS, hm'pos, hm'not⟩ := ih k hk_lt hk_pos
      refine ⟨p * mS, m', ?_, ?_, hm'pos, hm'not⟩
      · rw [hkm, mul_assoc]
      · refine isSNum_mul ⟨hp_pr.pos, fun q hq hqp => ?_⟩ hmS
        have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp
        rwa [heq]
    · push Not at hex
      exact ⟨1, n, (one_mul n).symm, isSNum_one S, hm, hex⟩

/-! ### Part 5: Computable bounded search & oracle reduction helpers -/

private noncomputable def anyLt (f : ℕ → ℕ → Bool) (x : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => anyLt f x k || f x k

private lemma computable_anyLt {f : ℕ → ℕ → Bool} (hf : Computable₂ f) :
    Computable₂ (anyLt f) := by
  refine (Computable.nat_rec Computable.snd (Computable.const false)
    (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).to₂).of_eq ?_
  rintro ⟨x, k⟩
  induction k with
  | zero => rfl
  | succ n ih => simp only [anyLt, ih]

private lemma anyLt_eq_true_iff (f : ℕ → ℕ → Bool) (x k : ℕ) :
    anyLt f x k = true ↔ ∃ i < k, f x i = true := by
  induction k with
  | zero => simp [anyLt]
  | succ n ih =>
    simp only [anyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hfi⟩ | hfn)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
      · exact ⟨n, Nat.lt_succ_self n, hfn⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hfi⟩
      · exact Or.inr hfi

private noncomputable def findIdxUpTo (f : ℕ → ℕ) (x : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => cond (f k == x) (some k) (findIdxUpTo f x k)

private lemma computable_findIdxUpTo {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (findIdxUpTo f) := by
  refine (Computable.nat_rec Computable.snd (Computable.const (none : Option ℕ))
    (Computable.cond
      (Primrec.beq.to_comp.comp (hf.comp (Computable.fst.comp Computable.snd))
        (Computable.fst.comp Computable.fst))
      (Primrec.option_some.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂).of_eq ?_
  rintro ⟨x, k⟩
  induction k with
  | zero => rfl
  | succ n ih => simp only [findIdxUpTo, ih]

private lemma findIdxUpTo_eq_some {f : ℕ → ℕ} {x k i : ℕ}
    (h : findIdxUpTo f x k = some i) : i < k ∧ f i = x := by
  induction k with
  | zero => simp [findIdxUpTo] at h
  | succ n ih =>
    simp only [findIdxUpTo] at h
    cases hcond : (f n == x)
    · rw [hcond, Bool.cond_false] at h
      obtain ⟨hlt, hfi⟩ := ih h
      exact ⟨Nat.lt_succ_of_lt hlt, hfi⟩
    · rw [hcond, Bool.cond_true, Option.some.injEq] at h
      subst h
      exact ⟨Nat.lt_succ_self n, beq_iff_eq.mp hcond⟩

private lemma findIdxUpTo_eq_none {f : ℕ → ℕ} {x k : ℕ}
    (h : findIdxUpTo f x k = none) : ∀ i < k, f i ≠ x := by
  induction k with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [findIdxUpTo] at h
    cases hcond : (f n == x)
    · rw [hcond, Bool.cond_false] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih h i hlt
      · exact beq_eq_false_iff_ne.mp hcond
    · rw [hcond, Bool.cond_true] at h
      cases h

/-! ### Part 6: Main construction and oracle equivalences -/

private lemma rePred_to_code {W : ℕ → Prop} (hW : REPred W) :
    ∃ c : Nat.Partrec.Code, ∀ n : ℕ, W n ↔ ∃ s : ℕ, (c.evaln s n).isSome = true := by
  have hf : Partrec (fun n : ℕ =>
      (Part.assert (W n) fun _ => Part.some ()).map (fun _ => (0 : ℕ))) :=
    hW.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf)
  refine ⟨c, fun n => ?_⟩
  constructor
  · intro hWn
    have hmem : (0 : ℕ) ∈ c.eval n := by
      rw [hc]
      simp [Part.mem_map_iff, Part.mem_assert_iff, hWn]
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    exact ⟨s, Option.isSome_iff_exists.mpr ⟨0, hs⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
    have hmem : y ∈ c.eval n := Nat.Partrec.Code.evaln_sound hy
    rw [hc] at hmem
    simp only [Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff, exists_prop] at hmem
    rcases hmem with ⟨_, ⟨hWn, _⟩, _⟩
    exact hWn

private lemma evaln_isSome_mono (c : Nat.Partrec.Code) {s₁ s₂ n : ℕ} (hle : s₁ ≤ s₂)
    (h : (c.evaln s₁ n).isSome = true) : (c.evaln s₂ n).isSome = true := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono hle hy⟩

private lemma oracle_equiv_of_sol_iff
    {W : ℕ → Prop} {L : Subalgebra ℤ ℚ} {b : ℕ → ℕ}
    (hb_comp : Computable b) (hb_mono : StrictMono b)
    (hb_pr : ∀ i, Nat.Prime (b i)) (hb_odd : ∀ i, Odd (b i))
    (hsol_iff : ∀ m : ℕ, 0 < m →
      ((∃ x ∈ L, ∃ y ∈ L, (2 + (m : ℚ) * x) * y = 1) ↔ Odd m ∧ (∀ i, b i ∣ m → W i)))
    (n : ℕ) :
    let Q := fun z : Fin (n + 1) → ℚ =>
      if n = 0 then z 0
      else z 0 * z (Fin.ofNat (n + 1) 1) + ∑ i : Fin (n + 1), if i.val ≥ 2 then z i ^ 2 else 0
    let good := fun m : ℕ =>
      Nat.Prime m ∧ ∃ (z : Fin (n + 1) → ℚ) (y : ℚ), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2 + (m : ℚ) * Q z) * y = 1
    (∃ g : (ℕ × Bool × List (ℕ × Bool)) → Prop, REPred g ∧ ∀ x : ℕ, ∀ v : Bool,
      ((∃ l, g (x, v, l) ∧ ∀ p ∈ l, (p.2 = true ↔ W p.1)) ↔ (v = true ↔ good x))) ∧
    (∃ g : (ℕ × Bool × List (ℕ × Bool)) → Prop, REPred g ∧ ∀ x : ℕ, ∀ v : Bool,
      ((∃ l, g (x, v, l) ∧ ∀ p ∈ l, (p.2 = true ↔ good p.1)) ↔ (v = true ↔ W x))) := by
  let Q := fun z : Fin (n + 1) → ℚ =>
    if n = 0 then z 0
    else z 0 * z (Fin.ofNat (n + 1) 1) + ∑ i : Fin (n + 1), if i.val ≥ 2 then z i ^ 2 else 0
  let good := fun m : ℕ =>
    Nat.Prime m ∧ ∃ (z : Fin (n + 1) → ℚ) (y : ℚ), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2 + (m : ℚ) * Q z) * y = 1
  have hQ_range : ∀ m : ℕ,
      (∃ (z : Fin (n + 1) → ℚ) (y : ℚ), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2 + (m : ℚ) * Q z) * y = 1) ↔
      (∃ x ∈ L, ∃ y ∈ L, (2 + (m : ℚ) * x) * y = 1) := by
    intro m
    constructor
    · rintro ⟨z, y, hzL, hyL, hzy⟩
      have hQzL : Q z ∈ L := by
        dsimp only [Q]
        split_ifs
        · exact hzL 0
        · refine L.add_mem (L.mul_mem (hzL 0) (hzL (Fin.ofNat (n + 1) 1))) ?_
          refine L.sum_mem fun i _ => ?_
          split_ifs
          · exact L.pow_mem (hzL i) 2
          · exact L.zero_mem
      exact ⟨Q z, hQzL, y, hyL, hzy⟩
    · rintro ⟨x, hxL, y, hyL, hxy⟩
      by_cases hn0 : n = 0
      · refine ⟨fun _ => x, y, fun _ => hxL, hyL, ?_⟩
        simpa [Q, hn0] using hxy
      · let z : Fin (n + 1) → ℚ := fun i => if i.val = 0 then x else if i.val = 1 then 1 else 0
        have hzL : ∀ i, z i ∈ L := by
          intro i
          dsimp only [z]
          split_ifs
          · exact hxL
          · exact L.one_mem
          · exact L.zero_mem
        have hQz : Q z = x := by
          dsimp only [Q]
          rw [if_neg hn0]
          have hz0 : z 0 = x := by simp [z]
          have h1val : (Fin.ofNat (n + 1) 1).val = 1 := by
            simp only [Fin.val_ofNat]
            exact Nat.mod_eq_of_lt (by omega)
          have hz1 : z (Fin.ofNat (n + 1) 1) = 1 := by
            dsimp only [z]
            rw [h1val]
            simp
          have hsum0 : (∑ i : Fin (n + 1), if i.val ≥ 2 then z i ^ 2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            split_ifs with hi
            · have hi0 : i.val ≠ 0 := by omega
              have hi1 : i.val ≠ 1 := by omega
              dsimp only [z]
              rw [if_neg hi0, if_neg hi1]
              simp
            · rfl
          rw [hz0, hz1, mul_one, hsum0, add_zero]
        exact ⟨z, y, hzL, hyL, by rwa [hQz]⟩
  have hgood_iff : ∀ m : ℕ, good m ↔ Nat.Prime m ∧ Odd m ∧ ∀ i, b i = m → W i := by
    intro m
    dsimp only [good]
    rw [hQ_range]
    constructor
    · rintro ⟨hm_pr, hsol⟩
      have ⟨hm_odd, hWdvd⟩ := (hsol_iff m hm_pr.pos).mp hsol
      exact ⟨hm_pr, hm_odd, fun i hbi => hWdvd i (by rw [hbi])⟩
    · rintro ⟨hm_pr, hm_odd, hWeq⟩
      refine ⟨hm_pr, (hsol_iff m hm_pr.pos).mpr ⟨hm_odd, fun i hbi => ?_⟩⟩
      exact hWeq i ((Nat.prime_dvd_prime_iff_eq (hb_pr i) hm_pr).mp hbi)
  constructor
  · let g₁Bool : ℕ × Bool × List (ℕ × Bool) → Bool := fun p =>
      cond (isOddPrimeBool p.1)
        (Option.casesOn (findIdxUpTo b p.1 (p.1 + 1))
          (decide (p.2.1 = true) && decide (p.2.2 = []))
          (fun i => decide (p.2.2 = [(i, p.2.1)])))
        (decide (p.2.1 = false) && decide (p.2.2 = []))
    have hg₁_comp : Computable g₁Bool := by
      have hf1 : Computable (fun p : ℕ × Bool × List (ℕ × Bool) => isOddPrimeBool p.1) :=
        primrec_isOddPrimeBool.to_comp.comp Computable.fst
      have hfind : Computable (fun p : ℕ × Bool × List (ℕ × Bool) => findIdxUpTo b p.1 (p.1 + 1)) :=
        (computable_findIdxUpTo hb_comp).comp Computable.fst (Primrec.succ.to_comp.comp Computable.fst)
      have hnone : Computable (fun p : ℕ × Bool × List (ℕ × Bool) => decide (p.2.1 = true) && decide (p.2.2 = [])) :=
        Primrec.and.to_comp.comp
          (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const true))
          (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const ([] : List (ℕ × Bool))))
      have hsome : Computable₂ (fun (p : ℕ × Bool × List (ℕ × Bool)) (i : ℕ) =>
          decide (p.2.2 = [(i, p.2.1)])) :=
        (Primrec.eq.decide.to_comp.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst))
          (Computable.list_cons.comp
            (Computable.pair Computable.snd (Computable.fst.comp (Computable.snd.comp Computable.fst)))
            (Computable.const ([] : List (ℕ × Bool))))).to₂
      have hfalse : Computable (fun p : ℕ × Bool × List (ℕ × Bool) => decide (p.2.1 = false) && decide (p.2.2 = [])) :=
        Primrec.and.to_comp.comp
          (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const false))
          (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const ([] : List (ℕ × Bool))))
      exact Computable.cond hf1 (Computable.option_casesOn hfind hnone hsome) hfalse
    refine ⟨fun p => g₁Bool p = true,
      (ComputablePred.computable_iff.mpr ⟨g₁Bool, hg₁_comp, rfl⟩).to_re, ?_⟩
    intro x v
    change (∃ l, g₁Bool (x, v, l) = true ∧ ∀ p ∈ l, (p.2 = true ↔ W p.1)) ↔ (v = true ↔ good x)
    rw [hgood_iff x]
    by_cases hodd : isOddPrimeBool x = true
    · have ⟨hx_pr, hx_odd⟩ := (isOddPrimeBool_eq_true_iff x).mp hodd
      cases hidx : findIdxUpTo b x (x + 1) with
      | none =>
        have hno : ∀ i, b i ≠ x := by
          intro i hbi
          have hle : i < x + 1 := Nat.lt_succ_of_le (hbi ▸ hb_mono.id_le i)
          exact findIdxUpTo_eq_none hidx i hle hbi
        have hgood_true : Nat.Prime x ∧ Odd x ∧ ∀ i, b i = x → W i :=
          ⟨hx_pr, hx_odd, fun i hbi => absurd hbi (hno i)⟩
        rw [iff_true_intro hgood_true, iff_true]
        simp only [g₁Bool, hodd, Bool.cond_true, hidx, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨hv, _⟩, _⟩; exact hv
        · intro hv; exact ⟨[], ⟨hv, rfl⟩, by simp⟩
      | some i =>
        have ⟨_, hbi⟩ := findIdxUpTo_eq_some hidx
        have hgood_Wi : (Nat.Prime x ∧ Odd x ∧ ∀ j, b j = x → W j) ↔ W i := by
          constructor
          · intro h; exact h.2.2 i hbi
          · intro hWi
            refine ⟨hx_pr, hx_odd, fun j hbj => ?_⟩
            have hji : j = i := hb_mono.injective (hbj.trans hbi.symm)
            rwa [hji]
        simp only [g₁Bool, hodd, Bool.cond_true, hidx, decide_eq_true_eq, hgood_Wi]
        constructor
        · rintro ⟨l, rfl, hall⟩
          exact hall (i, v) (by simp)
        · intro hv
          exact ⟨[(i, v)], rfl, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hv⟩
    · have hodd_f : isOddPrimeBool x = false := Bool.eq_false_iff.mpr hodd
      have hnot_good : ¬ (Nat.Prime x ∧ Odd x ∧ ∀ i, b i = x → W i) := by
        intro h
        exact hodd ((isOddPrimeBool_eq_true_iff x).mpr ⟨h.1, h.2.1⟩)
      simp only [g₁Bool, hodd_f, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq, hnot_good, iff_false]
      constructor
      · rintro ⟨_, ⟨hv, _⟩, _⟩; simp [hv]
      · intro hv
        have hvf : v = false := by cases v <;> simp_all
        exact ⟨[], ⟨hvf, rfl⟩, by simp⟩
  · let g₂Bool : ℕ × Bool × List (ℕ × Bool) → Bool := fun p =>
      decide (p.2.2 = [(b p.1, p.2.1)])
    have hg₂_comp : Computable g₂Bool :=
      Primrec.eq.decide.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (Computable.list_cons.comp
          (Computable.pair (hb_comp.comp Computable.fst) (Computable.fst.comp Computable.snd))
          (Computable.const ([] : List (ℕ × Bool))))
    refine ⟨fun p => g₂Bool p = true,
      (ComputablePred.computable_iff.mpr ⟨g₂Bool, hg₂_comp, rfl⟩).to_re, ?_⟩
    intro x v
    change (∃ l, g₂Bool (x, v, l) = true ∧ ∀ p ∈ l, (p.2 = true ↔ good p.1)) ↔ (v = true ↔ W x)
    have hgbx : good (b x) ↔ W x := by
      rw [hgood_iff (b x)]
      constructor
      · intro h; exact h.2.2 x rfl
      · intro hWx
        refine ⟨hb_pr x, hb_odd x, fun i hbi => ?_⟩
        have hix : i = x := hb_mono.injective hbi
        rwa [hix]
    simp only [g₂Bool, decide_eq_true_eq]
    constructor
    · rintro ⟨l, rfl, hall⟩
      exact (hall (b x, v) (by simp)).trans hgbx
    · intro hv
      refine ⟨[(b x, v)], rfl, fun p hp => ?_⟩
      simp only [List.mem_singleton] at hp
      subst hp
      exact hv.trans hgbx.symm

theorem main_proof (W : ℕ → Prop) (hW : REPred W) (_hInf : Set.Infinite {i | ¬ W i}) :
    ∃ S : Set ℕ, S.Infinite ∧ ComputablePred (fun q => q ∈ S) ∧ (∀ q ∈ S, Nat.Prime q ∧ Odd q) ∧
      let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
      ∃ b : ℕ → ℕ, Computable b ∧ StrictMono b ∧ (∀ i, Nat.Prime (b i) ∧ b i ∉ S) ∧
        (∀ m : ℕ, 0 < m → ((∃ x ∈ L, ∃ y ∈ L, (2 + m * x) * y = 1) ↔ Odd m ∧ (∀ i, b i ∣ m → W i))) ∧
        ∀ n : ℕ,
          let Q := fun z : Fin (n + 1) → ℚ =>
            if n = 0 then z 0
            else z 0 * z (Fin.ofNat (n + 1) 1) + ∑ i : Fin (n + 1), if i.val ≥ 2 then z i ^ 2 else 0
          let good := fun m : ℕ =>
            Nat.Prime m ∧ ∃ (z : Fin (n + 1) → ℚ) (y : ℚ), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2 + m * Q z) * y = 1
          (∃ g : (ℕ × Bool × List (ℕ × Bool)) → Prop, REPred g ∧ ∀ x : ℕ, ∀ v : Bool,
            ((∃ l, g (x, v, l) ∧ ∀ p ∈ l, (p.2 = true ↔ W p.1)) ↔ (v = true ↔ good x))) ∧
          (∃ g : (ℕ × Bool × List (ℕ × Bool)) → Prop, REPred g ∧ ∀ x : ℕ, ∀ v : Bool,
            ((∃ l, g (x, v, l) ∧ ∀ p ∈ l, (p.2 = true ↔ good p.1)) ↔ (v = true ↔ W x))) := by
  classical
  obtain ⟨c, hcW⟩ := rePred_to_code hW
  let S : Set ℕ := Set.range (qSeq c)
  let L : Subalgebra ℤ ℚ := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
  let b : ℕ → ℕ := bSeq c
  have hS_inf : S.Infinite := Set.infinite_range_of_injective (qSeq_strictMono c).injective
  have hS_prime_odd : ∀ q ∈ S, Nat.Prime q ∧ Odd q := by
    rintro q ⟨i, rfl⟩
    exact (qSeq_gt_bSeq c i).2
  have hS_comp : ComputablePred (fun q => q ∈ S) := by
    let chk : ℕ → Bool := fun q => anyLt (fun x i => qSeq c i == x) q (q + 1)
    have hchk_comp : Computable chk := by
      have hf : Computable₂ (fun x i : ℕ => qSeq c i == x) :=
        (Primrec.beq.to_comp.comp ((computable_qSeq c).comp Computable.snd) Computable.fst).to₂
      exact (computable_anyLt hf).comp Computable.id Primrec.succ.to_comp
    have hchk_iff : ∀ q : ℕ, chk q = true ↔ q ∈ S := by
      intro q
      simp only [chk, anyLt_eq_true_iff, beq_iff_eq]
      constructor
      · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
      · rintro ⟨i, rfl⟩
        have hle : i ≤ qSeq c i := (qSeq_strictMono c).id_le i
        exact ⟨i, by omega, rfl⟩
    exact ComputablePred.of_eq
      (ComputablePred.computable_iff.mpr ⟨chk, hchk_comp, rfl⟩)
      hchk_iff
  have hb_comp : Computable b := computable_bSeq c
  have hb_mono : StrictMono b := bSeq_strictMono c
  have hb_prop : ∀ i, Nat.Prime (b i) ∧ b i ∉ S := by
    intro i
    refine ⟨(bSeq_props c i).2.1, ?_⟩
    rintro ⟨j, hj⟩
    exact bSeq_ne_qSeq c i j hj.symm
  have hsol_iff : ∀ m : ℕ, 0 < m →
      ((∃ x ∈ L, ∃ y ∈ L, (2 + (m : ℚ) * x) * y = 1) ↔ Odd m ∧ (∀ i, b i ∣ m → W i)) := by
    intro m hm
    constructor
    · rintro ⟨x, hxL, y, hyL, hxy⟩
      obtain ⟨a₁, d₁, hd₁, rfl⟩ := mem_adjoin_iff_frac (fun q hq => (hS_prime_odd q hq).1) x hxL
      obtain ⟨a₂, d₂, hd₂, rfl⟩ := mem_adjoin_iff_frac (fun q hq => (hS_prime_odd q hq).1) y hyL
      have hd₁0 : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd₁.1)
      have hd₂0 : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd₂.1)
      have heqQ : (((2 * (d₁ : ℤ) + (m : ℤ) * a₁) * a₂ : ℤ) : ℚ) = (((d₁ : ℤ) * (d₂ : ℤ) : ℤ) : ℚ) := by
        push_cast
        have hmul := congrArg (· * ((d₁ : ℚ) * (d₂ : ℚ))) hxy
        field_simp at hmul
        linarith
      have heqZ : (2 * (d₁ : ℤ) + (m : ℤ) * a₁) * a₂ = (d₁ : ℤ) * (d₂ : ℤ) :=
        Int.cast_injective heqQ
      have hm_odd : Odd m := by
        by_contra hnot
        have heven : Even m := Nat.not_odd_iff_even.mp hnot
        have h2m : (2 : ℤ) ∣ (m : ℤ) := by
          rcases heven with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        have h2lhs : (2 : ℤ) ∣ (2 * (d₁ : ℤ) + (m : ℤ) * a₁) * a₂ :=
          dvd_mul_of_dvd_left (dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_left h2m a₁)) a₂
        rw [heqZ] at h2lhs
        have h2nat : 2 ∣ d₁ * d₂ := by
          have h2z : ((2 : ℕ) : ℤ) ∣ ((d₁ * d₂ : ℕ) : ℤ) := by simpa [Nat.cast_mul] using h2lhs
          exact Int.natCast_dvd_natCast.mp h2z
        have h2S : 2 ∈ S := by
          rcases Nat.prime_two.dvd_mul.mp h2nat with h | h
          · exact hd₁.2 2 Nat.prime_two h
          · exact hd₂.2 2 Nat.prime_two h
        exact Nat.not_even_iff_odd.mpr (hS_prime_odd 2 h2S).2 even_two
      refine ⟨hm_odd, fun i hbi => ?_⟩
      by_contra hnW
      set p : ℕ := b i
      have hp_pr : Nat.Prime p := (bSeq_props c i).2.1
      have hp_mod8 : p % 8 = 5 := (bSeq_props c i).2.2.1
      have hp_odd : Odd p := (bSeq_props c i).2.2.2
      have hp_mod4 : p % 4 = 1 := by omega
      have hS_jac : ∀ q ∈ S, jacobiSym (q : ℤ) p = 1 := by
        rintro q ⟨s, rfl⟩
        by_cases hsi : s < i
        · have hq_odd : Odd (qSeq c s) := (qSeq_gt_bSeq c s).2.2
          have hq_gt1 : 1 < qSeq c s := (qSeq_gt_bSeq c s).2.1.one_lt
          have hmod : p % qSeq c s = 1 := bSeq_mod_qSeq_of_lt c hsi
          rw [jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hp_mod4]
          have hmodZ : (p : ℤ) % (qSeq c s : ℕ) = (1 : ℤ) % (qSeq c s : ℕ) := by
            have h1 : ((p % qSeq c s : ℕ) : ℤ) = ((1 % qSeq c s : ℕ) : ℤ) := by
              rw [hmod, Nat.mod_eq_of_lt hq_gt1]
            simpa [Int.natCast_emod] using h1
          rw [jacobiSym.mod_left' hmodZ, jacobiSym.one_left]
        · have his : i ≤ s := by omega
          have heval_f : (c.evaln s i).isSome = false := by
            rw [Bool.eq_false_iff]
            intro htrue
            exact hnW ((hcW i).mpr ⟨s, htrue⟩)
          have hmod : qSeq c s % p = 1 := qSeq_mod_bSeq_of_evaln_false c his heval_f
          have hmodZ : (qSeq c s : ℤ) % (p : ℕ) = (1 : ℤ) % (p : ℕ) := by
            have h1 : ((qSeq c s % p : ℕ) : ℤ) = ((1 % p : ℕ) : ℤ) := by
              rw [hmod, Nat.mod_eq_of_lt hp_pr.one_lt]
            simpa [Int.natCast_emod] using h1
          rw [jacobiSym.mod_left' hmodZ, jacobiSym.one_left]
      have hjd₁ : jacobiSym (d₁ : ℤ) p = 1 := jacobiSym_eq_one_of_isSNum hS_jac hd₁
      have hjd₂ : jacobiSym (d₂ : ℤ) p = 1 := jacobiSym_eq_one_of_isSNum hS_jac hd₂
      have ha₂_ne : a₂ ≠ 0 := by
        intro ha0
        rw [ha0, mul_zero] at heqZ
        have hpos : (0 : ℤ) < (d₁ : ℤ) * (d₂ : ℤ) :=
          Int.mul_pos (Int.natCast_pos.mpr hd₁.1) (Int.natCast_pos.mpr hd₂.1)
        omega
      have ha₂_dvd : a₂.natAbs ∣ d₁ * d₂ := by
        have hdz : a₂ ∣ ((d₁ * d₂ : ℕ) : ℤ) := ⟨2 * (d₁ : ℤ) + (m : ℤ) * a₁, by
          push_cast; linear_combination -heqZ⟩
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdz
      have ha₂_isS : isSNum S a₂.natAbs :=
        isSNum_of_dvd (Int.natAbs_pos.mpr ha₂_ne) ha₂_dvd (isSNum_mul hd₁ hd₂)
      have hja₂_abs : jacobiSym (a₂.natAbs : ℤ) p = 1 :=
        jacobiSym_eq_one_of_isSNum hS_jac ha₂_isS
      have hja₂ : jacobiSym a₂ p = 1 := by
        rcases Int.natAbs_eq a₂ with hpos | hneg
        · rw [hpos]; exact hja₂_abs
        · rw [hneg, neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hp_odd,
            ZMod.χ₄_nat_one_mod_four hp_mod4, hja₂_abs, one_mul]
      have hj2 : jacobiSym 2 p = -1 := by
        rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]
        have h2ne : p % 2 ≠ 0 := by omega
        have h8ne : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
        simp [h2ne, h8ne]
      have hmod_lhs : ((2 * (d₁ : ℤ) + (m : ℤ) * a₁) * a₂) % (p : ℕ) = (2 * (d₁ : ℤ) * a₂) % (p : ℕ) := by
        obtain ⟨k, hk⟩ := hbi
        have hmZ : (m : ℤ) = (p : ℤ) * (k : ℤ) := by exact_mod_cast hk
        have hid : (2 * (d₁ : ℤ) + (m : ℤ) * a₁) * a₂ =
            2 * (d₁ : ℤ) * a₂ + (p : ℤ) * ((k : ℤ) * a₁ * a₂) := by
          rw [hmZ]; ring
        rw [hid, Int.add_mul_emod_self_left]
      have hlhs : jacobiSym ((2 * (d₁ : ℤ) + (m : ℤ) * a₁) * a₂) p = -1 := by
        rw [jacobiSym.mod_left' hmod_lhs, jacobiSym.mul_left, jacobiSym.mul_left,
          hj2, hjd₁, hja₂]
        norm_num
      have hrhs : jacobiSym ((d₁ : ℤ) * (d₂ : ℤ)) p = 1 := by
        rw [jacobiSym.mul_left, hjd₁, hjd₂, one_mul]
      rw [heqZ] at hlhs
      omega
    · rintro ⟨hm_odd, hW_dvd⟩
      obtain ⟨mS, m', hm_eq, hmS, hm'pos, _⟩ := split_S_part S m hm
      have hm'_dvd_m : m' ∣ m := ⟨mS, by rw [hm_eq, mul_comm]⟩
      have hm'_odd : Odd m' := by
        by_contra hnot
        have h2m' : 2 ∣ m' := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
        exact Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr (dvd_trans h2m' hm'_dvd_m))
      let tOf : ℕ → ℕ := fun i =>
        if h : b i ∣ m' then
          Classical.choose ((hcW i).mp (hW_dvd i (dvd_trans h hm'_dvd_m)))
        else 0
      let s : ℕ := max m' ((Finset.range (m' + 1)).sup tOf)
      have hqs_gt2 : 2 ≤ qSeq c s := by
        have h1 := (qSeq_gt_bSeq c s).2.1.two_le
        exact h1
      have hpp_dvd : ∀ p ∈ m'.primeFactors, p ^ (m'.factorization p) ∣ (qSeq c s - 2) := by
        intro p hp
        have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ m' := Nat.dvd_of_mem_primeFactors hp
        have hp_odd : Odd p := by
          by_contra hnot
          have h2p : 2 ∣ p := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
          exact Nat.not_even_iff_odd.mpr hm'_odd (even_iff_two_dvd.mpr (dvd_trans h2p hp_dvd))
        have hp_le_m' : p ≤ m' := Nat.le_of_dvd hm'pos hp_dvd
        have hp_le_s : p ≤ s := le_trans hp_le_m' (le_max_left _ _)
        have hgood : ∀ i ≤ s, b i = p → (c.evaln s i).isSome = true := by
          intro i _ hbi
          have hbi_dvd : b i ∣ m' := by rwa [hbi]
          have hi_le_m' : i ≤ m' := le_trans (hb_mono.id_le i) (by rw [hbi]; exact hp_le_m')
          have hi_mem : i ∈ Finset.range (m' + 1) := Finset.mem_range.mpr (by omega)
          have ht_le : tOf i ≤ s := le_trans (Finset.le_sup (f := tOf) hi_mem) (le_max_right _ _)
          have hspec : (c.evaln (tOf i) i).isSome = true := by
            simp only [tOf, hbi_dvd, ↓reduceDIte]
            exact Classical.choose_spec ((hcW i).mp (hW_dvd i (dvd_trans hbi_dvd hm'_dvd_m)))
          exact evaln_isSome_mono c ht_le hspec
        have hqmod : qSeq c s % (p ^ (s + 1)) = 2 :=
          qSeq_mod_pow_of_good c hp_le_s hp_pr hp_odd hgood
        have hps_dvd : p ^ (s + 1) ∣ (qSeq c s - 2) := by
          refine ⟨qSeq c s / (p ^ (s + 1)), ?_⟩
          have hdm := Nat.div_add_mod (qSeq c s) (p ^ (s + 1))
          omega
        have hvp_le : m'.factorization p ≤ s + 1 := by
          have hpow_le : p ^ (m'.factorization p) ≤ m' :=
            Nat.le_of_dvd hm'pos (Nat.ordProj_dvd m' p)
          have hlt : m'.factorization p < p ^ (m'.factorization p) :=
            Nat.lt_pow_self hp_pr.one_lt
          have hm'_le_s : m' ≤ s := le_max_left _ _
          omega
        exact dvd_trans (Nat.pow_dvd_pow p hvp_le) hps_dvd
      have hm'_dvd : m' ∣ (qSeq c s - 2) := by
        have hprod_eq : ∏ p ∈ m'.primeFactors, p ^ (m'.factorization p) = m' := by
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hm'pos)
        rw [← hprod_eq]
        refine nat_finset_prod_dvd_of_coprime ?_ hpp_dvd
        intro p₁ hp₁ p₂ hp₂ hne
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
          (Nat.prime_of_mem_primeFactors hp₂)).mpr hne).pow _ _
      obtain ⟨k, hk⟩ := hm'_dvd
      have h2mk : 2 + m' * k = qSeq c s := by omega
      refine ⟨(k : ℚ) * (mS : ℚ)⁻¹,
        L.mul_mem (L.natCast_mem k) (inv_nat_mem_adjoin_of_isSNum hmS),
        (qSeq c s : ℚ)⁻¹,
        Algebra.subset_adjoin ⟨qSeq c s, ⟨s, rfl⟩, rfl⟩, ?_⟩
      have hmS0 : (mS : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmS.1)
      have hq0 : (qSeq c s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qSeq_gt_bSeq c s).2.1.ne_zero
      have h2mkQ : (2 : ℚ) + (m' : ℚ) * (k : ℚ) = (qSeq c s : ℚ) := by exact_mod_cast h2mk
      rw [hm_eq, Nat.cast_mul]
      field_simp [hmS0, hq0]
      linarith
  refine ⟨S, hS_inf, hS_comp, hS_prime_odd, b, hb_comp, hb_mono, hb_prop, hsol_iff, ?_⟩
  exact oracle_equiv_of_sol_iff hb_comp hb_mono (fun i => (hb_prop i).1)
    (fun i => (bSeq_props c i).2.2.2) hsol_iff

end PrimeOracleEquivalenceAux

theorem Conjectures.CenterManuscripts.PrimeOracleEquivalence : (by
  classical
  exact ∀ W : ℕ → Prop, REPred W → Set.Infinite {i | ¬ W i} → ∃ S : Set ℕ, S.Infinite ∧ ComputablePred (fun q => q ∈ S) ∧ (∀ q ∈ S, Nat.Prime q ∧ Odd q) ∧ let L := Algebra.adjoin ℤ ((fun q : ℕ => (q:ℚ)⁻¹) '' S); ∃ b : ℕ → ℕ, Computable b ∧ StrictMono b ∧ (∀ i, Nat.Prime (b i) ∧ b i ∉ S) ∧ (∀ m : ℕ, 0 < m → ((∃ x ∈ L, ∃ y ∈ L, (2+m*x)*y=1) ↔ Odd m ∧ (∀ i, b i ∣ m → W i))) ∧ ∀ n : ℕ, let Q := fun z : Fin (n+1) → ℚ => if n = 0 then z 0 else z 0*z (Fin.ofNat (n+1) 1) + ∑ i : Fin (n+1), if i.val ≥ 2 then z i ^ 2 else 0; let good := fun m : ℕ => Nat.Prime m ∧ ∃ (z : Fin (n+1) → ℚ) (y : ℚ), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2+m*Q z)*y=1; (∃ g : (ℕ × Bool × List (ℕ × Bool)) → Prop, REPred g ∧ ∀ x : ℕ, ∀ v : Bool, ((∃ l, g (x,v,l) ∧ ∀ p ∈ l, (p.2 = true ↔ W p.1)) ↔ (v = true ↔ good x))) ∧ (∃ g : (ℕ × Bool × List (ℕ × Bool)) → Prop, REPred g ∧ ∀ x : ℕ, ∀ v : Bool, ((∃ l, g (x,v,l) ∧ ∀ p ∈ l, (p.2 = true ↔ good p.1)) ↔ (v = true ↔ W x)))) := by
  classical
  intro W hW hInf
  exact PrimeOracleEquivalenceAux.main_proof W hW hInf

