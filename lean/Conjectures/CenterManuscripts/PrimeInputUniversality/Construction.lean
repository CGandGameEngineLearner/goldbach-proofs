import Mathlib
import Conjectures.CenterManuscripts.PrimeInputUniversality.KroneckerSplit

namespace PrimeInputUniversality

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || !(Nat.mod p d == 0))

private lemma primrec_isPrimeB : Primrec isPrimeB := by
  unfold isPrimeB
  refine Primrec.and.comp (Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.id) ?_
  refine Primrec.list_all Primrec.list_range ?_
  refine (Primrec.or.comp (Primrec.nat_lt.decide.comp Primrec.snd (Primrec.const 2))
    (Primrec.not.comp (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd)
      (Primrec.const 0)))).to₂

private lemma isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ Nat.Prime p := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun m hm2 hmp hdvd => ?_⟩
    rcases hall m hmp with hlt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hp2, hmin⟩
    refine ⟨hp2, fun d hdp => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right
      intro hmod
      exact hmin d (by omega) hdp (Nat.dvd_of_mod_eq_zero hmod)

private lemma primrec₂_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h := Primrec.list_foldr
    (f := fun p : ℕ × ℕ => List.range p.2)
    (g := fun _ : ℕ × ℕ => 1)
    (h := fun (p : ℕ × ℕ) (ih : ℕ × ℕ) => ih.2 * p.1)
    (Primrec.list_range.comp Primrec.snd)
    (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂
  have hfold : ∀ (a : ℕ) (l : List ℕ), l.foldr (fun _ acc => acc * a) 1 = a ^ l.length := by
    intro a l
    induction l with
    | nil => rfl
    | cons _ tl ih => simp [ih, pow_succ]
  exact (h.of_eq fun p => by
    change (List.range p.2).foldr (fun _ acc => acc * p.1) 1 = p.1 ^ p.2
    rw [hfold, List.length_range]).to₂

private def isPowResidueB (p l a : ℕ) : Bool :=
  (List.range p).any (fun x => Nat.mod (x ^ l) p == Nat.mod a p)

private lemma primrec_isPowResidueB :
    Primrec (fun t : ℕ × ℕ × ℕ => isPowResidueB t.1 t.2.1 t.2.2) := by
  unfold isPowResidueB
  have h1 : Primrec (fun t : ℕ × ℕ × ℕ =>
      !((List.range t.1).all (fun x => !(Nat.mod (x ^ t.2.1) t.1 == Nat.mod t.2.2 t.1)))) := by
    refine Primrec.not.comp (Primrec.list_all (Primrec.list_range.comp Primrec.fst) ?_)
    refine (Primrec.not.comp (Primrec.beq.comp
      (Primrec.nat_mod.comp
        (primrec₂_nat_pow.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_mod.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.fst)))).to₂
  exact h1.of_eq fun t => by
    simp only [List.any_eq_not_all_not]

private lemma isPowResidueB_iff {p : ℕ} (hp : 0 < p) (l a : ℕ) :
    isPowResidueB p l a = true ↔ ∃ x : ZMod p, x ^ l = (a : ZMod p) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  unfold isPowResidueB
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨x, _, hmod⟩
    refine ⟨(x : ZMod p), ?_⟩
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff' (x ^ l) a p).mpr hmod
  · rintro ⟨x, hx⟩
    refine ⟨x.val, ZMod.val_lt x, ?_⟩
    have hcast : ((x.val ^ l : ℕ) : ZMod p) = (a : ZMod p) := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val, hx]
    exact (ZMod.natCast_eq_natCast_iff' (x.val ^ l) a p).mp hcast

private def nextOddPrimeB (m p : ℕ) : Bool :=
  decide (m < p) && isPrimeB p && (Nat.mod p 2 == 1)

private lemma primrec₂_nextOddPrimeB : Primrec₂ nextOddPrimeB := by
  refine (Primrec.and.comp
    (Primrec.and.comp
      (Primrec.nat_lt.decide.comp Primrec.fst Primrec.snd)
      (primrec_isPrimeB.comp Primrec.snd))
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 1))).to₂

private lemma exists_nextOddPrime (m : ℕ) : ∃ p, nextOddPrimeB m p = true := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max m 2 + 1)
  have hm_lt : m < p := by omega
  have hp_odd : Nat.mod p 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · exact absurd rfl h2
    · exact hodd
  refine ⟨p, ?_⟩
  simp [nextOddPrimeB, hm_lt, (isPrimeB_iff p).mpr hp_prime, hp_odd]

private def nextOddPrimePart (m : ℕ) : Part ℕ :=
  Nat.rfind (fun p => Part.some (nextOddPrimeB m p))

private lemma nextOddPrimePart_dom (m : ℕ) : (nextOddPrimePart m).Dom := by
  obtain ⟨p, hp⟩ := exists_nextOddPrime m
  exact Nat.rfind_dom.mpr ⟨p, by simp [hp], fun _ => trivial⟩

private def nextOddPrime (m : ℕ) : ℕ :=
  (nextOddPrimePart m).get (nextOddPrimePart_dom m)

private lemma computable_nextOddPrime : Computable nextOddPrime := by
  have hpart : Partrec nextOddPrimePart := Partrec.rfind primrec₂_nextOddPrimeB.to_comp
  exact hpart.of_eq fun m => (Part.some_get (nextOddPrimePart_dom m)).symm

private lemma nextOddPrime_spec (m : ℕ) :
    m < nextOddPrime m ∧ Nat.Prime (nextOddPrime m) ∧ Odd (nextOddPrime m) := by
  have hmem : nextOddPrime m ∈ nextOddPrimePart m := Part.get_mem _
  have htrue : nextOddPrimeB m (nextOddPrime m) = true := by
    have := (Nat.mem_rfind.mp hmem).1
    simpa using this
  simp only [nextOddPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htrue
  exact ⟨htrue.1.1, (isPrimeB_iff _).mp htrue.1.2, Nat.odd_iff.mpr htrue.2⟩

def oddPrimeSeq : ℕ → ℕ
  | 0 => 3
  | n + 1 => nextOddPrime (oddPrimeSeq n)

lemma computable_oddPrimeSeq : Computable oddPrimeSeq := by
  have hrec := Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ : ℕ => 3)
    (h := fun (_ : ℕ) (ih : ℕ × ℕ) => nextOddPrime ih.2)
    Computable.id (Computable.const 3)
    (computable_nextOddPrime.comp (Computable.snd.comp Computable.snd)).to₂
  exact hrec.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simpa [oddPrimeSeq] using congrArg nextOddPrime ih

lemma oddPrimeSeq_prime (n : ℕ) : Nat.Prime (oddPrimeSeq n) := by
  cases n with
  | zero => exact Nat.prime_three
  | succ k => exact (nextOddPrime_spec _).2.1

lemma oddPrimeSeq_odd (n : ℕ) : Odd (oddPrimeSeq n) := by
  cases n with
  | zero => exact ⟨1, rfl⟩
  | succ k => exact (nextOddPrime_spec _).2.2

lemma oddPrimeSeq_strictMono : StrictMono oddPrimeSeq :=
  strictMono_nat_of_lt_succ fun _ => (nextOddPrime_spec _).1

lemma lt_oddPrimeSeq (n : ℕ) : n < oddPrimeSeq n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hlt : oddPrimeSeq k < oddPrimeSeq (k + 1) := (nextOddPrime_spec _).1
    omega

def univCode (x : ℕ) : Prop :=
  ((Nat.Partrec.Code.ofNatCode x.unpair.1).eval x.unpair.2).Dom

def univInf (i : ℕ) : Prop :=
  univCode i.unpair.1

private def stepHalts (s i : ℕ) : Bool :=
  (Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode i.unpair.1.unpair.1)
    i.unpair.1.unpair.2).isSome

private lemma primrec₂_stepHalts : Primrec₂ stepHalts := by
  have hcode : Primrec (fun p : ℕ × ℕ => Nat.Partrec.Code.ofNatCode p.2.unpair.1.unpair.1) := by
    have hof : Primrec Nat.Partrec.Code.ofNatCode := by
      rw [← Nat.Partrec.Code.ofNatCode_eq]
      exact Primrec.ofNat Nat.Partrec.Code
    exact hof.comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))
  have harg : Primrec (fun p : ℕ × ℕ => p.2.unpair.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have hevaln : Primrec (fun p : ℕ × ℕ =>
      Nat.Partrec.Code.evaln p.1 (Nat.Partrec.Code.ofNatCode p.2.unpair.1.unpair.1)
        p.2.unpair.1.unpair.2) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair Primrec.fst hcode) harg)
  exact (Primrec.option_isSome.comp hevaln).to₂

private lemma stepHalts_mono {s₁ s₂ i : ℕ} (hle : s₁ ≤ s₂) (h : stepHalts s₁ i = true) :
    stepHalts s₂ i = true := by
  unfold stepHalts at h ⊢
  rw [Option.isSome_iff_exists] at h ⊢
  obtain ⟨y, hy⟩ := h
  exact ⟨y, Nat.Partrec.Code.evaln_mono hle hy⟩

private lemma univInf_iff_exists_stepHalts (i : ℕ) :
    univInf i ↔ ∃ s : ℕ, stepHalts s i = true := by
  unfold univInf univCode stepHalts
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    exact ⟨s, Option.isSome_iff_exists.mpr ⟨y, hs⟩⟩
  · rintro ⟨s, hs⟩
    rw [Option.isSome_iff_exists] at hs
    obtain ⟨y, hy⟩ := hs
    exact ⟨y, Nat.Partrec.Code.evaln_complete.mpr ⟨s, hy⟩⟩

private def lowerB (prev : List (ℕ × ℕ)) : ℕ :=
  prev.foldl (fun acc pq => max acc pq.2) 3

private lemma primrec_lowerB : Primrec lowerB := by
  unfold lowerB
  have hrev := Primrec.list_foldr
    (f := fun l : List (ℕ × ℕ) => l.reverse)
    (g := fun _ : List (ℕ × ℕ) => 3)
    (h := fun (_ : List (ℕ × ℕ)) (p : (ℕ × ℕ) × ℕ) => max p.2 p.1.2)
    (Primrec.list_reverse.comp (Primrec.id (α := List (ℕ × ℕ))))
    (Primrec.const 3)
    (Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).to₂
  exact hrev.of_eq fun l => by
    change l.reverse.foldr (fun pq acc => max acc pq.2) 3 = _
    rw [← List.foldl_eq_foldr_reverse]

private lemma lowerB_ge_three (prev : List (ℕ × ℕ)) : 3 ≤ lowerB prev := by
  unfold lowerB
  suffices ∀ (l : List (ℕ × ℕ)) (init : ℕ), init ≤ l.foldl (fun acc pq => max acc pq.2) init by
    exact this prev 3
  intro l
  induction l with
  | nil => intro init; exact le_rfl
  | cons hd tl ih =>
    intro init
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init hd.2) (ih (max init hd.2))

private lemma le_lowerB_of_mem {prev : List (ℕ × ℕ)} {pq : ℕ × ℕ} (h : pq ∈ prev) :
    pq.2 ≤ lowerB prev := by
  unfold lowerB
  suffices ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      (∀ x ∈ l, x.2 ≤ l.foldl (fun acc y => max acc y.2) init) ∧
      init ≤ l.foldl (fun acc y => max acc y.2) init by
    exact (this prev 3).1 pq h
  intro l
  induction l with
  | nil => intro init; exact ⟨fun _ h => absurd h List.not_mem_nil, le_rfl⟩
  | cons hd tl ih =>
    intro init
    simp only [List.foldl_cons]
    refine ⟨fun x hx => ?_, le_trans (le_max_left init hd.2) (ih _).2⟩
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (le_max_right init x.2) (ih _).2
    · exact (ih _).1 x htl

private def okB (l : ℕ) (prev : List (ℕ × ℕ)) (p : ℕ) : Bool :=
  decide (lowerB prev < p) && isPrimeB p && (Nat.mod p l == 1) &&
    !(isPowResidueB p l 2) && prev.all (fun pq => isPowResidueB p l pq.2)

private lemma primrec_okB :
    Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => okB t.1.1 t.1.2 t.2) := by
  unfold okB
  have h1 : Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => decide (lowerB t.1.2 < t.2)) :=
    Primrec.nat_lt.decide.comp (primrec_lowerB.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have h2 : Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => isPrimeB t.2) :=
    primrec_isPrimeB.comp Primrec.snd
  have h3 : Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => Nat.mod t.2 t.1.1 == 1) :=
    Primrec.beq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.const 1)
  have h4 : Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => !(isPowResidueB t.2 t.1.1 2)) :=
    Primrec.not.comp (primrec_isPowResidueB.comp
      (Primrec.pair Primrec.snd (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.const 2))))
  have h5 : Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ =>
      t.1.2.all (fun pq => isPowResidueB t.2 t.1.1 pq.2)) := by
    refine Primrec.list_all (Primrec.snd.comp Primrec.fst) ?_
    refine (primrec_isPowResidueB.comp
      (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)))).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) h5

private lemma exists_okB {l : ℕ} (hl : Nat.Prime l) (hl_odd : Odd l)
    {prev : List (ℕ × ℕ)} (hprev : ∀ pq ∈ prev, Nat.Prime pq.2 ∧ Odd pq.2) :
    ∃ p : ℕ, okB l prev p = true := by
  classical
  let F : Finset ℕ := (prev.map Prod.snd).toFinset
  have hF : ∀ q ∈ F, Nat.Prime q ∧ Odd q := by
    intro q hq
    rw [List.mem_toFinset, List.mem_map] at hq
    obtain ⟨pq, hpq, rfl⟩ := hq
    exact hprev pq hpq
  obtain ⟨p, hgt, hp, hmod, h2, hFq⟩ :=
    exists_prime_power_nonresidue_and_residues l hl hl_odd F hF (lowerB prev)
  refine ⟨p, ?_⟩
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    List.all_eq_true]
  refine ⟨⟨⟨⟨hgt, (isPrimeB_iff p).mpr hp⟩, hmod⟩, ?_⟩, ?_⟩
  · cases h : isPowResidueB p l 2 with
    | false => rfl
    | true => exact absurd ((isPowResidueB_iff hp.pos l 2).mp h) h2
  · intro pq hpq
    have hmemF : pq.2 ∈ F := by
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨pq, hpq, rfl⟩
    exact (isPowResidueB_iff hp.pos l pq.2).mpr (hFq pq.2 hmemF)

private def nextBPart (l : ℕ) (prev : List (ℕ × ℕ)) : Part ℕ :=
  Nat.rfind (fun p => Part.some (okB l prev p))

private lemma partrec_nextBPart : Partrec (fun lp : ℕ × List (ℕ × ℕ) => nextBPart lp.1 lp.2) :=
  Partrec.rfind primrec_okB.to_comp

private def okQItem (b q : ℕ) (prev : List (ℕ × ℕ)) (idx : ℕ) : Bool :=
  let bi := (prev[idx]?.map Prod.fst).getD b
  Nat.mod q bi == (if stepHalts prev.length idx then 2 else 1)

private lemma primrec_okQItem :
    Primrec₂ (fun (t : (ℕ × List (ℕ × ℕ)) × ℕ) (idx : ℕ) => okQItem t.1.1 t.2 t.1.2 idx) := by
  unfold okQItem
  have hget : Primrec (fun u : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => u.1.1.2[u.2]?) :=
    Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hmap : Primrec (fun u : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => u.1.1.2[u.2]?.map Prod.fst) :=
    Primrec.option_map hget (Primrec.fst.comp Primrec.snd).to₂
  have hbi : Primrec (fun u : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
      (u.1.1.2[u.2]?.map Prod.fst).getD u.1.1.1) :=
    Primrec.option_getD.comp hmap (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hlen : Primrec (fun u : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => u.1.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hcond : Primrec (fun u : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
      if stepHalts u.1.1.2.length u.2 then 2 else 1) :=
    (Primrec.cond (primrec₂_stepHalts.comp hlen Primrec.snd)
      (Primrec.const 2) (Primrec.const 1)).of_eq fun u => by
      cases stepHalts u.1.1.2.length u.2 <;> rfl
  have hmod : Primrec (fun u : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
      Nat.mod u.1.2 ((u.1.1.2[u.2]?.map Prod.fst).getD u.1.1.1)) :=
    Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) hbi
  exact (Primrec.beq.comp hmod hcond).to₂

private def okQ (b : ℕ) (prev : List (ℕ × ℕ)) (q : ℕ) : Bool :=
  decide (b < q) && isPrimeB q &&
    (List.range (prev.length + 1)).all (fun idx => okQItem b q prev idx)

private lemma primrec_okQ :
    Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => okQ t.1.1 t.1.2 t.2) := by
  unfold okQ
  have h1 : Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => decide (t.1.1 < t.2)) :=
    Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have h2 : Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => isPrimeB t.2) :=
    primrec_isPrimeB.comp Primrec.snd
  have hrange : Primrec (fun t : (ℕ × List (ℕ × ℕ)) × ℕ => List.range (t.1.2.length + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
  have h3 := Primrec.list_all hrange primrec_okQItem
  exact Primrec.and.comp (Primrec.and.comp h1 h2) h3

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : Nat.Coprime b m) :
    Nat.Coprime a m := by
  rw [Nat.Coprime, h.gcd_eq]
  exact hb

private lemma crt_list_coprime :
    ∀ (L : List (ℕ × ℕ)),
      L.Pairwise (fun a b => Nat.Coprime a.1 b.1) →
      (∀ x ∈ L, 0 < x.1 ∧ Nat.Coprime x.2 x.1) →
      ∃ R : ℕ, Nat.Coprime R (L.map Prod.fst).prod ∧
        ∀ x ∈ L, R ≡ x.2 [MOD x.1] := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact ⟨1, by simp, fun _ h => absurd h List.not_mem_nil⟩
  | cons hd tl ih =>
    intro hpw hcop
    rw [List.pairwise_cons] at hpw
    obtain ⟨R₁, hR₁_cop, hR₁_mod⟩ := ih hpw.2 (fun x hx => hcop x (List.mem_cons_of_mem hd hx))
    have hcop_prod : Nat.Coprime hd.1 (tl.map Prod.fst).prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun m hm => ?_
      rw [List.mem_map] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      exact hpw.1 y hy
    let crt := Nat.chineseRemainder hcop_prod hd.2 R₁
    refine ⟨crt.val, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons]
      exact Nat.Coprime.mul_right
        (coprime_of_modEq crt.property.1 (hcop hd List.mem_cons_self).2)
        (coprime_of_modEq crt.property.2 hR₁_cop)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact crt.property.1
      · have hdvd : x.1 ∣ (tl.map Prod.fst).prod :=
          List.dvd_prod (List.mem_map.mpr ⟨x, htl, rfl⟩)
        exact (crt.property.2.of_dvd hdvd).trans (hR₁_mod x htl)

private lemma exists_okQ {b : ℕ} {prev : List (ℕ × ℕ)}
    (hb_prime : Nat.Prime b) (hb_gt3 : 3 < b)
    (hprev_prime : ∀ pq ∈ prev, Nat.Prime pq.1 ∧ 3 < pq.1 ∧ pq.1 < b)
    (hprev_pw : prev.Pairwise (fun x y => x.1 < y.1)) :
    ∃ q : ℕ, okQ b prev q = true := by
  let L : List (ℕ × ℕ) :=
    (List.range (prev.length + 1)).map fun idx =>
      let bi := (prev[idx]?.map Prod.fst).getD b
      (bi, if stepHalts prev.length idx then 2 else 1)
  have hbi_eq : ∀ idx : ℕ,
      (prev[idx]?.map Prod.fst).getD b =
      if h : idx < prev.length then (prev.get ⟨idx, h⟩).1 else b := by
    intro idx
    by_cases h : idx < prev.length
    · simp [h, List.getElem?_eq_getElem h]
    · have hge : prev.length ≤ idx := Nat.le_of_not_lt h
      simp [h, List.getElem?_eq_none hge]
  have hbi_spec : ∀ idx < prev.length + 1,
      let bi := (prev[idx]?.map Prod.fst).getD b
      Nat.Prime bi ∧ 3 < bi := by
    intro idx _
    dsimp only
    rw [hbi_eq idx]
    by_cases h : idx < prev.length
    · simp only [h, ↓reduceDIte]
      have hmem := prev.get_mem ⟨idx, h⟩
      exact ⟨(hprev_prime _ hmem).1, (hprev_prime _ hmem).2.1⟩
    · simp only [h, ↓reduceDIte]
      exact ⟨hb_prime, hb_gt3⟩
  have hbi_lt : ∀ i j : ℕ, i < j → j < prev.length + 1 →
      (prev[i]?.map Prod.fst).getD b < (prev[j]?.map Prod.fst).getD b := by
    intro i j hij hj
    rw [hbi_eq i, hbi_eq j]
    have hi : i < prev.length := by omega
    simp only [hi, ↓reduceDIte]
    by_cases hj' : j < prev.length
    · simp only [hj', ↓reduceDIte]
      exact List.pairwise_iff_get.mp hprev_pw ⟨i, hi⟩ ⟨j, hj'⟩ hij
    · simp only [hj', ↓reduceDIte]
      exact (hprev_prime _ (prev.get_mem ⟨i, hi⟩)).2.2
  have hL_pw : L.Pairwise (fun x y => Nat.Coprime x.1 y.1) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij => ?_) List.pairwise_lt_range
    rw [List.mem_range] at hi hj
    have hlt := hbi_lt i j hij hj
    have hpi := (hbi_spec i hi).1
    have hpj := (hbi_spec j hj).1
    exact (Nat.coprime_primes hpi hpj).mpr (Nat.ne_of_lt hlt)
  have hL_cop : ∀ x ∈ L, 0 < x.1 ∧ Nat.Coprime x.2 x.1 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨idx, hidx, rfl⟩ := hx
    rw [List.mem_range] at hidx
    obtain ⟨hp, hgt3⟩ := hbi_spec idx hidx
    refine ⟨hp.pos, ?_⟩
    by_cases hs : stepHalts prev.length idx = true
    · simp only [hs, ↓reduceIte]
      exact (hp.coprime_iff_not_dvd.mpr fun hdvd => by
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        omega).symm
    · simp only [hs]
      exact Nat.coprime_one_left _
  obtain ⟨R, hR_cop, hR_mod⟩ := crt_list_coprime L hL_pw hL_cop
  let M : ℕ := (L.map Prod.fst).prod
  have hM_pos : 0 < M := by
    apply List.prod_pos
    intro m hm
    rw [List.mem_map] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    exact (hL_cop x hx).1
  have hM_ne : M ≠ 0 := Nat.ne_of_gt hM_pos
  obtain ⟨q, hqb, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq b hM_ne hR_cop
  refine ⟨q, ?_⟩
  simp only [okQ, okQItem, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  refine ⟨⟨hqb, (isPrimeB_iff q).mpr hq_prime⟩, fun idx hidx => ?_⟩
  let bi := (prev[idx]?.map Prod.fst).getD b
  let ri := if stepHalts prev.length idx then 2 else 1
  have hmemL : (bi, ri) ∈ L := List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
  have hdvd : bi ∣ M := List.dvd_prod (List.mem_map.mpr ⟨(bi, ri), hmemL, rfl⟩)
  have hq_bi : q ≡ ri [MOD bi] := (hq_mod.of_dvd hdvd).trans (hR_mod (bi, ri) hmemL)
  have hgt3 : 3 < bi := (hbi_spec idx hidx).2
  have hri_lt : ri < bi := by
    dsimp [ri]
    split_ifs <;> omega
  have hmod_eq : Nat.mod q bi = Nat.mod ri bi := hq_bi
  have hmod_ri : Nat.mod ri bi = ri := Nat.mod_eq_of_lt hri_lt
  exact hmod_eq.trans hmod_ri

private def nextQPart (b : ℕ) (prev : List (ℕ × ℕ)) : Part ℕ :=
  Nat.rfind (fun q => Part.some (okQ b prev q))

private lemma partrec_nextQPart :
    Partrec (fun bp : ℕ × List (ℕ × ℕ) => nextQPart bp.1 bp.2) :=
  Partrec.rfind primrec_okQ.to_comp

private lemma primrec_snoc : Primrec (fun u : List (ℕ × ℕ) × (ℕ × ℕ) => u.1 ++ [u.2]) :=
  Primrec.list_append.comp Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const []))

private def stageStepQ (pb : List (ℕ × ℕ) × ℕ) : Part (List (ℕ × ℕ)) :=
  (nextQPart pb.2 pb.1).bind fun q => Part.some (pb.1 ++ [(pb.2, q)])

private lemma partrec_stageStepQ : Partrec stageStepQ := by
  unfold stageStepQ
  have hQ : Partrec (fun pb : List (ℕ × ℕ) × ℕ => nextQPart pb.2 pb.1) :=
    partrec_nextQPart.comp (Computable.pair Computable.snd Computable.fst)
  have happ : Computable (fun u : (List (ℕ × ℕ) × ℕ) × ℕ => u.1.1 ++ [(u.1.2, u.2)]) :=
    primrec_snoc.to_comp.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))
  exact Partrec.bind hQ happ.partrec.to₂

private def stageStepB (prev : List (ℕ × ℕ)) : Part ℕ :=
  nextBPart (oddPrimeSeq prev.length) prev

private lemma partrec_stageStepB : Partrec stageStepB := by
  have hlen : Computable (fun prev : List (ℕ × ℕ) => prev.length) :=
    (Primrec.list_length (α := ℕ × ℕ)).to_comp
  have hodd : Computable (fun prev : List (ℕ × ℕ) => oddPrimeSeq prev.length) :=
    Computable.comp computable_oddPrimeSeq hlen
  exact Partrec₂.comp partrec_nextBPart hodd (Computable.id (α := List (ℕ × ℕ)))

private def stageStep (prev : List (ℕ × ℕ)) : Part (List (ℕ × ℕ)) :=
  (stageStepB prev).bind fun b => stageStepQ (prev, b)

private lemma partrec_stageStep : Partrec stageStep :=
  Partrec.bind partrec_stageStepB partrec_stageStepQ

private def stageListPart : ℕ → Part (List (ℕ × ℕ))
  | 0 => Part.some []
  | s + 1 => (stageListPart s).bind stageStep

private lemma partrec_stageListPart : Partrec stageListPart := by
  have hrec := Partrec.nat_rec (f := fun n : ℕ => n) (g := fun _ : ℕ => Part.some ([] : List (ℕ × ℕ)))
    (h := fun (_ : ℕ) (ih : ℕ × List (ℕ × ℕ)) => stageStep ih.2)
    Computable.id (Computable.const ([] : List (ℕ × ℕ))).partrec
    (partrec_stageStep.comp (Computable.snd.comp Computable.snd)).to₂
  exact hrec.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simpa [stageListPart] using congrArg (fun p => p.bind stageStep) ih

private def StageInv (s : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L.length = s ∧
  (∀ pq ∈ L, Nat.Prime pq.1 ∧ Odd pq.1 ∧ 3 < pq.1 ∧
    Nat.Prime pq.2 ∧ Odd pq.2 ∧ pq.1 < pq.2) ∧
  L.Pairwise (fun x y => x.2 < y.1) ∧
  (∀ (i : ℕ) (hi : i < L.length),
    Nat.mod (L.get ⟨i, hi⟩).1 (oddPrimeSeq i) = 1 ∧
    (¬ ∃ x : ZMod (L.get ⟨i, hi⟩).1, x ^ (oddPrimeSeq i) = 2) ∧
    (∀ (t : ℕ) (ht : t < i),
      ∃ x : ZMod (L.get ⟨i, hi⟩).1, x ^ (oddPrimeSeq i) = ((L.get ⟨t, by omega⟩).2 : ZMod (L.get ⟨i, hi⟩).1))) ∧
  (∀ (t : ℕ) (ht : t < L.length) (i : ℕ) (hi : i ≤ t),
    Nat.mod (L.get ⟨t, ht⟩).2 (L.get ⟨i, by omega⟩).1 = if stepHalts t i then 2 else 1)

private lemma stageListPart_spec : ∀ s : ℕ, ∃ L, L ∈ stageListPart s ∧ StageInv s L := by
  intro s
  induction s with
  | zero =>
    refine ⟨[], by simp [stageListPart], ?_⟩
    refine ⟨rfl, fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil,
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ s ih =>
    obtain ⟨L, hLmem, hLlen, hLpq, hLpw, hLb, hLq⟩ := ih
    have hB_ex : ∃ p, okB (oddPrimeSeq L.length) L p = true :=
      exists_okB (oddPrimeSeq_prime L.length) (oddPrimeSeq_odd L.length)
        (fun pq hpq => ⟨(hLpq pq hpq).2.2.2.1, (hLpq pq hpq).2.2.2.2.1⟩)
    have hB_dom : (nextBPart (oddPrimeSeq L.length) L).Dom := by
      obtain ⟨p, hp⟩ := hB_ex
      exact Nat.rfind_dom.mpr ⟨p, by simp [hp], fun _ => trivial⟩
    let b : ℕ := (nextBPart (oddPrimeSeq L.length) L).get hB_dom
    have hb_mem : b ∈ nextBPart (oddPrimeSeq L.length) L := Part.get_mem hB_dom
    have hb_ok : okB (oddPrimeSeq L.length) L b = true := by
      have := (Nat.mem_rfind.mp hb_mem).1
      simpa using this
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      List.all_eq_true] at hb_ok
    obtain ⟨⟨⟨⟨hb_gt_low, hb_prime_b⟩, hb_mod⟩, hb_not2⟩, hb_all⟩ := hb_ok
    have hb_prime : Nat.Prime b := (isPrimeB_iff b).mp hb_prime_b
    have hb_gt3 : 3 < b := lt_of_le_of_lt (lowerB_ge_three L) hb_gt_low
    have hb_odd : Odd b := by
      rcases hb_prime.eq_two_or_odd with h2 | hodd
      · omega
      · exact Nat.odd_iff.mpr hodd
    have hprev_lt_b : ∀ pq ∈ L, pq.2 < b := fun pq hpq =>
      lt_of_le_of_lt (le_lowerB_of_mem hpq) hb_gt_low
    have hQ_ex : ∃ q, okQ b L q = true := by
      refine exists_okQ hb_prime hb_gt3
        (fun pq hpq => ⟨(hLpq pq hpq).1, (hLpq pq hpq).2.2.1,
          lt_trans (hLpq pq hpq).2.2.2.2.2 (hprev_lt_b pq hpq)⟩) ?_
      exact List.Pairwise.imp_of_mem (fun {x y} hx _ hxy =>
        lt_trans (hLpq x hx).2.2.2.2.2 hxy) hLpw
    have hQ_dom : (nextQPart b L).Dom := by
      obtain ⟨q, hq⟩ := hQ_ex
      exact Nat.rfind_dom.mpr ⟨q, by simp [hq], fun _ => trivial⟩
    let q : ℕ := (nextQPart b L).get hQ_dom
    have hq_mem : q ∈ nextQPart b L := Part.get_mem hQ_dom
    have hq_ok : okQ b L q = true := by
      have := (Nat.mem_rfind.mp hq_mem).1
      simpa using this
    simp only [okQ, okQItem, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, beq_iff_eq] at hq_ok
    obtain ⟨⟨hq_gt_b, hq_prime_b⟩, hq_all⟩ := hq_ok
    have hq_prime : Nat.Prime q := (isPrimeB_iff q).mp hq_prime_b
    have hq_odd : Odd q := by
      rcases hq_prime.eq_two_or_odd with h2 | hodd
      · omega
      · exact Nat.odd_iff.mpr hodd
    refine ⟨L ++ [(b, q)], ?_, ?_⟩
    · simp only [stageListPart, Part.mem_bind_iff]
      refine ⟨L, hLmem, ?_⟩
      simp only [stageStep, stageStepB, stageStepQ, Part.mem_bind_iff, Part.mem_some_iff]
      exact ⟨b, hb_mem, q, hq_mem, rfl⟩
    · refine ⟨by simp [hLlen], ?_, ?_, ?_, ?_⟩
      · intro pq hpq
        rcases List.mem_append.mp hpq with h1 | h2
        · exact hLpq pq h1
        · rw [List.mem_singleton] at h2
          subst h2
          exact ⟨hb_prime, hb_odd, hb_gt3, hq_prime, hq_odd, hq_gt_b⟩
      · rw [List.pairwise_append]
        refine ⟨hLpw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        rw [List.mem_singleton] at hy
        subst hy
        exact hprev_lt_b x hx
      · intro i hi
        have hget_lt : ∀ (k : ℕ) (hk : k < L.length),
            (L ++ [(b, q)]).get ⟨k, by simp; omega⟩ = L.get ⟨k, hk⟩ := fun k hk => by
          simpa using List.getElem_append_left hk
        by_cases hilt : i < L.length
        · have heq := hget_lt i hilt
          obtain ⟨h1, h2, h3⟩ := hLb i hilt
          refine ⟨by rw [heq]; exact h1, by rw [heq]; exact h2, fun t ht => ?_⟩
          have htL : t < L.length := by omega
          have heqt := hget_lt t htL
          rw [heq, heqt]
          exact h3 t ht
        · have hieq : i = L.length := by simp at hi; omega
          have heqi : (L ++ [(b, q)]).get ⟨i, hi⟩ = (b, q) := by
            have : (L ++ [(b, q)])[L.length]'(by simp) = (b, q) := by simp
            simpa [hieq] using this
          refine ⟨by rw [heqi, hieq]; exact hb_mod, ?_, ?_⟩
          · intro h2
            rw [heqi, hieq] at h2
            have ht := (isPowResidueB_iff hb_prime.pos (oddPrimeSeq L.length) 2).mpr h2
            rw [ht] at hb_not2
            exact Bool.false_ne_true hb_not2.symm
          · intro t ht
            have htL : t < L.length := by omega
            have heqt := hget_lt t htL
            rw [heqi, heqt, hieq]
            have hmemt : L.get ⟨t, htL⟩ ∈ L := L.get_mem ⟨t, htL⟩
            exact (isPowResidueB_iff hb_prime.pos (oddPrimeSeq L.length) _).mp (hb_all _ hmemt)
      · intro t ht i hi
        have hget_lt : ∀ (k : ℕ) (hk : k < L.length),
            (L ++ [(b, q)]).get ⟨k, by simp; omega⟩ = L.get ⟨k, hk⟩ := fun k hk => by
          simpa using List.getElem_append_left hk
        by_cases htlt : t < L.length
        · have hiL : i < L.length := by omega
          rw [hget_lt t htlt, hget_lt i hiL]
          exact hLq t htlt i hi
        · have hteq : t = L.length := by simp at ht; omega
          have heqt : (L ++ [(b, q)]).get ⟨t, ht⟩ = (b, q) := by
            have : (L ++ [(b, q)])[L.length]'(by simp) = (b, q) := by simp
            simpa [hteq] using this
          have hspec := hq_all i (by omega)
          have hst : stepHalts t i = stepHalts L.length i := by rw [hteq]
          rw [heqt, hst]
          by_cases hiL : i < L.length
          · have heqi := hget_lt i hiL
            rw [heqi]
            simpa [List.getElem?_eq_getElem hiL] using hspec
          · have hieq : i = L.length := by omega
            have heqi : (L ++ [(b, q)]).get ⟨i, by omega⟩ = (b, q) := by
              have : (L ++ [(b, q)])[L.length]'(by simp) = (b, q) := by simp
              simpa [hieq] using this
            rw [heqi]
            have hge : L.length ≤ i := Nat.le_of_not_lt hiL
            simpa [List.getElem?_eq_none hge] using hspec

private lemma stageListPart_dom (s : ℕ) : (stageListPart s).Dom := by
  obtain ⟨L, hmem, _⟩ := stageListPart_spec s
  exact Part.dom_iff_mem.mpr ⟨L, hmem⟩

private def stageList (s : ℕ) : List (ℕ × ℕ) :=
  (stageListPart s).get (stageListPart_dom s)

private lemma computable_stageList : Computable stageList :=
  partrec_stageListPart.of_eq fun s => (Part.some_get (stageListPart_dom s)).symm

private lemma stageList_inv (s : ℕ) : StageInv s (stageList s) := by
  obtain ⟨L, hmem, hinv⟩ := stageListPart_spec s
  have heq : stageList s = L := Part.get_eq_of_mem hmem _
  rwa [heq]

private lemma stageList_succ_prefix (s : ℕ) :
    ∃ pq : ℕ × ℕ, stageList (s + 1) = stageList s ++ [pq] := by
  have hmem : stageList (s + 1) ∈ stageListPart (s + 1) := Part.get_mem _
  simp only [stageListPart, Part.mem_bind_iff] at hmem
  obtain ⟨L, hLmem, hstep⟩ := hmem
  have hLeq : L = stageList s := (Part.get_eq_of_mem hLmem _).symm
  subst hLeq
  simp only [stageStep, stageStepB, stageStepQ, Part.mem_bind_iff, Part.mem_some_iff] at hstep
  obtain ⟨b, _, q, _, hEq⟩ := hstep
  exact ⟨(b, q), hEq⟩

private lemma stageList_get_eq {s₁ s₂ i : ℕ} (h1 : i < s₁) (hle : s₁ ≤ s₂) :
    (stageList s₁).get ⟨i, by rw [(stageList_inv s₁).1]; exact h1⟩ =
    (stageList s₂).get ⟨i, by rw [(stageList_inv s₂).1]; omega⟩ := by
  induction s₂ with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hk : s₁ ≤ k := Nat.le_of_lt_succ hlt
      obtain ⟨pq, hpq⟩ := stageList_succ_prefix k
      rw [ih hk]
      have hi_k : i < (stageList k).length := by rw [(stageList_inv k).1]; omega
      have hget : (stageList k ++ [pq]).get ⟨i, by simp; omega⟩ =
          (stageList k).get ⟨i, hi_k⟩ := by
        simpa using List.getElem_append_left hi_k
      simpa [hpq] using hget.symm

def bSeq (i : ℕ) : ℕ :=
  ((stageList (i + 1))[i]?.map Prod.fst).getD 0

def qSeq (i : ℕ) : ℕ :=
  ((stageList (i + 1))[i]?.map Prod.snd).getD 0

lemma computable_bSeq : Computable bSeq := by
  unfold bSeq
  have hget : Computable (fun i : ℕ => (stageList (i + 1))[i]?) :=
    Primrec.list_getElem?.to_comp.comp
      (computable_stageList.comp Primrec.succ.to_comp) Computable.id
  have hmap : Computable (fun i : ℕ => ((stageList (i + 1))[i]?.map Prod.fst)) :=
    (Primrec.option_map (Primrec.id (α := Option (ℕ × ℕ)))
      (Primrec.fst.comp Primrec.snd).to₂).to_comp.comp hget
  exact Primrec.option_getD.to_comp.comp hmap (Computable.const 0)

lemma computable_qSeq : Computable qSeq := by
  unfold qSeq
  have hget : Computable (fun i : ℕ => (stageList (i + 1))[i]?) :=
    Primrec.list_getElem?.to_comp.comp
      (computable_stageList.comp Primrec.succ.to_comp) Computable.id
  have hmap : Computable (fun i : ℕ => ((stageList (i + 1))[i]?.map Prod.snd)) :=
    (Primrec.option_map (Primrec.id (α := Option (ℕ × ℕ)))
      (Primrec.snd.comp Primrec.snd).to₂).to_comp.comp hget
  exact Primrec.option_getD.to_comp.comp hmap (Computable.const 0)

private lemma bSeq_eq_get {s i : ℕ} (hi : i < s) :
    bSeq i = ((stageList s).get ⟨i, by rw [(stageList_inv s).1]; exact hi⟩).1 := by
  unfold bSeq
  have hi1 : i < (stageList (i + 1)).length := by rw [(stageList_inv (i + 1)).1]; omega
  rw [List.getElem?_eq_getElem hi1]
  simp only [Option.map_some, Option.getD_some]
  exact congrArg Prod.fst (stageList_get_eq (Nat.lt_succ_self i) hi)

private lemma qSeq_eq_get {s i : ℕ} (hi : i < s) :
    qSeq i = ((stageList s).get ⟨i, by rw [(stageList_inv s).1]; exact hi⟩).2 := by
  unfold qSeq
  have hi1 : i < (stageList (i + 1)).length := by rw [(stageList_inv (i + 1)).1]; omega
  rw [List.getElem?_eq_getElem hi1]
  simp only [Option.map_some, Option.getD_some]
  exact congrArg Prod.snd (stageList_get_eq (Nat.lt_succ_self i) hi)

lemma bSeq_prime (i : ℕ) : Nat.Prime (bSeq i) := by
  rw [bSeq_eq_get (Nat.lt_succ_self i)]
  exact ((stageList_inv (i + 1)).2.1 _ (List.get_mem _ _)).1

lemma bSeq_odd (i : ℕ) : Odd (bSeq i) := by
  rw [bSeq_eq_get (Nat.lt_succ_self i)]
  exact ((stageList_inv (i + 1)).2.1 _ (List.get_mem _ _)).2.1

lemma qSeq_prime (i : ℕ) : Nat.Prime (qSeq i) := by
  rw [qSeq_eq_get (Nat.lt_succ_self i)]
  exact ((stageList_inv (i + 1)).2.1 _ (List.get_mem _ _)).2.2.2.1

lemma qSeq_odd (i : ℕ) : Odd (qSeq i) := by
  rw [qSeq_eq_get (Nat.lt_succ_self i)]
  exact ((stageList_inv (i + 1)).2.1 _ (List.get_mem _ _)).2.2.2.2.1

lemma bSeq_lt_qSeq (i : ℕ) : bSeq i < qSeq i := by
  rw [bSeq_eq_get (Nat.lt_succ_self i), qSeq_eq_get (Nat.lt_succ_self i)]
  exact ((stageList_inv (i + 1)).2.1 _ (List.get_mem _ _)).2.2.2.2.2

lemma qSeq_lt_bSeq_of_lt {i j : ℕ} (h : i < j) : qSeq i < bSeq j := by
  rw [qSeq_eq_get (s := j + 1) (by omega), bSeq_eq_get (s := j + 1) (Nat.lt_succ_self j)]
  exact List.pairwise_iff_get.mp (stageList_inv (j + 1)).2.2.1
    ⟨i, by rw [(stageList_inv (j + 1)).1]; omega⟩
    ⟨j, by rw [(stageList_inv (j + 1)).1]; omega⟩ h

lemma qSeq_strictMono : StrictMono qSeq := fun _ j h =>
  lt_trans (qSeq_lt_bSeq_of_lt h) (bSeq_lt_qSeq j)

def S_univ : Set ℕ := Set.range qSeq

lemma S_univ_infinite : S_univ.Infinite :=
  Set.infinite_range_of_injective qSeq_strictMono.injective

lemma S_univ_prime_odd : ∀ q ∈ S_univ, Nat.Prime q ∧ Odd q := by
  rintro q ⟨i, rfl⟩
  exact ⟨qSeq_prime i, qSeq_odd i⟩

private def checkInS (q n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i ih => ih || (qSeq i == q)) n

private lemma checkInS_iff (q n : ℕ) :
    checkInS q n = true ↔ ∃ i < n, qSeq i = q := by
  induction n with
  | zero => simp [checkInS]
  | succ k ih =>
    change (checkInS q k || (qSeq k == q)) = true ↔ ∃ i < k + 1, qSeq i = q
    simp only [Bool.or_eq_true, beq_iff_eq]
    rw [ih]
    constructor
    · rintro (⟨i, hi, heq⟩ | heq)
      · exact ⟨i, by omega, heq⟩
      · exact ⟨k, Nat.lt_succ_self k, heq⟩
    · rintro ⟨i, hi, heq⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, heq⟩
      · exact Or.inr heq

lemma S_univ_computable : ComputablePred (fun q => q ∈ S_univ) := by
  have hcomp : Computable (fun q : ℕ => checkInS q (q + 1)) := by
    have hrec : Computable (fun qn : ℕ × ℕ => checkInS qn.1 qn.2) := by
      have hstep : Computable (fun u : (ℕ × ℕ) × (ℕ × Bool) => u.2.2 || (qSeq u.2.1 == u.1.1)) :=
        Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
          (Primrec.beq.to_comp.comp
            (computable_qSeq.comp (Computable.fst.comp Computable.snd))
            (Computable.fst.comp Computable.fst))
      exact Computable.nat_rec (f := fun qn : ℕ × ℕ => qn.2) (g := fun _ : ℕ × ℕ => false)
        (h := fun (qn : ℕ × ℕ) (ih : ℕ × Bool) => ih.2 || (qSeq ih.1 == qn.1))
        Computable.snd (Computable.const false) hstep.to₂
    exact hrec.comp (Computable.pair Computable.id Primrec.succ.to_comp)
  refine ⟨Classical.decPred _, hcomp.of_eq fun q => ?_⟩
  have hiff : checkInS q (q + 1) = true ↔ q ∈ S_univ := by
    rw [checkInS_iff]
    simp only [S_univ, Set.mem_range]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      have hle : i ≤ qSeq i := qSeq_strictMono.id_le i
      exact ⟨i, by omega, hi⟩
  by_cases h : q ∈ S_univ
  · simp [h, hiff.mpr h]
  · have hf : checkInS q (q + 1) = false := by
      cases hc : checkInS q (q + 1) with
      | false => rfl
      | true => exact absurd (hiff.mp hc) h
    simp [h, hf]

lemma bSeq_not_mem_S_univ (i : ℕ) : bSeq i ∉ S_univ := by
  rintro ⟨j, hj⟩
  rcases lt_trichotomy j i with hlt | hEq | hgt
  · exact Nat.ne_of_lt (qSeq_lt_bSeq_of_lt hlt) hj
  · rw [hEq] at hj
    exact Nat.ne_of_gt (bSeq_lt_qSeq i) hj
  · exact Nat.ne_of_gt (lt_trans (bSeq_lt_qSeq i) (qSeq_strictMono hgt)) hj

lemma bSeq_two_nonresidue (i : ℕ) : ¬ ∃ x : ZMod (bSeq i), x ^ (oddPrimeSeq i) = 2 := by
  rw [bSeq_eq_get (Nat.lt_succ_self i)]
  exact ((stageList_inv (i + 1)).2.2.2.1 i (by rw [(stageList_inv (i + 1)).1]; omega)).2.1

lemma univInf_imp_exists_q (i : ℕ) (h : univInf i) :
    ∃ q ∈ S_univ, ∃ k : ℕ, 2 + bSeq i * k = q := by
  obtain ⟨s₀, hs₀⟩ := (univInf_iff_exists_stepHalts i).mp h
  let t : ℕ := max s₀ i
  have ht_halts : stepHalts t i = true := stepHalts_mono (le_max_left s₀ i) hs₀
  have hmod : Nat.mod (qSeq t) (bSeq i) = 2 := by
    rw [qSeq_eq_get (s := t + 1) (Nat.lt_succ_self t),
      bSeq_eq_get (s := t + 1) (by omega)]
    have hq := (stageList_inv (t + 1)).2.2.2.2 t (by rw [(stageList_inv (t + 1)).1]; omega)
      i (le_max_right s₀ i)
    simpa [ht_halts] using hq
  refine ⟨qSeq t, ⟨t, rfl⟩, qSeq t / bSeq i, ?_⟩
  have hdiv : bSeq i * (qSeq t / bSeq i) + Nat.mod (qSeq t) (bSeq i) = qSeq t :=
    Nat.div_add_mod (qSeq t) (bSeq i)
  omega

lemma not_univInf_imp_all_residue (i : ℕ) (h : ¬ univInf i) :
    ∀ q ∈ S_univ, ∃ x : ZMod (bSeq i), x ^ (oddPrimeSeq i) = (q : ZMod (bSeq i)) := by
  rintro q ⟨t, rfl⟩
  by_cases hti : t < i
  · rw [bSeq_eq_get (s := i + 1) (Nat.lt_succ_self i),
      qSeq_eq_get (s := i + 1) (by omega)]
    exact ((stageList_inv (i + 1)).2.2.2.1 i
      (by rw [(stageList_inv (i + 1)).1]; omega)).2.2 t hti
  · have hit : i ≤ t := Nat.le_of_not_lt hti
    have hnhalts : stepHalts t i = false := by
      cases hs : stepHalts t i with
      | false => rfl
      | true => exact absurd ((univInf_iff_exists_stepHalts i).mpr ⟨t, hs⟩) h
    have hmod : Nat.mod (qSeq t) (bSeq i) = 1 := by
      rw [qSeq_eq_get (s := t + 1) (Nat.lt_succ_self t),
        bSeq_eq_get (s := t + 1) (by omega)]
      have hq := (stageList_inv (t + 1)).2.2.2.2 t (by rw [(stageList_inv (t + 1)).1]; omega)
        i hit
      simpa [hnhalts] using hq
    refine ⟨1, ?_⟩
    rw [one_pow]
    have h1 : (1 : ZMod (bSeq i)) = ((1 : ℕ) : ZMod (bSeq i)) := by simp
    rw [h1]
    refine (ZMod.natCast_eq_natCast_iff' 1 (qSeq t) (bSeq i)).mpr ?_
    change Nat.mod 1 (bSeq i) = Nat.mod (qSeq t) (bSeq i)
    rw [hmod]
    exact Nat.mod_eq_of_lt (bSeq_prime i).one_lt

lemma rePred_manyOne_univInf (V : ℕ → Prop) (hV : REPred V) (D : ℕ) :
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ x, D ≤ f x) ∧ (∀ x, V x ↔ univInf (f x)) := by
  have hpart : Partrec (fun x : ℕ => Part.assert (V x) fun _ => Part.some ()) := hV
  have hnat : Partrec (fun x : ℕ => (Part.assert (V x) fun _ => Part.some ()).map (fun _ => (0 : ℕ))) :=
    hpart.map (Computable.const 0)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hnat)
  refine ⟨fun x => Nat.pair (Nat.pair c.encodeCode x) D, ?_, ?_, ?_⟩
  · have hpair1 : Primrec (fun x : ℕ => Nat.pair c.encodeCode x) :=
      (Primrec.encode.comp (Primrec.pair (Primrec.const c.encodeCode) Primrec.id)).of_eq
        fun _ => rfl
    have hpair2 : Primrec (fun x : ℕ => Nat.pair (Nat.pair c.encodeCode x) D) :=
      (Primrec.encode.comp (Primrec.pair hpair1 (Primrec.const D))).of_eq fun _ => rfl
    exact hpair2.to_comp
  · intro x
    calc
      D = (Nat.pair (Nat.pair c.encodeCode x) D).unpair.2 := by rw [Nat.unpair_pair]
      _ ≤ Nat.pair (Nat.pair c.encodeCode x) D := Nat.unpair_right_le _
  · intro x
    unfold univInf univCode
    rw [Nat.unpair_pair, Nat.unpair_pair]
    have hof : Nat.Partrec.Code.ofNatCode c.encodeCode = c := by
      rw [← Nat.Partrec.Code.ofNatCode_eq]
      exact Denumerable.ofNat_encode c
    rw [hof]
    have heq := congrFun hc x
    rw [heq, Part.dom_iff_mem]
    simp [Part.mem_map_iff, Part.mem_assert_iff]

end PrimeInputUniversality
