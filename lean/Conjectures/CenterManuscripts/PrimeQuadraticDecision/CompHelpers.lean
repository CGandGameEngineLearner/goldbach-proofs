import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.QuadAlgebra
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitSolvability

namespace PrimeQuadraticDecision

def existsBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => existsBelow f k || f k

def forallBelow (f : ℕ → Bool) (k : ℕ) : Bool :=
  !(existsBelow (fun t => !(f t)) k)

def findBelow (f : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    match findBelow f k with
    | some idx => some idx
    | none => if f k = true then some k else none

lemma existsBelow_eq_true_iff (f : ℕ → Bool) (k : ℕ) :
    existsBelow f k = true ↔ ∃ t < k, f t = true := by
  induction k with
  | zero => simp [existsBelow]
  | succ k ih =>
    simp only [existsBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨t, ht, hft⟩ | hfk)
      · exact ⟨t, Nat.lt_succ_of_lt ht, hft⟩
      · exact ⟨k, Nat.lt_succ_self k, hfk⟩
    · rintro ⟨t, ht, hft⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact Or.inl ⟨t, hlt, hft⟩
      · exact Or.inr hft

lemma forallBelow_eq_true_iff (f : ℕ → Bool) (k : ℕ) :
    forallBelow f k = true ↔ ∀ t < k, f t = true := by
  unfold forallBelow
  rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, existsBelow_eq_true_iff]
  simp only [Bool.not_eq_true', Bool.eq_false_iff]
  push Not
  rfl

lemma findBelow_eq_some_iff (f : ℕ → Bool) (k idx : ℕ) :
    findBelow f k = some idx → idx < k ∧ f idx = true := by
  induction k with
  | zero => intro h; simp [findBelow] at h
  | succ k ih =>
    unfold findBelow
    cases hprev : findBelow f k with
    | some j =>
      intro h
      simp only [Option.some.injEq] at h
      subst h
      have ⟨hjk, hfj⟩ := ih hprev
      exact ⟨Nat.lt_succ_of_lt hjk, hfj⟩
    | none =>
      split_ifs with hfk
      · intro h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨Nat.lt_succ_self k, hfk⟩
      · intro h
        cases h

lemma findBelow_eq_none_iff (f : ℕ → Bool) (k : ℕ) :
    findBelow f k = none ↔ ∀ t < k, f t = false := by
  induction k with
  | zero => simp [findBelow]
  | succ k ih =>
    unfold findBelow
    cases hprev : findBelow f k with
    | some j =>
      have ⟨hjk, hfj⟩ := findBelow_eq_some_iff f k j hprev
      constructor
      · intro h; cases h
      · intro hall
        have := hall j (Nat.lt_succ_of_lt hjk)
        rw [hfj] at this
        cases this
    | none =>
      have hallprev := ih.mp hprev
      split_ifs with hfk
      · constructor
        · intro h; cases h
        · intro hall
          have := hall k (Nat.lt_succ_self k)
          rw [hfk] at this
          cases this
      · simp only [true_iff]
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · exact hallprev t hlt
        · exact Bool.eq_false_iff.mpr hfk

lemma computable_existsBelow {α : Type*} [Primcodable α] {f : α → ℕ → Bool}
    (hf : Computable₂ f) : Computable₂ (fun a k => existsBelow (f a) k) := by
  refine (Computable.nat_rec Computable.snd (Computable.const false)
    (Primrec.or.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).to₂).of_eq ?_
  rintro ⟨a, k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [ih]
    rfl

lemma computable_forallBelow {α : Type*} [Primcodable α] {f : α → ℕ → Bool}
    (hf : Computable₂ f) : Computable₂ (fun a k => forallBelow (f a) k) := by
  have hneg : Computable₂ (fun a t => !(f a t)) :=
    (Primrec.not.to_comp.comp hf).to₂
  exact (Primrec.not.to_comp.comp (computable_existsBelow hneg)).to₂

lemma computable_findBelow {α : Type*} [Primcodable α] {f : α → ℕ → Bool}
    (hf : Computable₂ f) : Computable₂ (fun a k => findBelow (f a) k) := by
  have hst : Computable (fun p : (α × ℕ) × (ℕ × Option ℕ) => p.2.2) :=
    (Computable.snd : Computable (fun q : ℕ × Option ℕ => q.2)).comp
      (Computable.snd : Computable (fun p : (α × ℕ) × (ℕ × Option ℕ) => p.2))
  have hstep : Computable₂ (fun (p : α × ℕ) (st : ℕ × Option ℕ) =>
      Option.casesOn (motive := fun _ => Option ℕ) st.2
        (cond (f p.1 st.1) (some st.1) none)
        (fun idx => some idx)) := by
    have hnone : Computable (fun p : (α × ℕ) × (ℕ × Option ℕ) => cond (f p.1.1 p.2.1) (some p.2.1) none) :=
      Computable.cond
        (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
        (Computable.option_some.comp (Computable.fst.comp Computable.snd))
        (Computable.const none)
    have hsome : Computable₂ (fun (_ : (α × ℕ) × (ℕ × Option ℕ)) (idx : ℕ) => some idx) :=
      (Computable.option_some.comp (Computable.snd : Computable (fun q : ((α × ℕ) × (ℕ × Option ℕ)) × ℕ => q.2))).to₂
    exact (Computable.option_casesOn hst hnone hsome).to₂
  refine (Computable.nat_rec Computable.snd (Computable.const (none : Option ℕ)) hstep).of_eq ?_
  rintro ⟨a, k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [ih]
    conv_rhs => unfold findBelow
    cases hfb : findBelow (f a) k with
    | none =>
      cases hfk : f a k <;> rfl
    | some j => rfl

def isPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n) && forallBelow (fun d => decide (d < 2) || decide (Nat.mod n d ≠ 0)) n

lemma isPrimeBool_iff (n : ℕ) : isPrimeBool n = true ↔ Nat.Prime n := by
  unfold isPrimeBool
  rw [Bool.and_eq_true, decide_eq_true_eq, forallBelow_eq_true_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, hdiv⟩
    rw [Nat.prime_def_lt]
    refine ⟨h2, fun m hm hdvd => ?_⟩
    rcases hdiv m hm with hlt | hne
    · have hm0 : m ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega
      omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hne
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · subst h1; exact absurd (by decide : 1 < 2) hd2
      · exact absurd hself (Nat.ne_of_lt hd)

lemma computable_isPrimeBool : Computable isPrimeBool := by
  have h1 : Computable (fun n : ℕ => decide (2 ≤ n)) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.const 2) Computable.id
  have h2 : Computable₂ (fun n d : ℕ => decide (d < 2) || decide (Nat.mod n d ≠ 0)) :=
    (Primrec.or.to_comp.comp
      (Primrec.nat_lt.decide.to_comp.comp Computable.snd (Computable.const 2))
      (Primrec.not.to_comp.comp
        (Primrec.eq.decide.to_comp.comp
          (Primrec.nat_mod.to_comp.comp Computable.fst Computable.snd)
          (Computable.const 0)))).to₂
  exact Primrec.and.to_comp.comp h1 ((computable_forallBelow h2).comp Computable.id Computable.id)

lemma computable_nthPrime : Computable (fun i : ℕ => Nat.nth Nat.Prime i) := by
  let nextP : ℕ → ℕ := fun m =>
    Option.casesOn (findBelow (fun p => decide (m < p) && isPrimeBool p) (2 * m + 2)) 0 id
  have hpred : Computable₂ (fun m p : ℕ => decide (m < p) && isPrimeBool p) :=
    (Primrec.and.to_comp.comp
      (Primrec.nat_lt.decide.to_comp.comp Computable.fst Computable.snd)
      (computable_isPrimeBool.comp Computable.snd)).to₂
  have hbound : Computable (fun m : ℕ => 2 * m + 2) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
      (Computable.const 2)
  have hnext : Computable nextP :=
    Computable.option_casesOn
      ((computable_findBelow hpred).comp Computable.id hbound)
      (Computable.const 0)
      Computable.snd.to₂
  have hnext_eq : ∀ m : ℕ, 1 ≤ m → nextP m = Nat.find (Nat.exists_infinite_primes (m + 1)) := by
    intro m hm
    obtain ⟨p0, hp0_pr, hp0_gt, hp0_le⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hex : ∃ p < 2 * m + 2, (decide (m < p) && isPrimeBool p) = true := by
      refine ⟨p0, by omega, ?_⟩
      simp [hp0_gt, isPrimeBool_iff, hp0_pr]
    cases hf : findBelow (fun p => decide (m < p) && isPrimeBool p) (2 * m + 2) with
    | none =>
      obtain ⟨p, hp_lt, hp_ok⟩ := hex
      have := (findBelow_eq_none_iff _ _).mp hf p hp_lt
      rw [hp_ok] at this
      cases this
    | some q =>
      have hq_spec := findBelow_eq_some_iff _ _ _ hf
      have hmin : ∀ r < q, (decide (m < r) && isPrimeBool r) = false := by
        -- findBelow returns the LEAST index! Let's prove it inline.
        have hleast : ∀ (g : ℕ → Bool) (k idx : ℕ), findBelow g k = some idx → ∀ r < idx, g r = false := by
          intro g k
          induction k with
          | zero => intro idx h; simp [findBelow] at h
          | succ k ih =>
            intro idx h
            unfold findBelow at h
            cases hprev : findBelow g k with
            | some j =>
              rw [hprev] at h
              have hjeq : j = idx := Option.some.inj h
              subst hjeq
              exact ih j hprev
            | none =>
              rw [hprev] at h
              split_ifs at h with hgk
              · have hkeq : k = idx := Option.some.inj h
                subst hkeq
                exact (findBelow_eq_none_iff g k).mp hprev
        exact hleast _ _ _ hf
      simp only [nextP, hf]
      symm
      rw [Nat.find_eq_iff]
      have hq_and : m < q ∧ Nat.Prime q := by
        simpa [Bool.and_eq_true, isPrimeBool_iff] using hq_spec.2
      refine ⟨⟨hq_and.1, hq_and.2⟩, fun r hr ⟨hrm, hrp⟩ => ?_⟩
      have hrf := hmin r hr
      have hrt : (decide (m < r) && isPrimeBool r) = true := by
        simp [Bool.and_eq_true, isPrimeBool_iff, hrp]
        omega
      rw [hrt] at hrf
      cases hrf
  refine (Computable.nat_rec Computable.id (Computable.const 2)
    (hnext.comp (Computable.snd.comp Computable.snd)).to₂).of_eq ?_
  intro i
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    dsimp only [id] at ih ⊢
    change nextP (Nat.rec 2 (fun y IH => nextP IH) i) = Nat.nth Nat.Prime (i + 1)
    rw [ih, hnext_eq _ (Nat.prime_nth_prime i).one_le]
    have hinf := Nat.infinite_setOfPred_prime
    have hgt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
      Nat.nth_strictMono hinf (Nat.lt_succ_self i)
    have hpr : Nat.Prime (Nat.nth Nat.Prime (i + 1)) := Nat.prime_nth_prime (i + 1)
    rw [Nat.find_eq_iff]
    refine ⟨⟨hgt, hpr⟩, ?_⟩
    intro m hm ⟨hmlt, hmpr⟩
    have hcount := Nat.nth_count hmpr
    have hlt_count : i < Nat.count Nat.Prime m := by
      by_contra hle
      have hle' : Nat.count Nat.Prime m ≤ i := by omega
      have hmono : Nat.nth Nat.Prime (Nat.count Nat.Prime m) ≤ Nat.nth Nat.Prime i :=
        Nat.nth_monotone hinf hle'
      rw [hcount] at hmono
      omega
    have hge : Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime m) :=
      Nat.nth_monotone hinf (Nat.succ_le_of_lt hlt_count)
    rw [hcount] at hge
    omega

lemma computable_stripDiv : Computable (fun p : ℕ × ℕ × ℕ => stripDiv p.1 p.2.1 p.2.2) := by
  let fstep : ℕ → ℕ → ℕ := fun q acc =>
    cond (decide (1 < q) && decide (Nat.mod acc q = 0)) (acc / q) acc
  have hfstep_eq : ∀ q acc, fstep q acc = if 1 < q ∧ q ∣ acc then acc / q else acc := by
    intro q acc
    dsimp [fstep]
    by_cases h1 : 1 < q
    · by_cases h2 : q ∣ acc
      · have hm : Nat.mod acc q = 0 := Nat.mod_eq_zero_of_dvd h2
        simp [h1, h2, hm]
      · have hm : Nat.mod acc q ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
        simp [h1, h2, hm]
    · simp [h1]
  have hiter : ∀ (q fuel n : ℕ),
      stripDiv q fuel n = Nat.rec (motive := fun _ => ℕ) n (fun _ acc => fstep q acc) fuel := by
    intro q fuel
    induction fuel with
    | zero => intro n; rfl
    | succ fuel ih =>
      intro n
      have hcomm : ∀ (f : ℕ → ℕ) (k : ℕ) (x : ℕ),
          Nat.rec (motive := fun _ => ℕ) (f x) (fun _ acc => f acc) k =
            f (Nat.rec (motive := fun _ => ℕ) x (fun _ acc => f acc) k) := by
        intro f k
        induction k with
        | zero => intro x; rfl
        | succ k ihk => intro x; exact congrArg f (ihk x)
      unfold stripDiv
      split_ifs with h
      · rw [ih (n / q)]
        have hf := hcomm (fstep q) fuel n
        rw [hfstep_eq, ite_eq_left_iff.mpr (fun hn => absurd h hn)] at hf
        exact hf
      · have hf := hcomm (fstep q) fuel n
        rw [hfstep_eq, ite_eq_right_iff.mpr (fun hn => absurd hn h)] at hf
        have hfix : ∀ k, Nat.rec (motive := fun _ => ℕ) n (fun _ acc => fstep q acc) k = n := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
            dsimp only
            rw [ihk, hfstep_eq, ite_eq_right_iff.mpr (fun hn => absurd hn h)]
        exact (hfix (fuel + 1)).symm
  have hstep : Computable₂ (fun (p : ℕ × ℕ × ℕ) (st : ℕ × ℕ) => fstep p.1 st.2) :=
    (Computable.cond
      (Primrec.and.to_comp.comp
        (Primrec.nat_lt.decide.to_comp.comp (Computable.const 1) (Computable.fst.comp Computable.fst))
        (Primrec.eq.decide.to_comp.comp
          (Primrec.nat_mod.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.fst))
          (Computable.const 0)))
      (Primrec.nat_div.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.snd)).to₂
  refine (Computable.nat_rec (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd) hstep).of_eq ?_
  rintro ⟨q, fuel, n⟩
  exact (hiter q fuel n).symm

lemma computable_nonSPart {inS : ℕ → Bool} (hinS : Computable inS) :
    Computable (nonSPart inS) := by
  let step : ℕ → ℕ → ℕ := fun q acc =>
    cond (inS q) (stripDiv q acc acc) acc
  have hstep_comp : Computable₂ (fun (d : ℕ) (st : ℕ × ℕ) => step (d - st.1) st.2) := by
    have hq : Computable (fun p : ℕ × ℕ × ℕ => p.1 - p.2.1) :=
      Primrec.nat_sub.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
    exact (Computable.cond (hinS.comp hq)
      (computable_stripDiv.comp
        (Computable.pair hq (Computable.pair (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.snd))))
      (Computable.snd.comp Computable.snd)).to₂
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) n (fun k acc => step (n - k) acc) n) :=
    Computable.nat_rec Computable.id Computable.id hstep_comp
  have hrec_eq : ∀ d n : ℕ,
      nonSPartAux inS d n = Nat.rec (motive := fun _ => ℕ) n (fun k acc => step (d - k) acc) d := by
    intro d n
    have hinv : ∀ t ≤ d,
        nonSPartAux inS (d - t) (Nat.rec (motive := fun _ => ℕ) n (fun k acc => step (d - k) acc) t) =
          nonSPartAux inS d n := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hdt : d - t = (d - (t + 1)) + 1 := by omega
        have hstep_eq : step (d - t) (Nat.rec (motive := fun _ => ℕ) n (fun k acc => step (d - k) acc) t) =
            if inS ((d - (t + 1)) + 1) = true then
              stripDiv ((d - (t + 1)) + 1)
                (Nat.rec (motive := fun _ => ℕ) n (fun k acc => step (d - k) acc) t)
                (Nat.rec (motive := fun _ => ℕ) n (fun k acc => step (d - k) acc) t)
            else Nat.rec (motive := fun _ => ℕ) n (fun k acc => step (d - k) acc) t := by
          dsimp [step]
          rw [hdt]
          cases inS (d - (t + 1) + 1) <;> rfl
        have hih := ih (by omega)
        conv_lhs at hih => rw [hdt]; unfold nonSPartAux
        dsimp only at hih
        change nonSPartAux inS (d - (t + 1))
          (step (d - t) (Nat.rec (motive := fun _ => ℕ) n (fun k acc => step (d - k) acc) t)) = _
        rw [hstep_eq]
        exact hih
    have hfin := hinv d (le_refl d)
    simpa [nonSPartAux] using hfin.symm
  refine (Computable.cond
    (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0))
    (Computable.const 1)
    hrec).of_eq ?_
  intro n
  unfold nonSPart
  by_cases hn : n = 0
  · simp [hn]
  · simp only [id, hn, decide_false, Bool.cond_false, ↓reduceIte]
    exact (hrec_eq n n).symm

def encTwoAdd (m : ℕ) : QuadInput :=
  (2, [((m : ℤ), 1, 2), (2, 0, 2), (-1, 0, 0)])

lemma encTwoAdd_split {m : ℕ} (hm : 0 < m) : quadSplit (encTwoAdd m) := by
  unfold encTwoAdd quadSplit
  dsimp only
  refine ⟨fun i => if i.1 = 0 then (m : ℚ) else 0,
    fun i => if i.1 = 1 then (1 : ℚ) else 0, ?_, ?_⟩
  · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
    simp [Nat.ne_of_gt hm]
  · intro x
    simp only [quadEval, evalY, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num

lemma encTwoAdd_sol_iff (L : Subalgebra ℤ ℚ) (m : ℕ) :
    quadSol L (encTwoAdd m) ↔ ∃ x ∈ L, ∃ y ∈ L, (2 + (m : ℚ) * x) * y = 1 := by
  unfold encTwoAdd quadSol
  dsimp only
  constructor
  · rintro ⟨z, hzL, hqz⟩
    refine ⟨z 0, hzL 0, z 1, hzL 1, ?_⟩
    simp only [quadEval, evalY, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hqz
    norm_num at hqz
    linarith
  · rintro ⟨x, hxL, y, hyL, hxy⟩
    refine ⟨fun i => if i.1 = 0 then x else y, fun i => by dsimp; split_ifs <;> assumption, ?_⟩
    simp only [quadEval, evalY, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    linarith

lemma primrec_int_ofNat : Primrec (fun n : ℕ => (n : ℤ)) := by
  rw [← Primrec.encode_iff]
  refine (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq ?_
  intro n
  rfl

lemma computable_eq_bool {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) :=
  Primrec.eq.decide.to_comp.comp hf hg

lemma computable_eq_primcodable {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (Encodable.encode (f a) = Encodable.encode (g a))) :=
  Primrec.eq.decide.to_comp.comp
    (Primrec.encode.to_comp.comp hf)
    (Primrec.encode.to_comp.comp hg)

lemma clause_W_le_A {W : ℕ → Prop} {S : Set ℕ} {inS : ℕ → Bool} {b : ℕ → ℕ}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ Odd q)
    (hb_comp : Computable b) (hb_mono : StrictMono b)
    (hb_pr : ∀ i, Nat.Prime (b i)) (hb_odd : ∀ i, Odd (b i))
    (hb_notS : ∀ i, b i ∉ S)
    (hb_no2 : ∀ i, ¬ ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = 2)
    (hS_pow : ∀ q ∈ S, ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod (b i)))
    (hSupplyQ : ∀ (m : ℕ), 0 < m → ∀ (a : ℤ), Int.gcd a m = 1 →
      (∀ i, ¬ W i → b i ∣ m → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (a : ZMod (b i))) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z : ℤ, a + (m : ℤ) * z = (q : ℤ)}) :
    let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
    let A := fun p => quadSplit p ∧ quadSol L p
    ∃ g : (ℕ × Bool × List (QuadInput × Bool)) → Prop,
      REPred g ∧ ∀ x : ℕ, ∀ v : Bool,
        ((∃ l, g (x, v, l) ∧ ∀ p ∈ l, (p.2 = true ↔ A p.1)) ↔ (v = true ↔ W x)) := by
  intro L A
  have hcomp_enc : Computable (fun x : ℕ => encTwoAdd (b x)) := by
    have hbi : Computable (fun x : ℕ => (b x : ℤ)) :=
      primrec_int_ofNat.to_comp.comp hb_comp
    have hterm1 : Computable (fun x : ℕ => ((b x : ℤ), (1 : ℕ), (2 : ℕ))) :=
      Computable.pair hbi (Computable.const ((1 : ℕ), (2 : ℕ)))
    have hlist : Computable (fun x : ℕ =>
        [((b x : ℤ), (1 : ℕ), (2 : ℕ)), ((2 : ℤ), (0 : ℕ), (2 : ℕ)), ((-1 : ℤ), (0 : ℕ), (0 : ℕ))]) :=
      Computable.list_cons.comp hterm1
        (Computable.const [((2 : ℤ), (0 : ℕ), (2 : ℕ)), ((-1 : ℤ), (0 : ℕ), (0 : ℕ))])
    exact Computable.pair (Computable.const 2) hlist
  let gBool : ℕ × Bool × List (QuadInput × Bool) → Bool := fun p =>
    decide (Encodable.encode p.2.2 = Encodable.encode [(encTwoAdd (b p.1), p.2.1)])
  have hg_comp : Computable gBool :=
    computable_eq_primcodable
      (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp
        (Computable.pair (hcomp_enc.comp Computable.fst) (Computable.fst.comp Computable.snd))
        (Computable.const ([] : List (QuadInput × Bool))))
  refine ⟨fun p => gBool p = true,
    (ComputablePred.computable_iff.mpr ⟨gBool, hg_comp, rfl⟩).to_re, ?_⟩
  intro x v
  have hAx : A (encTwoAdd (b x)) ↔ W x := by
    dsimp [A]
    have hpos : 0 < b x := (hb_pr x).pos
    have hsol := sol_two_add_iff hinS hS hb_pr hb_notS hb_no2 hS_pow hSupplyQ (b x) hpos
    dsimp only at hsol
    rw [and_iff_right (encTwoAdd_split hpos), encTwoAdd_sol_iff, hsol]
    rw [and_iff_right (hb_odd x)]
    constructor
    · intro h; exact h x (dvd_refl _)
    · intro hWx i hbi
      have heq : b i = b x := (Nat.prime_dvd_prime_iff_eq (hb_pr i) (hb_pr x)).mp hbi
      rw [hb_mono.injective heq]
      exact hWx
  change (∃ l : List (QuadInput × Bool),
    decide (Encodable.encode l = Encodable.encode [(encTwoAdd (b x), v)]) = true ∧
    ∀ p ∈ l, (p.2 = true ↔ A p.1)) ↔ (v = true ↔ W x)
  simp only [decide_eq_true_eq, Encodable.encode_inj, exists_eq_left, List.mem_singleton,
    forall_eq, hAx]

lemma clause_C_oracle_equiv {W : ℕ → Prop} {L : Subalgebra ℤ ℚ} {b : ℕ → ℕ}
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
  intro Q good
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
        · have hsumL : (∑ i : Fin (n + 1), if i.val ≥ 2 then z i ^ 2 else 0) ∈ L := by
            have hstep : ∀ (s : Finset (Fin (n + 1))),
                (∑ i ∈ s, if i.val ≥ 2 then z i ^ 2 else 0) ∈ L := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha]
                have haL : (if a.val ≥ 2 then z a ^ 2 else 0) ∈ L := by
                  split_ifs
                  · exact L.pow_mem (hzL a) 2
                  · exact L.zero_mem
                exact ((⟨_, haL⟩ : L) + ⟨_, ih⟩).2
            exact hstep Finset.univ
          exact ((⟨_, L.mul_mem (hzL 0) (hzL (Fin.ofNat (n + 1) 1))⟩ : L) + ⟨_, hsumL⟩).2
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
          rw [ite_eq_right_iff.mpr (fun h => absurd h hn0)]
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
              simp [hi0, hi1]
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
  let isOddPrimeBool : ℕ → Bool := fun m => isPrimeBool m && decide (Nat.mod m 2 = 1)
  have hisOdd_comp : Computable isOddPrimeBool :=
    Primrec.and.to_comp.comp computable_isPrimeBool
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2))
        (Computable.const 1))
  have hisOdd_iff : ∀ m, isOddPrimeBool m = true ↔ Nat.Prime m ∧ Odd m := by
    intro m
    simp only [isOddPrimeBool, Bool.and_eq_true, isPrimeBool_iff, decide_eq_true_eq, Nat.odd_iff]
    rfl
  let findB : ℕ → Option ℕ := fun m => findBelow (fun i => decide (b i = m)) (m + 1)
  have hfindB_comp : Computable findB :=
    (computable_findBelow (Primrec.eq.decide.to_comp.comp
      (hb_comp.comp Computable.snd) Computable.fst).to₂).comp
      Computable.id (Primrec.succ.to_comp.comp Computable.id)
  constructor
  · let g₁Bool : ℕ × Bool × List (ℕ × Bool) → Bool := fun p =>
      cond (isOddPrimeBool p.1)
        (Option.casesOn (findB p.1)
          (decide (p.2.1 = true) && decide (p.2.2 = []))
          (fun i => decide (p.2.2 = [(i, p.2.1)])))
        (decide (p.2.1 = false) && decide (p.2.2 = []))
    have hg₁_comp : Computable g₁Bool := by
      refine Computable.cond (hisOdd_comp.comp Computable.fst) ?_ ?_
      · refine Computable.option_casesOn (hfindB_comp.comp Computable.fst) ?_ ?_
        · exact Primrec.and.to_comp.comp
            (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const true))
            (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const ([] : List (ℕ × Bool))))
        · exact (Primrec.eq.decide.to_comp.comp
            (Computable.snd.comp (Computable.snd.comp Computable.fst))
            (Computable.list_cons.comp
              (Computable.pair Computable.snd (Computable.fst.comp (Computable.snd.comp Computable.fst)))
              (Computable.const ([] : List (ℕ × Bool))))).to₂
      · exact Primrec.and.to_comp.comp
          (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const false))
          (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const ([] : List (ℕ × Bool))))
    refine ⟨fun p => g₁Bool p = true,
      (ComputablePred.computable_iff.mpr ⟨g₁Bool, hg₁_comp, rfl⟩).to_re, ?_⟩
    intro x v
    change (∃ l, g₁Bool (x, v, l) = true ∧ ∀ p ∈ l, (p.2 = true ↔ W p.1)) ↔ (v = true ↔ good x)
    rw [hgood_iff x]
    by_cases hodd : isOddPrimeBool x = true
    · have ⟨hx_pr, hx_odd⟩ := (hisOdd_iff x).mp hodd
      cases hidx : findB x with
      | none =>
        have hno : ∀ i, b i ≠ x := by
          intro i hbi
          have hle : i < x + 1 := Nat.lt_succ_of_le (hbi ▸ hb_mono.id_le i)
          have hf := (findBelow_eq_none_iff _ _).mp hidx i hle
          simp [hbi] at hf
        simp only [g₁Bool, hodd, Bool.cond_true, hidx, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨l, ⟨hv, _⟩, _⟩
          exact ⟨fun _ => ⟨hx_pr, hx_odd, fun i hbi => absurd hbi (hno i)⟩, fun _ => hv⟩
        · intro hiff
          exact ⟨[], ⟨hiff.mpr ⟨hx_pr, hx_odd, fun i hbi => absurd hbi (hno i)⟩, rfl⟩, by simp⟩
      | some i =>
        have ⟨_, hbi⟩ := findBelow_eq_some_iff _ _ _ hidx
        simp only [decide_eq_true_eq] at hbi
        simp only [g₁Bool, hodd, Bool.cond_true, hidx, decide_eq_true_eq, exists_eq_left,
          List.mem_singleton, forall_eq]
        constructor
        · intro hvW
          rw [hvW]
          exact ⟨fun hWi => ⟨hx_pr, hx_odd, fun j hbj => by rw [hb_mono.injective (hbj.trans hbi.symm)]; exact hWi⟩,
            fun h => h.2.2 i hbi⟩
        · intro hiff
          rw [hiff]
          exact ⟨fun h => h.2.2 i hbi,
            fun hWi => ⟨hx_pr, hx_odd, fun j hbj => by rw [hb_mono.injective (hbj.trans hbi.symm)]; exact hWi⟩⟩
    · have hodd_f : isOddPrimeBool x = false := Bool.eq_false_iff.mpr hodd
      have hnot : ¬ (Nat.Prime x ∧ Odd x) := fun h => hodd ((hisOdd_iff x).mpr h)
      simp only [g₁Bool, hodd_f, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨l, ⟨hv, _⟩, _⟩
        rw [hv]
        exact ⟨by simp, fun h => absurd ⟨h.1, h.2.1⟩ hnot⟩
      · intro hiff
        have hv : v = false := by
          cases v with
          | false => rfl
          | true => exact absurd (hiff.mp rfl) (fun h => hnot ⟨h.1, h.2.1⟩)
        exact ⟨[], ⟨hv, rfl⟩, by simp⟩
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
    have hgb : good (b x) ↔ W x := by
      rw [hgood_iff (b x)]
      exact ⟨fun h => h.2.2 x rfl,
        fun hWx => ⟨hb_pr x, hb_odd x, fun j hbj => by rw [hb_mono.injective hbj]; exact hWx⟩⟩
    change (∃ l, decide (l = [(b x, v)]) = true ∧ ∀ p ∈ l, (p.2 = true ↔ good p.1)) ↔ (v = true ↔ W x)
    simp only [decide_eq_true_eq, exists_eq_left, List.mem_singleton, forall_eq, hgb]

end PrimeQuadraticDecision
