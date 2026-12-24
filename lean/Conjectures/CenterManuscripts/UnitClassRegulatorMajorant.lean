import Mathlib

namespace UnitClassRegulatorMajorantAux

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped NumberField nonZeroDivisors Real Classical

noncomputable section

-- The ordinary Encodable instance stores the pair. Primcodable uses its
-- position in the increasing enumeration of the range of that encoding.
abbrev raw (q : ℚ) := Encodable.encode q

def code (q : ℚ) := @Encodable.encode ℚ (Primcodable.toEncodable) q

lemma raw_eq (q : ℚ) : raw q = Nat.pair (Equiv.intEquivNat q.num) q.den := rfl

local instance rawDec : DecidablePred (· ∈ Set.range raw) := Encodable.decidableRangeEncode ℚ

lemma code_eq (q : ℚ) :
    code q = ((Finset.range (raw q)).filter (· ∈ Set.range raw)).card := by
  change (List.range (raw q)).countP (· ∈ Set.range raw) = _
  rw [List.countP_eq_length_filter]
  rfl

def ratSize (q : ℚ) := (2 * code q + 2) * (2 * code q + 2)

lemma raw_le (q : ℚ) : raw q ≤ ratSize q := by
  by_contra! h
  have hs : (Finset.range (code q + 1)).card ≤
      ((Finset.range (raw q)).filter (· ∈ Set.range raw)).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => raw (i : ℚ))
    · intro i hi
      have hi' : i ≤ code q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨_, rfl⟩⟩
      dsimp only
      rw [raw_eq, Rat.num_natCast, Rat.den_natCast]
      change Nat.pair (2 * i) 1 < raw q
      apply lt_trans (Nat.pair_lt_max_add_one_sq _ _)
      apply lt_of_le_of_lt _ h
      unfold ratSize
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    · intro i _ j _ hij
      have he : (i : ℚ) = (j : ℚ) := Encodable.encode_injective hij
      exact_mod_cast he
  rw [Finset.card_range, ← code_eq] at hs
  omega

lemma ratSize_spec (q : ℚ) : q.num.natAbs ≤ ratSize q ∧ q.den ≤ ratSize q := by
  have h := raw_le q
  rw [raw_eq] at h
  have hi : ∀ z : ℤ, z.natAbs ≤ Equiv.intEquivNat z := by
    rintro (n | n)
    · change n ≤ 2 * n
      omega
    · change n + 1 ≤ 2 * n + 1
      omega
  exact ⟨(hi _).trans ((Nat.left_le_pair _ _).trans h), (Nat.right_le_pair _ _).trans h⟩

def height (l : List ℚ) := 1 + (l.map ratSize).sum

lemma height_spec {q : ℚ} {l : List ℚ} (hq : q ∈ l) :
    q.num.natAbs < height l ∧ q.den < height l := by
  have h : ratSize q ≤ (l.map ratSize).sum := by
    induction l with
    | nil => simp at hq
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hq with rfl | h
      · exact Nat.le_add_right _ _
      · exact (ih h).trans (Nat.le_add_left _ _)
  obtain ⟨h₁, h₂⟩ := ratSize_spec q
  unfold height
  omega

lemma prim_height : Primrec height := by
  have hc : Primrec code := Primrec.encode
  have ht := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hc) (Primrec.const 2)
  have hr : Primrec ratSize := Primrec.nat_mul.comp ht ht
  exact Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.list_sum (Primrec.list_map Primrec.id (g := fun _ => ratSize)
      (hr.comp Primrec.snd).to₂))

lemma prim_pow {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a ^ g a) := by
  refine (Primrec.nat_rec' (h := fun a p => p.2 * f a) hg (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.fst)).to₂).of_eq ?_
  intro a
  induction g a with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]

lemma prim_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec₁ (f := fun n x => (n + 1) * x) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

def countBound (n B : ℕ) := 2 ^ (B.factorial ^ n)

lemma prim_countBound {α : Type} [Primcodable α] {n B : α → ℕ}
    (hn : Primrec n) (hB : Primrec B) : Primrec (fun x => countBound (n x) (B x)) :=
  prim_pow (Primrec.const 2) (prim_pow (prim_factorial.comp hB) hn)

variable {K : Type} [Field K] [NumberField K]

-- One quotient suffices since every positive norm at most B divides B!.
lemma count_ideals {ι : Type} [Fintype ι] (I : ι → (Ideal (𝓞 K))⁰)
    (hinj : Function.Injective I) {B : ℕ}
    (hB : ∀ i, Ideal.absNorm (I i : Ideal (𝓞 K)) ≤ B) :
    Fintype.card ι ≤ countBound (Module.finrank ℚ K) B := by
  let J : Ideal (𝓞 K) := Ideal.span {(B.factorial : 𝓞 K)}
  have hJ : ∀ i, J ≤ (I i : Ideal (𝓞 K)) := by
    intro i
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (Ideal.absNorm_pos_of_nonZeroDivisors (I i)) (hB i)
    rw [hm, Nat.cast_mul, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)
  have hc : Nat.card ((𝓞 K) ⧸ J) = B.factorial ^ Module.finrank ℚ K := by
    unfold J
    rw [← Ideal.absNorm_eq_natCard,
      Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hI : Finite ((𝓞 K) ⧸ J) := (Ideal.absNorm_ne_zero_iff J).mp (by
    rw [Ideal.absNorm_eq_natCard, hc]
    exact pow_ne_zero _ (Nat.factorial_pos _).ne')
  let _ := Fintype.ofFinite ((𝓞 K) ⧸ J)
  let S : ι → Set ((𝓞 K) ⧸ J) := fun i =>
    Ideal.Quotient.mk J '' ((I i : Ideal (𝓞 K)) : Set (𝓞 K))
  have hs : ∀ i x, Ideal.Quotient.mk J x ∈ S i ↔ x ∈ (I i : Ideal (𝓞 K)) := by
    intro i x
    constructor
    · rintro ⟨y, hy, he⟩
      have hxy : x - y ∈ J := Ideal.Quotient.eq.mp he.symm
      simpa using (I i : Ideal (𝓞 K)).add_mem (hJ i hxy) hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have hi : Function.Injective S := by
    intro i j hij
    apply hinj
    apply Subtype.ext
    ext x
    rw [← hs, ← hs, hij]
  rw [Nat.card_eq_fintype_card] at hc
  have h := Fintype.card_le_of_injective S hi
  rw [Fintype.card_set, hc] at h
  exact h

lemma class_bound {B : ℕ}
    (hB : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K).factorial : ℝ) / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|) ≤ B) :
    classNumber K ≤ countBound (Module.finrank ℚ K) B := by
  choose I hI hn using (fun c : ClassGroup (𝓞 K) => exists_ideal_in_class_of_norm_le c)
  refine count_ideals I (fun i j hij => by rw [← hI i, ← hI j, hij]) ?_
  intro c
  exact_mod_cast (hn c).trans hB

lemma det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {M : ℝ} (ha : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (Fintype.card ι).factorial * M ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, M ^ Fintype.card ι := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hp : |∏ i, A (σ i) i| ≤ M ^ Fintype.card ι := by
        rw [Finset.abs_prod]
        calc ∏ i, |A (σ i) i| ≤ ∏ _i : ι, M := by
              gcongr with i
              exact ha (σ i) i
          _ = M ^ Fintype.card ι := by simp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simpa [h] using hp
      · simpa [h] using hp
    _ = _ := by simp [Fintype.card_perm]

lemma regulator_bound (u : Fin (rank K) → (𝓞 K)ˣ) (hu : IsMaxRank u)
    {M : ℝ} (h : ∀ i w, |logEmbedding K (Additive.ofMul (u i)) w| ≤ M) :
    regulator K ≤ (rank K).factorial * M ^ rank K := by
  have hp := div_pos (regOfFamily_pos hu) (regulator_pos K)
  rw [regOfFamily_div_regulator] at hp
  have h1 : 1 ≤ regOfFamily u / regulator K := by
    rw [regOfFamily_div_regulator]
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hp)
  apply (one_le_div (regulator_pos K) |>.mp h1).trans
  rw [regOfFamily_eq_det']
  have hc := Fintype.card_congr (equivFinRank K).symm
  rw [Fintype.card_fin] at hc
  refine (det_bound _ (fun i w => h ((equivFinRank K).symm i) w)).trans ?_
  exact le_of_eq (by rw [hc])

def seqBound (n B : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => B * (2 * seqBound n B k ^ n) ^ n

lemma seqBound_pos (n B : ℕ) (hB : 0 < B) : ∀ k, 0 < seqBound n B k
  | 0 => Nat.one_pos
  | k + 1 => Nat.mul_pos hB (pow_pos (Nat.mul_pos two_pos (pow_pos (seqBound_pos n B hB k) _)) _)

lemma seqBound_mono_succ (n B : ℕ) (hB : 0 < B) (hn : 1 ≤ n) (k : ℕ) :
    seqBound n B k ≤ seqBound n B (k + 1) := by
  change seqBound n B k ≤ B * (2 * seqBound n B k ^ n) ^ n
  have hp : seqBound n B k ≤ seqBound n B k ^ n :=
    Nat.le_self_pow (by omega) _
  have h2 : seqBound n B k ^ n ≤ 2 * seqBound n B k ^ n := Nat.le_mul_of_pos_left _ two_pos
  have h3 : 2 * seqBound n B k ^ n ≤ (2 * seqBound n B k ^ n) ^ n :=
    Nat.le_self_pow (by omega) _
  have h4 : (2 * seqBound n B k ^ n) ^ n ≤ B * (2 * seqBound n B k ^ n) ^ n :=
    Nat.le_mul_of_pos_left _ hB
  exact hp.trans (h2.trans (h3.trans h4))

lemma seqBound_mono (n B : ℕ) (hB : 0 < B) (hn : 1 ≤ n) {i j : ℕ} (hij : i ≤ j) :
    seqBound n B i ≤ seqBound n B j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (seqBound_mono_succ n B hB hn _)

lemma prim_seqBound {α : Type} [Primcodable α] {n B k : α → ℕ}
    (hn : Primrec n) (hB : Primrec B) (hk : Primrec k) :
    Primrec (fun x => seqBound (n x) (B x) (k x)) := by
  refine (Primrec.nat_rec'
    (h := fun x p => B x * (2 * p.2 ^ n x) ^ n x) hk (Primrec.const 1)
    (Primrec.nat_mul.comp (hB.comp Primrec.fst)
      (prim_pow (Primrec.nat_mul.comp (Primrec.const 2)
        (prim_pow (Primrec.snd.comp Primrec.snd) (hn.comp Primrec.fst)))
        (hn.comp Primrec.fst))).to₂).of_eq ?_
  intro x
  induction k x with
  | zero => rfl
  | succ m ih => simp [seqBound, ih]

def discrBound (l : List ℚ) : ℕ :=
  let n := l.length
  let H := height l
  let Mb := H ^ n * (1 + n * H)
  (n.factorial * Mb ^ (n * n)) ^ 2

lemma prim_discrBound : Primrec discrBound := by
  have hn : Primrec (fun l : List ℚ => l.length) := Primrec.list_length
  have hH : Primrec height := prim_height
  have hMb : Primrec (fun l : List ℚ => height l ^ l.length * (1 + l.length * height l)) :=
    Primrec.nat_mul.comp (prim_pow hH hn)
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hn hH))
  have hbase : Primrec (fun l : List ℚ =>
      l.length.factorial * (height l ^ l.length * (1 + l.length * height l)) ^ (l.length * l.length)) :=
    Primrec.nat_mul.comp (prim_factorial.comp hn)
      (prim_pow hMb (Primrec.nat_mul.comp hn hn))
  exact prim_pow hbase (Primrec.const 2)

lemma det_bound_complex {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {M : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * M ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, M ^ Fintype.card ι := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hp : ‖∏ i, A (σ i) i‖ ≤ M ^ Fintype.card ι := by
        rw [norm_prod]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : ι, M := by
              gcongr with i
              exact ha (σ i) i
          _ = M ^ Fintype.card ι := by simp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simpa [h] using hp
      · simpa [h] using hp
    _ = _ := by simp [Fintype.card_perm]

def polOf (l : List ℚ) : Polynomial ℚ :=
  (l.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2 : ℚ × ℕ → Polynomial ℚ)).sum

lemma coeff_zipIdx_sum (l : List ℚ) (k i : ℕ) :
    (l.zipIdx k |>.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2 : ℚ × ℕ → Polynomial ℚ)).sum.coeff i =
      if h : k ≤ i ∧ i - k < l.length then l[i - k] else 0 := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, ih (k + 1), List.length_cons]
    by_cases h1 : i = k
    · subst h1
      simp
    · by_cases h2 : k + 1 ≤ i ∧ i - (k + 1) < xs.length
      · have h3 : k ≤ i ∧ i - k < xs.length + 1 := by omega
        have heq : i - k = (i - (k + 1)) + 1 := by omega
        simp [h1, h2, h3, heq]
      · have h3 : ¬ (k ≤ i ∧ i - k < xs.length + 1) := by omega
        simp only [ite_eq_right h1, dite_eq_right h2, dite_eq_right h3, add_zero]

lemma coeff_polOf (l : List ℚ) (i : ℕ) :
    (polOf l).coeff i = if h : i < l.length then l[i] else 0 := by
  simpa [polOf] using coeff_zipIdx_sum l 0 i

lemma coeff_polOf_mem_or_zero (l : List ℚ) (i : ℕ) :
    (polOf l).coeff i = 0 ∨ (polOf l).coeff i ∈ l := by
  rw [coeff_polOf]
  split_ifs with h
  · exact Or.inr (List.getElem_mem h)
  · exact Or.inl rfl

lemma natDegree_polOf_le (l : List ℚ) : (polOf l).natDegree ≤ l.length := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_polOf, dite_eq_right (by omega)]

lemma norm_rat_le_height {q : ℚ} {l : List ℚ} (hq : q ∈ l) : ‖(q : ℂ)‖ ≤ height l := by
  obtain ⟨h1, _⟩ := height_spec hq
  rw [Complex.norm_ratCast]
  have hd : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have habs : (|(q : ℚ)| : ℝ) = (|q.num| : ℝ) / (q.den : ℝ) := by
    have hq : |q| = (|q.num| : ℚ) / (q.den : ℚ) := by
      rw [Rat.abs_def, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact Rat.divInt_eq_div _ _
    exact_mod_cast hq
  rw [habs]
  calc (|q.num| : ℝ) / (q.den : ℝ) ≤ (|q.num| : ℝ) / 1 := by
        exact div_le_div_of_nonneg_left (by positivity) zero_lt_one hd
    _ = (q.num.natAbs : ℝ) := by rw [div_one, ← Int.cast_abs, ← Nat.cast_natAbs]
    _ ≤ (height l : ℝ) := by exact_mod_cast h1.le

lemma norm_root_le {l : List ℚ} (hm : (polOf l).Monic) {z : ℂ}
    (hz : (polOf l).eval₂ (Rat.castHom ℂ) z = 0) :
    ‖z‖ ≤ 1 + (l.length : ℝ) * (height l : ℝ) := by
  by_cases h1 : ‖z‖ ≤ 1
  · linarith [show (0 : ℝ) ≤ (l.length : ℝ) * (height l : ℝ) by positivity]
  push Not at h1
  set m := (polOf l).natDegree
  have heq : z ^ m = - ∑ i ∈ Finset.range m, ((polOf l).coeff i : ℂ) * z ^ i := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree,
      map_one, one_mul] at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hbound : ‖z‖ ^ m ≤ (m : ℝ) * (height l : ℝ) * ‖z‖ ^ (m - 1) := by
    rw [← norm_pow, heq, norm_neg]
    calc ‖∑ i ∈ Finset.range m, ((polOf l).coeff i : ℂ) * z ^ i‖
      _ ≤ ∑ i ∈ Finset.range m, ‖((polOf l).coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range m, (height l : ℝ) * ‖z‖ ^ (m - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          have hc : ‖((polOf l).coeff i : ℂ)‖ ≤ height l := by
            rcases coeff_polOf_mem_or_zero l i with h | h
            · simp [h]
            · exact norm_rat_le_height h
          have hi' : i ≤ m - 1 := by
            have := Finset.mem_range.mp hi
            omega
          exact mul_le_mul hc (pow_le_pow_right₀ h1.le hi') (by positivity) (by positivity)
      _ = (m : ℝ) * (height l : ℝ) * ‖z‖ ^ (m - 1) := by
          simp [Finset.sum_const, mul_assoc]
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Finset.range_zero, Finset.sum_empty, neg_zero, pow_zero] at heq
    exact one_ne_zero heq
  have hp_pos : (0 : ℝ) < ‖z‖ ^ (m - 1) := pow_pos (by linarith) _
  have hzm : ‖z‖ * ‖z‖ ^ (m - 1) ≤ (m : ℝ) * (height l : ℝ) * ‖z‖ ^ (m - 1) := by
    rwa [← pow_succ', Nat.sub_add_cancel hm_pos]
  have hz_le : ‖z‖ ≤ (m : ℝ) * (height l : ℝ) := le_of_mul_le_mul_right hzm hp_pos
  have hmn : (m : ℝ) ≤ (l.length : ℝ) := by exact_mod_cast natDegree_polOf_le l
  nlinarith [show (0 : ℝ) ≤ (height l : ℝ) by positivity]

lemma dvd_prod_den {q : ℚ} {l : List ℚ} (hq : q ∈ l) : q.den ∣ (l.map Rat.den).prod :=
  List.dvd_prod (List.mem_map_of_mem hq)

lemma prod_den_pos (l : List ℚ) : 0 < (l.map Rat.den).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos x.den_pos ih

lemma prod_den_le_height_pow (l : List ℚ) : (l.map Rat.den).prod ≤ height l ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have hx : x.den ≤ height (x :: xs) := (height_spec (List.mem_cons_self ..)).2.le
    have hxs : height xs ≤ height (x :: xs) := by
      simp only [height, List.map_cons, List.sum_cons]
      omega
    exact Nat.mul_le_mul hx (ih.trans (Nat.pow_le_pow_left hxs _))

lemma isIntegral_mul_prod_den {a : K} {l : List ℚ} (hmin : minpoly ℚ a = polOf l) :
    IsIntegral ℤ ((((l.map Rat.den).prod : ℕ) : K) * a) := by
  set d := (l.map Rat.den).prod
  set m := (polOf l).natDegree
  have hd_pos : 0 < d := prod_den_pos l
  have hm_monic : (polOf l).Monic := hmin ▸ minpoly.monic (IsIntegral.of_finite ℚ a)
  let c : ℕ → ℤ := fun i =>
    let q := (polOf l).coeff i
    q.num * ((d / q.den : ℕ) : ℤ) * (d : ℤ) ^ (m - i - 1)
  have hc_cast : ∀ i < m, (c i : ℚ) = (d : ℚ) ^ (m - i) * (polOf l).coeff i := by
    intro i hi
    rcases coeff_polOf_mem_or_zero l i with h0 | hmem
    · simp [c, h0]
    · have hdvd : ((polOf l).coeff i).den ∣ d := dvd_prod_den hmem
      have hden_ne : (((polOf l).coeff i).den : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((polOf l).coeff i).den_pos.ne'
      have hq : (((polOf l).coeff i).num : ℚ) =
          (polOf l).coeff i * (((polOf l).coeff i).den : ℚ) := by
        have := (Rat.num_div_den ((polOf l).coeff i)).symm
        rw [eq_div_iff hden_ne] at this
        linarith
      have hdiv : ((d / ((polOf l).coeff i).den : ℕ) : ℚ) * (((polOf l).coeff i).den : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hpow : (d : ℚ) ^ (m - i) = (d : ℚ) * (d : ℚ) ^ (m - i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      simp only [c, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
      rw [hq, hpow]
      calc (polOf l).coeff i * (((polOf l).coeff i).den : ℚ) *
            ((d / ((polOf l).coeff i).den : ℕ) : ℚ) * (d : ℚ) ^ (m - i - 1)
        _ = (polOf l).coeff i * (((d / ((polOf l).coeff i).den : ℕ) : ℚ) *
            (((polOf l).coeff i).den : ℚ)) * (d : ℚ) ^ (m - i - 1) := by ring
        _ = (d : ℚ) * (d : ℚ) ^ (m - i - 1) * (polOf l).coeff i := by rw [hdiv]; ring
  let p : Polynomial ℤ :=
    Polynomial.X ^ m + ∑ i ∈ Finset.range m, Polynomial.C (c i) * Polynomial.X ^ i
  refine ⟨p, ?_, ?_⟩
  · apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow m)
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Polynomial.degree_X_pow]
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i hi =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i (c i))
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  · have hzero : Polynomial.aeval a (polOf l) = 0 := by
      rw [← hmin]; exact minpoly.aeval ℚ a
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      show Polynomial.eval₂ (algebraMap ℤ K) ((d : K) * a)
          (∑ i ∈ Finset.range m, Polynomial.C (c i) * Polynomial.X ^ i) =
        ∑ i ∈ Finset.range m, Polynomial.eval₂ (algebraMap ℤ K) ((d : K) * a)
          (Polynomial.C (c i) * Polynomial.X ^ i) from
        map_sum (Polynomial.eval₂RingHom (algebraMap ℤ K) ((d : K) * a)) _ _]
    rw [show (Polynomial.aeval a (polOf l)) =
        a ^ m + ∑ i ∈ Finset.range m, ((polOf l).coeff i : K) * a ^ i by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm_monic.coeff_natDegree,
        one_smul, add_comm]
      congr 1; apply Finset.sum_congr rfl; intro i _; simp [Algebra.smul_def]] at hzero
    calc ((d : K) * a) ^ m +
          ∑ i ∈ Finset.range m, Polynomial.eval₂ (algebraMap ℤ K) ((d : K) * a)
            (Polynomial.C (c i) * Polynomial.X ^ i)
      _ = (d : K) ^ m * a ^ m +
          ∑ i ∈ Finset.range m, (d : K) ^ m * (((polOf l).coeff i : K) * a ^ i) := by
          rw [mul_pow]
          congr 1; apply Finset.sum_congr rfl; intro i hi
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
          have hci : ((c i : ℤ) : K) = (d : K) ^ (m - i) * ((polOf l).coeff i : K) := by
            have := congrArg (Rat.cast (K := K)) (hc_cast i (Finset.mem_range.mp hi))
            simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using this
          change ((c i : ℤ) : K) * ((d : K) ^ i * a ^ i) = _
          rw [hci]
          calc (d : K) ^ (m - i) * ((polOf l).coeff i : K) * ((d : K) ^ i * a ^ i)
            _ = (d : K) ^ (m - i + i) * (((polOf l).coeff i : K) * a ^ i) := by
                rw [pow_add]; ring
            _ = (d : K) ^ m * (((polOf l).coeff i : K) * a ^ i) := by
                rw [Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
      _ = (d : K) ^ m * (a ^ m + ∑ i ∈ Finset.range m, ((polOf l).coeff i : K) * a ^ i) := by
          rw [mul_add, Finset.mul_sum]
      _ = 0 := by rw [hzero, mul_zero]

lemma abs_discr_le_discrBound {a : K} {l : List ℚ}
    (hmin : minpoly ℚ a = polOf l) (hadj : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    |(NumberField.discr K : ℝ)| ≤ (discrBound l : ℝ) := by
  set d := (l.map Rat.den).prod
  have hd_pos : 0 < d := prod_den_pos l
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  set b : K := (d : K) * a
  have hb_int : IsIntegral ℤ b := isIntegral_mul_prod_den hmin
  have hb_adj : Algebra.adjoin ℚ ({b} : Set K) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hadj, Algebra.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hmem : b ∈ Algebra.adjoin ℚ ({b} : Set K) := Algebra.subset_adjoin rfl
    have hinv : (d : ℚ)⁻¹ • b = x := by
      have hdq : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      simp [b, Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hdq]
    exact hinv ▸ Subalgebra.smul_mem _ hmem _
  let pb : PowerBasis ℚ (Algebra.adjoin ℚ ({b} : Set K)) :=
    Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ b)
  let e_adj : Algebra.adjoin ℚ ({b} : Set K) ≃ₐ[ℚ] K :=
    (Subalgebra.equivOfEq _ _ hb_adj).trans Subalgebra.topEquiv
  let pbK : PowerBasis ℚ K := pb.map e_adj
  have hpbK_gen : pbK.gen = b := by
    simp [pbK, pb, e_adj, Algebra.adjoin.powerBasis]
  set m := pbK.dim
  have hm_eq : m = Module.finrank ℚ K := pbK.finrank.symm
  have hm_le : m ≤ l.length := by
    let pba := (Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ a)).map
      ((Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv)
    rw [hm_eq, pba.finrank]
    simp [pba, Algebra.adjoin.powerBasis, hmin, natDegree_polOf_le]
  let idx : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin m :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, Fintype.card_fin, hm_eq])
  let e : Module.Basis (Fin m) ℤ (𝓞 K) := (NumberField.RingOfIntegers.basis K).reindex idx
  let f : Fin m → 𝓞 K := fun i => ⟨pbK.basis i, by
    rw [PowerBasis.coe_basis, hpbK_gen]; exact hb_int.pow i⟩
  let A : Matrix (Fin m) (Fin m) ℤ := e.toMatrix f
  let σe : Fin m ≃ (K →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, hm_eq, ← Embeddings.card K ℂ]
      exact Fintype.card_congr (RingHom.equivRatAlgHom K ℂ))
  let Mpb : Matrix (Fin m) (Fin m) ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ pbK.basis σe
  let Me : Matrix (Fin m) (Fin m) ℂ :=
    Algebra.embeddingsMatrixReindex ℚ ℂ ((NumberField.integralBasis K).reindex idx) σe
  have hmul : Mpb = (A.map (Int.castRingHom ℂ)).transpose * Me := by
    ext i k
    simp only [Mpb, Me, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply, Int.coe_castRingHom, Module.Basis.reindex_apply,
      Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply]
    have hfk : pbK.basis i = ∑ j : Fin m, (A j i : ℤ) • (e j : K) := by
      have h1 := congrArg (algebraMap (𝓞 K) K) (e.sum_repr (f i)).symm
      rw [map_sum] at h1
      change (algebraMap (𝓞 K) K) (f i) = ∑ j : Fin m, (A j i : ℤ) • (algebraMap (𝓞 K) K) (e j)
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (algebraMap (𝓞 K) K) ((e.repr (f i) j) • e j) = (e.repr (f i) j) • (algebraMap (𝓞 K) K) (e j)
      exact map_zsmul _ _ _
    rw [hfk, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
    congr 2
    simp [e, NumberField.integralBasis_apply]
  have hdiscr_e : (NumberField.discr K : ℂ) = Me.det ^ 2 := by
    have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
      ((NumberField.integralBasis K).reindex idx) σe
    rw [← h1, show ((NumberField.integralBasis K).reindex idx : Fin m → K) =
        (NumberField.integralBasis K) ∘ idx.symm from funext fun _ => by simp,
      Algebra.discr_reindex ℚ (NumberField.integralBasis K) idx,
      ← NumberField.coe_discr, map_intCast]
  have hdet_eq : Mpb.det ^ 2 = (NumberField.discr K : ℂ) * ((A.det ^ 2 : ℤ) : ℂ) := by
    rw [hmul, Matrix.det_mul, Matrix.det_transpose, mul_pow, ← hdiscr_e, Int.cast_pow,
      mul_comm]
    congr 2
    exact (RingHom.map_det (Int.castRingHom ℂ) A).symm
  have hA_ne : A.det ≠ 0 := by
    intro h0
    have hMpb_zero : Mpb.det ^ 2 = 0 := by rw [hdet_eq, h0]; simp
    have hnd := Algebra.discr_not_zero_of_basis ℚ pbK.basis
    rw [← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ pbK.basis σe] at hMpb_zero
    exact hnd ((map_eq_zero_iff (algebraMap ℚ ℂ) (RingHom.injective _)).mp hMpb_zero)
  have hdiscr_le : |(NumberField.discr K : ℝ)| ≤ ‖Mpb.det‖ ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(A.det : ℝ)| ^ 2 := by
      have : (1 : ℤ) ≤ |A.det| := Int.one_le_abs hA_ne
      nlinarith [show (1 : ℝ) ≤ |(A.det : ℝ)| by exact_mod_cast this]
    have hnorm : ‖Mpb.det‖ ^ 2 = |(NumberField.discr K : ℝ)| * |(A.det : ℝ)| ^ 2 := by
      rw [← norm_pow, hdet_eq, norm_mul, Int.cast_pow, norm_pow, Complex.norm_intCast,
        Complex.norm_intCast]
    nlinarith [abs_nonneg (NumberField.discr K : ℝ)]
  set Mb : ℕ := height l ^ l.length * (1 + l.length * height l)
  have hMb_ge : 1 ≤ Mb := Nat.mul_pos (pow_pos (by simp [height]) _) (by omega)
  have hentry : ∀ i j : Fin m, ‖Mpb i j‖ ≤ (Mb : ℝ) ^ m := by
    intro i j
    change ‖σe j (pbK.basis i)‖ ≤ (Mb : ℝ) ^ m
    rw [PowerBasis.coe_basis, hpbK_gen, map_pow, norm_pow]
    have hσb : ‖σe j b‖ ≤ (Mb : ℝ) := by
      simp only [b, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      have hroot : ‖σe j a‖ ≤ 1 + (l.length : ℝ) * (height l : ℝ) := by
        apply norm_root_le (hmin ▸ minpoly.monic (IsIntegral.of_finite ℚ a))
        have h0 := congrArg (σe j) (show Polynomial.aeval a (polOf l) = 0 by
          rw [← hmin]; exact minpoly.aeval ℚ a)
        rw [map_zero] at h0
        have heq_hom : algebraMap ℚ ℂ = Rat.castHom ℂ := RingHom.ext fun _ => rfl
        rw [← heq_hom]
        simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using h0
      have hd_le : (d : ℝ) ≤ (height l : ℝ) ^ l.length := by exact_mod_cast prod_den_le_height_pow l
      push_cast [Mb]
      exact mul_le_mul hd_le hroot (norm_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) hσb _).trans
      (pow_le_pow_right₀ (by exact_mod_cast hMb_ge) i.isLt.le)
  have hMpb : ‖Mpb.det‖ ≤ (m.factorial : ℝ) * ((Mb : ℝ) ^ m) ^ m := by
    simpa [Fintype.card_fin] using det_bound_complex Mpb hentry
  calc |(NumberField.discr K : ℝ)|
    _ ≤ ‖Mpb.det‖ ^ 2 := hdiscr_le
    _ ≤ ((m.factorial : ℝ) * (Mb : ℝ) ^ (m * m)) ^ 2 := by
        rw [← pow_mul] at hMpb
        exact pow_le_pow_left₀ (norm_nonneg _) hMpb 2
    _ ≤ ((l.length.factorial : ℝ) * (Mb : ℝ) ^ (l.length * l.length)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        apply mul_le_mul (by exact_mod_cast Nat.factorial_le hm_le)
          (pow_le_pow_right₀ (by exact_mod_cast hMb_ge) (Nat.mul_le_mul hm_le hm_le))
          (by positivity) (by positivity)
    _ = (discrBound l : ℝ) := by
        simp [discrBound, Mb]

lemma sum_mult_eq_finrank :
    ∑ w : InfinitePlace K, InfinitePlace.mult w = Module.finrank ℚ K := by
  exact InfinitePlace.sum_mult_eq

lemma one_le_place_mul_pow {x : 𝓞 K} (hx : x ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (hxM : ∀ w : InfinitePlace K, w (x : K) ≤ M) (w : InfinitePlace K) :
    (1 : ℝ) ≤ w (x : K) * (M : ℝ) ^ Module.finrank ℚ K := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  by_cases hw : 1 ≤ w (x : K)
  · calc (1 : ℝ) ≤ w (x : K) * 1 := by linarith
      _ ≤ w (x : K) * (M : ℝ) ^ Module.finrank ℚ K :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hM1) (by linarith)
  push Not at hw
  have hprod : (1 : ℝ) ≤ ∏ u : InfinitePlace K, u (x : K) ^ InfinitePlace.mult u := by
    rw [InfinitePlace.prod_eq_abs_norm]
    have hnorm : (1 : ℤ) ≤ |Algebra.norm ℤ x| :=
      Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)
    have hcast : ((|Algebra.norm ℤ x| : ℤ) : ℝ) = |Algebra.norm ℚ (x : K)| := by
      rw [Int.cast_abs, ← Rat.cast_intCast, Algebra.coe_norm_int, Rat.cast_abs]
    rw [← hcast]
    exact_mod_cast hnorm
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun u : InfinitePlace K => u (x : K) ^ InfinitePlace.mult u) (Finset.mem_univ w)
  have hw_le : w (x : K) ^ InfinitePlace.mult w ≤ w (x : K) := by
    have hm1 : 1 ≤ InfinitePlace.mult w := by
      rw [InfinitePlace.mult]; split_ifs <;> omega
    exact pow_le_of_le_one (AbsoluteValue.nonneg _ _) hw.le (by omega)
  have herase : ∏ u ∈ Finset.univ.erase w, u (x : K) ^ InfinitePlace.mult u ≤
      (M : ℝ) ^ Module.finrank ℚ K := by
    calc ∏ u ∈ Finset.univ.erase w, u (x : K) ^ InfinitePlace.mult u
      _ ≤ ∏ u ∈ Finset.univ.erase w, (M : ℝ) ^ InfinitePlace.mult u := by
          gcongr with u
          exact hxM u
      _ = (M : ℝ) ^ (∑ u ∈ Finset.univ.erase w, InfinitePlace.mult u) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ (M : ℝ) ^ (∑ u : InfinitePlace K, InfinitePlace.mult u) :=
          pow_le_pow_right₀ hM1 (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
      _ = (M : ℝ) ^ Module.finrank ℚ K := by rw [sum_mult_eq_finrank]
  rw [← hsplit] at hprod
  exact hprod.trans (mul_le_mul hw_le herase (by positivity) (AbsoluteValue.nonneg _ _))

lemma bounded_seq_next (w₁ : InfinitePlace K) {B : ℕ} (hB_pos : 0 < B)
    (hB : mixedEmbedding.minkowskiBound K 1 < (mixedEmbedding.convexBodyLTFactor K) * B)
    {x : 𝓞 K} (hx : x ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (hxM : ∀ w : InfinitePlace K, w (x : K) ≤ M) :
    ∃ y : 𝓞 K, y ≠ 0 ∧
      (∀ w, w ≠ w₁ → w (y : K) < w (x : K)) ∧
      Int.natAbs (Algebra.norm ℤ y) ≤ B ∧
      (∀ w : InfinitePlace K, w (y : K) ≤ (B * (2 * M ^ Module.finrank ℚ K) ^ Module.finrank ℚ K : ℕ)) := by
  set n := Module.finrank ℚ K
  have hx' := RingOfIntegers.coe_ne_zero_iff.mpr hx
  let f : InfinitePlace K → NNReal :=
    fun w => ⟨w (x : K) / 2, div_nonneg (AbsoluteValue.nonneg _ _) (by norm_num)⟩
  have hf_ne : ∀ w, w ≠ w₁ → f w ≠ 0 := by
    intro w _ h0
    have h0' : (f w : ℝ) = 0 := congrArg NNReal.toReal h0
    change w (x : K) / 2 = 0 at h0'
    rw [div_eq_zero_iff, map_eq_zero] at h0'
    exact h0'.elim hx' (by norm_num)
  let S : NNReal := ∏ w ∈ Finset.univ.erase w₁, f w ^ InfinitePlace.mult w
  have hS_ne : S ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ (hf_ne w (Finset.ne_of_mem_erase hw))
  let g : InfinitePlace K → NNReal :=
    Function.update f w₁ (((B : NNReal) * S⁻¹) ^ (InfinitePlace.mult w₁ : ℝ)⁻¹)
  have hg_prod : ∏ w : InfinitePlace K, g w ^ InfinitePlace.mult w = (B : NNReal) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₁)]
    simp only [g, Function.update_self]
    rw [Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)],
      ← NNReal.rpow_natCast, ← NNReal.rpow_mul, inv_mul_cancel₀, NNReal.rpow_one, mul_assoc,
      inv_mul_cancel₀ hS_ne, mul_one]
    rw [InfinitePlace.mult]; split_ifs <;> simp
  obtain ⟨y, hy_nz, hy_lt⟩ := mixedEmbedding.exists_ne_zero_mem_ringOfIntegers_lt K (f := g)
    (by rw [mixedEmbedding.convexBodyLT_volume]; convert hB; congrm $hg_prod)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hK_ge : (1 : ℝ) ≤ (2 * (M : ℝ) ^ n) ^ n :=
    one_le_pow₀ (by nlinarith [one_le_pow₀ hM1 (n := n)])
  have hS_inv : (S⁻¹ : ℝ) ≤ (2 * (M : ℝ) ^ n) ^ n := by
    have h1 : (1 : ℝ) ≤ (S : ℝ) * (2 * (M : ℝ) ^ n) ^ n := by
      have hterm : ∀ w ∈ Finset.univ.erase w₁,
          (1 : ℝ) ≤ (f w : ℝ) ^ InfinitePlace.mult w * (2 * (M : ℝ) ^ n) ^ InfinitePlace.mult w := by
        intro w _
        rw [← mul_pow]
        apply one_le_pow₀
        have hw1 := one_le_place_mul_pow hx hM hxM w
        change (1 : ℝ) ≤ (w (x : K) / 2) * (2 * (M : ℝ) ^ n)
        linarith
      calc (1 : ℝ)
        _ = ∏ _w ∈ Finset.univ.erase w₁, (1 : ℝ) := by simp
        _ ≤ ∏ w ∈ Finset.univ.erase w₁,
            (f w : ℝ) ^ InfinitePlace.mult w * (2 * (M : ℝ) ^ n) ^ InfinitePlace.mult w := by
            gcongr with w hw
            exact hterm w hw
        _ = (S : ℝ) * (2 * (M : ℝ) ^ n) ^ (∑ w ∈ Finset.univ.erase w₁, InfinitePlace.mult w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            simp [S]
        _ ≤ (S : ℝ) * (2 * (M : ℝ) ^ n) ^ n := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ (by nlinarith [one_le_pow₀ hM1 (n := n)])
              ((Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans
                (sum_mult_eq_finrank (K := K)).le)
    rw [inv_le_iff_one_le_mul₀ (by exact_mod_cast pos_iff_ne_zero.mpr hS_ne)]
    linarith
  refine ⟨y, hy_nz, ?_, ?_, ?_⟩
  · intro w hw
    have := hy_lt w
    rw [show g w = f w from Function.update_of_ne hw _ f] at this
    exact this.trans (div_lt_self (InfinitePlace.pos_iff.mpr hx') (by norm_num))
  · rw [← Nat.cast_le (α := ℚ), Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int,
      ← Rat.cast_le (K := ℝ), Rat.cast_natCast, Rat.cast_abs]
    calc |(Algebra.norm ℚ (y : K) : ℝ)|
      _ = ∏ w : InfinitePlace K, w (y : K) ^ InfinitePlace.mult w :=
          (InfinitePlace.prod_eq_abs_norm (y : K)).symm
      _ ≤ ∏ w : InfinitePlace K, (g w : ℝ) ^ InfinitePlace.mult w := by
          gcongr with w; exact (hy_lt w).le
      _ = (B : ℝ) := by
          simp_rw [← NNReal.coe_pow, ← NNReal.coe_prod]
          exact congrArg NNReal.toReal hg_prod
  · intro w
    push_cast
    by_cases hw : w = w₁
    · subst hw
      have h1 := (hy_lt w).le
      simp only [g, Function.update_self, NNReal.coe_rpow, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_inv] at h1
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
      have hm_inv : (InfinitePlace.mult w : ℝ)⁻¹ ≤ 1 := by
        rw [InfinitePlace.mult]; split_ifs <;> norm_num
      have hbase_le : (B : ℝ) * (S : ℝ)⁻¹ ≤ (B : ℝ) * (2 * (M : ℝ) ^ n) ^ n :=
        mul_le_mul_of_nonneg_left hS_inv (by positivity)
      have hpow_le : ((B : ℝ) * (S : ℝ)⁻¹) ^ (InfinitePlace.mult w : ℝ)⁻¹ ≤
          (B : ℝ) * (2 * (M : ℝ) ^ n) ^ n := by
        by_cases hgt : 1 ≤ (B : ℝ) * (S : ℝ)⁻¹
        · exact (Real.rpow_le_rpow_of_exponent_le hgt hm_inv).trans (by rwa [Real.rpow_one])
        · push Not at hgt
          have : ((B : ℝ) * (S : ℝ)⁻¹) ^ (InfinitePlace.mult w : ℝ)⁻¹ ≤ 1 :=
            Real.rpow_le_one (by positivity) hgt.le (by positivity)
          exact this.trans (by nlinarith)
      exact h1.trans hpow_le
    · have h1 := (hy_lt w).le
      rw [show g w = f w from Function.update_of_ne hw _ f] at h1
      have h2 : (f w : ℝ) ≤ (M : ℝ) := by
        change w (x : K) / 2 ≤ (M : ℝ); linarith [hxM w]
      have hMn : (M : ℝ) ≤ (B : ℝ) * (2 * (M : ℝ) ^ n) ^ n := by
        have hn1 : 1 ≤ n := Module.finrank_pos (R := ℚ) (M := K)
        have hp1 : (M : ℝ) ≤ (M : ℝ) ^ n := by exact_mod_cast Nat.le_self_pow (by omega) M
        have hp2 : (M : ℝ) ^ n ≤ 2 * (M : ℝ) ^ n := by linarith [one_le_pow₀ hM1 (n := n)]
        have hp3 : 2 * (M : ℝ) ^ n ≤ (2 * (M : ℝ) ^ n) ^ n := by
          exact_mod_cast Nat.le_self_pow (by omega) (2 * M ^ n)
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
        nlinarith
      exact h1.trans (h2.trans hMn)

lemma exists_bounded_unit (w₁ : InfinitePlace K) {B : ℕ} (hB_pos : 0 < B)
    (hB : mixedEmbedding.minkowskiBound K 1 < (mixedEmbedding.convexBodyLTFactor K) * B) :
    let n := Module.finrank ℚ K
    let M := seqBound n B (countBound n B)
    ∃ u : (𝓞 K)ˣ,
      (∀ w : InfinitePlace K, w ≠ w₁ → Real.log (w (u : K)) < 0) ∧
      (∀ w : {w : InfinitePlace K // w ≠ w₀},
        |logEmbedding K (Additive.ofMul u) w| ≤ (2 * (n + 1) * M : ℕ)) := by
  intro n M
  let bseq : (k : ℕ) →
      {x : 𝓞 K // x ≠ 0 ∧ Int.natAbs (Algebra.norm ℤ x) ≤ B ∧
        ∀ w : InfinitePlace K, w (x : K) ≤ seqBound n B k} :=
    Nat.rec
      ⟨1, one_ne_zero, by simpa using Nat.succ_le_of_lt hB_pos, fun w => by simp [seqBound]⟩
      fun k prev =>
        let h := bounded_seq_next w₁ hB_pos hB prev.prop.1
          (seqBound_pos n B hB_pos k) prev.prop.2.2
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2.1, h.choose_spec.2.2.2⟩
  have hdec_succ : ∀ k, ∀ w, w ≠ w₁ →
      w ((bseq (k + 1)).val : K) < w ((bseq k).val : K) := by
    intro k w hw
    exact (bounded_seq_next w₁ hB_pos hB (bseq k).prop.1
      (seqBound_pos n B hB_pos k) (bseq k).prop.2.2).choose_spec.2.1 w hw
  have hdec : ∀ {i j : ℕ}, i < j → ∀ w, w ≠ w₁ →
      w ((bseq j).val : K) < w ((bseq i).val : K) := by
    intro i j hij w hw
    induction hij with
    | refl => exact hdec_succ i w hw
    | step _ ih => exact (hdec_succ _ w hw).trans ih
  let N := countBound n B
  let I : Fin (N + 1) → (Ideal (𝓞 K))⁰ := fun i =>
    ⟨Ideal.span {((bseq i.val).val : 𝓞 K)},
      mem_nonZeroDivisors_iff_ne_zero.mpr (by
        simp [(bseq i.val).prop.1])⟩
  have hnot_inj : ¬ Function.Injective I := by
    intro hinj
    have hcard := count_ideals I hinj (B := B) fun i => by
      change Ideal.absNorm (Ideal.span {((bseq i.val).val : 𝓞 K)}) ≤ B
      rw [Ideal.absNorm_span_singleton]
      exact (bseq i.val).prop.2.1
    rw [Fintype.card_fin] at hcard
    change N + 1 ≤ N at hcard
    omega
  rw [Function.not_injective_iff] at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  have hspan_pair : ∃ a b : Fin (N + 1), a.val < b.val ∧
      Ideal.span {((bseq a.val).val : 𝓞 K)} = Ideal.span {((bseq b.val).val : 𝓞 K)} := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact ⟨i, j, hlt, congrArg Subtype.val hij_eq⟩
    · exact ⟨j, i, hgt, (congrArg Subtype.val hij_eq).symm⟩
  obtain ⟨i', j', hlt, hspan⟩ := hspan_pair
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hi_ne : ((bseq i'.val).val : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (bseq i'.val).prop.1
  have hu_eq : (u : K) = ((bseq j'.val).val : K) * ((bseq i'.val).val : K)⁻¹ := by
    have h := congrArg (algebraMap (𝓞 K) K) hu
    rw [map_mul] at h
    calc (u : K)
      _ = ((bseq i'.val).val : K) * (u : K) * ((bseq i'.val).val : K)⁻¹ := by
          rw [mul_comm ((bseq i'.val).val : K), mul_assoc, mul_inv_cancel₀ hi_ne, mul_one]
      _ = ((bseq j'.val).val : K) * ((bseq i'.val).val : K)⁻¹ := by rw [h]
  have hM_pos : 1 ≤ M := seqBound_pos n B hB_pos N
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hn1 : 1 ≤ n := Module.finrank_pos (R := ℚ) (M := K)
  have hbi_M : ∀ w : InfinitePlace K, w ((bseq i'.val).val : K) ≤ M := fun w =>
    ((bseq i'.val).prop.2.2 w).trans (by
      exact_mod_cast seqBound_mono n B hB_pos hn1 (Nat.le_of_lt_succ i'.isLt))
  have hbj_M : ∀ w : InfinitePlace K, w ((bseq j'.val).val : K) ≤ M := fun w =>
    ((bseq j'.val).prop.2.2 w).trans (by
      exact_mod_cast seqBound_mono n B hB_pos hn1 (Nat.le_of_lt_succ j'.isLt))
  refine ⟨u, ?_, ?_⟩
  · intro w hw
    apply Real.log_neg (Units.pos_at_place u w)
    rw [hu_eq, map_mul, map_inv₀, mul_inv_lt_iff₀' (InfinitePlace.pos_iff.mpr hi_ne), mul_one]
    exact hdec hlt w hw
  · intro w
    have hw_pos : 0 < w.val (u : K) := Units.pos_at_place u w.val
    have hlog_ub : Real.log (w.val (u : K)) ≤ ((n + 1 : ℕ) : ℝ) * (M : ℝ) := by
      have hub : w.val (u : K) ≤ (M : ℝ) ^ (n + 1) := by
        rw [hu_eq, map_mul, map_inv₀, pow_succ']
        have hlow := one_le_place_mul_pow (bseq i'.val).prop.1 hM_pos hbi_M w.val
        have hinv : (w.val ((bseq i'.val).val : K))⁻¹ ≤ (M : ℝ) ^ n :=
          (inv_le_iff_one_le_mul₀ (InfinitePlace.pos_iff.mpr hi_ne)).mpr (by linarith)
        exact mul_le_mul (hbj_M w.val) hinv (by positivity) (by positivity)
      calc Real.log (w.val (u : K))
        _ ≤ Real.log ((M : ℝ) ^ (n + 1)) := Real.log_le_log hw_pos hub
        _ = ((n + 1 : ℕ) : ℝ) * Real.log (M : ℝ) := Real.log_pow _ _
        _ ≤ ((n + 1 : ℕ) : ℝ) * (M : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (M : ℝ))]
    have hlog_lb : -(((n + 1 : ℕ) : ℝ) * (M : ℝ)) ≤ Real.log (w.val (u : K)) := by
      have hlb : (M : ℝ) ^ (n + 1) ≥ (w.val (u : K))⁻¹ := by
        rw [hu_eq, map_mul, map_inv₀, mul_inv, inv_inv, mul_comm, pow_succ']
        have hlow := one_le_place_mul_pow (bseq j'.val).prop.1 hM_pos hbj_M w.val
        have hj_pos : 0 < w.val ((bseq j'.val).val : K) :=
          InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr (bseq j'.val).prop.1)
        have hinv : (w.val ((bseq j'.val).val : K))⁻¹ ≤ (M : ℝ) ^ n :=
          (inv_le_iff_one_le_mul₀ hj_pos).mpr (by linarith)
        exact mul_le_mul (hbi_M w.val) hinv (by positivity) (by positivity)
      have h1 : Real.log ((w.val (u : K))⁻¹) ≤ ((n + 1 : ℕ) : ℝ) * (M : ℝ) := by
        calc Real.log ((w.val (u : K))⁻¹)
          _ ≤ Real.log ((M : ℝ) ^ (n + 1)) := Real.log_le_log (inv_pos.mpr hw_pos) hlb
          _ = ((n + 1 : ℕ) : ℝ) * Real.log (M : ℝ) := Real.log_pow _ _
          _ ≤ ((n + 1 : ℕ) : ℝ) * (M : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (M : ℝ))]
      rw [Real.log_inv] at h1
      linarith
    have habs : |Real.log (w.val (u : K))| ≤ ((n + 1 : ℕ) : ℝ) * (M : ℝ) :=
      abs_le.mpr ⟨hlog_lb, hlog_ub⟩
    have hmult : (InfinitePlace.mult w.val : ℝ) ≤ 2 := by
      rw [InfinitePlace.mult]; split_ifs <;> norm_num
    rw [logEmbedding_component, abs_mul, Nat.abs_cast]
    push_cast
    calc (InfinitePlace.mult w.val : ℝ) * |Real.log (w.val (u : K))|
      _ ≤ 2 * (((n + 1 : ℕ) : ℝ) * (M : ℝ)) :=
          mul_le_mul hmult habs (abs_nonneg _) (by norm_num)
      _ = 2 * ((n : ℝ) + 1) * (M : ℝ) := by push_cast; ring

lemma regulator_bound_explicit {B : ℕ} (hB_pos : 0 < B)
    (hB : mixedEmbedding.minkowskiBound K 1 < (mixedEmbedding.convexBodyLTFactor K) * B) :
    let n := Module.finrank ℚ K
    let M := 2 * (n + 1) * seqBound n B (countBound n B)
    regulator K ≤ (n.factorial * M ^ n : ℕ) := by
  intro n M
  let v : {w : InfinitePlace K // w ≠ w₀} → (𝓞 K)ˣ :=
    fun w => (exists_bounded_unit w.val hB_pos hB).choose
  have hv_neg : ∀ (w₁ : {w : InfinitePlace K // w ≠ w₀}) (w : InfinitePlace K),
      w ≠ w₁.val → Real.log (w (v w₁ : K)) < 0 :=
    fun w₁ => (exists_bounded_unit w₁.val hB_pos hB).choose_spec.1
  have hv_bd : ∀ (w₁ w : {w : InfinitePlace K // w ≠ w₀}),
      |logEmbedding K (Additive.ofMul (v w₁)) w| ≤ (M : ℝ) :=
    fun w₁ w => (exists_bounded_unit w₁.val hB_pos hB).choose_spec.2 w
  let u : Fin (rank K) → (𝓞 K)ˣ := fun i => v (equivFinRank K i)
  have hu_max : IsMaxRank u := by
    apply regOfFamily_ne_zero_iff.mp
    rw [regOfFamily_eq_det']
    apply abs_ne_zero.mpr
    have heq : (Matrix.of fun i => logEmbedding K (Additive.ofMul (u ((equivFinRank K).symm i)))) =
        (Matrix.of fun i j => logEmbedding K (Additive.ofMul (v i)) j) := by
      ext i j; simp [u]
    rw [heq, ← Matrix.det_transpose]
    refine det_ne_zero_of_sum_col_lt_diag (fun w => ?_)
    simp_rw [Matrix.transpose_apply, Matrix.of_apply, Real.norm_eq_abs]
    rw [← sub_pos, Finset.sum_congr rfl (fun x hx => abs_of_neg ?_), Finset.sum_neg_distrib,
      sub_neg_eq_add, Finset.sum_erase_eq_sub (Finset.mem_univ _), ← add_comm_sub]
    · refine add_pos_of_nonneg_of_pos ?_ ?_
      · rw [sub_nonneg]; exact le_abs_self _
      · rw [sum_logEmbedding_component (v w)]
        refine mul_pos_of_neg_of_neg ?_ (hv_neg w w₀ w.prop.symm)
        rw [InfinitePlace.mult]; split_ifs <;> norm_num
    · refine mul_neg_of_pos_of_neg ?_ (hv_neg w x.val (Subtype.ext_iff.not.mp (Finset.ne_of_mem_erase hx)))
      rw [InfinitePlace.mult]; split_ifs <;> norm_num
  have hr_le : rank K ≤ n := by
    have hcard : Fintype.card (InfinitePlace K) ≤ n := by
      calc Fintype.card (InfinitePlace K)
        _ = ∑ _w : InfinitePlace K, 1 := by simp
        _ ≤ ∑ w : InfinitePlace K, InfinitePlace.mult w :=
            Finset.sum_le_sum fun w _ => by rw [InfinitePlace.mult]; split_ifs <;> omega
        _ = n := sum_mult_eq_finrank (K := K)
    exact (Nat.sub_le _ _).trans hcard
  have hM_ge : 1 ≤ M := by
    have h1 : 1 ≤ seqBound n B (countBound n B) := seqBound_pos n B hB_pos _
    change 1 ≤ 2 * (n + 1) * seqBound n B (countBound n B)
    nlinarith
  have hreg := regulator_bound u hu_max (M := (M : ℝ))
    (fun i w => hv_bd (equivFinRank K i) w)
  calc regulator K
    _ ≤ ((rank K).factorial : ℝ) * (M : ℝ) ^ rank K := hreg
    _ ≤ (n.factorial : ℝ) * (M : ℝ) ^ n :=
        mul_le_mul (by exact_mod_cast Nat.factorial_le hr_le)
          (pow_le_pow_right₀ (by exact_mod_cast hM_ge) hr_le)
          (by positivity) (by positivity)
    _ = ((n.factorial * M ^ n : ℕ) : ℝ) := by push_cast; ring

lemma class_and_minkowski_of_discr_le {D : ℕ}
    (hD : |(NumberField.discr K : ℝ)| ≤ (D : ℝ)) :
    let n := Module.finrank ℚ K
    let B := 2 ^ n * (D + 1)
    0 < B ∧
    classNumber K ≤ countBound n B ∧
    mixedEmbedding.minkowskiBound K 1 < (mixedEmbedding.convexBodyLTFactor K) * B := by
  intro n B
  have hB_pos : 0 < B := Nat.mul_pos (pow_pos two_pos _) (Nat.succ_pos _)
  have hsqrt_le : Real.sqrt |(NumberField.discr K : ℝ)| ≤ (D : ℝ) + 1 := by
    calc Real.sqrt |(NumberField.discr K : ℝ)|
      _ ≤ Real.sqrt ((D : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      _ ≤ (D : ℝ) + 1 := by
          have h1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (D : ℝ) + 1)]
  refine ⟨hB_pos, ?_, ?_⟩
  · apply class_bound (B := B)
    have hr2 : InfinitePlace.nrComplexPlaces K ≤ n := by
      have := InfinitePlace.card_add_two_mul_card_eq_rank K
      omega
    have h4pi : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K ≤ (2 : ℝ) ^ n := by
      have h1 : 4 / Real.pi ≤ 2 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith [Real.two_le_pi]
      exact (pow_le_pow_left₀ (by positivity) h1 _).trans (pow_le_pow_right₀ one_le_two hr2)
    have hfac : (n.factorial : ℝ) / (n : ℝ) ^ n ≤ 1 := by
      have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
        exact_mod_cast Nat.factorial_le_pow n
      exact (div_le_one (pow_pos (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)) _)).mpr h1
    calc (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
          ((n.factorial : ℝ) / (n : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)|)
      _ ≤ (2 : ℝ) ^ n * (1 * ((D : ℝ) + 1)) := by
          apply mul_le_mul h4pi (mul_le_mul hfac hsqrt_le (Real.sqrt_nonneg _) zero_le_one)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
              (Real.sqrt_nonneg _)) (pow_nonneg (by norm_num) _)
      _ = (B : ℝ) := by push_cast [B]; ring
  · have hlt : Real.sqrt |(NumberField.discr K : ℝ)| < (D : ℝ) + 1 := by
      have h1 : Real.sqrt |(NumberField.discr K : ℝ)| ≤ Real.sqrt (D : ℝ) :=
        Real.sqrt_le_sqrt hD
      have h2 : Real.sqrt (D : ℝ) < (D : ℝ) + 1 := by
        have hsq : (Real.sqrt (D : ℝ)) ^ 2 < ((D : ℝ) + 1) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg D)]; nlinarith
        nlinarith [Real.sqrt_nonneg (D : ℝ)]
      exact h1.trans_lt h2
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
    have hhalf : ((2 : ENNReal)⁻¹) ^ InfinitePlace.nrComplexPlaces K ≤ 1 :=
      pow_le_one' (by norm_num) _
    have hfac1 : (1 : ENNReal) ≤ (mixedEmbedding.convexBodyLTFactor K : ENNReal) := by
      exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
    have hsqrt_lt : (NNReal.sqrt ‖NumberField.discr K‖₊ : ENNReal) < ENNReal.ofReal ((D : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt
    calc ((2 : ENNReal)⁻¹) ^ InfinitePlace.nrComplexPlaces K *
          (NNReal.sqrt ‖NumberField.discr K‖₊ : ENNReal) * (2 : ENNReal) ^ n
      _ ≤ 1 * (NNReal.sqrt ‖NumberField.discr K‖₊ : ENNReal) * (2 : ENNReal) ^ n := by gcongr
      _ = (2 : ENNReal) ^ n * (NNReal.sqrt ‖NumberField.discr K‖₊ : ENNReal) := by
          rw [one_mul, mul_comm]
      _ < (2 : ENNReal) ^ n * ENNReal.ofReal ((D : ℝ) + 1) :=
          ENNReal.mul_lt_mul_right (pow_ne_zero _ (by norm_num)) (by finiteness) hsqrt_lt
      _ = ((B : ℕ) : ENNReal) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
          congr 1; push_cast [B]; ring
      _ ≤ (mixedEmbedding.convexBodyLTFactor K : ENNReal) * ((B : ℕ) : ENNReal) := by
          calc ((B : ℕ) : ENNReal)
            _ = 1 * ((B : ℕ) : ENNReal) := (one_mul _).symm
            _ ≤ (mixedEmbedding.convexBodyLTFactor K : ENNReal) * ((B : ℕ) : ENNReal) := by gcongr

def majorant (l : List ℚ) : ℕ :=
  let n := l.length
  let D := discrBound l
  let B := 2 ^ n * (D + 1)
  let N := countBound n B
  let M := 2 * (n + 1) * seqBound n B N
  countBound n B * (n.factorial * M ^ n)

lemma prim_majorant : Primrec majorant := by
  have hn : Primrec (fun l : List ℚ => l.length) := Primrec.list_length
  have hD : Primrec discrBound := prim_discrBound
  have hB : Primrec (fun l : List ℚ => 2 ^ l.length * (discrBound l + 1)) :=
    Primrec.nat_mul.comp (prim_pow (Primrec.const 2) hn) (Primrec.succ.comp hD)
  have hN : Primrec (fun l : List ℚ => countBound l.length (2 ^ l.length * (discrBound l + 1))) :=
    prim_countBound hn hB
  have hM : Primrec (fun l : List ℚ =>
      2 * (l.length + 1) * seqBound l.length (2 ^ l.length * (discrBound l + 1))
        (countBound l.length (2 ^ l.length * (discrBound l + 1)))) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hn))
      (prim_seqBound hn hB hN)
  exact Primrec.nat_mul.comp hN
    (Primrec.nat_mul.comp (prim_factorial.comp hn) (prim_pow hM hn))

end

end UnitClassRegulatorMajorantAux

theorem Conjectures.CenterManuscripts.UnitClassRegulatorMajorant : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let major := fun (K : Type) [Field K] [NumberField K] (r : ℕ) => 0 < r ∧ (NumberField.classNumber K : ℝ) * NumberField.Units.regulator K ≤ r; ∃ f : A →. ℕ, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∃ r ∈ f l, major K r) := by
  classical
  refine ⟨fun l => Part.some (UnitClassRegulatorMajorantAux.majorant l),
    (UnitClassRegulatorMajorantAux.prim_majorant.to_comp).partrec, ?_⟩
  intro K _ _ a l ⟨hmin, hadj⟩
  refine ⟨UnitClassRegulatorMajorantAux.majorant l, Part.mem_some _, ?_, ?_⟩
  · unfold UnitClassRegulatorMajorantAux.majorant
    have hB_pos : 0 < 2 ^ l.length * (UnitClassRegulatorMajorantAux.discrBound l + 1) :=
      Nat.mul_pos (pow_pos two_pos _) (Nat.succ_pos _)
    have hseq_pos : 0 < UnitClassRegulatorMajorantAux.seqBound l.length
        (2 ^ l.length * (UnitClassRegulatorMajorantAux.discrBound l + 1))
        (UnitClassRegulatorMajorantAux.countBound l.length
          (2 ^ l.length * (UnitClassRegulatorMajorantAux.discrBound l + 1))) :=
      UnitClassRegulatorMajorantAux.seqBound_pos _ _ hB_pos _
    have hM_pos : 0 < 2 * (l.length + 1) * UnitClassRegulatorMajorantAux.seqBound l.length
        (2 ^ l.length * (UnitClassRegulatorMajorantAux.discrBound l + 1))
        (UnitClassRegulatorMajorantAux.countBound l.length
          (2 ^ l.length * (UnitClassRegulatorMajorantAux.discrBound l + 1))) :=
      Nat.mul_pos (Nat.mul_pos two_pos (Nat.succ_pos _)) hseq_pos
    exact Nat.mul_pos (pow_pos two_pos _)
      (Nat.mul_pos (Nat.factorial_pos _) (pow_pos hM_pos _))
  · set n := Module.finrank ℚ K
    set D := UnitClassRegulatorMajorantAux.discrBound l
    set B := 2 ^ n * (D + 1)
    set Bl := 2 ^ l.length * (D + 1)
    have hD : |(NumberField.discr K : ℝ)| ≤ (D : ℝ) :=
      UnitClassRegulatorMajorantAux.abs_discr_le_discrBound hmin hadj
    obtain ⟨hB_pos, hcl, hmink⟩ :=
      UnitClassRegulatorMajorantAux.class_and_minkowski_of_discr_le (K := K) hD
    have hn_le : n ≤ l.length := by
      let pba := (Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ a)).map
        ((Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv)
      change Module.finrank ℚ K ≤ l.length
      rw [pba.finrank]
      simp [pba, Algebra.adjoin.powerBasis,
        show minpoly ℚ a = UnitClassRegulatorMajorantAux.polOf l from hmin,
        UnitClassRegulatorMajorantAux.natDegree_polOf_le]
    have hB_le : B ≤ Bl := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hn_le)
    have hN_le : UnitClassRegulatorMajorantAux.countBound n B ≤
        UnitClassRegulatorMajorantAux.countBound l.length Bl := by
      unfold UnitClassRegulatorMajorantAux.countBound
      apply Nat.pow_le_pow_right two_pos
      calc B.factorial ^ n
        _ ≤ Bl.factorial ^ n := Nat.pow_le_pow_left (Nat.factorial_le hB_le) _
        _ ≤ Bl.factorial ^ l.length :=
            Nat.pow_le_pow_right (Nat.factorial_pos _) hn_le
    have hseq_le : ∀ k,
        UnitClassRegulatorMajorantAux.seqBound n B k ≤
        UnitClassRegulatorMajorantAux.seqBound l.length Bl k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        change B * (2 * UnitClassRegulatorMajorantAux.seqBound n B k ^ n) ^ n ≤
          Bl * (2 * UnitClassRegulatorMajorantAux.seqBound l.length Bl k ^ l.length) ^ l.length
        have h1 : UnitClassRegulatorMajorantAux.seqBound n B k ^ n ≤
            UnitClassRegulatorMajorantAux.seqBound l.length Bl k ^ l.length :=
          (Nat.pow_le_pow_left ih _).trans
            (Nat.pow_le_pow_right (UnitClassRegulatorMajorantAux.seqBound_pos _ _ (by positivity) _) hn_le)
        have h2 : (2 * UnitClassRegulatorMajorantAux.seqBound n B k ^ n) ^ n ≤
            (2 * UnitClassRegulatorMajorantAux.seqBound l.length Bl k ^ l.length) ^ l.length :=
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h1) _).trans
            (Nat.pow_le_pow_right (Nat.mul_pos two_pos
              (pow_pos (UnitClassRegulatorMajorantAux.seqBound_pos _ _ (by positivity) _) _)) hn_le)
        exact Nat.mul_le_mul hB_le h2
    have hreg := UnitClassRegulatorMajorantAux.regulator_bound_explicit hB_pos hmink
    have hM_le : 2 * (n + 1) * UnitClassRegulatorMajorantAux.seqBound n B
          (UnitClassRegulatorMajorantAux.countBound n B) ≤
        2 * (l.length + 1) * UnitClassRegulatorMajorantAux.seqBound l.length Bl
          (UnitClassRegulatorMajorantAux.countBound l.length Bl) := by
      have hBl_pos : 0 < Bl := Nat.mul_pos (pow_pos two_pos _) (Nat.succ_pos _)
      have hln1 : 1 ≤ l.length := (Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K))).trans hn_le
      have hs : UnitClassRegulatorMajorantAux.seqBound n B
            (UnitClassRegulatorMajorantAux.countBound n B) ≤
          UnitClassRegulatorMajorantAux.seqBound l.length Bl
            (UnitClassRegulatorMajorantAux.countBound l.length Bl) :=
        (hseq_le _).trans
          (UnitClassRegulatorMajorantAux.seqBound_mono l.length Bl hBl_pos hln1 hN_le)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hn_le)) hs
    have hM_pos : 1 ≤ 2 * (l.length + 1) * UnitClassRegulatorMajorantAux.seqBound l.length Bl
          (UnitClassRegulatorMajorantAux.countBound l.length Bl) := by
      have hBl_pos : 0 < Bl := Nat.mul_pos (pow_pos two_pos _) (Nat.succ_pos _)
      have hs := UnitClassRegulatorMajorantAux.seqBound_pos l.length Bl hBl_pos
        (UnitClassRegulatorMajorantAux.countBound l.length Bl)
      nlinarith
    have hreg_le : NumberField.Units.regulator K ≤
        ((l.length.factorial *
          (2 * (l.length + 1) * UnitClassRegulatorMajorantAux.seqBound l.length Bl
            (UnitClassRegulatorMajorantAux.countBound l.length Bl)) ^ l.length : ℕ) : ℝ) := by
      refine hreg.trans ?_
      exact_mod_cast Nat.mul_le_mul (Nat.factorial_le hn_le)
        ((Nat.pow_le_pow_left hM_le _).trans (Nat.pow_le_pow_right hM_pos hn_le))
    have hcl_le : (NumberField.classNumber K : ℝ) ≤
        (UnitClassRegulatorMajorantAux.countBound l.length Bl : ℝ) := by
      exact_mod_cast hcl.trans hN_le
    calc (NumberField.classNumber K : ℝ) * NumberField.Units.regulator K
      _ ≤ (UnitClassRegulatorMajorantAux.countBound l.length Bl : ℝ) *
          ((l.length.factorial *
            (2 * (l.length + 1) * UnitClassRegulatorMajorantAux.seqBound l.length Bl
              (UnitClassRegulatorMajorantAux.countBound l.length Bl)) ^ l.length : ℕ) : ℝ) :=
          mul_le_mul hcl_le hreg_le (NumberField.Units.regulator_pos K).le (by positivity)
      _ = (UnitClassRegulatorMajorantAux.majorant l : ℝ) := by
          unfold UnitClassRegulatorMajorantAux.majorant
          push_cast; rfl
