import Mathlib

namespace Conjectures.Collatz.ArcIndexSaturationProof

private def seg (n : ℕ) (x a : ℕ → ℕ) : Prop :=
  (∀ i ≤ n, x i % 2 = 1) ∧
  (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1)

private lemma seg_of_succ {n : ℕ} {x a : ℕ → ℕ} (h : seg (n + 1) x a) :
    seg n x a ∧ x (n + 1) % 2 = 1 ∧ 0 < a n ∧ 2 ^ a n * x (n + 1) = 3 * x n + 1 := by
  refine ⟨⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i (by omega)⟩,
    h.1 (n + 1) le_rfl, (h.2 n (by omega)).1, (h.2 n (by omega)).2⟩

private lemma seg_extend {n : ℕ} {x a : ℕ → ℕ} {z : ℕ}
    (hx : seg n x a) (hz : z % 2 = 1) (ha : 0 < a n) (heq : 2 ^ a n * z = 3 * x n + 1) :
    ∃ x' : ℕ → ℕ, seg (n + 1) x' a ∧ x' (n + 1) = z := by
  refine ⟨fun i => if i ≤ n then x i else z, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    by_cases h : i ≤ n
    · simp only [h, ite_true]
      exact hx.1 i h
    · simp only [h, ite_false]
      exact hz
  · intro i hi
    by_cases h : i < n
    · have h1 : i ≤ n := by omega
      have h2 : i + 1 ≤ n := by omega
      simp only [h1, h2, ite_true]
      exact hx.2 i h
    · have hin : i = n := by omega
      subst i
      have h1 : n ≤ n := le_rfl
      have h2 : ¬ (n + 1 ≤ n) := by omega
      simp only [h1, h2, ite_true, ite_false]
      exact ⟨ha, heq⟩
  · have h2 : ¬ (n + 1 ≤ n) := by omega
    simp only [h2, ite_false]

private lemma coprime_two_pow_three_pow (k m : ℕ) : Nat.Coprime (2 ^ k) (3 ^ m) := by
  have h23 : Nat.Coprime 2 3 := by decide
  exact (h23.pow_left k).pow_right m

private lemma exists_inv_mod (A M : ℕ) (hM : 0 < M) (hcop : Nat.Coprime A M) :
    ∃ u : ℕ, (A * u) % M = 1 % M := by
  have hg : (Nat.gcd A M : ℤ) = (A : ℤ) * Nat.gcdA A M + (M : ℤ) * Nat.gcdB A M :=
    Nat.gcd_eq_gcd_ab A M
  rw [hcop.gcd_eq_one] at hg
  have hMi : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  let uInt : ℤ := Nat.gcdA A M % (M : ℤ)
  have hu0 : 0 ≤ uInt := Int.emod_nonneg _ (ne_of_gt hMi)
  refine ⟨uInt.toNat, ?_⟩
  have huEq : (uInt.toNat : ℤ) = uInt := Int.toNat_of_nonneg hu0
  have hmod : ((A * uInt.toNat : ℕ) : ℤ) % (M : ℤ) = (1 : ℤ) % (M : ℤ) := by
    push_cast
    rw [huEq]
    have h1 : ((A : ℤ) * (Nat.gcdA A M % (M : ℤ))) % (M : ℤ) =
        ((A : ℤ) * Nat.gcdA A M) % (M : ℤ) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    push_cast at hg
    have h2 : (A : ℤ) * Nat.gcdA A M = 1 - (M : ℤ) * Nat.gcdB A M := by linarith
    rw [h2, sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
  exact_mod_cast hmod

private lemma exists_unique_mod_of_word (n : ℕ) (a : ℕ → ℕ) (ha : ∀ i < n, 0 < a i) :
    ∃ r < 2 * 3 ^ n, ∀ z : ℕ,
      (∃ x : ℕ → ℕ, seg n x a ∧ x n = z) ↔ z % (2 * 3 ^ n) = r := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, fun z => ?_⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx.1 0 le_rfl
    · intro hz
      refine ⟨fun _ => z, ⟨fun i hi => by simpa using hz, fun i hi => by omega⟩, rfl⟩
  | succ n ih =>
    obtain ⟨r, hrlt, hr⟩ := ih (fun i hi => ha i (by omega))
    have hrodd : r % 2 = 1 := by
      have hrmod : r % (2 * 3 ^ n) = r := Nat.mod_eq_of_lt hrlt
      obtain ⟨x, hx, hxr⟩ := (hr r).2 hrmod
      rw [← hxr]
      exact hx.1 n le_rfl
    have han : 0 < a n := ha n (by omega)
    set M := 3 ^ (n + 1) with hMdef
    have hMpos : 0 < M := by positivity
    have hModd : M % 2 = 1 := by
      rw [hMdef, Nat.pow_mod]
      norm_num
    have hcopAM : Nat.Coprime (2 ^ a n) M := coprime_two_pow_three_pow (a n) (n + 1)
    have hcop2M : Nat.Coprime 2 M := by
      rw [hMdef]
      exact (by decide : Nat.Coprime 2 3).pow_right (n + 1)
    obtain ⟨u, hu⟩ := exists_inv_mod (2 ^ a n) M hMpos hcopAM
    let z1 := (u * (3 * r + 1)) % M
    have hz1lt : z1 < M := Nat.mod_lt _ hMpos
    let r' := if z1 % 2 = 1 then z1 else z1 + M
    have hr'lt : r' < 2 * M := by
      dsimp [r']
      split_ifs <;> omega
    have hr'odd : r' % 2 = 1 := by
      dsimp [r']
      split_ifs with h
      · exact h
      · omega
    have hAr' : (2 ^ a n * r') % M = (3 * r + 1) % M := by
      have hr'mod : r' % M = z1 % M := by
        dsimp [r']
        split_ifs
        · rfl
        · rw [Nat.add_mod_right]
      calc
        (2 ^ a n * r') % M = ((2 ^ a n % M) * (r' % M)) % M := Nat.mul_mod _ _ _
        _ = ((2 ^ a n % M) * (z1 % M)) % M := by rw [hr'mod]
        _ = (2 ^ a n * z1) % M := (Nat.mul_mod _ _ _).symm
        _ = (2 ^ a n * (u * (3 * r + 1))) % M := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((2 ^ a n * u) * (3 * r + 1)) % M := by rw [mul_assoc]
        _ = (((2 ^ a n * u) % M) * ((3 * r + 1) % M)) % M := Nat.mul_mod _ _ _
        _ = ((1 % M) * ((3 * r + 1) % M)) % M := by rw [hu]
        _ = (1 * (3 * r + 1)) % M := (Nat.mul_mod _ _ _).symm
        _ = (3 * r + 1) % M := by rw [one_mul]
    have h2pow_even : 2 ^ a n % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, a n = k + 1 := ⟨a n - 1, by omega⟩
      rw [hk, pow_succ]
      omega
    refine ⟨r', hr'lt, fun z => ?_⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxn, hzodd, _, heq⟩ := seg_of_succ hx
      have hxrmod : x n % (2 * 3 ^ n) = r := (hr (x n)).1 ⟨x, hxn, rfl⟩
      have h3r : (3 * x n + 1) % M = (3 * r + 1) % M := by
        have h3eq : (3 * x n) % (3 * (2 * 3 ^ n)) = 3 * r := by
          rw [Nat.mul_mod_mul_left, hxrmod]
        have hMdiv : M ∣ 3 * (2 * 3 ^ n) := by
          refine ⟨2, ?_⟩
          rw [hMdef, pow_succ]
          ring
        have hmodM : (3 * x n) % M = (3 * r) % M := by
          calc
            (3 * x n) % M = ((3 * x n) % (3 * (2 * 3 ^ n))) % M :=
              (Nat.mod_mod_of_dvd _ hMdiv).symm
            _ = (3 * r) % M := by rw [h3eq]
        rw [Nat.add_mod, hmodM, ← Nat.add_mod]
      have hAz : (2 ^ a n * x (n + 1)) % M = (2 ^ a n * r') % M := by
        rw [heq, h3r, hAr']
      have hME_M : Nat.ModEq M (x (n + 1)) r' :=
        Nat.ModEq.cancel_left_of_coprime hcopAM.symm hAz
      have hME_2 : Nat.ModEq 2 (x (n + 1)) r' := by
        show x (n + 1) % 2 = r' % 2
        rw [hzodd, hr'odd]
      have hME_2M : Nat.ModEq (2 * M) (x (n + 1)) r' :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop2M).1 ⟨hME_2, hME_M⟩
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hr'lt] using hME_2M
    · intro hzmod
      have hME_2M : Nat.ModEq (2 * M) z r' := by
        show z % (2 * M) = r' % (2 * M)
        rw [hzmod, Nat.mod_eq_of_lt hr'lt]
      have hME_2 : Nat.ModEq 2 z r' := hME_2M.of_mul_right M
      have hME_M : Nat.ModEq M z r' := hME_2M.of_mul_left 2
      have hzodd : z % 2 = 1 := by
        have : z % 2 = r' % 2 := hME_2
        omega
      have hzpos : 1 ≤ z := by omega
      have h2pow_pos : 2 ≤ 2 ^ a n := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a n := Nat.pow_le_pow_right (by norm_num) han
      have hAz_ge : 2 ≤ 2 ^ a n * z := by
        calc
          2 = 2 * 1 := by norm_num
          _ ≤ 2 ^ a n * z := Nat.mul_le_mul h2pow_pos hzpos
      have hAz_modM : (2 ^ a n * z) % M = (3 * r + 1) % M := by
        have h1 : Nat.ModEq M (2 ^ a n * z) (2 ^ a n * r') := hME_M.mul_left (2 ^ a n)
        exact Eq.trans h1 hAr'
      have hAz_mod2 : (2 ^ a n * z) % 2 = (3 * r + 1) % 2 := by
        rw [Nat.mul_mod, h2pow_even]
        omega
      have hAz_mod2M : Nat.ModEq (2 * M) (2 ^ a n * z) (3 * r + 1) :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop2M).1 ⟨hAz_mod2, hAz_modM⟩
      have h3divM : 3 ∣ M := by
        rw [hMdef, pow_succ]
        exact dvd_mul_left 3 _
      have hAz_mod3 : (2 ^ a n * z) % 3 = 1 := by
        have h1 : (2 ^ a n * z) % 3 = (3 * r + 1) % 3 := by
          calc
            (2 ^ a n * z) % 3 = ((2 ^ a n * z) % M) % 3 := (Nat.mod_mod_of_dvd _ h3divM).symm
            _ = ((3 * r + 1) % M) % 3 := by rw [hAz_modM]
            _ = (3 * r + 1) % 3 := Nat.mod_mod_of_dvd _ h3divM
        omega
      let w := (2 ^ a n * z - 1) / 3
      have hw_eq : 3 * w + 1 = 2 ^ a n * z := by
        dsimp [w]
        omega
      have h3r_lt : 3 * r + 1 < 2 * M := by
        have : 2 * M = 3 * (2 * 3 ^ n) := by
          rw [hMdef, pow_succ]
          ring
        omega
      have h3w_mod : (3 * w + 1) % (2 * M) = 3 * r + 1 := by
        rw [hw_eq]
        simpa [Nat.ModEq, Nat.mod_eq_of_lt h3r_lt] using hAz_mod2M
      have hw_mod : w % (2 * 3 ^ n) = r := by
        have h2Meq : 2 * M = 3 * (2 * 3 ^ n) := by
          rw [hMdef, pow_succ]
          ring
        have h1 : (3 * w) % (3 * (2 * 3 ^ n)) = 3 * r := by
          have hlt : 3 * r + 1 < 3 * (2 * 3 ^ n) := by omega
          have hsub : (3 * w + 1) % (3 * (2 * 3 ^ n)) = 3 * r + 1 := by
            rwa [← h2Meq]
          have hq := Nat.div_add_mod (3 * w + 1) (3 * (2 * 3 ^ n))
          have hdiv : 3 * (2 * 3 ^ n) ∣ (3 * w + 1) - (3 * r + 1) := by
            refine ⟨(3 * w + 1) / (3 * (2 * 3 ^ n)), ?_⟩
            omega
          have h3w_eq : 3 * w = 3 * (2 * 3 ^ n) * ((3 * w + 1) / (3 * (2 * 3 ^ n))) + 3 * r := by
            omega
          rw [h3w_eq, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [Nat.mul_mod_mul_left] at h1
        omega
      obtain ⟨x, hx, hxw⟩ := (hr w).2 hw_mod
      rw [← hxw] at hw_eq
      exact seg_extend hx hzodd han hw_eq.symm

private lemma two_pow_mod_three_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h, pow_add, Nat.mul_mod, ih]
    norm_num

private lemma two_pow_mod_three_even (k : ℕ) : 2 ^ (2 * k + 2) % 3 = 1 := by
  have h : 2 * k + 2 = (2 * k + 1) + 1 := by omega
  rw [h, pow_succ, Nat.mul_mod, two_pow_mod_three_odd]

private lemma word_unique_of_same_end {n : ℕ} {b x x' a a' : ℕ → ℕ}
    (hx : seg n x a) (hx' : seg n x' a') (hend : x n = x' n)
    (hb : ∀ i < n, (a i - 1) / 2 = b i) (hb' : ∀ i < n, (a' i - 1) / 2 = b i) :
    ∀ i < n, a i = a' i := by
  induction n with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    obtain ⟨hxn, _, han, heq⟩ := seg_of_succ hx
    obtain ⟨hx'n, _, ha'n, heq'⟩ := seg_of_succ hx'
    have hbn : (a n - 1) / 2 = b n := hb n (by omega)
    have hb'n : (a' n - 1) / 2 = b n := hb' n (by omega)
    have ha_cases : a n = 2 * b n + 1 ∨ a n = 2 * b n + 2 := by omega
    have ha'_cases : a' n = 2 * b n + 1 ∨ a' n = 2 * b n + 2 := by omega
    have hmod1 : (2 ^ a n * x (n + 1)) % 3 = 1 := by
      rw [heq]
      omega
    have hmod2 : (2 ^ a' n * x (n + 1)) % 3 = 1 := by
      rw [hend, heq']
      omega
    have ha_eq : a n = a' n := by
      rcases ha_cases with h1 | h1 <;> rcases ha'_cases with h2 | h2
      · omega
      · rw [h1, Nat.mul_mod, two_pow_mod_three_odd] at hmod1
        rw [h2, Nat.mul_mod, two_pow_mod_three_even] at hmod2
        omega
      · rw [h1, Nat.mul_mod, two_pow_mod_three_even] at hmod1
        rw [h2, Nat.mul_mod, two_pow_mod_three_odd] at hmod2
        omega
      · omega
    have hxn_eq : x n = x' n := by
      have : 3 * x n + 1 = 3 * x' n + 1 := by
        rw [← heq, ← heq', ha_eq, hend]
      omega
    have hprev := ih hxn hx'n hxn_eq (fun i hi => hb i (by omega)) (fun i hi => hb' i (by omega))
    intro i hi
    by_cases hlt : i < n
    · exact hprev i hlt
    · have : i = n := by omega
      subst this
      exact ha_eq

open scoped Classical in
private lemma main_card (n : ℕ) (b : ℕ → ℕ) :
    let valid := fun z : ℕ =>
      ∃ x a : ℕ → ℕ, seg n x a ∧ x n = z ∧ ∀ i < n, (a i - 1) / 2 = b i
    ((Finset.range (2 * 3 ^ n)).filter valid).card = 2 ^ n := by
  intro valid
  let word : (Fin n → Bool) → ℕ → ℕ := fun f i =>
    if h : i < n then 2 * b i + (if f ⟨i, h⟩ then 2 else 1) else 1
  have hword_pos : ∀ (f : Fin n → Bool) (i : ℕ), i < n → 0 < word f i := by
    intro f i hi
    dsimp [word]
    rw [dite_eq_left hi]
    split_ifs <;> omega
  have hword_b : ∀ (f : Fin n → Bool) (i : ℕ), i < n → (word f i - 1) / 2 = b i := by
    intro f i hi
    dsimp [word]
    rw [dite_eq_left hi]
    split_ifs <;> omega
  let rOf : (Fin n → Bool) → ℕ := fun f =>
    Classical.choose (exists_unique_mod_of_word n (word f) (hword_pos f))
  have hrOf_lt : ∀ f, rOf f < 2 * 3 ^ n := fun f =>
    (Classical.choose_spec (exists_unique_mod_of_word n (word f) (hword_pos f))).1
  have hrOf_iff : ∀ f z,
      (∃ x : ℕ → ℕ, seg n x (word f) ∧ x n = z) ↔ z % (2 * 3 ^ n) = rOf f := fun f =>
    (Classical.choose_spec (exists_unique_mod_of_word n (word f) (hword_pos f))).2
  have hcard_eq :
      (Finset.univ : Finset (Fin n → Bool)).card =
        ((Finset.range (2 * 3 ^ n)).filter valid).card := by
    refine Finset.card_bij (fun f _ => rOf f) ?_ ?_ ?_
    · intro f _
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hrOf_lt f, ?_⟩
      obtain ⟨x, hx, hxr⟩ := (hrOf_iff f (rOf f)).2 (Nat.mod_eq_of_lt (hrOf_lt f))
      exact ⟨x, word f, hx, hxr, hword_b f⟩
    · intro f _ g _ hfg
      obtain ⟨xf, hxf, hxfr⟩ := (hrOf_iff f (rOf f)).2 (Nat.mod_eq_of_lt (hrOf_lt f))
      obtain ⟨xg, hxg, hxgr⟩ := (hrOf_iff g (rOf g)).2 (Nat.mod_eq_of_lt (hrOf_lt g))
      have hend : xf n = xg n := by rw [hxfr, hxgr, hfg]
      have hweq := word_unique_of_same_end hxf hxg hend (hword_b f) (hword_b g)
      funext i
      have hi := hweq i.1 i.2
      dsimp [word] at hi
      rw [dite_eq_left i.2, dite_eq_left i.2] at hi
      cases hf : f i <;> cases hg : g i <;> simp [hf, hg] at hi ⊢
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_range] at hz
      rcases hz with ⟨hzlt, x, a, hx, hxz, hba⟩
      let f : Fin n → Bool := fun i => decide (a i.1 = 2 * b i.1 + 2)
      have ha_eq : ∀ i < n, word f i = a i := by
        intro i hi
        have hpos : 0 < a i := (hx.2 i hi).1
        have hbi : (a i - 1) / 2 = b i := hba i hi
        dsimp [word, f]
        rw [dite_eq_left hi]
        by_cases h2 : a i = 2 * b i + 2
        · simp [h2]
        · have h1 : a i = 2 * b i + 1 := by omega
          simp [h1]
      have hsegf : seg n x (word f) := by
        refine ⟨hx.1, fun i hi => ?_⟩
        rw [ha_eq i hi]
        exact hx.2 i hi
      have hzmod : z % (2 * 3 ^ n) = rOf f := (hrOf_iff f z).1 ⟨x, hsegf, hxz⟩
      refine ⟨f, Finset.mem_univ f, ?_⟩
      rw [← hzmod, Nat.mod_eq_of_lt hzlt]
  rw [← hcard_eq]
  simp

end Conjectures.Collatz.ArcIndexSaturationProof

theorem Conjectures.Collatz.ArcIndexSaturation : (by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n : ℕ) (b : ℕ → ℕ),
      let valid := fun z : ℕ =>
        ∃ x a : ℕ → ℕ, seg n x a ∧ x n = z ∧
          ∀ i < n, (a i - 1) / 2 = b i;
      ((Finset.range (2 * 3 ^ n)).filter valid).card = 2 ^ n)) := by
  classical
  dsimp only
  intro n b
  exact Conjectures.Collatz.ArcIndexSaturationProof.main_card n b
