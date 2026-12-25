import Mathlib
import Conjectures.Bsd.ClosureUpperAirSubsV1

theorem Conjectures.Bsd.UpperAirSubsP373CrystalSeriesHarden : (Conjectures.Bsd.UpperAirSubsV1.Crystal.CrystalSeriesHardenProp) := by
  classical
  open Conjectures.Bsd.UpperAirSubsV1.Crystal in
  have hr_pos : ∀ (p : Fog) (i : ℤ), 0 < p.r i := fun p i => zpow_pos p.pos i
  have hr_zero : ∀ (p : Fog), p.r 0 = 1 := fun p => by simp [Fog.r]
  have hr_anti : ∀ (p : Fog) {i j : ℤ}, i ≤ j → p.r j ≤ p.r i := fun p {i j} hij => by
    exact zpow_le_zpow_right_of_le_one₀ p.pos p.lt.le hij
  have hr_strict : ∀ (p : Fog) {i j : ℤ}, i < j → p.r j < p.r i := fun p {i j} hij => by
    exact zpow_lt_zpow_right_of_lt_one₀ p.pos p.lt hij
  have hr_add : ∀ (p : Fog) (i j : ℤ), p.r (i + j) = p.r i * p.r j := fun p i j => by
    simp [Fog.r, zpow_add₀ p.pos.ne']
  have hr_nat : ∀ (p : Fog) (k : ℕ), p.r (k : ℤ) = p.v p.s ^ k := fun p k => by
    simp [Fog.r]
  have hB_mono : ∀ (p : Fog) {i j : ℤ} {a : ℂ}, i ≤ j → p.B j a → p.B i a :=
    fun p {_ _ _} hij ha => ha.trans (hr_anti p hij)
  have hB_add : ∀ (p : Fog) {i : ℤ} {a b : ℂ}, p.B i a → p.B i b → p.B i (a + b) :=
    fun p {_ _ _} ha hb => (p.nonarch _ _).trans (max_le ha hb)
  have hB_neg : ∀ (p : Fog) {i : ℤ} {a : ℂ}, p.B i a → p.B i (-a) :=
    fun p {_ _} ha => by simpa [Fog.B, p.v.map_neg] using ha
  have hB_sub : ∀ (p : Fog) {i : ℤ} {a b : ℂ}, p.B i a → p.B i b → p.B i (a - b) :=
    fun p {_ _ _} ha hb => by rw [sub_eq_add_neg]; exact hB_add p ha (hB_neg p hb)
  have hB_mul : ∀ (p : Fog) {i j : ℤ} {a b : ℂ}, p.B i a → p.B j b → p.B (i + j) (a * b) :=
    fun p {_ _ _ _} ha hb => by
      simp only [Fog.B, map_mul, hr_add]
      exact mul_le_mul ha hb (p.v.nonneg _) (hr_pos p _).le
  have hB_mul0 : ∀ (p : Fog) {i : ℤ} {a b : ℂ}, p.B i a → p.B 0 b → p.B i (a * b) :=
    fun p {i _ _} ha hb => by simpa using hB_mul p ha hb
  have hB_zero : ∀ (p : Fog) (i : ℤ), p.B i 0 :=
    fun p i => by simp only [Fog.B, map_zero]; exact (hr_pos p i).le
  have hB_one : ∀ (p : Fog), p.B 0 1 :=
    fun p => by simp [Fog.B, hr_zero]
  have hB_nat : ∀ (p : Fog) (k : ℕ), p.B 0 (k : ℂ) := fun p k => by
    induction k with
    | zero => simpa using hB_zero p 0
    | succ m ih => push_cast; exact hB_add p ih (hB_one p)
  have hB_sum : ∀ (p : Fog) {ι : Type} (s : Finset ι) {i : ℤ} (f : ι → ℂ),
      (∀ k ∈ s, p.B i (f k)) → p.B i (∑ k ∈ s, f k) := by
    intro p ι s i f hf
    induction s using Finset.induction_on with
    | empty => simpa using hB_zero p i
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact hB_add p (hf a (Finset.mem_insert_self _ _))
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
  have hB_pow : ∀ (p : Fog) {i : ℤ} {a : ℂ} (k : ℕ), p.B i a → p.B (k * i) (a ^ k) := by
    intro p i a k ha
    induction k with
    | zero => simp [hr_zero, Fog.B]
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℤ) * i = (m : ℤ) * i + i by push_cast; ring]
      exact hB_mul p ih ha
  have hsame_symm : ∀ (p : Fog) {i : ℤ} {a b : ℂ}, p.Same i a b → p.Same i b a :=
    fun p {_ a b} h => by
      change p.B _ (b - a)
      rw [show b - a = -(a - b) by ring]
      exact hB_neg p h
  have hsame_trans : ∀ (p : Fog) {i : ℤ} {a b c : ℂ}, p.Same i a b → p.Same i b c → p.Same i a c :=
    fun p {_ a b c} h1 h2 => by
      change p.B _ (a - c)
      rw [show a - c = (a - b) + (b - c) by ring]
      exact hB_add p h1 h2
  have hsame_mono : ∀ (p : Fog) {i j : ℤ} {a b : ℂ}, i ≤ j → p.Same j a b → p.Same i a b :=
    fun p {_ _ _ _} hij h => hB_mono p hij h
  have htight_add : ∀ (p : Fog) (i j : ℤ) (a b : ℂ), p.Tight i a → p.B j b → i < j → p.Tight i (a + b) := by
    intro p i j a b ha hb hij
    change p.v (a + b) = p.r i
    have hlt : p.v b < p.v a := by
      calc p.v b ≤ p.r j := hb
        _ < p.r i := hr_strict p hij
        _ = p.v a := ha.symm
    apply le_antisymm
    · calc p.v (a + b) ≤ max (p.v a) (p.v b) := p.nonarch a b
        _ = p.v a := max_eq_left hlt.le
        _ = p.r i := ha
    · have h1 : p.v a ≤ max (p.v (a + b)) (p.v (-b)) := by
        have := p.nonarch (a + b) (-b)
        simpa using this
      rw [p.v.map_neg] at h1
      have : p.v a ≤ p.v (a + b) := by
        rcases le_total (p.v (a + b)) (p.v b) with hm | hm
        · rw [max_eq_right hm] at h1; linarith
        · rwa [max_eq_left hm] at h1
      linarith [ha.symm.le]
  have htight_ne_zero : ∀ (p : Fog) {i : ℤ} {a : ℂ}, p.Tight i a → a ≠ 0 := by
    intro p i a ha h0
    subst h0
    have := hr_pos p i
    simp [Fog.Tight] at ha
    linarith
  have htight_mul0 : ∀ (p : Fog) {a b : ℂ}, p.Tight 0 a → p.Tight 0 b → p.Tight 0 (a * b) := by
    intro p a b ha hb
    simp only [Fog.Tight, hr_zero, map_mul] at ha hb ⊢
    rw [ha, hb, mul_one]
  have htight_pow0 : ∀ (p : Fog) {a : ℂ} (k : ℕ), p.Tight 0 a → p.Tight 0 (a ^ k) := by
    intro p a k ha
    induction k with
    | zero => simp [Fog.Tight, hr_zero]
    | succ m ih => rw [pow_succ]; exact htight_mul0 p ih ha
  have htight_inv0 : ∀ (p : Fog) {a : ℂ}, p.Tight 0 a → p.Tight 0 a⁻¹ := by
    intro p a ha
    simp only [Fog.Tight, hr_zero, map_inv₀] at ha ⊢
    rw [ha, inv_one]
  refine ⟨htight_add, ?_⟩
  intro p X D _ _ _ _ S d e f g
  have hAt_zero : ∀ (k : D), S.At k 0 := fun k => by
    have h0 := S.constAt (hB_zero p 0)
    exact S.inflate h0 zero_le
  have hAt_one : ∀ (k : D), S.At k 1 := fun k => by
    have h1 := S.constAt (hB_one p)
    exact S.inflate h1 zero_le
  have hAt_neg : ∀ {k : D} {h : X → ℂ}, S.At k h → S.At k (-h) := fun {k h} hh => by
    have hm := S.constAt (hB_neg p (hB_one p))
    have hprod := S.mulAt hm hh
    rw [zero_add] at hprod
    convert hprod using 1
    ext x; simp
  have hAt_sub : ∀ {k : D} {h1 h2 : X → ℂ}, S.At k h1 → S.At k h2 → S.At k (h1 - h2) :=
    fun h1 h2 => by rw [sub_eq_add_neg]; exact S.addAt h1 (hAt_neg h2)
  have hAt_nat_mul : ∀ (m : ℕ) {k : D} {h : X → ℂ}, S.At k h → S.At k (fun x => (m : ℂ) * h x) :=
    fun m {k h} hh => by
      have hm := S.constAt (hB_nat p m)
      have hprod := S.mulAt hm hh
      rw [zero_add] at hprod
      exact hprod
  have hAt_pow : ∀ {k : D} {h : X → ℂ} (m : ℕ), S.At k h → S.At (m • k) (h ^ m) := by
    intro k h m hh
    induction m with
    | zero =>
      simpa [zero_nsmul] using (show S.At 0 1 from S.constAt (hB_one p))
    | succ t ih =>
      rw [pow_succ, succ_nsmul]
      exact S.mulAt ih hh
  have hAt_sum : ∀ {ι : Type} (s : Finset ι) {k : D} (h : ι → X → ℂ),
      (∀ i ∈ s, S.At k (h i)) → S.At k (fun x => ∑ i ∈ s, h i x) := by
    intro ι s k h hh
    induction s using Finset.induction_on with
    | empty =>
      exact (show S.At k (fun _ => 0) from hAt_zero k)
    | @insert a t hat ih =>
      have heq : (fun x => ∑ i ∈ insert a t, h i x) = h a + (fun x => ∑ i ∈ t, h i x) := by
        ext x; simp [Finset.sum_insert hat]
      rw [heq]
      exact S.addAt (hh a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hh i (Finset.mem_insert_of_mem hi)))
  have hsoft_valid : ∀ {n : ℕ} {k : D} {h : X → ℂ}, S.softAt n k h → ∀ x, p.B 0 (h x) := by
    rintro n k h ⟨h0, hh0, hcl⟩ x
    have hsplit : h x = h0 x + (h x - h0 x) := by ring
    rw [hsplit]
    exact hB_add p (S.valid hh0 x) (hB_mono p (Int.natCast_nonneg n) (hcl x))
  have hsoft_zero_of_valid : ∀ {k : D} {h : X → ℂ}, (∀ x, p.B 0 (h x)) → S.softAt 0 k h := by
    intro k h hv
    exact ⟨0, hAt_zero k, fun x => by simpa [Fog.Same] using hv x⟩
  have hsoft_harden : ∀ {k : D} {h : X → ℂ} {n : ℕ}, 0 < n → FrAt p (S.softAt n) k h →
      ∃ a b : X → ℂ, S.At k a ∧ S.At k b ∧ (∀ x, p.Tight 0 (b x)) ∧
        ∀ x, p.Same (n : ℤ) ((b * h) x) (a x) := by
    rintro k h n hn ⟨bs, hbt, ⟨b, hbAt, hbcl⟩, ⟨a, haAt, hacl⟩⟩
    have hbh_valid : ∀ x, p.B 0 (h x) := fun x => by
      have h1 : p.B 0 (bs x * h x) := hsoft_valid ⟨a, haAt, hacl⟩ x
      simp only [Fog.B, hr_zero, map_mul] at h1 ⊢
      have hb1 : p.v (bs x) = 1 := by simpa [Fog.Tight, hr_zero] using hbt x
      rwa [hb1, one_mul] at h1
    have hb_tight : ∀ x, p.Tight 0 (b x) := fun x => by
      have hsplit : b x = bs x + (b x - bs x) := by ring
      rw [hsplit]
      exact htight_add p 0 (n : ℤ) (bs x) (b x - bs x) (hbt x)
        (hsame_symm p (hbcl x)) (by exact_mod_cast hn)
    refine ⟨a, b, haAt, hbAt, hb_tight, fun x => ?_⟩
    change p.B (n : ℤ) (b x * h x - a x)
    have hsplit : b x * h x - a x = (b x - bs x) * h x + (bs x * h x - a x) := by ring
    rw [hsplit]
    exact hB_add p (hB_mul0 p (hsame_symm p (hbcl x)) (hbh_valid x)) (hacl x)
  have hsoft_inv : ∀ (n : ℕ) {k l : D} {h : X → ℂ},
      S.softAt n k h → (∀ x, p.Tight 0 (h x)) → S.softAt 1 l h⁻¹ →
      S.softAt n (n • (k + l)) h⁻¹ := by
    intro n k l h hfh hht hhinv
    by_cases hn0 : n = 0
    · subst hn0
      exact hsoft_zero_of_valid (fun x => (htight_inv0 p (hht x)).le.trans (by simp [hr_zero]))
    · obtain ⟨h0, hh0, hcl⟩ := hfh
      obtain ⟨q, hq, hqcl⟩ := hhinv
      let t : X → ℂ := fun x => 1 - h0 x * q x
      have htAt : S.At (k + l) t := hAt_sub (hAt_one (k + l)) (S.mulAt hh0 hq)
      have htB : ∀ x, p.B 1 (t x) := fun x => by
        change p.B 1 (1 - h0 x * q x)
        have hsplit' : 1 - h0 x * q x = (h x - h0 x) * q x + h x * ((h x)⁻¹ - q x) := by
          have hne : h x ≠ 0 := htight_ne_zero p (hht x)
          rw [mul_sub, mul_inv_cancel₀ hne]; ring
        rw [hsplit']
        have h1 : p.B 1 ((h x - h0 x) * q x) :=
          hB_mul0 p (hsame_mono p (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)) (hcl x)) (S.valid hq x)
        have h2 : p.B 1 (h x * ((h x)⁻¹ - q x)) := by
          rw [mul_comm]
          exact hB_mul0 p (hqcl x) (hht x).le
        exact hB_add p h1 h2
      let approx : X → ℂ := fun x => q x * ∑ j ∈ Finset.range n, (t x) ^ j
      have happroxAt : S.At (n • (k + l)) approx := by
        have hsumAt : S.At ((n - 1) • (k + l)) (fun x => ∑ j ∈ Finset.range n, (t x) ^ j) := by
          refine hAt_sum (Finset.range n) (fun j x => (t x) ^ j) (fun j hj => ?_)
          have hle : j ≤ n - 1 := by
            have := Finset.mem_range.mp hj; omega
          exact S.inflate (hAt_pow j htAt) (nsmul_le_nsmul_left zero_le hle)
        have hmul := S.mulAt hq hsumAt
        have hgrade : l + (n - 1) • (k + l) ≤ n • (k + l) := by
          have h1 : n • (k + l) = (k + l) + (n - 1) • (k + l) := by
            have : n = 1 + (n - 1) := by omega
            conv_lhs => rw [this]
            rw [add_nsmul, one_nsmul]
          rw [h1]
          exact add_le_add_left (le_add_self : l ≤ k + l) _
        exact S.inflate hmul hgrade
      have happrox_valid : ∀ x, p.B 0 (approx x) := S.valid happroxAt
      refine ⟨approx, happroxAt, fun x => ?_⟩
      change p.B (n : ℤ) ((h x)⁻¹ - approx x)
      have hne : h x ≠ 0 := htight_ne_zero p (hht x)
      have hgeom : (1 - t x) * ∑ j ∈ Finset.range n, (t x) ^ j = 1 - (t x) ^ n := by
        have := mul_geom_sum (t x) n
        calc (1 - t x) * ∑ j ∈ Finset.range n, (t x) ^ j
            = -((t x - 1) * ∑ j ∈ Finset.range n, (t x) ^ j) := by ring
          _ = -((t x) ^ n - 1) := by rw [this]
          _ = 1 - (t x) ^ n := by ring
      have hdiff : (h x)⁻¹ - approx x = (h x)⁻¹ * ((h0 x - h x) * approx x + (t x) ^ n) := by
        have h0q : h0 x * approx x = 1 - (t x) ^ n := by
          calc h0 x * (q x * ∑ j ∈ Finset.range n, (t x) ^ j)
              = (1 - t x) * ∑ j ∈ Finset.range n, (t x) ^ j := by dsimp [t]; ring
            _ = 1 - (t x) ^ n := hgeom
        field_simp [hne]
        linear_combination -h0q
      rw [hdiff, mul_comm]
      refine hB_mul0 p ?_ (htight_inv0 p (hht x)).le
      have h1 : p.B (n : ℤ) ((h0 x - h x) * approx x) :=
        hB_mul0 p (hsame_symm p (hcl x)) (happrox_valid x)
      have h2 : p.B (n : ℤ) ((t x) ^ n) := by
        simpa using hB_pow p n (htB x)
      exact hB_add p h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Fraction inversion
    rintro ⟨b, hbt, hbAt, hbfAt⟩ hft
    refine ⟨b * f, fun x => htight_mul0 p (hbt x) (hft x), hbfAt, ?_⟩
    convert hbAt using 1
    ext x
    have hne : f x ≠ 0 := htight_ne_zero p (hft x)
    simp [mul_assoc, mul_inv_cancel₀ hne]
  · -- (2) Fraction division
    rintro ⟨b1, hb1t, hb1At, hbfAt⟩ ⟨b2, hb2t, hb2At, hbgAt⟩ hgt
    refine ⟨b1 * (b2 * g), fun x => htight_mul0 p (hb1t x) (htight_mul0 p (hb2t x) (hgt x)),
      S.mulAt hb1At hbgAt, ?_⟩
    have heq : (b1 * (b2 * g)) * (fun x => f x / g x) = (b1 * f) * b2 := by
      ext x
      have hne : g x ≠ 0 := htight_ne_zero p (hgt x)
      change (b1 x * (b2 x * g x)) * (f x / g x) = (b1 x * f x) * b2 x
      field_simp [hne]
    rw [heq]
    exact S.mulAt hbfAt hb2At
  · -- (3) Hardening soft fractions
    exact fun n hn hf => hsoft_harden hn hf
  · -- (4) Common column pack for all powers up to L
    intro n L hfn hf1
    by_cases hn0 : n = 0
    · subst hn0
      have hfv : ∀ x, p.B 0 (f x) := by
        obtain ⟨bs, hbst, _, ⟨a, haAt, hacl⟩⟩ := hf1
        intro x
        have h1 : p.B 0 (bs x * f x) := hsoft_valid ⟨a, haAt, hacl⟩ x
        simp only [Fog.B, hr_zero, map_mul] at h1 ⊢
        have hb1 : p.v (bs x) = 1 := by simpa [Fog.Tight, hr_zero] using hbst x
        rwa [hb1, one_mul] at h1
      refine ⟨1, fun i _ => ⟨fun x => by simp [Fog.Tight, hr_zero],
        hsoft_zero_of_valid (fun _ => hB_one p),
        hsoft_zero_of_valid (fun x => by simpa using hB_pow p i (hfv x))⟩⟩
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      obtain ⟨an, bn, hanAt, hbnAt, hbnt, hcln⟩ := hsoft_harden hn_pos hfn
      obtain ⟨a1, b1, ha1At, hb1At, hb1t, hcl1⟩ := hsoft_harden (by norm_num : 0 < 1) hf1
      have hfv : ∀ x, p.B 0 (f x) := fun x => by
        have h1 : p.B 0 (b1 x * f x) := by
          have hsplit : b1 x * f x = a1 x + (b1 x * f x - a1 x) := by ring
          rw [hsplit]
          exact hB_add p (S.valid ha1At x) (hB_mono p (by norm_num : (0 : ℤ) ≤ 1) (hcl1 x))
        simp only [Fog.B, hr_zero, map_mul] at h1 ⊢
        have hb : p.v (b1 x) = 1 := by simpa [Fog.Tight, hr_zero] using hb1t x
        rwa [hb, one_mul] at h1
      let u : X → ℂ := b1 * bn
      let h : X → ℂ := b1 * an - a1 * bn
      have huAt : S.At (d + e) u := by
        rw [add_comm]; exact S.mulAt hb1At hbnAt
      have hut : ∀ x, p.Tight 0 (u x) := fun x => htight_mul0 p (hb1t x) (hbnt x)
      have hhAt : S.At (d + e) h := by
        have h1 : S.At (d + e) (b1 * an) := by rw [add_comm]; exact S.mulAt hb1At hanAt
        have h2 : S.At (d + e) (a1 * bn) := by rw [add_comm]; exact S.mulAt ha1At hbnAt
        exact hAt_sub h1 h2
      have hhB : ∀ x, p.B 1 (h x) := fun x => by
        change p.B 1 (b1 x * an x - a1 x * bn x)
        have hsplit : b1 x * an x - a1 x * bn x =
            b1 x * (an x - bn x * f x) + bn x * (b1 x * f x - a1 x) := by ring
        rw [hsplit]
        have t1 : p.B 1 (b1 x * (an x - bn x * f x)) := by
          rw [mul_comm]
          exact hB_mul0 p (hB_mono p (by exact_mod_cast hn_pos) (hsame_symm p (hcln x))) (hb1t x).le
        have t2 : p.B 1 (bn x * (b1 x * f x - a1 x)) := by
          rw [mul_comm]
          exact hB_mul0 p (hcl1 x) (hbnt x).le
        exact hB_add p t1 t2
      let b : X → ℂ := b1 ^ L * u ^ n
      have hbAt : S.At (L • e + n • (d + e)) b := S.mulAt (hAt_pow L hb1At) (hAt_pow n huAt)
      have hbt : ∀ x, p.Tight 0 (b x) := fun x =>
        htight_mul0 p (htight_pow0 p L (hb1t x)) (htight_pow0 p n (hut x))
      refine ⟨b, fun i hi => ⟨hbt, ⟨b, hbAt, fun x => by simp [Fog.Same, hB_zero]⟩, ?_⟩⟩
      let M := min i (n - 1)
      let approx : X → ℂ := fun x =>
        ∑ k ∈ Finset.range (M + 1),
          (Nat.choose i k : ℂ) * ((b1 x) ^ (L - i + k) * (a1 x) ^ (i - k) * (u x) ^ (n - k) * (h x) ^ k)
      have happroxAt : S.At (L • e + n • (d + e)) approx := by
        refine hAt_sum (Finset.range (M + 1)) _ (fun k hk => ?_)
        have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hki : k ≤ i := hkM.trans (min_le_left _ _)
        have hkn : k ≤ n := hkM.trans ((min_le_right _ _).trans (Nat.sub_le n 1))
        refine hAt_nat_mul (Nat.choose i k) ?_
        have hterm1 : S.At ((L - i + k) • e + (i - k) • e) (b1 ^ (L - i + k) * a1 ^ (i - k)) :=
          S.mulAt (hAt_pow (L - i + k) hb1At) (hAt_pow (i - k) ha1At)
        have hterm2 : S.At ((n - k) • (d + e) + k • (d + e)) (u ^ (n - k) * h ^ k) :=
          S.mulAt (hAt_pow (n - k) huAt) (hAt_pow k hhAt)
        have hprod := S.mulAt hterm1 hterm2
        have hg1 : (L - i + k) • e + (i - k) • e = L • e := by
          rw [← add_nsmul]; congr 1; omega
        have hg2 : (n - k) • (d + e) + k • (d + e) = n • (d + e) := by
          rw [← add_nsmul]; congr 1; omega
        rw [hg1, hg2] at hprod
        convert hprod using 1
        ext x; simp [mul_assoc]
      refine ⟨approx, happroxAt, fun x => ?_⟩
      change p.B (n : ℤ) (b x * (f x) ^ i - approx x)
      have hb1_ne : b1 x ≠ 0 := htight_ne_zero p (hb1t x)
      have hbn_ne : bn x ≠ 0 := htight_ne_zero p (hbnt x)
      have hu_ne : u x ≠ 0 := htight_ne_zero p (hut x)
      -- Split b * f^i - approx = b * (f^i - (an/bn)^i) + (b * (an/bn)^i - approx)
      have hstep1 : p.B (n : ℤ) (b x * ((f x) ^ i - (an x / bn x) ^ i)) := by
        have hfac : (f x) ^ i - (an x / bn x) ^ i =
            (f x - an x / bn x) * ∑ j ∈ Finset.range i, (f x) ^ j * (an x / bn x) ^ (i - 1 - j) := by
          rw [mul_comm]; exact (geom_sum₂_mul (f x) (an x / bn x) i).symm
        have han_bn_valid : p.B 0 (an x / bn x) := by
          simp only [Fog.B, hr_zero, map_div₀]
          have hb : p.v (bn x) = 1 := by simpa [Fog.Tight, hr_zero] using hbnt x
          rw [hb, div_one]; exact S.valid hanAt x
        have hdiff_cl : p.B (n : ℤ) (f x - an x / bn x) := by
          have : f x - an x / bn x = (bn x)⁻¹ * (bn x * f x - an x) := by field_simp [hbn_ne]
          rw [this, mul_comm]
          exact hB_mul0 p (hcln x) (htight_inv0 p (hbnt x)).le
        have hgeom_v : p.B 0 (∑ j ∈ Finset.range i, (f x) ^ j * (an x / bn x) ^ (i - 1 - j)) :=
          hB_sum p (Finset.range i) _ (fun j _ =>
            hB_mul0 p (by simpa using hB_pow p j (hfv x)) (by simpa using hB_pow p (i - 1 - j) han_bn_valid))
        rw [hfac, mul_comm (b x), mul_assoc]
        exact hB_mul0 p hdiff_cl (hB_mul0 p hgeom_v (hbt x).le)
      have hstep2 : p.B (n : ℤ) (b x * (an x / bn x) ^ i - approx x) := by
        have hdecomp : an x / bn x = a1 x / b1 x + h x / u x := by
          change an x / bn x = a1 x / b1 x + (b1 x * an x - a1 x * bn x) / (b1 x * bn x)
          field_simp [hb1_ne, hbn_ne]; ring
        have htail : b x * (an x / bn x) ^ i - approx x =
            ∑ k ∈ Finset.Ico (M + 1) (i + 1),
              (Nat.choose i k : ℂ) * ((b1 x) ^ (L - i + k) * (a1 x) ^ (i - k) * (u x) ^ n * (h x / u x) ^ k) := by
          have hfull : b x * (an x / bn x) ^ i =
              ∑ k ∈ Finset.range (i + 1),
                (Nat.choose i k : ℂ) * ((b1 x) ^ (L - i + k) * (a1 x) ^ (i - k) * (u x) ^ n * (h x / u x) ^ k) := by
            rw [hdecomp, add_comm, add_pow, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            change b1 x ^ L * u x ^ n * ((h x / u x) ^ k * (a1 x / b1 x) ^ (i - k) * (Nat.choose i k : ℂ)) = _
            have hL_eq : L = (L - i + k) + (i - k) := by omega
            conv_lhs => rw [hL_eq, pow_add]
            rw [div_pow (a1 x) (b1 x)]
            field_simp [hb1_ne]
          have hhead : approx x =
              ∑ k ∈ Finset.range (M + 1),
                (Nat.choose i k : ℂ) * ((b1 x) ^ (L - i + k) * (a1 x) ^ (i - k) * (u x) ^ n * (h x / u x) ^ k) := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hkn : k ≤ n := hkM.trans ((min_le_right _ _).trans (Nat.sub_le n 1))
            have hn_eq : n = (n - k) + k := by omega
            rw [div_pow]
            conv_rhs => rw [hn_eq, pow_add]
            field_simp [hu_ne]; ring
          rw [hfull, hhead]
          have hrange_split : Finset.range (i + 1) = Finset.range (M + 1) ∪ Finset.Ico (M + 1) (i + 1) := by
            ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
            have : M ≤ i := min_le_left _ _; omega
          have hdisj : Disjoint (Finset.range (M + 1)) (Finset.Ico (M + 1) (i + 1)) :=
            Finset.disjoint_left.mpr (fun k h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)
          rw [hrange_split, Finset.sum_union hdisj]
          ring
        rw [htail]
        refine hB_sum p (Finset.Ico (M + 1) (i + 1)) _ (fun k hk => ?_)
        simp only [Finset.mem_Ico] at hk
        have hkn : n ≤ k := by
          have : M = n - 1 := by
            simp only [M]; omega
          omega
        have hhuB : p.B 1 (h x / u x) := by
          rw [div_eq_mul_inv]
          exact hB_mul0 p (hhB x) (htight_inv0 p (hut x)).le
        have hpowB : p.B (n : ℤ) ((h x / u x) ^ k) :=
          hB_mono p (show (n : ℤ) ≤ (k : ℤ) by exact_mod_cast hkn) (by simpa using hB_pow p k hhuB)
        have hrestB : p.B 0 ((Nat.choose i k : ℂ) * ((b1 x) ^ (L - i + k) * (a1 x) ^ (i - k) * (u x) ^ n)) := by
          refine hB_mul0 p (hB_nat p _) ?_
          exact hB_mul0 p (hB_mul0 p (htight_pow0 p _ (hb1t x)).le
            (by simpa using hB_pow p _ (S.valid ha1At x))) (htight_pow0 p _ (hut x)).le
        have heq_t : (Nat.choose i k : ℂ) * ((b1 x) ^ (L - i + k) * (a1 x) ^ (i - k) * (u x) ^ n * (h x / u x) ^ k) =
            (h x / u x) ^ k * ((Nat.choose i k : ℂ) * ((b1 x) ^ (L - i + k) * (a1 x) ^ (i - k) * (u x) ^ n)) := by ring
        rw [heq_t]
        exact hB_mul0 p hpowB hrestB
      have htot : b x * (f x) ^ i - approx x =
          b x * ((f x) ^ i - (an x / bn x) ^ i) + (b x * (an x / bn x) ^ i - approx x) := by ring
      rw [htot]
      exact hB_add p hstep1 hstep2
  · -- (5) Soft inversion
    exact fun n hfn hft hfinv => hsoft_inv n hfn hft hfinv
  · -- (6) Inversion near one
    intro n hgn hg1
    have hgt : ∀ x, p.Tight 0 (g x) := fun x => by
      have hsplit : g x = 1 + (g x - 1) := by ring
      rw [hsplit]
      exact htight_add p 0 1 1 (g x - 1) (by simp [Fog.Tight, hr_zero]) (hg1 x) (by norm_num)
    have hginv1 : S.softAt 1 0 g⁻¹ := by
      refine ⟨1, S.constAt (hB_one p), fun x => ?_⟩
      change p.B 1 ((g x)⁻¹ - 1)
      have hne : g x ≠ 0 := htight_ne_zero p (hgt x)
      have heq : (g x)⁻¹ - 1 = (1 - g x) * (g x)⁻¹ := by field_simp [hne]
      rw [heq]
      exact hB_mul0 p (hsame_symm p (hg1 x)) (htight_inv0 p (hgt x)).le
    simpa using hsoft_inv n hgn hgt hginv1
