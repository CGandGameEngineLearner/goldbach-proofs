import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from the verified GreenTao project,
-- Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms.
namespace TileC.LF
noncomputable section
open GreenTao Finset BigOperators

/-! ### blk7, part C: counting in boxes -/

def blk7_box (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun _ : ι => range L)

theorem blk7_box_card (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) :
    (blk7_box ι L).card = L ^ Fintype.card ι := by
  rw [blk7_box, Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]

theorem blk7_mem_box {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} {y : ι → ℕ} :
    y ∈ blk7_box ι L ↔ ∀ i, y i < L := by
  simp only [blk7_box, Fintype.mem_piFinset, Finset.mem_range]

/-- One-dimensional fibres of the reduction map on `[0, L)`. -/
private theorem blk7_fib1 (D L : ℕ) [NeZero D] (r : ZMod D) :
    L / D ≤ ((range L).filter (fun n : ℕ => (n : ZMod D) = r)).card ∧
      ((range L).filter (fun n : ℕ => (n : ZMod D) = r)).card ≤ L / D + 1 := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hr := ZMod.val_lt r
  have key : ∀ n : ℕ, (n : ZMod D) = r ↔ n % D = r.val := by
    intro n
    constructor
    · intro h
      rw [← h, ZMod.val_natCast]
    · intro h
      rw [← ZMod.natCast_zmod_val r, ZMod.natCast_eq_natCast_iff', h,
        Nat.mod_eq_of_lt hr]
  constructor
  · have h := Finset.card_le_card_of_injOn (s := range (L / D))
      (t := (range L).filter (fun n : ℕ => (n : ZMod D) = r)) (fun u => r.val + D * u) ?_ ?_
    · simpa using h
    · intro u hu
      simp only [Finset.coe_range, Set.mem_Iio] at hu
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · have h1 : D * (u + 1) ≤ D * (L / D) := Nat.mul_le_mul_left D hu
        have h2 : D * (L / D) ≤ L := Nat.mul_div_le L D
        nlinarith
      · rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · intro u _ u' _ h
      simp only at h
      have := Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)
      exact this
  · have h := Finset.card_le_card_of_injOn (t := range (L / D + 1))
      (s := (range L).filter (fun n : ℕ => (n : ZMod D) = r)) (fun n => n / D) ?_ ?_
    · simpa using h
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := D) hn.1.le
      omega
    · intro n hn n' hn' h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn hn'
      simp only at h
      have e1 := Nat.mod_add_div n D
      have e2 := Nat.mod_add_div n' D
      rw [(key n).mp hn.2] at e1
      rw [(key n').mp hn'.2] at e2
      rw [← e1, ← e2, h]

/-- Box sums of functions of the residues, sandwiched by the full sum. -/
private theorem blk7_box_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (D L : ℕ) [NeZero D]
    (F : (ι → ZMod D) → ℝ) (hF : ∀ r, 0 ≤ F r) :
    ((L / D : ℕ) : ℝ) ^ Fintype.card ι * ∑ r, F r ≤
        ∑ y ∈ blk7_box ι L, F (fun i => (y i : ZMod D)) ∧
      ∑ y ∈ blk7_box ι L, F (fun i => (y i : ZMod D)) ≤
        (((L / D : ℕ) : ℝ) + 1) ^ Fintype.card ι * ∑ r, F r := by
  set c : (ι → ℕ) → (ι → ZMod D) := fun y i => (y i : ZMod D) with hc
  have hfib : ∀ r : ι → ZMod D, ((blk7_box ι L).filter (fun y => c y = r)).card =
      ∏ i, ((range L).filter (fun n : ℕ => (n : ZMod D) = r i)).card := by
    intro r
    rw [← Fintype.card_piFinset]
    congr 1
    ext y
    simp only [blk7_box, Finset.mem_filter, Fintype.mem_piFinset, hc, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hsum : ∑ y ∈ blk7_box ι L, F (c y) =
      ∑ r, F r * (((blk7_box ι L).filter (fun y => c y = r)).card : ℝ) := by
    rw [← Finset.sum_fiberwise (blk7_box ι L) c]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlo : ∀ r, ((L / D : ℕ) : ℝ) ^ Fintype.card ι ≤
      (((blk7_box ι L).filter (fun y => c y = r)).card : ℝ) := by
    intro r
    rw [hfib r, Nat.cast_prod, ← Finset.card_univ (α := ι), ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      exact_mod_cast (blk7_fib1 D L (r i)).1
  have hhi : ∀ r, (((blk7_box ι L).filter (fun y => c y = r)).card : ℝ) ≤
      (((L / D : ℕ) : ℝ) + 1) ^ Fintype.card ι := by
    intro r
    rw [hfib r, Nat.cast_prod, ← Finset.card_univ (α := ι), ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      exact_mod_cast (blk7_fib1 D L (r i)).2
  rw [hsum]
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hlo r) (hF r)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm ((((L / D : ℕ) : ℝ) + 1) ^ Fintype.card ι)]
    exact mul_le_mul_of_nonneg_left (hhi r) (hF r)

/-- Chinese remainder theorem for sums of products of local factors. -/
private theorem blk7_crt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (p : ℕ) → (ι → ZMod p) → ℝ) (S : ℕ → ℝ) :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, ∀ [NeZero p], ∑ z : ι → ZMod p, c p z = S p) →
      ∀ (D : ℕ) [NeZero D], D = ∏ p ∈ P, p →
        ∑ r : ι → ZMod D, ∏ p ∈ P, c p (fun i => (((r i).val : ℕ) : ZMod p)) =
          ∏ p ∈ P, S p := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ D _ hD
    simp only [Finset.prod_empty] at hD ⊢
    subst hD
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow,
      one_smul]
  | insert p P hpP ih =>
    intro hP hS D _ hD
    rw [Finset.prod_insert hpP] at hD
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hS' : ∀ q ∈ P, ∀ [NeZero q], ∑ z : ι → ZMod q, c q z = S q :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hSp : ∑ z : ι → ZMod p, c p z = S p := hS p (Finset.mem_insert_self p P)
    set D' := ∏ q ∈ P, q with hD'
    have hD'0 : D' ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP' q hq).ne_zero)
    have : NeZero D' := ⟨hD'0⟩
    have hcop : Nat.Coprime p D' := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hP' q hq)).mpr (fun h => hpP (h ▸ hq))
    subst hD
    have hcrt : ∀ x : ZMod (p * D'),
        ZMod.chineseRemainder hcop x = (((x.val : ℕ) : ZMod p), ((x.val : ℕ) : ZMod D')) := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
      exact Prod.ext (Prod.fst_natCast _) (Prod.snd_natCast _)
    let E : (ι → ZMod (p * D')) ≃ (ι → ZMod p) × (ι → ZMod D') :=
      (Equiv.piCongrRight (fun _ => (ZMod.chineseRemainder hcop).toEquiv)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)
    have hE : ∀ r : ι → ZMod (p * D'), E r =
        ((fun i => (((r i).val : ℕ) : ZMod p)), (fun i => (((r i).val : ℕ) : ZMod D'))) := by
      intro r
      ext i
      · show (ZMod.chineseRemainder hcop (r i)).1 = _
        rw [hcrt]
      · show (ZMod.chineseRemainder hcop (r i)).2 = _
        rw [hcrt]
    rw [Fintype.sum_equiv E _
      (fun w => c p w.1 * ∏ q ∈ P, c q (fun i => (((w.2 i).val : ℕ) : ZMod q)))]
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, hSp, ih hP' hS' D' rfl, Finset.prod_insert hpP]
    · intro r
      rw [hE r, Finset.prod_insert hpP]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      congr 1
      funext i
      rw [ZMod.val_natCast]
      apply (ZMod.natCast_eq_natCast_iff' _ _ q).mpr
      have hqD : q ∣ D' := Finset.dvd_prod_of_mem (fun q : ℕ => q) hq
      exact (Nat.mod_mod_of_dvd _ hqD).symm

/-- `(1 + a)^n ≤ 1 + (2^n - 1) a` on `[0, 1]`. -/
private theorem blk7_pow_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (1 + a) ^ n ≤ 1 + (2 ^ n - 1) * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have ha2 : a * a ≤ a := by nlinarith
    calc (1 + a) ^ (n + 1) = (1 + a) ^ n * (1 + a) := pow_succ _ _
      _ ≤ (1 + (2 ^ n - 1) * a) * (1 + a) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + a + (2 ^ n - 1) * a + (2 ^ n - 1) * (a * a) := by ring
      _ ≤ 1 + a + (2 ^ n - 1) * a + (2 ^ n - 1) * a := by nlinarith
      _ = 1 + (2 ^ (n + 1) - 1) * a := by rw [pow_succ]; ring

/-- Box counts of products of local factors: the main term with relative error `2^t D / L`. -/
theorem blk7_box_crt {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) (hL : 1 ≤ L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (c : (p : ℕ) → (ι → ZMod p) → ℝ)
    (hc : ∀ p z, 0 ≤ c p z ∧ c p z ≤ 1) (S : ℕ → ℝ)
    (hS : ∀ p ∈ P, ∀ [NeZero p], ∑ z : ι → ZMod p, c p z = S p) :
    |(∑ y ∈ blk7_box ι L, ∏ p ∈ P, c p (fun i => (y i : ZMod p))) /
          (L : ℝ) ^ Fintype.card ι -
        ∏ p ∈ P, (S p / (p : ℝ) ^ Fintype.card ι)| ≤
      2 ^ Fintype.card ι * (∏ p ∈ P, (p : ℝ)) / L := by
  set t := Fintype.card ι with ht
  set D := ∏ p ∈ P, p with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q hq).ne_zero)
  have : NeZero D := ⟨hD0⟩
  have hDR : (D : ℝ) = ∏ p ∈ P, (p : ℝ) := by rw [hD, Nat.cast_prod]
  rw [← hDR]
  set x := ∏ p ∈ P, (S p / (p : ℝ) ^ t) with hx
  have hpos : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ t := fun p hp => by
    have := (hP p hp).pos
    positivity
  have hsum_le : ∀ p ∈ P, 0 ≤ S p ∧ S p ≤ (p : ℝ) ^ t := by
    intro p hp
    have : NeZero p := ⟨(hP p hp).ne_zero⟩
    rw [← hS p hp]
    refine ⟨Finset.sum_nonneg (fun z _ => (hc p z).1), ?_⟩
    calc ∑ z : ι → ZMod p, c p z ≤ ∑ _z : ι → ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum (fun z _ => (hc p z).2)
      _ = (p : ℝ) ^ t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
            mul_one]
          push_cast
          rfl
  have hx0 : 0 ≤ x := Finset.prod_nonneg (fun p hp =>
    div_nonneg (hsum_le p hp).1 (hpos p hp).le)
  have hx1 : x ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      exact div_nonneg (hsum_le p hp).1 (hpos p hp).le
    · intro p hp
      rw [div_le_one (hpos p hp)]
      exact (hsum_le p hp).2
  set F : (ι → ZMod D) → ℝ := fun r => ∏ p ∈ P, c p (fun i => (((r i).val : ℕ) : ZMod p))
    with hF
  have hF0 : ∀ r, 0 ≤ F r := fun r => Finset.prod_nonneg (fun p _ => (hc p _).1)
  have hFy : ∀ y : ι → ℕ, F (fun i => (y i : ZMod D)) =
      ∏ p ∈ P, c p (fun i => (y i : ZMod p)) := by
    intro y
    apply Finset.prod_congr rfl
    intro p hp
    congr 1
    funext i
    rw [ZMod.val_natCast]
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mpr
    exact Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem _ hp)
  have hFsum : ∑ r, F r = (D : ℝ) ^ t * x := by
    rw [hF, blk7_crt c S P hP hS D hD, hx, hDR, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    field_simp [(hpos p hp).ne']
  obtain ⟨hlo, hhi⟩ := blk7_box_sum D L F hF0
  set B := ∑ y ∈ blk7_box ι L, ∏ p ∈ P, c p (fun i => (y i : ZMod p)) with hB
  have hB' : ∑ y ∈ blk7_box ι L, F (fun i => (y i : ZMod D)) = B := by
    rw [hB]
    exact Finset.sum_congr rfl (fun y _ => hFy y)
  rw [hB', hFsum] at hlo hhi
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hLt : (0 : ℝ) < (L : ℝ) ^ t := by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun y _ => Finset.prod_nonneg (fun p _ => (hc p _).1))
  have hBL : B ≤ (L : ℝ) ^ t := by
    calc B ≤ ∑ _y ∈ blk7_box ι L, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          exact Finset.prod_le_one₀ (fun p _ => (hc p _).1) (fun p _ => (hc p _).2)
      _ = (L : ℝ) ^ t := by
          rw [Finset.sum_const, blk7_box_card, nsmul_eq_mul, mul_one]
          push_cast
          rfl
  have h2t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  rcases le_or_gt D L with hDL | hDL
  · set q := L / D with hq
    have hq1 : ((q : ℕ) : ℝ) * D ≤ L := by exact_mod_cast Nat.div_mul_le_self L D
    have hq2 : (L : ℝ) < ((q : ℕ) + 1 : ℝ) * D := by
      have := Nat.lt_div_mul_add (a := L) (Nat.pos_of_ne_zero hD0)
      have h' : L < (q + 1) * D := by rw [add_mul, one_mul]; exact this
      exact_mod_cast h'
    have hy : (D : ℝ) / L ≤ 1 := by
      rw [div_le_one hLpos]
      exact_mod_cast hDL
    have hy0 : 0 ≤ (D : ℝ) / L := by positivity
    -- lower bound
    have hlow : x - t * ((D : ℝ) / L) ≤ B / (L : ℝ) ^ t := by
      have e1 : (1 - (D : ℝ) / L) ^ t ≤ ((q : ℝ) * D / L) ^ t := by
        apply pow_le_pow_left₀
        · linarith
        · rw [le_div_iff₀ hLpos]
          have h3 : (1 - (D : ℝ) / L) * L = L - D := by field_simp
          rw [h3]
          linarith [hq2]
      have e2 : 1 - t * ((D : ℝ) / L) ≤ (1 - (D : ℝ) / L) ^ t := by
        have := one_add_mul_le_pow (a := -((D : ℝ) / L)) (by linarith) t
        simp only [mul_neg, ← sub_eq_add_neg] at this
        exact this
      have e3 : ((q : ℝ) * D / L) ^ t * x ≤ B / (L : ℝ) ^ t := by
        rw [le_div_iff₀ hLt, div_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ hLt.ne',
          mul_pow]
        linarith [hlo]
      have e4 : (1 - t * ((D : ℝ) / L)) * x ≤ ((q : ℝ) * D / L) ^ t * x :=
        mul_le_mul_of_nonneg_right (e2.trans e1) hx0
      have e5 : x - t * ((D : ℝ) / L) ≤ (1 - t * ((D : ℝ) / L)) * x := by
        have : 0 ≤ (t : ℝ) * ((D : ℝ) / L) := by positivity
        nlinarith
      linarith
    have hupp : B / (L : ℝ) ^ t ≤ x + (2 ^ t - 1) * ((D : ℝ) / L) := by
      have e1 : (((q : ℝ) + 1) * D / L) ^ t ≤ (1 + (D : ℝ) / L) ^ t := by
        apply pow_le_pow_left₀
        · positivity
        · rw [div_le_iff₀ hLpos, add_mul, one_mul, add_mul, div_mul_cancel₀ _ hLpos.ne']
          nlinarith [hq1]
      have e2 := blk7_pow_le ((D : ℝ) / L) hy0 hy t
      have e3 : B / (L : ℝ) ^ t ≤ (((q : ℝ) + 1) * D / L) ^ t * x := by
        rw [div_le_iff₀ hLt, div_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ hLt.ne',
          mul_pow]
        linarith [hhi]
      have e4 : (((q : ℝ) + 1) * D / L) ^ t * x ≤ (1 + (2 ^ t - 1) * ((D : ℝ) / L)) * x :=
        mul_le_mul_of_nonneg_right (e1.trans e2) hx0
      have e5 : (1 + (2 ^ t - 1) * ((D : ℝ) / L)) * x ≤ x + (2 ^ t - 1) * ((D : ℝ) / L) := by
        have : 0 ≤ (2 ^ t - 1) * ((D : ℝ) / L) := mul_nonneg (by linarith) hy0
        nlinarith
      linarith
    have htle : (t : ℝ) ≤ 2 ^ t := by
      have := Nat.lt_two_pow_self (n := t)
      exact_mod_cast this.le
    rw [abs_le, mul_div_assoc]
    constructor
    · nlinarith
    · nlinarith
  · have h1 : 1 ≤ (D : ℝ) / L := by
      rw [le_div_iff₀ hLpos, one_mul]
      exact_mod_cast hDL.le
    have hBL' : B / (L : ℝ) ^ t ≤ 1 := by rw [div_le_one hLt]; exact hBL
    have hB0' : 0 ≤ B / (L : ℝ) ^ t := div_nonneg hB0 hLt.le
    rw [abs_le, mul_div_assoc]
    constructor <;> nlinarith

/-! ### blk7, part B: collision expansion of the local densities -/

/-- Mobius transform on the Boolean lattice. -/
private def blk7_mob {X : Type*} [DecidableEq X] (g : Finset X → ℝ) (P : Finset X) : ℝ :=
  (-1) ^ P.card * ∑ Q ∈ P.powerset, (-1) ^ Q.card * g Q

private theorem blk7_alt_real {X : Type*} [DecidableEq X] (x : Finset X) :
    ∑ m ∈ x.powerset, ((-1 : ℝ)) ^ m.card = if x = ∅ then 1 else 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := x)
  have h2 : ((∑ m ∈ x.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) =
      ((if x = ∅ then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

private theorem blk7_alt_sum {X : Type*} [DecidableEq X] {Q' P : Finset X} (h : Q' ⊆ P) :
    ∑ Q ∈ P.powerset.filter (fun Q => Q' ⊆ Q), ((-1 : ℝ)) ^ Q.card =
      (-1) ^ Q'.card * (if P \ Q' = ∅ then 1 else 0) := by
  rw [← blk7_alt_real, Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (fun U => U ∪ Q') (fun Q => Q \ Q')
  · intro U hU
    rw [Finset.mem_powerset] at hU
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) h, Finset.subset_union_right⟩
  · intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    rw [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff hQ.1 (le_refl _)
  · intro U hU
    rw [Finset.mem_powerset] at hU
    exact Finset.union_sdiff_cancel_right
      (Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint)
  · intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    exact Finset.sdiff_union_of_subset hQ.2
  · intro U hU
    rw [Finset.mem_powerset] at hU
    have hdisj : Disjoint U Q' := Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint
    rw [(Finset.card_union_eq_card_add_card).mpr hdisj, pow_add, mul_comm]

/-- Mobius inversion on the Boolean lattice. -/
private theorem blk7_mob_inv {X : Type*} [DecidableEq X] (g : Finset X → ℝ) (P : Finset X) :
    ∑ Q ∈ P.powerset, blk7_mob g Q = g P := by
  unfold blk7_mob
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := P.powerset)
    (s' := fun Q' => P.powerset.filter (fun Q => Q' ⊆ Q))]
  · rw [Finset.sum_eq_single P]
    · rw [← Finset.sum_mul, blk7_alt_sum (le_refl P), Finset.sdiff_self]
      simp only [↓reduceIte, mul_one]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    · intro Q' hQ' hne
      rw [Finset.mem_powerset] at hQ'
      rw [← Finset.sum_mul, blk7_alt_sum hQ']
      have : P \ Q' ≠ ∅ := by
        intro h'
        exact hne (Finset.Subset.antisymm hQ' (Finset.sdiff_eq_empty_iff_subset.mp h'))
      simp only [this, ↓reduceIte, mul_zero, zero_mul]
    · intro h'
      exact absurd (Finset.mem_powerset_self P) h'
  · intro Q Q'
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨hQ, hQ'⟩
      exact ⟨⟨hQ, hQ'⟩, hQ'.trans hQ⟩
    · rintro ⟨⟨hQ, hQ'⟩, _⟩
      exact ⟨hQ, hQ'⟩

section Coll
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private def blk7_sel (ε : Bool) (q : ℕ × ℕ) : ℕ := cond ε q.2 q.1

/-- Divisibility pattern of the tuple `f` at `p`. -/
private def blk7_pat (p : ℕ) (f : σ → ℕ × ℕ) : Finset (σ × Bool) :=
  univ.filter (fun x => p ∣ blk7_sel x.2 (f x.1))

/-- The indices whose modulus is divisible by `p`. -/
def blk7_Sp (p : ℕ) (f : σ → ℕ × ℕ) : Finset σ :=
  univ.filter (fun s => p ∣ Nat.lcm (f s).1 (f s).2)

private theorem blk7_Sp_eq_image {p : ℕ} (hp : p.Prime) (f : σ → ℕ × ℕ) :
    blk7_Sp p f = (blk7_pat p f).image Prod.fst := by
  ext s
  simp only [blk7_Sp, blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  rw [Nat.Prime.dvd_lcm hp]
  constructor
  · rintro (h | h)
    · exact ⟨(s, false), h, rfl⟩
    · exact ⟨(s, true), h, rfl⟩
  · rintro ⟨⟨s', ε⟩, h, rfl⟩
    cases ε
    · exact Or.inl h
    · exact Or.inr h

/-- Local weight relative to the independent model. -/
private def blk7_beta (α : ℕ → Finset σ → ℝ) (p : ℕ) (A : Finset σ) : ℝ :=
  α p A * (p : ℝ) ^ A.card

/-- Mobius coefficients of the local weight on divisibility patterns. -/
private def blk7_hc (α : ℕ → Finset σ → ℝ) (p : ℕ) (Q : Finset (σ × Bool)) : ℝ :=
  blk7_mob (fun Q' => blk7_beta α p (Q'.image Prod.fst)) Q

omit [Fintype σ] [DecidableEq σ] in
private theorem blk7_beta_small {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2) {A : Finset σ} (hA : A.card ≤ 2) :
    blk7_beta α p A = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold blk7_beta
  interval_cases h : A.card
  · rw [Finset.card_eq_zero.mp h, hα0]
    simp
  · rw [hα1 A h]
    field_simp
  · rw [hα2 A h]
    field_simp

omit [Fintype σ] [DecidableEq σ] in
private theorem blk7_beta_big {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα3 : ∀ A : Finset σ, 3 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ 2) {A : Finset σ}
    (hA : 3 ≤ A.card) :
    0 ≤ blk7_beta α p A ∧ blk7_beta α p A ≤ (p : ℝ) ^ A.card / p ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨h0, h1⟩ := hα3 A hA
  unfold blk7_beta
  refine ⟨mul_nonneg h0 (by positivity), ?_⟩
  calc α p A * (p : ℝ) ^ A.card ≤ 1 / p ^ 2 * (p : ℝ) ^ A.card :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (p : ℝ) ^ A.card / p ^ 2 := by ring

omit [Fintype σ] in
private theorem blk7_hc_empty (α : ℕ → Finset σ → ℝ) (p : ℕ) (hα0 : α p ∅ = 1) :
    blk7_hc α p ∅ = 1 := by
  simp [blk7_hc, blk7_mob, blk7_beta, hα0]

omit [Fintype σ] in
private theorem blk7_hc_zero {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2) {Q : Finset (σ × Bool)}
    (hQ : Q ≠ ∅) (hQ2 : (Q.image Prod.fst).card ≤ 2) : blk7_hc α p Q = 0 := by
  unfold blk7_hc blk7_mob
  have h1 : ∀ Q' ∈ Q.powerset, ((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst) =
      (-1) ^ Q'.card := by
    intro Q' hQ'
    rw [Finset.mem_powerset] at hQ'
    rw [blk7_beta_small hp hα0 hα1 hα2
      ((Finset.card_le_card (Finset.image_subset_image hQ')).trans hQ2), mul_one]
  rw [Finset.sum_congr rfl h1, blk7_alt_real]
  simp [hQ]

omit [Fintype σ] in
private theorem blk7_hc_abs {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2)
    (hα3 : ∀ A : Finset σ, 3 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ 2)
    {Q : Finset (σ × Bool)} (hQ3 : 3 ≤ (Q.image Prod.fst).card) :
    |blk7_hc α p Q| ≤ 2 ^ Q.card * ((p : ℝ) ^ (Q.image Prod.fst).card / p ^ 2) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set B := (p : ℝ) ^ (Q.image Prod.fst).card / p ^ 2 with hB
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ hp1 (by omega)
  have hbd : ∀ Q' ∈ Q.powerset, |((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst)| ≤
      B := by
    intro Q' hQ'
    rw [Finset.mem_powerset] at hQ'
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsub : (Q'.image Prod.fst).card ≤ (Q.image Prod.fst).card :=
      Finset.card_le_card (Finset.image_subset_image hQ')
    rcases le_or_gt (Q'.image Prod.fst).card 2 with h2 | h3
    · rw [blk7_beta_small hp hα0 hα1 hα2 h2, abs_one]
      exact hB1
    · obtain ⟨b0, b1⟩ := blk7_beta_big hp hα3 (A := Q'.image Prod.fst) h3
      rw [abs_of_nonneg b0]
      refine b1.trans ?_
      rw [hB]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ hp1 hsub
  unfold blk7_hc blk7_mob
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |∑ Q' ∈ Q.powerset, ((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst)|
      ≤ ∑ Q' ∈ Q.powerset, |((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _Q' ∈ Q.powerset, B := Finset.sum_le_sum hbd
    _ = 2 ^ Q.card * B := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast
        ring

/-- The weighted Mobius coefficients have total mass at most `1 + 36^m / p^2`. -/
private theorem blk7_hc_sum {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2)
    (hα3 : ∀ A : Finset σ, 3 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ 2) :
    ∑ Q : Finset (σ × Bool), |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card ≤
      1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hterm : ∀ Q : Finset (σ × Bool), Q ≠ ∅ →
      |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card ≤
        2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 := by
    intro Q hQ
    have hcard : (Q.image Prod.fst).card ≤ Fintype.card σ := Finset.card_le_univ _
    rcases le_or_gt (Q.image Prod.fst).card 2 with h2 | h3
    · rw [blk7_hc_zero hp hα0 hα1 hα2 hQ h2, abs_zero, zero_mul]
      positivity
    · have := blk7_hc_abs hp hα0 hα1 hα2 hα3 (Q := Q) h3
      calc |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card
          ≤ 2 ^ Q.card * ((p : ℝ) ^ (Q.image Prod.fst).card / p ^ 2) *
              (4 / (p : ℝ)) ^ (Q.image Prod.fst).card :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 ^ Q.card * (4 : ℝ) ^ (Q.image Prod.fst).card / (p : ℝ) ^ 2 := by
            rw [div_pow]
            field_simp
        _ ≤ 2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) hcard
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (σ × Bool)))]
  rw [blk7_hc_empty α p hα0, abs_one, Finset.image_empty, Finset.card_empty, pow_zero,
    mul_one]
  gcongr
  calc ∑ Q ∈ univ.erase (∅ : Finset (σ × Bool)),
        |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card
      ≤ ∑ Q ∈ univ.erase (∅ : Finset (σ × Bool)),
          2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun Q hQ => hterm Q (Finset.ne_of_mem_erase hQ))
    _ ≤ ∑ Q : Finset (σ × Bool), 2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 := by
        rw [← Finset.sum_div, ← Finset.sum_mul]
        have h3 : ∑ Q : Finset (σ × Bool), (2 : ℝ) ^ Q.card = 3 ^ Fintype.card (σ × Bool) := by
          have := Finset.sum_pow_mul_eq_add_pow (2 : ℝ) 1 (univ : Finset (σ × Bool))
          simp only [one_pow, mul_one, Finset.powerset_univ] at this
          rw [this, Finset.card_univ]
          norm_num
        rw [h3, Fintype.card_prod, Fintype.card_bool, pow_mul, ← pow_mul,
          mul_comm (Fintype.card σ) 2, pow_mul, ← mul_pow]
        norm_num

/-- Expansion of the local weight along the divisibility pattern. -/
private theorem blk7_beta_expand {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (f : σ → ℕ × ℕ) :
    blk7_beta α p (blk7_Sp p f) =
      ∑ Q : Finset (σ × Bool), blk7_hc α p Q * (if Q ⊆ blk7_pat p f then 1 else 0) := by
  rw [blk7_Sp_eq_image hp f]
  rw [← blk7_mob_inv (fun Q' => blk7_beta α p (Q'.image Prod.fst)) (blk7_pat p f)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext Q
  simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem blk7_sq_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  have hl0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  rw [Nat.squarefree_iff_factorization_le_one hl0, Nat.factorization_lcm ha0 hb0]
  intro p
  rw [Finsupp.sup_apply]
  exact max_le ((Nat.squarefree_iff_factorization_le_one ha0).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb0).mp hb p)

theorem blk7_supp_sq {W R d : ℕ} (hd : d ∈ selbergSupp W R) : Squarefree d := by
  simp only [selbergSupp, Finset.mem_filter] at hd
  exact hd.2.1

/-- `∏_p α_p = (∏_s 1 / lcm) * ∏_p β_p`. -/
private theorem blk7_alpha_prod (V : σ → ℕ) (R : ℕ) (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s : σ, ∀ d ∈ selbergSupp (V s) R, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (α : ℕ → Finset σ → ℝ) (f : σ → ℕ × ℕ)
    (hf : f ∈ Fintype.piFinset (fun s : σ => selbergSupp (V s) R ×ˢ selbergSupp (V s) R)) :
    ∏ p ∈ Pr, α p (blk7_Sp p f) =
      (∏ s, (1 : ℝ) / (Nat.lcm (f s).1 (f s).2 : ℝ)) * ∏ p ∈ Pr, blk7_beta α p (blk7_Sp p f) := by
  have hfs : ∀ s, (f s).1 ∈ selbergSupp (V s) R ∧ (f s).2 ∈ selbergSupp (V s) R := by
    intro s
    have := Fintype.mem_piFinset.mp hf s
    exact Finset.mem_product.mp this
  have hlcm : ∀ s, ∏ p ∈ Pr.filter (fun p => p ∣ Nat.lcm (f s).1 (f s).2), p =
      Nat.lcm (f s).1 (f s).2 := by
    intro s
    have hsq := blk7_sq_lcm (blk7_supp_sq (hfs s).1) (blk7_supp_sq (hfs s).2)
    have : Pr.filter (fun p => p ∣ Nat.lcm (f s).1 (f s).2) =
        (Nat.lcm (f s).1 (f s).2).primeFactors := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpn⟩
        exact ⟨hPr p hp, hpn, hsq.ne_zero⟩
      · rintro ⟨hp, hpn, _⟩
        refine ⟨?_, hpn⟩
        rcases (Nat.Prime.dvd_lcm hp).mp hpn with h | h
        · exact hcov s _ (hfs s).1 p hp h
        · exact hcov s _ (hfs s).2 p hp h
    rw [this, Nat.prod_primeFactors_of_squarefree hsq]
  have h1 : ∀ p ∈ Pr, α p (blk7_Sp p f) =
      blk7_beta α p (blk7_Sp p f) * ((1 : ℝ) / p) ^ (blk7_Sp p f).card := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hPr p hp).ne_zero
    unfold blk7_beta
    rw [mul_assoc, ← mul_pow, mul_one_div_cancel hp0, one_pow, mul_one]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, mul_comm]
  congr 1
  have h2 : ∀ p ∈ Pr, ((1 : ℝ) / p) ^ (blk7_Sp p f).card = ∏ _s ∈ blk7_Sp p f, (1 : ℝ) / p :=
    fun p _ => (Finset.prod_const _).symm
  rw [Finset.prod_congr rfl h2]
  rw [Finset.prod_comm' (t' := (univ : Finset σ))
    (s' := fun s => Pr.filter (fun p => p ∣ Nat.lcm (f s).1 (f s).2))]
  · apply Finset.prod_congr rfl
    intro s _
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, hlcm s]
  · intro p s
    simp only [blk7_Sp, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto

section Fam
variable {Pr : Finset ℕ}

/-- The squarefree modulus attached to a family of patterns. -/
private def blk7_aQ (Fm : ↥Pr → Finset (σ × Bool)) (s : σ) (ε : Bool) : ℕ :=
  ∏ p ∈ univ.filter (fun p : ↥Pr => (s, ε) ∈ Fm p), (p : ℕ)

private theorem blk7_prod_sub_dvd (hPr : ∀ p ∈ Pr, p.Prime) (X : Finset ↥Pr) (n : ℕ) :
    (∏ p ∈ X, (p : ℕ)) ∣ n ↔ ∀ p ∈ X, (p : ℕ) ∣ n := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun q : ↥Pr => (q : ℕ)) hp) h
  · intro h
    have e : ∏ p ∈ X, (p : ℕ) = ∏ q ∈ X.map (Function.Embedding.subtype _), q := by
      rw [Finset.prod_map]
      rfl
    rw [e]
    apply Finset.prod_primes_dvd
    · intro a ha
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp ha
      exact (hPr p p.2).prime
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
      exact h p hp

private theorem blk7_prod_sub_ne (hPr : ∀ p ∈ Pr, p.Prime) (X : Finset ↥Pr) :
    (∏ p ∈ X, (p : ℕ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => (hPr p p.2).ne_zero)

private theorem blk7_prime_dvd_sub (hPr : ∀ p ∈ Pr, p.Prime) (X : Finset ↥Pr) {q : ℕ}
    (hq : q.Prime) : q ∣ ∏ p ∈ X, (p : ℕ) ↔ ∃ p ∈ X, (p : ℕ) = q := by
  rw [Prime.dvd_finsetProd_iff hq.prime]
  constructor
  · rintro ⟨p, hp, hqp⟩
    exact ⟨p, hp, ((Nat.prime_dvd_prime_iff_eq hq (hPr p p.2)).mp hqp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, dvd_refl _⟩

/-- All patterns are realised iff the attached moduli divide. -/
private theorem blk7_pat_iff (hPr : ∀ p ∈ Pr, p.Prime) (Fm : ↥Pr → Finset (σ × Bool))
    (f : σ → ℕ × ℕ) :
    (∀ p : ↥Pr, Fm p ⊆ blk7_pat (p : ℕ) f) ↔
      ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2 := by
  have key : ∀ s ε, blk7_aQ Fm s ε ∣ blk7_sel ε (f s) ↔
      ∀ p : ↥Pr, (s, ε) ∈ Fm p → (p : ℕ) ∣ blk7_sel ε (f s) := by
    intro s ε
    rw [blk7_aQ, blk7_prod_sub_dvd hPr]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h s
    have k0 := (key s false).mpr (fun p hp => by
      have := h p hp
      simp only [blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this)
    have k1 := (key s true).mpr (fun p hp => by
      have := h p hp
      simp only [blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this)
    exact ⟨k0, k1⟩
  · intro h p x hx
    simp only [blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨s, ε⟩ := x
    cases ε
    · exact (key s false).mp (h s).1 p hx
    · exact (key s true).mp (h s).2 p hx

omit [Fintype σ] in
/-- Restricted bilinear sums for the moduli attached to a family. -/
private theorem blk7_T_bound (W R : ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (Fm : ↥Pr → Finset (σ × Bool)) (s : σ) :
    |∑ d ∈ (selbergSupp W R).filter (fun d => blk7_aQ Fm s false ∣ d),
      ∑ d' ∈ (selbergSupp W R).filter (fun d' => blk7_aQ Fm s true ∣ d'),
        selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ)| ≤
      (1 / selbergG W R) * ∏ p : ↥Pr,
        (if (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p then 4 / ((p : ℕ) : ℝ) else 1) := by
  refine (selberg_restricted_le W R _ _).trans (le_of_eq ?_)
  congr 1
  set a := blk7_aQ Fm s false
  set a' := blk7_aQ Fm s true
  have ha0 : a ≠ 0 := blk7_prod_sub_ne hPr _
  have ha'0 : a' ≠ 0 := blk7_prod_sub_ne hPr _
  have hpf : (Nat.lcm a a').primeFactors =
      (univ.filter (fun p : ↥Pr => (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p)).map
        (Function.Embedding.subtype _) := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      rcases (Nat.Prime.dvd_lcm hq).mp hdvd with h | h
      · obtain ⟨p, hp, rfl⟩ := (blk7_prime_dvd_sub hPr _ hq).mp h
        exact ⟨p, Or.inl (Finset.mem_filter.mp hp).2, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := (blk7_prime_dvd_sub hPr _ hq).mp h
        exact ⟨p, Or.inr (Finset.mem_filter.mp hp).2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hPr p p.2, ?_, Nat.lcm_ne_zero ha0 ha'0⟩
      rw [Nat.Prime.dvd_lcm (hPr p p.2)]
      rcases hp with h | h
      · left
        exact (blk7_prime_dvd_sub hPr _ (hPr p p.2)).mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      · right
        exact (blk7_prime_dvd_sub hPr _ (hPr p p.2)).mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  rw [hpf, Finset.prod_map, ← Finset.prod_filter]
  rfl

end Fam

/-- The collision expansion: with Selberg weights the local densities give `the product of reciprocal G factors`
up to a relative error `∏_p (1 + 36^m / p^2) - 1`. -/
theorem blk7_collision (V : σ → ℕ) (R : ℕ) (hR : 1 ≤ R) (Pr : Finset ℕ)
    (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s : σ, ∀ d ∈ selbergSupp (V s) R, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (α : ℕ → Finset σ → ℝ)
    (hα0 : ∀ p ∈ Pr, α p ∅ = 1)
    (hα1 : ∀ p ∈ Pr, ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ p ∈ Pr, ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2)
    (hα3 : ∀ p ∈ Pr, ∀ A : Finset σ, 3 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ 2) :
    |(∏ s, selbergG (V s) R) *
        ∑ f ∈ Fintype.piFinset (fun s : σ => selbergSupp (V s) R ×ˢ selbergSupp (V s) R),
          (∏ s, selbergLam (V s) R (f s).1 * selbergLam (V s) R (f s).2) *
            ∏ p ∈ Pr, α p (blk7_Sp p f) - 1| ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2) - 1 := by
  set G := fun s => selbergG (V s) R with hG
  set supp := fun s => selbergSupp (V s) R with hsupp
  set m := Fintype.card σ with hm
  have hGpos : ∀ s, 0 < G s := fun s => selbergG_pos (V s) R hR
  have hGP : 0 < ∏ s, G s := Finset.prod_pos (fun s _ => hGpos s)
  set T : σ → ℕ → ℕ → ℝ := fun s a a' =>
    ∑ d ∈ (supp s).filter (fun d => a ∣ d), ∑ d' ∈ (supp s).filter (fun d' => a' ∣ d'),
      selbergLam (V s) R d * selbergLam (V s) R d' / (Nat.lcm d d' : ℝ) with hT
  -- the family term
  set τ : (↥Pr → Finset (σ × Bool)) → ℝ := fun Fm =>
    (∏ s, G s) * ((∏ p : ↥Pr, blk7_hc α (p : ℕ) (Fm p)) *
      ∏ s, T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)) with hτ
  -- step 1: expansion of each summand
  have step1 : ∀ f ∈ Fintype.piFinset (fun s : σ => supp s ×ˢ supp s),
      (∏ s, selbergLam (V s) R (f s).1 * selbergLam (V s) R (f s).2) * ∏ p ∈ Pr, α p (blk7_Sp p f) =
        ∑ Fm : ↥Pr → Finset (σ × Bool), (∏ p : ↥Pr, blk7_hc α (p : ℕ) (Fm p)) *
          ∏ s, (selbergLam (V s) R (f s).1 * selbergLam (V s) R (f s).2 /
            (Nat.lcm (f s).1 (f s).2 : ℝ) *
              ((if blk7_aQ Fm s false ∣ (f s).1 then 1 else 0) *
                (if blk7_aQ Fm s true ∣ (f s).2 then 1 else 0))) := by
    intro f hf
    rw [blk7_alpha_prod V R Pr hPr hcov α f hf, ← Finset.prod_coe_sort Pr]
    have e1 : ∏ p : ↥Pr, blk7_beta α (p : ℕ) (blk7_Sp (p : ℕ) f) =
        ∑ Fm : ↥Pr → Finset (σ × Bool), (∏ p : ↥Pr, blk7_hc α (p : ℕ) (Fm p)) *
          (if ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
            then 1 else 0) := by
      rw [Finset.prod_congr rfl (fun (p : ↥Pr) _ => blk7_beta_expand (hPr (p : ℕ) p.2) f),
        Finset.prod_univ_sum, Fintype.piFinset_univ]
      apply Finset.sum_congr rfl
      intro Fm _
      rw [Finset.prod_mul_distrib, Finset.prod_boole]
      congr 1
      have hiff : (∀ p ∈ (univ : Finset ↥Pr), Fm p ⊆ blk7_pat (p : ℕ) f) ↔
          ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2 := by
        rw [← blk7_pat_iff hPr Fm f]
        simp only [Finset.mem_univ, true_imp_iff]
      by_cases hc : ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
    rw [e1, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Fm _
    have e2 : ∏ s, (selbergLam (V s) R (f s).1 * selbergLam (V s) R (f s).2 /
          (Nat.lcm (f s).1 (f s).2 : ℝ) *
            ((if blk7_aQ Fm s false ∣ (f s).1 then 1 else 0) *
              (if blk7_aQ Fm s true ∣ (f s).2 then 1 else 0))) =
        (∏ s, selbergLam (V s) R (f s).1 * selbergLam (V s) R (f s).2) *
          (∏ s, (1 : ℝ) / (Nat.lcm (f s).1 (f s).2 : ℝ)) *
          (if ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
            then 1 else 0) := by
      by_cases hc : ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
      · rw [ite_eq_left hc, mul_one, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro s _
        rw [ite_eq_left (hc s).1, ite_eq_left (hc s).2]
        ring
      · rw [ite_eq_right hc, mul_zero]
        obtain ⟨s, hs⟩ := not_forall.mp hc
        apply Finset.prod_eq_zero (Finset.mem_univ s)
        by_cases h1 : blk7_aQ Fm s false ∣ (f s).1
        · have h2 : ¬ blk7_aQ Fm s true ∣ (f s).2 := fun h2 => hs ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
    rw [e2]
    ring
  -- step 2: exchange and factor the sum over tuples
  have step2 : (∏ s, G s) * ∑ f ∈ Fintype.piFinset (fun s : σ => supp s ×ˢ supp s),
      (∏ s, selbergLam (V s) R (f s).1 * selbergLam (V s) R (f s).2) * ∏ p ∈ Pr, α p (blk7_Sp p f) =
        ∑ Fm : ↥Pr → Finset (σ × Bool), τ Fm := by
    rw [Finset.sum_congr rfl step1, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Fm _
    rw [hτ]
    dsimp only
    rw [← Finset.mul_sum]
    congr 2
    have e3 : ∀ s, T s (blk7_aQ Fm s false) (blk7_aQ Fm s true) =
        ∑ q ∈ supp s ×ˢ supp s, selbergLam (V s) R q.1 * selbergLam (V s) R q.2 /
          (Nat.lcm q.1 q.2 : ℝ) * ((if blk7_aQ Fm s false ∣ q.1 then 1 else 0) *
            (if blk7_aQ Fm s true ∣ q.2 then 1 else 0)) := by
      intro s
      rw [hT]
      dsimp only
      rw [Finset.sum_product]
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h1 : blk7_aQ Fm s false ∣ d
      · simp only [h1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl
        intro d' _
        by_cases h2 : blk7_aQ Fm s true ∣ d' <;> simp [h2]
      · simp [h1]
    rw [Finset.prod_congr rfl (fun s _ => e3 s), Finset.prod_univ_sum]
  -- step 3: the empty family gives exactly 1
  have hT11 : ∀ s, T s 1 1 = 1 / G s := by
    intro s
    rw [hT]
    dsimp only
    simp only [one_dvd, Finset.filter_true_of_mem, implies_true]
    exact selberg_quadform (V s) R hR
  have hempty : τ (fun _ => ∅) = 1 := by
    rw [hτ]
    dsimp only
    have ha : ∀ s ε, blk7_aQ (Pr := Pr) (fun _ => (∅ : Finset (σ × Bool))) s ε = 1 := by
      intro s ε
      simp [blk7_aQ]
    simp only [ha, hT11]
    rw [Finset.prod_congr rfl (fun (p : ↥Pr) _ => blk7_hc_empty α (p : ℕ) (hα0 (p : ℕ) p.2)),
      Finset.prod_const_one, one_mul]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun s _ => mul_one_div_cancel (hGpos s).ne')
  -- step 4: each family term is bounded by the product of the local masses
  set cc : ℕ → Finset (σ × Bool) → ℝ := fun p Q =>
    |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card with hcc
  have hbound : ∀ Fm : ↥Pr → Finset (σ × Bool), |τ Fm| ≤ ∏ p : ↥Pr, cc (p : ℕ) (Fm p) := by
    intro Fm
    rw [hτ]
    dsimp only
    have hTs : ∀ s, |T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)| ≤
        (1 / G s) * ∏ p : ↥Pr,
          (if (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p then 4 / ((p : ℕ) : ℝ) else 1) :=
      fun s => blk7_T_bound (V s) R hPr Fm s
    have hprodT : |∏ s, T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)| ≤
        (∏ s, 1 / G s) * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card := by
      rw [Finset.abs_prod]
      calc ∏ s, |T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)|
          ≤ ∏ s, ((1 / G s) * ∏ p : ↥Pr,
              (if (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p then 4 / ((p : ℕ) : ℝ) else 1)) :=
            Finset.prod_le_prod₀ (fun s _ => abs_nonneg _) (fun s _ => hTs s)
        _ = (∏ s, 1 / G s) * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card := by
            rw [Finset.prod_mul_distrib, Finset.prod_comm]
            congr 1
            apply Finset.prod_congr rfl
            intro p _
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            congr 1
            congr 1
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro (h | h)
              · exact ⟨(s, false), h, rfl⟩
              · exact ⟨(s, true), h, rfl⟩
            · rintro ⟨⟨s', ε⟩, h, rfl⟩
              cases ε
              · exact Or.inl h
              · exact Or.inr h
    rw [abs_mul, abs_mul, abs_of_pos hGP, Finset.abs_prod]
    calc (∏ s, G s) * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
          |∏ s, T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)|)
        ≤ (∏ s, G s) * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
          ((∏ s, 1 / G s) * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card)) := by
          gcongr
      _ = ∏ p : ↥Pr, cc (p : ℕ) (Fm p) := by
          rw [hcc]
          dsimp only
          rw [Finset.prod_mul_distrib]
          have : (∏ s, G s) * (∏ s, 1 / G s) = 1 := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one (fun s _ => mul_one_div_cancel (hGpos s).ne')
          calc (∏ s, G s) * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
                ((∏ s, 1 / G s) * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card))
              = ((∏ s, G s) * (∏ s, 1 / G s)) * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
                  ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card) := by ring
            _ = _ := by rw [this, one_mul]
  -- step 5: sum up
  have hsumc : ∑ Fm : ↥Pr → Finset (σ × Bool), ∏ p : ↥Pr, cc (p : ℕ) (Fm p) =
      ∏ p : ↥Pr, ∑ Q : Finset (σ × Bool), cc (p : ℕ) Q := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hcc0 : ∏ p : ↥Pr, cc (p : ℕ) ∅ = 1 := by
    apply Finset.prod_eq_one
    intro p _
    rw [hcc]
    dsimp only
    rw [blk7_hc_empty α (p : ℕ) (hα0 p p.2), abs_one, Finset.image_empty, Finset.card_empty,
      pow_zero, mul_one]
  have hcc_le : ∏ p : ↥Pr, ∑ Q : Finset (σ × Bool), cc (p : ℕ) Q ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) := by
    rw [← Finset.prod_coe_sort Pr]
    apply Finset.prod_le_prod₀
    · intro p _
      exact Finset.sum_nonneg (fun Q _ => by rw [hcc]; positivity)
    · intro p _
      exact blk7_hc_sum (hPr p p.2) (hα0 p p.2) (hα1 p p.2) (hα2 p p.2) (hα3 p p.2)
  rw [step2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (∅ : Finset (σ × Bool)))),
    hempty, add_sub_cancel_left]
  calc |∑ Fm ∈ univ.erase (fun _ => (∅ : Finset (σ × Bool))), τ Fm|
      ≤ ∑ Fm ∈ univ.erase (fun _ => (∅ : Finset (σ × Bool))), |τ Fm| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Fm ∈ univ.erase (fun _ => (∅ : Finset (σ × Bool))), ∏ p : ↥Pr, cc (p : ℕ) (Fm p) :=
        Finset.sum_le_sum (fun Fm _ => hbound Fm)
    _ = ∑ Fm : ↥Pr → Finset (σ × Bool), ∏ p : ↥Pr, cc (p : ℕ) (Fm p) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (∅ : Finset (σ × Bool)))),
          hcc0, add_sub_cancel_left]
    _ ≤ ∏ p ∈ Pr, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) - 1 := by
        rw [hsumc]
        linarith [hcc_le]

end Coll

end
end TileC.LF
