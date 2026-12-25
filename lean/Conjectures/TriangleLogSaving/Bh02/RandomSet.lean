import Mathlib

noncomputable section
namespace Bh02Proof
open Filter Topology Finset

def bernWeight (q : ℕ → ℝ) (Pset : Finset ℕ) (Q : Pset → Bool) : ℝ :=
  ∏ p : Pset, if Q p then q p.val else 1 - q p.val

lemma bernWeight_nonneg {q : ℕ → ℝ} {Pset : Finset ℕ}
    (hq : ∀ p ∈ Pset, 0 ≤ q p ∧ q p ≤ 1) (Q : Pset → Bool) :
    0 ≤ bernWeight q Pset Q := by
  refine Finset.prod_nonneg fun p _ => ?_
  have := hq p.val p.property
  split_ifs <;> linarith

lemma sum_bernWeight_prod (q : ℕ → ℝ) (Pset : Finset ℕ) (f : ℕ → Bool → ℝ) :
    (∑ Q : Pset → Bool, bernWeight q Pset Q * ∏ p : Pset, f p.val (Q p)) =
      ∏ p : Pset, (q p.val * f p.val true + (1 - q p.val) * f p.val false) := by
  have h1 : ∀ Q : Pset → Bool,
      bernWeight q Pset Q * ∏ p : Pset, f p.val (Q p) =
        ∏ p : Pset, (if Q p then q p.val else 1 - q p.val) * f p.val (Q p) := by
    intro Q; unfold bernWeight; rw [← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (f := fun (p : Pset) (b : Bool) =>
    (if b then q p.val else 1 - q p.val) * f p.val b)]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp

lemma sum_bernWeight_eq_one (q : ℕ → ℝ) (Pset : Finset ℕ) :
    (∑ Q : Pset → Bool, bernWeight q Pset Q) = 1 := by
  have h := sum_bernWeight_prod q Pset (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  refine Finset.prod_eq_one fun p _ => by ring

def xiBool (q : ℝ) (b : Bool) : ℝ := (if b then (1 : ℝ) else 0) - q

lemma abs_xiBool_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    |xiBool q b| ≤ 1 := by
  unfold xiBool
  cases b <;> simp <;> rw [abs_le] <;> constructor <;> linarith

lemma expectation_neg_xiBool_pow_one (q : ℝ) :
    q * (-xiBool q true) ^ 1 + (1 - q) * (-xiBool q false) ^ 1 = 0 := by
  unfold xiBool; simp; ring

lemma abs_expectation_neg_xiBool_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {m : ℕ} (hm : 2 ≤ m) :
    |q * (-xiBool q true) ^ m + (1 - q) * (-xiBool q false) ^ m| ≤ q := by
  have h1 : |(-xiBool q true) ^ m| ≤ (xiBool q true) ^ 2 := by
    rw [abs_pow, abs_neg]
    calc |xiBool q true| ^ m ≤ |xiBool q true| ^ 2 :=
          pow_le_pow_of_le_one (abs_nonneg _) (abs_xiBool_le_one hq0 hq1 true) hm
      _ = (xiBool q true) ^ 2 := sq_abs _
  have h2 : |(-xiBool q false) ^ m| ≤ (xiBool q false) ^ 2 := by
    rw [abs_pow, abs_neg]
    calc |xiBool q false| ^ m ≤ |xiBool q false| ^ 2 :=
          pow_le_pow_of_le_one (abs_nonneg _) (abs_xiBool_le_one hq0 hq1 false) hm
      _ = (xiBool q false) ^ 2 := sq_abs _
  have hvar : q * (xiBool q true) ^ 2 + (1 - q) * (xiBool q false) ^ 2 = q * (1 - q) := by
    unfold xiBool; simp; ring
  calc |q * (-xiBool q true) ^ m + (1 - q) * (-xiBool q false) ^ m|
      ≤ |q * (-xiBool q true) ^ m| + |(1 - q) * (-xiBool q false) ^ m| := abs_add_le _ _
    _ = |q| * |(-xiBool q true) ^ m| + |1 - q| * |(-xiBool q false) ^ m| := by
        rw [abs_mul, abs_mul]
    _ = q * |(-xiBool q true) ^ m| + (1 - q) * |(-xiBool q false) ^ m| := by
        rw [abs_of_nonneg hq0, abs_of_nonneg (sub_nonneg.mpr hq1)]
    _ ≤ q * (xiBool q true) ^ 2 + (1 - q) * (xiBool q false) ^ 2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hq0)
          (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ = q * (1 - q) := hvar
    _ ≤ q := by nlinarith

def gSqfree (q : ℕ → ℝ) (Pset : Finset ℕ) (Q : Pset → Bool) (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, if h : p ∈ Pset then -xiBool (q p) (Q ⟨p, h⟩) else 0

theorem moment_2k_bound (q : ℕ → ℝ) (Pset Rset : Finset ℕ) (a w : ℕ → ℝ) (k : ℕ)
    (hq : ∀ p ∈ Pset, 0 ≤ q p ∧ q p ≤ 1)
    (hR : ∀ r ∈ Rset, Squarefree r ∧ ∀ p ∈ r.primeFactors, p ∈ Pset)
    (hw : ∀ p ∈ Pset, 0 ≤ w p ∧ w p ≤ 1)
    (ha : ∀ r ∈ Rset, |a r| ≤ ∏ p ∈ r.primeFactors, w p) :
    (∑ Q : Pset → Bool, bernWeight q Pset Q *
      (∑ r ∈ Rset, gSqfree q Pset Q r * a r) ^ (2 * k)) ≤
    Real.exp ((2 : ℝ) ^ (2 * k) * ∑ p ∈ Pset, q p * (w p) ^ 2) := by
  classical
  let mult : (Fin (2 * k) → Rset) → Pset → ℕ := fun t p =>
    (Finset.univ.filter fun i : Fin (2 * k) => p.val ∈ (t i).val.primeFactors).card
  let support : (Fin (2 * k) → Rset) → Pset → Finset (Fin (2 * k)) := fun t p =>
    Finset.univ.filter fun i : Fin (2 * k) => p.val ∈ (t i).val.primeFactors
  have hprod_g : ∀ (Q : Pset → Bool) (t : Fin (2 * k) → Rset),
      (∏ i : Fin (2 * k), gSqfree q Pset Q (t i).val) =
        ∏ p : Pset, (-xiBool (q p.val) (Q p)) ^ mult t p := by
    intro Q t
    have hstep : ∀ i : Fin (2 * k),
        gSqfree q Pset Q (t i).val =
          ∏ p : Pset, if p.val ∈ (t i).val.primeFactors then -xiBool (q p.val) (Q p) else 1 := by
      intro i
      unfold gSqfree
      rw [← Finset.prod_filter]
      symm
      refine Finset.prod_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro p1 _ p2 _ heq; exact Subtype.ext heq
      · intro p hp
        exact ⟨⟨p, (hR (t i).val (t i).property).2 p hp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
      · intro p _
        change -xiBool (q p.val) (Q p) =
          dite (p.val ∈ Pset) (fun h => -xiBool (q p.val) (Q ⟨p.val, h⟩)) (fun _ => 0)
        rw [dif_pos p.property]
    simp_rw [hstep]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hprod_w : ∀ t : Fin (2 * k) → Rset,
      |∏ i : Fin (2 * k), a (t i).val| ≤ ∏ p : Pset, (w p.val) ^ mult t p := by
    intro t
    rw [Finset.abs_prod]
    calc (∏ i : Fin (2 * k), |a (t i).val|)
        ≤ ∏ i : Fin (2 * k), ∏ p ∈ (t i).val.primeFactors, w p := by
          gcongr with i
          exact ha (t i).val (t i).property
      _ = ∏ i : Fin (2 * k), ∏ p : Pset,
            if p.val ∈ (t i).val.primeFactors then w p.val else 1 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_filter]
          symm
          refine Finset.prod_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
          · intro p hp; exact (Finset.mem_filter.mp hp).2
          · intro p1 _ p2 _ heq; exact Subtype.ext heq
          · intro p hp
            exact ⟨⟨p, (hR (t i).val (t i).property).2 p hp⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
          · intro _ _; rfl
      _ = ∏ p : Pset, (w p.val) ^ mult t p := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  let factor : Pset → ℕ → ℝ := fun p m =>
    if m = 0 then 1 else if m = 1 then 0 else q p.val * (w p.val) ^ m
  have hfactor_nn : ∀ p m, 0 ≤ factor p m := by
    intro p m
    dsimp only [factor]
    split_ifs
    · norm_num
    · norm_num
    · exact mul_nonneg (hq p.val p.property).1 (pow_nonneg (hw p.val p.property).1 _)
  have hexpand : (∑ Q : Pset → Bool, bernWeight q Pset Q *
        (∑ r ∈ Rset, gSqfree q Pset Q r * a r) ^ (2 * k)) =
      ∑ t : Fin (2 * k) → Rset, (∏ i : Fin (2 * k), a (t i).val) *
        ∏ p : Pset, (q p.val * (-xiBool (q p.val) true) ^ mult t p +
          (1 - q p.val) * (-xiBool (q p.val) false) ^ mult t p) := by
    have hpow : ∀ Q : Pset → Bool,
        (∑ r ∈ Rset, gSqfree q Pset Q r * a r) ^ (2 * k) =
          ∑ t : Fin (2 * k) → Rset,
            (∏ i : Fin (2 * k), a (t i).val) * ∏ i : Fin (2 * k), gSqfree q Pset Q (t i).val := by
      intro Q
      have h1 : (∑ r ∈ Rset, gSqfree q Pset Q r * a r) =
          ∑ r : Rset, gSqfree q Pset Q r.val * a r.val := (Finset.sum_coe_sort Rset _).symm
      rw [h1, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib, mul_comm]
    simp_rw [hpow, hprod_g, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hrew : ∀ Q : Pset → Bool,
        bernWeight q Pset Q * ((∏ i : Fin (2 * k), a (t i).val) *
          ∏ p : Pset, (-xiBool (q p.val) (Q p)) ^ mult t p) =
        (∏ i : Fin (2 * k), a (t i).val) *
          (bernWeight q Pset Q * ∏ p : Pset, (-xiBool (q p.val) (Q p)) ^ mult t p) := fun _ => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    have hs := sum_bernWeight_prod q Pset (fun p b =>
      if h : p ∈ Pset then (-xiBool (q p) b) ^ mult t ⟨p, h⟩ else 1)
    convert hs using 1
    · refine Finset.sum_congr rfl fun Q _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      change (-xiBool (q p.val) (Q p)) ^ mult t p =
        dite (p.val ∈ Pset) (fun h => (-xiBool (q p.val) (Q p)) ^ mult t ⟨p.val, h⟩) (fun _ => 1)
      rw [dif_pos p.property]
    · refine Finset.prod_congr rfl fun p _ => ?_
      simp [p.property]
  rw [hexpand]
  have hterm : ∀ t : Fin (2 * k) → Rset,
      (∏ i : Fin (2 * k), a (t i).val) *
        ∏ p : Pset, (q p.val * (-xiBool (q p.val) true) ^ mult t p +
          (1 - q p.val) * (-xiBool (q p.val) false) ^ mult t p) ≤
      ∏ p : Pset, factor p (support t p).card := by
    intro t
    refine (le_abs_self _).trans ?_
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    calc (∏ i : Fin (2 * k), |a (t i).val|) *
          ∏ p : Pset, |q p.val * (-xiBool (q p.val) true) ^ mult t p +
            (1 - q p.val) * (-xiBool (q p.val) false) ^ mult t p|
        ≤ (∏ p : Pset, (w p.val) ^ mult t p) *
          ∏ p : Pset, (if mult t p = 0 then 1 else if mult t p = 1 then 0 else q p.val) := by
          refine mul_le_mul (by rw [← Finset.abs_prod]; exact hprod_w t)
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => ?_)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            (Finset.prod_nonneg fun p _ => pow_nonneg (hw p.val p.property).1 _)
          by_cases hm0 : mult t p = 0
          · simp only [hm0, ↓reduceIte, pow_zero, mul_one]
            rw [show q p.val + (1 - q p.val) = 1 by ring, abs_one]
          · by_cases hm1 : mult t p = 1
            · simp only [hm1, one_ne_zero, ↓reduceIte]
              rw [expectation_neg_xiBool_pow_one, abs_zero]
            · simp only [hm0, hm1, ↓reduceIte]
              exact abs_expectation_neg_xiBool_pow_le (hq p.val p.property).1
                (hq p.val p.property).2 (by omega)
      _ = ∏ p : Pset, factor p (support t p).card := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => ?_
          change (w p.val) ^ mult t p *
            (if mult t p = 0 then 1 else if mult t p = 1 then 0 else q p.val) =
            factor p (mult t p)
          dsimp only [factor]
          split_ifs with h0 h1
          · rw [h0, pow_zero, mul_one]
          · ring
          · ring
  have hsupp_inj : Function.Injective support := by
    intro t1 t2 heq
    funext i
    apply Subtype.ext
    have hpf : (t1 i).val.primeFactors = (t2 i).val.primeFactors := by
      ext p
      constructor
      · intro hp
        have hpP : p ∈ Pset := (hR (t1 i).val (t1 i).property).2 p hp
        have hmem : i ∈ support t1 ⟨p, hpP⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        rw [heq] at hmem
        exact (Finset.mem_filter.mp hmem).2
      · intro hp
        have hpP : p ∈ Pset := (hR (t2 i).val (t2 i).property).2 p hp
        have hmem : i ∈ support t2 ⟨p, hpP⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2
    have hsq1 := (hR (t1 i).val (t1 i).property).1
    have hsq2 := (hR (t2 i).val (t2 i).property).1
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, hpf]
  calc (∑ t : Fin (2 * k) → Rset, (∏ i : Fin (2 * k), a (t i).val) *
        ∏ p : Pset, (q p.val * (-xiBool (q p.val) true) ^ mult t p +
          (1 - q p.val) * (-xiBool (q p.val) false) ^ mult t p))
      ≤ ∑ t : Fin (2 * k) → Rset, ∏ p : Pset, factor p (support t p).card :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = ∑ S ∈ Finset.univ.image support, ∏ p : Pset, factor p (S p).card :=
        (Finset.sum_image (f := fun S : Pset → Finset (Fin (2 * k)) =>
          ∏ p : Pset, factor p (S p).card) (fun t1 _ t2 _ h => hsupp_inj h)).symm
    _ ≤ ∑ S : Pset → Finset (Fin (2 * k)), ∏ p : Pset, factor p (S p).card :=
        Finset.sum_le_univ_sum_of_nonneg fun S => Finset.prod_nonneg fun p _ => hfactor_nn p _
    _ = ∏ p : Pset, ∑ T : Finset (Fin (2 * k)), factor p T.card :=
        (Fintype.prod_sum (f := fun (p : Pset) (T : Finset (Fin (2 * k))) => factor p T.card)).symm
    _ ≤ ∏ p : Pset, Real.exp ((2 : ℝ) ^ (2 * k) * (q p.val * (w p.val) ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun T _ => hfactor_nn p _) fun p _ => ?_
        have hsplit : (∑ T : Finset (Fin (2 * k)), factor p T.card) =
            1 + ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * k)) => 2 ≤ T.card),
              q p.val * (w p.val) ^ T.card := by
          have h0 : factor p (∅ : Finset (Fin (2 * k))).card = 1 := by simp [factor]
          rw [← Finset.add_sum_erase Finset.univ (fun T : Finset (Fin (2 * k)) => factor p T.card)
            (Finset.mem_univ ∅), h0]
          congr 1
          have heq : (∑ T ∈ Finset.univ.erase (∅ : Finset (Fin (2 * k))), factor p T.card) =
              ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * k)) => 2 ≤ T.card),
                factor p T.card := by
            symm
            refine Finset.sum_subset (fun T hT => by
              rw [Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              intro h; rw [h] at hT
              have := (Finset.mem_filter.mp hT).2; simp at this) ?_
            intro T hT hnot
            rw [Finset.mem_erase] at hT
            have hne0 : T.card ≠ 0 := fun h => hT.1 (Finset.card_eq_zero.mp h)
            have hlt2 : T.card < 2 := by
              by_contra hge
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
            have h1 : T.card = 1 := by omega
            simp [factor, h1]
          rw [heq]
          refine Finset.sum_congr rfl fun T hT => ?_
          have h2 : 2 ≤ T.card := (Finset.mem_filter.mp hT).2
          have h0' : T.card ≠ 0 := by omega
          have h1' : T.card ≠ 1 := by omega
          simp [factor, h0', h1']
        rw [hsplit]
        have hsum_le : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * k)) => 2 ≤ T.card),
              q p.val * (w p.val) ^ T.card) ≤ (2 : ℝ) ^ (2 * k) * (q p.val * (w p.val) ^ 2) := by
          calc (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * k)) => 2 ≤ T.card),
                q p.val * (w p.val) ^ T.card)
              ≤ ∑ _T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * k)) => 2 ≤ T.card),
                  q p.val * (w p.val) ^ 2 := by
                refine Finset.sum_le_sum fun T hT => ?_
                have h2 : 2 ≤ T.card := (Finset.mem_filter.mp hT).2
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (hw p.val p.property).1 (hw p.val p.property).2 h2)
                  (hq p.val p.property).1
            _ = ((Finset.univ.filter (fun T : Finset (Fin (2 * k)) => 2 ≤ T.card)).card : ℝ) *
                  (q p.val * (w p.val) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Fintype.card (Finset (Fin (2 * k))) : ℝ) * (q p.val * (w p.val) ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (mul_nonneg (hq p.val p.property).1 (sq_nonneg _))
                exact_mod_cast Finset.card_le_univ _
            _ = (2 : ℝ) ^ (2 * k) * (q p.val * (w p.val) ^ 2) := by
                simp [Fintype.card_finset, Fintype.card_fin]
        linarith [Real.add_one_le_exp ((2 : ℝ) ^ (2 * k) * (q p.val * (w p.val) ^ 2))]
    _ = Real.exp ((2 : ℝ) ^ (2 * k) * ∑ p ∈ Pset, q p * (w p) ^ 2) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        congr 2
        exact Finset.sum_coe_sort Pset (fun p => q p * (w p) ^ 2)

end Bh02Proof
