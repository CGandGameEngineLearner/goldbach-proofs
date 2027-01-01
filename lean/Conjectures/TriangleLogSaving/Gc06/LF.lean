import Conjectures.TriangleLogSaving.Gc06.Ridge
import Conjectures.TriangleLogSaving.Gc06.LFWeights
import Conjectures.TriangleLogSaving.Gc06.Mist

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from the verified GreenTao project,
-- Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms.
namespace TileC.LF
noncomputable section
open GreenTao Finset BigOperators

/-! ### blk7, part A: the forms in one variable `X : Bool × Fin k → ZMod q`, fibre counts -/

/-- The form attached to `s = (j, ω)`; coordinate `i` is read at `(ω i, i)`. -/
private def blk7_lf (k : ℕ) (D : Ridge k) (q : ℕ) (s : Fin k × (Fin k → Bool)) (X : Bool × Fin k → ZMod q) :
    ZMod q :=
  ∑ i : Fin k, (D.c s.1 i : ZMod q) * X (s.2 i, i)

private def blk7_lfHom (k : ℕ) (D : Ridge k) (q : ℕ) (s : Fin k × (Fin k → Bool)) :
    (Bool × Fin k → ZMod q) →+ ZMod q where
  toFun := blk7_lf k D q s
  map_zero' := by simp [blk7_lf]
  map_add' X Y := by simp only [blk7_lf, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem blk7_lf_add (k : ℕ) (D : Ridge k) (q : ℕ) (s : Fin k × (Fin k → Bool))
    (X Y : Bool × Fin k → ZMod q) :
    blk7_lf k D q s (X + Y) = blk7_lf k D q s X + blk7_lf k D q s Y :=
  (blk7_lfHom k D q s).map_add X Y

private theorem blk7_lf_single (k : ℕ) (D : Ridge k) (q : ℕ) (s : Fin k × (Fin k → Bool)) (β : Bool) (i : Fin k)
    (c : ZMod q) :
    blk7_lf k D q s (Pi.single (β, i) c) =
      if s.2 i = β then (D.c s.1 i : ZMod q) * c else 0 := by
  unfold blk7_lf
  rw [Finset.sum_eq_single i]
  · by_cases h : s.2 i = β
    · simp only [h, ↓reduceIte, Pi.single_eq_same]
    · simp only [h, ↓reduceIte]
      rw [Pi.single_eq_of_ne (fun h' => h (Prod.mk.inj h').1), mul_zero]
  · intro i' _ hi'
    rw [Pi.single_eq_of_ne (fun h' => hi' (Prod.mk.inj h').2), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

private theorem blk7_exists_other {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : ∃ i : Fin k, i ≠ j := by
  by_cases h : (j : ℕ) = 0
  · refine ⟨⟨1, by omega⟩, fun h' => ?_⟩
    have := congrArg Fin.val h'
    simp only at this
    omega
  · refine ⟨⟨0, by omega⟩, fun h' => ?_⟩
    have := congrArg Fin.val h'
    simp only at this
    omega

/-- Every fibre of a surjective additive map of finite groups has the same size. -/
private theorem blk7_fiber_card {V U : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup U]
    [Fintype U] [DecidableEq U] (φ : V →+ U) (hφ : Function.Surjective φ) (u : U) :
    (univ.filter (fun v => φ v = u)).card * Fintype.card U = Fintype.card V := by
  have h1 : ∀ u' : U, (univ.filter (fun v => φ v = u')).card =
      (univ.filter (fun v => φ v = u)).card :=
    fun u' => AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ u') (hφ u)
  have h2 := Finset.card_eq_sum_card_fiberwise (f := φ) (s := (univ : Finset V))
    (t := (univ : Finset U)) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ] at h2
  rw [h2, Finset.sum_congr rfl (fun u' _ => h1 u'), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

private theorem blk7_lf_surj {k q : ℕ} (D : Ridge k) (hq : q.Prime) (hkq : k < q) (hk : 2 ≤ k)
    (s : Fin k × (Fin k → Bool)) : Function.Surjective (blk7_lfHom k D q s) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨i, hi⟩ := blk7_exists_other hk s.1
  intro u
  refine ⟨Pi.single (s.2 i, i) (u / (D.c s.1 i : ZMod q)), ?_⟩
  show blk7_lf k D q s _ = u
  rw [blk7_lf_single]
  simp only [↓reduceIte]
  exact mul_div_cancel₀ u (coeff D hkq _ _ hi)

/-- Two distinct normalised forms are separated by a coordinate. -/
private theorem blk7_sep {k : ℕ} {s s' : Fin k × (Fin k → Bool)} (hs : s.2 s.1 = false)
    (hs' : s'.2 s'.1 = false) (hne : s ≠ s') :
    ∃ i : Fin k, i ≠ s.1 ∧ (s'.2 i ≠ s.2 i ∨ i = s'.1) := by
  by_cases hj : s.1 = s'.1
  · have hω : s.2 ≠ s'.2 := fun h => hne (Prod.ext hj h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hω
    refine ⟨i, fun h => hi (by rw [h, hs, hj, hs']), Or.inl (Ne.symm hi)⟩
  · exact ⟨s'.1, Ne.symm hj, Or.inr rfl⟩

private def blk7_pairHom (k : ℕ) (D : Ridge k) (q : ℕ) (s s' : Fin k × (Fin k → Bool)) :
    (Bool × Fin k → ZMod q) →+ ZMod q × ZMod q :=
  AddMonoidHom.prod (blk7_lfHom k D q s) (blk7_lfHom k D q s')

/-- Testing `s'` on the vector that separates it from `s`. -/
private theorem blk7_sep_zero {k q : ℕ} (D : Ridge k) {s s' : Fin k × (Fin k → Bool)} {i : Fin k}
    (hi : s'.2 i ≠ s.2 i ∨ i = s'.1) (c : ZMod q) :
    blk7_lf k D q s' (Pi.single (s.2 i, i) c) = 0 := by
  rw [blk7_lf_single]
  rcases hi with h | h
  · simp only [h, ↓reduceIte]
  · split_ifs
    · simp [h, D.diag]
    · rfl

private theorem blk7_pair_surj {k q : ℕ} (D : Ridge k) (hq : q.Prime) (hkq : k < q)
    {s s' : Fin k × (Fin k → Bool)} (hs : s.2 s.1 = false) (hs' : s'.2 s'.1 = false)
    (hne : s ≠ s') : Function.Surjective (blk7_pairHom k D q s s') := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨i, hi, hi'⟩ := blk7_sep hs hs' hne
  obtain ⟨i2, hi2, hi2'⟩ := blk7_sep hs' hs (Ne.symm hne)
  rintro ⟨u, u'⟩
  refine ⟨Pi.single (s.2 i, i) (u / (D.c s.1 i : ZMod q)) +
    Pi.single (s'.2 i2, i2) (u' / (D.c s'.1 i2 : ZMod q)), ?_⟩
  show (blk7_lf k D q s _, blk7_lf k D q s' _) = (u, u')
  rw [blk7_lf_add, blk7_lf_add, blk7_sep_zero D hi', blk7_sep_zero D hi2', blk7_lf_single,
    blk7_lf_single]
  simp only [↓reduceIte, add_zero, zero_add]
  rw [mul_div_cancel₀ u (coeff D hkq _ _ hi), mul_div_cancel₀ u' (coeff D hkq _ _ hi2)]

/-- The integer version of the form, on natural coordinates. -/
private def blk7_lfZ (k : ℕ) (D : Ridge k) (s : Fin k × (Fin k → Bool)) (Y : Bool × Fin k → ℕ) : ℤ :=
  ∑ i : Fin k, D.c s.1 i * (Y (s.2 i, i) : ℤ)

private theorem blk7_lfZ_cast (k : ℕ) (D : Ridge k) (q : ℕ) (s : Fin k × (Fin k → Bool)) (Y : Bool × Fin k → ℕ) :
    ((blk7_lfZ k D s Y : ℤ) : ZMod q) = blk7_lf k D q s (fun x => (Y x : ZMod q)) := by
  unfold blk7_lfZ blk7_lf
  push_cast
  rfl

private theorem blk7_lfZ_abs_le (k : ℕ) (D : Ridge k) (L : ℕ) (s : Fin k × (Fin k → Bool)) (Y : Bool × Fin k → ℕ)
    (hY : ∀ x, Y x < L) : |blk7_lfZ k D s Y| ≤ ((k * k * L : ℕ) : ℤ) := by
  unfold blk7_lfZ
  calc |∑ i : Fin k, D.c s.1 i * (Y (s.2 i, i) : ℤ)|
      ≤ ∑ i : Fin k, |D.c s.1 i * (Y (s.2 i, i) : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ((k * L : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        have h1 : |D.c s.1 i| ≤ (k : ℤ) := by
          have := D.cap s.1 i
          rw [abs_le]
          constructor <;> omega
        have h2 : |((Y (s.2 i, i) : ℕ) : ℤ)| ≤ (L : ℤ) := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (hY _).le
        calc |D.c s.1 i| * |((Y (s.2 i, i) : ℕ) : ℤ)|
            ≤ (k : ℤ) * (L : ℤ) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = ((k * L : ℕ) : ℤ) := by push_cast; ring
    _ = ((k * k * L : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### blk7, part D: local densities, good and bad translates, assembly -/

private theorem blk7_card_X (k q : ℕ) [NeZero q] :
    Fintype.card (Bool × Fin k → ZMod q) = q ^ (2 * k) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

private theorem blk7_card_idx (k : ℕ) : Fintype.card (Bool × Fin k) = 2 * k := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

private theorem blk7_lin_iff {F : Type*} [Field F] (W b v x : F) (hW : W ≠ 0) :
    W * (v + x) + b = 0 ↔ x = -b / W - v := by
  constructor
  · intro h
    rw [eq_sub_iff_add_eq, eq_div_iff hW]
    linear_combination h
  · intro h
    rw [h, show W * (v + (-b / W - v)) = W * (-b) / W by ring, mul_div_cancel_left₀ _ hW]
    ring

/-- Number of solutions of the local system at `p` (zero for `p = 0`). -/
private def blk7_cnt (k : ℕ) (D : Ridge k) (W : ℕ) (b : Fin k → ℕ) (S : Finset (Fin k × (Fin k → Bool))) (v : ↥S → ℕ) (p : ℕ)
    (A : Finset ↥S) : ℝ :=
  if h : p = 0 then 0 else
    letI : NeZero p := ⟨h⟩
    ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ A,
      (W : ZMod p) * ((v s : ZMod p) + blk7_lf k D p s.1 z) + b s.1.1 = 0)).card : ℝ)

/-- Local density at `p`. -/
private def blk7_al (k : ℕ) (D : Ridge k) (W : ℕ) (b : Fin k → ℕ) (S : Finset (Fin k × (Fin k → Bool))) (v : ↥S → ℕ) (p : ℕ)
    (A : Finset ↥S) : ℝ :=
  blk7_cnt k D W b S v p A / (p : ℝ) ^ (2 * k)

private theorem blk7_cnt_eq (k : ℕ) (D : Ridge k) (W : ℕ) (b : Fin k → ℕ) (S : Finset (Fin k × (Fin k → Bool))) (v : ↥S → ℕ)
    (p : ℕ) [NeZero p] (A : Finset ↥S) :
    blk7_cnt k D W b S v p A = ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ A,
      (W : ZMod p) * ((v s : ZMod p) + blk7_lf k D p s.1 z) + b s.1.1 = 0)).card : ℝ) := by
  unfold blk7_cnt
  simp only [NeZero.ne p, ↓reduceDIte]

/-- The local densities: `1`, `1/p`, `1/p^2`, and at most `1/p^2` beyond. -/
private theorem blk7_al_vals (k : ℕ) (D : Ridge k) (W : ℕ) (b : Fin k → ℕ) (hk : 2 ≤ k) (S : Finset (Fin k × (Fin k → Bool)))
    (hS : ∀ s ∈ S, s.2 s.1 = false) (v : ↥S → ℕ) (p : ℕ) (hp : p.Prime) (hkp : k < p)
    (hpW : ¬ p ∣ W) :
    blk7_al k D W b S v p ∅ = 1 ∧
    (∀ A : Finset ↥S, A.card = 1 → blk7_al k D W b S v p A = 1 / p) ∧
    (∀ A : Finset ↥S, A.card = 2 → blk7_al k D W b S v p A = 1 / p ^ 2) ∧
    (∀ A : Finset ↥S, 3 ≤ A.card →
      0 ≤ blk7_al k D W b S v p A ∧ blk7_al k D W b S v p A ≤ 1 / p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpt : ((p : ℝ)) ^ (2 * k) ≠ 0 := pow_ne_zero _ hp0
  have hW : (W : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpW
  set e : ↥S → ZMod p := fun s => -(b s.1.1 : ZMod p) / W - v s with he
  have hcond : ∀ (s : ↥S) (z : Bool × Fin k → ZMod p),
      ((W : ZMod p) * ((v s : ZMod p) + blk7_lf k D p s.1 z) + b s.1.1 = 0) ↔
        blk7_lf k D p s.1 z = e s := fun s z => blk7_lin_iff _ _ _ _ hW
  have h1 : ∀ s : ↥S, ((univ.filter (fun z : Bool × Fin k → ZMod p =>
      blk7_lf k D p s.1 z = e s)).card : ℝ) * p = (p : ℝ) ^ (2 * k) := by
    intro s
    have := blk7_fiber_card (blk7_lfHom k D p s.1) (blk7_lf_surj D hp hkp hk s.1) (e s)
    rw [ZMod.card, blk7_card_X] at this
    exact_mod_cast this
  have h2 : ∀ s s' : ↥S, s ≠ s' → ((univ.filter (fun z : Bool × Fin k → ZMod p =>
      blk7_lf k D p s.1 z = e s ∧ blk7_lf k D p s'.1 z = e s')).card : ℝ) * p ^ 2 =
        (p : ℝ) ^ (2 * k) := by
    intro s s' hne
    have hne' : s.1 ≠ s'.1 := fun h => hne (Subtype.ext h)
    have := blk7_fiber_card (blk7_pairHom k D p s.1 s'.1)
      (blk7_pair_surj D hp hkp (hS _ s.2) (hS _ s'.2) hne') (e s, e s')
    rw [Fintype.card_prod, ZMod.card, blk7_card_X] at this
    have hf : (univ.filter (fun z : Bool × Fin k → ZMod p =>
        blk7_lf k D p s.1 z = e s ∧ blk7_lf k D p s'.1 z = e s')) =
        univ.filter (fun z => blk7_pairHom k D p s.1 s'.1 z = (e s, e s')) := by
      apply Finset.filter_congr
      intro z _
      rw [Prod.ext_iff]
      rfl
    rw [hf]
    have : ((univ.filter (fun z => blk7_pairHom k D p s.1 s'.1 z = (e s, e s'))).card : ℝ) *
        ((p : ℝ) * p) = (p : ℝ) ^ (2 * k) := by exact_mod_cast this
    rw [sq]
    exact this
  have hcnt : ∀ A : Finset ↥S, blk7_cnt k D W b S v p A =
      ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ A,
        blk7_lf k D p s.1 z = e s)).card : ℝ) := by
    intro A
    rw [blk7_cnt_eq]
    congr 2
    apply Finset.filter_congr
    intro z _
    exact forall₂_congr (fun s _ => hcond s z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold blk7_al
    rw [hcnt]
    have : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ (∅ : Finset ↥S),
        blk7_lf k D p s.1 z = e s)) = univ := by
      apply Finset.filter_true_of_mem
      intro z _ s hs
      exact absurd hs (Finset.notMem_empty s)
    rw [this, Finset.card_univ, blk7_card_X]
    push_cast
    exact div_self hpt
  · intro A hA
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hA
    unfold blk7_al
    rw [hcnt]
    have : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s' ∈ ({s} : Finset ↥S),
        blk7_lf k D p s'.1 z = e s')) = univ.filter (fun z => blk7_lf k D p s.1 z = e s) := by
      apply Finset.filter_congr
      intro z _
      simp only [Finset.mem_singleton, forall_eq]
    rw [this, div_eq_iff hpt, ← h1 s]
    field_simp
  · intro A hA
    obtain ⟨s, s', hne, rfl⟩ := Finset.card_eq_two.mp hA
    unfold blk7_al
    rw [hcnt]
    have : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ ({s, s'} : Finset ↥S),
        blk7_lf k D p s''.1 z = e s'')) =
        univ.filter (fun z => blk7_lf k D p s.1 z = e s ∧ blk7_lf k D p s'.1 z = e s') := by
      apply Finset.filter_congr
      intro z _
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rw [this, div_eq_iff hpt, ← h2 s s' hne]
    field_simp
  · intro A hA
    obtain ⟨s, hs, s', hs', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    unfold blk7_al
    rw [hcnt]
    refine ⟨by positivity, ?_⟩
    have hsub : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ A,
        blk7_lf k D p s''.1 z = e s'')) ⊆
        univ.filter (fun z => blk7_lf k D p s.1 z = e s ∧ blk7_lf k D p s'.1 z = e s') := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz s hs, hz s' hs'⟩
    have hle := Finset.card_le_card hsub
    have hle' : ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ A,
        blk7_lf k D p s''.1 z = e s'')).card : ℝ) ≤
        ((univ.filter (fun z => blk7_lf k D p s.1 z = e s ∧ blk7_lf k D p s'.1 z = e s')).card : ℝ) := by
      exact_mod_cast hle
    rw [div_le_iff₀ (by positivity)]
    have := h2 s s' hne
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    calc ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ A,
          blk7_lf k D p s''.1 z = e s'')).card : ℝ)
        ≤ ((univ.filter (fun z => blk7_lf k D p s.1 z = e s ∧
            blk7_lf k D p s'.1 z = e s')).card : ℝ) := hle'
      _ = (p : ℝ) ^ (2 * k) / p ^ 2 := by rw [eq_div_iff hp2.ne']; exact this
      _ = 1 / (p : ℝ) ^ 2 * (p : ℝ) ^ (2 * k) := by ring

/-- Squarefree numbers divide whatever all their prime factors divide. -/
private theorem blk7_sqf_dvd {d M : ℕ} (hd : Squarefree d)
    (h : ∀ q, q.Prime → q ∣ d → q ∣ M) : d ∣ M := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply Finset.prod_primes_dvd
  · intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).prime
  · intro q hq
    exact h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

/-- Expansion of a product of Selberg majorants over divisor tuples. -/
private theorem blk7_nu_expand {σ : Type*} [Fintype σ] [DecidableEq σ] (W : ℕ) (V : σ → ℕ) (R : ℕ) (b : σ → ℕ)
    (n : σ → ℕ) :
    ∏ s, mixVal W (V s) R (b s) (n s) =
      (∏ s, selbergG (V s) R) *
        ∑ f ∈ Fintype.piFinset (fun s : σ => selbergSupp (V s) R ×ˢ selbergSupp (V s) R),
          (∏ s, selbergLam (V s) R (f s).1 * selbergLam (V s) R (f s).2) *
            (if ∀ s, (f s).1 ∣ W * n s + b s ∧ (f s).2 ∣ W * n s + b s then 1 else 0) := by
  have hsq : ∀ W M : ℕ, selbergSum W R M ^ 2 =
      ∑ q ∈ selbergSupp W R ×ˢ selbergSupp W R,
        selbergLam W R q.1 * selbergLam W R q.2 * (if q.1 ∣ M ∧ q.2 ∣ M then 1 else 0) := by
    intro W M
    rw [selbergSum, sq, Finset.sum_mul_sum, Finset.sum_product, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h1 : d ∣ M
    · simp only [h1, ↓reduceIte, true_and]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d' _
      by_cases h2 : d' ∣ M <;> simp [h2]
    · simp [h1]
  have h1 : ∀ s, mixVal W (V s) R (b s) (n s) =
      selbergG (V s) R * ∑ q ∈ selbergSupp (V s) R ×ˢ selbergSupp (V s) R,
        selbergLam (V s) R q.1 * selbergLam (V s) R q.2 *
          (if q.1 ∣ W * n s + b s ∧ q.2 ∣ W * n s + b s then 1 else 0) := by
    intro s
    rw [mixVal, hsq]
  rw [Finset.prod_congr rfl (fun s _ => h1 s), Finset.prod_mul_distrib, Finset.prod_univ_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib, Finset.prod_boole]
  simp only [Finset.mem_univ, true_imp_iff]

private def blk7_Pr (W R : ℕ) : Finset ℕ := (range (R + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ W)

private theorem blk7_mem_Pr {W R p : ℕ} : p ∈ blk7_Pr W R ↔ p ≤ R ∧ p.Prime ∧ ¬ p ∣ W := by
  simp only [blk7_Pr, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private theorem blk7_supp_mem {W R d : ℕ} :
    d ∈ selbergSupp W R ↔ (1 ≤ d ∧ d ≤ R) ∧ Squarefree d ∧ Nat.Coprime d W := by
  simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc]

private theorem blk7_cover (W R : ℕ) :
    ∀ d ∈ selbergSupp W R, ∀ p, p.Prime → p ∣ d → p ∈ blk7_Pr W R := by
  intro d hd p hp hpd
  obtain ⟨⟨hd1, hdR⟩, _, hcop⟩ := blk7_supp_mem.mp hd
  refine blk7_mem_Pr.mpr ⟨le_trans (Nat.le_of_dvd (by omega) hpd) hdR, hp, fun hpW => ?_⟩
  have h := Nat.dvd_gcd hpd hpW
  rw [Nat.Coprime.gcd_eq_one hcop] at h
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one h)

private theorem blk7_card_supp (W R : ℕ) : (selbergSupp W R).card ≤ R := by
  calc (selbergSupp W R).card ≤ (Finset.Icc 1 R).card := Finset.card_filter_le _ _
    _ = R := by rw [Nat.card_Icc]; omega

private theorem blk7_G_le (W R : ℕ) : selbergG W R ≤ R := by
  have h : selbergG W R = ∑ d ∈ selbergSupp W R, (1 : ℝ) / (d.totient : ℝ) := rfl
  rw [h]
  calc ∑ d ∈ selbergSupp W R, (1 : ℝ) / (d.totient : ℝ) ≤ ∑ _d ∈ selbergSupp W R, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : 0 < d := by have := (blk7_supp_mem.mp hd).1.1; omega
        have : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
        rw [div_le_one (by linarith)]
        exact this
    _ = ((selbergSupp W R).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ R := by exact_mod_cast blk7_card_supp W R

private theorem blk7_nu_le (W V R b n : ℕ) : mixVal W V R b n ≤ (R : ℝ) ^ 3 := by
  have hG0 := selbergG_nonneg V R
  have hGR := blk7_G_le V R
  have hS : |selbergSum V R (W * n + b)| ≤ R := by
    unfold selbergSum
    calc |∑ d ∈ (selbergSupp V R).filter (fun d => d ∣ W * n + b), selbergLam V R d|
        ≤ ∑ d ∈ (selbergSupp V R).filter (fun d => d ∣ W * n + b), |selbergLam V R d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (selbergSupp V R).filter (fun d => d ∣ W * n + b), (1 : ℝ) :=
          Finset.sum_le_sum (fun d _ => abs_selbergLam_le_one V R d)
      _ ≤ ((selbergSupp V R).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ R := by exact_mod_cast blk7_card_supp V R
  unfold mixVal
  have h2 : selbergSum V R (W * n + b) ^ 2 ≤ (R : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  calc selbergG V R * selbergSum V R (W * n + b) ^ 2 ≤ (R : ℝ) * (R : ℝ) ^ 2 :=
        mul_le_mul hGR h2 (sq_nonneg _) (by positivity)
    _ = (R : ℝ) ^ 3 := by ring

/-- Conversion of the divisibility conditions into local conditions at the primes. -/

private theorem suppTransfer {σ : Type*} [Fintype σ] [DecidableEq σ] {W R : ℕ} (V : σ → ℕ)
    (hd : ∀ s, W ∣ V s) (f : σ → ℕ × ℕ)
    (hf : f ∈ Fintype.piFinset (fun s => selbergSupp (V s) R ×ˢ selbergSupp (V s) R)) :
    f ∈ Fintype.piFinset (fun _ => selbergSupp W R ×ˢ selbergSupp W R) := by
  refine Fintype.mem_piFinset.mpr fun s => ?_
  have h := Finset.mem_product.mp (Fintype.mem_piFinset.mp hf s)
  have move : ∀ d ∈ selbergSupp (V s) R, d ∈ selbergSupp W R := by
    intro d hx
    obtain ⟨a,b,c⟩ := blk7_supp_mem.mp hx
    exact blk7_supp_mem.mpr ⟨a,b,c.of_dvd_right (hd s)⟩
  exact Finset.mem_product.mpr ⟨move _ h.1, move _ h.2⟩

private theorem blk7_ind_conv (k : ℕ) (D : Ridge k) (W R : ℕ) (b : Fin k → ℕ) (S : Finset (Fin k × (Fin k → Bool)))
    (v : ↥S → ℕ) (n : ↥S → ℕ) (y : Bool × Fin k → ℕ)
    (hny : ∀ s, (n s : ℤ) = v s + blk7_lfZ k D s.1 y)
    (f : ↥S → ℕ × ℕ) (hf : f ∈ Fintype.piFinset (fun _ => selbergSupp W R ×ˢ selbergSupp W R)) :
    (if ∀ s, (f s).1 ∣ W * n s + b s.1.1 ∧ (f s).2 ∣ W * n s + b s.1.1 then (1 : ℝ) else 0) =
      ∏ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty),
        (if ∀ s ∈ blk7_Sp p f, (W : ZMod p) *
          ((v s : ZMod p) + blk7_lf k D p s.1 (fun i => (y i : ZMod p))) + b s.1.1 = 0 then 1 else 0) := by
  rw [Finset.prod_boole]
  have hfs : ∀ s, (f s).1 ∈ selbergSupp W R ∧ (f s).2 ∈ selbergSupp W R := by
    intro s
    exact Finset.mem_product.mp (Fintype.mem_piFinset.mp hf s)
  have hloc : ∀ (p : ℕ) (s : ↥S), (W : ZMod p) *
      ((v s : ZMod p) + blk7_lf k D p s.1 (fun i => (y i : ZMod p))) + b s.1.1 = 0 ↔
        p ∣ W * n s + b s.1.1 := by
    intro p s
    rw [← ZMod.natCast_eq_zero_iff]
    have e1 : ((n s : ℕ) : ZMod p) = (v s : ZMod p) + blk7_lf k D p s.1 (fun i => (y i : ZMod p)) := by
      rw [← blk7_lfZ_cast, ← Int.cast_natCast, hny s]
      push_cast
      rfl
    push_cast
    rw [e1]
  have hiff : (∀ s, (f s).1 ∣ W * n s + b s.1.1 ∧ (f s).2 ∣ W * n s + b s.1.1) ↔
      ∀ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty), ∀ s ∈ blk7_Sp p f,
        (W : ZMod p) * ((v s : ZMod p) + blk7_lf k D p s.1 (fun i => (y i : ZMod p))) + b s.1.1 = 0 := by
    constructor
    · intro h p hp s hs
      rw [hloc]
      have hpP := (Finset.mem_filter.mp hp).1
      have hpr := (blk7_mem_Pr.mp hpP).2.1
      simp only [blk7_Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases (Nat.Prime.dvd_lcm hpr).mp hs with h1 | h1
      · exact dvd_trans h1 (h s).1
      · exact dvd_trans h1 (h s).2
    · intro h s
      have key : ∀ q, q.Prime → q ∣ Nat.lcm (f s).1 (f s).2 → q ∣ W * n s + b s.1.1 := by
        intro q hq hql
        have hqP : q ∈ blk7_Pr W R := by
          rcases (Nat.Prime.dvd_lcm hq).mp hql with h1 | h1
          · exact blk7_cover W R _ (hfs s).1 q hq h1
          · exact blk7_cover W R _ (hfs s).2 q hq h1
        have hsq : s ∈ blk7_Sp q f := by
          simp only [blk7_Sp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hql
        have hq' : q ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty) :=
          Finset.mem_filter.mpr ⟨hqP, ⟨s, hsq⟩⟩
        exact (hloc q s).mp (h q hq' s hsq)
      constructor
      · exact blk7_sqf_dvd (blk7_supp_sq (hfs s).1)
          (fun q hq hqd => key q hq (dvd_trans hqd (Nat.dvd_lcm_left _ _)))
      · exact blk7_sqf_dvd (blk7_supp_sq (hfs s).2)
          (fun q hq hqd => key q hq (dvd_trans hqd (Nat.dvd_lcm_right _ _)))
  by_cases hc : ∀ s, (f s).1 ∣ W * n s + b s.1.1 ∧ (f s).2 ∣ W * n s + b s.1.1
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]

/-- The product of the active primes is at most `R^(2m)`. -/
private theorem blk7_D_le {k : ℕ} (W R : ℕ) (S : Finset (Fin k × (Fin k → Bool)))
    (f : ↥S → ℕ × ℕ) (hf : f ∈ Fintype.piFinset (fun _ => selbergSupp W R ×ˢ selbergSupp W R)) :
    ∏ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty), (p : ℝ) ≤
      (R : ℝ) ^ (2 * S.card) := by
  have hfs : ∀ s, (f s).1 ∈ selbergSupp W R ∧ (f s).2 ∈ selbergSupp W R := by
    intro s
    exact Finset.mem_product.mp (Fintype.mem_piFinset.mp hf s)
  have hdvd : ∏ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty), p ∣
      ∏ s : ↥S, Nat.lcm (f s).1 (f s).2 := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (blk7_mem_Pr.mp (Finset.mem_filter.mp hp).1).2.1.prime
    · intro p hp
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hp).2
      simp only [blk7_Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact dvd_trans hs (Finset.dvd_prod_of_mem (fun s : ↥S => Nat.lcm (f s).1 (f s).2)
        (Finset.mem_univ s))
  have hne : ∏ s : ↥S, Nat.lcm (f s).1 (f s).2 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    apply Nat.lcm_ne_zero
    · have := (blk7_supp_mem.mp (hfs s).1).1.1; omega
    · have := (blk7_supp_mem.mp (hfs s).2).1.1; omega
  have hle : ∏ s : ↥S, Nat.lcm (f s).1 (f s).2 ≤ ∏ _s : ↥S, R * R := by
    apply Finset.prod_le_prod
    intro s _
    calc Nat.lcm (f s).1 (f s).2 ≤ (f s).1 * (f s).2 := by
          apply Nat.le_of_dvd _ (Nat.lcm_dvd_mul _ _)
          have h1 := (blk7_supp_mem.mp (hfs s).1).1.1
          have h2 := (blk7_supp_mem.mp (hfs s).2).1.1
          positivity
      _ ≤ R * R := Nat.mul_le_mul (blk7_supp_mem.mp (hfs s).1).1.2
          (blk7_supp_mem.mp (hfs s).2).1.2
  have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hle
  have h4 : ∏ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty), p ≤
      R ^ (2 * S.card) := by
    calc _ ≤ (R * R) ^ S.card := h3.trans hle
      _ = R ^ (2 * S.card) := by rw [← sq, ← pow_mul]
  rw [← Nat.cast_prod]
  exact_mod_cast h4

/-- Main estimate on one good translate. -/
private theorem blk7_good (k : ℕ) (D : Ridge k) (W R : ℕ) (V : Fin k → ℕ) (hd : ∀ j, W ∣ V j) (b : Fin k → ℕ) (L : ℕ) (hk : 2 ≤ k) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hW : ∀ p, p.Prime → p ≤ k → p ∣ W)
    (S : Finset (Fin k × (Fin k → Bool))) (hS : ∀ s ∈ S, s.2 s.1 = false)
    (v : ↥S → ℕ) (n : ↥S → (Bool × Fin k → ℕ) → ℕ)
    (hn : ∀ s y, y ∈ blk7_box (Bool × Fin k) L → (n s y : ℤ) = v s + blk7_lfZ k D s.1 y) :
    |(∑ y ∈ blk7_box (Bool × Fin k) L, ∏ s : ↥S, mixVal W (V s.1.1) R (b s.1.1) (n s y)) /
        (L : ℝ) ^ (2 * k) - 1| ≤
      (∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ S.card / (p : ℝ) ^ 2) - 1) +
        4 ^ k * (R : ℝ) ^ (5 * S.card) / L := by
  set box := blk7_box (Bool × Fin k) L with hbox
  let J : ↥S → ℕ := fun s => V s.1.1
  have hj : ∀ s, W ∣ J s := fun s => hd s.1.1
  set G := ∏ s, selbergG (J s) R with hG
  set supp := fun s => selbergSupp (J s) R with hsupp
  set Pr := blk7_Pr W R with hPrdef
  set m := S.card with hm
  have hmσ : Fintype.card ↥S = m := Fintype.card_coe S
  have hPr : ∀ p ∈ Pr, p.Prime := fun p hp => (blk7_mem_Pr.mp hp).2.1
  have hPrk : ∀ p ∈ Pr, k < p := by
    intro p hp
    by_contra h
    exact (blk7_mem_Pr.mp hp).2.2 (hW p (hPr p hp) (by omega))
  set α := blk7_al k D W b S v with hα
  set PI := Fintype.piFinset (fun s : ↥S => supp s ×ˢ supp s) with hPI
  set wt : (↥S → ℕ × ℕ) → ℝ := fun f => ∏ s, selbergLam (J s) R (f s).1 * selbergLam (J s) R (f s).2
    with hwt
  set cf : (↥S → ℕ × ℕ) → (p : ℕ) → (Bool × Fin k → ZMod p) → ℝ := fun f p z =>
    if ∀ s ∈ blk7_Sp p f, (W : ZMod p) * ((v s : ZMod p) + blk7_lf k D p s.1 z) + b s.1.1 = 0
      then 1 else 0 with hcf
  set Pf : (↥S → ℕ × ℕ) → Finset ℕ := fun f => Pr.filter (fun p => (blk7_Sp p f).Nonempty)
    with hPf
  set Bf : (↥S → ℕ × ℕ) → ℝ := fun f =>
    (∑ y ∈ box, ∏ p ∈ Pf f, cf f p (fun i => (y i : ZMod p))) / (L : ℝ) ^ (2 * k) with hBf
  -- step 1: expansion
  have hexp : ∀ y ∈ box, ∏ s : ↥S, mixVal W (V s.1.1) R (b s.1.1) (n s y) =
      G * ∑ f ∈ PI, wt f * ∏ p ∈ Pf f, cf f p (fun i => (y i : ZMod p)) := by
    intro y hy
    rw [blk7_nu_expand W J R (fun s : ↥S => b s.1.1) (fun s => n s y)]
    congr 1
    apply Finset.sum_congr rfl
    intro f hf
    congr 1
    exact blk7_ind_conv k D W R b S v (fun s => n s y) y (fun s => hn s y hy) f (suppTransfer (R := R) J hj f hf)
  have hsum : (∑ y ∈ box, ∏ s : ↥S, mixVal W (V s.1.1) R (b s.1.1) (n s y)) / (L : ℝ) ^ (2 * k) =
      G * ∑ f ∈ PI, wt f * Bf f := by
    rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm, mul_div_assoc,
      Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    rw [hBf]
    dsimp only
    rw [← Finset.mul_sum, mul_div_assoc]
  -- step 2: each box average is close to the product of the local densities
  have hbox1 : ∀ f ∈ PI, |Bf f - ∏ p ∈ Pr, α p (blk7_Sp p f)| ≤
      4 ^ k * (R : ℝ) ^ (2 * m) / L := by
    intro f hf
    have hc : ∀ p z, 0 ≤ cf f p z ∧ cf f p z ≤ 1 := by
      intro p z
      rw [hcf]
      dsimp only
      split_ifs <;> norm_num
    have hPfP : ∀ p ∈ Pf f, p.Prime := fun p hp => hPr p (Finset.mem_filter.mp hp).1
    have hS' : ∀ p ∈ Pf f, ∀ [NeZero p], ∑ z : Bool × Fin k → ZMod p, cf f p z =
        blk7_cnt k D W b S v p (blk7_Sp p f) := by
      intro p _ _
      rw [blk7_cnt_eq, hcf]
      dsimp only
      rw [Finset.sum_boole]
    have h := blk7_box_crt L hL (Pf f) hPfP (cf f) hc
      (fun p => blk7_cnt k D W b S v p (blk7_Sp p f)) hS'
    rw [blk7_card_idx] at h
    have hprod : ∏ p ∈ Pf f, blk7_cnt k D W b S v p (blk7_Sp p f) / (p : ℝ) ^ (2 * k) =
        ∏ p ∈ Pr, α p (blk7_Sp p f) := by
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hpn
      have hemp : blk7_Sp p f = ∅ := by
        by_contra hne
        exact hpn (Finset.mem_filter.mpr ⟨hp, Finset.nonempty_iff_ne_empty.mpr hne⟩)
      rw [hemp]
      exact (blk7_al_vals k D W b hk S hS v p (hPr p hp) (hPrk p hp)
        (blk7_mem_Pr.mp hp).2.2).1
    rw [hprod] at h
    have hD := blk7_D_le W R S f (suppTransfer (R := R) J hj f hf)
    have h4 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    rw [h4] at h
    refine h.trans ?_
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    rw [div_le_div_iff_of_pos_right hL0]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  -- step 3: collision
  have hvals := fun p hp => blk7_al_vals k D W b hk S hS v p (hPr p hp) (hPrk p hp)
    (blk7_mem_Pr.mp hp).2.2
  have cov : ∀ s, ∀ d ∈ selbergSupp (J s) R, ∀ p, p.Prime → p ∣ d → p ∈ Pr := by
    intro s d h p hp hpd
    obtain ⟨a,b,c⟩ := blk7_supp_mem.mp h
    exact blk7_cover W R d (blk7_supp_mem.mpr ⟨a,b,c.of_dvd_right (hj s)⟩) p hp hpd
  have hcoll := blk7_collision (σ := ↥S) J R hR Pr hPr cov α
    (fun p hp => (hvals p hp).1) (fun p hp => (hvals p hp).2.1)
    (fun p hp => (hvals p hp).2.2.1) (fun p hp => (hvals p hp).2.2.2)
  rw [hmσ] at hcoll
  -- step 4: error of the box averages
  have hwt1 : ∀ f, |wt f| ≤ 1 := by
    intro f
    rw [hwt]
    dsimp only
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun s _ => abs_nonneg _)
    intro s _
    rw [abs_mul]
    have h1 := abs_selbergLam_le_one (J s) R (f s).1
    have h2 := abs_selbergLam_le_one (J s) R (f s).2
    nlinarith [abs_nonneg (selbergLam (J s) R (f s).1), abs_nonneg (selbergLam (J s) R (f s).2)]
  have hG0 : 0 ≤ G := Finset.prod_nonneg fun s _ => selbergG_nonneg (J s) R
  have hGR : G ≤ (R : ℝ) ^ m := by
    calc G ≤ ∏ _s : ↥S, (R : ℝ) :=
          Finset.prod_le_prod₀ (fun s _ => selbergG_nonneg (J s) R) (fun s _ => blk7_G_le (J s) R)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, hmσ]
  have hcardPI : (PI.card : ℝ) ≤ (R : ℝ) ^ (2 * m) := by
    have hh : PI.card ≤ R ^ (2 * m) := by
      rw [hPI, Fintype.card_piFinset]
      calc _ ≤ ∏ _s : ↥S, R ^ 2 := by
              apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
              intro s _
              rw [Finset.card_product, sq]
              exact Nat.mul_le_mul (blk7_card_supp (J s) R) (blk7_card_supp (J s) R)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, hmσ, pow_mul]
    exact_mod_cast hh
  have herr : |G * ∑ f ∈ PI, wt f * Bf f - G * ∑ f ∈ PI, wt f *
      ∏ p ∈ Pr, α p (blk7_Sp p f)| ≤ 4 ^ k * (R : ℝ) ^ (5 * m) / L := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hG0]
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    calc G * |∑ f ∈ PI, (wt f * Bf f - wt f * ∏ p ∈ Pr, α p (blk7_Sp p f))|
        ≤ G * ∑ f ∈ PI, |wt f * Bf f - wt f * ∏ p ∈ Pr, α p (blk7_Sp p f)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hG0
      _ ≤ G * ∑ _f ∈ PI, 4 ^ k * (R : ℝ) ^ (2 * m) / L := by
          apply mul_le_mul_of_nonneg_left _ hG0
          apply Finset.sum_le_sum
          intro f hf
          rw [← mul_sub, abs_mul]
          calc |wt f| * |Bf f - ∏ p ∈ Pr, α p (blk7_Sp p f)|
              ≤ 1 * (4 ^ k * (R : ℝ) ^ (2 * m) / L) :=
                mul_le_mul (hwt1 f) (hbox1 f hf) (abs_nonneg _) zero_le_one
            _ = 4 ^ k * (R : ℝ) ^ (2 * m) / L := one_mul _
      _ = G * (PI.card : ℝ) * (4 ^ k * (R : ℝ) ^ (2 * m) / L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (R : ℝ) ^ m * (R : ℝ) ^ (2 * m) * (4 ^ k * (R : ℝ) ^ (2 * m) / L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hGR hcardPI (by positivity) (by positivity)
      _ = 4 ^ k * (R : ℝ) ^ (5 * m) / L := by
          rw [show 5 * m = m + 2 * m + 2 * m by ring, pow_add, pow_add]
          ring
  rw [hsum]
  have e : G * ∑ f ∈ PI, wt f * Bf f - 1 =
      (G * ∑ f ∈ PI, wt f * Bf f - G * ∑ f ∈ PI, wt f * ∏ p ∈ Pr, α p (blk7_Sp p f)) +
      (G * ∑ f ∈ PI, wt f * ∏ p ∈ Pr, α p (blk7_Sp p f) - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hcoll' : |G * ∑ f ∈ PI, wt f * ∏ p ∈ Pr, α p (blk7_Sp p f) - 1| ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) - 1 := hcoll
  linarith [herr, hcoll']

/-- Translates with an offset close to `0` mod `N` are rare. -/
private theorem blk7_bad_one (k : ℕ) (D : Ridge k) (N C : ℕ) [NeZero N] (hN : N.Prime) (hkN : k < N) (hk : 2 ≤ k)
    (s : Fin k × (Fin k → Bool)) :
    ((univ.filter (fun A : Bool × Fin k → ZMod N =>
        (blk7_lf k D N s A).val < C ∨ N ≤ (blk7_lf k D N s A).val + C)).card : ℝ) * N ≤
      2 * C * (N : ℝ) ^ (2 * k) := by
  set P : ZMod N → Prop := fun u => u.val < C ∨ N ≤ u.val + C with hP
  have hfib : ∀ u, (univ.filter (fun A => blk7_lfHom k D N s A = u)).card * N = N ^ (2 * k) := by
    intro u
    have := blk7_fiber_card (blk7_lfHom k D N s) (blk7_lf_surj D hN hkN hk s) u
    rw [ZMod.card, blk7_card_X] at this
    exact this
  have h1 : (univ.filter (fun A => P (blk7_lf k D N s A))).card =
      ∑ u ∈ univ.filter P, (univ.filter (fun A => blk7_lfHom k D N s A = u)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := blk7_lf k D N s) (t := univ.filter P)]
    · apply Finset.sum_congr rfl
      intro u hu
      congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        refine ⟨?_, h⟩
        have hu' := (Finset.mem_filter.mp hu).2
        have h' : blk7_lf k D N s A = u := h
        rw [h']
        exact hu'
    · intro A hA
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
      exact hA
  have h2 : (univ.filter P).card ≤ 2 * C := by
    calc (univ.filter P).card ≤ (range C ∪ Finset.Ico (N - C) N).card := by
          apply Finset.card_le_card_of_injOn (fun u : ZMod N => u.val)
          · intro u hu
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hP]
              at hu
            simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union,
              Set.mem_Iio, Set.mem_Ico]
            have := ZMod.val_lt u
            omega
          · intro u _ u' _ h
            exact ZMod.val_injective N h
      _ ≤ (range C).card + (Finset.Ico (N - C) N).card := Finset.card_union_le _ _
      _ ≤ 2 * C := by
          rw [Finset.card_range, Nat.card_Ico]
          omega
  have h3 : (univ.filter (fun A => P (blk7_lf k D N s A))).card * N =
      (univ.filter P).card * N ^ (2 * k) := by
    rw [h1, Finset.sum_mul, Finset.sum_congr rfl (fun u _ => hfib u), Finset.sum_const,
      smul_eq_mul]
  have h4 : (univ.filter (fun A => P (blk7_lf k D N s A))).card * N ≤ 2 * C * N ^ (2 * k) := by
    rw [h3]
    exact Nat.mul_le_mul_right _ h2
  exact_mod_cast h4

/-! ### blk7, part E: averaging over translates and the parameters -/

private theorem blk7_val_add {N : ℕ} [NeZero N] (u : ZMod N) (z : ℤ)
    (h0 : 0 ≤ (u.val : ℤ) + z) (h1 : (u.val : ℤ) + z < N) :
    ((u + (z : ZMod N)).val : ℤ) = (u.val : ℤ) + z := by
  have : u + (z : ZMod N) = (((u.val : ℤ) + z : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

private theorem blk7_translate {ι : Type*} [Fintype ι] [DecidableEq ι] (N L : ℕ) [NeZero N]
    (g : (ι → ZMod N) → ℝ) :
    (L : ℝ) ^ Fintype.card ι * ∑ X, g X =
      ∑ A : ι → ZMod N, ∑ y ∈ blk7_box ι L, g (A + fun i => (y i : ZMod N)) := by
  rw [Finset.sum_comm]
  have h : ∀ y : ι → ℕ, ∑ A : ι → ZMod N, g (A + fun i => (y i : ZMod N)) = ∑ X, g X := by
    intro y
    exact Fintype.sum_equiv (Equiv.addRight (fun i => (y i : ZMod N))) _ _ (fun A => rfl)
  rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_const, blk7_box_card, nsmul_eq_mul]
  push_cast
  ring

private theorem blk7_bridge (k : ℕ) (D : Ridge k) (N : ℕ) [NeZero N] (S : Finset (Fin k × (Fin k → Bool)))
    (ν : Fin k → ZMod N → ℝ) :
    ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N, ∏ s ∈ S, ν s.1 (lin D s.1 (selPt s.2 x0 x1)) =
      ∑ X : Bool × Fin k → ZMod N, ∏ s ∈ S, ν s.1 (blk7_lf k D N s X) := by
  rw [← Fintype.sum_prod_type']
  let e : (Fin k → ZMod N) × (Fin k → ZMod N) ≃ (Bool × Fin k → ZMod N) :=
    { toFun := fun x bi => cond bi.1 (x.2 bi.2) (x.1 bi.2)
      invFun := fun X => (fun i => X (false, i), fun i => X (true, i))
      left_inv := fun x => rfl
      right_inv := fun X => by
        funext bi
        obtain ⟨b, i⟩ := bi
        cases b <;> rfl }
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

private theorem blk7_expo_pos (k : ℕ) (hk : 1 ≤ k) : (0 : ℝ) < (gtExpo k : ℝ) := by
  unfold gtExpo
  have : 0 < 16 * k * 2 ^ k := by positivity
  exact_mod_cast this

private theorem blk7_R_pow_le (k N : ℕ) (hk : 1 ≤ k) : (gtR k N) ^ gtExpo k ≤ N := by
  have he := blk7_expo_pos k hk
  have h1 : ((gtR k N : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) := by
    unfold gtR
    exact Nat.floor_le (by positivity)
  have h2 : ((gtR k N : ℕ) : ℝ) ^ (gtExpo k) ≤
      ((N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ))) ^ (gtExpo k) :=
    pow_le_pow_left₀ (by positivity) h1 _
  rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ))),
    ← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one] at h2
  exact_mod_cast h2

private theorem blk7_R_ge (k N R₀ : ℕ) (hk : 1 ≤ k) (hN : R₀ ^ gtExpo k ≤ N) :
    R₀ ≤ gtR k N := by
  have he := blk7_expo_pos k hk
  unfold gtR
  apply Nat.le_floor
  have h1 : (R₀ : ℝ) ^ (gtExpo k) ≤ (N : ℝ) := by exact_mod_cast hN
  calc (R₀ : ℝ) = ((R₀ : ℝ) ^ ((gtExpo k : ℕ) : ℝ)) ^ ((1 : ℝ) / (gtExpo k : ℝ)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel he.ne', Real.rpow_one]
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        rw [Real.rpow_natCast]
        exact h1

/-- Euler product over primes beyond `w`. -/
private theorem blk7_euler (w R : ℕ) (hw : 4 ≤ w) (K : ℝ) (hK : 0 ≤ K) (hKw : 2 * K ≤ w)
    (Pr : Finset ℕ) (hPr : Pr ⊆ (Finset.Ioc w R).filter Nat.Prime) :
    ∏ p ∈ Pr, (1 + K / (p : ℝ) ^ 2) - 1 ≤ 4 * K / w := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hsum : ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / w := by
    calc ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ (Finset.Ioc w R).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hPr (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ (Finset.Ioc w R).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          apply one_div_le_one_div_of_le (by nlinarith)
          nlinarith
      _ ≤ 2 / w := TZPS.sum_inv_prime_sub_one_sq_le w R hw
  set x := ∑ p ∈ Pr, K / (p : ℝ) ^ 2 with hxdef
  have hx : x ≤ 2 * K / w := by
    calc x = K * ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [hxdef, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ ≤ K * (2 / w) := mul_le_mul_of_nonneg_left hsum hK
      _ = 2 * K / w := by ring
  have hprod : ∏ p ∈ Pr, (1 + K / (p : ℝ) ^ 2) ≤ Real.exp x := by
    rw [hxdef, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p _
      positivity
    · intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
  have hx0 : 0 ≤ x := Finset.sum_nonneg (fun p _ => by positivity)
  have hx1 : x ≤ 1 := by
    refine hx.trans ?_
    rw [div_le_one hw0]
    exact hKw
  have hexp : Real.exp x ≤ 1 + 2 * x := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
    have h2 : x ^ 2 ≤ x := by nlinarith
    have h3 := (abs_le.mp h).2
    linarith
  have : 4 * K / w = 2 * (2 * K / w) := by ring
  linarith

/-- Averaging over translates: good translates carry the main term, bad ones are rare. -/
private theorem blk7_avg (k : ℕ) (D : Ridge k) (w N : ℕ) (V : Fin k → ℕ) (hd : ∀ j, gtW w ∣ V j) (b : Fin k → ℕ) [NeZero N] (hN : N.Prime) (hk : 2 ≤ k) (hkN : k < N)
    (hR : 1 ≤ gtR k N) (L : ℕ) (hL : 1 ≤ L)
    (hW : ∀ p, p.Prime → p ≤ k → p ∣ gtW w)
    (S : Finset (Fin k × (Fin k → Bool))) (hS : ∀ s ∈ S, s.2 s.1 = false) :
    |(∑ X : Bool × Fin k → ZMod N, ∏ s ∈ S, mixNu k w N (V s.1) (b s.1) (blk7_lf k D N s X)) /
        (N : ℝ) ^ (2 * k) - 1| ≤
      ((∏ p ∈ blk7_Pr (gtW w) (gtR k N), (1 + (36 : ℝ) ^ S.card / (p : ℝ) ^ 2) - 1) +
        4 ^ k * ((gtR k N : ℕ) : ℝ) ^ (5 * S.card) / L) +
      (((gtR k N : ℕ) : ℝ) ^ (3 * S.card) + 1) * ((S.card : ℝ) * (2 * (k * k * L : ℕ))) /
        N := by
  set W := gtW w with hWdef
  set R := gtR k N with hRdef
  set m := S.card with hm
  set box := blk7_box (Bool × Fin k) L with hbox
  set ε₁ := (∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) - 1) +
    4 ^ k * (R : ℝ) ^ (5 * m) / L with hε₁
  set B := (R : ℝ) ^ (3 * m) + 1 with hB
  set C := k * k * L with hC
  set g : (Bool × Fin k → ZMod N) → ℝ := fun X => ∏ s : ↥S, mixNu k w N (V s.1.1) (b s.1.1) (blk7_lf k D N s.1 X)
    with hg
  have hgX : ∀ X, ∏ s ∈ S, mixNu k w N (V s.1) (b s.1) (blk7_lf k D N s X) = g X := fun X => by
    rw [hg]
    exact (Finset.prod_coe_sort S (fun s => mixNu k w N (V s.1) (b s.1) (blk7_lf k D N s X))).symm
  rw [Finset.sum_congr rfl (fun X _ => hgX X)]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hLt : (0 : ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  have hNt : (0 : ℝ) < (N : ℝ) ^ (2 * k) := by positivity
  set a : (Bool × Fin k → ZMod N) → ℝ := fun A =>
    (∑ y ∈ box, g (A + fun i => (y i : ZMod N))) / (L : ℝ) ^ (2 * k) with ha
  have htr := blk7_translate N L g
  rw [blk7_card_idx] at htr
  have hsumg : ∑ X, g X = ∑ A, a A := by
    rw [ha]
    dsimp only
    rw [← Finset.sum_div, ← htr]
    field_simp
  have hcardA : ((Finset.univ : Finset (Bool × Fin k → ZMod N)).card : ℝ) =
      (N : ℝ) ^ (2 * k) := by
    rw [Finset.card_univ, blk7_card_X]
    push_cast
    rfl
  have hmain : (∑ X, g X) / (N : ℝ) ^ (2 * k) - 1 =
      (∑ A, (a A - 1)) / (N : ℝ) ^ (2 * k) := by
    rw [hsumg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcardA]
    field_simp
  rw [hmain]
  -- the pointwise bounds
  have hg0 : ∀ X, 0 ≤ g X := fun X => Finset.prod_nonneg (fun s _ => mixNonneg _ _ _ _ _ _)
  have hgR : ∀ X, g X ≤ (R : ℝ) ^ (3 * m) := by
    intro X
    calc g X ≤ ∏ _s : ↥S, (R : ℝ) ^ 3 :=
          Finset.prod_le_prod₀ (fun s _ => mixNonneg _ _ _ _ _ _)
            (fun s _ => blk7_nu_le _ _ _ _ _)
      _ = (R : ℝ) ^ (3 * m) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
  have ha0 : ∀ A, 0 ≤ a A := fun A => div_nonneg (Finset.sum_nonneg (fun y _ => hg0 _)) hLt.le
  have haR : ∀ A, a A ≤ (R : ℝ) ^ (3 * m) := by
    intro A
    rw [ha]
    dsimp only
    rw [div_le_iff₀ hLt]
    calc ∑ y ∈ box, g (A + fun i => (y i : ZMod N)) ≤ ∑ _y ∈ box, (R : ℝ) ^ (3 * m) :=
          Finset.sum_le_sum (fun y _ => hgR _)
      _ = (R : ℝ) ^ (3 * m) * (L : ℝ) ^ (2 * k) := by
          rw [Finset.sum_const, hbox, blk7_box_card, blk7_card_idx, nsmul_eq_mul]
          push_cast
          ring
  -- good translates
  set good : (Bool × Fin k → ZMod N) → Prop := fun A =>
    ∀ s : ↥S, C ≤ (blk7_lf k D N s.1 A).val ∧ (blk7_lf k D N s.1 A).val + C < N with hgood
  have hε0 : 0 ≤ ε₁ := by
    have h1 : 1 ≤ ∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) := by
      calc (1 : ℝ) = ∏ _p ∈ blk7_Pr W R, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) := by
            apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
            intro p _
            have : (0 : ℝ) ≤ (36 : ℝ) ^ m / (p : ℝ) ^ 2 := by positivity
            linarith
    have h2 : (0 : ℝ) ≤ 4 ^ k * (R : ℝ) ^ (5 * m) / L := by positivity
    rw [hε₁]
    linarith
  have hgoodA : ∀ A, good A → |a A - 1| ≤ ε₁ := by
    intro A hA
    set v : ↥S → ℕ := fun s => (blk7_lf k D N s.1 A).val with hv
    set n : ↥S → (Bool × Fin k → ℕ) → ℕ := fun s y =>
      (blk7_lf k D N s.1 (A + fun i => (y i : ZMod N))).val with hn
    have hnv : ∀ s y, y ∈ blk7_box (Bool × Fin k) L → (n s y : ℤ) = v s + blk7_lfZ k D s.1 y := by
      intro s y hy
      have hY := blk7_mem_box.mp hy
      have habs := blk7_lfZ_abs_le k D L s.1 y hY
      rw [abs_le] at habs
      obtain ⟨hA1, hA2⟩ := hA s
      have e1 : blk7_lf k D N s.1 (A + fun i => (y i : ZMod N)) =
          blk7_lf k D N s.1 A + ((blk7_lfZ k D s.1 y : ℤ) : ZMod N) := by
        rw [blk7_lf_add, blk7_lfZ_cast]
      rw [hn, hv]
      dsimp only
      rw [e1]
      apply blk7_val_add
      · have : ((C : ℕ) : ℤ) ≤ ((blk7_lf k D N s.1 A).val : ℤ) := by exact_mod_cast hA1
        rw [hC] at this
        linarith
      · have : ((blk7_lf k D N s.1 A).val : ℤ) + ((C : ℕ) : ℤ) < (N : ℤ) := by exact_mod_cast hA2
        rw [hC] at this
        linarith
    have := blk7_good k D W R V hd b L hk hR hL hW S hS v n hnv
    exact this
  have hall : ∀ A, |a A - 1| ≤ ε₁ + (if good A then 0 else B) := by
    intro A
    by_cases hA : good A
    · rw [ite_eq_left hA, add_zero]
      exact hgoodA A hA
    · rw [ite_eq_right hA]
      have h1 := ha0 A
      have h2 := haR A
      rw [abs_le]
      constructor <;> linarith
  -- counting bad translates
  have hbad : ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) * N ≤
      (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := by
    have hsub : univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A) ⊆
        S.biUnion (fun s => univ.filter (fun A : Bool × Fin k → ZMod N =>
          (blk7_lf k D N s A).val < C ∨ N ≤ (blk7_lf k D N s A).val + C)) := by
      intro A hA
      rw [Finset.mem_filter] at hA
      rw [hgood] at hA
      obtain ⟨s, hs⟩ := not_forall.mp hA.2
      rw [Finset.mem_biUnion]
      refine ⟨s.1, s.2, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hc
      apply hs
      constructor <;> omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := S) (t := fun s => univ.filter
      (fun A : Bool × Fin k → ZMod N =>
        (blk7_lf k D N s A).val < C ∨ N ≤ (blk7_lf k D N s A).val + C))
    have h3 : ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) ≤
        ∑ s ∈ S, ((univ.filter (fun A : Bool × Fin k → ZMod N =>
          (blk7_lf k D N s A).val < C ∨ N ≤ (blk7_lf k D N s A).val + C)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    calc ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) * N
        ≤ (∑ s ∈ S, ((univ.filter (fun A : Bool × Fin k → ZMod N =>
          (blk7_lf k D N s A).val < C ∨ N ≤ (blk7_lf k D N s A).val + C)).card : ℝ)) * N :=
          mul_le_mul_of_nonneg_right h3 hNpos.le
      _ = ∑ s ∈ S, ((univ.filter (fun A : Bool × Fin k → ZMod N =>
          (blk7_lf k D N s A).val < C ∨ N ≤ (blk7_lf k D N s A).val + C)).card : ℝ) * N :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _s ∈ S, 2 * (C : ℝ) * (N : ℝ) ^ (2 * k) := by
          apply Finset.sum_le_sum
          intro s _
          exact blk7_bad_one k D N C hN hkN hk s
      _ = (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  -- combine
  have hsumabs : |∑ A, (a A - 1)| ≤ ∑ A : Bool × Fin k → ZMod N, (ε₁ + (if good A then 0 else B)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun A _ => hall A))
  have hsplit : ∑ A : Bool × Fin k → ZMod N, (ε₁ + (if good A then 0 else B)) =
      (N : ℝ) ^ (2 * k) * ε₁ +
        B * ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardA]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not univ good]
    rw [Finset.sum_congr rfl (fun A hA => ite_eq_left (Finset.mem_filter.mp hA).2),
      Finset.sum_congr rfl (fun A hA => ite_eq_right (Finset.mem_filter.mp hA).2),
      Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [abs_div, abs_of_pos hNt, div_le_iff₀ hNt]
  have hB0 : 0 ≤ B := by positivity
  have key : B * ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) ≤
      B * ((m : ℝ) * (2 * (C : ℝ))) / N * (N : ℝ) ^ (2 * k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB0
    calc ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) * N
        ≤ (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := hbad
      _ = (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := rfl
  have hCcast : ((C : ℕ) : ℝ) = ((k * k * L : ℕ) : ℝ) := rfl
  calc |∑ A, (a A - 1)| ≤ (N : ℝ) ^ (2 * k) * ε₁ +
        B * ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) := by
        rw [← hsplit]
        exact hsumabs
    _ ≤ (N : ℝ) ^ (2 * k) * ε₁ + B * ((m : ℝ) * (2 * (C : ℝ))) / N * (N : ℝ) ^ (2 * k) := by
        linarith [key]
    _ = (ε₁ + B * ((m : ℝ) * (2 * ((k * k * L : ℕ) : ℝ))) / N) * (N : ℝ) ^ (2 * k) := by
        rw [hCcast]
        ring

end
end TileC.LF

namespace TileC
open LF GreenTao Finset BigOperators
/-- The Selberg majorant satisfies the `k`-linear forms condition. -/
theorem ridgeLF (k : ℕ) (hk : 3 ≤ k) (R : Ridge k) (η : ℝ) (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
      ∀ V : Fin k → ℕ, (∀ j, gtW w ∣ V j) →
      ∀ b : Fin k → ℕ, HLinearForms k N (fun j x => mixNu k w N (V j) (b j) (lin R j x)) η := by
  let D := R
  have hk2 : 2 ≤ k := by omega
  set M : ℕ := k * 2 ^ k with hM
  have hM1 : 1 ≤ M := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc 1 ≤ k * 1 := by omega
      _ ≤ k * 2 ^ k := Nat.mul_le_mul_left k this
  set K₀ : ℝ := (36 : ℝ) ^ M with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨⌈16 * K₀ / η⌉₊ + ⌈2 * K₀⌉₊ + k + 4, fun w hw => ?_⟩
  set R₀ : ℕ := ⌈(4 * 4 ^ k + 16 * (M : ℝ) * (k : ℝ) ^ 2) / η⌉₊ + 1 with hR₀
  refine ⟨R₀ ^ gtExpo k + k + 1, fun N _ hN hN₀ V hd b => ?_⟩
  refine ⟨fun _ _ => mixNonneg _ _ _ _ _ _, fun j => linInd D j _, fun S hS => ?_⟩
  have hwk : k ≤ w := by omega
  have hw4 : 4 ≤ w := by omega
  have hw16 : 16 * K₀ / η ≤ (w : ℝ) := by
    have h1 := Nat.le_ceil (16 * K₀ / η)
    have h2 : ((⌈16 * K₀ / η⌉₊ : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hw2 : 2 * K₀ ≤ (w : ℝ) := by
    have h1 := Nat.le_ceil (2 * K₀)
    have h2 : ((⌈2 * K₀⌉₊ : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega)
    linarith
  set W := gtW w with hWdef
  set R := gtR k N with hRdef
  set m := S.card with hmdef
  have hmM : m ≤ M := by
    have := Finset.card_le_univ S
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at this
  have hRge : R₀ ≤ R := blk7_R_ge k N R₀ (by omega) (by omega)
  have hR1 : 1 ≤ R := le_trans (by omega) hRge
  have hRN : R ^ (16 * M) ≤ N := by
    have := blk7_R_pow_le k N (by omega)
    have he : gtExpo k = 16 * M := by
      unfold gtExpo
      rw [hM]
      ring
    rwa [he] at this
  have hkN : k < N := by omega
  have hW : ∀ p, p.Prime → p ≤ k → p ∣ W := fun p hp hpk =>
    (TZPS.prime_dvd_primorial_iff hp).mpr (by omega)
  set L : ℕ := R ^ (6 * M) with hL
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  change |(∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N, ∏ s ∈ S, mixNu k w N (V s.1) (b s.1) (lin D s.1 (selPt s.2 x0 x1))) / (N : ℝ) ^ (2*k) - 1| ≤ η
  rw [blk7_bridge k D N S (fun j => mixNu k w N (V j) (b j))]
  refine (blk7_avg k D w N V hd b hN hk2 hkN hR1 L hL1 hW S hS).trans ?_
  -- numerics
  have hRr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < (R : ℝ) := by linarith
  have hR₀r : (4 * 4 ^ k + 16 * (M : ℝ) * (k : ℝ) ^ 2) / η < (R : ℝ) := by
    have h1 := Nat.le_ceil ((4 * 4 ^ k + 16 * (M : ℝ) * (k : ℝ) ^ 2) / η)
    have h2 : ((R₀ : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRge
    rw [hR₀] at h2
    push_cast at h2
    linarith
  have hRη : 4 * 4 ^ k + 16 * (M : ℝ) * (k : ℝ) ^ 2 < η * R := by
    rw [div_lt_iff₀ hη] at hR₀r
    linarith
  -- (n1) Euler product
  have hn1 : ∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) - 1 ≤ η / 4 := by
    have hsub : blk7_Pr W R ⊆ (Finset.Ioc w R).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpR, hpp, hpW⟩ := blk7_mem_Pr.mp hp
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, hpR⟩, hpp⟩
      by_contra h
      exact hpW ((TZPS.prime_dvd_primorial_iff hpp).mpr (by omega))
    have h36 : (36 : ℝ) ^ m ≤ K₀ := pow_le_pow_right₀ (by norm_num) hmM
    have hmono : ∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) ≤
        ∏ p ∈ blk7_Pr W R, (1 + K₀ / (p : ℝ) ^ 2) := by
      apply Finset.prod_le_prod₀
      · intro p _
        positivity
      · intro p _
        have : (36 : ℝ) ^ m / (p : ℝ) ^ 2 ≤ K₀ / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h36 (by positivity)
        linarith
    have he := blk7_euler w R hw4 K₀ hK₀0 hw2 (blk7_Pr W R) hsub
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
    have h4 : 4 * K₀ / w ≤ η / 4 := by
      rw [div_le_div_iff₀ hw0 (by norm_num)]
      rw [div_le_iff₀ hη] at hw16
      linarith
    linarith
  -- (n2) box error
  have hn2 : 4 ^ k * (R : ℝ) ^ (5 * m) / L ≤ η / 4 := by
    have hLr : (L : ℝ) = (R : ℝ) ^ (6 * M) := by rw [hL]; push_cast; rfl
    have hpow : (R : ℝ) ^ (5 * m) * R ≤ (R : ℝ) ^ (6 * M) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hRr (by omega)
    have hLpos : (0 : ℝ) < (L : ℝ) := by rw [hLr]; positivity
    rw [div_le_iff₀ hLpos, hLr]
    have h4k : (0 : ℝ) < 4 ^ k := by positivity
    have hM0 : (0 : ℝ) ≤ 16 * (M : ℝ) * (k : ℝ) ^ 2 := by positivity
    have hR6 : (0 : ℝ) < (R : ℝ) ^ (6 * M) := by positivity
    calc 4 ^ k * (R : ℝ) ^ (5 * m) = 4 ^ k * ((R : ℝ) ^ (5 * m) * R) / R := by
          field_simp
      _ ≤ 4 ^ k * (R : ℝ) ^ (6 * M) / R := by
          apply div_le_div_of_nonneg_right _ hR0.le
          exact mul_le_mul_of_nonneg_left hpow h4k.le
      _ ≤ η / 4 * (R : ℝ) ^ (6 * M) := by
          rw [div_le_iff₀ hR0]
          nlinarith
  -- (n3) bad translates
  have hn3 : ((R : ℝ) ^ (3 * m) + 1) * ((m : ℝ) * (2 * ((k * k * L : ℕ) : ℝ))) / N ≤
      η / 4 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.pos
    have hNR : (R : ℝ) ^ (16 * M) ≤ N := by exact_mod_cast hRN
    have hLr : ((k * k * L : ℕ) : ℝ) = (k : ℝ) ^ 2 * (R : ℝ) ^ (6 * M) := by
      rw [hL]
      push_cast
      ring
    have hmr : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have h3m : (R : ℝ) ^ (3 * m) + 1 ≤ 2 * (R : ℝ) ^ (3 * M) := by
      have h1 : (R : ℝ) ^ (3 * m) ≤ (R : ℝ) ^ (3 * M) := pow_le_pow_right₀ hRr (by omega)
      have h2 : (1 : ℝ) ≤ (R : ℝ) ^ (3 * M) := one_le_pow₀ hRr
      linarith
    have hpow : (R : ℝ) ^ (3 * M) * (R : ℝ) ^ (6 * M) * R ≤ (R : ℝ) ^ (16 * M) := by
      rw [← pow_add, ← pow_succ]
      exact pow_le_pow_right₀ hRr (by omega)
    rw [div_le_iff₀ hNpos, hLr]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hR3 : (0 : ℝ) ≤ (R : ℝ) ^ (3 * M) := by positivity
    have hR6 : (0 : ℝ) ≤ (R : ℝ) ^ (6 * M) := by positivity
    calc ((R : ℝ) ^ (3 * m) + 1) * ((m : ℝ) * (2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ (6 * M))))
        ≤ (2 * (R : ℝ) ^ (3 * M)) * ((M : ℝ) * (2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ (6 * M)))) := by
          apply mul_le_mul h3m _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right hmr (by positivity)
      _ = 4 * (M : ℝ) * (k : ℝ) ^ 2 * ((R : ℝ) ^ (3 * M) * (R : ℝ) ^ (6 * M) * R) / R := by
          rw [mul_div_assoc, mul_div_cancel_right₀ _ hR0.ne']
          ring
      _ ≤ 4 * (M : ℝ) * (k : ℝ) ^ 2 * (R : ℝ) ^ (16 * M) / R := by
          apply div_le_div_of_nonneg_right _ hR0.le
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 4 * (M : ℝ) * (k : ℝ) ^ 2 * N / R := by
          apply div_le_div_of_nonneg_right _ hR0.le
          exact mul_le_mul_of_nonneg_left hNR (by positivity)
      _ ≤ η / 4 * N := by
          rw [div_le_iff₀ hR0]
          have h4k : (0 : ℝ) ≤ 4 * 4 ^ k := by positivity
          nlinarith
  linarith

end TileC
