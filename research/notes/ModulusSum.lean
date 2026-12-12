import ModulusLift

/-!
# Summing the transfer from nonsquarefree moduli

All sums have finite integer cutoffs. The weights and the maximum use the same
Chebyshev function and endpoint as the individual progression estimates.
-/

namespace BVModulusLift

open Finset

noncomputable section

private def reduced (q : ℕ) := insert 1 ((range q).filter (fun a => a.Coprime q))

private theorem reduced_nonempty (q : ℕ) : (reduced q).Nonempty :=
  ⟨1, mem_insert_self ..⟩

def worst (X q : ℕ) : ℝ :=
  (reduced q).sup' (reduced_nonempty q) (fun a => |psi X q a - (X : ℝ) / q.totient|)

private theorem worst_le {X q : ℕ} {B : ℝ}
    (h : ∀ a : ℕ, a.Coprime q → |psi X q a - (X : ℝ)/q.totient| ≤ B) :
    worst X q ≤ B := by
  apply Finset.sup'_le
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact h 1 (by simp)
  · exact h a (mem_filter.mp ha).2

theorem error_le_worst {X q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    |psi X q a - (X : ℝ)/q.totient| ≤ worst X q := by
  have hcop : (a % q).Coprime q := (Nat.gcd_rec q a).symm.trans ((Nat.gcd_comm q a).trans ha)
  have hmem : a % q ∈ reduced q := mem_insert_of_mem <| mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ hq), hcop⟩
  have h := Finset.le_sup' (fun b => |psi X q b - (X : ℝ)/q.totient|) hmem
  simpa only [worst, psi, Nat.mod_mod] using h

def hasLargeSquare (L q : ℕ) : Prop :=
  (q.divisors.filter (fun d => L < d ∧ d^2 ∣ q)).Nonempty

def smallModuli (Q L : ℕ) : Finset ℕ := by
  classical
  exact ((Icc 1 Q).filter (fun q => ¬ Squarefree q)).filter (fun q => ¬hasLargeSquare L q)

def largeModuli (Q L : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 Q).filter (hasLargeSquare L)

private theorem sum_majorant {F S : Finset ℕ} {B : ℕ → ℝ} {f : ℕ → ℕ}
    (maps : ∀ q ∈ F, f q ∈ S) (hinj : Function.Injective f)
    (hpos : ∀ q ∈ S, 0 ≤ B q) :
    ∑ q ∈ F, B (f q) ≤ ∑ q ∈ S, B q := by
  classical
  rw [← Finset.sum_image hinj.injOn]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hj
    exact maps q hq
  · exact fun q hq _ => hpos q hq

private theorem sum_transferred {F S : Finset ℕ} {B E : ℕ → ℝ} {f : ℕ → ℕ} {e : ℝ}
    (maps : ∀ q ∈ F, f q ∈ S) (hinj : Function.Injective f)
    (hpos : ∀ q ∈ S, 0 ≤ B q)
    (transfer : ∀ q ∈ F, E q ≤ 2*B (f q) + e) :
    ∑ q ∈ F, E q ≤ 2*(∑ q ∈ S, B q) + F.card*e := by
  calc
    _ ≤ ∑ q ∈ F, (2*B (f q) + e) := Finset.sum_le_sum transfer
    _ = 2*(∑ q ∈ F, B (f q)) + F.card*e := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp
    _ ≤ _ := by linarith [sum_majorant maps hinj hpos]

/-- The nonsquarefree small-square and large-square budgets control all moduli up to Q/4. -/
theorem sum_worst_quarter {X Q L : ℕ} (hX : 1 ≤ X) (hL : 2 ≤ L)
    (B G : ℕ → ℝ)
    (hB : ∀ q ∈ smallModuli Q L, ∀ a : ℕ, a.Coprime q →
      |psi X q a - (X:ℝ)/q.totient| ≤ B q)
    (hG : ∀ q ∈ largeModuli Q L, ∀ a : ℕ, a.Coprime q →
      |psi X q a - (X:ℝ)/q.totient| ≤ G q) :
    ∑ q ∈ Icc 1 (Q/4), worst X q ≤
      5*(∑ q ∈ smallModuli Q L, B q) + (∑ q ∈ largeModuli Q L, G q) +
        (Q:ℝ)*Real.log X := by
  classical
  let R := Icc 1 (Q/4)
  let S := R.filter Squarefree
  let N := R.filter (fun q => ¬ Squarefree q)
  let O := S.filter Odd
  let T := S.filter (fun q => ¬ Odd q)
  have hlog : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hBpos (q : ℕ) (hq : q ∈ smallModuli Q L) : 0 ≤ B q :=
    (abs_nonneg _).trans (hB q hq 1 (by simp))
  have hGpos (q : ℕ) (hq : q ∈ largeModuli Q L) : 0 ≤ G q :=
    (abs_nonneg _).trans (hG q hq 1 (by simp))
  have four_mem {r : ℕ} (ho : Odd r) (hs : Squarefree r) (hq : 4*r ≤ Q) :
      4*r ∈ smallModuli Q L := by
    obtain ⟨hns, hdiv⟩ := four_mul_square_divisors ho hs
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by obtain ⟨k, hk⟩ := ho; omega, hq⟩, hns⟩, ?_⟩
    rintro ⟨d, hd⟩
    obtain ⟨_, hdL, hdq⟩ := mem_filter.mp hd
    exact (not_lt_of_ge (le_trans (hdiv d hdq) hL)) hdL
  have odd_data {q : ℕ} (hq : q ∈ O) : Odd q ∧ 4*q ∈ smallModuli Q L := by
    obtain ⟨hs, ho⟩ := mem_filter.mp hq
    obtain ⟨hR, hsq⟩ := mem_filter.mp hs
    have hbound := (mem_Icc.mp hR).2
    exact ⟨ho, four_mem ho hsq (by omega)⟩
  have even_data {q : ℕ} (hq : q ∈ T) :
      ∃ r, q = 2*r ∧ 0 < r ∧ Odd r ∧ 4*r ∈ smallModuli Q L := by
    obtain ⟨hs, hodd⟩ := mem_filter.mp hq
    obtain ⟨hR, hsq⟩ := mem_filter.mp hs
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hR
    obtain ⟨r, hr⟩ := (Nat.not_odd_iff_even.mp hodd)
    have heq : q = 2*r := by omega
    rw [heq] at hsq
    have ho := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul hsq)
    exact ⟨r, heq, by omega, ho, four_mem ho hsq.of_mul_right (by omega)⟩
  have sumO : ∑ q ∈ O, worst X q ≤
      2*(∑ q ∈ smallModuli Q L, B q) + O.card*Real.log X := by
    apply sum_transferred (f := fun q => 4*q) (fun q hq => (odd_data hq).2)
      (by intro x y h; dsimp only at h; omega) hBpos
    intro q hq
    obtain ⟨ho, h4⟩ := odd_data hq
    exact worst_le (fun _ ha => odd_modulus_of_four_mul hX ho ha (hB _ h4))
  have sumT : ∑ q ∈ T, worst X q ≤
      2*(∑ q ∈ smallModuli Q L, B q) + T.card*(2*Real.log X) := by
    have maps (q : ℕ) (hq : q ∈ T) : 2*q ∈ smallModuli Q L := by
      obtain ⟨r, rfl, _, _, h4⟩ := even_data hq
      convert h4 using 1
      omega
    apply sum_transferred maps (by intro x y h; omega) hBpos
    intro q hq
    obtain ⟨r, rfl, hr, ho, h4⟩ := even_data hq
    apply worst_le
    intro a ha
    have h1 := twice_odd_modulus (X := X) hX ho ha
    have h2 := odd_modulus_of_four_mul hX ho (Nat.coprime_mul_iff_right.mp ha).2 (hB _ h4)
    have heq : 2*(2*r) = 4*r := by omega
    rw [heq]
    linarith
  have sumN : ∑ q ∈ N, worst X q ≤
      (∑ q ∈ smallModuli Q L, B q) + ∑ q ∈ largeModuli Q L, G q := by
    rw [← Finset.sum_filter_add_sum_filter_not N (fun q => ¬hasLargeSquare L q)]
    apply add_le_add
    · have maps (q : ℕ) (hq : q ∈ N.filter (fun q => ¬hasLargeSquare L q)) :
          q ∈ smallModuli Q L := by
        obtain ⟨hN, hno⟩ := mem_filter.mp hq
        obtain ⟨hR, hns⟩ := mem_filter.mp hN
        obtain ⟨hlo,hhi⟩ := mem_Icc.mp hR
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,by omega⟩, hns⟩,hno⟩
      exact (Finset.sum_le_sum (fun q hq => worst_le (hB q (maps q hq)))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg maps (fun q hq _ => hBpos q hq))
    · have maps (q : ℕ) (hq : q ∈ N.filter (fun q => ¬¬hasLargeSquare L q)) :
          q ∈ largeModuli Q L := by
        obtain ⟨hN, hbig⟩ := mem_filter.mp hq
        obtain ⟨hR, _⟩ := mem_filter.mp hN
        obtain ⟨hlo,hhi⟩ := mem_Icc.mp hR
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,by omega⟩,not_not.mp hbig⟩
      exact (Finset.sum_le_sum (fun q hq => worst_le (hG q (maps q hq)))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg maps (fun q hq _ => hGpos q hq))
  have splitR := Finset.sum_filter_add_sum_filter_not R Squarefree (worst X)
  have splitS := Finset.sum_filter_add_sum_filter_not S Odd (worst X)
  change (∑ q ∈ S, worst X q) + (∑ q ∈ N, worst X q) = _ at splitR
  change (∑ q ∈ O, worst X q) + (∑ q ∈ T, worst X q) = _ at splitS
  have hcS : S.card ≤ Q/4 := by
    have hc := Finset.card_filter_le R Squarefree
    simpa [S, R, Nat.card_Icc] using hc
  have hcO := (Finset.card_filter_le S Odd).trans hcS
  have hcT := (Finset.card_filter_le S (fun q => ¬Odd q)).trans hcS
  have hcount : O.card + 2*T.card ≤ Q := by
    change O.card ≤ Q/4 at hcO
    change T.card ≤ Q/4 at hcT
    omega
  have hcast : (O.card:ℝ) + 2*(T.card:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hcount
  have hcost := mul_le_mul_of_nonneg_right hcast hlog
  change ∑ q ∈ R, worst X q ≤ _
  linarith

/-- Specialization to the explicit large-square estimate proved by the companion task.
The large-square budget is given on all moduli up to X, as in its original statement. -/
theorem sum_worst_explicit_tail {X Q L : ℕ} (hX : 1 ≤ X) (hQ : Q ≤ X) (hL : 2 ≤ L)
    (B : ℕ → ℝ) (smallBudget : ℝ)
    (hB : ∀ q ∈ smallModuli Q L, ∀ a : ℕ, a.Coprime q →
      |psi X q a - (X:ℝ)/q.totient| ≤ B q)
    (hsmall : ∑ q ∈ smallModuli Q L, B q ≤ smallBudget)
    (hpoint : ∀ q ∈ Icc 1 X, ∀ a : ℕ,
      |psi X q a - (X:ℝ)/q.totient| ≤ 6*(X:ℝ)*Real.log X/q)
    (htail : ∑ q ∈ largeModuli X L, 6*(X:ℝ)*Real.log X/q ≤
      12*(X:ℝ)*(Real.log X)^2/L) :
    ∑ q ∈ Icc 1 (Q/4), worst X q ≤
      5*smallBudget + 12*(X:ℝ)*(Real.log X)^2/L + (Q:ℝ)*Real.log X := by
  classical
  let G := fun q : ℕ => 6*(X:ℝ)*Real.log X/q
  have inclusion : largeModuli Q L ⊆ largeModuli X L := by
    intro q hq
    obtain ⟨hI, hlarge⟩ := mem_filter.mp hq
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi.trans hQ⟩, hlarge⟩
  have hG (q : ℕ) (hq : q ∈ largeModuli Q L) (a : ℕ) (_ : a.Coprime q) :
      |psi X q a - (X:ℝ)/q.totient| ≤ G q :=
    hpoint q (mem_filter.mp (inclusion hq)).1 a
  have hGsum : ∑ q ∈ largeModuli Q L, G q ≤ ∑ q ∈ largeModuli X L, G q := by
    exact Finset.sum_le_sum_of_subset_of_nonneg inclusion (fun q hq _ =>
      (abs_nonneg _).trans (hpoint q (mem_filter.mp hq).1 1))
  have hbound := sum_worst_quarter hX hL B G hB hG
  have htail' : ∑ q ∈ largeModuli X L, G q ≤ 12*(X:ℝ)*(Real.log X)^2/L := htail
  linarith

end

end BVModulusLift
