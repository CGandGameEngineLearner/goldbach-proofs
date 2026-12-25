import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcStadiumClutchIfaces
import Conjectures.Bsd.UpperAbLedgerClutchBudget

/- Allocation retaining the tour slack for the two-color scalar bound behind
`ClutchGameSupply`.  The earlier allocation ansatz discarded the tour
`charge * peak^2` and `pulse * K * layoutBlemish` slack in the pay
inequalities.  Here a transfer `T i` relaxes each per-slot bank bound, paid
for by distributing the total transfer over the runs in proportion to the
tour slack discounted by `tag`; explicit scores then satisfy `LedgerCert`.
Consequently the scalar bound may add `charge * sum peak^2/tag +
K * layoutBlemish / 4`, a margin of at least `charge / 2`, materially
weakening the debit-versus-charge condition. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwTourSlackAllocationAux

lemma buy_pos (q : Strip) : 0 < buy q := by
  unfold buy Strip.s
  exact mul_pos (mul_pos q.weight (exp_pos _)) q.pos

lemma blemish_nonneg (q : Strip) : 0 ≤ blemish q := by
  unfold blemish hor invWidth Strip.s
  refine mul_nonneg (mul_nonneg q.amp_pos.le ?_) ?_
  · refine mul_nonneg q.amp_pos.le (sub_nonneg.mpr ?_)
    exact inv_anti₀ (exp_pos _) (exp_le_exp.mpr (by linarith [q.pos.le]))
  · exact Real.log_nonneg ((le_div_iff₀ q.pos).mpr (by linarith [q.short]))

lemma layoutBlemish_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ layoutBlemish L :=
  Finset.sum_nonneg fun i _ => blemish_nonneg _

lemma tag_pos (d : Recipe) (j : Run d) : 0 < tag d j := by
  unfold tag
  positivity

lemma load_nonneg (d : Recipe) (j : Run d) : 0 ≤ load d j := by
  unfold load
  exact div_nonneg (tag_pos d j).le (Nat.cast_nonneg _)

lemma peak_nonneg (d : Recipe) (j : Run d) : 0 ≤ peak d j := by
  unfold peak
  exact div_nonneg (by linarith [tag_pos d j]) (Nat.cast_nonneg _)

lemma runs (d : Recipe) :
    (∑ j : Run d, load d j ^ 2 / tag d j = wind d) ∧
    (∑ j : Run d, load d j / tag d j = 1) ∧
    wind d ≤ ∑ j : Run d, peak d j ^ 2 / tag d j ∧
    (∑ j : Run d, peak d j ^ 2 / tag d j) ≤ wind d * (1 + 30 / (d.N : ℝ)) ∧
    1 / 2 ≤ wind d ∧ wind d ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := Conjectures.Bsd.UpperAbLedgerClutchBudget.1 d
  refine ⟨h1, h3, ?_, h4, h2.1, h2.2.1⟩
  rw [← h1]
  apply Finset.sum_le_sum
  intro j _
  have hn : (0:ℝ) < d.N := by exact_mod_cast d.pos
  have hle : load d j ≤ peak d j := by
    unfold load peak
    apply div_le_div_of_nonneg_right _ hn.le
    linarith [tag_pos d j]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (load_nonneg d j) hle 2) (tag_pos d j).le

/-- The per-slot right-hand side of the allocation feasibility bound. -/
def allocRhs {I E : Type} (L : Layout I E) {r : ℝ} (G : Gear r) (K : ℝ)
    (i : I × Bool) : ℝ :=
  G.charge * rush L.d none +
    K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
    recipeEdge L.d G * (L.slot i).mass

lemma ledger_of_tour_alloc {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)
    (A T : I × Bool → ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hsum : ∑ i, A i = L.reward R χ - L.cover - K * layoutError L θ)
    (hper : ∀ i, wind L.d * A i ≤ allocRhs L G K i + T i)
    (hT : ∑ i, T i ≤ ∑ j : Run L.d,
      (G.charge * peak L.d j ^ 2 +
        (load L.d j / 4) * (K * layoutBlemish L)) / tag L.d j) :
    ∃ scores : I × Bool → Reg L.d → ℝ, LedgerCert L G R χ K scores := by
  classical
  set slack : Run L.d → ℝ := fun j =>
    G.charge * peak L.d j ^ 2 + (load L.d j / 4) * (K * layoutBlemish L)
    with hslackdef
  set w : Run L.d → ℝ := fun j => slack j / tag L.d j with hwdef
  set Wtot : ℝ := ∑ j : Run L.d, w j with hWdef
  have hcharge : 0 ≤ G.charge := G.charge_nonneg hr
  have hslack_nn : ∀ j, 0 ≤ slack j := by
    intro j
    rw [hslackdef]
    simp only []
    exact add_nonneg (mul_nonneg hcharge (sq_nonneg _))
      (mul_nonneg (div_nonneg (load_nonneg L.d j) (by norm_num))
        (mul_nonneg hK (layoutBlemish_nonneg L)))
  have hw_nn : ∀ j, 0 ≤ w j := fun j =>
    div_nonneg (hslack_nn j) (tag_pos L.d j).le
  have hW_nn : 0 ≤ Wtot := Finset.sum_nonneg fun j _ => hw_nn j
  have hT' : ∑ i, T i ≤ Wtot := hT
  set c : Run L.d → ℝ := fun j =>
    if Wtot = 0 then load L.d j ^ 2 / tag L.d j / wind L.d
    else w j / Wtot with hcdef
  have hwind_pos : 0 < wind L.d := by linarith [(runs L.d).2.2.2.2.1]
  have hc_sum : ∑ j : Run L.d, c j = 1 := by
    by_cases hW : Wtot = 0
    · have : ∀ j : Run L.d, c j = load L.d j ^ 2 / tag L.d j / wind L.d := by
        intro j
        rw [hcdef]
        simp only [hW, if_true]
      rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_div,
        (runs L.d).1]
      exact div_self hwind_pos.ne'
    · have : ∀ j : Run L.d, c j = w j / Wtot := by
        intro j
        rw [hcdef]
        simp only [hW, if_false]
      rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_div, ← hWdef]
      exact div_self hW
  have hc_nn : ∀ j, 0 ≤ c j := by
    intro j
    by_cases hW : Wtot = 0
    · have hj : c j = load L.d j ^ 2 / tag L.d j / wind L.d := by
        rw [hcdef]; simp only [hW, if_true]
      rw [hj]
      have htag := tag_pos L.d j
      positivity
    · have hj : c j = w j / Wtot := by
        rw [hcdef]; simp only [hW, if_false]
      rw [hj]
      exact div_nonneg (hw_nn j) hW_nn
  have hpay_slack : ∀ j : Run L.d, tag L.d j * (c j * ∑ i, T i) ≤ slack j := by
    intro j
    by_cases hW : Wtot = 0
    · have hsumT : ∑ i, T i ≤ 0 := by rw [hW] at hT'; exact hT'
      have hprod : tag L.d j * (c j * ∑ i, T i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (tag_pos L.d j).le
          (mul_nonpos_of_nonneg_of_nonpos (hc_nn j) hsumT)
      exact hprod.trans (hslack_nn j)
    · have hj : c j = w j / Wtot := by
        rw [hcdef]; simp only [hW, if_false]
      have htagc : tag L.d j * c j = slack j / Wtot := by
        rw [hj, hwdef]
        simp only []
        field_simp [(tag_pos L.d j).ne']
      calc tag L.d j * (c j * ∑ i, T i)
          = (slack j / Wtot) * ∑ i, T i := by
            rw [← mul_assoc, htagc]
        _ ≤ (slack j / Wtot) * Wtot :=
            mul_le_mul_of_nonneg_left hT'
              (div_nonneg (hslack_nn j) hW_nn)
        _ = slack j := div_mul_cancel₀ _ hW
  refine ⟨fun i j => match j with
    | none => wind L.d * A i / buy (L.slot i) - K * loss (L.slot i) L.d -
        T i / buy (L.slot i)
    | some j => -(load L.d j ^ 2 / tag L.d j) * (A i / buy (L.slot i)) +
        c j * (T i / buy (L.slot i)), ?_, ?_, ?_⟩
  · intro i
    have hbuy : buy (L.slot i) ≠ 0 := (buy_pos _).ne'
    have hwind : (∑ j : Run L.d, load L.d j ^ 2 / tag L.d j) = wind L.d :=
      (runs L.d).1
    rw [Fintype.sum_option]
    show -(wind L.d * A i / buy (L.slot i) - K * loss (L.slot i) L.d -
        T i / buy (L.slot i) +
      ∑ j : Run L.d, (-(load L.d j ^ 2 / tag L.d j) * (A i / buy (L.slot i)) +
        c j * (T i / buy (L.slot i)))) ≤ _
    have hsome : (∑ j : Run L.d,
        (-(load L.d j ^ 2 / tag L.d j) * (A i / buy (L.slot i)) +
          c j * (T i / buy (L.slot i)))) =
        -wind L.d * (A i / buy (L.slot i)) + T i / buy (L.slot i) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_neg_distrib, hwind, hc_sum, one_mul]
    rw [hsome]
    have heq : wind L.d * A i / buy (L.slot i) - K * loss (L.slot i) L.d -
        T i / buy (L.slot i) +
        (-wind L.d * (A i / buy (L.slot i)) + T i / buy (L.slot i)) =
        -K * loss (L.slot i) L.d := by
      field_simp
      ring
    rw [heq]
    simp
  · intro i
    have hbuy : buy (L.slot i) ≠ 0 := (buy_pos _).ne'
    show buy (L.slot i) *
        (wind L.d * A i / buy (L.slot i) - K * loss (L.slot i) L.d -
          T i / buy (L.slot i)) ≤ _
    have heq : buy (L.slot i) *
        (wind L.d * A i / buy (L.slot i) - K * loss (L.slot i) L.d -
          T i / buy (L.slot i)) =
        wind L.d * A i - K * (buy (L.slot i) * loss (L.slot i) L.d) - T i := by
      field_simp
    rw [heq]
    have h := hper i
    unfold allocRhs at h
    linarith only [h]
  · intro j
    have htag : tag L.d j ≠ 0 := (tag_pos L.d j).ne'
    have hsum' : (∑ i : I × Bool, buy (L.slot i) *
        (-(load L.d j ^ 2 / tag L.d j) * (A i / buy (L.slot i)) +
          c j * (T i / buy (L.slot i)))) =
        -(load L.d j ^ 2 / tag L.d j) * (∑ i, A i) + c j * (∑ i, T i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbuy : buy (L.slot i) ≠ 0 := (buy_pos _).ne'
      field_simp
    show tag L.d j * (∑ i : I × Bool, buy (L.slot i) *
        (-(load L.d j ^ 2 / tag L.d j) * (A i / buy (L.slot i)) +
          c j * (T i / buy (L.slot i)))) ≤ _
    rw [hsum', hsum]
    have hpulse : pulse L.d (some j) = load L.d j / 4 := rfl
    have hrush : rush L.d (some j) = peak L.d j ^ 2 := rfl
    rw [hpulse, hrush]
    have heq : tag L.d j *
        (-(load L.d j ^ 2 / tag L.d j) *
          (L.reward R χ - L.cover - K * layoutError L θ) +
          c j * ∑ i, T i) =
        load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ) +
          tag L.d j * (c j * ∑ i, T i) := by
      field_simp
      ring
    rw [heq]
    have h := hpay_slack j
    rw [hslackdef] at h
    simp only [] at h
    linarith only [h]

lemma tour_margin_eq {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) {r : ℝ} (G : Gear r) (K : ℝ) :
    (∑ j : Run L.d, (G.charge * peak L.d j ^ 2 +
        (load L.d j / 4) * (K * layoutBlemish L)) / tag L.d j) =
      G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
        K * layoutBlemish L / 4 := by
  have hsplit : ∀ j : Run L.d,
      (G.charge * peak L.d j ^ 2 +
        (load L.d j / 4) * (K * layoutBlemish L)) / tag L.d j =
      G.charge * (peak L.d j ^ 2 / tag L.d j) +
        (K * layoutBlemish L / 4) * (load L.d j / tag L.d j) := by
    intro j
    field_simp [(tag_pos L.d j).ne']
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, (runs L.d).2.1, mul_one]

end ClosureHwTourSlackAllocationAux

open ClosureHwTourSlackAllocationAux in
theorem Conjectures.Bsd.ClosureHwTourSlackAllocation : (∀ (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.load d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag d j = Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind d) ∧ (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.load d j / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag d j = 1) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind d ≤ ∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag d j ∧ (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag d j) ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind d * (1 + 30 / (d.N : ℝ)) ∧ 1 / 2 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind d ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind d ≤ 1) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (K : ℝ) (A T : I × Bool → ℝ), 0 < r → 0 ≤ K → (∑ i, A i = L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) → (∀ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * A i ≤ (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) + T i) → (∑ i, T i) ≤ (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 + (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.load L.d j / 4) * (K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L)) / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) → ∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I] {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (K : ℝ), 0 < r → 0 ≤ K → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) → (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ G.charge / 2 ≤ G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) := by
  refine ⟨fun d => runs d, ?_, ?_⟩
  · intro I E _ _ L r S θ G R χ K A T hr hK hsum hper hT
    exact ledger_of_tour_alloc L G R χ K A T hr hK hsum hper hT
  · intro I E _ _ L _ r S θ G R χ K hr hK hscalar
    classical
    have hcharge : 0 ≤ G.charge := G.charge_nonneg hr
    have hwind_pos : 0 < wind L.d := by linarith [(runs L.d).2.2.2.2.1]
    have hmargin : G.charge / 2 ≤
        G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
          K * layoutBlemish L / 4 := by
      have hpeak : (1:ℝ) / 2 ≤ ∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j :=
        (runs L.d).2.2.2.2.1.trans (runs L.d).2.2.1
      have h1 : G.charge / 2 ≤
          G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) := by
        have := mul_le_mul_of_nonneg_left hpeak hcharge
        linarith only [this]
      have h2 : 0 ≤ K * layoutBlemish L / 4 :=
        div_nonneg (mul_nonneg hK (layoutBlemish_nonneg L)) (by norm_num)
      linarith only [h1, h2, layoutBlemish_nonneg L, hK]
    refine ⟨?_, hmargin⟩
    obtain ⟨i₀⟩ := ‹Nonempty I›
    set i₁ : I × Bool := (i₀, false) with hi₁
    set SlackTot : ℝ :=
      G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
        K * layoutBlemish L / 4 with hSlackdef
    set T : I × Bool → ℝ := fun i => if i = i₁ then SlackTot else 0 with hTdef
    set slackA : ℝ := ((∑ i, allocRhs L G K i) + SlackTot -
      wind L.d * (L.reward R χ - L.cover - K * layoutError L θ)) / wind L.d
      with hslackAdef
    have hscalar' : wind L.d * (L.reward R χ - L.cover -
        K * layoutError L θ) ≤ (∑ i, allocRhs L G K i) + SlackTot := hscalar
    have hslackA_nn : 0 ≤ slackA :=
      div_nonneg (by linarith only [hscalar']) hwind_pos.le
    refine ledger_of_tour_alloc L G R χ K
      (fun i => (allocRhs L G K i + T i) / wind L.d -
        (if i = i₁ then slackA else 0)) T hr hK ?_ ?_ ?_
    · rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ i₁ (fun _ => SlackTot),
        Finset.sum_ite_eq' Finset.univ i₁ (fun _ => slackA)]
      simp only [Finset.mem_univ, if_true]
      rw [hslackAdef]
      field_simp
      ring
    · intro i
      have heq : wind L.d * ((allocRhs L G K i + T i) / wind L.d -
          (if i = i₁ then slackA else 0)) =
          allocRhs L G K i + T i -
            wind L.d * (if i = i₁ then slackA else 0) := by
        field_simp
      rw [heq]
      have hterm : 0 ≤ wind L.d * (if i = i₁ then slackA else 0) := by
        split
        · exact mul_nonneg hwind_pos.le hslackA_nn
        · simp
      linarith only [hterm]
    · rw [tour_margin_eq]
      have hsumT : ∑ i, T i = SlackTot := by
        rw [hTdef]
        simp only []
        rw [Finset.sum_ite_eq' Finset.univ i₁ (fun _ => SlackTot)]
        simp
      rw [hsumT, hSlackdef]
