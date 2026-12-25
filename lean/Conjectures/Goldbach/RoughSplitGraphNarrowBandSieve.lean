import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Zero-Fraction Split-Graph Narrow-Band Sieve
-/

open scoped ArithmeticFunction

private lemma split_pair_card {k : ℕ} (t : Fin k → ℝ) (qCut cQI : ℝ)
    (hqc : 2 * qCut ≤ cQI) :
    letI := Classical.propDecidable
    let Q : Finset (Fin k) := Finset.univ.filter (fun i => t i < qCut)
    let I : Finset (Fin k) := Finset.univ.filter (fun i => qCut ≤ t i)
    let dU : Fin k → ℕ := fun u => (Q.filter (fun v => t v + t u < cQI)).card
    let E : Finset (Fin k × Fin k) :=
      Finset.univ.filter (fun p => p.1 < p.2 ∧ min (t p.1) (t p.2) < qCut ∧ t p.1 + t p.2 < cQI)
    E.card = Q.card.choose 2 + ∑ u ∈ I, dU u := by
  classical
  intro Q I dU E
  let Eset : Finset (Finset (Fin k)) :=
    Finset.univ.filter (fun s : Finset (Fin k) =>
      s.card = 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → min (t x) (t y) < qCut ∧ t x + t y < cQI)
  have hE_eq : E.card = Eset.card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin k))) ?_ ?_ ?_
    · intro p hp
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.card_pair hp.1.ne, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨hp.2.1, hp.2.2⟩
      · exact ⟨by simpa [min_comm] using hp.2.1, by linarith [hp.2.2]⟩
      · exact (hxy rfl).elim
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      dsimp only at *
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hp₁.1.ne rfl).elim
      · rfl
      · exact (not_lt_of_gt hp₁.1 hp₂.1).elim
      · exact (hp₁.1.ne rfl).elim
    · intro s hs
      simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases Finset.card_eq_two.mp hs.1 with ⟨x, y, hxy, rfl⟩
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · refine ⟨(x, y), ?_, rfl⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt, hs.2 x (by simp) y (by simp) hxy⟩
      · refine ⟨(y, x), ?_, by ext z; simp [or_comm]⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hgt, hs.2 y (by simp) x (by simp) hxy.symm⟩
  let E_Q : Finset (Finset (Fin k)) := Q.powersetCard 2
  let E_I : Finset (Finset (Fin k)) :=
    I.biUnion (fun u => (Q.filter (fun v => t v + t u < cQI)).image (fun v => ({v, u} : Finset (Fin k))))
  have hpart : Eset = E_Q ∪ E_I := by
    ext s
    simp only [Eset, E_Q, E_I, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hc, hedge⟩
      rcases Finset.card_eq_two.mp hc with ⟨x, y, hxy, rfl⟩
      have hxyE := hedge x (by simp) y (by simp) hxy
      by_cases hx : t x < qCut <;> by_cases hy : t y < qCut
      · left
        refine ⟨?_, hc⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [Q, hx, hy]
      · right
        refine ⟨y, by simp [I, le_of_not_gt hy], x, ?_, rfl⟩
        exact ⟨by simp [Q, hx], hxyE.2⟩
      · right
        refine ⟨x, by simp [I, le_of_not_gt hx], y, ?_, by ext z; simp [or_comm]⟩
        exact ⟨by simp [Q, hy], by linarith [hxyE.2]⟩
      · exfalso
        have : qCut ≤ min (t x) (t y) := le_min (le_of_not_gt hx) (le_of_not_gt hy)
        linarith [hxyE.1]
    · rintro (⟨hsub, hc⟩ | ⟨u, hu, v, ⟨hv, hsum⟩, rfl⟩)
      · refine ⟨hc, ?_⟩
        intro x hx y hy _
        have hxQ : t x < qCut := (Finset.mem_filter.mp (hsub hx)).2
        have hyQ : t y < qCut := (Finset.mem_filter.mp (hsub hy)).2
        exact ⟨lt_of_le_of_lt (min_le_left _ _) hxQ, by linarith⟩
      · have huI : qCut ≤ t u := (Finset.mem_filter.mp hu).2
        have hvQ : t v < qCut := (Finset.mem_filter.mp hv).2
        have hvu : v ≠ u := fun h => by linarith [h ▸ hvQ]
        refine ⟨Finset.card_pair hvu, ?_⟩
        intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact ⟨lt_of_le_of_lt (min_le_left _ _) hvQ, hsum⟩
        · exact ⟨lt_of_le_of_lt (min_le_right _ _) hvQ, by linarith⟩
        · exact (hxy rfl).elim
  have hdisj : Disjoint E_Q E_I := by
    rw [Finset.disjoint_left]
    intro s hsQ hsI
    simp only [E_Q, Finset.mem_powersetCard] at hsQ
    simp only [E_I, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hsI
    rcases hsI with ⟨u, hu, v, _, rfl⟩
    have huQ := (Finset.mem_filter.mp (hsQ.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))).2
    have huI := (Finset.mem_filter.mp hu).2
    linarith
  have hEI_card : E_I.card = ∑ u ∈ I, dU u := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.card_image_of_injOn]
      intro v₁ hv₁ v₂ hv₂ heq
      have huI : qCut ≤ t u := (Finset.mem_filter.mp hu).2
      have hv₁Q : t v₁ < qCut := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
      have hmem : v₁ ∈ ({v₂, u} : Finset (Fin k)) := by
        change ({v₁, u} : Finset (Fin k)) = {v₂, u} at heq
        rw [← heq]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · linarith
    · intro u₁ hu₁ u₂ hu₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_image, Finset.mem_filter] at hs₁ hs₂
      rcases hs₁ with ⟨v₁, ⟨hv₁, _⟩, rfl⟩
      rcases hs₂ with ⟨v₂, ⟨hv₂, _⟩, heq⟩
      have hu₁I : qCut ≤ t u₁ := (Finset.mem_filter.mp hu₁).2
      have hv₂Q : t v₂ < qCut := (Finset.mem_filter.mp hv₂).2
      have hmem : u₁ ∈ ({v₂, u₂} : Finset (Fin k)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · linarith
      · exact hne rfl
  rw [hE_eq, hpart, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, hEI_card]

private lemma split_triple_card {k : ℕ} (t : Fin k → ℝ) (qCut cQI : ℝ)
    (hqc : 2 * qCut ≤ cQI) :
    letI := Classical.propDecidable
    let Q : Finset (Fin k) := Finset.univ.filter (fun i => t i < qCut)
    let I : Finset (Fin k) := Finset.univ.filter (fun i => qCut ≤ t i)
    let dU : Fin k → ℕ := fun u => (Q.filter (fun v => t v + t u < cQI)).card
    let T : Finset (Fin k × Fin k × Fin k) :=
      Finset.univ.filter (fun tr =>
        tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
        min (t tr.1) (t tr.2.1) < qCut ∧ t tr.1 + t tr.2.1 < cQI ∧
        min (t tr.1) (t tr.2.2) < qCut ∧ t tr.1 + t tr.2.2 < cQI ∧
        min (t tr.2.1) (t tr.2.2) < qCut ∧ t tr.2.1 + t tr.2.2 < cQI)
    T.card = Q.card.choose 3 + ∑ u ∈ I, (dU u).choose 2 := by
  classical
  intro Q I dU T
  let Tset : Finset (Finset (Fin k)) :=
    Finset.univ.filter (fun s : Finset (Fin k) =>
      s.card = 3 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → min (t x) (t y) < qCut ∧ t x + t y < cQI)
  have hT_eq : T.card = Tset.card := by
    refine Finset.card_bij (fun tr _ => ({tr.1, tr.2.1, tr.2.2} : Finset (Fin k))) ?_ ?_ ?_
    · intro tr htr
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at htr
      rcases htr with ⟨h12, h23, m12, s12, m13, s13, m23, s23⟩
      have h13 : tr.1 < tr.2.2 := lt_trans h12 h23
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard : ({tr.1, tr.2.1, tr.2.2} : Finset (Fin k)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23.ne]
        simp [h12.ne, h13.ne]
      refine ⟨hcard, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨m12, s12⟩
      · exact ⟨m13, s13⟩
      · exact ⟨by simpa [min_comm] using m12, by linarith⟩
      · exact (hxy rfl).elim
      · exact ⟨m23, s23⟩
      · exact ⟨by simpa [min_comm] using m13, by linarith⟩
      · exact ⟨by simpa [min_comm] using m23, by linarith⟩
      · exact (hxy rfl).elim
    · intro tr₁ htr₁ tr₂ htr₂ heq
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at htr₁ htr₂
      rcases tr₁ with ⟨a₁, b₁, c₁⟩
      rcases tr₂ with ⟨a₂, b₂, c₂⟩
      dsimp only at *
      have h13₁ : a₁ < c₁ := lt_trans htr₁.1 htr₁.2.1
      have h13₂ : a₂ < c₂ := lt_trans htr₂.1 htr₂.2.1
      have ha₁ : a₁ ∈ ({a₂, b₂, c₂} : Finset (Fin k)) := heq ▸ by simp
      have ha₂ : a₂ ∈ ({a₁, b₁, c₁} : Finset (Fin k)) := heq.symm ▸ by simp
      have hA : a₁ = a₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
        omega
      subst hA
      have hc₁ : c₁ ∈ ({a₁, b₂, c₂} : Finset (Fin k)) := heq ▸ by simp
      have hc₂ : c₂ ∈ ({a₁, b₁, c₁} : Finset (Fin k)) := heq.symm ▸ by simp
      have hC : c₁ = c₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
        omega
      subst hC
      have hb₁ : b₁ ∈ ({a₁, b₂, c₁} : Finset (Fin k)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁
      have hB : b₁ = b₂ := by omega
      subst hB
      rfl
    · intro s hs
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases Finset.card_eq_three.mp hs.1 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      let a := min x (min y z)
      let c := max x (max y z)
      have hall : ∃ p q r : Fin k, p < q ∧ q < r ∧
          ({p, q, r} : Finset (Fin k)) = {x, y, z} := by
        rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
        rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
        rcases lt_or_gt_of_ne hxz with h3 | h3
        · exact ⟨x, y, z, h1, h2, rfl⟩
        · omega
        · exact ⟨x, z, y, h3, h2, by ext w; simp [or_comm]⟩
        · exact ⟨z, x, y, h3, h1, by ext w; simp [or_left_comm, or_comm]⟩
        · exact ⟨y, x, z, h1, h3, by ext w; simp [or_left_comm]⟩
        · exact ⟨y, z, x, h2, h3, by ext w; simp [or_left_comm, or_comm]⟩
        · omega
        · exact ⟨z, y, x, h2, h1, by ext w; simp [or_comm, or_left_comm]⟩
      rcases hall with ⟨p, q, r, hpq, hqr, hpeq⟩
      have hpr : p < r := lt_trans hpq hqr
      refine ⟨(p, q, r), ?_, hpeq⟩
      have hs' : ∀ u ∈ ({p, q, r} : Finset (Fin k)), ∀ v ∈ ({p, q, r} : Finset (Fin k)),
          u ≠ v → min (t u) (t v) < qCut ∧ t u + t v < cQI := by
        rw [hpeq]; exact hs.2
      have h12 := hs' p (by simp) q (by simp) hpq.ne
      have h13 := hs' p (by simp) r (by simp) hpr.ne
      have h23 := hs' q (by simp) r (by simp) hqr.ne
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpq, hqr, h12.1, h12.2, h13.1, h13.2, h23.1, h23.2⟩
  let T_Q : Finset (Finset (Fin k)) := Q.powersetCard 3
  let T_I : Finset (Finset (Fin k)) :=
    I.biUnion (fun u => ((Q.filter (fun v => t v + t u < cQI)).powersetCard 2).image (fun p => insert u p))
  have hpart : Tset = T_Q ∪ T_I := by
    ext s
    simp only [Tset, T_Q, T_I, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hc, hedge⟩
      by_cases hsubQ : s ⊆ Q
      · left; exact ⟨hsubQ, hc⟩
      · right
        obtain ⟨u, hus, huQ⟩ := Finset.not_subset.mp hsubQ
        have huI : qCut ≤ t u := by
          by_contra hlt; exact huQ (by simp [Q, lt_of_not_ge hlt])
        refine ⟨u, by simp [I, huI], s.erase u, ⟨?_, ?_⟩, Finset.insert_erase hus⟩
        · intro v hv
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          have hvs : v ∈ s := (Finset.mem_erase.mp hv).2
          have hvuE := hedge v hvs u hus hvu
          have hvQ : t v < qCut := by
            by_contra hge
            have : qCut ≤ min (t v) (t u) := le_min (le_of_not_gt hge) huI
            linarith [hvuE.1]
          exact Finset.mem_filter.mpr ⟨by simp [Q, hvQ], hvuE.2⟩
        · rw [Finset.card_erase_of_mem hus, hc]
    · rintro (⟨hsub, hc⟩ | ⟨u, hu, p, ⟨hp, hpc⟩, rfl⟩)
      · refine ⟨hc, ?_⟩
        intro x hx y hy _
        have hxQ : t x < qCut := (Finset.mem_filter.mp (hsub hx)).2
        have hyQ : t y < qCut := (Finset.mem_filter.mp (hsub hy)).2
        exact ⟨lt_of_le_of_lt (min_le_left _ _) hxQ, by linarith⟩
      · have huI : qCut ≤ t u := (Finset.mem_filter.mp hu).2
        have hu_not_p : u ∉ p := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp (hp h)).1).2
          linarith
        refine ⟨by rw [Finset.card_insert_of_notMem hu_not_p, hpc], ?_⟩
        intro x hx y hy hxy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hxp <;> rcases hy with rfl | hyp
        · exact (hxy rfl).elim
        · have hyf := Finset.mem_filter.mp (hp hyp)
          have hyQ := (Finset.mem_filter.mp hyf.1).2
          exact ⟨lt_of_le_of_lt (min_le_right _ _) hyQ, by linarith [hyf.2]⟩
        · have hxf := Finset.mem_filter.mp (hp hxp)
          have hxQ := (Finset.mem_filter.mp hxf.1).2
          exact ⟨lt_of_le_of_lt (min_le_left _ _) hxQ, hxf.2⟩
        · have hxQ := (Finset.mem_filter.mp (Finset.mem_filter.mp (hp hxp)).1).2
          have hyQ := (Finset.mem_filter.mp (Finset.mem_filter.mp (hp hyp)).1).2
          exact ⟨lt_of_le_of_lt (min_le_left _ _) hxQ, by linarith⟩
  have hdisj : Disjoint T_Q T_I := by
    rw [Finset.disjoint_left]
    intro s hsQ hsI
    simp only [T_Q, Finset.mem_powersetCard] at hsQ
    simp only [T_I, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard] at hsI
    rcases hsI with ⟨u, hu, p, _, rfl⟩
    have huQ := (Finset.mem_filter.mp (hsQ.1 (Finset.mem_insert_self u p))).2
    have huI := (Finset.mem_filter.mp hu).2
    linarith
  have hTI_card : T_I.card = ∑ u ∈ I, (dU u).choose 2 := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_powersetCard 2 _
      · intro p₁ hp₁ p₂ hp₂ heq
        have huI : qCut ≤ t u := (Finset.mem_filter.mp hu).2
        have h1 : u ∉ p₁ := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hp₁).1 h)).1).2
          linarith
        have h2 : u ∉ p₂ := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hp₂).1 h)).1).2
          linarith
        have := congr_arg (fun s => s.erase u) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro u₁ hu₁ u₂ hu₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_image, Finset.mem_powersetCard] at hs₁ hs₂
      rcases hs₁ with ⟨p₁, hp₁, rfl⟩
      rcases hs₂ with ⟨p₂, hp₂, heq⟩
      have hu₁I : qCut ≤ t u₁ := (Finset.mem_filter.mp hu₁).2
      have hmem : u₁ ∈ insert u₂ p₂ := heq ▸ Finset.mem_insert_self u₁ p₁
      simp only [Finset.mem_insert] at hmem
      rcases hmem with rfl | hp
      · exact hne rfl
      · have := (Finset.mem_filter.mp (Finset.mem_filter.mp (hp₂.1 hp)).1).2
        linarith
  rw [hT_eq, hpart, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, hTI_card]

private lemma choose_id_Q (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℤ) - (q : ℤ) + (Nat.choose q 2 : ℤ) - (Nat.choose q 3 : ℤ) =
      -(Nat.choose (q - 1) 3 : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have h2 : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have h3 : Nat.choose (n + 1) 3 = Nat.choose n 3 + Nat.choose n 2 := by
    rw [Nat.choose_succ_succ]; ring
  change (1 : ℤ) - ((n + 1 : ℕ) : ℤ) + (Nat.choose (n + 1) 2 : ℤ) - (Nat.choose (n + 1) 3 : ℤ) =
    -(Nat.choose n 3 : ℤ)
  rw [h2, h3]; push_cast; ring

private lemma choose_id_I (d : ℕ) (hd : 1 ≤ d) :
    (d : ℤ) - (Nat.choose d 2 : ℤ) - 1 = -(Nat.choose (d - 1) 2 : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h2 : Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  change ((m + 1 : ℕ) : ℤ) - (Nat.choose (m + 1) 2 : ℤ) - 1 = -(Nat.choose m 2 : ℤ)
  rw [h2]; push_cast; ring

private lemma part1_split_graph : (by
  classical
  exact
    ∀ (k : ℕ) (t : Fin k → ℝ) (qCut cQI : ℝ), 1 ≤ k → 2 * qCut ≤ cQI →
      let Q : Finset (Fin k) := Finset.univ.filter (fun i => t i < qCut)
      let I : Finset (Fin k) := Finset.univ.filter (fun i => qCut ≤ t i)
      let dU : Fin k → ℕ := fun u => (Q.filter (fun v => t v + t u < cQI)).card
      let E : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p => p.1 < p.2 ∧ min (t p.1) (t p.2) < qCut ∧ t p.1 + t p.2 < cQI)
      let T : Finset (Fin k × Fin k × Fin k) :=
        Finset.univ.filter (fun tr =>
          tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
          min (t tr.1) (t tr.2.1) < qCut ∧ t tr.1 + t tr.2.1 < cQI ∧
          min (t tr.1) (t tr.2.2) < qCut ∧ t tr.1 + t tr.2.2 < cQI ∧
          min (t tr.2.1) (t tr.2.2) < qCut ∧ t tr.2.1 + t tr.2.2 < cQI)
      ((1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) =
        if Q.card = 0 then (1 : ℤ) - (k : ℤ)
        else -((Nat.choose (Q.card - 1) 3 : ℤ) +
          ((I.filter (fun u => dU u = 0)).card : ℤ) +
          ∑ u ∈ I.filter (fun u => 1 ≤ dU u), (Nat.choose (dU u - 1) 2 : ℤ))) ∧
      ((1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) ≤ 0)) := by
  classical
  intro k t qCut cQI hk hqc Q I dU E T
  have hE := split_pair_card t qCut cQI hqc
  have hT := split_triple_card t qCut cQI hqc
  have hQI : Q.card + I.card = k := by
    have hdisj : Disjoint Q I := by
      rw [Finset.disjoint_left]
      intro i hiQ hiI
      exact absurd (Finset.mem_filter.mp hiQ).2 (not_lt_of_ge (Finset.mem_filter.mp hiI).2)
    have hunion : Q ∪ I = Finset.univ := by
      ext i; simp only [Q, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => lt_or_ge (t i) qCut⟩
    calc Q.card + I.card = (Q ∪ I).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (Finset.univ : Finset (Fin k)).card := by rw [hunion]
      _ = k := by simp
  have hid :
      (1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) =
        if Q.card = 0 then (1 : ℤ) - (k : ℤ)
        else -((Nat.choose (Q.card - 1) 3 : ℤ) +
          ((I.filter (fun u => dU u = 0)).card : ℤ) +
          ∑ u ∈ I.filter (fun u => 1 ≤ dU u), (Nat.choose (dU u - 1) 2 : ℤ)) := by
    have hE_nat : E.card = Q.card.choose 2 + ∑ u ∈ I, dU u := by convert hE
    have hT_nat : T.card = Q.card.choose 3 + ∑ u ∈ I, (dU u).choose 2 := by convert hT
    have hE' : (E.card : ℤ) = (Nat.choose Q.card 2 : ℤ) + ∑ u ∈ I, (dU u : ℤ) := by
      exact_mod_cast hE_nat
    have hT' : (T.card : ℤ) = (Nat.choose Q.card 3 : ℤ) + ∑ u ∈ I, (Nat.choose (dU u) 2 : ℤ) := by
      exact_mod_cast hT_nat
    have hQI' : (k : ℤ) = (Q.card : ℤ) + (I.card : ℤ) := by exact_mod_cast hQI.symm
    by_cases hQ0 : Q.card = 0
    · simp only [hQ0, ↓reduceIte]
      have hQempty : Q = ∅ := Finset.card_eq_zero.mp hQ0
      have hd0 : ∀ u, dU u = 0 := fun u => by simp [dU, hQempty]
      simp [hE', hT', hQ0, hd0]
    · simp only [hQ0, ↓reduceIte]
      have hQ1 : 1 ≤ Q.card := Nat.one_le_iff_ne_zero.mpr hQ0
      have hIcard : (I.card : ℤ) = ∑ _u ∈ I, (1 : ℤ) := by simp
      have hsum_split :
          ∑ u ∈ I, ((dU u : ℤ) - (Nat.choose (dU u) 2 : ℤ) - 1) =
            -(((I.filter (fun u => dU u = 0)).card : ℤ) +
              ∑ u ∈ I.filter (fun u => 1 ≤ dU u), (Nat.choose (dU u - 1) 2 : ℤ)) := by
        have hpart := Finset.sum_filter_add_sum_filter_not I (fun u => dU u = 0)
          (fun u => (dU u : ℤ) - (Nat.choose (dU u) 2 : ℤ) - 1)
        rw [← hpart]
        have hs0 : ∑ u ∈ I.filter (fun u => dU u = 0),
            ((dU u : ℤ) - (Nat.choose (dU u) 2 : ℤ) - 1) =
            -((I.filter (fun u => dU u = 0)).card : ℤ) := by
          have : ∑ u ∈ I.filter (fun u => dU u = 0),
              ((dU u : ℤ) - (Nat.choose (dU u) 2 : ℤ) - 1) =
              ∑ _u ∈ I.filter (fun u => dU u = 0), (-1 : ℤ) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have := (Finset.mem_filter.mp hu).2
            simp [this]
          rw [this]; simp
        have hs1_eq : I.filter (fun u => ¬ dU u = 0) = I.filter (fun u => 1 ≤ dU u) := by
          ext u; simp [Nat.one_le_iff_ne_zero]
        have hs1 : ∑ u ∈ I.filter (fun u => 1 ≤ dU u),
            ((dU u : ℤ) - (Nat.choose (dU u) 2 : ℤ) - 1) =
            -(∑ u ∈ I.filter (fun u => 1 ≤ dU u), (Nat.choose (dU u - 1) 2 : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u hu => choose_id_I (dU u) (Finset.mem_filter.mp hu).2
        rw [hs0, hs1_eq, hs1]; ring
      have hQid := choose_id_Q Q.card hQ1
      calc (1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ)
          = ((1 : ℤ) - (Q.card : ℤ) + (Nat.choose Q.card 2 : ℤ) - (Nat.choose Q.card 3 : ℤ)) +
            ∑ u ∈ I, ((dU u : ℤ) - (Nat.choose (dU u) 2 : ℤ) - 1) := by
              rw [hE', hT', hQI', hIcard]
              simp only [Finset.sum_sub_distrib]
              ring
        _ = -(Nat.choose (Q.card - 1) 3 : ℤ) +
            -(((I.filter (fun u => dU u = 0)).card : ℤ) +
              ∑ u ∈ I.filter (fun u => 1 ≤ dU u), (Nat.choose (dU u - 1) 2 : ℤ)) := by
              rw [hQid, hsum_split]
        _ = _ := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  split_ifs
  · omega
  · have h1 : (0 : ℤ) ≤ (Nat.choose (Q.card - 1) 3 : ℤ) := Nat.cast_nonneg _
    have h2 : (0 : ℤ) ≤ ((I.filter (fun u => dU u = 0)).card : ℤ) := Nat.cast_nonneg _
    have h3 : (0 : ℤ) ≤ ∑ u ∈ I.filter (fun u => 1 ≤ dU u), (Nat.choose (dU u - 1) 2 : ℤ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith

-- Part 2 helpers

private lemma sum_moebius_divisors_eq_ite (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have hz : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
      if n = 1 then 1 else 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have hz' : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
    rw [← hz, ArithmeticFunction.coe_mul_zeta_apply]
  exact_mod_cast hz'

private lemma moebius_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ArithmeticFunction.moebius (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs q hq
      exact (Nat.coprime_primes hpp hqp).mpr fun heq => hp (heq ▸ hq)
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hpp, ih hs, pow_succ']

private lemma prod_primes_primeFactors (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hprod_ne,
      hpp.primeFactors, ih hs]
    simp

private lemma prod_primes_squarefree (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hpp (hs q hq)).mpr fun heq => hp (heq ▸ hq)
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih hs⟩

private lemma no_mid_divisor {m d : ℕ} {A : ℝ}
    (hno : ¬ ∃ u v : ℕ, u * v = m ∧ A ≤ (u : ℝ) ∧ A ≤ (v : ℝ))
    (hA : 0 < A) (hd : d ∣ m) (hle : (d : ℝ) * A ≤ (m : ℝ)) :
    (d : ℝ) < A := by
  by_contra hge
  push Not at hge
  rcases hd with ⟨v, hv⟩
  have hmul : d * v = m := hv.symm
  have hd_pos : 0 < (d : ℝ) := lt_of_lt_of_le hA hge
  have hv_ge : A ≤ (v : ℝ) := by
    have hm_eq : (m : ℝ) = (d : ℝ) * (v : ℝ) := by exact_mod_cast hv
    nlinarith
  exact hno ⟨d, v, hmul, hge, hv_ge⟩

private lemma split_factor_smooth_rough (m : ℕ) (hm : m ≠ 0) (Z : ℝ) :
    letI := Classical.propDecidable
    let ms : ℕ := ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) < Z), p ^ m.factorization p
    let mr : ℕ := ∏ p ∈ m.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ)), p ^ m.factorization p
    ms * mr = m ∧ Nat.Coprime ms mr ∧
    (∀ p ∈ ms.primeFactors, (p : ℝ) < Z) ∧
    (∀ p ∈ mr.primeFactors, Z ≤ (p : ℝ)) := by
  classical
  intro ms mr
  have hprod : ms * mr = m := by
    have hunion : m.primeFactors.filter (fun p : ℕ => (p : ℝ) < Z) ∪
        m.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ)) = m.primeFactors := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim (·.1) (·.1), fun hp => (lt_or_ge (p : ℝ) Z).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩)⟩
    have hdisj : Disjoint (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < Z))
        (m.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ))) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    dsimp only [ms, mr]
    rw [← Finset.prod_union hdisj, hunion]
    exact (Nat.prod_primeFactors_pow_factorization hm).symm
  have hprime_dvd_prod : ∀ {p : ℕ} {S : Finset ℕ} {e : ℕ → ℕ}, p.Prime →
      p ∣ ∏ q ∈ S, q ^ e q → ∃ q ∈ S, p ∣ q := by
    intro p S e hpp hdvd
    induction S using Finset.induction_on with
    | empty => simp at hdvd; exact absurd hdvd hpp.ne_one
    | @insert q s hq ih =>
      rw [Finset.prod_insert hq] at hdvd
      rcases hpp.dvd_mul.mp hdvd with h1 | h2
      · exact ⟨q, Finset.mem_insert_self q s, hpp.dvd_of_dvd_pow h1⟩
      · obtain ⟨r, hr, hpr⟩ := ih h2
        exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
  have hms_ne : ms ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hm)
  have hmr_ne : mr ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hm)
  have hms_pf : ∀ p ∈ ms.primeFactors, (p : ℝ) < Z := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ ms := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpd⟩ := hprime_dvd_prod hpp hdvd
    have heq : p = q := by
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpd
    exact heq ▸ (Finset.mem_filter.mp hq).2
  have hmr_pf : ∀ p ∈ mr.primeFactors, Z ≤ (p : ℝ) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ mr := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpd⟩ := hprime_dvd_prod hpp hdvd
    have heq : p = q := by
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpd
    exact heq ▸ (Finset.mem_filter.mp hq).2
  have hcop : Nat.Coprime ms mr := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : p ∈ ms.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpd (Nat.gcd_dvd_left ms mr), hms_ne⟩
    have h2 : p ∈ mr.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpd (Nat.gcd_dvd_right ms mr), hmr_ne⟩
    linarith [hms_pf p h1, hmr_pf p h2]
  exact ⟨hprod, hcop, hms_pf, hmr_pf⟩

private lemma part2_smooth_zero {X a qCut : ℝ} {m : ℕ}
    (hX : 1 < X) (ha0 : 0 < a) (ha1 : a < 1) (hXm : X ≤ (m : ℝ))
    (hno : ¬ ∃ u v : ℕ, u * v = m ∧ X ^ (a / 2) ≤ (u : ℝ) ∧ X ^ (a / 2) ≤ (v : ℝ))
    (hsmooth : ∃ p ∈ m.primeFactors, (p : ℝ) < X ^ (1 - a)) :
    letI := Classical.propDecidable
    let A : ℝ := X ^ (a / 2)
    let Z : ℝ := X ^ (1 - a)
    let Qcut : ℝ := X ^ (qCut / 2)
    let Cqi : ℝ := X ^ ((2 - a - qCut) / 2)
    let roughP : ℕ → Finset ℕ := fun d => d.primeFactors.filter (fun p => Z ≤ (p : ℝ))
    let dZ : ℕ → ℕ := fun d => ∏ p ∈ roughP d, p
    let jD : ℕ → ℕ := fun d => (roughP d).card
    let hSplit : ℝ :=
      ∑ d ∈ m.divisors.filter (fun d : ℕ =>
        (d : ℝ) < A ∧
        (jD d ≤ 1 ∨
          (jD d = 2 ∧ (∃ p ∈ roughP d, (p : ℝ) < Qcut) ∧ (dZ d : ℝ) < Cqi) ∨
          jD d = 3)),
        (ArithmeticFunction.moebius d : ℝ)
    hSplit ≤ if m.Prime then (1 : ℝ) else 0 := by
  classical
  intro A Z Qcut Cqi roughP dZ jD hSplit
  have hXpos : 0 < X := lt_trans zero_lt_one hX
  have hm_ne : m ≠ 0 := by
    intro h0; subst h0; simp at hXm; linarith
  have hApos : 0 < A := Real.rpow_pos_of_pos hXpos _
  have hZA : Z * A * A = X := by
    dsimp only [Z, A]
    rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    have : 1 - a + a / 2 + a / 2 = 1 := by ring
    rw [this, Real.rpow_one]
  obtain ⟨hprod, hcop, hms_pf, hmr_pf⟩ := split_factor_smooth_rough m hm_ne Z
  let ms : ℕ := ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) < Z), p ^ m.factorization p
  let mr : ℕ := ∏ p ∈ m.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ)), p ^ m.factorization p
  have hms_ne : ms ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hm_ne)
  have hmr_ne : mr ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hm_ne)
  have hms_gt1 : 1 < ms := by
    obtain ⟨p₀, hp₀, hp₀Z⟩ := hsmooth
    have hpp₀ : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
    have hp₀_dvd : p₀ ∣ ms := by
      have : p₀ ∣ ms * mr := hprod.symm ▸ Nat.dvd_of_mem_primeFactors hp₀
      rcases hpp₀.dvd_mul.mp this with h | h
      · exact h
      · exfalso
        have := hmr_pf p₀ (Nat.mem_primeFactors.mpr ⟨hpp₀, h, hmr_ne⟩)
        linarith
    exact lt_of_lt_of_le hpp₀.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hms_ne) hp₀_dvd)
  have hmul_lt_A : ∀ ds dr : ℕ, ds ∣ ms → dr ∣ mr → (((ds * dr : ℕ) : ℝ) < A ↔ (dr : ℝ) < A) := by
    intro ds dr hds hdr
    constructor
    · intro h
      have hds_pos : 1 ≤ ds := Nat.pos_of_ne_zero fun h0 => hms_ne (zero_dvd_iff.mp (h0 ▸ hds))
      have : (dr : ℝ) ≤ (ds * dr : ℕ) := by
        exact_mod_cast Nat.le_mul_of_pos_left dr hds_pos
      linarith
    · intro hdrA
      have hms_dr : ((ms * dr : ℕ) : ℝ) < A := by
        by_contra hge
        push Not at hge
        have hex : ∃ d, d ∣ ms ∧ A ≤ ((d * dr : ℕ) : ℝ) := ⟨ms, dvd_rfl, hge⟩
        let d := Nat.find hex
        have hd_spec : d ∣ ms ∧ A ≤ ((d * dr : ℕ) : ℝ) := Nat.find_spec hex
        have hd_ne0 : d ≠ 0 := fun h0 => hms_ne (zero_dvd_iff.mp (h0 ▸ hd_spec.1))
        have hd_ne1 : d ≠ 1 := fun h1 => by
          rw [h1, one_mul] at hd_spec; linarith
        obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hd_ne1
        have hp_ms : p ∣ ms := dvd_trans hpd hd_spec.1
        have hpZ : (p : ℝ) < Z := hms_pf p (Nat.mem_primeFactors.mpr ⟨hpp, hp_ms, hms_ne⟩)
        have hlt_d : d / p < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd_ne0) hpp.one_lt
        have hd_div_dvd : d / p ∣ ms := dvd_trans (Nat.div_dvd_of_dvd hpd) hd_spec.1
        have hprev_lt : (((d / p) * dr : ℕ) : ℝ) < A := by
          by_contra hge'
          push Not at hge'
          exact Nat.find_min hex hlt_d ⟨hd_div_dvd, hge'⟩
        have hddr_eq : ((d * dr : ℕ) : ℝ) = (p : ℝ) * (((d / p) * dr : ℕ) : ℝ) := by
          have := Nat.mul_div_cancel' hpd
          exact_mod_cast (show d * dr = p * ((d / p) * dr) by rw [← mul_assoc, this])
        have hddr_le : ((d * dr : ℕ) : ℝ) * A ≤ (m : ℝ) := by
          have h1 : ((d * dr : ℕ) : ℝ) ≤ Z * A := by
            rw [hddr_eq]
            have h0 : 0 ≤ (((d / p) * dr : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          have h2 : Z * A * A ≤ (m : ℝ) := by linarith [hZA, hXm]
          nlinarith
        have hddr_dvd : d * dr ∣ m := hprod ▸ mul_dvd_mul hd_spec.1 hdr
        exact absurd (no_mid_divisor hno hApos hddr_dvd hddr_le) (not_lt_of_ge hd_spec.2)
      have hle : ds * dr ≤ ms * dr := Nat.mul_le_mul_right dr (Nat.le_of_dvd (Nat.pos_of_ne_zero hms_ne) hds)
      exact lt_of_le_of_lt (by exact_mod_cast hle) hms_dr
  have hrough_mul : ∀ ds dr : ℕ, ds ∣ ms → dr ∣ mr → roughP (ds * dr) = roughP dr := by
    intro ds dr hds hdr
    have hds_ne : ds ≠ 0 := fun h0 => hms_ne (zero_dvd_iff.mp (h0 ▸ hds))
    have hdr_ne : dr ≠ 0 := fun h0 => hmr_ne (zero_dvd_iff.mp (h0 ▸ hdr))
    ext p
    simp only [roughP, Finset.mem_filter, Nat.primeFactors_mul hds_ne hdr_ne, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hpZ⟩
      · exfalso
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors h1
        have := hms_pf p (Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans (Nat.dvd_of_mem_primeFactors h1) hds, hms_ne⟩)
        linarith
      · exact ⟨h2, hpZ⟩
    · rintro ⟨h2, hpZ⟩
      exact ⟨Or.inr h2, hpZ⟩
  let Pcond : ℕ → Prop := fun d =>
    jD d ≤ 1 ∨ (jD d = 2 ∧ (∃ p ∈ roughP d, (p : ℝ) < Qcut) ∧ (dZ d : ℝ) < Cqi) ∨ jD d = 3
  have hPcond_mul : ∀ ds dr : ℕ, ds ∣ ms → dr ∣ mr → (Pcond (ds * dr) ↔ Pcond dr) := by
    intro ds dr hds hdr
    simp only [Pcond, dZ, jD, hrough_mul ds dr hds hdr]
  have hzero : hSplit = 0 := by
    dsimp only [hSplit]
    have hbij :
        ∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) < A ∧ Pcond d),
          (ArithmeticFunction.moebius d : ℝ) =
        ∑ p ∈ ms.divisors ×ˢ mr.divisors.filter (fun dr : ℕ => (dr : ℝ) < A ∧ Pcond dr),
          (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ) := by
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp
        rcases hp with ⟨⟨hds, _⟩, ⟨⟨hdr, _⟩, hA', hP'⟩⟩
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hprod ▸ mul_dvd_mul hds hdr, hm_ne⟩,
          (hmul_lt_A p.1 p.2 hds hdr).mpr hA', (hPcond_mul p.1 p.2 hds hdr).mpr hP'⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
        have h1 : p₁.1 = p₂.1 := by
          apply Nat.dvd_antisymm
          · exact (hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1.1).dvd_of_dvd_mul_right
              (heq ▸ dvd_mul_right _ _)
          · exact (hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1.1).dvd_of_dvd_mul_right
              (heq.symm ▸ dvd_mul_right _ _)
        have h2 : p₁.2 = p₂.2 :=
          Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun h0 => hms_ne (zero_dvd_iff.mp (h0 ▸ hp₁.1.1)))
            (h1 ▸ heq)
        exact Prod.ext h1 h2
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hd_dvd, _⟩, hdA, hdP⟩
        let ds := Nat.gcd d ms
        let dr := Nat.gcd d mr
        have hdm : d = ds * dr := by
          rw [← hprod] at hd_dvd
          exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hd_dvd).symm
        have hds : ds ∣ ms := Nat.gcd_dvd_right d ms
        have hdr : dr ∣ mr := Nat.gcd_dvd_right d mr
        refine ⟨(ds, dr), ?_, hdm.symm⟩
        simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hds, hms_ne⟩, ⟨hdr, hmr_ne⟩,
          (hmul_lt_A ds dr hds hdr).mp (hdm ▸ hdA),
          (hPcond_mul ds dr hds hdr).mp (hdm ▸ hdP)⟩
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp
        have hcop_p : Nat.Coprime p.1 p.2 :=
          (hcop.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1.1
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_p]
        push_cast; rfl
    have hsum_eq' : hSplit = ∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) < A ∧ Pcond d),
        (ArithmeticFunction.moebius d : ℝ) := by
      dsimp only [hSplit]
      congr 1; ext d
      simp only [Finset.mem_filter, Pcond]
    dsimp only [hSplit] at hsum_eq'
    rw [hsum_eq', hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_moebius_divisors_eq_ite ms]
    simp [hms_gt1.ne']
  rw [hzero]
  split_ifs <;> norm_num

private lemma powerset_card_two_bij {k : ℕ} (f : Fin k ↪ ℕ) (P : Finset ℕ → Prop)
    [DecidablePred P] :
    let s : Finset ℕ := Finset.univ.image f
    (s.powerset.filter (fun S => S.card = 2 ∧ P S)).card =
      (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ P {f p.1, f p.2})).card := by
  intro s
  symm
  refine Finset.card_bij (fun p _ => ({f p.1, f p.2} : Finset ℕ)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, Finset.card_pair (f.injective.ne hp.1.ne), hp.2⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem f (Finset.mem_univ p.1)
    · exact Finset.mem_image_of_mem f (Finset.mem_univ p.2)
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 : f p₁.1 ∈ ({f p₂.1, f p₂.2} : Finset ℕ) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have h2 : f p₁.2 ∈ ({f p₂.1, f p₂.2} : Finset ℕ) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, f.injective.eq_iff] at h1 h2
    rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩; dsimp only at *
    have hlt1 : a₁.1 < b₁.1 := hp₁.1
    have hlt2 : a₂.1 < b₂.1 := hp₂.1
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · omega
    · rfl
    · omega
    · omega
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    rcases Finset.card_eq_two.mp hS.2.1 with ⟨x, y, hxy, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hS.1 (Finset.mem_insert_self x {y}))
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hS.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    subst hi; subst hj
    have hij : i ≠ j := fun h => hxy (congr_arg f h)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨(i, j), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, hS.2.2⟩
    · refine ⟨(j, i), ?_, by ext z; simp [or_comm]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hgt, by convert hS.2.2 using 1; ext z; simp [or_comm]⟩

private lemma powerset_card_three_le {k : ℕ} (f : Fin k ↪ ℕ) (P : Finset ℕ → Prop)
    [DecidablePred P] :
    let s : Finset ℕ := Finset.univ.image f
    (Finset.univ.filter (fun tr : Fin k × Fin k × Fin k =>
      tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧ P {f tr.1, f tr.2.1, f tr.2.2})).card ≤
    (s.powerset.filter (fun S => S.card = 3 ∧ P S)).card := by
  intro s
  refine Finset.card_le_card_of_injOn (fun tr => ({f tr.1, f tr.2.1, f tr.2.2} : Finset ℕ)) ?_ ?_
  · intro tr htr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at htr
    have h13 : tr.1 < tr.2.2 := lt_trans htr.1 htr.2.1
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, htr.2.2⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem f (Finset.mem_univ tr.1)
      · exact Finset.mem_image_of_mem f (Finset.mem_univ tr.2.1)
      · exact Finset.mem_image_of_mem f (Finset.mem_univ tr.2.2)
    · rw [Finset.card_insert_of_notMem, Finset.card_pair (f.injective.ne htr.2.1.ne)]
      simp only [Finset.mem_insert, Finset.mem_singleton, f.injective.eq_iff, htr.1.ne, h13.ne,
        or_self, not_false_eq_true]
  · intro tr₁ htr₁ tr₂ htr₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at htr₁ htr₂
    rcases tr₁ with ⟨a₁, b₁, c₁⟩; rcases tr₂ with ⟨a₂, b₂, c₂⟩; dsimp only at *
    have hlt1a : a₁.1 < b₁.1 := htr₁.1
    have hlt1b : b₁.1 < c₁.1 := htr₁.2.1
    have hlt2a : a₂.1 < b₂.1 := htr₂.1
    have hlt2b : b₂.1 < c₂.1 := htr₂.2.1
    have ha₁ : f a₁ ∈ ({f a₂, f b₂, f c₂} : Finset ℕ) := by rw [← heq]; simp
    have ha₂ : f a₂ ∈ ({f a₁, f b₁, f c₁} : Finset ℕ) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, f.injective.eq_iff] at ha₁ ha₂
    have hA : a₁ = a₂ := by
      rcases ha₁ with h1 | h1 | h1 <;> rcases ha₂ with h2 | h2 | h2 <;>
        exact Fin.ext (by have := congr_arg Fin.val h1; have := congr_arg Fin.val h2; omega)
    subst hA
    have hc₁ : f c₁ ∈ ({f a₁, f b₂, f c₂} : Finset ℕ) := by rw [← heq]; simp
    have hc₂ : f c₂ ∈ ({f a₁, f b₁, f c₁} : Finset ℕ) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, f.injective.eq_iff] at hc₁ hc₂
    have hC : c₁ = c₂ := by
      rcases hc₁ with h1 | h1 | h1 <;> rcases hc₂ with h2 | h2 | h2 <;>
        exact Fin.ext (by have := congr_arg Fin.val h1; have := congr_arg Fin.val h2; omega)
    subst hC
    have hb₁ : f b₁ ∈ ({f a₁, f b₂, f c₁} : Finset ℕ) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, f.injective.eq_iff] at hb₁
    have hB : b₁ = b₂ := by
      rcases hb₁ with h1 | h1 | h1 <;>
        exact Fin.ext (by have := congr_arg Fin.val h1; omega)
    subst hB
    rfl

private lemma part2_split_sieve : (by
  classical
  exact
    ∀ (X a qCut : ℝ) (m : ℕ),
      1 ≤ X → (2 / 3 : ℝ) < a → a < 1 → 0 < qCut → 3 * qCut ≤ 2 - a → X ≤ (m : ℝ) →
      let A : ℝ := X ^ (a / 2)
      let Z : ℝ := X ^ (1 - a)
      let Qcut : ℝ := X ^ (qCut / 2)
      let Cqi : ℝ := X ^ ((2 - a - qCut) / 2)
      let roughP : ℕ → Finset ℕ := fun d => d.primeFactors.filter (fun p => Z ≤ (p : ℝ))
      let dZ : ℕ → ℕ := fun d => ∏ p ∈ roughP d, p
      let jD : ℕ → ℕ := fun d => (roughP d).card
      let hSplit : ℝ :=
        ∑ d ∈ m.divisors.filter (fun d : ℕ =>
          (d : ℝ) < A ∧
          (jD d ≤ 1 ∨
            (jD d = 2 ∧ (∃ p ∈ roughP d, (p : ℝ) < Qcut) ∧ (dZ d : ℝ) < Cqi) ∨
            jD d = 3)),
          (ArithmeticFunction.moebius d : ℝ)
      let gSplit : ℝ :=
        if (∃ u v : ℕ, u * v = m ∧ A ≤ (u : ℝ) ∧ A ≤ (v : ℝ)) then hSplit else 0
      hSplit - gSplit ≤ if m.Prime then (1 : ℝ) else 0) := by
  classical
  intro X a qCut m hX1 ha_lo ha_hi hqCut_pos h3q hXm A Z Qcut Cqi roughP dZ jD hSplit gSplit
  by_cases hfac : ∃ u v : ℕ, u * v = m ∧ A ≤ (u : ℝ) ∧ A ≤ (v : ℝ)
  · simp only [gSplit, hfac, ↓reduceIte, sub_self]
    split_ifs <;> norm_num
  · simp only [gSplit, hfac, ↓reduceIte, sub_zero]
    by_cases hXeq : X = 1
    · have hA1 : A = 1 := by simp [A, hXeq]
      have hempty : m.divisors.filter (fun d : ℕ =>
          (d : ℝ) < A ∧
          (jD d ≤ 1 ∨
            (jD d = 2 ∧ (∃ p ∈ roughP d, (p : ℝ) < Qcut) ∧ (dZ d : ℝ) < Cqi) ∨
            jD d = 3)) = ∅ := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hd, hm0⟩, hdA, _⟩
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => hm0 (zero_dvd_iff.mp (h0 ▸ hd))
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith
      dsimp only [hSplit]
      rw [hempty, Finset.sum_empty]
      split_ifs <;> norm_num
    · have hXgt : 1 < X := lt_of_le_of_ne hX1 (Ne.symm hXeq)
      have hXpos : 0 < X := lt_trans zero_lt_one hXgt
      have hlogX : 0 < Real.log X := Real.log_pos hXgt
      have hApos : 0 < A := Real.rpow_pos_of_pos hXpos _
      have hAgt1 : 1 < A := Real.one_lt_rpow hXgt (by linarith)
      have hm_ne : m ≠ 0 := fun h0 => by subst h0; simp at hXm; linarith
      have hm_gt1 : 1 < m := by
        have : (1 : ℝ) < (m : ℝ) := lt_of_lt_of_le hXgt hXm
        exact_mod_cast this
      by_cases hsmooth : ∃ p ∈ m.primeFactors, (p : ℝ) < Z
      · convert @part2_smooth_zero X a qCut m hXgt (by linarith) ha_hi hXm hfac hsmooth
      · push Not at hsmooth
        let P : Finset ℕ := m.primeFactors
        let Psmall : Finset ℕ := P.filter (fun p : ℕ => (p : ℝ) < A)
        have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
        have hPs_prime : ∀ p ∈ Psmall, p.Prime := fun p hp => hP_prime p (Finset.mem_filter.mp hp).1
        let PsPred : Finset ℕ → Prop := fun S =>
          ((∏ p ∈ S, p : ℕ) : ℝ) < A ∧
          (S.card ≤ 1 ∨
            (S.card = 2 ∧ (∃ p ∈ S, (p : ℝ) < Qcut) ∧ ((∏ p ∈ S, p : ℕ) : ℝ) < Cqi) ∨
            S.card = 3)
        have hsum_eq : hSplit = ∑ S ∈ Psmall.powerset.filter PsPred, (-1 : ℝ) ^ S.card := by
          dsimp only [hSplit]
          have hsf :
              ∑ d ∈ m.divisors.filter (fun d : ℕ =>
                (d : ℝ) < A ∧
                (jD d ≤ 1 ∨
                  (jD d = 2 ∧ (∃ p ∈ roughP d, (p : ℝ) < Qcut) ∧ (dZ d : ℝ) < Cqi) ∨
                  jD d = 3)),
                (ArithmeticFunction.moebius d : ℝ) =
              ∑ d ∈ m.divisors.filter (fun d : ℕ =>
                Squarefree d ∧ (d : ℝ) < A ∧
                (jD d ≤ 1 ∨
                  (jD d = 2 ∧ (∃ p ∈ roughP d, (p : ℝ) < Qcut) ∧ (dZ d : ℝ) < Cqi) ∨
                  jD d = 3)),
                (ArithmeticFunction.moebius d : ℝ) := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro d hd; simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.2⟩
            · intro d hd1 hd2
              simp only [Finset.mem_filter] at hd1 hd2
              have hns : ¬ Squarefree d := fun hsq => hd2 ⟨hd1.1, hsq, hd1.2⟩
              simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
          rw [hsf]
          symm
          refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
            have hSsubP : S ⊆ P := fun p hp => (Finset.mem_filter.mp (hS.1 hp)).1
            have hSp : ∀ p ∈ S, p.Prime := fun p hp => hPs_prime p (hS.1 hp)
            have hpf : (∏ p ∈ S, p).primeFactors = S := prod_primes_primeFactors S hSp
            have hrp : roughP (∏ p ∈ S, p) = S := by
              dsimp only [roughP]; rw [hpf]
              exact Finset.filter_true_of_mem fun p hp => hsmooth p (hSsubP hp)
            have hdvd : (∏ p ∈ S, p) ∣ m :=
              dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hSsubP) (Nat.prod_primeFactors_dvd m)
            simp only [Finset.mem_filter, Nat.mem_divisors]
            refine ⟨⟨hdvd, hm_ne⟩, prod_primes_squarefree S hSp, ?_⟩
            simpa only [jD, dZ, hrp] using hS.2
          · intro S₁ hS₁ S₂ hS₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
            have h1 := prod_primes_primeFactors S₁ fun p hp => hPs_prime p (hS₁.1 hp)
            have h2 := prod_primes_primeFactors S₂ fun p hp => hPs_prime p (hS₂.1 hp)
            rw [← h1, ← h2, heq]
          · intro d hd
            simp only [Finset.mem_filter, Nat.mem_divisors] at hd
            rcases hd with ⟨⟨hd_dvd, _⟩, hsq, hdA, hdP⟩
            let S := d.primeFactors
            have hSsubP : S ⊆ P := Nat.primeFactors_mono hd_dvd hm_ne
            have hSp : ∀ p ∈ S, p.Prime := fun p hp => hP_prime p (hSsubP hp)
            have hprod_d : ∏ p ∈ S, p = d := Nat.prod_primeFactors_of_squarefree hsq
            have hSsubPs : S ⊆ Psmall := by
              intro p hp
              refine Finset.mem_filter.mpr ⟨hSsubP hp, ?_⟩
              have hple : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero (hsq.ne_zero)) (Nat.dvd_of_mem_primeFactors hp)
              exact lt_of_le_of_lt (by exact_mod_cast hple) hdA
            have hrp : roughP d = S := by
              dsimp only [roughP]
              exact Finset.filter_true_of_mem fun p hp => hsmooth p (hSsubP hp)
            refine ⟨S, ?_, hprod_d⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨hSsubPs, ?_⟩
            simpa only [PsPred, hprod_d, jD, dZ, hrp] using And.intro hdA hdP
          · intro S hS
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
            rw [moebius_prod_primes S fun p hp => hPs_prime p (hS.1 hp)]
            push_cast; rfl
        rw [hsum_eq]
        by_cases hPse : Psmall = ∅
        · have honly : Psmall.powerset.filter PsPred = {∅} := by
            ext S
            simp only [hPse, Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · exact fun h => h.1
            · rintro rfl; exact ⟨rfl, by simpa using hAgt1, Or.inl (by simp)⟩
          rw [honly, Finset.sum_singleton, Finset.card_empty, pow_zero]
          have hmprime : m.Prime := by
            by_contra hnp
            rcases Nat.exists_dvd_of_not_prime2 hm_gt1 hnp with ⟨u, hu_dvd, hu1, hum⟩
            have hv_ne : m / u ≠ 1 := fun h => by
              have := Nat.mul_div_cancel' hu_dvd; rw [h, mul_one] at this; omega
            have hu_ne1 : u ≠ 1 := by omega
            have hu_ne0 : u ≠ 0 := by omega
            have hv_ne0 : m / u ≠ 0 := by
              intro h0; have := Nat.mul_div_cancel' hu_dvd; rw [h0, mul_zero] at this; exact hm_ne this.symm
            obtain ⟨pu, hpu, hpud⟩ := Nat.exists_prime_and_dvd hu_ne1
            obtain ⟨pv, hpv, hpvd⟩ := Nat.exists_prime_and_dvd hv_ne
            have hpu_ge : A ≤ (pu : ℝ) := by
              by_contra hlt; push Not at hlt
              have hmem : pu ∈ Psmall := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hpu, dvd_trans hpud hu_dvd, hm_ne⟩, hlt⟩
              simp [hPse] at hmem
            have hpv_ge : A ≤ (pv : ℝ) := by
              by_contra hlt; push Not at hlt
              have hmem : pv ∈ Psmall := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hpv, dvd_trans hpvd (Nat.div_dvd_of_dvd hu_dvd), hm_ne⟩, hlt⟩
              simp [hPse] at hmem
            have hu_ge : A ≤ (u : ℝ) := le_trans hpu_ge (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu_ne0) hpud)
            have hv_ge : A ≤ ((m / u : ℕ) : ℝ) := le_trans hpv_ge (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hv_ne0) hpvd)
            exact hfac ⟨u, m / u, Nat.mul_div_cancel' hu_dvd, hu_ge, hv_ge⟩
          simp [hmprime]
        · have hk : 1 ≤ Psmall.card := Nat.one_le_iff_ne_zero.mpr (by intro h; exact hPse (Finset.card_eq_zero.mp h))
          let k := Psmall.card
          let e := Psmall.orderIsoOfFin rfl
          let f : Fin k ↪ ℕ := ⟨fun i => (e i : ℕ), fun i j h => e.injective (Subtype.ext h)⟩
          have hf_img : Finset.univ.image f = Psmall := by
            ext p
            simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
            constructor
            · rintro ⟨i, rfl⟩; exact (e i).2
            · intro hp; exact ⟨e.symm ⟨p, hp⟩, congr_arg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)⟩
          let t : Fin k → ℝ := fun i => 2 * Real.log (f i : ℝ) / Real.log X
          have hfi_pos : ∀ i : Fin k, 0 < (f i : ℝ) := by
            intro i
            have hp : (f i).Prime := hPs_prime (f i) (e i).2
            exact_mod_cast hp.pos
          have hlt_qCut : ∀ i : Fin k, t i < qCut ↔ (f i : ℝ) < Qcut := by
            intro i
            dsimp only [t, Qcut]
            rw [div_lt_iff₀ hlogX, Real.lt_rpow_iff_log_lt (hfi_pos i) hXpos]
            constructor <;> intro h <;> linarith
          have hsum_lt_cqi : ∀ i j : Fin k, t i + t j < 2 - a - qCut ↔
              (f i : ℝ) * (f j : ℝ) < Cqi := by
            intro i j
            dsimp only [t, Cqi]
            have hadd : 2 * Real.log (f i : ℝ) / Real.log X + 2 * Real.log (f j : ℝ) / Real.log X =
                2 * Real.log ((f i : ℝ) * (f j : ℝ)) / Real.log X := by
              rw [Real.log_mul (hfi_pos i).ne' (hfi_pos j).ne']; ring
            rw [hadd, div_lt_iff₀ hlogX, Real.lt_rpow_iff_log_lt (mul_pos (hfi_pos i) (hfi_pos j)) hXpos]
            constructor <;> intro h <;> linarith
          have hprod_lt_A_of_log : ∀ S : Finset ℕ, S ⊆ Psmall →
              ((∏ p ∈ S, p : ℕ) : ℝ) < X ^ ((2 - a) / 2) →
              ((∏ p ∈ S, p : ℕ) : ℝ) < A := by
            intro S hS hlt
            have hdvd : (∏ p ∈ S, p) ∣ m :=
              dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => (Finset.mem_filter.mp (hS hp)).1))
                (Nat.prod_primeFactors_dvd m)
            have hmul_le : ((∏ p ∈ S, p : ℕ) : ℝ) * A ≤ (m : ℝ) := by
              have hXA : X ^ ((2 - a) / 2) * A = X := by
                dsimp only [A]; rw [← Real.rpow_add hXpos]
                have : (2 - a) / 2 + a / 2 = 1 := by ring
                rw [this, Real.rpow_one]
              nlinarith [hXm, hXA]
            exact no_mid_divisor hfac hApos hdvd hmul_le
          have hCqi_lt : Cqi < X ^ ((2 - a) / 2) := by
            dsimp only [Cqi]
            exact Real.rpow_lt_rpow_of_exponent_lt hXgt (by linarith)
          let cQI : ℝ := 2 - a - qCut
          have h2qc : 2 * qCut ≤ cQI := by dsimp only [cQI]; linarith
          let E : Finset (Fin k × Fin k) :=
            Finset.univ.filter (fun p => p.1 < p.2 ∧ min (t p.1) (t p.2) < qCut ∧ t p.1 + t p.2 < cQI)
          let T : Finset (Fin k × Fin k × Fin k) :=
            Finset.univ.filter (fun tr =>
              tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
              min (t tr.1) (t tr.2.1) < qCut ∧ t tr.1 + t tr.2.1 < cQI ∧
              min (t tr.1) (t tr.2.2) < qCut ∧ t tr.1 + t tr.2.2 < cQI ∧
              min (t tr.2.1) (t tr.2.2) < qCut ∧ t tr.2.1 + t tr.2.2 < cQI)
          -- Split sum over Psmall.powerset.filter PsPred by S.card ∈ {0, 1, 2, 3}
          let F := Psmall.powerset.filter PsPred
          have hsplit_sum :
              ∑ S ∈ F, (-1 : ℝ) ^ S.card =
                ((F.filter (fun S => S.card = 0)).card : ℝ) -
                ((F.filter (fun S => S.card = 1)).card : ℝ) +
                ((F.filter (fun S => S.card = 2)).card : ℝ) -
                ((F.filter (fun S => S.card = 3)).card : ℝ) := by
            have hle3 : ∀ S ∈ F, S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
              intro S hS
              have hP := (Finset.mem_filter.mp hS).2.2
              omega
            have hsum_parts :
                ∑ S ∈ F, (-1 : ℝ) ^ S.card =
                ∑ c ∈ ({0, 1, 2, 3} : Finset ℕ), ∑ S ∈ F.filter (fun S => S.card = c), (-1 : ℝ) ^ S.card := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext S; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
                exact ⟨fun hS => ⟨S.card, hle3 S hS, hS, rfl⟩, fun ⟨_, _, hS, _⟩ => hS⟩
              · intro c₁ _ c₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]; intro S h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hsum_parts]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              zero_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true]
            have hpow : ∀ c : ℕ, ∑ S ∈ F.filter (fun S => S.card = c), (-1 : ℝ) ^ S.card =
                (-1 : ℝ) ^ c * (F.filter (fun S => S.card = c)).card := by
              intro c
              have : ∑ S ∈ F.filter (fun S => S.card = c), (-1 : ℝ) ^ S.card =
                  ∑ _S ∈ F.filter (fun S => S.card = c), (-1 : ℝ) ^ c :=
                Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
              rw [this]; simp [mul_comm]
            rw [hpow 0, hpow 1, hpow 2, hpow 3]; norm_num; ring
          have hc0 : (F.filter (fun S => S.card = 0)).card = 1 := by
            have : F.filter (fun S => S.card = 0) = {∅} := by
              ext S
              simp only [F, PsPred, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hcard0⟩; exact Finset.card_eq_zero.mp hcard0
              · rintro rfl; exact ⟨⟨Finset.empty_subset _, by simpa using hAgt1, Or.inl (by simp)⟩, rfl⟩
            rw [this, Finset.card_singleton]
          have hc1 : (F.filter (fun S => S.card = 1)).card = k := by
            have : F.filter (fun S => S.card = 1) = Psmall.image (fun p => ({p} : Finset ℕ)) := by
              ext S
              simp only [F, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨hsub, _⟩, hcard⟩
                rcases Finset.card_eq_one.mp hcard with ⟨p, rfl⟩
                exact ⟨p, (Finset.mem_powerset.mp hsub) (Finset.mem_singleton_self p), rfl⟩
              · rintro ⟨p, hp, rfl⟩
                refine ⟨⟨Finset.mem_powerset.mpr (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hp), ?_, Or.inl (by simp)⟩, by simp⟩
                simpa using (Finset.mem_filter.mp hp).2
            rw [this, Finset.card_image_of_injective _ Finset.singleton_injective]
          have hc2 : (F.filter (fun S => S.card = 2)).card = E.card := by
            have hF2 : F.filter (fun S => S.card = 2) =
                (Finset.univ.image f).powerset.filter (fun S => S.card = 2 ∧ PsPred S) := by
              ext S
              simp only [F, Finset.mem_filter, hf_img]
              exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
            have hbij := powerset_card_two_bij f PsPred
            dsimp only at hbij
            have hF2_card : (F.filter (fun S => S.card = 2)).card =
                (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ PsPred {f p.1, f p.2})).card := by
              calc (F.filter (fun S => S.card = 2)).card
                  = ((Finset.univ.image f).powerset.filter (fun S => S.card = 2 ∧ PsPred S)).card := by
                      convert congr_arg Finset.card hF2
                _ = _ := hbij
            rw [hF2_card]
            congr 1; ext p
            simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, PsPred]
            constructor
            · rintro ⟨hlt, _, hcond⟩
              have hne : f p.1 ≠ f p.2 := f.injective.ne hlt.ne
              have hcp : ({f p.1, f p.2} : Finset ℕ).card = 2 := Finset.card_pair hne
              rcases hcond with h1 | ⟨_, hex, hprod_lt⟩ | h3
              · omega
              · refine ⟨hlt, ?_, ?_⟩
                · rcases hex with ⟨q, hq, hqQ⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · exact lt_of_le_of_lt (min_le_left _ _) ((hlt_qCut p.1).mpr hqQ)
                  · exact lt_of_le_of_lt (min_le_right _ _) ((hlt_qCut p.2).mpr hqQ)
                · rw [Finset.prod_pair hne] at hprod_lt
                  exact (hsum_lt_cqi p.1 p.2).mpr (by exact_mod_cast hprod_lt)
              · omega
            · rintro ⟨hlt, hmin, hsum⟩
              have hne : f p.1 ≠ f p.2 := f.injective.ne hlt.ne
              have hcp : ({f p.1, f p.2} : Finset ℕ).card = 2 := Finset.card_pair hne
              have hprod_cqi : ((∏ q ∈ ({f p.1, f p.2} : Finset ℕ), q : ℕ) : ℝ) < Cqi := by
                rw [Finset.prod_pair hne]; push_cast
                exact (hsum_lt_cqi p.1 p.2).mp hsum
              have hsub : ({f p.1, f p.2} : Finset ℕ) ⊆ Psmall := by
                intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl <;> exact (e _).2
              have hprod_A := hprod_lt_A_of_log _ hsub (lt_trans hprod_cqi hCqi_lt)
              refine ⟨hlt, hprod_A, Or.inr (Or.inl ⟨hcp, ?_, hprod_cqi⟩)⟩
              rcases min_lt_iff.mp hmin with h1 | h2
              · exact ⟨f p.1, by simp, (hlt_qCut p.1).mp h1⟩
              · exact ⟨f p.2, by simp, (hlt_qCut p.2).mp h2⟩
          have hc3 : T.card ≤ (F.filter (fun S => S.card = 3)).card := by
            have hF3 : F.filter (fun S => S.card = 3) =
                (Finset.univ.image f).powerset.filter (fun S => S.card = 3 ∧ PsPred S) := by
              ext S
              simp only [F, Finset.mem_filter, hf_img]
              exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
            have h3le := powerset_card_three_le f PsPred
            dsimp only at h3le
            have hF3_eq : ((Finset.univ.image f).powerset.filter (fun S => S.card = 3 ∧ PsPred S)).card =
                (F.filter (fun S => S.card = 3)).card := by
              congr 1; convert hF3.symm
            rw [← hF3_eq]
            refine le_trans ?_ h3le
            apply Finset.card_le_card
            intro tr htr
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, PsPred] at htr ⊢
            rcases htr with ⟨h12, h23, m12, s12, m13, s13, m23, s23⟩
            have h13 : tr.1 < tr.2.2 := lt_trans h12 h23
            have hne12 : f tr.1 ≠ f tr.2.1 := f.injective.ne h12.ne
            have hne13 : f tr.1 ≠ f tr.2.2 := f.injective.ne h13.ne
            have hne23 : f tr.2.1 ≠ f tr.2.2 := f.injective.ne h23.ne
            have hcard3 : ({f tr.1, f tr.2.1, f tr.2.2} : Finset ℕ).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
              simp [hne12, hne13]
            have hsum3 : t tr.1 + t tr.2.1 + t tr.2.2 < 2 - a := by
              by_cases h1 : t tr.1 < qCut
              · by_cases h2 : t tr.2.1 < qCut
                · by_cases h3 : t tr.2.2 < qCut
                  · linarith
                  · linarith [s23]
                · linarith [s13]
              · have h2 : t tr.2.1 < qCut := (min_lt_iff.mp m12).resolve_left h1
                have h3 : t tr.2.2 < qCut := (min_lt_iff.mp m13).resolve_left h1
                linarith [s12]
            have hprod_lt : ((∏ q ∈ ({f tr.1, f tr.2.1, f tr.2.2} : Finset ℕ), q : ℕ) : ℝ) <
                X ^ ((2 - a) / 2) := by
              have hpeq : ∏ q ∈ ({f tr.1, f tr.2.1, f tr.2.2} : Finset ℕ), q =
                  f tr.1 * f tr.2.1 * f tr.2.2 := by
                rw [Finset.prod_insert (by simp [hne12, hne13]), Finset.prod_pair hne23]; ring
              rw [hpeq]; push_cast
              have hlog_sum : t tr.1 + t tr.2.1 + t tr.2.2 =
                  2 * Real.log ((f tr.1 : ℝ) * (f tr.2.1 : ℝ) * (f tr.2.2 : ℝ)) / Real.log X := by
                dsimp only [t]
                rw [Real.log_mul (mul_pos (hfi_pos tr.1) (hfi_pos tr.2.1)).ne' (hfi_pos tr.2.2).ne',
                  Real.log_mul (hfi_pos tr.1).ne' (hfi_pos tr.2.1).ne']
                ring
              rw [hlog_sum, div_lt_iff₀ hlogX] at hsum3
              rw [Real.lt_rpow_iff_log_lt (mul_pos (mul_pos (hfi_pos tr.1) (hfi_pos tr.2.1)) (hfi_pos tr.2.2)) hXpos]
              linarith
            have hsub : ({f tr.1, f tr.2.1, f tr.2.2} : Finset ℕ) ⊆ Psmall := by
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl <;> exact (e _).2
            exact ⟨h12, h23, hprod_lt_A_of_log _ hsub hprod_lt, Or.inr (Or.inr hcard3)⟩
          have hG_nonpos : (1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) ≤ 0 := by
            have hG := (part1_split_graph k t qCut cQI hk h2qc).2
            convert hG using 4
          have hG_real : (1 : ℝ) - (k : ℝ) + (E.card : ℝ) - (T.card : ℝ) ≤ 0 := by
            exact_mod_cast hG_nonpos
          have hle_G : ∑ S ∈ F, (-1 : ℝ) ^ S.card ≤ 0 := by
            rw [hsplit_sum, hc0, hc1, hc2, Nat.cast_one]
            have hc3' : (T.card : ℝ) ≤ ((F.filter (fun S => S.card = 3)).card : ℝ) := by
              exact_mod_cast hc3
            linarith
          have hnonneg_rhs : (0 : ℝ) ≤ if m.Prime then 1 else 0 := by split_ifs <;> norm_num
          change ∑ S ∈ F, (-1 : ℝ) ^ S.card ≤ if m.Prime then 1 else 0
          linarith

-- Part 3
private lemma part3_three_factor (a : ℝ) (t : Fin 3 → ℝ)
    (_ha_lo : (4 / 5 : ℝ) < a) (ha_hi : a < (10 / 11 : ℝ))
    (hz : ∀ i : Fin 3, 2 - 2 * a ≤ t i) (hsum : (∑ i : Fin 3, t i) < a) :
    ∀ i j : Fin 3, i ≠ j → t i + t j < (2 / 3 : ℝ) * (2 - a) := by
  have hs : t 0 + t 1 + t 2 < a := by simpa [Fin.sum_univ_three] using hsum
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
  · exact (hij rfl).elim
  · linarith
  · linarith
  · linarith
  · exact (hij rfl).elim
  · linarith
  · linarith
  · linarith
  · exact (hij rfl).elim

-- Part 4
private lemma part4_four_factor : (by
  classical
  exact
    ∀ (a : ℝ) (t : Fin 4 → ℝ),
      (4 / 5 : ℝ) < a → a < (8 / 9 : ℝ) →
      let z : ℝ := 2 - 2 * a
      let c : ℝ := (2 / 3 : ℝ) * (2 - a)
      (∀ i : Fin 4, z ≤ t i ∧ t i < a) → (∑ i : Fin 4, t i) = 2 →
      (∀ i j : Fin 4, i ≠ j → t i + t j < a ∨ 2 - a < t i + t j) →
      let pairsA := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ t p.1 + t p.2 < a)
      let pairsC := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ t p.1 + t p.2 < c)
      let pairsBand := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ c ≤ t p.1 + t p.2 ∧ t p.1 + t p.2 < a)
      let triplesA := Finset.univ.filter (fun tr : Fin 4 × Fin 4 × Fin 4 =>
        tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧ t tr.1 + t tr.2.1 + t tr.2.2 < a)
      pairsA.card = 3 ∧ triplesA.card = 0 ∧
      -((1 : ℤ) - 4 + (pairsC.card : ℤ)) = (pairsBand.card : ℤ)) := by
  classical
  intro a t ha_lo ha_hi z c hbounds hsum hgap pairsA pairsC pairsBand triplesA
  have hs : t 0 + t 1 + t 2 + t 3 = 2 := by simpa [Fin.sum_univ_four] using hsum
  have hpairsA : pairsA.card = 3 := by
    have h01 := hgap 0 1 (by decide)
    have h02 := hgap 0 2 (by decide)
    have h03 := hgap 0 3 (by decide)
    have h12 := hgap 1 2 (by decide)
    have h13 := hgap 1 3 (by decide)
    have h23 := hgap 2 3 (by decide)
    have hi : ∀ (p q : Fin 4 × Fin 4), p.1 < p.2 → q.1 < q.2 →
        t p.1 + t p.2 + (t q.1 + t q.2) = 2 →
        (t p.1 + t p.2 < a ∨ 2 - a < t p.1 + t p.2) →
        (t q.1 + t q.2 < a ∨ 2 - a < t q.1 + t q.2) →
        (t p.1 + t p.2 < a ↔ ¬ (t q.1 + t q.2 < a)) := by
      intro p q _ _ hadd hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> constructor <;> intro <;> linarith
    have c1 : t 0 + t 1 < a ↔ ¬ (t 2 + t 3 < a) := hi (0, 1) (2, 3) (by decide) (by decide) (by linarith) h01 h23
    have c2 : t 0 + t 2 < a ↔ ¬ (t 1 + t 3 < a) := hi (0, 2) (1, 3) (by decide) (by decide) (by linarith) h02 h13
    have c3 : t 0 + t 3 < a ↔ ¬ (t 1 + t 2 < a) := hi (0, 3) (1, 2) (by decide) (by decide) (by linarith) h03 h12
    have hcard_eq : pairsA.card =
        (if t 0 + t 1 < a then 1 else 0) + (if t 2 + t 3 < a then 1 else 0) +
        ((if t 0 + t 2 < a then 1 else 0) + (if t 1 + t 3 < a then 1 else 0)) +
        ((if t 0 + t 3 < a then 1 else 0) + (if t 1 + t 2 < a then 1 else 0)) := by
      have hall : Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2) =
          {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      have heq : pairsA = ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).filter
          (fun p => t p.1 + t p.2 < a) := by
        ext p
        have hmem_hall : p.1 < p.2 ↔ p ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) := by
          rw [← hall]; simp
        simp only [pairsA, Finset.mem_filter, Finset.mem_univ, true_and, hmem_hall]
      rw [heq, Finset.card_filter]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only
      omega
    have s1 : (if t 0 + t 1 < a then 1 else 0) + (if t 2 + t 3 < a then 1 else 0) = 1 := by
      by_cases h : t 0 + t 1 < a
      · rw [ite_eq_left h, ite_eq_right (c1.mp h)]
      · rw [ite_eq_right h, ite_eq_left (by by_contra hn; exact h (c1.mpr hn))]
    have s2 : (if t 0 + t 2 < a then 1 else 0) + (if t 1 + t 3 < a then 1 else 0) = 1 := by
      by_cases h : t 0 + t 2 < a
      · rw [ite_eq_left h, ite_eq_right (c2.mp h)]
      · rw [ite_eq_right h, ite_eq_left (by by_contra hn; exact h (c2.mpr hn))]
    have s3 : (if t 0 + t 3 < a then 1 else 0) + (if t 1 + t 2 < a then 1 else 0) = 1 := by
      by_cases h : t 0 + t 3 < a
      · rw [ite_eq_left h, ite_eq_right (c3.mp h)]
      · rw [ite_eq_right h, ite_eq_left (by by_contra hn; exact h (c3.mpr hn))]
    omega
  have htriplesA : triplesA.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro tr htr
    simp only [triplesA, Finset.mem_filter, Finset.mem_univ, true_and] at htr
    rcases tr with ⟨i, j, k⟩
    dsimp only at htr
    have h0 := (hbounds 0).2; have h1 := (hbounds 1).2; have h2 := (hbounds 2).2; have h3 := (hbounds 3).2
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;>
      linarith [(hbounds 0).2, (hbounds 1).2, (hbounds 2).2, (hbounds 3).2]
  have hca : c < a := by dsimp only [c]; linarith
  have hdisj : Disjoint pairsC pairsBand := by
    rw [Finset.disjoint_left]; intro p h1 h2
    linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2.1]
  have hunion : pairsC ∪ pairsBand = pairsA := by
    ext p
    simp only [pairsC, pairsBand, pairsA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hlt, hc'⟩ | ⟨hlt, _, ha'⟩)
      · exact ⟨hlt, lt_trans hc' hca⟩
      · exact ⟨hlt, ha'⟩
    · rintro ⟨hlt, ha'⟩
      rcases lt_or_ge (t p.1 + t p.2) c with hltc | hgec
      · exact Or.inl ⟨hlt, hltc⟩
      · exact Or.inr ⟨hlt, hgec, ha'⟩
  have hsumC : pairsC.card + pairsBand.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hpairsA]
  refine ⟨hpairsA, htriplesA, ?_⟩
  omega

-- Part 5
private lemma part5_r_ge_eight (a : ℝ) (r : ℕ) (t : Fin r → ℝ)
    (ha_lo : (4 / 5 : ℝ) < a) (ha_hi : a < (8 / 9 : ℝ)) (hr : 8 ≤ r)
    (hz : ∀ i : Fin r, 2 - 2 * a ≤ t i) (hsum : (∑ i : Fin r, t i) = 2) :
    ∃ S : Finset (Fin r), S.card = 4 ∧ a < ∑ i ∈ S, t i ∧ ∑ i ∈ S, t i < 2 - a := by
  let e : Equiv.Perm (Fin r) := Tuple.sort t
  have hmono : Monotone (t ∘ e) := Tuple.monotone_sort t
  let f : Fin 4 → Fin r := fun i => e ⟨i.1, by omega⟩
  let g : Fin 4 → Fin r := fun i => e ⟨i.1 + 4, by omega⟩
  have hf_inj : Function.Injective f := fun i j h => by
    have := congr_arg Fin.val (e.injective h); dsimp only at this; exact Fin.ext this
  have hg_inj : Function.Injective g := fun i j h => by
    have := congr_arg Fin.val (e.injective h); dsimp only at this; exact Fin.ext (by omega)
  let S : Finset (Fin r) := Finset.univ.image f
  let S' : Finset (Fin r) := Finset.univ.image g
  have hdisj : Disjoint S S' := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hx'
    have := congr_arg Fin.val (e.injective heq); dsimp only at this; omega
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hsum_lo : a < ∑ i ∈ S, t i := by
    have h1 : ∑ _i ∈ S, (2 - 2 * a) ≤ ∑ i ∈ S, t i := Finset.sum_le_sum fun i _ => hz i
    have h2 : ∑ _i ∈ S, (2 - 2 * a) = 4 * (2 - 2 * a) := by simp [hScard]; ring
    linarith
  have hsum_le_S' : ∑ i ∈ S, t i ≤ ∑ i ∈ S', t i := by
    rw [Finset.sum_image (fun i _ j _ h => hf_inj h),
      Finset.sum_image (fun i _ j _ h => hg_inj h)]
    refine Finset.sum_le_sum fun i _ => ?_
    exact hmono (show (⟨i.1, by omega⟩ : Fin r) ≤ ⟨i.1 + 4, by omega⟩ by change i.1 ≤ i.1 + 4; omega)
  have hSS'_le : ∑ i ∈ S, t i + ∑ i ∈ S', t i ≤ ∑ i : Fin r, t i := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => by linarith [hz i]
  refine ⟨S, hScard, hsum_lo, by linarith⟩

-- Parts 6 & 7 helpers

private lemma log_ub_4_aux {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) := by
  let g : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / (9 * (1 - x ^ 2))) -
      Real.log ((1 + x) / (1 - x))
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (4 * x ^ 10 / (9 * (1 - x ^ 2) ^ 2)) x := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hlog : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
      have hdiv : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
        have h1 : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have h2 : HasDerivAt (fun y => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        convert h1.div h2 h1mx.ne' using 1; ring
      have hqpos : (1 + x) / (1 - x) ≠ 0 := (div_pos h1px h1mx).ne'
      have hcomp : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
          (((1 + x) / (1 - x))⁻¹ * (2 / (1 - x) ^ 2)) x :=
        HasDerivAt.comp x (Real.hasDerivAt_log hqpos) hdiv
      refine hcomp.congr_deriv ?_
      field_simp; ring
    have hpoly : HasDerivAt (fun y => y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7)
        (1 + x ^ 2 + x ^ 4 + x ^ 6) x := by
      have h1 : HasDerivAt (fun y => y) 1 x := hasDerivAt_id x
      have h3 : HasDerivAt (fun y => y ^ 3 / 3) (x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring
      have h5 : HasDerivAt (fun y => y ^ 5 / 5) (x ^ 4) x := by
        convert (hasDerivAt_pow 5 x).div_const 5 using 1; ring
      have h7 : HasDerivAt (fun y => y ^ 7 / 7) (x ^ 6) x := by
        convert (hasDerivAt_pow 7 x).div_const 7 using 1; ring
      exact ((h1.add h3).add h5).add h7
    have hrem : HasDerivAt (fun y => y ^ 9 / (9 * (1 - y ^ 2)))
        (x ^ 8 / (1 - x ^ 2) + 2 * x ^ 10 / (9 * (1 - x ^ 2) ^ 2)) x := by
      have hnum : HasDerivAt (fun y => y ^ 9) (9 * x ^ 8) x := hasDerivAt_pow 9 x
      have hden : HasDerivAt (fun y => 9 * (1 - y ^ 2)) (-18 * x) x := by
        have hsq : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x := by
          convert (hasDerivAt_pow 2 x).const_sub 1 using 1; ring
        convert hsq.const_mul 9 using 1; ring
      convert hnum.div hden (by positivity) using 1
      field_simp; ring
    convert ((hpoly.add hrem).const_mul 2).sub hlog using 1
    field_simp; ring
  have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hg_deriv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hd := (hg_deriv x ⟨hx.1.le, hx.2⟩).deriv
      rw [hd]
      have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have h0 : g 0 = 0 := by simp [g]
  have hle : g 0 ≤ g t := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [g] at hle h0
  linarith

private lemma log_ub_4_le (x y : ℝ) (hx : 1 ≤ x)
    (h : 2 * ((x - 1) / (x + 1) + ((x - 1) / (x + 1)) ^ 3 / 3 +
      ((x - 1) / (x + 1)) ^ 5 / 5 + ((x - 1) / (x + 1)) ^ 7 / 7 +
      ((x - 1) / (x + 1)) ^ 9 / (9 * (1 - ((x - 1) / (x + 1)) ^ 2))) ≤ y) :
    Real.log x ≤ y := by
  let t := (x - 1) / (x + 1)
  have hxp : 0 < x + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hxp.le
  have ht1 : t < 1 := (div_lt_one hxp).mpr (by linarith)
  have hxeq : (1 + t) / (1 - t) = x := by
    dsimp only [t]; field_simp; ring
  have hlog := log_ub_4_aux ht0 ht1
  rw [hxeq] at hlog
  exact le_trans hlog h

private lemma inv_secant_le {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((1 - s) * x + s * y)⁻¹ ≤ (1 - s) * x⁻¹ + s * y⁻¹ := by
  have hd : 0 < (1 - s) * x + s * y := by
    by_cases hs : s = 0
    · simp [hs, hx]
    · have : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      nlinarith
  have hdiff : (1 - s) * x⁻¹ + s * y⁻¹ - ((1 - s) * x + s * y)⁻¹ =
      s * (1 - s) * (x - y) ^ 2 / (x * y * ((1 - s) * x + s * y)) := by
    field_simp; ring
  have hnonneg : 0 ≤ s * (1 - s) * (x - y) ^ 2 / (x * y * ((1 - s) * x + s * y)) := by
    positivity
  linarith

private lemma inv_prod_secant_le {u0 u1 u : ℝ}
    (hu0 : 0 < u0) (hu01 : u0 ≤ u1) (hu1 : u1 < 2) (hlu : u0 ≤ u) (huu : u ≤ u1) :
    let s := if u0 = u1 then 0 else (u - u0) / (u1 - u0)
    1 / (u * (2 - u)) ≤ (1 - s) / (u0 * (2 - u0)) + s / (u1 * (2 - u1)) := by
  intro s
  by_cases heq : u0 = u1
  · subst heq
    have : u = u0 := le_antisymm huu hlu
    subst this; simp [s]
  · have hlt : u0 < u1 := lt_of_le_of_ne hu01 heq
    have hd : 0 < u1 - u0 := sub_pos.mpr hlt
    have hs_eq : s = (u - u0) / (u1 - u0) := by simp [s, heq]
    have hs0 : 0 ≤ s := hs_eq ▸ div_nonneg (sub_nonneg.mpr hlu) hd.le
    have hs1 : s ≤ 1 := hs_eq ▸ (div_le_one hd).mpr (by linarith)
    have hu_eq : (1 - s) * u0 + s * u1 = u := by rw [hs_eq]; field_simp; ring
    have h2u_eq : (1 - s) * (2 - u0) + s * (2 - u1) = 2 - u := by rw [hs_eq]; field_simp; ring
    have h1 := inv_secant_le hu0 (lt_trans hu0 hlt) hs0 hs1
    have h2 := inv_secant_le (show 0 < 2 - u0 by linarith) (show 0 < 2 - u1 by linarith) hs0 hs1
    rw [hu_eq] at h1; rw [h2u_eq] at h2
    have hsplit : ∀ w : ℝ, w ≠ 0 → 2 - w ≠ 0 → 1 / (w * (2 - w)) = (w⁻¹ + (2 - w)⁻¹) / 2 := by
      intro w hw h2w; field_simp; ring
    have hu_pos : 0 < u := lt_of_lt_of_le hu0 hlu
    have h2u_pos : 0 < 2 - u := by linarith
    rw [hsplit u hu_pos.ne' h2u_pos.ne',
      div_eq_mul_one_div (1 - s), div_eq_mul_one_div s,
      hsplit u0 hu0.ne' (by linarith),
      hsplit u1 (lt_trans hu0 hlt).ne' (by linarith)]
    linarith

private lemma integral_bilinear (u0 u1 L0 L1 G0 G1 : ℝ) (hu01 : u0 ≤ u1) :
    intervalIntegral (fun u : ℝ =>
      let s := (u - u0) / (u1 - u0)
      ((1 - s) * L0 + s * L1) * ((1 - s) * G0 + s * G1)) u0 u1 MeasureTheory.volume =
      (u1 - u0) * (2 * L0 * G0 + L0 * G1 + L1 * G0 + 2 * L1 * G1) / 6 := by
  by_cases heq : u0 = u1
  · subst heq; simp
  · have hd : u1 - u0 ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    let F : ℝ → ℝ := fun u =>
      let s := (u - u0) / (u1 - u0)
      (u1 - u0) * (L0 * G0 * (s - s ^ 2 + s ^ 3 / 3) +
        (L0 * G1 + L1 * G0) * (s ^ 2 / 2 - s ^ 3 / 3) + L1 * G1 * (s ^ 3 / 3))
    have hderiv : ∀ u ∈ Set.uIcc u0 u1,
        HasDerivAt F (let s := (u - u0) / (u1 - u0); ((1 - s) * L0 + s * L1) * ((1 - s) * G0 + s * G1)) u := by
      intro u _
      have hs : HasDerivAt (fun y => (y - u0) / (u1 - u0)) (1 / (u1 - u0)) u :=
        ((hasDerivAt_id u).sub_const u0).div_const (u1 - u0)
      have hs2 : HasDerivAt (fun y => ((y - u0) / (u1 - u0)) ^ 2)
          (2 * ((u - u0) / (u1 - u0)) * (1 / (u1 - u0))) u := by
        convert hs.pow 2 using 1; ring
      have hs3 : HasDerivAt (fun y => ((y - u0) / (u1 - u0)) ^ 3)
          (3 * ((u - u0) / (u1 - u0)) ^ 2 * (1 / (u1 - u0))) u := by
        convert hs.pow 3 using 1
      have hA := ((hs.sub hs2).add (hs3.div_const 3)).const_mul (L0 * G0)
      have hB := ((hs2.div_const 2).sub (hs3.div_const 3)).const_mul (L0 * G1 + L1 * G0)
      have hC := (hs3.div_const 3).const_mul (L1 * G1)
      convert ((hA.add hB).add hC).const_mul (u1 - u0) using 1
      field_simp; ring
    have hint : IntervalIntegrable (fun u : ℝ =>
        let s := (u - u0) / (u1 - u0)
        ((1 - s) * L0 + s * L1) * ((1 - s) * G0 + s * G1)) MeasureTheory.volume u0 u1 :=
      (by fun_prop : Continuous _).intervalIntegrable u0 u1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hs1 : (u1 - u0) / (u1 - u0) = 1 := div_self hd
    simp only [sub_self, zero_div, hs1]
    ring

private lemma f1_secant_bound (a u0 u1 L0 L1 : ℝ)
    (ha0 : 0 < a) (hzu0 : 2 - 2 * a ≤ u0) (hu01 : u0 ≤ u1) (hu1a : u1 ≤ a) (ha1 : a < 1)
    (hL0 : Real.log (a / (2 - a - u0)) ≤ L0)
    (hL1 : Real.log (a / (2 - a - u1)) ≤ L1) :
    intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u)))
        u0 u1 MeasureTheory.volume ≤
      (u1 - u0) * (2 * L0 / (u0 * (2 - u0)) + L0 / (u1 * (2 - u1)) +
        L1 / (u0 * (2 - u0)) + 2 * L1 / (u1 * (2 - u1))) / 6 := by
  by_cases heq : u0 = u1
  · subst heq; simp
  · have hlt : u0 < u1 := lt_of_le_of_ne hu01 heq
    have hd : 0 < u1 - u0 := sub_pos.mpr hlt
    have hu0_pos : 0 < u0 := by linarith
    let G0 : ℝ := 1 / (u0 * (2 - u0))
    let G1 : ℝ := 1 / (u1 * (2 - u1))
    let rhs : ℝ → ℝ := fun u =>
      let s := (u - u0) / (u1 - u0)
      ((1 - s) * L0 + s * L1) * ((1 - s) * G0 + s * G1)
    have hcont_lhs : ContinuousOn (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u)))
        (Set.Icc u0 u1) := by
      intro u hu
      have hden_log : 2 - a - u ≠ 0 := by linarith [hu.2, ha1]
      have harg_ne : a / (2 - a - u) ≠ 0 := div_ne_zero ha0.ne' hden_log
      have hden : u * (2 - u) ≠ 0 := mul_ne_zero (by linarith [hu.1]) (by linarith [hu.2])
      exact ((((continuousAt_const.div (continuousAt_const.sub continuousAt_id) hden_log).log harg_ne).div
        (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hden)).continuousWithinAt
    have hcont_rhs : ContinuousOn rhs (Set.Icc u0 u1) := (by fun_prop : Continuous rhs).continuousOn
    have hmono : ∀ u ∈ Set.Icc u0 u1, Real.log (a / (2 - a - u)) / (u * (2 - u)) ≤ rhs u := by
      intro u hu
      let s := (u - u0) / (u1 - u0)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hu.1) hd.le
      have hs1 : s ≤ 1 := (div_le_one hd).mpr (by linarith [hu.2])
      have h2au_eq : (1 - s) * (2 - a - u0) + s * (2 - a - u1) = 2 - a - u := by
        dsimp only [s]; field_simp; ring
      have hm0 : 2 - a - u0 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
      have hm1 : 2 - a - u1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hm0 hm1
        (show 0 ≤ 1 - s by linarith) hs0 (by ring)
      simp only [smul_eq_mul] at hconc
      rw [h2au_eq] at hconc
      have hlog_u0 : Real.log (a / (2 - a - u0)) = Real.log a - Real.log (2 - a - u0) :=
        Real.log_div ha0.ne' (by linarith)
      have hlog_u1 : Real.log (a / (2 - a - u1)) = Real.log a - Real.log (2 - a - u1) :=
        Real.log_div ha0.ne' (by linarith)
      have hlog_u : Real.log (a / (2 - a - u)) = Real.log a - Real.log (2 - a - u) :=
        Real.log_div ha0.ne' (by linarith [hu.2])
      have hL_le : Real.log (a / (2 - a - u)) ≤ (1 - s) * L0 + s * L1 := by
        have h1 : Real.log (a / (2 - a - u)) ≤
            (1 - s) * Real.log (a / (2 - a - u0)) + s * Real.log (a / (2 - a - u1)) := by
          rw [hlog_u, hlog_u0, hlog_u1]; linarith
        nlinarith
      have hL_nonneg : 0 ≤ Real.log (a / (2 - a - u)) :=
        Real.log_nonneg ((one_le_div (by linarith [hu.2])).mpr (by linarith [hu.1]))
      have hG_le : 1 / (u * (2 - u)) ≤ (1 - s) * G0 + s * G1 := by
        have := inv_prod_secant_le hu0_pos hu01 (by linarith) hu.1 hu.2
        simpa only [heq, ↓reduceIte, G0, G1, div_eq_mul_inv, one_mul, s] using this
      have hG_nonneg : 0 ≤ 1 / (u * (2 - u)) := by
        apply div_nonneg zero_le_one; nlinarith [hu.1, hu.2]
      calc Real.log (a / (2 - a - u)) / (u * (2 - u))
          = Real.log (a / (2 - a - u)) * (1 / (u * (2 - u))) := by ring
        _ ≤ ((1 - s) * L0 + s * L1) * ((1 - s) * G0 + s * G1) := by
            have hL0_rhs : 0 ≤ (1 - s) * L0 + s * L1 := le_trans hL_nonneg hL_le
            exact mul_le_mul hL_le hG_le hG_nonneg hL0_rhs
    have hint_le : intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u)))
        u0 u1 MeasureTheory.volume ≤ intervalIntegral rhs u0 u1 MeasureTheory.volume :=
      intervalIntegral.integral_mono_on hu01
        (hcont_lhs.intervalIntegrable_of_Icc hu01)
        (hcont_rhs.intervalIntegrable_of_Icc hu01) hmono
    have heval := integral_bilinear u0 u1 L0 L1 G0 G1 hu01
    refine le_trans hint_le (le_of_eq ?_)
    rw [heval]; dsimp only [G0, G1]; ring

private lemma f2_tangent_bound (z u0 u1 Lm : ℝ)
    (hz : 0 < z) (h2zu0 : 2 * z ≤ u0) (hu01 : u0 ≤ u1) (hu12 : u1 < 2)
    (hLm : Real.log (((u0 + u1) / 2 - z) / z) ≤ Lm) :
    let um := (u0 + u1) / 2
    let L0 := Lm - (u1 - u0) / (2 * (um - z))
    let L1 := Lm + (u1 - u0) / (2 * (um - z))
    let G0 := 2 / (u0 * (2 - u0))
    let G1 := 2 / (u1 * (2 - u1))
    intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((u - z) / z))
        u0 u1 MeasureTheory.volume ≤
      (u1 - u0) * (2 * L0 * G0 + L0 * G1 + L1 * G0 + 2 * L1 * G1) / 6 := by
  intro um L0 L1 G0 G1
  by_cases heq : u0 = u1
  · subst heq; simp
  · have hlt : u0 < u1 := lt_of_le_of_ne hu01 heq
    have hd : 0 < u1 - u0 := sub_pos.mpr hlt
    have hu0_pos : 0 < u0 := by linarith
    have hum_z : 0 < um - z := by dsimp only [um]; linarith
    let rhs : ℝ → ℝ := fun u =>
      let s := (u - u0) / (u1 - u0)
      ((1 - s) * L0 + s * L1) * ((1 - s) * G0 + s * G1)
    have hcont_lhs : ContinuousOn (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((u - z) / z))
        (Set.Icc u0 u1) := by
      intro u hu
      have hden : u * (2 - u) ≠ 0 := mul_ne_zero (by linarith [hu.1]) (by linarith [hu.2])
      have harg : (u - z) / z ≠ 0 := div_ne_zero (by linarith [hu.1]) hz.ne'
      exact ((continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hden).mul
        (((continuousAt_id.sub continuousAt_const).div_const z).log harg)).continuousWithinAt
    have hcont_rhs : ContinuousOn rhs (Set.Icc u0 u1) := (by fun_prop : Continuous rhs).continuousOn
    have hmono : ∀ u ∈ Set.Icc u0 u1, (2 / (u * (2 - u))) * Real.log ((u - z) / z) ≤ rhs u := by
      intro u hu
      let s := (u - u0) / (u1 - u0)
      have huz : 0 < u - z := by linarith [hu.1]
      have hlog_split : Real.log ((u - z) / z) = Real.log ((um - z) / z) + Real.log ((u - z) / (um - z)) := by
        rw [← Real.log_mul (div_pos hum_z hz).ne' (div_pos huz hum_z).ne']
        congr 1; field_simp
      have hlog_tan : Real.log ((u - z) / (um - z)) ≤ (u - z) / (um - z) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos huz hum_z)
      have hlin_eq : Lm + ((u - z) / (um - z) - 1) = (1 - s) * L0 + s * L1 := by
        have hne1 : u1 - u0 ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
        have hne2 : um - z ≠ 0 := hum_z.ne'
        have hL0L1 : L1 - L0 = (u1 - u0) / (um - z) := by
          dsimp only [L0, L1]; field_simp; ring
        have hL0_eq : L0 = Lm - (u1 - u0) / (2 * (um - z)) := rfl
        have hrhs : (1 - s) * L0 + s * L1 = L0 + s * (L1 - L0) := by ring
        rw [hrhs, hL0L1, hL0_eq]
        dsimp only [s, um]
        have hne3 : (u0 + u1) / 2 - z ≠ 0 := hum_z.ne'
        have hne4 : -(z * 2) + u0 + u1 ≠ 0 := by linarith
        field_simp [hne1, hne3]
        apply mul_right_cancel₀ hne4
        have hinv : (-(z * 2) + u0 + u1)⁻¹ * (-(z * 2) + u0 + u1) = 1 := inv_mul_cancel₀ hne4
        linear_combination (u * 2 - z * 2 - u * 2 + u0 + u1) * hinv
      have hL_le : Real.log ((u - z) / z) ≤ (1 - s) * L0 + s * L1 := by linarith
      have hL_nonneg : 0 ≤ Real.log ((u - z) / z) :=
        Real.log_nonneg ((one_le_div hz).mpr (by linarith [hu.1]))
      have hG_le : 2 / (u * (2 - u)) ≤ (1 - s) * G0 + s * G1 := by
        have h1 := inv_prod_secant_le hu0_pos hu01 (by linarith) hu.1 hu.2
        simp only [heq, ↓reduceIte] at h1
        dsimp only [G0, G1, s]
        have h2a : 2 * ((1 - (u - u0) / (u1 - u0)) / (u0 * (2 - u0))) =
            (1 - (u - u0) / (u1 - u0)) * (2 / (u0 * (2 - u0))) := by ring
        have h2b : 2 * ((u - u0) / (u1 - u0) / (u1 * (2 - u1))) =
            (u - u0) / (u1 - u0) * (2 / (u1 * (2 - u1))) := by ring
        have h2c : 2 * (1 / (u * (2 - u))) = 2 / (u * (2 - u)) := by ring
        linarith
      have hG_nonneg : 0 ≤ 2 / (u * (2 - u)) := by
        apply div_nonneg (by norm_num); nlinarith [hu.1, hu.2]
      calc (2 / (u * (2 - u))) * Real.log ((u - z) / z)
          = Real.log ((u - z) / z) * (2 / (u * (2 - u))) := by ring
        _ ≤ ((1 - s) * L0 + s * L1) * ((1 - s) * G0 + s * G1) :=
            mul_le_mul hL_le hG_le hG_nonneg (le_trans hL_nonneg hL_le)
    have hint_le : intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((u - z) / z))
        u0 u1 MeasureTheory.volume ≤ intervalIntegral rhs u0 u1 MeasureTheory.volume :=
      intervalIntegral.integral_mono_on hu01
        (hcont_lhs.intervalIntegrable_of_Icc hu01)
        (hcont_rhs.intervalIntegrable_of_Icc hu01) hmono
    exact le_trans hint_le (le_of_eq (integral_bilinear u0 u1 L0 L1 G0 G1 hu01))

private lemma f1_cont (a u0 u1 : ℝ) (ha0 : 0 < a) (h0 : 0 < u0) (hle : u0 ≤ u1)
    (h1 : u1 ≤ a) (ha1 : a < 1) :
    IntervalIntegrable (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u)))
      MeasureTheory.volume u0 u1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc hle fun u hu => ?_
  have hden_log : 2 - a - u ≠ 0 := by linarith [hu.2, ha1]
  have harg_ne : a / (2 - a - u) ≠ 0 := div_ne_zero ha0.ne' hden_log
  have hden : u * (2 - u) ≠ 0 := mul_ne_zero (by linarith [hu.1]) (by linarith [hu.2])
  exact ((((continuousAt_const.div (continuousAt_const.sub continuousAt_id) hden_log).log harg_ne).div
    (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hden)).continuousWithinAt

private lemma f1_seg_le (a u0 u1 L0 L1 r : ℝ)
    (ha0 : 0 < a) (hzu0 : 2 - 2 * a ≤ u0) (hu01 : u0 ≤ u1) (hu1a : u1 ≤ a) (ha1 : a < 1)
    (hL0 : Real.log (a / (2 - a - u0)) ≤ L0)
    (hL1 : Real.log (a / (2 - a - u1)) ≤ L1)
    (hr : (u1 - u0) * (2 * L0 / (u0 * (2 - u0)) + L0 / (u1 * (2 - u1)) +
      L1 / (u0 * (2 - u0)) + 2 * L1 / (u1 * (2 - u1))) / 6 ≤ r) :
    intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u)))
      u0 u1 MeasureTheory.volume ≤ r :=
  le_trans (f1_secant_bound a u0 u1 L0 L1 ha0 hzu0 hu01 hu1a ha1 hL0 hL1) hr

private lemma f1_int_add (a u0 u1 u2 : ℝ)
    (h0 : 0 < u0) (h01 : u0 ≤ u1) (h12 : u1 ≤ u2) (h2 : u2 ≤ a) (ha1 : a < 1) :
    intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u)))
        u0 u2 MeasureTheory.volume =
      intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u)))
        u0 u1 MeasureTheory.volume +
      intervalIntegral (fun u : ℝ => Real.log (a / (2 - a - u)) / (u * (2 - u)))
        u1 u2 MeasureTheory.volume :=
  have ha0 : 0 < a := by linarith
  (intervalIntegral.integral_add_adjacent_intervals
    (f1_cont a u0 u1 ha0 h0 h01 (le_trans h12 h2) ha1)
    (f1_cont a u1 u2 ha0 (lt_of_lt_of_le h0 h01) h12 h2 ha1)).symm

private lemma f1_87_bound :
    intervalIntegral (fun u : ℝ => Real.log ((87 / 100 : ℝ) / (2 - (87 / 100 : ℝ) - u)) / (u * (2 - u)))
      (13 / 50 : ℝ) (87 / 100 : ℝ) MeasureTheory.volume ≤ (3429 / 10000 : ℝ) := by
  have l0 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 13 / 50)) ≤ 0 := by
    have : (87 / 100 : ℝ) / (2 - 87 / 100 - 13 / 50) = 1 := by norm_num
    rw [this, Real.log_one]
  have l1 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 321 / 1000)) ≤ 727 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l2 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 191 / 500)) ≤ 1511 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l3 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 443 / 1000)) ≤ 1181 / 5000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l4 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 63 / 125)) ≤ 823 / 2500 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l5 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 113 / 200)) ≤ 4317 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l6 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 313 / 500)) ≤ 273 / 500 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l7 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 687 / 1000)) ≤ 27 / 40 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l8 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 187 / 250)) ≤ 8231 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l9 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 809 / 1000)) ≤ 9971 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l10 : Real.log ((87 / 100 : ℝ) / (2 - 87 / 100 - 87 / 100)) ≤ 12079 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have s0 := f1_seg_le (87/100) (13/50) (321/1000) 0 (727/10000) (219/50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l0 l1 (by norm_num)
  have s1 := f1_seg_le (87/100) (321/1000) (191/500) (727/10000) (1511/10000) (147/12500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l1 l2 (by norm_num)
  have s2 := f1_seg_le (87/100) (191/500) (443/1000) (1511/10000) (1181/5000) (361/20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l2 l3 (by norm_num)
  have s3 := f1_seg_le (87/100) (443/1000) (63/125) (1181/5000) (823/2500) (597/25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l3 l4 (by norm_num)
  have s4 := f1_seg_le (87/100) (63/125) (113/200) (823/2500) (4317/10000) (1483/50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l4 l5 (by norm_num)
  have s5 := f1_seg_le (87/100) (113/200) (313/500) (4317/10000) (273/500) (3569/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l5 l6 (by norm_num)
  have s6 := f1_seg_le (87/100) (313/500) (687/1000) (273/500) (27/40) (2113/50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l6 l7 (by norm_num)
  have s7 := f1_seg_le (87/100) (687/1000) (187/250) (27/40) (8231/10000) (497/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l7 l8 (by norm_num)
  have s8 := f1_seg_le (87/100) (187/250) (809/1000) (8231/10000) (9971/10000) (5843/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l8 l9 (by norm_num)
  have s9 := f1_seg_le (87/100) (809/1000) (87/100) (9971/10000) (12079/10000) (6909/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l9 l10 (by norm_num)
  rw [f1_int_add (87/100) (13/50) (321/1000) (87/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (87/100) (321/1000) (191/500) (87/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (87/100) (191/500) (443/1000) (87/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (87/100) (443/1000) (63/125) (87/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (87/100) (63/125) (113/200) (87/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (87/100) (113/200) (313/500) (87/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (87/100) (313/500) (687/1000) (87/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (87/100) (687/1000) (187/250) (87/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (87/100) (187/250) (809/1000) (87/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  linarith

private lemma part6_integral_87 :
    (4 / 3 : ℝ) *
        intervalIntegral (fun u : ℝ => Real.log ((87 / 100 : ℝ) / (2 - (87 / 100 : ℝ) - u)) / (u * (2 - u)))
          (13 / 50 : ℝ) (87 / 100 : ℝ) MeasureTheory.volume +
      intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((u - 13 / 50) / (13 / 50)))
          (113 / 150 : ℝ) (87 / 100 : ℝ) MeasureTheory.volume < (64 / 100 : ℝ) := by
  have h1 := f1_87_bound
  have hm : Real.log ((((113 / 150 : ℝ) + (87 / 100 : ℝ)) / 2 - 13 / 50) / (13 / 50)) ≤ 7523 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have h2 := f2_tangent_bound (13 / 50) (113 / 150) (87 / 100) (7523 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm
  have h2' : intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((u - 13 / 50) / (13 / 50)))
      (113 / 150 : ℝ) (87 / 100 : ℝ) MeasureTheory.volume ≤ (9127 / 50000 : ℝ) := by
    refine le_trans h2 (by norm_num)
  linarith

private lemma f1_888_bound :
    intervalIntegral (fun u : ℝ => Real.log ((111 / 125 : ℝ) / (2 - (111 / 125 : ℝ) - u)) / (u * (2 - u)))
      (28 / 125 : ℝ) (111 / 125 : ℝ) MeasureTheory.volume ≤ (41437 / 100000 : ℝ) := by
  have l0 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 28 / 125)) ≤ 0 := by
    have : (111 / 125 : ℝ) / (2 - 111 / 125 - 28 / 125) = 1 := by norm_num
    rw [this, Real.log_one]
  have l1 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 363 / 1250)) ≤ 389 / 5000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l2 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 223 / 625)) ≤ 81 / 500 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l3 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 529 / 1250)) ≤ 2541 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l4 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 306 / 625)) ≤ 1777 / 5000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l5 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 139 / 250)) ≤ 4683 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l6 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 389 / 625)) ≤ 2977 / 5000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l7 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 861 / 1250)) ≤ 1853 / 2500 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l8 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 472 / 625)) ≤ 9119 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l9 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 1027 / 1250)) ≤ 5589 / 5000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have l10 : Real.log ((111 / 125 : ℝ) / (2 - 111 / 125 - 111 / 125)) ≤ 13777 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have s0 := f1_seg_le (111/125) (28/125) (363/1250) 0 (389/5000) (141/25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l0 l1 (by norm_num)
  have s1 := f1_seg_le (111/125) (363/1250) (223/625) (389/5000) (81/500) (1467/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l1 l2 (by norm_num)
  have s2 := f1_seg_le (111/125) (223/625) (529/1250) (81/500) (2541/10000) (2203/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l2 l3 (by norm_num)
  have s3 := f1_seg_le (111/125) (529/1250) (306/625) (2541/10000) (1777/5000) (2877/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l3 l4 (by norm_num)
  have s4 := f1_seg_le (111/125) (306/625) (139/250) (1777/5000) (4683/10000) (1773/50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l4 l5 (by norm_num)
  have s5 := f1_seg_le (111/125) (139/250) (389/625) (4683/10000) (2977/5000) (2127/50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l5 l6 (by norm_num)
  have s6 := f1_seg_le (111/125) (389/625) (861/1250) (2977/5000) (1853/2500) (63/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l6 l7 (by norm_num)
  have s7 := f1_seg_le (111/125) (861/1250) (472/625) (1853/2500) (9119/10000) (2977/50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l7 l8 (by norm_num)
  have s8 := f1_seg_le (111/125) (472/625) (1027/1250) (9119/10000) (5589/5000) (7061/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l8 l9 (by norm_num)
  have s9 := f1_seg_le (111/125) (1027/1250) (111/125) (5589/5000) (13777/10000) (8471/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) l9 l10 (by norm_num)
  rw [f1_int_add (111/125) (28/125) (363/1250) (111/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (111/125) (363/1250) (223/625) (111/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (111/125) (223/625) (529/1250) (111/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (111/125) (529/1250) (306/625) (111/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (111/125) (306/625) (139/250) (111/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (111/125) (139/250) (389/625) (111/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (111/125) (389/625) (861/1250) (111/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (111/125) (861/1250) (472/625) (111/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [f1_int_add (111/125) (472/625) (1027/1250) (111/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  linarith

private lemma part7_integral_888 :
    (4 / 3 : ℝ) *
        intervalIntegral (fun u : ℝ => Real.log ((111 / 125 : ℝ) / (2 - (111 / 125 : ℝ) - u)) / (u * (2 - u)))
          (28 / 125 : ℝ) (111 / 125 : ℝ) MeasureTheory.volume +
      intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((u - 28 / 125) / (28 / 125)))
          (278 / 375 : ℝ) (111 / 125 : ℝ) MeasureTheory.volume < (85 / 100 : ℝ) := by
  have h1 := f1_888_bound
  have hm : Real.log ((((278 / 375 : ℝ) + (111 / 125 : ℝ)) / 2 - 28 / 125) / (28 / 125)) ≤ 9697 / 10000 :=
    log_ub_4_le _ _ (by norm_num) (by norm_num)
  have h2 := f2_tangent_bound (28 / 125) (278 / 375) (111 / 125) (9697 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm
  have h2' : intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((u - 28 / 125) / (28 / 125)))
      (278 / 375 : ℝ) (111 / 125 : ℝ) MeasureTheory.volume ≤ (2961 / 10000 : ℝ) := by
    refine le_trans h2 (by norm_num)
  linarith

theorem Conjectures.Goldbach.RoughSplitGraphNarrowBandSieve : (by
  classical
  exact
    (∀ (k : ℕ) (t : Fin k → ℝ) (qCut cQI : ℝ), 1 ≤ k → 2 * qCut ≤ cQI →
      let Q : Finset (Fin k) := Finset.univ.filter (fun i => t i < qCut)
      let I : Finset (Fin k) := Finset.univ.filter (fun i => qCut ≤ t i)
      let dU : Fin k → ℕ := fun u => (Q.filter (fun v => t v + t u < cQI)).card
      let E : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p => p.1 < p.2 ∧ min (t p.1) (t p.2) < qCut ∧ t p.1 + t p.2 < cQI)
      let T : Finset (Fin k × Fin k × Fin k) :=
        Finset.univ.filter (fun tr =>
          tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
          min (t tr.1) (t tr.2.1) < qCut ∧ t tr.1 + t tr.2.1 < cQI ∧
          min (t tr.1) (t tr.2.2) < qCut ∧ t tr.1 + t tr.2.2 < cQI ∧
          min (t tr.2.1) (t tr.2.2) < qCut ∧ t tr.2.1 + t tr.2.2 < cQI)
      ((1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) =
        if Q.card = 0 then (1 : ℤ) - (k : ℤ)
        else -((Nat.choose (Q.card - 1) 3 : ℤ) +
          ((I.filter (fun u => dU u = 0)).card : ℤ) +
          ∑ u ∈ I.filter (fun u => 1 ≤ dU u), (Nat.choose (dU u - 1) 2 : ℤ))) ∧
      ((1 : ℤ) - (k : ℤ) + (E.card : ℤ) - (T.card : ℤ) ≤ 0)) ∧
    (∀ (X a qCut : ℝ) (m : ℕ),
      1 ≤ X → (2 / 3 : ℝ) < a → a < 1 → 0 < qCut → 3 * qCut ≤ 2 - a → X ≤ (m : ℝ) →
      let A : ℝ := X ^ (a / 2)
      let Z : ℝ := X ^ (1 - a)
      let Qcut : ℝ := X ^ (qCut / 2)
      let Cqi : ℝ := X ^ ((2 - a - qCut) / 2)
      let roughP : ℕ → Finset ℕ := fun d => d.primeFactors.filter (fun p => Z ≤ (p : ℝ))
      let dZ : ℕ → ℕ := fun d => ∏ p ∈ roughP d, p
      let jD : ℕ → ℕ := fun d => (roughP d).card
      let hSplit : ℝ :=
        ∑ d ∈ m.divisors.filter (fun d : ℕ =>
          (d : ℝ) < A ∧
          (jD d ≤ 1 ∨
            (jD d = 2 ∧ (∃ p ∈ roughP d, (p : ℝ) < Qcut) ∧ (dZ d : ℝ) < Cqi) ∨
            jD d = 3)),
          (ArithmeticFunction.moebius d : ℝ)
      let gSplit : ℝ :=
        if (∃ u v : ℕ, u * v = m ∧ A ≤ (u : ℝ) ∧ A ≤ (v : ℝ)) then hSplit else 0
      hSplit - gSplit ≤ if m.Prime then (1 : ℝ) else 0) ∧
    (∀ (a : ℝ) (t : Fin 3 → ℝ),
      (4 / 5 : ℝ) < a → a < (10 / 11 : ℝ) →
      let z : ℝ := 2 - 2 * a
      let c : ℝ := (2 / 3 : ℝ) * (2 - a)
      (∀ i : Fin 3, z ≤ t i) → (∑ i : Fin 3, t i) < a →
      ∀ i j : Fin 3, i ≠ j → t i + t j < c) ∧
    (∀ (a : ℝ) (t : Fin 4 → ℝ),
      (4 / 5 : ℝ) < a → a < (8 / 9 : ℝ) →
      let z : ℝ := 2 - 2 * a
      let c : ℝ := (2 / 3 : ℝ) * (2 - a)
      (∀ i : Fin 4, z ≤ t i ∧ t i < a) → (∑ i : Fin 4, t i) = 2 →
      (∀ i j : Fin 4, i ≠ j → t i + t j < a ∨ 2 - a < t i + t j) →
      let pairsA := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ t p.1 + t p.2 < a)
      let pairsC := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ t p.1 + t p.2 < c)
      let pairsBand := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ c ≤ t p.1 + t p.2 ∧ t p.1 + t p.2 < a)
      let triplesA := Finset.univ.filter (fun tr : Fin 4 × Fin 4 × Fin 4 =>
        tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧ t tr.1 + t tr.2.1 + t tr.2.2 < a)
      pairsA.card = 3 ∧ triplesA.card = 0 ∧
      -((1 : ℤ) - 4 + (pairsC.card : ℤ)) = (pairsBand.card : ℤ)) ∧
    (∀ (a : ℝ) (r : ℕ) (t : Fin r → ℝ),
      (4 / 5 : ℝ) < a → a < (8 / 9 : ℝ) → 8 ≤ r →
      (∀ i : Fin r, 2 - 2 * a ≤ t i) → (∑ i : Fin r, t i) = 2 →
      ∃ S : Finset (Fin r), S.card = 4 ∧ a < ∑ i ∈ S, t i ∧ ∑ i ∈ S, t i < 2 - a) ∧
    ((4 / 3 : ℝ) *
        intervalIntegral (fun u : ℝ => Real.log ((87 / 100 : ℝ) / (2 - (87 / 100 : ℝ) - u)) / (u * (2 - u)))
          (13 / 50 : ℝ) (87 / 100 : ℝ) MeasureTheory.volume +
      intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((u - 13 / 50) / (13 / 50)))
          (113 / 150 : ℝ) (87 / 100 : ℝ) MeasureTheory.volume < (64 / 100 : ℝ)) ∧
    ((4 / 3 : ℝ) *
        intervalIntegral (fun u : ℝ => Real.log ((111 / 125 : ℝ) / (2 - (111 / 125 : ℝ) - u)) / (u * (2 - u)))
          (28 / 125 : ℝ) (111 / 125 : ℝ) MeasureTheory.volume +
      intervalIntegral (fun u : ℝ => (2 / (u * (2 - u))) * Real.log ((u - 28 / 125) / (28 / 125)))
          (278 / 375 : ℝ) (111 / 125 : ℝ) MeasureTheory.volume < (85 / 100 : ℝ))) := by
  classical
  exact ⟨part1_split_graph, part2_split_sieve, part3_three_factor, part4_four_factor,
    part5_r_ge_eight, part6_integral_87, part7_integral_888⟩
