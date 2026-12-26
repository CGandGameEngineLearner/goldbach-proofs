import Mathlib
import Conjectures.SampleCompression.PentagonProperRate.Helper

namespace Conjectures.SampleCompression.PentagonProperRateAux

open scoped BigOperators
open Finset Filter Topology

/-! ## Part 7: 1D x 1D Minimax Theorem via `isConnected_Icc` -/

lemma log_PPoly_concave {s : Fin 243} (hs : isReal3 s = true) (hs0 : s.val ≠ 0) (t : ℝ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => Real.log (PPoly s u (Real.exp t))) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have haff : PPoly s (a * u₁ + b * u₂) (Real.exp t) =
      a * PPoly s u₁ (Real.exp t) + b * PPoly s u₂ (Real.exp t) := by
    unfold PPoly cPoly
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have h1 : 1 - (a * u₁ + b * u₂) = a * (1 - u₁) + b * (1 - u₂) := by linarith
    rw [h1]; ring
  have hp1 : 0 < PPoly s u₁ (Real.exp t) :=
    lt_of_lt_of_le (by norm_num) (PPoly_ge_tenth hs hs0 hu₁.1 hu₁.2 (Real.exp_pos t).le)
  have hp2 : 0 < PPoly s u₂ (Real.exp t) :=
    lt_of_lt_of_le (by norm_num) (PPoly_ge_tenth hs hs0 hu₂.1 hu₂.2 (Real.exp_pos t).le)
  have ham := Real.geom_mean_le_arith_mean2_weighted ha hb hp1.le hp2.le hab
  have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hp1 a) (Real.rpow_pos_of_pos hp2 b)) ham
  rw [Real.log_mul (Real.rpow_pos_of_pos hp1 a).ne' (Real.rpow_pos_of_pos hp2 b).ne',
    Real.log_rpow hp1, Real.log_rpow hp2] at hlog
  simpa [smul_eq_mul, haff] using hlog

lemma log_PPoly_convex {s : Fin 243} (hs : isReal3 s = true) (hs0 : s.val ≠ 0)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ConvexOn ℝ Set.univ (fun t => Real.log (PPoly s u (Real.exp t))) := by
  refine ⟨convex_univ, ?_⟩
  intro t₁ _ t₂ _ a b ha hb hab
  have hp1 : 0 < PPoly s u (Real.exp t₁) :=
    lt_of_lt_of_le (by norm_num) (PPoly_ge_tenth hs hs0 hu0 hu1 (Real.exp_pos t₁).le)
  have hp2 : 0 < PPoly s u (Real.exp t₂) :=
    lt_of_lt_of_le (by norm_num) (PPoly_ge_tenth hs hs0 hu0 hu1 (Real.exp_pos t₂).le)
  have hsum : PPoly s u (Real.exp (a * t₁ + b * t₂)) ≤
      (PPoly s u (Real.exp t₁)) ^ a * (PPoly s u (Real.exp t₂)) ^ b := by
    have hdiv : PPoly s u (Real.exp (a * t₁ + b * t₂)) /
        ((PPoly s u (Real.exp t₁)) ^ a * (PPoly s u (Real.exp t₂)) ^ b) ≤ 1 := by
      have hp1' : 0 < ∑ k : Fin 6, cPoly s u k * Real.exp t₁ ^ k.val := hp1
      have hp2' : 0 < ∑ k : Fin 6, cPoly s u k * Real.exp t₂ ^ k.val := hp2
      unfold PPoly
      rw [Finset.sum_div]
      have hterm : ∀ d : Fin 6,
          cPoly s u d * Real.exp (a * t₁ + b * t₂) ^ d.val /
            ((∑ k : Fin 6, cPoly s u k * Real.exp t₁ ^ k.val) ^ a *
             (∑ k : Fin 6, cPoly s u k * Real.exp t₂ ^ k.val) ^ b) ≤
          a * (cPoly s u d * Real.exp t₁ ^ d.val /
               ∑ k : Fin 6, cPoly s u k * Real.exp t₁ ^ k.val) +
          b * (cPoly s u d * Real.exp t₂ ^ d.val /
               ∑ k : Fin 6, cPoly s u k * Real.exp t₂ ^ k.val) := by
        intro d
        have hcd := cPoly_nonneg hs hs0 hu0 hu1 d
        have hx : 0 ≤ cPoly s u d * Real.exp t₁ ^ d.val /
            ∑ k : Fin 6, cPoly s u k * Real.exp t₁ ^ k.val :=
          div_nonneg (mul_nonneg hcd (pow_nonneg (Real.exp_pos _).le _)) hp1'.le
        have hy : 0 ≤ cPoly s u d * Real.exp t₂ ^ d.val /
            ∑ k : Fin 6, cPoly s u k * Real.exp t₂ ^ k.val :=
          div_nonneg (mul_nonneg hcd (pow_nonneg (Real.exp_pos _).le _)) hp2'.le
        have ham := Real.geom_mean_le_arith_mean2_weighted ha hb hx hy hab
        refine le_trans (le_of_eq ?_) ham
        rw [Real.div_rpow (mul_nonneg hcd (pow_nonneg (Real.exp_pos _).le _)) hp1'.le,
          Real.div_rpow (mul_nonneg hcd (pow_nonneg (Real.exp_pos _).le _)) hp2'.le,
          div_mul_div_comm]
        congr 1
        rw [Real.mul_rpow hcd (pow_nonneg (Real.exp_pos _).le _),
          Real.mul_rpow hcd (pow_nonneg (Real.exp_pos _).le _)]
        have hc_comb : cPoly s u d ^ a * cPoly s u d ^ b = cPoly s u d := by
          by_cases hcz : cPoly s u d = 0
          · rcases eq_or_lt_of_le ha with rfl | ha'
            · simp [hcz, show b = 1 by linarith]
            · rw [hcz, Real.zero_rpow ha'.ne', zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne hcd (Ne.symm hcz)), hab, Real.rpow_one]
        have he_comb : (Real.exp t₁ ^ d.val) ^ a * (Real.exp t₂ ^ d.val) ^ b =
            Real.exp (a * t₁ + b * t₂) ^ d.val := by
          simp only [← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_add]
          congr 1; ring
        calc cPoly s u d * Real.exp (a * t₁ + b * t₂) ^ d.val
            = (cPoly s u d ^ a * cPoly s u d ^ b) *
              ((Real.exp t₁ ^ d.val) ^ a * (Real.exp t₂ ^ d.val) ^ b) := by rw [hc_comb, he_comb]
          _ = cPoly s u d ^ a * (Real.exp t₁ ^ d.val) ^ a *
              (cPoly s u d ^ b * (Real.exp t₂ ^ d.val) ^ b) := by ring
      calc ∑ d : Fin 6, cPoly s u d * Real.exp (a * t₁ + b * t₂) ^ d.val /
            ((∑ k : Fin 6, cPoly s u k * Real.exp t₁ ^ k.val) ^ a *
             (∑ k : Fin 6, cPoly s u k * Real.exp t₂ ^ k.val) ^ b)
          ≤ ∑ d : Fin 6,
              (a * (cPoly s u d * Real.exp t₁ ^ d.val /
                   ∑ k : Fin 6, cPoly s u k * Real.exp t₁ ^ k.val) +
               b * (cPoly s u d * Real.exp t₂ ^ d.val /
                   ∑ k : Fin 6, cPoly s u k * Real.exp t₂ ^ k.val)) :=
            Finset.sum_le_sum fun d _ => hterm d
        _ = a * ((∑ d : Fin 6, cPoly s u d * Real.exp t₁ ^ d.val) /
                 (∑ k : Fin 6, cPoly s u k * Real.exp t₁ ^ k.val)) +
            b * ((∑ d : Fin 6, cPoly s u d * Real.exp t₂ ^ d.val) /
                 (∑ k : Fin 6, cPoly s u k * Real.exp t₂ ^ k.val)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.sum_div, ← Finset.sum_div]
        _ = 1 := by rw [div_self hp1'.ne', div_self hp2'.ne']; linarith
    exact (div_le_one (mul_pos (Real.rpow_pos_of_pos hp1 a) (Real.rpow_pos_of_pos hp2 b))).mp hdiv
  have hp_ab : 0 < PPoly s u (Real.exp (a * t₁ + b * t₂)) :=
    lt_of_lt_of_le (by norm_num) (PPoly_ge_tenth hs hs0 hu0 hu1 (Real.exp_pos _).le)
  have hlog := Real.log_le_log hp_ab hsum
  rw [Real.log_mul (Real.rpow_pos_of_pos hp1 a).ne' (Real.rpow_pos_of_pos hp2 b).ne',
    Real.log_rpow hp1, Real.log_rpow hp2] at hlog
  simpa [smul_eq_mul] using hlog

lemma minimax_1d {g : ℝ → ℝ → ℝ} {a δ : ℝ}
    (hcont : ∀ t ∈ Set.Icc a 0, ContinuousOn (fun u => g u t) (Set.Icc 0 1))
    (hconc : ∀ t ∈ Set.Icc a 0, ConcaveOn ℝ (Set.Icc 0 1) (fun u => g u t))
    (hconv : ∀ u ∈ Set.Icc 0 1, ConvexOn ℝ (Set.Icc a 0) (fun t => g u t))
    (hpt : ∀ t ∈ Set.Icc a 0, ∃ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ g u t) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc a 0, δ ≤ g u t := by
  by_cases ha : a > 0
  · refine ⟨0, ⟨le_rfl, by norm_num⟩, fun t ht => absurd (ht.1.trans ht.2) (not_le_of_gt ha)⟩
  push Not at ha
  have hpair : ∀ t₁ ∈ Set.Icc a 0, ∀ t₂ ∈ Set.Icc a 0,
      ∃ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ g u t₁ ∧ δ ≤ g u t₂ := by
    intro t₁ ht₁ t₂ ht₂
    by_contra hnone
    push Not at hnone
    let I₁ := {u ∈ Set.Icc (0 : ℝ) 1 | δ ≤ g u t₁}
    let I₂ := {u ∈ Set.Icc (0 : ℝ) 1 | δ ≤ g u t₂}
    have hI₁_ne : I₁.Nonempty := hpt t₁ ht₁
    have hI₂_ne : I₂.Nonempty := hpt t₂ ht₂
    have hI₁_comp : IsCompact I₁ :=
      isCompact_Icc.of_isClosed_subset
        ((hcont t₁ ht₁).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        (fun _ h => h.1)
    have hI₂_comp : IsCompact I₂ :=
      isCompact_Icc.of_isClosed_subset
        ((hcont t₂ ht₂).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        (fun _ h => h.1)
    have hdisj : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, u₁ ≠ u₂ := by
      intro u₁ h₁ u₂ h₂ heq
      subst heq
      exact absurd h₂.2 (not_le_of_gt (hnone u₁ h₁.1 h₁.2))
    have hsep : ∃ u₀ ∈ Set.Icc (0 : ℝ) 1,
        (g u₀ t₁ < δ ∧ g u₀ t₂ < δ) ∧
        ((∀ u ∈ I₁, u < u₀) ∧ (∀ u ∈ I₂, u₀ < u) ∨
         (∀ u ∈ I₂, u < u₀) ∧ (∀ u ∈ I₁, u₀ < u)) := by
      obtain ⟨m₁, hm₁_mem, hm₁_max⟩ := hI₁_comp.exists_isMaxOn hI₁_ne continuousOn_id
      obtain ⟨l₂, hl₂_mem, hl₂_min⟩ := hI₂_comp.exists_isMinOn hI₂_ne continuousOn_id
      obtain ⟨m₂, hm₂_mem, hm₂_max⟩ := hI₂_comp.exists_isMaxOn hI₂_ne continuousOn_id
      obtain ⟨l₁, hl₁_mem, hl₁_min⟩ := hI₁_comp.exists_isMinOn hI₁_ne continuousOn_id
      by_cases h12 : m₁ < l₂
      · refine ⟨(m₁ + l₂) / 2, ⟨by linarith [hm₁_mem.1.1, hl₂_mem.1.1],
          by linarith [hm₁_mem.1.2, hl₂_mem.1.2]⟩, ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
        · by_contra hge; push Not at hge
          have hle : (m₁ + l₂) / 2 ≤ m₁ := hm₁_max ⟨⟨by linarith [hm₁_mem.1.1, hl₂_mem.1.1],
            by linarith [hm₁_mem.1.2, hl₂_mem.1.2]⟩, hge⟩
          linarith
        · by_contra hge; push Not at hge
          have hge' : l₂ ≤ (m₁ + l₂) / 2 := hl₂_min ⟨⟨by linarith [hm₁_mem.1.1, hl₂_mem.1.1],
            by linarith [hm₁_mem.1.2, hl₂_mem.1.2]⟩, hge⟩
          linarith
        · intro u hu; have hle : u ≤ m₁ := hm₁_max hu; linarith
        · intro u hu; have hge : l₂ ≤ u := hl₂_min hu; linarith
      · push Not at h12
        have h21 : m₂ < l₁ := by
          by_contra hge; push Not at hge
          let u := max l₁ l₂
          have hu₁ : u ∈ Set.Icc l₁ m₁ := ⟨le_max_left _ _, max_le (hl₁_min hm₁_mem) h12⟩
          have hu₂ : u ∈ Set.Icc l₂ m₂ := ⟨le_max_right _ _, max_le hge (hl₂_min hm₂_mem)⟩
          have hmem₁ : u ∈ I₁ := ((hconc t₁ ht₁).convex_ge δ).ordConnected.out hl₁_mem hm₁_mem hu₁
          have hmem₂ : u ∈ I₂ := ((hconc t₂ ht₂).convex_ge δ).ordConnected.out hl₂_mem hm₂_mem hu₂
          exact hdisj u hmem₁ u hmem₂ rfl
        refine ⟨(m₂ + l₁) / 2, ⟨by linarith [hm₂_mem.1.1, hl₁_mem.1.1],
          by linarith [hm₂_mem.1.2, hl₁_mem.1.2]⟩, ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
        · by_contra hge; push Not at hge
          have hge' : l₁ ≤ (m₂ + l₁) / 2 := hl₁_min ⟨⟨by linarith [hm₂_mem.1.1, hl₁_mem.1.1],
            by linarith [hm₂_mem.1.2, hl₁_mem.1.2]⟩, hge⟩
          linarith
        · by_contra hge; push Not at hge
          have hle : (m₂ + l₁) / 2 ≤ m₂ := hm₂_max ⟨⟨by linarith [hm₂_mem.1.1, hl₁_mem.1.1],
            by linarith [hm₂_mem.1.2, hl₁_mem.1.2]⟩, hge⟩
          linarith
        · intro u hu; have hle : u ≤ m₂ := hm₂_max hu; linarith
        · intro u hu; have hge : l₁ ≤ u := hl₁_min hu; linarith
    rcases hsep with ⟨u₀, hu₀, ⟨hg1, hg2⟩, hside⟩
    let L (lam u : ℝ) : ℝ := (1 - lam) * g u t₁ + lam * g u t₂
    have hL_lt : ∀ lam ∈ Set.Icc (0 : ℝ) 1, L lam u₀ < δ := by
      intro lam hlam
      unfold L
      by_cases h0 : lam = 0
      · subst h0; simpa using hg1
      · have hpos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm h0)
        nlinarith [hlam.2]
    have hL_conc : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ConcaveOn ℝ (Set.Icc 0 1) (L lam) := by
      intro lam hlam
      exact ((hconc t₁ ht₁).smul (by linarith [hlam.2])).add ((hconc t₂ ht₂).smul hlam.1)
    have hL_ex : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1, δ ≤ L lam u := by
      intro lam hlam
      let tlam := (1 - lam) * t₁ + lam * t₂
      have htlam : tlam ∈ Set.Icc a 0 :=
        ⟨by nlinarith [ht₁.1, ht₂.1, hlam.1, hlam.2], by nlinarith [ht₁.2, ht₂.2, hlam.1, hlam.2]⟩
      rcases hpt tlam htlam with ⟨u, hu, hgu⟩
      refine ⟨u, hu, hgu.trans ?_⟩
      simpa [L, tlam, smul_eq_mul] using
        (hconv u hu).2 ht₁ ht₂ (by linarith [hlam.2]) hlam.1 (by ring)
    let A := {lam ∈ Set.Icc (0 : ℝ) 1 | ∃ u ∈ Set.Icc (0 : ℝ) u₀, δ ≤ L lam u}
    let B := {lam ∈ Set.Icc (0 : ℝ) 1 | ∃ u ∈ Set.Icc u₀ (1 : ℝ), δ ≤ L lam u}
    have hAB_cov : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
      intro lam hlam
      rcases hL_ex lam hlam with ⟨u, hu, hLu⟩
      rcases le_total u u₀ with hle | hge
      · exact Or.inl ⟨hlam, u, ⟨hu.1, hle⟩, hLu⟩
      · exact Or.inr ⟨hlam, u, ⟨hge, hu.2⟩, hLu⟩
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro lam ⟨hlam, u₁, hu₁, hL1⟩ ⟨_, u₂, hu₂, hL2⟩
      have hu₁_lt : u₁ < u₀ := lt_of_le_of_ne hu₁.2 (fun heq => by subst heq; linarith [hL_lt lam hlam])
      have hu₂_gt : u₀ < u₂ := lt_of_le_of_ne hu₂.1 (fun heq => by subst heq; linarith [hL_lt lam hlam])
      have hpos : 0 < u₂ - u₁ := by linarith
      let α := (u₂ - u₀) / (u₂ - u₁)
      let β := (u₀ - u₁) / (u₂ - u₁)
      have hα : 0 ≤ α := div_nonneg (by linarith) hpos.le
      have hβ : 0 ≤ β := div_nonneg (by linarith) hpos.le
      have hαβ : α + β = 1 := by unfold α β; field_simp [hpos.ne']; ring
      have hcomb : α * u₁ + β * u₂ = u₀ := by unfold α β; field_simp [hpos.ne']; ring
      have hc := (hL_conc lam hlam).2 ⟨hu₁.1, hu₁.2.trans hu₀.2⟩ ⟨hu₀.1.trans hu₂.1, hu₂.2⟩ hα hβ hαβ
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hc
      have hδle : δ ≤ α * L lam u₁ + β * L lam u₂ := by
        have h1 : α * δ + β * δ = δ := by rw [← add_mul, hαβ, one_mul]
        nlinarith
      linarith [hL_lt lam hlam]
    have hA_closed : IsClosed A := by
      have hcont_prod : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) u₀) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => g p.2 t₁)
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) u₀) :=
          (hcont t₁ ht₁).comp continuousOn_snd (fun p hp => ⟨hp.2.1, hp.2.2.trans hu₀.2⟩)
        have h2 : ContinuousOn (fun p : ℝ × ℝ => g p.2 t₂)
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) u₀) :=
          (hcont t₂ ht₂).comp continuousOn_snd (fun p hp => ⟨hp.2.1, hp.2.2.trans hu₀.2⟩)
        exact ((continuousOn_const.sub continuousOn_fst).mul h1).add (continuousOn_fst.mul h2)
      have hcomp_S : IsCompact {p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) u₀ | δ ≤ L p.1 p.2} :=
        (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
          (hcont_prod.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Ici)
          (fun _ h => h.1)
      have hproj : A = Prod.fst '' {p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) u₀ | δ ≤ L p.1 p.2} := by
        ext lam
        constructor
        · rintro ⟨hlam, u, hu, hLu⟩
          exact ⟨(lam, u), ⟨⟨hlam, hu⟩, hLu⟩, rfl⟩
        · rintro ⟨⟨lam', u⟩, ⟨⟨hlam, hu⟩, hLu⟩, rfl⟩
          exact ⟨hlam, u, hu, hLu⟩
      rw [hproj]
      exact (hcomp_S.image continuous_fst).isClosed
    have hB_closed : IsClosed B := by
      have hcont_prod : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc u₀ (1 : ℝ)) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => g p.2 t₁)
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc u₀ (1 : ℝ)) :=
          (hcont t₁ ht₁).comp continuousOn_snd (fun p hp => ⟨hu₀.1.trans hp.2.1, hp.2.2⟩)
        have h2 : ContinuousOn (fun p : ℝ × ℝ => g p.2 t₂)
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc u₀ (1 : ℝ)) :=
          (hcont t₂ ht₂).comp continuousOn_snd (fun p hp => ⟨hu₀.1.trans hp.2.1, hp.2.2⟩)
        exact ((continuousOn_const.sub continuousOn_fst).mul h1).add (continuousOn_fst.mul h2)
      have hcomp_S : IsCompact {p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc u₀ (1 : ℝ) | δ ≤ L p.1 p.2} :=
        (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
          (hcont_prod.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Ici)
          (fun _ h => h.1)
      have hproj : B = Prod.fst '' {p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc u₀ (1 : ℝ) | δ ≤ L p.1 p.2} := by
        ext lam
        constructor
        · rintro ⟨hlam, u, hu, hLu⟩
          exact ⟨(lam, u), ⟨⟨hlam, hu⟩, hLu⟩, rfl⟩
        · rintro ⟨⟨lam', u⟩, ⟨⟨hlam, hu⟩, hLu⟩, rfl⟩
          exact ⟨hlam, u, hu, hLu⟩
      rw [hproj]
      exact (hcomp_S.image continuous_fst).isClosed
    have hA_ne : (Set.Icc (0 : ℝ) 1 ∩ A).Nonempty := by
      rcases hside with ⟨h1L, _⟩ | ⟨h2L, _⟩
      · rcases hI₁_ne with ⟨u₁, hu₁⟩
        exact ⟨0, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, u₁, ⟨hu₁.1.1, (h1L u₁ hu₁).le⟩,
          by simpa [L] using hu₁.2⟩
      · rcases hI₂_ne with ⟨u₂, hu₂⟩
        exact ⟨1, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, u₂, ⟨hu₂.1.1, (h2L u₂ hu₂).le⟩,
          by simpa [L] using hu₂.2⟩
    have hB_ne : (Set.Icc (0 : ℝ) 1 ∩ B).Nonempty := by
      rcases hside with ⟨_, h2R⟩ | ⟨_, h1R⟩
      · rcases hI₂_ne with ⟨u₂, hu₂⟩
        exact ⟨1, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, u₂, ⟨(h2R u₂ hu₂).le, hu₂.1.2⟩,
          by simpa [L] using hu₂.2⟩
      · rcases hI₁_ne with ⟨u₁, hu₁⟩
        exact ⟨0, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, u₁, ⟨(h1R u₁ hu₁).le, hu₁.1.2⟩,
          by simpa [L] using hu₁.2⟩
    have hopen_cov : Set.Icc (0 : ℝ) 1 ⊆ Bᶜ ∪ Aᶜ := by
      intro x _
      by_cases hxB : x ∈ B
      · right; exact fun hxA => Set.disjoint_left.mp hAB_disj hxA hxB
      · left; exact hxB
    have hne1 : (Set.Icc (0 : ℝ) 1 ∩ Bᶜ).Nonempty := by
      rcases hA_ne with ⟨x, hxI, hxA⟩
      exact ⟨x, hxI, fun hxB => Set.disjoint_left.mp hAB_disj hxA hxB⟩
    have hne2 : (Set.Icc (0 : ℝ) 1 ∩ Aᶜ).Nonempty := by
      rcases hB_ne with ⟨x, hxI, hxB⟩
      exact ⟨x, hxI, fun hxA => Set.disjoint_left.mp hAB_disj hxA hxB⟩
    have hconn := (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).isPreconnected
      Bᶜ Aᶜ hB_closed.isOpen_compl hA_closed.isOpen_compl hopen_cov hne1 hne2
    rcases hconn with ⟨lam, hlamI, hnotB, hnotA⟩
    rcases hAB_cov hlamI with hA | hB
    · exact hnotA hA
    · exact hnotB hB
  let α (t : ℝ) : ℝ := sInf {u ∈ Set.Icc (0 : ℝ) 1 | δ ≤ g u t}
  let β (t : ℝ) : ℝ := sSup {u ∈ Set.Icc (0 : ℝ) 1 | δ ≤ g u t}
  have hI_mem : ∀ t ∈ Set.Icc a 0, α t ∈ {u ∈ Set.Icc (0 : ℝ) 1 | δ ≤ g u t} ∧
      β t ∈ {u ∈ Set.Icc (0 : ℝ) 1 | δ ≤ g u t} := by
    intro t ht
    let It := {u ∈ Set.Icc (0 : ℝ) 1 | δ ≤ g u t}
    have hne : It.Nonempty := hpt t ht
    have hcl : IsClosed It :=
      (hcont t ht).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hbl : BddBelow It := ⟨0, fun _ h => h.1.1⟩
    have hbu : BddAbove It := ⟨1, fun _ h => h.1.2⟩
    exact ⟨hcl.csInf_mem hne hbl, hcl.csSup_mem hne hbu⟩
  have hαβ : ∀ t₁ ∈ Set.Icc a 0, ∀ t₂ ∈ Set.Icc a 0, α t₁ ≤ β t₂ := by
    intro t₁ ht₁ t₂ ht₂
    rcases hpair t₁ ht₁ t₂ ht₂ with ⟨u, hu, hg1, hg2⟩
    have h1 : α t₁ ≤ u := csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨hu, hg1⟩
    have h2 : u ≤ β t₂ := le_csSup ⟨1, fun _ h => h.1.2⟩ ⟨hu, hg2⟩
    exact h1.trans h2
  let uStar : ℝ := sSup (α '' Set.Icc a 0)
  have hne_Icc : (Set.Icc a 0).Nonempty := ⟨0, ha, le_rfl⟩
  have hbdd_α : BddAbove (α '' Set.Icc a 0) :=
    ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hI_mem t ht).1.1.2⟩
  have huStar_mem : uStar ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, csSup_le (hne_Icc.image α) (by rintro _ ⟨t, ht, rfl⟩; exact (hI_mem t ht).1.1.2)⟩
    have h0 : 0 ≤ α 0 := (hI_mem 0 ⟨ha, le_rfl⟩).1.1.1
    exact h0.trans (le_csSup hbdd_α ⟨0, ⟨ha, le_rfl⟩, rfl⟩)
  refine ⟨uStar, huStar_mem, fun t ht => ?_⟩
  have hlo : α t ≤ uStar := le_csSup hbdd_α ⟨t, ht, rfl⟩
  have hhi : uStar ≤ β t := csSup_le (hne_Icc.image α) (by rintro _ ⟨t₁, ht₁, rfl⟩; exact hαβ t₁ ht₁ t ht)
  have hconv_ge : Convex ℝ {u ∈ Set.Icc (0 : ℝ) 1 | δ ≤ g u t} := (hconc t ht).convex_ge δ
  exact (hconv_ge.ordConnected.out (hI_mem t ht).1 (hI_mem t ht).2 ⟨hlo, hhi⟩).2

/-! ## Part 8: Chebyshev lower-tail bound and finite probabilistic covering -/

noncomputable def zMin : ℝ := 1 / 500
noncomputable def aMin : ℝ := Real.log zMin
noncomputable def etaVal : ℝ := 3 / 10000000
noncomputable def r1 : ℝ := r0 + etaVal

lemma r1_lt_target : r1 < (70160 / 100000 : ℝ) := by
  unfold r1 etaVal
  linarith [r0_bounds.2]

lemma log_zMin_bounds : (-622 / 100 : ℝ) < aMin ∧ aMin < (-621 / 100 : ℝ) := by
  unfold aMin zMin
  constructor
  · have h1 : Real.exp (-622 / 100 : ℝ) < 1 / 500 := by
      have hx := (exp_taylor_bounds (x := 622 / 6400) (by norm_num) (by norm_num)).1
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range 9, (622 / 6400 : ℝ) ^ m / (m.factorial : ℝ) := by
        apply Finset.sum_nonneg; intro m _; positivity
      have h8 : (2175 / 1000 : ℝ) < (∑ m ∈ Finset.range 9, (622 / 6400 : ℝ) ^ m / (m.factorial : ℝ)) ^ 8 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have hexp8 : (2175 / 1000 : ℝ) < Real.exp (622 / 800 : ℝ) := by
        have hpow : (Real.exp (622 / 6400 : ℝ)) ^ 8 = Real.exp (622 / 800 : ℝ) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [← hpow]
        exact lt_of_lt_of_le h8 (pow_le_pow_left₀ hsum_nn hx 8)
      have h500 : (500 : ℝ) < Real.exp (622 / 100 : ℝ) := by
        have hpow : (Real.exp (622 / 800 : ℝ)) ^ 8 = Real.exp (622 / 100 : ℝ) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hnum : (500 : ℝ) < (2175 / 1000 : ℝ) ^ 8 := by norm_num
        rw [← hpow]
        exact lt_trans hnum (pow_lt_pow_left₀ hexp8 (by norm_num) (by norm_num))
      rw [show (-622 / 100 : ℝ) = -(622 / 100) by ring, Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h500
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
  · have h1 : (1 / 500 : ℝ) < Real.exp (-621 / 100 : ℝ) := by
      have hx := (exp_taylor_bounds (x := 621 / 6400) (by norm_num) (by norm_num)).2
      have h8 : ((∑ m ∈ Finset.range 9, (621 / 6400 : ℝ) ^ m / (m.factorial : ℝ)) + 1 / 10 ^ 10) ^ 8 <
          (2174 / 1000 : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have hexp8 : Real.exp (621 / 800 : ℝ) < 2174 / 1000 := by
        have hpow : (Real.exp (621 / 6400 : ℝ)) ^ 8 = Real.exp (621 / 800 : ℝ) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [← hpow]
        exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le hx 8) h8
      have h500 : Real.exp (621 / 100 : ℝ) < 500 := by
        have hpow : (Real.exp (621 / 800 : ℝ)) ^ 8 = Real.exp (621 / 100 : ℝ) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hnum : (2174 / 1000 : ℝ) ^ 8 < 500 := by norm_num
        rw [← hpow]
        exact lt_trans (pow_lt_pow_left₀ hexp8 (Real.exp_pos _).le (by norm_num)) hnum
      rw [show (-621 / 100 : ℝ) = -(621 / 100) by ring, Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr h500
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h1

lemma log_tenth_gt : (-231 / 100 : ℝ) < Real.log (1 / 10 : ℝ) := by
  have hx := (exp_taylor_bounds (x := 231 / 3200) (by norm_num) (by norm_num)).1
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range 9, (231 / 3200 : ℝ) ^ m / (m.factorial : ℝ) := by
    apply Finset.sum_nonneg; intro m _; positivity
  have h8 : (178 / 100 : ℝ) < (∑ m ∈ Finset.range 9, (231 / 3200 : ℝ) ^ m / (m.factorial : ℝ)) ^ 8 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp8 : (178 / 100 : ℝ) < Real.exp (231 / 400 : ℝ) := by
    have hpow : (Real.exp (231 / 3200 : ℝ)) ^ 8 = Real.exp (231 / 400 : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hpow]
    exact lt_of_lt_of_le h8 (pow_le_pow_left₀ hsum_nn hx 8)
  have h10 : (10 : ℝ) < Real.exp (231 / 100 : ℝ) := by
    have hpow : (Real.exp (231 / 400 : ℝ)) ^ 4 = Real.exp (231 / 100 : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hnum : (10 : ℝ) < (178 / 100 : ℝ) ^ 4 := by norm_num
    rw [← hpow]
    exact lt_trans hnum (pow_lt_pow_left₀ hexp8 (by norm_num) (by norm_num))
  have hlt : Real.exp (-231 / 100 : ℝ) < 1 / 10 := by
    rw [show (-231 / 100 : ℝ) = -(231 / 100) by ring, Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h10
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt

lemma PPoly_at_z0_le_two {s : Fin 243} (hs : isReal3 s = true) (hs0 : s.val ≠ 0)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    PPoly s u z0 ≤ 2 := by
  have hle : PPoly s u z0 ≤ ∑ d : Fin 6, cPoly s u d * (1 / 5 : ℝ) ^ d.val := by
    unfold PPoly
    apply Finset.sum_le_sum
    intro d _
    have hz : z0 ≤ 1 / 5 := by norm_num [z0]
    have hpow : z0 ^ d.val ≤ (1 / 5 : ℝ) ^ d.val := pow_le_pow_left₀ z0_pos.le hz _
    exact mul_le_mul_of_nonneg_left hpow (cPoly_nonneg hs hs0 hu0 hu1 d)
  rcases (coeffA_props s hs hs0).2.2.2.2.2 with ⟨h0, h1⟩
  have h0' : (∑ d : Fin 6, (coeffA0 s d : ℝ) * (1 / 5 : ℝ) ^ d.val) ≤ 40 := by
    have hr : (∑ d : Fin 6, (coeffA0 s d : ℝ) * (5 : ℝ) ^ (5 - d.val)) ≤ 2 * 20 * 5 ^ 5 := by
      exact_mod_cast h0
    have hmul : (∑ d : Fin 6, (coeffA0 s d : ℝ) * (1 / 5 : ℝ) ^ d.val) * (5 : ℝ) ^ 5 =
        ∑ d : Fin 6, (coeffA0 s d : ℝ) * (5 : ℝ) ^ (5 - d.val) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      have hd : d.val ≤ 5 := Nat.le_of_lt_succ d.isLt
      have h5 : (1 / 5 : ℝ) ^ d.val * (5 : ℝ) ^ 5 = (5 : ℝ) ^ (5 - d.val) := by
        rw [one_div, inv_pow, ← pow_sub_mul_pow (5 : ℝ) hd]
        field_simp
      rw [mul_assoc, h5]
    nlinarith
  have h1' : (∑ d : Fin 6, (coeffA1 s d : ℝ) * (1 / 5 : ℝ) ^ d.val) ≤ 40 := by
    have hr : (∑ d : Fin 6, (coeffA1 s d : ℝ) * (5 : ℝ) ^ (5 - d.val)) ≤ 2 * 20 * 5 ^ 5 := by
      exact_mod_cast h1
    have hmul : (∑ d : Fin 6, (coeffA1 s d : ℝ) * (1 / 5 : ℝ) ^ d.val) * (5 : ℝ) ^ 5 =
        ∑ d : Fin 6, (coeffA1 s d : ℝ) * (5 : ℝ) ^ (5 - d.val) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      have hd : d.val ≤ 5 := Nat.le_of_lt_succ d.isLt
      have h5 : (1 / 5 : ℝ) ^ d.val * (5 : ℝ) ^ 5 = (5 : ℝ) ^ (5 - d.val) := by
        rw [one_div, inv_pow, ← pow_sub_mul_pow (5 : ℝ) hd]
        field_simp
      rw [mul_assoc, h5]
    nlinarith
  have hsum : (∑ d : Fin 6, cPoly s u d * (1 / 5 : ℝ) ^ d.val) =
      ((1 - u) * (∑ d : Fin 6, (coeffA0 s d : ℝ) * (1 / 5 : ℝ) ^ d.val) +
       u * (∑ d : Fin 6, (coeffA1 s d : ℝ) * (1 / 5 : ℝ) ^ d.val)) / 20 := by
    unfold cPoly
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hsum] at hle
  nlinarith

lemma log_two_lt : Real.log (2 : ℝ) < 7 / 10 := by
  have h : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 5
    have h2 : (2 : ℝ) < ∑ m ∈ Finset.range 5, (7 / 10 : ℝ) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h

/-- Derivative of `t ↦ log (PPoly s u (exp t))`. -/
lemma hasDerivAt_log_PPoly {s : Fin 243} (hs : isReal3 s = true) (hs0 : s.val ≠ 0)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : ℝ) :
    HasDerivAt (fun x => Real.log (PPoly s u (Real.exp x)))
      ((∑ d : Fin 6, (d.val : ℝ) * cPoly s u d * Real.exp t ^ d.val) / PPoly s u (Real.exp t)) t := by
  have hPpos : 0 < PPoly s u (Real.exp t) :=
    lt_of_lt_of_le (by norm_num) (PPoly_ge_tenth hs hs0 hu0 hu1 (Real.exp_pos t).le)
  have hPderiv : HasDerivAt (fun x => PPoly s u (Real.exp x))
      (∑ d : Fin 6, (d.val : ℝ) * cPoly s u d * Real.exp t ^ d.val) t := by
    unfold PPoly
    refine HasDerivAt.fun_sum fun d _ => ?_
    have h1 : HasDerivAt (fun x => Real.exp x ^ d.val)
        ((d.val : ℝ) * Real.exp t ^ d.val) t := by
      have hd := (Real.hasDerivAt_exp t).pow d.val
      have hring : (d.val : ℝ) * Real.exp t ^ (d.val - 1) * Real.exp t =
          (d.val : ℝ) * Real.exp t ^ d.val := by
        cases hdv : d.val with
        | zero => simp
        | succ k => simp [pow_succ]; ring
      rw [hring] at hd
      exact hd
    have h2 := h1.const_mul (cPoly s u d)
    have hring2 : cPoly s u d * ((d.val : ℝ) * Real.exp t ^ d.val) =
        (d.val : ℝ) * cPoly s u d * Real.exp t ^ d.val := by ring
    rw [hring2] at h2
    exact h2
  exact hPderiv.log hPpos.ne'

/-- Variance identity for independent sum over product of finite probability distributions. -/
lemma prod_variance_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (μ : ∀ i, α i → ℝ) (hμ_nn : ∀ i a, 0 ≤ μ i a) (hμ_sum : ∀ i, ∑ a, μ i a = 1)
    (X : ∀ i, α i → ℝ) (hX_bd : ∀ i a, 0 ≤ X i a ∧ X i a ≤ 5) :
    let E : ι → ℝ := fun i => ∑ a, μ i a * X i a
    ∑ f : (∀ i, α i), (∏ i, μ i (f i)) * ((∑ i, X i (f i)) - (∑ i, E i)) ^ 2 ≤
      25 * (Fintype.card ι : ℝ) := by
  intro E
  have hsub : ∀ f : (∀ i, α i),
      ((∑ i, X i (f i)) - (∑ i, E i)) ^ 2 =
      ∑ i, ∑ j, (X i (f i) - E i) * (X j (f j) - E j) := by
    intro f
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  simp_rw [hsub, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ i : ι, ∑ f : (∀ k, α k), ∑ j : ι,
      (∏ k, μ k (f k)) * ((X i (f i) - E i) * (X j (f j) - E j))) =
      ∑ i : ι, ∑ j : ι, ∑ f : (∀ k, α k),
        (∏ k, μ k (f k)) * ((X i (f i) - E i) * (X j (f j) - E j)) := by
    apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
  rw [hswap]
  have hzero_mean : ∀ i, ∑ a, μ i a * (X i a - E i) = 0 := by
    intro i
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum i, one_mul]
    simp [E]
  have hoff : ∀ i j : ι, i ≠ j →
      (∑ f : (∀ k, α k), (∏ k, μ k (f k)) * ((X i (f i) - E i) * (X j (f j) - E j))) = 0 := by
    intro i j hij
    let g : ∀ k, α k → ℝ := fun k a =>
      if hk : k = i then μ k a * (X k a - E k)
      else if hk2 : k = j then μ k a * (X k a - E k)
      else μ k a
    have hprod_eq : ∀ f : (∀ k, α k),
        (∏ k, μ k (f k)) * ((X i (f i) - E i) * (X j (f j) - E j)) = ∏ k, g k (f k) := by
      intro f
      have hsplit : ∏ k, g k (f k) =
          g i (f i) * (g j (f j) * ∏ k ∈ (Finset.univ.erase i).erase j, g k (f k)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hsplit_μ : ∏ k, μ k (f k) =
          μ i (f i) * (μ j (f j) * ∏ k ∈ (Finset.univ.erase i).erase j, μ k (f k)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, g k (f k)) =
          ∏ k ∈ (Finset.univ.erase i).erase j, μ k (f k) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [g, hki, hkj]
      rw [hsplit, hsplit_μ, hrest]
      simp only [g, ↓reduceDIte, hij.symm]
      ring
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [g, hzero_mean i]
  have hdiag : ∀ i : ι,
      (∑ f : (∀ k, α k), (∏ k, μ k (f k)) * ((X i (f i) - E i) * (X i (f i) - E i))) ≤ 25 := by
    intro i
    let g : ∀ k, α k → ℝ := fun k a =>
      if hk : k = i then μ k a * (X k a - E k) ^ 2 else μ k a
    have hprod_eq : ∀ f : (∀ k, α k),
        (∏ k, μ k (f k)) * ((X i (f i) - E i) * (X i (f i) - E i)) = ∏ k, g k (f k) := by
      intro f
      have h1 : ∏ k, μ k (f k) = μ i (f i) * ∏ k ∈ Finset.univ.erase i, μ k (f k) :=
        (Finset.mul_prod_erase Finset.univ (fun k => μ k (f k)) (Finset.mem_univ i)).symm
      have h2 : ∏ k, g k (f k) = g i (f i) * ∏ k ∈ Finset.univ.erase i, g k (f k) :=
        (Finset.mul_prod_erase Finset.univ (fun k => g k (f k)) (Finset.mem_univ i)).symm
      have hrest : (∏ k ∈ Finset.univ.erase i, g k (f k)) =
          ∏ k ∈ Finset.univ.erase i, μ k (f k) := by
        apply Finset.prod_congr rfl
        intro k hk
        simp [g, (Finset.mem_erase.mp hk).1]
      rw [h1, h2, hrest]; simp only [g, ↓reduceDIte]; ring
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : (∏ k ∈ Finset.univ.erase i, ∑ a, g k a) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      simp [g, (Finset.mem_erase.mp hk).1, hμ_sum k]
    rw [hrest, mul_one]
    simp only [g, ↓reduceDIte]
    have hE0 : 0 ≤ E i := Finset.sum_nonneg fun a _ => mul_nonneg (hμ_nn i a) (hX_bd i a).1
    have hE5 : E i ≤ 5 := by
      calc E i = ∑ a, μ i a * X i a := rfl
        _ ≤ ∑ a, μ i a * 5 := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hX_bd i a).2 (hμ_nn i a)
        _ = 5 := by rw [← Finset.sum_mul, hμ_sum i, one_mul]
    calc ∑ a, μ i a * (X i a - E i) ^ 2
        ≤ ∑ a, μ i a * 25 := by
          apply Finset.sum_le_sum
          intro a _
          have hsq : (X i a - E i) ^ 2 ≤ 25 := by nlinarith [(hX_bd i a).1, (hX_bd i a).2, hE0, hE5]
          exact mul_le_mul_of_nonneg_left hsq (hμ_nn i a)
      _ = 25 := by rw [← Finset.sum_mul, hμ_sum i, one_mul]
  calc ∑ i : ι, ∑ j : ι, ∑ f : (∀ k, α k),
        (∏ k, μ k (f k)) * ((X i (f i) - E i) * (X j (f j) - E j))
      = ∑ i : ι, ∑ f : (∀ k, α k),
        (∏ k, μ k (f k)) * ((X i (f i) - E i) * (X i (f i) - E i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i (fun j _ hj => hoff i j hj.symm) (by simp)]
    _ ≤ ∑ _i : ι, (25 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
    _ = 25 * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- Uniform grid `j / M` on `[0, 1]` parameterized by `M : ℕ`. -/
noncomputable def uGrid (M : ℕ) (j : Fin (M + 1)) : ℝ := (j.val : ℝ) / (M : ℝ)

lemma uGrid_mem {M : ℕ} (hM : 0 < M) (j : Fin (M + 1)) : uGrid M j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold uGrid
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hMpos]
  exact_mod_cast Nat.le_of_lt_succ j.isLt

lemma exists_uGrid_close {M : ℕ} (hM : 0 < M) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ j : Fin (M + 1), |uGrid M j - u| ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let k := Nat.floor (u * (M : ℝ))
  have hk_le : k ≤ M := by
    have h1 : u * (M : ℝ) ≤ (M : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  refine ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ?_⟩
  unfold uGrid
  dsimp only
  have hlo : (k : ℝ) ≤ u * (M : ℝ) := Nat.floor_le (mul_nonneg hu0 hMpos.le)
  have hhi : u * (M : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hMpos]
    have h1 : (-(1 / (M : ℝ)) + u) * (M : ℝ) = u * (M : ℝ) - 1 := by
      field_simp [hMpos.ne']; ring
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hMpos]
    have h1 : (1 / (M : ℝ) + u) * (M : ℝ) = u * (M : ℝ) + 1 := by
      field_simp [hMpos.ne']; ring
    linarith

lemma continuousOn_sum_finset {α β : Type*} [TopologicalSpace α] {s : Finset β} {S : Set α}
    {f : β → α → ℝ} (hf : ∀ b ∈ s, ContinuousOn (f b) S) :
    ContinuousOn (fun x => ∑ b ∈ s, f b x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Key exponential covering-weight lower bound on any non-empty tuple `S : I → Fin 243`. -/
lemma chebyshev_covering_sum (M : ℕ) (hM : M = 100000000) {I : Type*} [Fintype I] [DecidableEq I]
    (S : I → Fin 243) (hS_real : ∀ i, isReal3 (S i) = true) (hS_ne : ∀ i, (S i).val ≠ 0)
    (hm : (10 ^ 16 : ℕ) ≤ Fintype.card I) :
    ∃ j : Fin (M + 1),
      (1 / 2 : ℝ) * Real.exp ((Fintype.card I : ℝ) / 2000000) ≤
        ∑ T ∈ Fintype.piFinset (fun i : I => Finset.univ.filter fun t : Fin 243 => sub3 t (S i) = true),
          if ((∑ i : I, card3 (T i) : ℕ) : ℝ) ≤ r1 * (Fintype.card I : ℝ)
          then ∏ i : I, qCov (uGrid M j) (T i) (S i)
          else 0 := by
  classical
  let m := Fintype.card I
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := lt_of_lt_of_le (by norm_num) hm
    exact_mod_cast this
  let g (u t : ℝ) : ℝ :=
    (1 / (m : ℝ)) * (∑ i : I, Real.log (PPoly (S i) u (Real.exp t))) - r0 * t
  have hcont : ∀ t ∈ Set.Icc aMin 0, ContinuousOn (fun u => g u t) (Set.Icc 0 1) := by
    intro t _
    have hsum : ContinuousOn (fun u => ∑ i : I, Real.log (PPoly (S i) u (Real.exp t))) (Set.Icc 0 1) := by
      apply continuousOn_sum_finset
      intro i _
      apply ContinuousOn.log
      · unfold PPoly cPoly
        apply continuousOn_sum_finset
        intro d _
        exact (((((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const)).div_const 20).mul continuousOn_const)
      · intro u hu
        exact (lt_of_lt_of_le (by norm_num)
          (PPoly_ge_tenth (hS_real i) (hS_ne i) hu.1 hu.2 (Real.exp_pos t).le)).ne'
    exact (continuousOn_const.mul hsum).sub continuousOn_const
  have hconc : ∀ t ∈ Set.Icc aMin 0, ConcaveOn ℝ (Set.Icc 0 1) (fun u => g u t) := by
    intro t _
    have hsum : ConcaveOn ℝ (Set.Icc 0 1)
        (fun u => ∑ i : I, Real.log (PPoly (S i) u (Real.exp t))) := by
      refine ⟨convex_Icc 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact (log_PPoly_concave (hS_real i) (hS_ne i) t).2 hu₁ hu₂ ha hb hab
    have hsc := hsum.smul (by positivity : (0 : ℝ) ≤ 1 / m)
    refine ⟨convex_Icc 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_⟩
    have h1 := hsc.2 hu₁ hu₂ ha hb hab
    simp only [smul_eq_mul, g] at h1 ⊢
    have hrt : r0 * t = a * (r0 * t) + b * (r0 * t) := by rw [← add_mul, hab, one_mul]
    linarith
  have hconv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Icc aMin 0) (fun t => g u t) := by
    intro u hu
    refine ⟨convex_Icc aMin 0, fun t₁ _ t₂ _ a b ha hb hab => ?_⟩
    have hsum : ∑ i : I, Real.log (PPoly (S i) u (Real.exp (a * t₁ + b * t₂))) ≤
        a * (∑ i : I, Real.log (PPoly (S i) u (Real.exp t₁))) +
        b * (∑ i : I, Real.log (PPoly (S i) u (Real.exp t₂))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      simpa [smul_eq_mul] using
        (log_PPoly_convex (hS_real i) (hS_ne i) hu.1 hu.2).2 (Set.mem_univ t₁) (Set.mem_univ t₂) ha hb hab
    simp only [smul_eq_mul, g]
    have h1 : (1 / (m : ℝ)) * ∑ i : I, Real.log (PPoly (S i) u (Real.exp (a * t₁ + b * t₂))) ≤
        (1 / (m : ℝ)) * (a * (∑ i : I, Real.log (PPoly (S i) u (Real.exp t₁))) +
          b * (∑ i : I, Real.log (PPoly (S i) u (Real.exp t₂)))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hlin : r0 * (a * t₁ + b * t₂) = a * (r0 * t₁) + b * (r0 * t₂) := by ring
    linarith
  have hpt : ∀ t ∈ Set.Icc aMin 0, ∃ u ∈ Set.Icc (0 : ℝ) 1, (27 / 10000000 : ℝ) ≤ g u t := by
    intro t ht
    have hz0 : 0 < Real.exp t := Real.exp_pos t
    have hz1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht.2
    rcases exists_u_pointwise hz0 hz1 with ⟨u, hu, hbu⟩
    refine ⟨u, hu, ?_⟩
    have hsum : (m : ℝ) * (27 / 10000000 : ℝ) ≤
        ∑ i : I, (Real.log (PPoly (S i) u (Real.exp t)) - r0 * t) := by
      calc (m : ℝ) * (27 / 10000000 : ℝ)
          = ∑ _i : I, (27 / 10000000 : ℝ) := by simp [m]
        _ ≤ ∑ i : I, (Real.log (PPoly (S i) u (Real.exp t)) - r0 * t) := by
          apply Finset.sum_le_sum
          intro i _
          have := hbu (S i) (hS_real i) (hS_ne i)
          simpa [Real.log_exp] using this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    unfold g
    have : (m : ℝ) * (27 / 10000000 : ℝ) ≤
        (∑ i : I, Real.log (PPoly (S i) u (Real.exp t))) - (m : ℝ) * (r0 * t) := hsum
    have hdiv := (div_le_div_iff_of_pos_right hm_pos).mpr this
    have hlhs : (m : ℝ) * (27 / 10000000 : ℝ) / (m : ℝ) = 27 / 10000000 :=
      mul_div_cancel_left₀ _ hm_pos.ne'
    have hrhs : ((∑ i : I, Real.log (PPoly (S i) u (Real.exp t))) - (m : ℝ) * (r0 * t)) / (m : ℝ) =
        1 / (m : ℝ) * (∑ i : I, Real.log (PPoly (S i) u (Real.exp t))) - r0 * t := by
      field_simp [hm_pos.ne']
    linarith
  rcases minimax_1d hcont hconc hconv hpt with ⟨uStar, huStar, hguStar⟩
  have hMpos : 0 < M := by omega
  rcases exists_uGrid_close hMpos huStar.1 huStar.2 with ⟨j, hj_close⟩
  refine ⟨j, ?_⟩
  let u := uGrid M j
  have hu := uGrid_mem hMpos j
  have hgu_lb : ∀ t ∈ Set.Icc aMin 0, (25 / 10000000 : ℝ) ≤ g u t := by
    intro t ht
    have hlip_i : ∀ i : I,
        |Real.log (PPoly (S i) u (Real.exp t)) - Real.log (PPoly (S i) uStar (Real.exp t))| ≤
          2 / 10000000 := by
      intro i
      have hp1 : (1 / 10 : ℝ) ≤ PPoly (S i) u (Real.exp t) :=
        PPoly_ge_tenth (hS_real i) (hS_ne i) hu.1 hu.2 (Real.exp_pos t).le
      have hp2 : (1 / 10 : ℝ) ≤ PPoly (S i) uStar (Real.exp t) :=
        PPoly_ge_tenth (hS_real i) (hS_ne i) huStar.1 huStar.2 (Real.exp_pos t).le
      have hlog_lip : ∀ x y : ℝ, (1 / 10 : ℝ) ≤ x → (1 / 10 : ℝ) ≤ y →
          |Real.log x - Real.log y| ≤ 10 * |x - y| := by
        intro x y hx hy
        rw [abs_le]
        constructor
        · have h1 : Real.log y - Real.log x = Real.log (y / x) :=
            (Real.log_div (by linarith) (by linarith)).symm
          have h2 : Real.log (y / x) ≤ y / x - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
          have h3 : y / x - 1 = (y - x) / x := by field_simp [show x ≠ 0 by linarith]
          have h4 : (y - x) / x ≤ |x - y| / (1 / 10) := by
            have hle : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
            have hstep1 : (y - x) / x ≤ |x - y| / x := div_le_div_of_nonneg_right hle (by linarith)
            have hstep2 : |x - y| / x ≤ |x - y| / (1 / 10) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hx
            exact hstep1.trans hstep2
          linarith
        · have h1 : Real.log x - Real.log y = Real.log (x / y) :=
            (Real.log_div (by linarith) (by linarith)).symm
          have h2 : Real.log (x / y) ≤ x / y - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
          have h3 : x / y - 1 = (x - y) / y := by field_simp [show y ≠ 0 by linarith]
          have h4 : (x - y) / y ≤ |x - y| / (1 / 10) := by
            have hle : x - y ≤ |x - y| := le_abs_self _
            have hstep1 : (x - y) / y ≤ |x - y| / y := div_le_div_of_nonneg_right hle (by linarith)
            have hstep2 : |x - y| / y ≤ |x - y| / (1 / 10) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hy
            exact hstep1.trans hstep2
          linarith
      have hP_lip := PPoly_lipschitz (hS_real i) (hS_ne i) (Real.exp_pos t).le
        (Real.exp_le_one_iff.mpr ht.2) (u₁ := u) (u₂ := uStar)
      have hMval : 10 * (2 * (1 / (M : ℝ))) = 2 / 10000000 := by rw [hM]; norm_num
      calc |Real.log (PPoly (S i) u (Real.exp t)) - Real.log (PPoly (S i) uStar (Real.exp t))|
          ≤ 10 * |PPoly (S i) u (Real.exp t) - PPoly (S i) uStar (Real.exp t)| := hlog_lip _ _ hp1 hp2
        _ ≤ 10 * (2 * |u - uStar|) := by linarith
        _ ≤ 10 * (2 * (1 / (M : ℝ))) := by linarith
        _ = 2 / 10000000 := hMval
    have hdiff : g uStar t - g u t ≤ 2 / 10000000 := by
      unfold g
      have hsum_le : (∑ i : I, Real.log (PPoly (S i) uStar (Real.exp t))) -
          (∑ i : I, Real.log (PPoly (S i) u (Real.exp t))) ≤ (m : ℝ) * (2 / 10000000) := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ i : I, (Real.log (PPoly (S i) uStar (Real.exp t)) - Real.log (PPoly (S i) u (Real.exp t)))
            ≤ ∑ _i : I, (2 / 10000000 : ℝ) := by
              apply Finset.sum_le_sum; intro i _
              have := (abs_le.mp (hlip_i i)).1; linarith
          _ = (m : ℝ) * (2 / 10000000) := by simp [m]
      have hdiv := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
      have hr : (1 / (m : ℝ)) * ((m : ℝ) * (2 / 10000000)) = 2 / 10000000 := by
        field_simp [hm_pos.ne']
      linarith
    linarith [hguStar t ht]
  let f (t : ℝ) : ℝ := ∑ i : I, Real.log (PPoly (S i) u (Real.exp t)) - r0 * (m : ℝ) * t
  have hf_eq : ∀ t, f t = (m : ℝ) * g u t := by
    intro t; unfold f g; field_simp [hm_pos.ne']
  have hf_cont : Continuous f := by
    unfold f
    apply Continuous.sub
    · apply continuous_sum_finset
      intro i _
      apply Continuous.log
      · unfold PPoly
        apply continuous_sum_finset
        intro d _
        exact continuous_const.mul ((Real.continuous_exp).pow d.val)
      · intro t
        exact (lt_of_lt_of_le (by norm_num)
          (PPoly_ge_tenth (hS_real i) (hS_ne i) hu.1 hu.2 (Real.exp_pos t).le)).ne'
    · exact continuous_const.mul continuous_id
  have haMin_lt_zero : aMin < 0 := by linarith [log_zMin_bounds.2]
  obtain ⟨tStar, htStar_mem, htStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, haMin_lt_zero.le, le_rfl⟩ hf_cont.continuousOn
  have htStar_gt : aMin < tStar := by
    refine lt_of_le_of_ne htStar_mem.1 ?_
    intro heq
    have hlogz0_mem : Real.log z0 ∈ Set.Icc aMin 0 := by
      refine ⟨?_, Real.log_nonpos z0_pos.le z0_lt_one.le⟩
      linarith [log_zMin_bounds.2, log_z0_gt]
    have hmin_le : f aMin ≤ f (Real.log z0) := by
      rw [heq]; exact htStar_min hlogz0_mem
    have hga : (2 : ℝ) < g u aMin := by
      have hsum : (m : ℝ) * Real.log (1 / 10 : ℝ) ≤
          ∑ i : I, Real.log (PPoly (S i) u (Real.exp aMin)) := by
        calc (m : ℝ) * Real.log (1 / 10 : ℝ) = ∑ _i : I, Real.log (1 / 10 : ℝ) := by simp [m]
          _ ≤ ∑ i : I, Real.log (PPoly (S i) u (Real.exp aMin)) := by
            apply Finset.sum_le_sum; intro i _
            exact Real.log_le_log (by norm_num)
              (PPoly_ge_tenth (hS_real i) (hS_ne i) hu.1 hu.2 (Real.exp_pos _).le)
      have h1 : Real.log (1 / 10 : ℝ) - r0 * aMin ≤ g u aMin := by
        unfold g
        have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
        have hl : (1 / (m : ℝ)) * ((m : ℝ) * Real.log (1 / 10 : ℝ)) = Real.log (1 / 10 : ℝ) := by
          field_simp [hm_pos.ne']
        linarith
      have h2 := log_tenth_gt
      have h3 := log_zMin_bounds.2
      have h4 := r0_bounds.1
      nlinarith
    have hgz0 : g u (Real.log z0) < 2 := by
      have hsum : ∑ i : I, Real.log (PPoly (S i) u (Real.exp (Real.log z0))) ≤
          (m : ℝ) * Real.log 2 := by
        calc ∑ i : I, Real.log (PPoly (S i) u (Real.exp (Real.log z0)))
            ≤ ∑ _i : I, Real.log 2 := by
              apply Finset.sum_le_sum; intro i _
              rw [Real.exp_log z0_pos]
              exact Real.log_le_log
                (lt_of_lt_of_le (by norm_num) (PPoly_ge_tenth (hS_real i) (hS_ne i) hu.1 hu.2 z0_pos.le))
                (PPoly_at_z0_le_two (hS_real i) (hS_ne i) hu.1 hu.2)
          _ = (m : ℝ) * Real.log 2 := by simp [m]
      have h1 : g u (Real.log z0) ≤ Real.log 2 - r0 * Real.log z0 := by
        unfold g
        have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
        have hr : (1 / (m : ℝ)) * ((m : ℝ) * Real.log 2) = Real.log 2 := by
          field_simp [hm_pos.ne']
        linarith
      have h2 := log_two_lt
      have h3 := log_z0_gt
      have h4 := r0_bounds.2
      have h5 := r0_bounds.1
      nlinarith
    rw [hf_eq, hf_eq] at hmin_le
    nlinarith
  let zStar := Real.exp tStar
  have hzStar_pos : 0 < zStar := Real.exp_pos tStar
  let E_i (i : I) : ℝ :=
    (∑ d : Fin 6, (d.val : ℝ) * cPoly (S i) u d * zStar ^ d.val) / PPoly (S i) u zStar
  have hf_deriv : HasDerivAt f ((∑ i : I, E_i i) - r0 * (m : ℝ)) tStar := by
    unfold f
    have hsum : HasDerivAt (fun t => ∑ i : I, Real.log (PPoly (S i) u (Real.exp t)))
        (∑ i : I, E_i i) tStar :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_log_PPoly (hS_real i) (hS_ne i) hu.1 hu.2 tStar
    have hlin : HasDerivAt (fun t => r0 * (m : ℝ) * t) (r0 * (m : ℝ)) tStar := by
      simpa using (hasDerivAt_id tStar).const_mul (r0 * (m : ℝ))
    exact hsum.sub hlin
  have hderiv_le : (∑ i : I, E_i i) - r0 * (m : ℝ) ≤ 0 := by
    have hsub_ne : Set.Iio tStar ⊆ {tStar}ᶜ := fun x hx => ne_of_lt hx
    have hsl : Filter.Tendsto (fun t => (f t - f tStar) / (t - tStar))
        (𝓝[<] tStar) (𝓝 ((∑ i : I, E_i i) - r0 * (m : ℝ))) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hf_deriv).mono_left (nhdsWithin_mono tStar hsub_ne)
      refine h1.congr fun t => ?_
      simp [slope_def_field]
    apply le_of_tendsto hsl
    have hev : ∀ᶠ t in 𝓝[<] tStar, t ∈ Set.Ioo aMin tStar :=
      Ioo_mem_nhdsLT htStar_gt
    filter_upwards [hev] with t ht
    have hge : f tStar ≤ f t := htStar_min ⟨ht.1.le, ht.2.le.trans htStar_mem.2⟩
    exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [ht.2])
  have hderiv_eq_of_lt : tStar < 0 → (∑ i : I, E_i i) - r0 * (m : ℝ) = 0 := by
    intro hlt
    have hloc : IsLocalMin f tStar := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds htStar_gt hlt) ?_
      intro t ht
      exact htStar_min ⟨ht.1.le, ht.2.le⟩
    exact hloc.hasDerivAt_eq_zero hf_deriv
  let SubT (i : I) := {t : Fin 243 // sub3 t (S i) = true}
  let μ (i : I) (t : SubT i) : ℝ :=
    qCov u t.val (S i) * zStar ^ (card3 t.val) / PPoly (S i) u zStar
  have hPpos_i : ∀ i : I, 0 < PPoly (S i) u zStar := fun i =>
    lt_of_lt_of_le (by norm_num) (PPoly_ge_tenth (hS_real i) (hS_ne i) hu.1 hu.2 hzStar_pos.le)
  have hq_nn : ∀ (i : I) (t : SubT i), 0 ≤ qCov u t.val (S i) := by
    intro i t
    unfold qCov
    apply Finset.sum_nonneg
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    have htreal : isReal3 t.val = true := by
      rw [isReal3_iff]
      refine ⟨h, fun x b hxb => (compat3_iff (S i) h).mp hh x b ((sub3_iff t.val (S i)).mp t.2 hxb)⟩
    exact pDist_nonneg hu.1 hu.2 htreal h
  have hμ_nn : ∀ i t, 0 ≤ μ i t := fun i t =>
    div_nonneg (mul_nonneg (hq_nn i t) (pow_nonneg hzStar_pos.le _)) (hPpos_i i).le
  have hμ_sum : ∀ i, ∑ t : SubT i, μ i t = 1 := by
    intro i
    unfold μ
    rw [← Finset.sum_div,
      ← Finset.sum_subtype (Finset.univ.filter fun t : Fin 243 => sub3 t (S i) = true)
        (fun t => by simp) (fun t => qCov u t (S i) * zStar ^ card3 t),
      ← PPoly_eq_sum_qCov, div_self (hPpos_i i).ne']
  have hE_eq : ∀ i, (∑ t : SubT i, μ i t * (card3 t.val : ℝ)) = E_i i := by
    intro i
    unfold μ E_i
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.filter fun t : Fin 243 => sub3 t (S i) = true)
      (fun t => by simp) (fun t => qCov u t (S i) * zStar ^ card3 t * (card3 t : ℝ))]
    have hpart :
        (∑ d : Fin 6,
          ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t (S i) = true ∧ card3 t = d.val),
            qCov u t (S i) * zStar ^ d.val * (d.val : ℝ)) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t (S i) = true),
          qCov u t (S i) * zStar ^ (card3 t) * (card3 t : ℝ) := by
      have hstep : ∀ d : Fin 6,
          (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t (S i) = true ∧ card3 t = d.val),
            qCov u t (S i) * zStar ^ d.val * (d.val : ℝ)) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t (S i) = true ∧ card3 t = d.val),
            qCov u t (S i) * zStar ^ (card3 t) * (card3 t : ℝ) := by
        intro d
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2.2]
      simp_rw [hstep]
      rw [← Finset.sum_biUnion]
      · congr 1; ext t
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hsub, _⟩ => hsub,
          fun hsub => ⟨⟨card3 t, Nat.lt_succ_of_le (card3_le_five t)⟩, hsub, rfl⟩⟩
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t h₁ h₂
        simp only [Finset.mem_filter] at h₁ h₂
        exact hne (Fin.ext (h₁.2.2.symm.trans h₂.2.2))
    rw [← hpart]
    apply Finset.sum_congr rfl
    intro d _
    have hcoeff : (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t (S i) = true ∧ card3 t = d.val),
        qCov u t (S i)) = cPoly (S i) u d := by
      unfold cPoly coeffA0 coeffA1 qCov pDist
      push_cast
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro h _
      ring
    calc ∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t (S i) = true ∧ card3 t = d.val),
          qCov u t (S i) * zStar ^ d.val * (d.val : ℝ)
        = (∑ t ∈ Finset.univ.filter (fun t : Fin 243 => sub3 t (S i) = true ∧ card3 t = d.val),
            qCov u t (S i)) * (zStar ^ d.val * (d.val : ℝ)) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = (d.val : ℝ) * cPoly (S i) u d * zStar ^ d.val := by rw [hcoeff]; ring
  have hvar := prod_variance_identity μ hμ_nn hμ_sum
    (fun i t => (card3 t.val : ℝ))
    (fun i t => ⟨by positivity, by exact_mod_cast card3_le_five t.val⟩)
  simp only [hE_eq] at hvar
  let Good : Finset (∀ i : I, SubT i) :=
    Finset.univ.filter fun T => |(∑ i : I, (card3 (T i).val : ℝ)) - (∑ i : I, E_i i)| ≤ etaVal * (m : ℝ)
  have hGood_prob : (1 / 2 : ℝ) ≤ ∑ T ∈ Good, ∏ i : I, μ i (T i) := by
    have htot : (∑ T : (∀ i : I, SubT i), ∏ i : I, μ i (T i)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hμ_sum i
    have hbad : (∑ T ∈ Goodᶜ, ∏ i : I, μ i (T i)) ≤ 1 / 2 := by
      have hstep : (etaVal * (m : ℝ)) ^ 2 * (∑ T ∈ Goodᶜ, ∏ i : I, μ i (T i)) ≤ 25 * (m : ℝ) := by
        rw [Finset.mul_sum]
        calc ∑ T ∈ Goodᶜ, (etaVal * (m : ℝ)) ^ 2 * (∏ i : I, μ i (T i))
            ≤ ∑ T ∈ Goodᶜ, (∏ i : I, μ i (T i)) *
                ((∑ i : I, (card3 (T i).val : ℝ)) - (∑ i : I, E_i i)) ^ 2 := by
              apply Finset.sum_le_sum
              intro T hT
              simp only [Good, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_le] at hT
              have hsq : (etaVal * (m : ℝ)) ^ 2 ≤
                  ((∑ i : I, (card3 (T i).val : ℝ)) - (∑ i : I, E_i i)) ^ 2 := by
                rw [← sq_abs ((∑ i : I, (card3 (T i).val : ℝ)) - (∑ i : I, E_i i))]
                exact pow_le_pow_left₀ (by unfold etaVal; positivity) hT.le 2
              have hprod_nn : 0 ≤ ∏ i : I, μ i (T i) := Finset.prod_nonneg fun i _ => hμ_nn i _
              nlinarith
          _ ≤ ∑ T : (∀ i : I, SubT i), (∏ i : I, μ i (T i)) *
                ((∑ i : I, (card3 (T i).val : ℝ)) - (∑ i : I, E_i i)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun T =>
                mul_nonneg (Finset.prod_nonneg fun i _ => hμ_nn i _) (sq_nonneg _)
          _ ≤ 25 * (m : ℝ) := hvar
      have hden : 50 * (m : ℝ) ≤ (etaVal * (m : ℝ)) ^ 2 := by
        have hm_ge : (10 ^ 16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        unfold etaVal
        nlinarith
      have hpos : 0 < (etaVal * (m : ℝ)) ^ 2 := by unfold etaVal; positivity
      nlinarith
    have hsplit := Finset.sum_add_sum_compl Good (fun T : (∀ i : I, SubT i) => ∏ i : I, μ i (T i))
    linarith
  have hprod_P : (∏ i : I, PPoly (S i) u zStar) = Real.exp (f tStar + r0 * (m : ℝ) * tStar) := by
    rw [← Real.exp_log (Finset.prod_pos fun i _ => hPpos_i i),
      Real.log_prod (fun i _ => (hPpos_i i).ne')]
    congr 1; unfold f; ring
  have hweight_lb : ∀ T ∈ Good,
      (∏ i : I, μ i (T i)) * Real.exp ((m : ℝ) / 2000000) ≤
        ∏ i : I, qCov u (T i).val (S i) := by
    intro T hT
    have hT_abs : |(∑ i : I, (card3 (T i).val : ℝ)) - (∑ i : I, E_i i)| ≤ etaVal * (m : ℝ) := by
      simpa [Good] using hT
    have hμ_eq : ∏ i : I, μ i (T i) =
        (∏ i : I, qCov u (T i).val (S i)) * Real.exp (tStar * ∑ i : I, (card3 (T i).val : ℝ)) /
          (∏ i : I, PPoly (S i) u zStar) := by
      unfold μ
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      rw [← Real.exp_nat_mul, Nat.cast_sum]
      congr 1; ring
    have hq_eq : ∏ i : I, qCov u (T i).val (S i) =
        (∏ i : I, μ i (T i)) *
          Real.exp (f tStar + r0 * (m : ℝ) * tStar - tStar * ∑ i : I, (card3 (T i).val : ℝ)) := by
      rw [hμ_eq, hprod_P]
      have hne1 : Real.exp (f tStar + r0 * (m : ℝ) * tStar) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : Real.exp (tStar * ∑ i : I, (card3 (T i).val : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      rw [Real.exp_sub]
      field_simp [hne1, hne2]
    rw [hq_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Finset.prod_nonneg fun i _ => hμ_nn i _)
    have hft : (m : ℝ) * (25 / 10000000 : ℝ) ≤ f tStar := by
      rw [hf_eq]; exact mul_le_mul_of_nonneg_left (hgu_lb tStar htStar_mem) hm_pos.le
    rcases eq_or_lt_of_le htStar_mem.2 with ht0 | ht_neg
    · rw [ht0] at hft ⊢; linarith
    · have hEeq : (∑ i : I, E_i i) = r0 * (m : ℝ) := by
        linarith [hderiv_eq_of_lt ht_neg]
      have hlow : r0 * (m : ℝ) - etaVal * (m : ℝ) ≤ ∑ i : I, (card3 (T i).val : ℝ) := by
        linarith [(abs_le.mp hT_abs).1]
      have ht_term : tStar * (∑ i : I, (card3 (T i).val : ℝ)) ≤
          tStar * (r0 * (m : ℝ) - etaVal * (m : ℝ)) :=
        mul_le_mul_of_nonpos_left hlow ht_neg.le
      have ha_bd := log_zMin_bounds.1
      have ht_ge_a : (-622 / 100 : ℝ) ≤ tStar := by linarith [htStar_mem.1]
      unfold etaVal at ht_term
      nlinarith
  have hGood_le : (∑ T ∈ Good, ∏ i : I, qCov u (T i).val (S i)) ≤
      ∑ T ∈ Fintype.piFinset (fun i : I => Finset.univ.filter fun t : Fin 243 => sub3 t (S i) = true),
        if ((∑ i : I, card3 (T i) : ℕ) : ℝ) ≤ r1 * (m : ℝ)
        then ∏ i : I, qCov u (T i) (S i)
        else 0 := by
    let emb : (∀ i : I, SubT i) → (I → Fin 243) := fun T i => (T i).val
    have hemb_inj : Function.Injective emb := by
      intro T₁ T₂ heq
      funext i
      exact Subtype.ext (congrFun heq i)
    rw [← Finset.sum_image (f := fun T : I → Fin 243 => ∏ i : I, qCov u (T i) (S i))
      (fun a _ b _ h => hemb_inj h)]
    have hsub_img : Good.image emb ⊆
        (Fintype.piFinset (fun i : I => Finset.univ.filter fun t : Fin 243 => sub3 t (S i) = true)).filter
          (fun T => ((∑ i : I, card3 (T i) : ℕ) : ℝ) ≤ r1 * (m : ℝ)) := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨T', hT'G, rfl⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and]
      refine ⟨fun i => (T' i).2, ?_⟩
      have hT'_abs : |(∑ i : I, (card3 (T' i).val : ℝ)) - (∑ i : I, E_i i)| ≤ etaVal * (m : ℝ) := by
        simpa [Good] using hT'G
      have hhi : (∑ i : I, (card3 (T' i).val : ℝ)) ≤ r1 * (m : ℝ) := by
        unfold r1
        linarith [(abs_le.mp hT'_abs).2, hderiv_le]
      simpa [emb, Nat.cast_sum] using hhi
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun T hT _ => by
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and] at hT
      exact Finset.prod_nonneg fun i _ => hq_nn i ⟨T i, hT.1 i⟩
  calc (1 / 2 : ℝ) * Real.exp ((m : ℝ) / 2000000)
      ≤ (∑ T ∈ Good, ∏ i : I, μ i (T i)) * Real.exp ((m : ℝ) / 2000000) :=
        mul_le_mul_of_nonneg_right hGood_prob (Real.exp_pos _).le
    _ = ∑ T ∈ Good, (∏ i : I, μ i (T i)) * Real.exp ((m : ℝ) / 2000000) := Finset.sum_mul ..
    _ ≤ ∑ T ∈ Good, ∏ i : I, qCov u (T i).val (S i) := Finset.sum_le_sum hweight_lb
    _ ≤ _ := hGood_le

/-! ## Part 9: Split finite probabilistic covering helpers -/

def realTFinset : Finset (Fin 243) := Finset.univ.filter fun t => isReal3 t = true
def realNFinset (n : ℕ) : Finset (Fin n → Fin 243) := Fintype.piFinset fun _ : Fin n => realTFinset
def domFinset (n k : ℕ) : Finset (Fin n → Fin 243) :=
  (realNFinset n).filter fun T => (∑ i : Fin n, card3 (T i)) ≤ k

noncomputable def PTProb (M : ℕ) {n : ℕ} (T : Fin n → Fin 243) (h : Fin n → Fin 10) : ℝ :=
  (1 / ((M + 1 : ℕ) : ℝ)) *
    ∑ j : Fin (M + 1), ∏ i : Fin n, pDist (uGrid M j) (T i) (h i)

lemma PTProb_nonneg {M : ℕ} (hM : 0 < M) {n k : ℕ} {T : Fin n → Fin 243} (hT : T ∈ domFinset n k)
    (h : Fin n → Fin 10) : 0 ≤ PTProb M T h := by
  have hTR : ∀ i, isReal3 (T i) = true := fun i => by
    have := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT).1 i
    simpa [realTFinset] using this
  unfold PTProb
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun i _ => ?_)
  exact pDist_nonneg (uGrid_mem hM j).1 (uGrid_mem hM j).2 (hTR i) (h i)

lemma PTProb_sum_one (M : ℕ) {n k : ℕ} {T : Fin n → Fin 243} (hT : T ∈ domFinset n k) :
    ∑ h : Fin n → Fin 10, PTProb M T h = 1 := by
  have hTR : ∀ i, isReal3 (T i) = true := fun i => by
    have := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT).1 i
    simpa [realTFinset] using this
  unfold PTProb
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j : Fin (M + 1),
      (∑ h : Fin n → Fin 10, ∏ i : Fin n, pDist (uGrid M j) (T i) (h i)) = 1 := by
    intro j
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => pDist_sum_one (uGrid M j) (hTR i)
  simp_rw [hinner]
  have hpos : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel hpos

lemma PTProb_cov_sum (M : ℕ) {n : ℕ} (T S : Fin n → Fin 243) :
    (∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
      PTProb M T h) =
    (1 / ((M + 1 : ℕ) : ℝ)) *
      ∑ j : Fin (M + 1), ∏ i : Fin n, qCov (uGrid M j) (T i) (S i) := by
  have hfilt : (Finset.univ.filter fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true) =
      Fintype.piFinset (fun i : Fin n => Finset.univ.filter fun hi : Fin 10 => compat3 (S i) hi = true) := by
    ext h; simp [Fintype.mem_piFinset]
  rw [hfilt]
  unfold PTProb
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact prod_sum_piFinset
    (fun i => Finset.univ.filter fun hi : Fin 10 => compat3 (S i) hi = true)
    (fun i hi => pDist (uGrid M j) (T i) hi)

def coversTab {n k : ℕ} (D : {T // T ∈ domFinset n k} → (Fin n → Fin 10))
    (S : Fin n → Fin 243) : Prop :=
  ∃ T : {T // T ∈ domFinset n k},
    (∀ i, sub3 (T.val i) (S i) = true) ∧ (∀ i, compat3 (S i) (D T i) = true)

open Classical in
lemma fail_prob_eq_prod (M : ℕ) {n k : ℕ} (S : Fin n → Fin 243) :
    let SubS : Finset {T // T ∈ domFinset n k} :=
      Finset.univ.filter fun T => ∀ i, sub3 (T.val i) (S i) = true
    (∑ D ∈ Finset.univ.filter (fun D : {T // T ∈ domFinset n k} → (Fin n → Fin 10) => ¬ coversTab D S),
      ∏ T : {T // T ∈ domFinset n k}, PTProb M T.val (D T)) =
    ∏ T ∈ SubS,
      (1 - ∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
        PTProb M T.val h) := by
  intro SubS
  let goodH (T : {T // T ∈ domFinset n k}) : Finset (Fin n → Fin 10) :=
    if T ∈ SubS then Finset.univ.filter fun h => ¬ (∀ i, compat3 (S i) (h i) = true)
    else Finset.univ
  have hset : (Finset.univ.filter fun D : {T // T ∈ domFinset n k} → (Fin n → Fin 10) => ¬ coversTab D S) =
      Fintype.piFinset goodH := by
    ext D
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, coversTab, not_exists, not_and]
    constructor
    · intro h T
      by_cases hsub : T ∈ SubS
      · simp only [goodH, hsub, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h T (Finset.mem_filter.mp hsub).2
      · simp [goodH, hsub]
    · intro h T hsub
      have hmem : T ∈ SubS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
      have hT := h T
      simp only [goodH, hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact hT
  rw [hset, prod_sum_piFinset goodH (fun T h => PTProb M T.val h)]
  rw [← Finset.prod_subset (Finset.subset_univ SubS)]
  · apply Finset.prod_congr rfl
    intro T hT
    simp only [goodH, hT, ↓reduceIte]
    have hcomp := Finset.sum_add_sum_compl
      (Finset.univ.filter fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true)
      (fun h => PTProb M T.val h)
    have hce : (Finset.univ.filter fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true)ᶜ =
        Finset.univ.filter fun h : Fin n → Fin 10 => ¬ (∀ i, compat3 (S i) (h i) = true) := by
      ext h; simp
    rw [hce, PTProb_sum_one M T.2] at hcomp
    linarith
  · intro T _ hTnot
    simp only [goodH, hTnot, ↓reduceIte]
    exact PTProb_sum_one M T.2

open Classical in
lemma subS_qCov_sum_ge {M : ℕ} (hMpos : 0 < M) {n k : ℕ} (hk : k = Nat.floor (r1 * (n : ℝ)))
    {S : Fin n → Fin 243} (hSR : ∀ i, isReal3 (S i) = true) (jStar : Fin (M + 1)) :
    let Iset : Finset (Fin n) := Finset.univ.filter fun i => (S i).val ≠ 0
    let I := {i : Fin n // i ∈ Iset}
    let SubS : Finset {T // T ∈ domFinset n k} :=
      Finset.univ.filter fun T => ∀ i, sub3 (T.val i) (S i) = true
    (∑ TI ∈ Fintype.piFinset (fun i : I => Finset.univ.filter fun t : Fin 243 => sub3 t (S i.val) = true),
      if ((∑ i : I, card3 (TI i) : ℕ) : ℝ) ≤ r1 * (Fintype.card I : ℝ)
      then ∏ i : I, qCov (uGrid M jStar) (TI i) (S i.val)
      else 0) ≤
    ∑ T ∈ SubS, ∏ i : Fin n, qCov (uGrid M jStar) (T.val i) (S i) := by
  intro Iset I SubS
  let PiI := Fintype.piFinset (fun i : I => Finset.univ.filter fun t : Fin 243 => sub3 t (S i.val) = true)
  let GoodI := PiI.filter fun TI => ((∑ i : I, card3 (TI i) : ℕ) : ℝ) ≤ r1 * (Fintype.card I : ℝ)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  let extTI (TI : I → Fin 243) (i : Fin n) : Fin 243 :=
    if hi : i ∈ Iset then TI ⟨i, hi⟩ else 0
  have hext_mem : ∀ TI ∈ GoodI, extTI TI ∈ domFinset n k ∧ ∀ i, sub3 (extTI TI i) (S i) = true := by
    intro TI hTI
    rcases Finset.mem_filter.mp hTI with ⟨hTI_pi, hTI_card⟩
    have hsub_all : ∀ i : Fin n, sub3 (extTI TI i) (S i) = true := by
      intro i
      by_cases hi : i ∈ Iset
      · simp only [extTI, hi, ↓reduceDIte]
        have := Fintype.mem_piFinset.mp hTI_pi ⟨i, hi⟩
        simpa using this
      · simp only [extTI, hi, ↓reduceDIte]
        unfold sub3; rw [List.all_eq_true]; intro x _; simp [digit3]
    have hreal_all : extTI TI ∈ realNFinset n := by
      rw [realNFinset, Fintype.mem_piFinset]
      intro i
      simp only [realTFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (isReal3_iff (S i)).mp (hSR i) with ⟨h, hh⟩
      exact (isReal3_iff _).mpr ⟨h, fun x b hxb => hh x b ((sub3_iff _ _).mp (hsub_all i) hxb)⟩
    have hcard_eq : (∑ i : Fin n, card3 (extTI TI i)) = ∑ i : I, card3 (TI i) := by
      have h1 : (∑ i : Fin n, card3 (extTI TI i)) = ∑ i ∈ Iset, card3 (extTI TI i) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp only [extTI, hi, ↓reduceDIte, card3_zero]
      rw [h1, ← Finset.sum_coe_sort Iset]
      apply Finset.sum_congr rfl
      intro i _
      simp [extTI, i.2]
    have hcard_le : (∑ i : Fin n, card3 (extTI TI i)) ≤ k := by
      rw [hcard_eq, hk]
      have hI_le_n : (Fintype.card I : ℝ) ≤ (n : ℝ) := by
        rw [Fintype.card_coe]
        have hle : Iset.card ≤ n := by simpa using Finset.card_le_univ Iset
        exact_mod_cast hle
      have hr1_nn : (0 : ℝ) ≤ r1 := by unfold r1 etaVal; linarith [r0_bounds.1]
      have hreal_le : ((∑ i : I, card3 (TI i) : ℕ) : ℝ) ≤ r1 * (n : ℝ) := by nlinarith
      exact Nat.le_floor hreal_le
    exact ⟨Finset.mem_filter.mpr ⟨hreal_all, hcard_le⟩, hsub_all⟩
  let embSub : {TI // TI ∈ GoodI} ↪ {T // T ∈ domFinset n k} :=
    ⟨fun TI => ⟨extTI TI.val, (hext_mem TI.val TI.2).1⟩, by
      intro T₁ T₂ heq
      apply Subtype.ext; funext i
      have h1 := congrFun (congrArg Subtype.val heq) i.val
      simpa [extTI, i.2] using h1⟩
  have hval_eq : ∀ TI : {TI // TI ∈ GoodI},
      (∏ i : I, qCov (uGrid M jStar) (TI.val i) (S i.val)) =
      ∏ i : Fin n, qCov (uGrid M jStar) ((embSub TI).val i) (S i) := by
    intro TI
    have h1 : (∏ i : Fin n, qCov (uGrid M jStar) (extTI TI.val i) (S i)) =
        ∏ i ∈ Iset, qCov (uGrid M jStar) (extTI TI.val i) (S i) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have hSi_val : (S i).val = 0 := by
        simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      have hSi0 : S i = 0 := Fin.ext hSi_val
      have hex0 : extTI TI.val i = 0 := by simp only [extTI, hi, ↓reduceDIte]
      rw [hex0, hSi0]
      exact qCov_empty (uGrid M jStar)
    change (∏ i : I, qCov (uGrid M jStar) (TI.val i) (S i.val)) =
      ∏ i : Fin n, qCov (uGrid M jStar) (extTI TI.val i) (S i)
    rw [h1, ← Finset.prod_coe_sort Iset]
    apply Finset.prod_congr rfl
    intro i _
    simp [extTI, i.2]
  calc ∑ TI ∈ GoodI, ∏ i : I, qCov (uGrid M jStar) (TI i) (S i.val)
      = ∑ TI ∈ GoodI.attach, ∏ i : I, qCov (uGrid M jStar) (TI.val i) (S i.val) :=
        (Finset.sum_attach GoodI _).symm
    _ = ∑ TI ∈ GoodI.attach, ∏ i : Fin n, qCov (uGrid M jStar) ((embSub TI).val i) (S i) :=
        Finset.sum_congr rfl fun TI _ => hval_eq TI
    _ = ∑ T ∈ GoodI.attach.map embSub, ∏ i : Fin n, qCov (uGrid M jStar) (T.val i) (S i) :=
        (Finset.sum_map GoodI.attach embSub
          (fun T : {T // T ∈ domFinset n k} => ∏ i : Fin n, qCov (uGrid M jStar) (T.val i) (S i))).symm
    _ ≤ ∑ T ∈ SubS, ∏ i : Fin n, qCov (uGrid M jStar) (T.val i) (S i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro T hT
          rcases Finset.mem_map.mp hT with ⟨TI, _, rfl⟩
          simp only [SubS, Finset.mem_filter, Finset.mem_univ, true_and, embSub]
          exact (hext_mem TI.val TI.2).2
        · intro T _ _
          refine Finset.prod_nonneg fun i _ => ?_
          unfold qCov
          apply Finset.sum_nonneg
          intro h _
          have hTR : isReal3 (T.val i) = true := by
            have := Fintype.mem_piFinset.mp (Finset.mem_filter.mp T.2).1 i
            simpa [realTFinset] using this
          exact pDist_nonneg (uGrid_mem hMpos jStar).1 (uGrid_mem hMpos jStar).2 hTR h

open Classical in
lemma fail_prob_lt_inv_pow (M : ℕ) (hM : M = 100000000) {n k : ℕ}
    (hk : k = Nat.floor (r1 * (n : ℝ))) (hn : 10 ^ 18 ≤ n)
    (hgr : (n : ℝ) * Real.log 243 <
      (1 / (2 * ((M + 1 : ℕ) : ℝ))) * Real.exp ((n : ℝ) / 20000000))
    {S : Fin n → Fin 243} (hS : S ∈ realNFinset n) :
    (∑ D ∈ Finset.univ.filter (fun D : {T // T ∈ domFinset n k} → (Fin n → Fin 10) => ¬ coversTab D S),
      ∏ T : {T // T ∈ domFinset n k}, PTProb M T.val (D T)) < 1 / (243 : ℝ) ^ n := by
  have hMpos : 0 < M := by omega
  rw [fail_prob_eq_prod]
  let SubS : Finset {T // T ∈ domFinset n k} :=
    Finset.univ.filter fun T => ∀ i, sub3 (T.val i) (S i) = true
  have hSR : ∀ i, isReal3 (S i) = true := fun i => by
    have := Fintype.mem_piFinset.mp hS i
    simpa [realTFinset] using this
  let Iset : Finset (Fin n) := Finset.univ.filter fun i => (S i).val ≠ 0
  by_cases hsmall : 5 * Iset.card ≤ k
  · have hS_card : (∑ i : Fin n, card3 (S i)) ≤ k := by
      have h1 : (∑ i : Fin n, card3 (S i)) = ∑ i ∈ Iset, card3 (S i) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        have h0 : S i = 0 := Fin.ext hi
        rw [h0, card3_zero]
      rw [h1]
      calc ∑ i ∈ Iset, card3 (S i)
          ≤ ∑ _i ∈ Iset, 5 := Finset.sum_le_sum fun i _ => card3_le_five (S i)
        _ = 5 * Iset.card := by simp [mul_comm]
        _ ≤ k := hsmall
    have hSDom : S ∈ domFinset n k := Finset.mem_filter.mpr ⟨hS, hS_card⟩
    let TS : {T // T ∈ domFinset n k} := ⟨S, hSDom⟩
    have hTS_mem : TS ∈ SubS := by
      simp only [SubS, Finset.mem_filter, Finset.mem_univ, true_and, TS]
      intro i; rw [sub3_iff]
    have hzero : 1 - (∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
        PTProb M S h) = 0 := by
      have heq : (∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
          PTProb M S h) = ∑ h : Fin n → Fin 10, PTProb M S h := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro h _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
        rcases hnot with ⟨i, hi⟩
        have hf : compat3 (S i) (h i) = false := Bool.eq_false_iff.mpr hi
        unfold PTProb
        suffices h0 : ∑ j : Fin (M + 1), ∏ l : Fin n, pDist (uGrid M j) (S l) (h l) = 0 by
          rw [h0, mul_zero]
        apply Finset.sum_eq_zero
        intro j _
        exact Finset.prod_eq_zero (Finset.mem_univ i) (pDist_compat_zero (uGrid M j) hf)
      rw [heq, PTProb_sum_one M hSDom, sub_self]
    rw [Finset.prod_eq_zero hTS_mem hzero]
    positivity
  · push Not at hsmall
    have hr1_gt : (7 / 10 : ℝ) < r1 := by unfold r1 etaVal; linarith [r0_bounds.1]
    have hk_lb : (7 / 10 : ℝ) * (n : ℝ) - 1 ≤ (k : ℝ) := by
      rw [hk]
      have := Nat.sub_one_lt_floor (r1 * (n : ℝ))
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    let I := {i : Fin n // i ∈ Iset}
    have hm_eq : Fintype.card I = Iset.card := Fintype.card_coe Iset
    have hm_ge_frac : (n : ℝ) / 10 ≤ (Fintype.card I : ℝ) := by
      rw [hm_eq]
      have h1 : (k : ℝ) < 5 * (Iset.card : ℝ) := by exact_mod_cast hsmall
      have hn_ge : (10 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hm_ge : (10 ^ 16 : ℕ) ≤ Fintype.card I := by
      have hn_ge : (10 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (10 ^ 16 : ℝ) ≤ (Fintype.card I : ℝ) := by linarith
      exact_mod_cast h1
    have h1_sub_nn : ∀ T ∈ SubS,
        0 ≤ 1 - ∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
          PTProb M T.val h := by
      intro T _
      have hle : (∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
          PTProb M T.val h) ≤ ∑ h : Fin n → Fin 10, PTProb M T.val h :=
        Finset.sum_le_univ_sum_of_nonneg (PTProb_nonneg hMpos T.2)
      rw [PTProb_sum_one M T.2] at hle; linarith
    have hprod_exp :
        (∏ T ∈ SubS, (1 - ∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
          PTProb M T.val h)) ≤
        Real.exp (- ∑ T ∈ SubS, ∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
          PTProb M T.val h) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply real_prod_le_prod SubS _ _ h1_sub_nn
      intro T _
      linarith [Real.add_one_le_exp (- ∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
        PTProb M T.val h)]
    rcases chebyshev_covering_sum M hM (fun i : I => S i.val)
      (fun i => hSR i.val) (fun i => (Finset.mem_filter.mp i.2).2) hm_ge with ⟨jStar, hjStar⟩
    have hsum_ge :
        (1 / ((M + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * Real.exp ((Fintype.card I : ℝ) / 2000000)) ≤
        ∑ T ∈ SubS, ∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
          PTProb M T.val h := by
      simp_rw [PTProb_cov_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsingle_j : (∑ T ∈ SubS, ∏ i : Fin n, qCov (uGrid M jStar) (T.val i) (S i)) ≤
          ∑ T ∈ SubS, ∑ j : Fin (M + 1), ∏ i : Fin n, qCov (uGrid M j) (T.val i) (S i) := by
        apply Finset.sum_le_sum
        intro T _
        refine Finset.single_le_sum
          (f := fun j : Fin (M + 1) => ∏ i : Fin n, qCov (uGrid M j) (T.val i) (S i))
          (fun j _ => Finset.prod_nonneg fun i _ => ?_) (Finset.mem_univ jStar)
        unfold qCov
        apply Finset.sum_nonneg
        intro h _
        have hTR : isReal3 (T.val i) = true := by
          have := Fintype.mem_piFinset.mp (Finset.mem_filter.mp T.2).1 i
          simpa [realTFinset] using this
        exact pDist_nonneg (uGrid_mem hMpos j).1 (uGrid_mem hMpos j).2 hTR h
      exact (hjStar.trans (subS_qCov_sum_ge hMpos hk hSR jStar)).trans hsingle_j
    have hgt_exp : (n : ℝ) * Real.log 243 <
        ∑ T ∈ SubS, ∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin 10 => ∀ i, compat3 (S i) (h i) = true),
          PTProb M T.val h := by
      have hexp_mono : Real.exp ((n : ℝ) / 20000000) ≤ Real.exp ((Fintype.card I : ℝ) / 2000000) := by
        apply Real.exp_le_exp.mpr
        linarith [hm_ge_frac]
      have hstep : (1 / (2 * ((M + 1 : ℕ) : ℝ))) * Real.exp ((n : ℝ) / 20000000) ≤
          (1 / ((M + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * Real.exp ((Fintype.card I : ℝ) / 2000000)) := by
        have : (1 / (2 * ((M + 1 : ℕ) : ℝ))) * Real.exp ((n : ℝ) / 20000000) =
            (1 / ((M + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * Real.exp ((n : ℝ) / 20000000)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_mono (by norm_num)) (by positivity)
      exact lt_of_lt_of_le (lt_of_lt_of_le hgr hstep) hsum_ge
    refine lt_of_le_of_lt hprod_exp ?_
    have h243 : (1 / (243 : ℝ) ^ n) = Real.exp (- ((n : ℝ) * Real.log 243)) := by
      rw [Real.exp_neg, one_div, ← Real.log_pow, Real.exp_log (by positivity)]
    rw [h243]
    exact Real.exp_lt_exp.mpr (by linarith)

open Classical in
/-- Finite probabilistic method: `budget (Fin 5) HSet true n (Nat.floor (r1 * n))` for large `n`. -/
lemma budget_upper_of_M (M : ℕ) (hM : M = 100000000) :
    ∀ᶠ n : ℕ in Filter.atTop, budget (Fin 5) HSet true n (Nat.floor (r1 * (n : ℝ))) := by
  have hMpos : 0 < M := by omega
  have hgrowth : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * Real.log 243 <
        (1 / (2 * ((M + 1 : ℕ) : ℝ))) * Real.exp ((n : ℝ) / 20000000) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / Real.exp ((n : ℝ) / 20000000))
        Filter.atTop (nhds 0) := by
      have hre := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := hre.comp (tendsto_natCast_atTop_atTop.atTop_div_const
        (show (0 : ℝ) < 20000000 by norm_num))
      have hscale := hcomp.const_mul (20000000 : ℝ)
      rw [mul_zero] at hscale
      refine hscale.congr fun n => ?_
      simp only [Function.comp_apply, pow_one, Real.exp_neg]
      field_simp
    have hpos : (0 : ℝ) < (1 / (2 * ((M + 1 : ℕ) : ℝ))) / Real.log 243 := by
      have hlog : 0 < Real.log 243 := Real.log_pos (by norm_num)
      positivity
    filter_upwards [h1.eventually (gt_mem_nhds hpos)] with n hn
    have hlog : 0 < Real.log 243 := Real.log_pos (by norm_num)
    have hexp : 0 < Real.exp ((n : ℝ) / 20000000) := Real.exp_pos _
    rw [div_lt_div_iff₀ hexp hlog] at hn
    exact hn
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 18), hgrowth] with n hn hgr
  let k := Nat.floor (r1 * (n : ℝ))
  let Table := {T : Fin n → Fin 243 // T ∈ domFinset n k} → (Fin n → Fin 10)
  let W (D : Table) : ℝ := ∏ T : {T // T ∈ domFinset n k}, PTProb M T.val (D T)
  have hW_nn : ∀ D : Table, 0 ≤ W D := fun D => Finset.prod_nonneg fun T _ => PTProb_nonneg hMpos T.2 (D T)
  have hW_sum : ∑ D : Table, W D = 1 := by
    unfold W
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun T _ => PTProb_sum_one M T.2
  have hsum_fail :
      (∑ D : Table, W D * (((realNFinset n).filter fun S => ¬ coversTab D S).card : ℝ)) < 1 := by
    have hswap :
        (∑ D : Table, W D * (((realNFinset n).filter fun S => ¬ coversTab D S).card : ℝ)) =
        ∑ S ∈ realNFinset n, ∑ D ∈ Finset.univ.filter (fun D : Table => ¬ coversTab D S), W D := by
      have h1 : ∀ D : Table,
          W D * (((realNFinset n).filter fun S => ¬ coversTab D S).card : ℝ) =
          ∑ S ∈ realNFinset n, if ¬ coversTab D S then W D else 0 := by
        intro D
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hswap]
    have hcard_le : ((realNFinset n).card : ℝ) ≤ (243 : ℝ) ^ n := by
      have : (realNFinset n).card ≤ (Finset.univ : Finset (Fin n → Fin 243)).card := Finset.card_le_univ _
      simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at this
      exact_mod_cast this
    have hne_R : (realNFinset n).Nonempty := by
      refine ⟨fun _ => 0, ?_⟩
      rw [realNFinset, Fintype.mem_piFinset]; intro _
      simp only [realTFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact isReal3_zero
    calc ∑ S ∈ realNFinset n, ∑ D ∈ Finset.univ.filter (fun D : Table => ¬ coversTab D S), W D
        < ∑ _S ∈ realNFinset n, (1 / (243 : ℝ) ^ n) :=
          Finset.sum_lt_sum_of_nonempty hne_R fun S hS => fail_prob_lt_inv_pow M hM rfl hn hgr hS
      _ = ((realNFinset n).card : ℝ) * (1 / (243 : ℝ) ^ n) := by simp
      _ ≤ (243 : ℝ) ^ n * (1 / (243 : ℝ) ^ n) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  have hex_D : ∃ D : Table, ∀ S ∈ realNFinset n, coversTab D S := by
    by_contra hnone
    push Not at hnone
    have hge1 : (1 : ℝ) ≤ ∑ D : Table, W D * (((realNFinset n).filter fun S => ¬ coversTab D S).card : ℝ) := by
      rw [← hW_sum]
      apply Finset.sum_le_sum
      intro D _
      rcases hnone D with ⟨S, hSR, hnc⟩
      have hpos : (1 : ℝ) ≤ (((realNFinset n).filter fun S => ¬ coversTab D S).card : ℝ) := by
        have : 0 < ((realNFinset n).filter fun S => ¬ coversTab D S).card :=
          Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hSR, hnc⟩⟩
        exact_mod_cast this
      exact le_mul_of_one_le_right (hW_nn D) hpos
    linarith
  rcases hex_D with ⟨Dtab, hDtab⟩
  let D : Finset ((Fin n × Fin 5) × Bool) → (Fin n × Fin 5) → Bool := fun Tfin p =>
    let T : Fin n → Fin 243 := fun i => ofFinset3 (unpackSlice Tfin i)
    if hT : T ∈ domFinset n k then row (Dtab ⟨T, hT⟩ p.1) p.2 else row 0 p.2
  refine ⟨D, ?_, ?_⟩
  · intro _ Tfin i
    let T : Fin n → Fin 243 := fun j => ofFinset3 (unpackSlice Tfin j)
    by_cases hT : T ∈ domFinset n k
    · refine ⟨Dtab ⟨T, hT⟩ i, ?_⟩
      funext x; simp [D, T, hT]
    · refine ⟨0, ?_⟩
      funext x; simp [D, T, hT]
  · intro Sfin hSfin
    rcases hSfin with ⟨h, hhH, hhS⟩
    choose hidx hhidx using hhH
    have hSreal : ∀ i x b, ((i, x), b) ∈ Sfin → row (hidx i) x = b := by
      intro i x b hb
      rw [hhidx i]; exact hhS i x b hb
    let S : Fin n → Fin 243 := fun i => ofFinset3 (unpackSlice Sfin i)
    rcases packTuple_unpack hSreal with ⟨hSpack, hScomp⟩
    have hSR : S ∈ realNFinset n := by
      rw [realNFinset, Fintype.mem_piFinset]
      intro i
      simp only [realTFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isReal3_iff (S i)).mpr ⟨hidx i, (compat3_iff _ _).mp (hScomp i)⟩
    rcases hDtab S hSR with ⟨⟨T, hTDom⟩, hTsub, hTcov⟩
    refine ⟨packTuple T, ?_, ?_, ?_⟩
    · intro ⟨⟨i, x⟩, b⟩ hmem
      rw [← hSpack, mem_packTuple]
      exact (sub3_iff (T i) (S i)).mp (hTsub i) ((mem_packTuple T i x b).mp hmem)
    · rw [packTuple_card]
      exact (Finset.mem_filter.mp hTDom).2
    · intro ⟨i, x⟩ b hmem
      have hunpack : (fun j => ofFinset3 (unpackSlice (packTuple T) j)) = T := by
        funext j
        have hslice_eq : unpackSlice (packTuple T) j = toFinset3 (T j) := by
          ext ⟨x', b'⟩
          simp [unpackSlice, mem_packTuple]
        rw [hslice_eq, ofFinset3_toFinset3]
      simp only [D, hunpack, hTDom, ↓reduceDIte]
      rw [← hSpack, mem_packTuple] at hmem
      exact (compat3_iff (S i) (Dtab ⟨T, hTDom⟩ i)).mp (hTcov i) x b hmem

lemma budget_upper_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, budget (Fin 5) HSet true n (Nat.floor (r1 * (n : ℝ))) :=
  budget_upper_of_M 100000000 rfl

lemma rate_upper_bound : kOpt_subadditive.lim < (70160 / 100000 : ℝ) := by
  have hle : ∀ᶠ n : ℕ in Filter.atTop, (kOpt n : ℝ) / n ≤ r1 := by
    filter_upwards [Filter.eventually_ge_atTop 1, budget_upper_eventually] with n hn hb
    have hk : kOpt n ≤ Nat.floor (r1 * (n : ℝ)) := (kOpt_optimal n).2 _ hb
    have hkr : (kOpt n : ℝ) ≤ r1 * (n : ℝ) := by
      have h1 : (kOpt n : ℝ) ≤ (Nat.floor (r1 * (n : ℝ)) : ℝ) := by exact_mod_cast hk
      have hr1_nn : 0 ≤ r1 := by unfold r1 etaVal; linarith [r0_bounds.1]
      exact h1.trans (Nat.floor_le (mul_nonneg hr1_nn (Nat.cast_nonneg n)))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (div_le_iff₀ hn_pos).mpr hkr
  have hlim_le : kOpt_subadditive.lim ≤ r1 := le_of_tendsto kOpt_tendsto_lim hle
  exact lt_of_le_of_lt hlim_le r1_lt_target

end Conjectures.SampleCompression.PentagonProperRateAux

theorem Conjectures.SampleCompression.PentagonProperRate : (by
  classical
  let budget (X : Type) (H : Set (X → Bool)) (p : Bool) (n k : ℕ) : Prop :=
    ∃ D : Finset ((Fin n × X) × Bool) → (Fin n × X) → Bool,
      (p = true → ∀ T, ∀ i, (fun x => D T (i,x)) ∈ H) ∧
      ∀ S : Finset ((Fin n × X) × Bool),
        (∃ h : Fin n → X → Bool, (∀ i, h i ∈ H) ∧
          ∀ i x b, ((i,x),b) ∈ S → h i x = b) →
        ∃ T : Finset ((Fin n × X) × Bool), T ⊆ S ∧ T.card ≤ k ∧
          ∀ y b, (y,b) ∈ S → D T y = b
  let optimal (X : Type) (H : Set (X → Bool)) (p : Bool) (k : ℕ → ℕ) : Prop :=
    ∀ n, budget X H p n (k n) ∧ ∀ a, budget X H p n a → k n ≤ a
  let row (i : Fin 10) (x : Fin 5) :=
    Nat.testBit (![3,6,11,12,13,17,21,22,24,26] i : ℕ) x.val
  exact ∃ k : ℕ → ℕ, optimal (Fin 5) (Set.range row) true k ∧
    ∃ r : ℝ, 70159 / 100000 < r ∧ r < 70160 / 100000 ∧
      Filter.Tendsto (fun n : ℕ => (k n : ℝ) / n) Filter.atTop (nhds r)) := by
  exact ⟨Conjectures.SampleCompression.PentagonProperRateAux.kOpt,
    Conjectures.SampleCompression.PentagonProperRateAux.kOpt_optimal,
    Conjectures.SampleCompression.PentagonProperRateAux.kOpt_subadditive.lim,
    Conjectures.SampleCompression.PentagonProperRateAux.rate_lower_bound,
    Conjectures.SampleCompression.PentagonProperRateAux.rate_upper_bound,
    Conjectures.SampleCompression.PentagonProperRateAux.kOpt_tendsto_lim⟩
