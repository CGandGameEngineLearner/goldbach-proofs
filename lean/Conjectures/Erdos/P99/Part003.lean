import Mathlib
import Conjectures.Erdos.P99.Part002

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- SkeletonChain.SkeletonSecondOrderA#s1
namespace E99.SecondOrder
section FanApprox
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι : Type*}
variable {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)}
lemma edge_dist_le {ui uj ua ub n p₀ p₁ x y : Space3} {hi hj ha hb t : ℝ}
    (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) (hc : inner ℝ ui uj ^ 2 < 1) (hn : n ≠ 0)
    (hni : inner ℝ ui n = 0) (hnj : inner ℝ uj n = 0)
    (hna : 0 < inner ℝ ua n) (hnb : inner ℝ ub n < 0)
    (hi0 : inner ℝ ui p₀ = hi) (hi1 : inner ℝ ui p₁ = hi)
    (hj0 : inner ℝ uj p₀ = hj) (hj1 : inner ℝ uj p₁ = hj)
    (ha0 : inner ℝ ua p₀ = ha) (ha1 : inner ℝ ua p₁ ≤ ha)
    (hb1 : inner ℝ ub p₁ = hb)
    (hxi : inner ℝ ui x = hi + t) (hxj : inner ℝ uj x = hj + t)
    (hxa : inner ℝ ua x ≤ ha + t) (hxb : inner ℝ ub x ≤ hb + t)
    (hyi : inner ℝ ui y = hi + t) (hyj : inner ℝ uj y = hj + t)
    (hya : inner ℝ ua y ≤ ha + t) (hyb : inner ℝ ub y ≤ hb + t) :
    dist x y ≤ ‖p₀ - p₁‖ + t * (((1 - inner ℝ ua ((1 + inner ℝ ui uj)⁻¹ • (ui + uj))) /
      inner ℝ ua n - (1 - inner ℝ ub ((1 + inner ℝ ui uj)⁻¹ • (ui + uj))) / inner ℝ ub n) * ‖n‖) := by
  set c := inner ℝ ui uj with hcdef
  have hc1 : 1 + c ≠ 0 := by nlinarith
  set e : Space3 := (1 + c)⁻¹ • (ui + uj) with he
  have hui' : inner ℝ ui ui = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hui]; norm_num
  have huj' : inner ℝ uj uj = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, huj]; norm_num
  have hei : inner ℝ ui e = 1 := by
    rw [he, inner_smul_right, inner_add_right, hui', ← hcdef]; exact inv_mul_cancel₀ hc1
  have hej : inner ℝ uj e = 1 := by
    rw [he, inner_smul_right, inner_add_right, huj', real_inner_comm ui uj, ← hcdef, add_comm c 1]
    exact inv_mul_cancel₀ hc1
  set A := inner ℝ ua n
  set B := inner ℝ ub n
  set Ka := 1 - inner ℝ ua e
  set Kb := 1 - inner ℝ ub e
  have hperp : ∀ d : Space3, inner ℝ ui d = 0 → inner ℝ uj d = 0 →
      d = (inner ℝ d n / ‖n‖ ^ 2) • n := fun d h1 h2 => eq_smul_normal hui huj hc hn hni hnj h1 h2
  have key : ∀ w : Space3, inner ℝ ui w = hi + t → inner ℝ uj w = hj + t →
      inner ℝ ua w ≤ ha + t → inner ℝ ub w ≤ hb + t →
      w - t • e - p₀ = (inner ℝ (w - t • e - p₀) n / ‖n‖ ^ 2) • n ∧
      inner ℝ (w - t • e - p₀) n / ‖n‖ ^ 2 ≤ t * Ka / A ∧
      inner ℝ (p₁ - p₀) n / ‖n‖ ^ 2 + t * Kb / B ≤ inner ℝ (w - t • e - p₀) n / ‖n‖ ^ 2 := by
    intro w hwi hwj hwa hwb
    have hd := hperp (w - t • e - p₀)
      (by rw [inner_sub_right, inner_sub_right, inner_smul_right, hei, hwi, hi0]; ring)
      (by rw [inner_sub_right, inner_sub_right, inner_smul_right, hej, hwj, hj0]; ring)
    have hd1 := hperp (p₁ - p₀) (by rw [inner_sub_right, hi0, hi1, sub_self])
      (by rw [inner_sub_right, hj0, hj1, sub_self])
    refine ⟨hd, ?_, ?_⟩
    · have h1 : inner ℝ ua (w - t • e - p₀) ≤ t * Ka := by
        rw [inner_sub_right, inner_sub_right, inner_smul_right, ha0]; simp only [Ka]; linarith
      rw [hd, inner_smul_right] at h1
      rw [le_div_iff₀ hna]; linarith
    · have h2 : inner ℝ ub (w - t • e - p₀) - inner ℝ ub (p₁ - p₀) ≤ t * Kb := by
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_sub_right]
        simp only [Kb]; linarith
      rw [hd, hd1, inner_smul_right, inner_smul_right] at h2
      have : t * Kb / B ≤ inner ℝ (w - t • e - p₀) n / ‖n‖ ^ 2 - inner ℝ (p₁ - p₀) n / ‖n‖ ^ 2 := by
        rw [div_le_iff_of_neg hnb]; linarith
      linarith
  obtain ⟨hx1, hx2, hx3⟩ := key x hxi hxj hxa hxb
  obtain ⟨hy1, hy2, hy3⟩ := key y hyi hyj hya hyb
  set σx := inner ℝ (x - t • e - p₀) n / ‖n‖ ^ 2
  set σy := inner ℝ (y - t • e - p₀) n / ‖n‖ ^ 2
  set ρ := inner ℝ (p₁ - p₀) n / ‖n‖ ^ 2
  have hd1 : p₁ - p₀ = ρ • n := eq_smul_normal hui huj hc hn hni hnj
    (by rw [inner_sub_right, hi0, hi1, sub_self]) (by rw [inner_sub_right, hj0, hj1, sub_self])
  have hρ : ρ ≤ 0 := by
    have : inner ℝ ua (p₁ - p₀) ≤ 0 := by rw [inner_sub_right]; linarith
    rw [hd1, inner_smul_right] at this
    by_contra h; push_neg at h; nlinarith
  have hxy : x - y = (σx - σy) • n := by
    rw [sub_smul, ← hx1, ← hy1]; abel
  have hp : ‖p₀ - p₁‖ = -ρ * ‖n‖ := by
    rw [← neg_sub, norm_neg, hd1, norm_smul, Real.norm_eq_abs, abs_of_nonpos hρ]
  rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, hp]
  have hab : |σx - σy| ≤ t * Ka / A - ρ - t * Kb / B := by
    rw [abs_le]; constructor <;> linarith
  have hn0 : 0 ≤ ‖n‖ := norm_nonneg _
  have : t * ((Ka / A - Kb / B) * ‖n‖) = (t * Ka / A - t * Kb / B) * ‖n‖ := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_right hab hn0
  linarith
lemma inner_shiftDir {ui uj : Space3} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1)
    (hc : inner ℝ ui uj ^ 2 < 1) :
    inner ℝ ui ((1 + inner ℝ ui uj)⁻¹ • (ui + uj)) = 1 ∧
      inner ℝ uj ((1 + inner ℝ ui uj)⁻¹ • (ui + uj)) = 1 := by
  have hc1 : 1 + inner ℝ ui uj ≠ 0 := by nlinarith
  have hui' : inner ℝ ui ui = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hui]; norm_num
  have huj' : inner ℝ uj uj = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, huj]; norm_num
  constructor
  · rw [inner_smul_right, inner_add_right, hui']; exact inv_mul_cancel₀ hc1
  · rw [inner_smul_right, inner_add_right, huj', real_inner_comm ui uj, add_comm _ (1:ℝ)]
    exact inv_mul_cancel₀ hc1
lemma edge_point_eventually {S : Finset ι} {u : ι → Space3} {h : ι → ℝ} {i j : ι}
    (hu : ∀ k ∈ S, ‖u k‖ = 1) (hiS : i ∈ S) (hjS : j ∈ S) (hc : inner ℝ (u i) (u j) ^ 2 < 1)
    (hcone : ∀ k ∈ S, k ≠ i → k ≠ j → ∀ α β : ℝ, u k = α • u i + β • u j → ¬ (0 ≤ α ∧ 0 ≤ β))
    {p₀ p₁ : Space3} (hne : p₀ ≠ p₁) (hp₀ : ∀ k ∈ S, inner ℝ (u k) p₀ ≤ h k)
    (hp₁ : ∀ k ∈ S, inner ℝ (u k) p₁ ≤ h k)
    (hi0 : inner ℝ (u i) p₀ = h i) (hi1 : inner ℝ (u i) p₁ = h i)
    (hj0 : inner ℝ (u j) p₀ = h j) (hj1 : inner ℝ (u j) p₁ = h j)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p₀ + lam • (p₁ - p₀) + t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j)) ∈
      polyFacet S u (fun k => h k + t) i ∩ polyFacet S u (fun k => h k + t) j := by
  set c := inner ℝ (u i) (u j) with hcdef
  set e : Space3 := (1 + c)⁻¹ • (u i + u j) with he
  set w := p₀ + lam • (p₁ - p₀) with hw
  obtain ⟨hei, hej⟩ := inner_shiftDir (hu i hiS) (hu j hjS) hc
  have hwk : ∀ k, inner ℝ (u k) w = (1 - lam) * inner ℝ (u k) p₀ + lam * inner ℝ (u k) p₁ := by
    intro k; rw [hw, inner_add_right, inner_smul_right, inner_sub_right]; ring
  have hc1 : c < 1 := by nlinarith
  have hke : ∀ k ∈ S, inner ℝ (u k) p₀ = h k → inner ℝ (u k) p₁ = h k → inner ℝ (u k) e ≤ 1 := by
    intro k hk hk0 hk1
    by_cases hki : k = i
    · subst hki; exact hei.le
    by_cases hkj : k = j
    · subst hkj; exact hej.le
    obtain ⟨n, hn0, hni, hnj⟩ := exists_orth_pair (u i) (u j)
    rw [real_inner_comm] at hni hnj
    have hd := eq_smul_normal (hu i hiS) (hu j hjS) hc hn0 hni hnj (d := p₁ - p₀)
      (by rw [inner_sub_right, hi0, hi1, sub_self]) (by rw [inner_sub_right, hj0, hj1, sub_self])
    set ρ := inner ℝ (p₁ - p₀) n / ‖n‖ ^ 2
    have hρ : ρ ≠ 0 := by
      intro h0; rw [h0, zero_smul, sub_eq_zero] at hd; exact hne hd.symm
    have hkn : inner ℝ (u k) n = 0 := by
      have : inner ℝ (u k) (p₁ - p₀) = 0 := by rw [inner_sub_right, hk0, hk1, sub_self]
      rw [hd, inner_smul_right] at this
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hρ
      · exact h0
    obtain ⟨α, β, hab⟩ := eq_comb_of_inner_normal (hu i hiS) (hu j hjS) hc hn0 hni hnj hkn
    have hpos := hcone k hk hki hkj α β hab
    have hii : inner ℝ (u i) (u i) = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, hu i hiS]; norm_num
    have hjj : inner ℝ (u j) (u j) = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, hu j hjS]; norm_num
    have hunit : α ^ 2 + β ^ 2 + 2 * α * β * c = 1 := by
      have h1 : inner ℝ (u k) (u k) = (1:ℝ) := by
        rw [real_inner_self_eq_norm_sq, hu k hk]; norm_num
      rw [hab] at h1
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hii, hjj, real_inner_comm (u i) (u j), ← hcdef] at h1
      linarith
    have hval : inner ℝ (u k) e = α + β := by
      have h1 : inner ℝ (u k) e = α * inner ℝ (u i) e + β * inner ℝ (u j) e := by
        rw [hab, inner_add_left, inner_smul_left, inner_smul_left]; simp
      rw [h1, hei, hej]; ring
    rw [hval]
    exact add_le_one_of_unit hc1 hunit fun h' => hpos ⟨h'.1.le, h'.2.le⟩
  have hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k ∈ S, inner ℝ (u k) (w + t • e) ≤ h k + t := by
    rw [Filter.eventually_all_finset]
    intro k hk
    by_cases hlt : inner ℝ (u k) w < h k
    · have hcont : Tendsto (fun t : ℝ => inner ℝ (u k) (w + t • e) - t) (𝓝[>] 0)
          (𝓝 (inner ℝ (u k) w)) := by
        have := ((by fun_prop : Continuous fun t : ℝ => inner ℝ (u k) (w + t • e) - t).tendsto 0)
        simpa using this.mono_left nhdsWithin_le_nhds
      filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with t ht
      linarith
    · have h0 := hp₀ k hk
      have h1 := hp₁ k hk
      have hwle : inner ℝ (u k) w ≤ h k := by rw [hwk]; nlinarith
      have heq : inner ℝ (u k) w = h k := le_antisymm hwle (not_lt.1 hlt)
      rw [hwk] at heq
      have hk0 : inner ℝ (u k) p₀ = h k := by nlinarith
      have hk1 : inner ℝ (u k) p₁ = h k := by nlinarith
      have := hke k hk hk0 hk1
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [inner_add_right, inner_smul_right, hwk, hk0, hk1]
      nlinarith
  filter_upwards [hK] with t ht
  refine ⟨⟨ht, ?_⟩, ⟨ht, ?_⟩⟩
  · rw [inner_add_right, inner_smul_right, hwk, hi0, hi1, hei]; ring
  · rw [inner_add_right, inner_smul_right, hwk, hj0, hj1, hej]; ring
lemma sum_single_smul (v : ι → Space3) {τ : Finset ι} {k : ι} (hk : k ∈ τ) (a : ℝ) :
    ∑ m ∈ τ, (if m = k then a else 0) • v m = a • v k := by
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' τ k, if_pos hk]
lemma coeff_unique_pair {a b : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b ^ 2 < 1)
    {α β α' β' : ℝ} (h : α • a + β • b = α' • a + β' • b) : α = α' ∧ β = β' := by
  have haa : inner ℝ a a = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have e1 := congrArg (fun v => inner ℝ a v) h
  have e2 := congrArg (fun v => inner ℝ b v) h
  simp only [inner_add_right, inner_smul_right, haa, hbb, real_inner_comm a b] at e1 e2
  set c := inner ℝ a b
  have h1 : (α - α') * (1 - c ^ 2) = 0 := by linear_combination e1 - c * e2
  have h2 : α = α' := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exfalso; nlinarith
  refine ⟨h2, ?_⟩
  subst h2
  have : (β - β') * (1 - c ^ 2) = 0 := by linear_combination e2 - c * e1
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exfalso; nlinarith
lemma IsSimplicialFan.inner_sq_lt_one (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    {τ : Finset ι} (hτ : τ ∈ T) {a b : ι} (ha : a ∈ τ) (hb : b ∈ τ) (hab : a ≠ b) :
    inner ℝ (u a) (u b) ^ 2 < 1 := by
  have hua := hu a (hfan.subset τ hτ ha)
  have hub := hu b (hfan.subset τ hτ hb)
  set c := inner ℝ (u a) (u b) with hc
  by_contra hcon
  push_neg at hcon
  have hcs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm (u a) (u b)
    rw [hua, hub, one_mul] at this; exact this
  have hc2 : c ^ 2 = 1 := by nlinarith [abs_nonneg c, sq_abs c]
  have hsq : ‖u a - c • u b‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hua, hub, real_inner_comm (u a) (u b), ← hc]
    nlinarith
  have hzero : u a - c • u b = 0 := by
    rw [← norm_eq_zero]; exact (pow_eq_zero_iff two_ne_zero).1 hsq
  have := hfan.coeff_eq_zero hτ (fun m => (if m = a then 1 else 0) - if m = b then c else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sum_single_smul u ha, sum_single_smul u hb, one_smul]; exact hzero) a ha
  simp [hab] at this
lemma IsSimplicialFan.indep_three (hfan : IsSimplicialFan S u T) {p q r : ι}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hτ : ({p, q, r} : Finset ι) ∈ T) :
    LinearIndependent ℝ ![u p, u q, u r] := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw
  have hp : p ∈ ({p, q, r} : Finset ι) := by simp
  have hq : q ∈ ({p, q, r} : Finset ι) := by simp
  have hr : r ∈ ({p, q, r} : Finset ι) := by simp
  have key := hfan.coeff_eq_zero hτ
    (fun m => ((if m = p then w 0 else 0) + (if m = q then w 1 else 0)) +
      if m = r then w 2 else 0) (by
      simp only [add_smul, Finset.sum_add_distrib]
      rw [sum_single_smul u hp, sum_single_smul u hq, sum_single_smul u hr]; exact hw)
  have h0 := key p hp
  have h1 := key q hq
  have h2 := key r hr
  simp [hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm] at h0 h1 h2
  intro m; fin_cases m <;> simp [h0, h1, h2]
lemma single_lt_two {ui uj ua : Space3} {α : ℝ} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1)
    (hua : ‖ua‖ = 1) (hc : inner ℝ ui uj ^ 2 < 1) (hz : ui + uj = α • ua) : α < 2 := by
  have h1 : inner ℝ (ui + uj) (ui + uj) = 2 + 2 * inner ℝ ui uj := by
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hui, huj,
      real_inner_comm ui uj]
    ring
  have h2 : inner ℝ (α • ua) (α • ua) = α ^ 2 := by
    simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hua,
      RCLike.conj_to_real]
    ring
  rw [hz, h2] at h1
  have : inner ℝ ui uj < 1 := by nlinarith
  nlinarith
lemma pair_sum_lt_two {ui uj ua ub n : Space3} {αa αb : ℝ} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1)
    (hua : ‖ua‖ = 1) (hub : ‖ub‖ = 1) (hcij : inner ℝ ui uj ^ 2 < 1)
    (hcab : inner ℝ ua ub ^ 2 < 1) (hn : n ≠ 0) (hni : inner ℝ ui n = 0)
    (hnj : inner ℝ uj n = 0) (hna : inner ℝ ua n = 0) (hnb : inner ℝ ub n = 0)
    (hz : ui + uj = αa • ua + αb • ub)
    (hi : ∀ l m : ℝ, ui = l • ua + m • ub → ¬ (0 < l ∧ 0 < m))
    (hj : ∀ l m : ℝ, uj = l • ua + m • ub → ¬ (0 < l ∧ 0 < m))
    (hne : ¬ ((ui = ua ∧ uj = ub) ∨ (ui = ub ∧ uj = ua))) : αa + αb < 2 := by
  obtain ⟨li, mi, hi'⟩ := eq_comb_of_inner_normal hua hub hcab hn hna hnb hni
  obtain ⟨lj, mj, hj'⟩ := eq_comb_of_inner_normal hua hub hcab hn hna hnb hnj
  set c := inner ℝ ua ub with hc
  have hc1 : c < 1 := by nlinarith
  have haa : inner ℝ ua ua = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hua]; norm_num
  have hbb : inner ℝ ub ub = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hub]; norm_num
  have hunit : ∀ v : Space3, ‖v‖ = 1 → ∀ l m : ℝ, v = l • ua + m • ub →
      l ^ 2 + m ^ 2 + 2 * l * m * c = 1 := by
    intro v hv l m hvlm
    have h1 : inner ℝ v v = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    rw [hvlm] at h1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, haa, hbb, real_inner_comm ua ub, ← hc] at h1
    linarith
  have hui1 := hunit ui hui li mi hi'
  have huj1 := hunit uj huj lj mj hj'
  have hcoef : αa = li + lj ∧ αb = mi + mj := by
    refine coeff_unique_pair hua hub hcab ?_
    rw [← hz, hi', hj']; module
  have si := add_le_one_of_unit hc1 hui1 (hi li mi hi')
  have sj := add_le_one_of_unit hc1 huj1 (hj lj mj hj')
  rw [hcoef.1, hcoef.2]
  by_contra hcon
  have ei : li + mi = 1 := by linarith
  have ej : lj + mj = 1 := by linarith
  have hneq : ui ≠ uj := by
    intro h; rw [h, real_inner_self_eq_norm_sq, huj] at hcij; norm_num at hcij
  rcases eq_of_add_eq_one_of_unit hc1 hui1 ei with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases eq_of_add_eq_one_of_unit hc1 huj1 ej with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hneq (by rw [hi', hj', h1, h2, h3, h4])
  · exact hne (Or.inl ⟨by rw [hi', h1, h2]; simp, by rw [hj', h3, h4]; simp⟩)
  · exact hne (Or.inr ⟨by rw [hi', h1, h2]; simp, by rw [hj', h3, h4]; simp⟩)
  · exact hneq (by rw [hi', hj', h1, h2, h3, h4])
lemma IsSimplicialFan.two_term_lt_two (hfan : IsSimplicialFan S u T) (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {τ : Finset ι} (hτ : τ ∈ T) {i j a b : ι} (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j)
    (hc : inner ℝ (u i) (u j) ^ 2 < 1) (hne : ¬ FanEdge T i j) (ha : a ∈ τ) (hb : b ∈ τ)
    (hab : a ≠ b) {n : Space3} (hn0 : n ≠ 0) (hni : inner ℝ (u i) n = 0)
    (hnj : inner ℝ (u j) n = 0) {αa αb : ℝ} (hαa : 0 ≤ αa) (hαb : 0 ≤ αb)
    (hpa : 0 < αa → inner ℝ (u a) n = 0) (hpb : 0 < αb → inner ℝ (u b) n = 0)
    (hz : u i + u j = αa • u a + αb • u b) : αa + αb < 2 := by
  have haS := hfan.subset τ hτ ha
  have hbS := hfan.subset τ hτ hb
  rcases eq_or_lt_of_le hαa with h0 | hpa'
  · rw [← h0, zero_smul, zero_add] at hz
    have := single_lt_two (hu i hiS) (hu j hjS) (hu b hbS) hc hz
    linarith
  rcases eq_or_lt_of_le hαb with h0 | hpb'
  · rw [← h0, zero_smul, add_zero] at hz
    have := single_lt_two (hu i hiS) (hu j hjS) (hu a haS) hc hz
    linarith
  have hcab := hfan.inner_sq_lt_one hu hτ ha hb hab
  have hcone : ∀ k ∈ S, ∀ l m : ℝ, u k = l • u a + m • u b → ¬ (0 < l ∧ 0 < m) := by
    intro k hk l m hlm ⟨hl, hm⟩
    by_cases hka : k = a
    · subst hka
      have := (coeff_unique_pair (hu k hk) (hu b hbS) hcab
        (show (1 : ℝ) • u k + (0 : ℝ) • u b = l • u k + m • u b by rw [← hlm]; simp)).2
      linarith
    by_cases hkb : k = b
    · subst hkb
      have := (coeff_unique_pair (hu a haS) (hu k hk) hcab
        (show (0 : ℝ) • u a + (1 : ℝ) • u k = l • u a + m • u k by rw [← hlm]; simp)).1
      linarith
    apply hfan.ray_not_mem_finCone (hused k hk) hτ (B := {a, b})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
      (by simp [hka, hkb])
    refine ⟨fun x => if x = a then l else m, fun x hx => by
      dsimp only; split_ifs <;> linarith, ?_⟩
    rw [Finset.sum_pair hab]; simpa [hab.symm] using hlm
  refine pair_sum_lt_two (hu i hiS) (hu j hjS) (hu a haS) (hu b hbS) hc hcab hn0 hni hnj
    (hpa hpa') (hpb hpb') hz (hcone i hiS) (hcone j hjS) ?_
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have e1 := hinj i hiS a haS h1
    have e2 := hinj j hjS b hbS h2
    subst e1; subst e2
    exact hne ⟨hij, τ, hτ, ha, hb⟩
  · have e1 := hinj i hiS b hbS h1
    have e2 := hinj j hjS a haS h2
    subst e1; subst e2
    exact hne ⟨hij, τ, hτ, hb, ha⟩
lemma IsSimplicialFan.nonedge_dist_le (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) {g : Finset ι → Space3} {h : ι → ℝ}
    (htight : ∀ τ ∈ T, ∀ k ∈ τ, inner ℝ (u k) (g τ) = h k)
    (hle : ∀ τ ∈ T, ∀ k ∈ S, inner ℝ (u k) (g τ) ≤ h k)
    {i j : ι} (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j) (hc : inner ℝ (u i) (u j) ^ 2 < 1)
    (hne : ¬ FanEdge T i j) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, ∀ y ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, dist x y ≤ C * t := by
  obtain ⟨τ, hτ, α, hα, hz⟩ := hfan.complete (u i + u j)
  obtain ⟨n, hn0, hni, hnj⟩ := exists_orth_pair (u i) (u j)
  rw [real_inner_comm] at hni hnj
  set sα := ∑ a ∈ τ, α a with hsα
  have hτS := hfan.subset τ hτ
  have hslack : ∀ t : ℝ, ∀ x ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j,
      ∑ a ∈ τ, α a * (h a + t - inner ℝ (u a) x) ≤ t * (sα - 2) := by
    intro t x ⟨⟨_, hxi⟩, ⟨_, hxj⟩⟩
    have e1 : ∑ a ∈ τ, α a * inner ℝ (u a) x = inner ℝ (u i) x + inner ℝ (u j) x := by
      rw [← inner_add_left, hz, sum_inner]
      exact Finset.sum_congr rfl fun a _ => by rw [inner_smul_left, RCLike.conj_to_real]
    have e2 : ∑ a ∈ τ, α a * h a = inner ℝ (u i) (g τ) + inner ℝ (u j) (g τ) := by
      rw [← inner_add_left, hz, sum_inner]
      exact Finset.sum_congr rfl fun a ha => by
        rw [inner_smul_left, RCLike.conj_to_real, htight τ hτ a ha]
    have e3 : ∑ a ∈ τ, α a * (h a + t - inner ℝ (u a) x) =
        ∑ a ∈ τ, α a * h a + t * sα - ∑ a ∈ τ, α a * inner ℝ (u a) x := by
      rw [hsα, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e3, e1, e2]
    have := hle τ hτ i hiS
    have := hle τ hτ j hjS
    simp only at hxi hxj
    linarith
  have hslack_nonneg : ∀ t : ℝ, ∀ x ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, ∀ a ∈ τ, 0 ≤ α a * (h a + t - inner ℝ (u a) x) := by
    intro t x ⟨⟨hxK, _⟩, _⟩ a ha
    have := hxK a (hτS ha)
    exact mul_nonneg (hα a ha) (by simp only at this; linarith)
  have hsα0 : 0 ≤ sα := Finset.sum_nonneg fun a ha => hα a ha
  by_cases hA : ∃ a ∈ τ, 0 < α a ∧ inner ℝ (u a) n ≠ 0
  · obtain ⟨a, ha, hαa, hna⟩ := hA
    refine ⟨sα / α a / |inner ℝ (u a) n| * ‖n‖, fun t ht x hx y hy => ?_⟩
    have hbound : ∀ w ∈ polyFacet S u (fun k => h k + t) i ∩
        polyFacet S u (fun k => h k + t) j,
        0 ≤ h a + t - inner ℝ (u a) w ∧ h a + t - inner ℝ (u a) w ≤ t * sα / α a := by
      intro w hw
      have h1 := hslack t w hw
      have h2 := Finset.single_le_sum (hslack_nonneg t w hw) ha
      have h3 := hslack_nonneg t w hw a ha
      refine ⟨(mul_nonneg_iff_of_pos_left hαa).1 h3, ?_⟩
      rw [le_div_iff₀ hαa]; nlinarith
    obtain ⟨hx1, hx2⟩ := hbound x hx
    obtain ⟨hy1, hy2⟩ := hbound y hy
    obtain ⟨⟨_, hxi⟩, ⟨_, hxj⟩⟩ := hx
    obtain ⟨⟨_, hyi⟩, ⟨_, hyj⟩⟩ := hy
    simp only at hxi hxj hyi hyj
    have hd := eq_smul_normal (hu i hiS) (hu j hjS) hc hn0 hni hnj (d := x - y)
      (by rw [inner_sub_right, hxi, hyi, sub_self]) (by rw [inner_sub_right, hxj, hyj, sub_self])
    set σ := inner ℝ (x - y) n / ‖n‖ ^ 2
    have hσ : |σ| * |inner ℝ (u a) n| ≤ t * sα / α a := by
      have : inner ℝ (u a) (x - y) = σ * inner ℝ (u a) n := by
        conv_lhs => rw [hd]
        rw [inner_smul_right]
      rw [← abs_mul, ← this, inner_sub_right, abs_le]
      constructor <;> linarith
    have hpos : 0 < |inner ℝ (u a) n| := abs_pos.2 hna
    rw [dist_eq_norm, hd, norm_smul, Real.norm_eq_abs]
    have : |σ| ≤ t * sα / α a / |inner ℝ (u a) n| := by rw [le_div_iff₀ hpos]; exact hσ
    calc |σ| * ‖n‖ ≤ t * sα / α a / |inner ℝ (u a) n| * ‖n‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = sα / α a / |inner ℝ (u a) n| * ‖n‖ * t := by ring
  · push_neg at hA
    have hlt : sα < 2 := by
      obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 (hfan.card _ hτ)
      have hp : p ∈ ({p, q, r} : Finset ι) := by simp
      have hq : q ∈ ({p, q, r} : Finset ι) := by simp
      have hr : r ∈ ({p, q, r} : Finset ι) := by simp
      have hsum : ∀ F : ι → Space3, ∑ m ∈ ({p, q, r} : Finset ι), F m = F p + F q + F r := by
        intro F
        rw [Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
          Finset.sum_singleton, add_assoc]
      have hsumR : sα = α p + α q + α r := by
        rw [hsα, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
          Finset.sum_singleton, add_assoc]
      rw [hsum] at hz
      rw [hsumR]
      have two := fun {a b : ι} (ha : a ∈ ({p, q, r} : Finset ι)) (hb : b ∈ ({p, q, r} : Finset ι))
          (hab : a ≠ b) (hz' : u i + u j = α a • u a + α b • u b) =>
        hfan.two_term_lt_two hu hinj hused hτ hiS hjS hij hc hne ha hb hab hn0 hni hnj
          (hα a ha) (hα b hb) (hA a ha) (hA b hb) hz'
      by_cases hr0 : α r = 0
      · rw [hr0, zero_smul, add_zero] at hz
        have := two hp hq hpq hz; linarith
      by_cases hq0 : α q = 0
      · rw [hq0, zero_smul, add_zero] at hz
        have := two hp hr hpr hz; linarith
      by_cases hp0 : α p = 0
      · rw [hp0, zero_smul, zero_add] at hz
        have := two hq hr hqr hz; linarith
      exfalso
      have hpn := hA p hp (lt_of_le_of_ne (hα p hp) (Ne.symm hp0))
      have hqn := hA q hq (lt_of_le_of_ne (hα q hq) (Ne.symm hq0))
      have hrn := hA r hr (lt_of_le_of_ne (hα r hr) (Ne.symm hr0))
      exact hn0 (eq_zero_of_inner_three (hfan.indep_three hpq hpr hqr hτ) hpn hqn hrn)
    refine ⟨0, fun t ht x hx y _ => ?_⟩
    exfalso
    have h1 := hslack t x hx
    have h2 := Finset.sum_nonneg (hslack_nonneg t x hx)
    nlinarith
lemma IsSimplicialFan.polyK_bounded (hfan : IsSimplicialFan S u T) (h : ι → ℝ) :
    Bornology.IsBounded (polyK S u h) := by
  choose τf hτf cf hcf hzf using fun y : Space3 => hfan.complete y
  set B : Space3 → ℝ := fun y => ∑ a ∈ τf y, cf y a * h a
  have hB : ∀ y, ∀ x ∈ polyK S u h, inner ℝ y x ≤ B y := by
    intro y x hx
    conv_lhs => rw [hzf y]
    rw [sum_inner]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (hx a (hfan.subset _ (hτf y) ha)) (hcf y a ha)
  set R : ℝ := ∑ m : Fin 3, (|B (EuclideanSpace.single m 1)| + |B (-EuclideanSpace.single m 1)|)
  have hcoord : ∀ x ∈ polyK S u h, ∀ m : Fin 3, |x m| ≤ R := by
    intro x hx m
    have h1 := hB (EuclideanSpace.single m 1) x hx
    have h2 := hB (-EuclideanSpace.single m 1) x hx
    rw [EuclideanSpace.inner_single_left] at h1
    rw [inner_neg_left, EuclideanSpace.inner_single_left] at h2
    simp only [map_one, one_mul] at h1 h2
    have hle : |B (EuclideanSpace.single m 1)| + |B (-EuclideanSpace.single m 1)| ≤ R :=
      Finset.single_le_sum (f := fun m : Fin 3 =>
        |B (EuclideanSpace.single m 1)| + |B (-EuclideanSpace.single m 1)|)
        (fun _ _ => by positivity) (Finset.mem_univ m)
    rw [abs_le]
    constructor
    · linarith [le_abs_self (B (-EuclideanSpace.single m 1)), abs_nonneg (B (EuclideanSpace.single m 1))]
    · linarith [le_abs_self (B (EuclideanSpace.single m 1)), abs_nonneg (B (-EuclideanSpace.single m 1))]
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨3 * R, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hR : 0 ≤ R := le_trans (abs_nonneg _) (hcoord x hx 0)
  calc ‖x‖ = √(∑ m : Fin 3, ‖x m‖ ^ 2) := EuclideanSpace.norm_eq x
    _ ≤ √((3 * R) ^ 2) := by
        apply Real.sqrt_le_sqrt
        simp only [Fin.sum_univ_three, Real.norm_eq_abs]
        have h0 := hcoord x hx 0
        have h1 := hcoord x hx 1
        have h2 := hcoord x hx 2
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), sq_abs (x 0),
          sq_abs (x 1), sq_abs (x 2)]
    _ = 3 * R := Real.sqrt_sq (by positivity)
lemma inner_lt_one_of_ne {a b : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    inner ℝ a b < 1 := by
  have h1 := real_inner_le_norm a b
  rw [ha, hb, mul_one] at h1
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  · exfalso; apply hab
    have : ‖a - b‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b, h, ha, hb]
      ring
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))
lemma facetsPresent_shift (hu : ∀ i ∈ S, ‖u i‖ = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {g : Finset ι → Space3} {h : ι → ℝ}
    (htight : ∀ τ ∈ T, ∀ k ∈ τ, inner ℝ (u k) (g τ) = h k)
    (hle : ∀ τ ∈ T, ∀ k ∈ S, inner ℝ (u k) (g τ) ≤ h k) {t : ℝ} (ht : 0 < t) :
    FacetsPresent S u (fun k => h k + t) := by
  intro i hi
  obtain ⟨τ, hτ, hiτ⟩ := hused i hi
  refine ⟨g τ + t • u i, ?_, fun k hk hki => ?_⟩
  · rw [inner_add_right, inner_smul_right, htight τ hτ i hiτ, real_inner_self_eq_norm_sq,
      hu i hi]; ring
  · have h1 := inner_lt_one_of_ne (hu k hk) (hu i hi) fun e => hki (hinj k hk i hi e)
    rw [inner_add_right, inner_smul_right]
    have := hle τ hτ k hk
    nlinarith
structure FanSupport (S : Finset ι) (u : ι → Space3) (T : Finset (Finset ι)) (W : ι → ι → ℝ)
    (g : Finset ι → Space3) (h : ι → ℝ) : Prop where
  tight : ∀ τ ∈ T, ∀ k ∈ τ, inner ℝ (u k) (g τ) = h k
  le : ∀ τ ∈ T, ∀ k ∈ S, inner ℝ (u k) (g τ) ≤ h k
  jump : ∀ τ ∈ T, ∀ τ' ∈ T, τ ≠ τ' → ∀ i ∈ τ, ∀ j ∈ τ, i ≠ j → i ∈ τ' → j ∈ τ' →
    ‖g τ - g τ'‖ = -W i j * √(1 - inner ℝ (u i) (u j) ^ 2)
lemma tendsto_of_bounds {f : ℝ → ℝ} {L C : ℝ} (hup : ∀ t, 0 < t → f t ≤ L + C * t)
    (hlow : ∀ δ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), L - δ ≤ f t) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε / (|C| + 1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hlow (ε / 2) (by positivity), h1, self_mem_nhdsWithin] with t ht1 ht2 ht3
  have ht3' : (0:ℝ) < t := ht3
  rw [Real.dist_eq, abs_lt]
  have hCt : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht3'.le
  have : |C| * t < ε := by
    rw [lt_div_iff₀ (by positivity)] at ht2
    nlinarith [abs_nonneg C]
  constructor
  · linarith
  · linarith [hup t ht3']
lemma IsSimplicialFan.edge_diam_tendsto (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    {W : ι → ι → ℝ} {g : Finset ι → Space3} {h : ι → ℝ} (hs : FanSupport S u T W g h)
    {i j : ι} (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j) (hc : inner ℝ (u i) (u j) ^ 2 < 1)
    (hE : FanEdge T i j) :
    Tendsto (fun t => Metric.diam (polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j)) (𝓝[>] (0 : ℝ))
      (𝓝 (-W i j * √(1 - inner ℝ (u i) (u j) ^ 2))) := by
  obtain ⟨_, τ, hτ, hiτ, hjτ⟩ := hE
  have hijτ : ({i, j} : Finset ι) ⊆ τ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : (τ \ {i, j}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hijτ, hfan.card τ hτ, Finset.card_pair hij]
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hcard]; norm_num)
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
  obtain ⟨haτ, hane⟩ := ha
  push_neg at hane
  obtain ⟨hai, haj⟩ := hane
  have haS := hfan.subset τ hτ haτ
  obtain ⟨n₀, hn₀, hni₀, hnj₀⟩ := exists_orth_pair (u i) (u j)
  rw [real_inner_comm] at hni₀ hnj₀
  have hna₀ : inner ℝ (u a) n₀ ≠ 0 := by
    intro h0
    obtain ⟨α, β, hab⟩ := eq_comb_of_inner_normal (hu i hiS) (hu j hjS) hc hn₀ hni₀ hnj₀ h0
    have := hfan.coeff_eq_zero hτ (fun m => ((if m = a then 1 else 0) - if m = i then α else 0) -
      if m = j then β else 0) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sum_single_smul u haτ, sum_single_smul u hiτ, sum_single_smul u hjτ, one_smul, hab]
        abel) a haτ
    simp [hai, haj] at this
  obtain ⟨n, hn0, hni, hnj, hna⟩ : ∃ n : Space3, n ≠ 0 ∧ inner ℝ (u i) n = 0 ∧
      inner ℝ (u j) n = 0 ∧ 0 < inner ℝ (u a) n := by
    rcases lt_or_gt_of_ne hna₀ with h0 | h0
    · exact ⟨-n₀, neg_ne_zero.2 hn₀, by rw [inner_neg_right, hni₀, neg_zero],
        by rw [inner_neg_right, hnj₀, neg_zero], by rw [inner_neg_right]; linarith⟩
    · exact ⟨n₀, hn₀, hni₀, hnj₀, h0⟩
  obtain ⟨τ', hτ', hiτ', hjτ', b, hbτ', hnb⟩ := hfan.exists_cone_other_side hτ hiτ hjτ hij hn0 hni hnj
  have hbS := hfan.subset τ' hτ' hbτ'
  have hττ' : τ ≠ τ' := by
    intro heq
    subst heq
    have hbi : b ≠ i := by rintro rfl; linarith
    have hbj : b ≠ j := by rintro rfl; linarith
    have hba : b ≠ a := by rintro rfl; linarith
    have h4 : ({i, j, a, b} : Finset ι) ⊆ τ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card h4
    rw [hfan.card τ hτ, Finset.card_insert_of_notMem (by simp [hij, hai.symm, hbi.symm]),
      Finset.card_insert_of_notMem (by simp [haj.symm, hbj.symm]),
      Finset.card_pair hba.symm] at this
    omega
  have hL := hs.jump τ hτ τ' hτ' hττ' i hiτ j hjτ hij hiτ' hjτ'
  rw [← hL]
  set L := ‖g τ - g τ'‖
  set C := ((1 - inner ℝ (u a) ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j))) / inner ℝ (u a) n -
    (1 - inner ℝ (u b) ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j))) / inner ℝ (u b) n) * ‖n‖
  have hdist : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, ∀ y ∈ polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j, dist x y ≤ L + |C| * t := by
    intro t ht x ⟨⟨hxK, hxi⟩, ⟨_, hxj⟩⟩ y ⟨⟨hyK, hyi⟩, ⟨_, hyj⟩⟩
    have hxa := hxK a haS
    have hxb := hxK b hbS
    have hya := hyK a haS
    have hyb := hyK b hbS
    simp only at hxi hxj hyi hyj hxa hxb hya hyb
    have := edge_dist_le (hu i hiS) (hu j hjS) hc hn0 hni hnj hna hnb
      (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ') (hs.tight τ hτ j hjτ)
      (hs.tight τ' hτ' j hjτ') (hs.tight τ hτ a haτ) (hs.le τ' hτ' a haS)
      (hs.tight τ' hτ' b hbτ') hxi hxj hxa hxb hyi hyj hya hyb
    have : t * C ≤ |C| * t := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self C) ht
    linarith
  have hup : ∀ t, 0 < t → Metric.diam (polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j) ≤ L + |C| * t := fun t ht =>
    Metric.diam_le_of_forall_dist_le (by positivity) (hdist t ht.le)
  refine tendsto_of_bounds hup fun δ hδ => ?_
  by_cases hLδ : L ≤ δ
  · exact Filter.Eventually.of_forall fun t =>
      le_trans (by linarith : L - δ ≤ 0) Metric.diam_nonneg
  push_neg at hLδ
  have hLpos : 0 < L := hδ.trans hLδ
  have hne : g τ ≠ g τ' := fun e => by simp [L, e] at hLpos
  have hcone : ∀ k ∈ S, k ≠ i → k ≠ j → ∀ α β : ℝ, u k = α • u i + β • u j →
      ¬ (0 ≤ α ∧ 0 ≤ β) := by
    intro k hk hki hkj α β hab ⟨hα, hβ⟩
    refine hfan.ray_not_mem_finCone (hused k hk) hτ hijτ (by simp [hki, hkj])
      ⟨fun x => if x = i then α else β, fun x _ => by dsimp only; split_ifs <;> assumption, ?_⟩
    rw [Finset.sum_pair hij]; simpa [hij.symm] using hab
  set l₁ := δ / (2 * L)
  have hl₁ : 0 < l₁ := by positivity
  have hl₁' : l₁ < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have ev1 := edge_point_eventually hu hiS hjS hc hcone hne (fun k hk => hs.le τ hτ k hk)
    (fun k hk => hs.le τ' hτ' k hk) (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ')
    (hs.tight τ hτ j hjτ) (hs.tight τ' hτ' j hjτ') hl₁ (by linarith)
  have ev2 := edge_point_eventually hu hiS hjS hc hcone hne (fun k hk => hs.le τ hτ k hk)
    (fun k hk => hs.le τ' hτ' k hk) (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ')
    (hs.tight τ hτ j hjτ) (hs.tight τ' hτ' j hjτ') (lam := 1 - l₁) (by linarith) (by linarith)
  filter_upwards [ev1, ev2, self_mem_nhdsWithin] with t h1 h2 (ht : 0 < t)
  have hbdd : Bornology.IsBounded (polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j) :=
    Metric.isBounded_iff.2 ⟨_, hdist t ht.le⟩
  have hd := Metric.dist_le_diam_of_mem hbdd h1 h2
  have hcalc : dist (g τ + l₁ • (g τ' - g τ) +
      t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j)))
      (g τ + (1 - l₁) • (g τ' - g τ) + t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j))) =
      (1 - 2 * l₁) * L := by
    rw [dist_eq_norm]
    have : g τ + l₁ • (g τ' - g τ) + t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j)) -
        (g τ + (1 - l₁) • (g τ' - g τ) + t • ((1 + inner ℝ (u i) (u j))⁻¹ • (u i + u j))) =
        (1 - 2 * l₁) • (g τ - g τ') := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have : (1 - 2 * l₁) * L = L - δ := by
    simp only [l₁]; field_simp
  linarith
lemma IsSimplicialFan.diam_div_tendsto (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) {W : ι → ι → ℝ}
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    {g : Finset ι → Space3} {h : ι → ℝ} (hs : FanSupport S u T W g h)
    {i j : ι} (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j) :
    Tendsto (fun t => Metric.diam (polyFacet S u (fun k => h k + t) i ∩
      polyFacet S u (fun k => h k + t) j) / √(1 - inner ℝ (u i) (u j) ^ 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (-W i j)) := by
  by_cases hc : inner ℝ (u i) (u j) ^ 2 < 1
  · have hs0 : 0 < √(1 - inner ℝ (u i) (u j) ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hlim : Tendsto (fun t => Metric.diam (polyFacet S u (fun k => h k + t) i ∩
        polyFacet S u (fun k => h k + t) j)) (𝓝[>] (0 : ℝ))
        (𝓝 (-W i j * √(1 - inner ℝ (u i) (u j) ^ 2))) := by
      by_cases hE : FanEdge T i j
      · exact hfan.edge_diam_tendsto hu hused hs hiS hjS hij hc hE
      · have hW : W i j = 0 := by
          by_contra h0; exact hE (hsupp i hiS j hjS hij h0)
        rw [hW, neg_zero, zero_mul]
        obtain ⟨C, hC⟩ := hfan.nonedge_dist_le hu hinj hused hs.tight hs.le hiS hjS hij hc hE
        refine tendsto_of_bounds (C := |C|) (fun t ht => ?_) fun δ hδ =>
          Filter.Eventually.of_forall fun t =>
            le_trans (by linarith : (0:ℝ) - δ ≤ 0) Metric.diam_nonneg
        rw [zero_add]
        exact Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy =>
          (hC t ht x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) ht.le)
    have := hlim.div_const (√(1 - inner ℝ (u i) (u j) ^ 2))
    rwa [mul_div_assoc, div_self hs0.ne', mul_one] at this
  · have hW : W i j = 0 := by
      by_contra h0
      obtain ⟨_, τ, hτ, hiτ, hjτ⟩ := hsupp i hiS j hjS hij h0
      exact hc (hfan.inner_sq_lt_one hu hτ hiτ hjτ hij)
    have : √(1 - inner ℝ (u i) (u j) ^ 2) = 0 := Real.sqrt_eq_zero'.2 (by push_neg at hc; linarith)
    simp only [this, div_zero, hW, neg_zero]
    exact tendsto_const_nhds
theorem IsSimplicialFan.matrix_approx_of_support (hfan : IsSimplicialFan S u T)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hinj : ∀ i ∈ S, ∀ j ∈ S, u i = u j → i = j)
    (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) {W : ι → ι → ℝ}
    (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → FanEdge T i j)
    (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • u j = 0)
    {g : Finset ι → Space3} {h : ι → ℝ} (hs : FanSupport S u T W g h) :
    ∀ ε > 0, ∃ h' : ι → ℝ, Bornology.IsBounded (polyK S u h') ∧ FacetsPresent S u h' ∧
      ∀ i ∈ S, ∀ j ∈ S, |polytopeHessian S u h' i j - W i j| < ε := by
  intro ε hε
  have hent : ∀ i ∈ S, ∀ j ∈ S, Tendsto (fun t => polytopeHessian S u (fun k => h k + t) i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (W i j)) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      have hdiag : W i i = ∑ k ∈ S.erase i, -W i k * inner ℝ (u i) (u k) := by
        have h1 := congrArg (fun v => inner ℝ (u i) v) (hker i hi)
        simp only [inner_sum, inner_smul_right, inner_zero_right] at h1
        rw [← Finset.add_sum_erase S _ hi, real_inner_self_eq_norm_sq, hu i hi] at h1
        have : ∑ k ∈ S.erase i, -W i k * inner ℝ (u i) (u k) =
            -∑ k ∈ S.erase i, W i k * inner ℝ (u i) (u k) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]; linarith
      rw [hdiag]
      simp only [polytopeHessian]
      refine tendsto_finsetSum _ fun k hk => ?_
      exact (hfan.diam_div_tendsto hu hinj hused hsupp hs hi (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk).symm).mul_const _
    · simp only [polytopeHessian, if_neg hij]
      have := (hfan.diam_div_tendsto hu hinj hused hsupp hs hi hj hij).neg
      rwa [neg_neg] at this
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ ∀ i ∈ S, ∀ j ∈ S,
      |polytopeHessian S u (fun k => h k + t) i j - W i j| < ε := by
    refine (eventually_mem_nhdsWithin).and ?_
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all_finset]
    intro j hj
    exact (Metric.tendsto_nhds.1 (hent i hi j hj) ε hε).mono fun t ht => by
      rwa [Real.dist_eq] at ht
  obtain ⟨t, ht, hall⟩ := hev.exists
  exact ⟨_, hfan.polyK_bounded _, facetsPresent_shift hu hinj hused hs.tight hs.le ht, hall⟩
end
end FanApprox
section FanConvexity
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι : Type*}
def cross3 (a b : Space3) : Space3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
def orientedCross (a b c : Space3) : Space3 :=
  if 0 < vol3 a b c then cross3 a b else cross3 b a
lemma cross3_apply_zero (a b : Space3) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross3]
lemma cross3_apply_one (a b : Space3) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross3]
lemma cross3_apply_two (a b : Space3) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross3]
lemma inner_eq_coords (a b : Space3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
lemma inner_cross3 (a b c : Space3) : inner ℝ (cross3 a b) c = vol3 a b c := by
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two, vol3]; ring
lemma inner_cross3_left (a b : Space3) : inner ℝ (cross3 a b) a = 0 := by
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
lemma inner_cross3_right (a b : Space3) : inner ℝ (cross3 a b) b = 0 := by
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
lemma norm_cross3_sq (a b : Space3) : ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (cross3 a b), ← real_inner_self_eq_norm_sq a,
    ← real_inner_self_eq_norm_sq b]
  simp only [inner_eq_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
lemma cross3_swap (a b : Space3) : cross3 b a = -cross3 a b := by
  ext i; fin_cases i <;> simp [cross3] <;> ring
lemma inner_orientedCross_nonneg (a b c : Space3) : 0 ≤ inner ℝ (orientedCross a b c) c := by
  unfold orientedCross
  split_ifs with h
  · rw [inner_cross3]; exact h.le
  · rw [cross3_swap, inner_neg_left, inner_cross3]; linarith
lemma norm_cross3 {a b : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖cross3 a b‖ = √(1 - inner ℝ a b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (cross3 a b)), norm_cross3_sq, ha, hb]; ring_nf
lemma norm_orientedCross {a b : Space3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (c : Space3) :
    ‖orientedCross a b c‖ = √(1 - inner ℝ a b ^ 2) := by
  unfold orientedCross
  split_ifs
  · exact norm_cross3 ha hb
  · rw [cross3_swap, norm_neg]; exact norm_cross3 ha hb
structure FanGradient (T : Finset (Finset ι)) (u : ι → Space3) (W : ι → ι → ℝ)
    (g : Finset ι → Space3) : Prop where
  cont : ∀ τ ∈ T, ∀ τ' ∈ T, ∀ k ∈ τ, k ∈ τ' → inner ℝ (u k) (g τ) = inner ℝ (u k) (g τ')
  jump : ∀ τ ∈ T, ∀ τ' ∈ T, τ ≠ τ' → ∀ i ∈ τ, ∀ j ∈ τ, i ≠ j → i ∈ τ' → j ∈ τ' →
    ∀ b ∈ τ', b ≠ i → b ≠ j → g τ' - g τ = (-W i j) • orientedCross (u i) (u j) (u b)
variable {S : Finset ι} {u : ι → Space3} {T : Finset (Finset ι)} {W : ι → ι → ℝ}
  {g : Finset ι → Space3}
def fanFun (T : Finset (Finset ι)) (u : ι → Space3) (g : Finset ι → Space3) (x : Space3) : ℝ :=
  if h : ∃ ρ ∈ T, x ∈ finCone u ρ then inner ℝ (g h.choose) x else 0
lemma FanGradient.fanFun_eq (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    {ρ : Finset ι} (hρ : ρ ∈ T) {x : Space3} (hx : x ∈ finCone u ρ) :
    fanFun T u g x = inner ℝ (g ρ) x := by
  have hex : ∃ ρ ∈ T, x ∈ finCone u ρ := ⟨ρ, hρ, hx⟩
  unfold fanFun
  rw [dif_pos hex]
  obtain ⟨hσ, hxσ⟩ := hex.choose_spec
  set σ := hex.choose
  have hI : x ∈ finCone u (σ ∩ ρ) := by rw [← hfan.inter σ hσ ρ hρ]; exact ⟨hxσ, hx⟩
  obtain ⟨c, -, hc⟩ := hI
  rw [hc, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_inter] at hk
  rw [inner_smul_right, inner_smul_right, real_inner_comm, hg.cont σ hσ ρ hρ k hk.1 hk.2,
    real_inner_comm]
def FanGeneric (S : Finset ι) (u : ι → Space3) (x : Space3) : Prop :=
  x ≠ 0 ∧ ∀ m ∈ S, ∀ s : ℝ, x ≠ s • u m
lemma IsSimplicialFan.edge_of_generic (hfan : IsSimplicialFan S u T) {ρ ρ' : Finset ι}
    (hρ : ρ ∈ T) (hρ' : ρ' ∈ T) {x : Space3} (hx : FanGeneric S u x) (hxρ : x ∈ finCone u ρ)
    (hxρ' : x ∈ finCone u ρ') : ∃ i ∈ ρ ∩ ρ', ∃ j ∈ ρ ∩ ρ', i ≠ j := by
  have hI : x ∈ finCone u (ρ ∩ ρ') := by rw [← hfan.inter ρ hρ ρ' hρ']; exact ⟨hxρ, hxρ'⟩
  obtain ⟨c, -, hc⟩ := hI
  by_contra hcon
  push_neg at hcon
  rcases (ρ ∩ ρ').eq_empty_or_nonempty with h0 | ⟨m, hm⟩
  · rw [h0, Finset.sum_empty] at hc; exact hx.1 hc
  · have h1 : ρ ∩ ρ' = {m} := Finset.eq_singleton_iff_unique_mem.2 ⟨hm, fun a ha => hcon a ha m hm⟩
    rw [h1, Finset.sum_singleton] at hc
    exact hx.2 m (hfan.subset ρ hρ (Finset.mem_inter.1 hm).1) (c m) hc
lemma FanGradient.inner_le_of_edge (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) {ρ ρ' : Finset ι} (hρ : ρ ∈ T) (hρ' : ρ' ∈ T)
    {i j : ι} (hi : i ∈ ρ ∩ ρ') (hj : j ∈ ρ ∩ ρ') (hij : i ≠ j) {y : Space3}
    (hy : y ∈ finCone u ρ) : inner ℝ (g ρ') y ≤ inner ℝ (g ρ) y := by
  by_cases hrr : ρ' = ρ
  · rw [hrr]
  rw [Finset.mem_inter] at hi hj
  obtain ⟨c, hc0, hc⟩ := hy
  rw [← sub_nonneg, ← inner_sub_left, hc, inner_sum]
  refine Finset.sum_nonneg fun m hm => ?_
  rw [inner_smul_right]
  refine mul_nonneg (hc0 m hm) ?_
  by_cases hmi : m = i
  · subst hmi
    rw [inner_sub_left, real_inner_comm, hg.cont ρ hρ ρ' hρ' m hi.1 hi.2, real_inner_comm,
      sub_self]
  by_cases hmj : m = j
  · subst hmj
    rw [inner_sub_left, real_inner_comm, hg.cont ρ hρ ρ' hρ' m hj.1 hj.2, real_inner_comm,
      sub_self]
  rw [hg.jump ρ' hρ' ρ hρ hrr i hi.2 j hj.2 hij hi.1 hj.1 m hm hmi hmj, inner_smul_left]
  have hW := hneg i (hfan.subset ρ hρ hi.1) j (hfan.subset ρ hρ hj.1) hij
  have := inner_orientedCross_nonneg (u i) (u j) (u m)
  simp only [RCLike.conj_to_real]
  nlinarith
lemma FanGradient.local_max (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) {x : Space3} (hx : FanGeneric S u x) :
    ∃ r > 0, ∃ F ⊆ T, ∀ y : Space3, dist y x < r →
      (∀ ρ ∈ F, inner ℝ (g ρ) y ≤ fanFun T u g y) ∧ ∃ ρ ∈ F, fanFun T u g y = inner ℝ (g ρ) y := by
  set F := T.filter (fun ρ => x ∈ finCone u ρ)
  have hU : IsOpen (⋂ ρ ∈ T.filter (fun ρ => x ∉ finCone u ρ), (finCone u ρ)ᶜ) :=
    isOpen_biInter_finset fun ρ _ => (isClosed_finCone u ρ).isOpen_compl
  have hxU : x ∈ ⋂ ρ ∈ T.filter (fun ρ => x ∉ finCone u ρ), (finCone u ρ)ᶜ := by
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    intro ρ hρ
    exact (Finset.mem_filter.1 hρ).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  refine ⟨r, hr, F, Finset.filter_subset _ _, fun y hy => ?_⟩
  obtain ⟨ρ, hρ, hyρ⟩ := hfan.complete y
  have hρF : ρ ∈ F := by
    rw [Finset.mem_filter]
    refine ⟨hρ, by_contra fun hxρ => ?_⟩
    have := hball (Metric.mem_ball.2 hy)
    simp only [Set.mem_iInter, Set.mem_compl_iff] at this
    exact this ρ (Finset.mem_filter.2 ⟨hρ, hxρ⟩) hyρ
  have hH := hg.fanFun_eq hfan hρ hyρ
  refine ⟨fun ρ' hρ' => ?_, ρ, hρF, hH⟩
  rw [hH]
  obtain ⟨hρ'T, hxρ'⟩ := Finset.mem_filter.1 hρ'
  obtain ⟨i, hi, j, hj, hij⟩ :=
    hfan.edge_of_generic hρ hρ'T hx (Finset.mem_filter.1 hρF).2 hxρ'
  exact hg.inner_le_of_edge hfan hneg hρ hρ'T hi hj hij hyρ
lemma FanGradient.locally_convex (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) {x : Space3} (hx : FanGeneric S u x) :
    ∃ r > 0, ConvexOn ℝ (Metric.ball x r) (fanFun T u g) := by
  obtain ⟨r, hr, F, -, hF⟩ := hg.local_max hfan hneg hx
  refine ⟨r, hr, convex_ball x r, fun y hy z hz a b ha hb hab => ?_⟩
  have hyz : a • y + b • z ∈ Metric.ball x r := convex_ball x r hy hz ha hb hab
  obtain ⟨ρ, hρ, hval⟩ := (hF _ (Metric.mem_ball.1 hyz)).2
  rw [hval, inner_add_right, inner_smul_right, inner_smul_right]
  have h1 := (hF y (Metric.mem_ball.1 hy)).1 ρ hρ
  have h2 := (hF z (Metric.mem_ball.1 hz)).1 ρ hρ
  simp only [smul_eq_mul]
  nlinarith
lemma nonneg_of_locally_convex {φ : ℝ → ℝ}
    (hloc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > 0, ConvexOn ℝ (Set.Ioo (t - ε) (t + ε)) φ)
    {δ : ℝ} (hδ : 0 < δ) (hzero : ∀ t ∈ Set.Ioo (0 : ℝ) δ, φ t = 0) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ t := by
  have hcont : ContinuousOn φ (Set.Ioo 0 1) := by
    intro t ht
    obtain ⟨ε, hε, hc⟩ := hloc t ht
    have h1 := hc.continuousOn_interior
    rw [interior_Ioo] at h1
    exact ((h1 t ⟨by linarith, by linarith⟩).continuousAt
      (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  intro t1 ht1
  by_contra hneg
  push_neg at hneg
  obtain ⟨ht10, ht11⟩ := ht1
  set m := min δ t1 with hm
  have hm0 : 0 < m := lt_min hδ ht10
  have hmδ : m ≤ δ := min_le_left _ _
  have hmt : m ≤ t1 := min_le_right _ _
  set a := m / 3 with ha
  set b := 2 * m / 3 with hb
  have hat : a < t1 := by linarith
  set ψ : ℝ → ℝ := fun t => φ t - φ t1 * (t - a) / (t1 - a) with hψ
  have hsub : Set.Icc a t1 ⊆ Set.Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hψc : ContinuousOn ψ (Set.Icc a t1) := by
    refine ((hcont.mono hsub).sub ?_)
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div continuousOn_const
      fun _ _ => (sub_pos.2 hat).ne'
  have hψa : ψ a = 0 := by
    simp only [hψ, sub_self, mul_zero, zero_div, sub_zero]
    exact hzero a ⟨by positivity, by linarith⟩
  have hψt : ψ t1 = 0 := by
    simp only [hψ]
    rw [mul_div_assoc, div_self (by linarith), mul_one, sub_self]
  have hψb : 0 < ψ b := by
    simp only [hψ]
    rw [hzero b ⟨by positivity, by linarith⟩, zero_sub, neg_pos]
    apply div_neg_of_neg_of_pos _ (by linarith)
    exact mul_neg_of_neg_of_pos hneg (by linarith)
  obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hat.le) hψc
  set M := ψ c
  have hbI : b ∈ Set.Icc a t1 := ⟨by linarith, by linarith⟩
  have hMpos : 0 < M := lt_of_lt_of_le hψb (hcmax hbI)
  set A := Set.Icc a t1 ∩ ψ ⁻¹' {M} with hA
  have hAc : IsClosed A := hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hAne : A.Nonempty := ⟨c, hc, rfl⟩
  have hAbdd : BddBelow A := ⟨a, fun t ht => ht.1.1⟩
  set m0 := sInf A
  have hm0A : m0 ∈ A := hAc.csInf_mem hAne hAbdd
  have hm0M : ψ m0 = M := hm0A.2
  have hm0a : a < m0 := by
    rcases eq_or_lt_of_le hm0A.1.1 with h | h
    · rw [← h, hψa] at hm0M; linarith
    · exact h
  have hm0t : m0 < t1 := by
    rcases eq_or_lt_of_le hm0A.1.2 with h | h
    · rw [h, hψt] at hm0M; linarith
    · exact h
  obtain ⟨ε, hε, hconv⟩ := hloc m0 (hsub hm0A.1)
  set η := min ε (min (m0 - a) (t1 - m0)) / 2 with hη
  have hη0 : 0 < η := by
    have : 0 < min ε (min (m0 - a) (t1 - m0)) := lt_min hε (lt_min (by linarith) (by linarith))
    linarith
  have hηε : η < ε := by
    have := min_le_left ε (min (m0 - a) (t1 - m0)); linarith
  have hηa : η < m0 - a := by
    have := min_le_right ε (min (m0 - a) (t1 - m0))
    have := min_le_left (m0 - a) (t1 - m0); linarith
  have hηt : η < t1 - m0 := by
    have := min_le_right ε (min (m0 - a) (t1 - m0))
    have := min_le_right (m0 - a) (t1 - m0); linarith
  have hconvin := hconv.2 (show m0 - η ∈ Set.Ioo (m0 - ε) (m0 + ε) from
    ⟨by linarith, by linarith⟩) (show m0 + η ∈ Set.Ioo (m0 - ε) (m0 + ε) from
    ⟨by linarith, by linarith⟩) (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at hconvin
  have hmid : 1 / 2 * (m0 - η) + 1 / 2 * (m0 + η) = m0 := by ring
  rw [hmid] at hconvin
  have hl : ψ (m0 - η) ≤ M := hcmax ⟨by linarith, by linarith⟩
  have hr : ψ (m0 + η) ≤ M := hcmax ⟨by linarith, by linarith⟩
  have hlin : ψ m0 ≤ 1 / 2 * ψ (m0 - η) + 1 / 2 * ψ (m0 + η) := by
    simp only [hψ]
    have : φ t1 * (m0 - a) / (t1 - a) = 1 / 2 * (φ t1 * (m0 - η - a) / (t1 - a)) +
        1 / 2 * (φ t1 * (m0 + η - a) / (t1 - a)) := by
      field_simp; ring
    linarith
  have heq : ψ (m0 - η) = M := by linarith
  have hmem : m0 - η ∈ A := ⟨⟨by linarith, by linarith⟩, heq⟩
  have := csInf_le hAbdd hmem
  linarith
lemma exists_normal_two (a b : Space3) :
    ∃ n : Space3, n ≠ 0 ∧ inner ℝ a n = 0 ∧ inner ℝ b n = 0 := by
  set K : Submodule ℝ Space3 := Submodule.span ℝ {a, b}
  have h1 : Module.finrank ℝ K ≤ 2 := by
    have := finrank_span_le_card (R := ℝ) ({a, b} : Set Space3)
    have h2 : ({a, b} : Set Space3).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]; exact Finset.card_le_two
    exact this.trans h2
  have h3 := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace, Fintype.card_fin] at h3
  have hne : Kᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h3; omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨n, hn0, ?_, ?_⟩
  · exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn
  · exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn
open Polynomial in
lemma exists_generic_start (hfan : IsSimplicialFan S u T) {τ : Finset ι} (hτ : τ ∈ T)
    {k : ι} (hk : k ∈ S) :
    ∃ x₀ ∈ finCone u τ, (∀ ρ ∈ T, x₀ ∈ finCone u ρ → ρ = τ) ∧
      ∀ t : ℝ, t < 1 → FanGeneric S u (x₀ + t • (u k - x₀)) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hfan.card _ hτ)
  have hind := hfan.indep_three hab hac hbc hτ
  choose n hn0 hnk hnm using fun m : ι => exists_normal_two (u k) (u m)
  set P : ι → ℝ[X] := fun m => C (inner ℝ (n m) (u a)) + C (inner ℝ (n m) (u b)) * X +
    C (inner ℝ (n m) (u c)) * X ^ 2 with hP
  have hPeval : ∀ m s, (P m).eval s = inner ℝ (n m) (u a) + inner ℝ (n m) (u b) * s +
      inner ℝ (n m) (u c) * s ^ 2 := by
    intro m s; simp [hP]
  have hPne : ∀ m, P m ≠ 0 := by
    intro m h
    have h0 := congrArg (fun p => p.coeff 0) h
    have h1 := congrArg (fun p => p.coeff 1) h
    have h2 := congrArg (fun p => p.coeff 2) h
    simp [hP, Polynomial.coeff_X, Polynomial.coeff_C] at h0 h1 h2
    apply hn0 m
    exact eq_zero_of_inner_three hind (by rw [real_inner_comm]; exact h0)
      (by rw [real_inner_comm]; exact h1) (by rw [real_inner_comm]; exact h2)
  have hfin : (⋃ m ∈ S, {s : ℝ | (P m).IsRoot s}).Finite :=
    Set.Finite.biUnion S.finite_toSet fun m _ => Polynomial.finite_setOf_isRoot (hPne m)
  obtain ⟨s, hs0, hsP⟩ := ((Set.Ioi_infinite (0 : ℝ)).diff hfin).nonempty
  simp only [Set.mem_Ioi] at hs0
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Polynomial.IsRoot.def, not_exists] at hsP
  have hPs : ∀ m ∈ S, inner ℝ (n m) (u a) + inner ℝ (n m) (u b) * s +
      inner ℝ (n m) (u c) * s ^ 2 ≠ 0 := fun m hm => by rw [← hPeval]; exact hsP m hm
  have ha : a ∈ ({a, b, c} : Finset ι) := by simp
  have hb : b ∈ ({a, b, c} : Finset ι) := by simp
  have hc : c ∈ ({a, b, c} : Finset ι) := by simp
  set w : ι → ℝ := fun m => ((if m = a then 1 else 0) + (if m = b then s else 0)) +
    if m = c then s ^ 2 else 0 with hw
  set x₀ : Space3 := u a + s • u b + s ^ 2 • u c with hx₀
  have hsum : ∑ m ∈ ({a, b, c} : Finset ι), w m • u m = x₀ := by
    simp only [hw, add_smul, Finset.sum_add_distrib]
    rw [sum_single_smul u ha, sum_single_smul u hb, sum_single_smul u hc, one_smul]
  refine ⟨x₀, ⟨w, fun m _ => by simp only [hw]; split_ifs <;> positivity, hsum.symm⟩, ?_, ?_⟩
  · intro ρ hρ hxρ
    have hI : x₀ ∈ finCone u ({a, b, c} ∩ ρ) := by
      rw [← hfan.inter _ hτ ρ hρ]
      exact ⟨⟨w, fun m _ => by simp only [hw]; split_ifs <;> positivity, hsum.symm⟩, hxρ⟩
    obtain ⟨d, -, hd⟩ := hI
    have hsub : ({a, b, c} : Finset ι) ∩ ρ ⊆ {a, b, c} := Finset.inter_subset_left
    have key := hfan.coeff_eq_zero hτ (fun m => (if m ∈ ({a, b, c} : Finset ι) ∩ ρ then d m else 0) - w m)
      (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [sum_extend_smul u hsub, ← hd, hsum, sub_self])
    have hsubρ : ({a, b, c} : Finset ι) ⊆ ρ := by
      intro m hm
      by_contra hmρ
      have := key m hm
      have hm' : m ∉ ({a, b, c} : Finset ι) ∩ ρ := fun h => hmρ (Finset.mem_inter.1 h).2
      simp only [hm', if_false, zero_sub, neg_eq_zero, hw] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · simp [hab, hac] at this
      · simp [hab.symm, hbc] at this; exact hs0.ne' this
      · simp [hac.symm, hbc.symm] at this; exact hs0.ne' this
    exact (Finset.eq_of_subset_of_card_le hsubρ (by rw [hfan.card _ hτ, hfan.card _ hρ])).symm
  · intro t ht
    have hval : ∀ m ∈ S, inner ℝ (n m) (x₀ + t • (u k - x₀)) ≠ 0 := by
      intro m hm
      have e : inner ℝ (n m) (x₀ + t • (u k - x₀)) = (1 - t) * (inner ℝ (n m) (u a) +
          inner ℝ (n m) (u b) * s + inner ℝ (n m) (u c) * s ^ 2) := by
        have hk' : inner ℝ (n m) (u k) = 0 := by rw [real_inner_comm]; exact hnk m
        simp only [hx₀, inner_add_right, inner_smul_right, inner_sub_right, hk']
        ring
      rw [e]
      exact mul_ne_zero (by linarith) (hPs m hm)
    refine ⟨fun h0 => hval k hk (by rw [h0, inner_zero_right]), fun m hm r hr => hval m hm ?_⟩
    rw [hr, inner_smul_right, real_inner_comm, hnm m, mul_zero]
lemma IsSimplicialFan.exists_ball_cones (hfan : IsSimplicialFan S u T) (x : Space3) :
    ∃ r > 0, ∀ y : Space3, dist y x < r →
      ∃ ρ ∈ T, x ∈ finCone u ρ ∧ y ∈ finCone u ρ := by
  have hU : IsOpen (⋂ ρ ∈ T.filter (fun ρ => x ∉ finCone u ρ), (finCone u ρ)ᶜ) :=
    isOpen_biInter_finset fun ρ _ => (isClosed_finCone u ρ).isOpen_compl
  have hxU : x ∈ ⋂ ρ ∈ T.filter (fun ρ => x ∉ finCone u ρ), (finCone u ρ)ᶜ := by
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    intro ρ hρ
    exact (Finset.mem_filter.1 hρ).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  refine ⟨r, hr, fun y hy => ?_⟩
  obtain ⟨ρ, hρ, hyρ⟩ := hfan.complete y
  refine ⟨ρ, hρ, by_contra fun hxρ => ?_, hyρ⟩
  have := hball (Metric.mem_ball.2 hy)
  simp only [Set.mem_iInter, Set.mem_compl_iff] at this
  exact this ρ (Finset.mem_filter.2 ⟨hρ, hxρ⟩) hyρ
lemma ray_mem_finCone {τ : Finset ι} {k : ι} (hk : k ∈ τ) : u k ∈ finCone u τ :=
  ⟨fun m => if m = k then 1 else 0, fun m _ => by dsimp only; split_ifs <;> norm_num,
    (sum_indicator_smul u hk).symm⟩
lemma FanGradient.near_ray (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    {k : ι} (hk : ∃ σ ∈ T, k ∈ σ) :
    ∃ r > 0, ∀ y : Space3, dist y (u k) < r → ∃ ρ ∈ T, k ∈ ρ ∧ fanFun T u g y = inner ℝ (g ρ) y := by
  obtain ⟨r, hr, hball⟩ := hfan.exists_ball_cones (u k)
  refine ⟨r, hr, fun y hy => ?_⟩
  obtain ⟨ρ, hρ, hkρ, hyρ⟩ := hball y hy
  refine ⟨ρ, hρ, by_contra fun h => hfan.ray_not_mem_finCone hk hρ subset_rfl h hkρ,
    hg.fanFun_eq hfan hρ hyρ⟩
theorem FanGradient.inner_le (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) {τ : Finset ι} (hτ : τ ∈ T) {k : ι} (hk : k ∈ S)
    (hkσ : ∃ σ ∈ T, k ∈ σ) :
    inner ℝ (g τ) (u k) ≤ fanFun T u g (u k) := by
  obtain ⟨x₀, hx₀τ, hx₀uniq, hgen⟩ := exists_generic_start hfan hτ hk
  set v : Space3 := u k - x₀ with hv
  set x : ℝ → Space3 := fun t => x₀ + t • v with hx
  set φ : ℝ → ℝ := fun t => fanFun T u g (x t) - inner ℝ (g τ) (x t) with hφ
  have hdist : ∀ t t' : ℝ, dist (x t') (x t) = |t' - t| * ‖v‖ := by
    intro t t'
    rw [dist_eq_norm]
    have : x t' - x t = (t' - t) • v := by simp only [hx, sub_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs]
  have hxaff : ∀ t1 t2 a b : ℝ, a + b = 1 → x (a * t1 + b * t2) = a • x t1 + b • x t2 := by
    intro t1 t2 a b hab
    simp only [hx, smul_add, smul_smul, add_smul]
    rw [← add_assoc, add_add_add_comm, ← add_smul, hab, one_smul]
    abel
  have hloc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > 0, ConvexOn ℝ (Set.Ioo (t - ε) (t + ε)) φ := by
    intro t ht
    obtain ⟨r, hr, hconv⟩ := hg.locally_convex hfan hneg (hgen t ht.2)
    refine ⟨r / (‖v‖ + 1), by positivity, convex_Ioo _ _, fun t1 ht1 t2 ht2 a b ha hb hab => ?_⟩
    have hball : ∀ t' ∈ Set.Ioo (t - r / (‖v‖ + 1)) (t + r / (‖v‖ + 1)), x t' ∈ Metric.ball (x t) r := by
      intro t' ht'
      rw [Metric.mem_ball, hdist]
      have h1 : |t' - t| < r / (‖v‖ + 1) := abs_sub_lt_iff.2 ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      have h2 : |t' - t| * ‖v‖ ≤ |t' - t| * (‖v‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h3 : |t' - t| * (‖v‖ + 1) < r := by
        rwa [lt_div_iff₀ (by positivity)] at h1
      linarith
    have hc := hconv.2 (hball t1 ht1) (hball t2 ht2) ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    simp only [hφ]
    rw [hxaff t1 t2 a b hab]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith
  have hzero : ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, φ t = 0 := by
    obtain ⟨r, hr, hball⟩ := hfan.exists_ball_cones x₀
    refine ⟨r / (‖v‖ + 1), by positivity, fun t ht => ?_⟩
    have hd : dist (x t) (x 0) < r := by
      rw [hdist, sub_zero, abs_of_pos ht.1]
      have h3 : t * (‖v‖ + 1) < r := by rw [← lt_div_iff₀ (by positivity)]; exact ht.2
      nlinarith [norm_nonneg v]
    have hx0 : x 0 = x₀ := by simp [hx]
    rw [hx0] at hd
    obtain ⟨ρ, hρ, hx₀ρ, hxρ⟩ := hball (x t) hd
    rw [hx₀uniq ρ hρ hx₀ρ] at hxρ
    simp only [hφ]
    rw [hg.fanFun_eq hfan hτ hxρ, sub_self]
  obtain ⟨δ, hδ, hz⟩ := hzero
  have hnn := nonneg_of_locally_convex hloc hδ hz
  obtain ⟨r, hr, hray⟩ := hg.near_ray hfan hkσ
  by_contra hcon
  push_neg at hcon
  set D := fanFun T u g (u k) - inner ℝ (g τ) (u k) with hD
  have hDneg : D < 0 := by linarith
  set C := ∑ ρ ∈ T, |inner ℝ (g ρ - g τ) v| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun ρ _ => abs_nonneg _
  set η := min (1 / 2) (min (r / (‖v‖ + 1)) (-D / (C + 1))) / 2 with hη
  have hm0 : 0 < min (1 / 2 : ℝ) (min (r / (‖v‖ + 1)) (-D / (C + 1))) :=
    lt_min (by norm_num) (lt_min (by positivity) (div_pos (by linarith) (by linarith)))
  have hη0 : 0 < η := by linarith
  have hη1 : η < 1 / 2 := by
    have := min_le_left (1 / 2 : ℝ) (min (r / (‖v‖ + 1)) (-D / (C + 1))); linarith
  have hηr : η < r / (‖v‖ + 1) := by
    have := min_le_right (1 / 2 : ℝ) (min (r / (‖v‖ + 1)) (-D / (C + 1)))
    have := min_le_left (r / (‖v‖ + 1)) (-D / (C + 1)); linarith
  have hηD : η < -D / (C + 1) := by
    have := min_le_right (1 / 2 : ℝ) (min (r / (‖v‖ + 1)) (-D / (C + 1)))
    have := min_le_right (r / (‖v‖ + 1)) (-D / (C + 1)); linarith
  have hxt : x (1 - η) = u k - η • v := by
    simp only [hx, hv, sub_smul, one_smul]; abel
  have hd : dist (x (1 - η)) (u k) < r := by
    rw [hxt, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hη0]
    have h3 : η * (‖v‖ + 1) < r := by rw [← lt_div_iff₀ (by positivity)]; exact hηr
    nlinarith [norm_nonneg v]
  obtain ⟨ρ, hρ, hkρ, hval⟩ := hray _ hd
  have hφt := hnn (1 - η) ⟨by linarith, by linarith⟩
  have hHk : fanFun T u g (u k) = inner ℝ (g ρ) (u k) := hg.fanFun_eq hfan hρ (ray_mem_finCone hkρ)
  have hexp : φ (1 - η) = D - η * inner ℝ (g ρ - g τ) v := by
    simp only [hφ, hD]
    rw [hval, hHk, hxt, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_sub_left]
    ring
  have hle : |inner ℝ (g ρ - g τ) v| ≤ C :=
    Finset.single_le_sum (f := fun ρ => |inner ℝ (g ρ - g τ) v|) (fun _ _ => abs_nonneg _) hρ
  have h1 : η * (C + 1) < -D := by rw [← lt_div_iff₀ (by linarith)]; exact hηD
  have h2 : -(η * inner ℝ (g ρ - g τ) v) ≤ η * C := by
    have := neg_abs_le (inner ℝ (g ρ - g τ) v)
    nlinarith
  rw [hexp] at hφt
  nlinarith
theorem FanGradient.fanSupport (hfan : IsSimplicialFan S u T) (hg : FanGradient T u W g)
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ)
    (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0) :
    ∃ h : ι → ℝ, FanSupport S u T W g h := by
  refine ⟨fun k => if hk : ∃ σ ∈ T, k ∈ σ then inner ℝ (u k) (g hk.choose) else 0, ?_, ?_, ?_⟩
  · intro τ hτ k hk
    have hex : ∃ σ ∈ T, k ∈ σ := ⟨τ, hτ, hk⟩
    simp only [dif_pos hex]
    exact hg.cont τ hτ _ hex.choose_spec.1 k hk hex.choose_spec.2
  · intro τ hτ k hk
    have hex : ∃ σ ∈ T, k ∈ σ := hused k hk
    simp only [dif_pos hex]
    have h1 := hg.inner_le hfan hneg hτ hk hex
    rw [hg.fanFun_eq hfan hex.choose_spec.1 (ray_mem_finCone hex.choose_spec.2)] at h1
    rw [real_inner_comm (u k), real_inner_comm (u k)] at h1
    exact h1
  · intro τ hτ τ' hτ' hne i hi j hj hij hi' hj'
    have hcard : ((τ'.erase i).erase j).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, hj'⟩),
        Finset.card_erase_of_mem hi', hfan.card τ' hτ']
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
    have hbmem : b ∈ (τ'.erase i).erase j := by rw [hb]; exact Finset.mem_singleton_self b
    simp only [Finset.mem_erase] at hbmem
    obtain ⟨hbj, hbi, hbτ'⟩ := hbmem
    have hiS := hfan.subset τ hτ hi
    have hjS := hfan.subset τ hτ hj
    rw [norm_sub_rev, hg.jump τ hτ τ' hτ' hne i hi j hj hij hi' hj' b hbτ' hbi hbj, norm_smul,
      norm_orientedCross (hu i hiS) (hu j hjS), Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hneg i hiS j hjS hij])]
end
end FanConvexity
section FanCrossing
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
lemma vol3_comb_left (p q : ℝ) (x y b c : Space3) :
    vol3 (p • x + q • y) b c = p * vol3 x b c + q * vol3 y b c := by
  simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
lemma vol3_comb_mid (p q : ℝ) (a x y c : Space3) :
    vol3 a (p • x + q • y) c = p * vol3 a x c + q * vol3 a y c := by
  simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
lemma vol3_comb_right (p q : ℝ) (a b x y : Space3) :
    vol3 a b (p • x + q • y) = p * vol3 a b x + q * vol3 a b y := by
  simp only [vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
lemma cramer3 (a b c z : Space3) :
    vol3 a b c • z = vol3 z b c • a + vol3 a z c • b + vol3 a b z • c := by
  ext k; fin_cases k <;> simp [vol3] <;> ring
lemma vol3_eq_inner_cross (a b z : Space3) : vol3 a b z = inner ℝ (cross3 a b) z :=
  (inner_cross3 a b z).symm
lemma vol3_cross_self (a b : Space3) : vol3 a b (cross3 a b) = ‖cross3 a b‖ ^ 2 := by
  rw [vol3_eq_inner_cross, real_inner_self_eq_norm_sq]
lemma vol3_two_form_ab (a b c x y : Space3) :
    vol3 x b c * vol3 a y c - vol3 y b c * vol3 a x c = vol3 a b c * vol3 x y c := by
  unfold vol3; ring
lemma vol3_two_form_bc (a b c x y : Space3) :
    vol3 a x c * vol3 a b y - vol3 a y c * vol3 a b x = vol3 a b c * vol3 x y a := by
  unfold vol3; ring
lemma vol3_two_form_ca (a b c x y : Space3) :
    vol3 a b x * vol3 y b c - vol3 a b y * vol3 x b c = vol3 a b c * vol3 x y b := by
  unfold vol3; ring
lemma vol3_wedge_first (a b c z : Space3) :
    vol3 a b c * vol3 z b (cross3 a b) =
      vol3 z b c * vol3 a b (cross3 a b) + vol3 a b z * vol3 c b (cross3 a b) := by
  simp only [vol3, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
lemma vol3_wedge_second (a b c z : Space3) :
    vol3 a b c * vol3 a z (cross3 a b) =
      vol3 a z c * vol3 a b (cross3 a b) + vol3 a b z * vol3 a c (cross3 a b) := by
  simp only [vol3, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
def stepCross (C0 C1 A0 A1 B0 B1 : ℝ) : ℝ :=
  if C0 < 0 ∧ 0 < C1 ∧ 0 < C1 * A0 - C0 * A1 ∧ 0 < C1 * B0 - C0 * B1 then 1
  else if C1 < 0 ∧ 0 < C0 ∧ 0 < C0 * A1 - C1 * A0 ∧ 0 < C0 * B1 - C1 * B0 then -1 else 0
set_option maxHeartbeats 4000000 in
theorem step_indicator_eq {A0 A1 B0 B1 C0 C1 : ℝ} (hA0 : A0 ≠ 0) (hA1 : A1 ≠ 0) (hB0 : B0 ≠ 0)
    (hB1 : B1 ≠ 0) (hC0 : C0 ≠ 0) (hC1 : C1 ≠ 0) (h1 : A0 * B1 - A1 * B0 ≠ 0)
    (h2 : B0 * C1 - B1 * C0 ≠ 0) (h3 : C0 * A1 - C1 * A0 ≠ 0) :
    ((if 0 < A1 ∧ 0 < B1 ∧ 0 < C1 then 1 else 0) -
        (if 0 < A0 ∧ 0 < B0 ∧ 0 < C0 then 1 else 0) : ℝ) =
      stepCross A0 A1 B0 B1 C0 C1 + stepCross B0 B1 C0 C1 A0 A1 +
        stepCross C0 C1 A0 A1 B0 B1 := by
  have e1 : A1 * (B0 * C1 - B1 * C0) + B1 * (C0 * A1 - C1 * A0) +
      C1 * (A0 * B1 - A1 * B0) = 0 := by ring
  have e0 : A0 * (B0 * C1 - B1 * C0) + B0 * (C0 * A1 - C1 * A0) +
      C0 * (A0 * B1 - A1 * B0) = 0 := by ring
  unfold stepCross
  have r1 : A1 * B0 - A0 * B1 = -(A0 * B1 - A1 * B0) := by ring
  have r2 : A1 * C0 - A0 * C1 = (C0 * A1 - C1 * A0) := by ring
  have r3 : B1 * C0 - B0 * C1 = -(B0 * C1 - B1 * C0) := by ring
  have r4 : B1 * A0 - B0 * A1 = (A0 * B1 - A1 * B0) := by ring
  have r5 : C1 * A0 - C0 * A1 = -(C0 * A1 - C1 * A0) := by ring
  have r6 : C1 * B0 - C0 * B1 = (B0 * C1 - B1 * C0) := by ring
  have s1 : A0 * C1 - A1 * C0 = -(C0 * A1 - C1 * A0) := by ring
  have s3 : B0 * A1 - B1 * A0 = -(A0 * B1 - A1 * B0) := by ring
  have s5 : C0 * B1 - C1 * B0 = -(B0 * C1 - B1 * C0) := by ring
  rw [r1, r2, r3, r4, r5, r6, s1, s3, s5]
  generalize A0 * B1 - A1 * B0 = p at *
  generalize B0 * C1 - B1 * C0 = q at *
  generalize C0 * A1 - C1 * A0 = r at *
  rcases hA0.lt_or_gt with a0 | a0 <;> rcases hA1.lt_or_gt with a1 | a1 <;>
  rcases hB0.lt_or_gt with b0 | b0 <;> rcases hB1.lt_or_gt with b1 | b1 <;>
  rcases hC0.lt_or_gt with c0 | c0 <;> rcases hC1.lt_or_gt with c1 | c1 <;>
  rcases h1.lt_or_gt with d1 | d1 <;> rcases h2.lt_or_gt with d2 | d2 <;>
  rcases h3.lt_or_gt with d3 | d3 <;>
  simp [a0, a1, b0, b1, c0, c1, d1, d2, d3, a0.not_gt, a1.not_gt, b0.not_gt, b1.not_gt,
    c0.not_gt, c1.not_gt, d1.not_gt, d2.not_gt, d3.not_gt] <;> nlinarith
def wedgeCross (a b x y : Space3) : ℝ :=
  if vol3 a b x < 0 ∧ 0 < vol3 a b y ∧
      0 < vol3 (vol3 a b y • x - vol3 a b x • y) b (cross3 a b) ∧
      0 < vol3 a (vol3 a b y • x - vol3 a b x • y) (cross3 a b) then 1
  else if vol3 a b y < 0 ∧ 0 < vol3 a b x ∧
      vol3 (vol3 a b y • x - vol3 a b x • y) b (cross3 a b) < 0 ∧
      vol3 a (vol3 a b y • x - vol3 a b x • y) (cross3 a b) < 0 then -1 else 0
def sgnR (D : ℝ) : ℝ := if 0 < D then 1 else -1
lemma sgnR_mul_self (D : ℝ) : sgnR D * sgnR D = 1 := by
  unfold sgnR; split_ifs <;> norm_num
def inCone3 (a b c z : Space3) : Prop :=
  0 < vol3 a b c * vol3 z b c ∧ 0 < vol3 a b c * vol3 a z c ∧ 0 < vol3 a b c * vol3 a b z
lemma iff_of_pos_mul {D X : ℝ} (hD : 0 < D) : (0 < D * X ↔ 0 < X) ∧ (D * X < 0 ↔ X < 0) :=
  ⟨⟨fun h => pos_of_mul_pos_right h hD.le, fun h => mul_pos hD h⟩,
    ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hD h⟩⟩
lemma iff_of_neg_mul {D X : ℝ} (hD : D < 0) : (0 < D * X ↔ X < 0) ∧ (D * X < 0 ↔ 0 < X) :=
  ⟨⟨fun h => by nlinarith, fun h => mul_pos_of_neg_of_neg hD h⟩,
    ⟨fun h => by nlinarith, fun h => mul_neg_of_neg_of_pos hD h⟩⟩
lemma ite_three_congr {P1 P2 Q1 Q2 : Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
    [Decidable Q2] (h1 : P1 ↔ Q1) (h2 : P2 ↔ Q2) :
    (if P1 then (1 : ℝ) else if P2 then -1 else 0) = if Q1 then 1 else if Q2 then -1 else 0 := by
  by_cases a : P1
  · rw [if_pos a, if_pos (h1.1 a)]
  · rw [if_neg a, if_neg (fun b => a (h1.2 b))]
    by_cases c : P2
    · rw [if_pos c, if_pos (h2.1 c)]
    · rw [if_neg c, if_neg (fun b => c (h2.2 b))]
lemma ite_three_neg {P1 P2 Q1 Q2 : Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
    [Decidable Q2] (h1 : P1 ↔ Q2) (h2 : P2 ↔ Q1) (hex : ¬ (Q1 ∧ Q2)) :
    (if P1 then (1 : ℝ) else if P2 then -1 else 0) =
      -1 * if Q1 then 1 else if Q2 then -1 else 0 := by
  by_cases a : Q1
  · have : ¬ Q2 := fun b => hex ⟨a, b⟩
    rw [if_neg (fun b => this (h1.1 b)), if_pos (h2.2 a), if_pos a]; ring
  · rw [if_neg a]
    by_cases c : Q2
    · rw [if_pos (h1.2 c), if_pos c]; ring
    · rw [if_neg (fun b => c (h1.1 b)), if_neg (fun b => a (h2.1 b)), if_neg c]; ring
lemma wedge_sign_abstract {D M p q Z1 Z2 X Y : ℝ} (hD : D ≠ 0) (hM : 0 < M)
    (hZ1 : D * Z1 = M * X) (hZ2 : D * Z2 = M * Y) :
    (if p < 0 ∧ 0 < q ∧ 0 < Z1 ∧ 0 < Z2 then (1 : ℝ)
      else if q < 0 ∧ 0 < p ∧ Z1 < 0 ∧ Z2 < 0 then -1 else 0) =
    sgnR D * (if D * p < 0 ∧ 0 < D * q ∧ 0 < D ^ 2 * X ∧ 0 < D ^ 2 * Y then 1
      else if D * q < 0 ∧ 0 < D * p ∧ 0 < D ^ 2 * (-X) ∧ 0 < D ^ 2 * (-Y) then -1 else 0) := by
  have hD2 : 0 < D ^ 2 := by positivity
  have jX := iff_of_pos_mul hD2 (X := X)
  have jX' := iff_of_pos_mul hD2 (X := -X)
  have jY := iff_of_pos_mul hD2 (X := Y)
  have jY' := iff_of_pos_mul hD2 (X := -Y)
  rw [neg_pos] at jX' jY'
  have kX := iff_of_pos_mul hM (X := X)
  have kY := iff_of_pos_mul hM (X := Y)
  rcases hD.lt_or_gt with hneg | hpos
  · have hs : sgnR D = -1 := by unfold sgnR; rw [if_neg (by linarith)]
    rw [hs]
    have i1 := iff_of_neg_mul hneg (X := p)
    have i2 := iff_of_neg_mul hneg (X := q)
    have iZ1 : (0 < Z1 ↔ X < 0) ∧ (Z1 < 0 ↔ 0 < X) := by
      have := iff_of_neg_mul hneg (X := Z1)
      rw [hZ1, kX.1, kX.2] at this
      exact ⟨this.2.symm, this.1.symm⟩
    have iZ2 : (0 < Z2 ↔ Y < 0) ∧ (Z2 < 0 ↔ 0 < Y) := by
      have := iff_of_neg_mul hneg (X := Z2)
      rw [hZ2, kY.1, kY.2] at this
      exact ⟨this.2.symm, this.1.symm⟩
    refine ite_three_neg ?_ ?_ ?_
    · simp only [i1.1, i2.2, iZ1.1, iZ2.1, jX'.1, jY'.1]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩⟩
    · simp only [i1.2, i2.1, iZ1.2, iZ2.2, jX.1, jY.1]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩⟩
    · rintro ⟨⟨h1, -⟩, ⟨-, h2, -⟩⟩; linarith
  · have hs : sgnR D = 1 := by unfold sgnR; rw [if_pos hpos]
    rw [hs, one_mul]
    have i1 := iff_of_pos_mul hpos (X := p)
    have i2 := iff_of_pos_mul hpos (X := q)
    have iZ1 : (0 < Z1 ↔ 0 < X) ∧ (Z1 < 0 ↔ X < 0) := by
      have := iff_of_pos_mul hpos (X := Z1)
      rw [hZ1, kX.1, kX.2] at this
      exact ⟨this.1.symm, this.2.symm⟩
    have iZ2 : (0 < Z2 ↔ 0 < Y) ∧ (Z2 < 0 ↔ Y < 0) := by
      have := iff_of_pos_mul hpos (X := Z2)
      rw [hZ2, kY.1, kY.2] at this
      exact ⟨this.1.symm, this.2.symm⟩
    refine ite_three_congr ?_ ?_
    · simp only [i1.2, i2.1, iZ1.1, iZ2.1, jX.1, jY.1]
    · simp only [i1.1, i2.2, iZ1.2, iZ2.2, jX'.1, jY'.1]
lemma cross3_ne_zero_of_vol3 {a b c : Space3} (hD : vol3 a b c ≠ 0) : cross3 a b ≠ 0 := by
  intro h; apply hD; rw [vol3_eq_inner_cross, h, inner_zero_left]
lemma vol3_cross_pos {a b : Space3} (h : cross3 a b ≠ 0) : 0 < vol3 a b (cross3 a b) := by
  rw [vol3_cross_self]; positivity
theorem wedgeCross_eq_stepCross {a b c : Space3} (hD : vol3 a b c ≠ 0) (x y : Space3) :
    wedgeCross a b x y = sgnR (vol3 a b c) *
      stepCross (vol3 a b c * vol3 a b x) (vol3 a b c * vol3 a b y)
        (vol3 a b c * vol3 x b c) (vol3 a b c * vol3 y b c)
        (vol3 a b c * vol3 a x c) (vol3 a b c * vol3 a y c) := by
  have hz' : vol3 a b y • x - vol3 a b x • y = vol3 a b y • x + (-vol3 a b x) • y := by
    rw [neg_smul, sub_eq_add_neg]
  have hFc : vol3 a b (vol3 a b y • x - vol3 a b x • y) = 0 := by
    rw [hz', vol3_comb_right]; ring
  have hZ1 : vol3 a b c * vol3 (vol3 a b y • x - vol3 a b x • y) b (cross3 a b) =
      vol3 a b (cross3 a b) * (vol3 a b y * vol3 x b c - vol3 a b x * vol3 y b c) := by
    rw [vol3_wedge_first, hFc, hz', vol3_comb_left]; ring
  have hZ2 : vol3 a b c * vol3 a (vol3 a b y • x - vol3 a b x • y) (cross3 a b) =
      vol3 a b (cross3 a b) * (vol3 a b y * vol3 a x c - vol3 a b x * vol3 a y c) := by
    rw [vol3_wedge_second, hFc, hz', vol3_comb_mid]; ring
  have key := wedge_sign_abstract (p := vol3 a b x) (q := vol3 a b y) hD
    (vol3_cross_pos (cross3_ne_zero_of_vol3 hD)) hZ1 hZ2
  unfold wedgeCross stepCross
  rw [key]
  congr 2 <;> ring_nf
lemma ite_inCone3 (a b c z : Space3) : (if inCone3 a b c z then (1 : ℝ) else 0) =
    if 0 < vol3 a b c * vol3 z b c ∧ 0 < vol3 a b c * vol3 a z c ∧ 0 < vol3 a b c * vol3 a b z
    then 1 else 0 :=
  if_congr Iff.rfl rfl rfl
theorem inCone3_step {a b c x y : Space3} (hD : vol3 a b c ≠ 0)
    (hxa : vol3 x b c ≠ 0) (hxb : vol3 a x c ≠ 0) (hxc : vol3 a b x ≠ 0)
    (hya : vol3 y b c ≠ 0) (hyb : vol3 a y c ≠ 0) (hyc : vol3 a b y ≠ 0)
    (hxy_a : vol3 x y a ≠ 0) (hxy_b : vol3 x y b ≠ 0) (hxy_c : vol3 x y c ≠ 0) :
    ((if inCone3 a b c y then 1 else 0) - (if inCone3 a b c x then 1 else 0) : ℝ) =
      sgnR (vol3 a b c) * (wedgeCross a b x y + wedgeCross b c x y + wedgeCross c a x y) := by
  have c1 : vol3 b c a = vol3 a b c := by unfold vol3; ring
  have c2 : vol3 c a b = vol3 a b c := by unfold vol3; ring
  have e1 := wedgeCross_eq_stepCross hD x y
  have e2 := wedgeCross_eq_stepCross (a := b) (b := c) (c := a) (by rw [c1]; exact hD) x y
  have e3 := wedgeCross_eq_stepCross (a := c) (b := a) (c := b) (by rw [c2]; exact hD) x y
  have r1 : vol3 b c x = vol3 x b c := by unfold vol3; ring
  have r2 : vol3 b c y = vol3 y b c := by unfold vol3; ring
  have r3 : vol3 x c a = vol3 a x c := by unfold vol3; ring
  have r4 : vol3 y c a = vol3 a y c := by unfold vol3; ring
  have r5 : vol3 b x a = vol3 a b x := by unfold vol3; ring
  have r6 : vol3 b y a = vol3 a b y := by unfold vol3; ring
  have r7 : vol3 c a x = vol3 a x c := by unfold vol3; ring
  have r8 : vol3 c a y = vol3 a y c := by unfold vol3; ring
  have r9 : vol3 x a b = vol3 a b x := by unfold vol3; ring
  have r10 : vol3 y a b = vol3 a b y := by unfold vol3; ring
  have r11 : vol3 c x b = vol3 x b c := by unfold vol3; ring
  have r12 : vol3 c y b = vol3 y b c := by unfold vol3; ring
  rw [c1, r1, r2, r3, r4, r5, r6] at e2
  rw [c2, r7, r8, r9, r10, r11, r12] at e3
  rw [e1, e2, e3]
  have hstep := step_indicator_eq (A0 := vol3 a b c * vol3 x b c) (A1 := vol3 a b c * vol3 y b c)
    (B0 := vol3 a b c * vol3 a x c) (B1 := vol3 a b c * vol3 a y c)
    (C0 := vol3 a b c * vol3 a b x) (C1 := vol3 a b c * vol3 a b y)
    (mul_ne_zero hD hxa) (mul_ne_zero hD hya) (mul_ne_zero hD hxb) (mul_ne_zero hD hyb)
    (mul_ne_zero hD hxc) (mul_ne_zero hD hyc)
    (by
      have : vol3 a b c * vol3 x b c * (vol3 a b c * vol3 a y c) -
          vol3 a b c * vol3 y b c * (vol3 a b c * vol3 a x c) =
          vol3 a b c ^ 2 * (vol3 a b c * vol3 x y c) := by
        linear_combination vol3 a b c ^ 2 * vol3_two_form_ab a b c x y
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxy_c))
    (by
      have : vol3 a b c * vol3 a x c * (vol3 a b c * vol3 a b y) -
          vol3 a b c * vol3 a y c * (vol3 a b c * vol3 a b x) =
          vol3 a b c ^ 2 * (vol3 a b c * vol3 x y a) := by
        linear_combination vol3 a b c ^ 2 * vol3_two_form_bc a b c x y
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxy_a))
    (by
      have : vol3 a b c * vol3 a b x * (vol3 a b c * vol3 y b c) -
          vol3 a b c * vol3 a b y * (vol3 a b c * vol3 x b c) =
          vol3 a b c ^ 2 * (vol3 a b c * vol3 x y b) := by
        linear_combination vol3 a b c ^ 2 * vol3_two_form_ca a b c x y
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxy_b))
  rw [ite_inCone3, ite_inCone3]
  have := sgnR_mul_self (vol3 a b c)
  linear_combination hstep - (stepCross (vol3 a b c * vol3 a b x) (vol3 a b c * vol3 a b y)
    (vol3 a b c * vol3 x b c) (vol3 a b c * vol3 y b c) (vol3 a b c * vol3 a x c)
    (vol3 a b c * vol3 a y c) +
    stepCross (vol3 a b c * vol3 x b c) (vol3 a b c * vol3 y b c) (vol3 a b c * vol3 a x c)
      (vol3 a b c * vol3 a y c) (vol3 a b c * vol3 a b x) (vol3 a b c * vol3 a b y) +
    stepCross (vol3 a b c * vol3 a x c) (vol3 a b c * vol3 a y c) (vol3 a b c * vol3 a b x)
      (vol3 a b c * vol3 a b y) (vol3 a b c * vol3 x b c) (vol3 a b c * vol3 y b c)) * this
lemma vol3_smul_left (r : ℝ) (w b c : Space3) : vol3 (r • w) b c = r * vol3 w b c := by
  simp only [vol3, PiLp.smul_apply, smul_eq_mul]; ring
lemma vol3_smul_mid (r : ℝ) (a w c : Space3) : vol3 a (r • w) c = r * vol3 a w c := by
  simp only [vol3, PiLp.smul_apply, smul_eq_mul]; ring
lemma seg_point_eq {p q : ℝ} (hpq : q - p ≠ 0) (x y : Space3) :
    q • x - p • y = (q - p) • (x + (-p / (q - p)) • (y - x)) := by
  ext k
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp
  ring
theorem wedgeCross_ne_zero {a b x y : Space3} (h : wedgeCross a b x y ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x + t • (y - x) = α • a + β • b := by
  set p := vol3 a b x
  set q := vol3 a b y
  set N := cross3 a b
  set z := q • x - p • y with hz
  have hz' : z = q • x + (-p) • y := by rw [hz, neg_smul, sub_eq_add_neg]
  have hFc : vol3 a b z = 0 := by rw [hz', vol3_comb_right]; ring
  have key : vol3 a b N • z = vol3 z b N • a + vol3 a z N • b := by
    rw [cramer3 a b N z, hFc, zero_smul, add_zero]
  have hNpos : ∀ r : ℝ, r ≠ 0 → vol3 z b N = r → 0 < vol3 a b N := by
    intro r hr hzr
    refine vol3_cross_pos fun hN0 => hr ?_
    rw [← hzr, show N = cross3 a b from rfl, hN0]; unfold vol3; simp
  unfold wedgeCross at h
  have main : ∀ (hpq : q - p ≠ 0), 0 < vol3 a b N →
      0 ≤ vol3 z b N / (vol3 a b N * (q - p)) → 0 ≤ vol3 a z N / (vol3 a b N * (q - p)) →
      0 ≤ -p / (q - p) → -p / (q - p) ≤ 1 →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x + t • (y - x) = α • a + β • b := by
    intro hpq hM hα hβ ht0 ht1
    refine ⟨-p / (q - p), ht0, ht1, _, _, hα, hβ, ?_⟩
    have e := seg_point_eq hpq x y
    rw [← hz] at e
    have : (vol3 a b N * (q - p)) • (x + (-p / (q - p)) • (y - x)) =
        vol3 z b N • a + vol3 a z N • b := by
      rw [mul_smul, ← e, key]
    have hne : vol3 a b N * (q - p) ≠ 0 := mul_ne_zero hM.ne' hpq
    calc x + (-p / (q - p)) • (y - x)
        = (vol3 a b N * (q - p))⁻¹ • ((vol3 a b N * (q - p)) •
          (x + (-p / (q - p)) • (y - x))) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := by
          rw [this, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  split_ifs at h with h1 h2
  · obtain ⟨hp, hq, hZ1, hZ2⟩ := h1
    have hM := hNpos _ hZ1.ne' rfl
    have hqp : 0 < q - p := by linarith
    refine main hqp.ne' hM (div_nonneg hZ1.le (by positivity)) (div_nonneg hZ2.le (by positivity))
      (div_nonneg (by linarith) hqp.le) ?_
    rw [div_le_one hqp]; linarith
  · obtain ⟨hq, hp, hZ1, hZ2⟩ := h2
    have hM := hNpos _ hZ1.ne rfl
    have hqp : q - p < 0 := by linarith
    refine main hqp.ne hM (div_nonneg_of_nonpos hZ1.le (mul_neg_of_pos_of_neg hM hqp).le)
      (div_nonneg_of_nonpos hZ2.le (mul_neg_of_pos_of_neg hM hqp).le)
      (div_nonneg_of_nonpos (by linarith) hqp.le) ?_
    rw [div_le_one_of_neg hqp]; linarith
  · exact absurd rfl h
theorem wedgeCross_eq_one {a b x y : Space3} (hp : vol3 a b x < 0) (hq : 0 < vol3 a b y)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < vol3 (x + t • (y - x)) b (cross3 a b) ∧
      0 < vol3 a (x + t • (y - x)) (cross3 a b)) : wedgeCross a b x y = 1 := by
  have hqp : 0 < vol3 a b y - vol3 a b x := by linarith
  have e := seg_point_eq hqp.ne' x y
  have ht0 : 0 ≤ -vol3 a b x / (vol3 a b y - vol3 a b x) := div_nonneg (by linarith) hqp.le
  have ht1 : -vol3 a b x / (vol3 a b y - vol3 a b x) ≤ 1 := by rw [div_le_one hqp]; linarith
  obtain ⟨h1, h2⟩ := hseg _ ht0 ht1
  unfold wedgeCross
  rw [if_pos ⟨hp, hq, by rw [e, vol3_smul_left]; exact mul_pos hqp h1,
    by rw [e, vol3_smul_mid]; exact mul_pos hqp h2⟩]
theorem wedgeCross_eq_neg_one {a b x y : Space3} (hp : 0 < vol3 a b x) (hq : vol3 a b y < 0)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < vol3 (x + t • (y - x)) b (cross3 a b) ∧
      0 < vol3 a (x + t • (y - x)) (cross3 a b)) : wedgeCross a b x y = -1 := by
  have hqp : vol3 a b y - vol3 a b x < 0 := by linarith
  have e := seg_point_eq hqp.ne x y
  have ht0 : 0 ≤ -vol3 a b x / (vol3 a b y - vol3 a b x) :=
    div_nonneg_of_nonpos (by linarith) hqp.le
  have ht1 : -vol3 a b x / (vol3 a b y - vol3 a b x) ≤ 1 := by
    rw [div_le_one_of_neg hqp]; linarith
  obtain ⟨h1, h2⟩ := hseg _ ht0 ht1
  unfold wedgeCross
  rw [if_neg (fun h => by linarith [h.1]), if_pos ⟨hq, hp,
    by rw [e, vol3_smul_left]; exact mul_neg_of_neg_of_pos hqp h1,
    by rw [e, vol3_smul_mid]; exact mul_neg_of_neg_of_pos hqp h2⟩]
open MeasureTheory in
theorem exists_avoid_planes {U : Set Space3} (hU : IsOpen U) (hne : U.Nonempty)
    (Ns : Finset Space3) : ∃ x ∈ U, ∀ n ∈ Ns, n ≠ 0 → inner ℝ n x ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hnull : ∀ n ∈ Ns, n ≠ 0 → volume {x : Space3 | inner ℝ n x = 0} = 0 := by
    intro n _ hn
    have hker : {x : Space3 | inner ℝ n x = 0} = (LinearMap.ker (innerₛₗ ℝ n) : Set Space3) := by
      ext x; simp
    rw [hker]
    apply Measure.addHaar_submodule
    intro htop
    have : n ∈ LinearMap.ker (innerₛₗ ℝ n) := by rw [htop]; trivial
    simp at this
    exact hn this
  have hsub : U ⊆ ⋃ n ∈ Ns.filter (· ≠ 0), {x : Space3 | inner ℝ n x = 0} := by
    intro x hx
    obtain ⟨n, hn, hn0, hx0⟩ := hcon x hx
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_filter]
    exact ⟨n, ⟨hn, hn0⟩, hx0⟩
  have h0 : volume (⋃ n ∈ Ns.filter (· ≠ 0), {x : Space3 | inner ℝ n x = 0}) = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) (zero_le)
    rw [Finset.sum_eq_zero]
    intro n hn
    rw [Finset.mem_filter] at hn
    exact hnull n hn.1 hn.2
  have hpos := hU.measure_pos volume hne
  exact hpos.ne' (measure_mono_null hsub h0)
end
end FanCrossing
end E99.SecondOrder
end

section -- E99Hoop.Cert.ESeries
open Real
namespace E99Hoop.PairCert.Tab
theorem abs_le_of_deriv {f f' g g' : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) (f0 : f 0 = 0) (g0 : g 0 = 0)
    (h : ∀ x : ℝ, 0 ≤ x → |f' x| ≤ g' x) : ∀ x : ℝ, 0 ≤ x → |f x| ≤ g x := by
  intro x hx
  have h1 : MonotoneOn (fun t : ℝ => g t - f t) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t : ℝ => g' t - f' t) (convex_Ici 0)
    · exact fun t _ => ((hg t).sub (hf t)).continuousAt.continuousWithinAt
    · exact fun t _ => ((hg t).sub (hf t)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have := (abs_le.1 (h t (le_of_lt ht))).2
      simp only [sub_nonneg]; exact this
  have h2 : MonotoneOn (fun t : ℝ => g t + f t) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t : ℝ => g' t + f' t) (convex_Ici 0)
    · exact fun t _ => ((hg t).add (hf t)).continuousAt.continuousWithinAt
    · exact fun t _ => ((hg t).add (hf t)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have := (abs_le.1 (h t (le_of_lt ht))).1
      show 0 ≤ g' t + f' t
      linarith
  have k1 := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  have k2 := h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [f0, g0, sub_zero, add_zero] at k1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩
noncomputable def cosT (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range n, (-1) ^ j * (x ^ (2 * j) / (2 * j).factorial)
noncomputable def sinT (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range n, (-1) ^ j * (x ^ (2 * j + 1) / (2 * j + 1).factorial)
theorem hasDeriv_pow_fac (m : ℕ) (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ (m + 1) / ((m + 1).factorial : ℝ)) (x ^ m / (m.factorial : ℝ)) x := by
  have h := (hasDerivAt_pow (m + 1) x).div_const ((m + 1).factorial : ℝ)
  refine h.congr_deriv ?_
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp
theorem hasDeriv_sinT (n : ℕ) (x : ℝ) : HasDerivAt (sinT n) (cosT n x) x := by
  unfold sinT cosT
  exact HasDerivAt.fun_sum fun j _ => (hasDeriv_pow_fac (2 * j) x).const_mul _
theorem cosT_succ (n : ℕ) (x : ℝ) : cosT (n + 1) x = 1 - ∑ j ∈ Finset.range n, (-1) ^ j * (x ^ (2 * j + 1 + 1) / (2 * j + 1 + 1).factorial) := by
  unfold cosT
  rw [Finset.sum_range_succ', sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ]; ring
theorem hasDeriv_cosT (n : ℕ) (x : ℝ) : HasDerivAt (cosT (n + 1)) (-sinT n x) x := by
  have h : HasDerivAt (fun t : ℝ => 1 - ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * (t ^ (2 * j + 1 + 1) / (2 * j + 1 + 1).factorial)) (-sinT n x) x := by
    have h1 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * (t ^ (2 * j + 1 + 1) / (2 * j + 1 + 1).factorial)) (sinT n x) x := by
      unfold sinT
      exact HasDerivAt.fun_sum fun j _ => (hasDeriv_pow_fac (2 * j + 1) x).const_mul _
    exact (h1.const_sub 1)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => cosT_succ n t)
theorem cosT_zero (n : ℕ) : cosT (n + 1) 0 = 1 := by rw [cosT_succ]; simp
theorem sinT_zero (n : ℕ) : sinT n 0 = 0 := by unfold sinT; simp
theorem taylor_nonneg (n : ℕ) : (∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT n x| ≤ x ^ (2 * n) / (2 * n).factorial) ∧
    ∀ x : ℝ, 0 ≤ x → |Real.sin x - sinT n x| ≤ x ^ (2 * n + 1) / (2 * n + 1).factorial := by
  have step : ∀ n : ℕ, (∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT n x| ≤ x ^ (2 * n) / (2 * n).factorial) →
      ∀ x : ℝ, 0 ≤ x → |Real.sin x - sinT n x| ≤ x ^ (2 * n + 1) / (2 * n + 1).factorial := by
    intro n hn
    exact abs_le_of_deriv (f' := fun x : ℝ => Real.cos x - cosT n x) (g' := fun x : ℝ => x ^ (2 * n) / (2 * n).factorial)
      (fun x => (Real.hasDerivAt_sin x).sub (hasDeriv_sinT n x)) (fun x => hasDeriv_pow_fac (2 * n) x) (by simp [sinT_zero]) (by simp) hn
  induction n with
  | zero =>
    have h0 : ∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT 0 x| ≤ x ^ (2 * 0) / (2 * 0).factorial := by
      intro x _; simpa [cosT] using Real.abs_cos_le_one x
    exact ⟨h0, step 0 h0⟩
  | succ n ih =>
    have h1 : ∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT (n + 1) x| ≤ x ^ (2 * (n + 1)) / (2 * (n + 1)).factorial := by
      refine abs_le_of_deriv (f' := fun x : ℝ => -Real.sin x - -sinT n x) (g' := fun x : ℝ => x ^ (2 * n + 1) / (2 * n + 1).factorial)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDeriv_cosT n x)) (fun x => hasDeriv_pow_fac (2 * n + 1) x) (by simp [cosT_zero])
        (by simp) ?_
      intro x hx
      have := ih.2 x hx
      rwa [show -Real.sin x - -sinT n x = -(Real.sin x - sinT n x) by ring, abs_neg]
    exact ⟨h1, step (n + 1) h1⟩
theorem cos_taylor (n : ℕ) (x : ℝ) : |Real.cos x - cosT n x| ≤ |x| ^ (2 * n) / (2 * n).factorial := by
  have h := (taylor_nonneg n).1 |x| (abs_nonneg x)
  have e : cosT n |x| = cosT n x := by
    unfold cosT; refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul, pow_mul, sq_abs]
  rwa [Real.cos_abs, e] at h
theorem sinT_neg (n : ℕ) (x : ℝ) : sinT n (-x) = -sinT n x := by
  unfold sinT
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Odd.neg_pow ⟨j, rfl⟩]; ring
theorem sin_taylor (n : ℕ) (x : ℝ) : |Real.sin x - sinT n x| ≤ |x| ^ (2 * n + 1) / (2 * n + 1).factorial := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact (taylor_nonneg n).2 x h
  · have := (taylor_nonneg n).2 (-x) (by linarith)
    rw [Real.sin_neg, sinT_neg, show -Real.sin x - -sinT n x = -(Real.sin x - sinT n x) by ring, abs_neg] at this
    rwa [abs_of_nonpos h]
noncomputable def HR (a : ℕ → ℝ) (τ : ℝ) : ℕ → ℕ → ℝ
  | 0, m => a m
  | k + 1, m => a m - τ * HR a τ k (m + 1)
theorem HR_bd {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) (k : ℕ) :
    ∀ m : ℕ, 0 ≤ HR a τ k m ∧ HR a τ k m ≤ a m := by
  induction k with
  | zero => intro m; exact ⟨h0 m, le_rfl⟩
  | succ k ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (m + 1)
    have h3 := ha m
    have h4 : τ * HR a τ k (m + 1) ≤ HR a τ k (m + 1) := by nlinarith
    have h5 : 0 ≤ τ * HR a τ k (m + 1) := mul_nonneg t0 h1
    exact ⟨by simp only [HR]; linarith, by simp only [HR]; linarith⟩
theorem HR_sum (a : ℕ → ℝ) (τ : ℝ) (k : ℕ) : ∀ m : ℕ, HR a τ k m = ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (τ ^ j * a (m + j)) := by
  induction k with
  | zero => intro m; simp [HR]
  | succ k ih =>
    intro m
    rw [Finset.sum_range_succ', HR, ih (m + 1), Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + 1 + j = m + (j + 1) by ring, pow_succ, pow_succ]; ring
    · simp
theorem HR_cos (k : ℕ) (y : ℝ) : HR (fun m : ℕ => 1 / ((2 * m).factorial : ℝ)) (y ^ 2) k 0 = cosT (k + 1) y := by
  rw [HR_sum]; unfold cosT
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, zero_add]; ring
theorem HR_sin (k : ℕ) (y : ℝ) : y * HR (fun m : ℕ => 1 / ((2 * m + 1).factorial : ℝ)) (y ^ 2) k 0 = sinT (k + 1) y := by
  rw [HR_sum, Finset.mul_sum]; unfold sinT
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, zero_add, pow_succ]; ring
def mI (su : ℕ) (X Y : ℤ) : ℤ := (X * Y + 2 ^ (su - 1)) / 2 ^ su
theorem floor_err (z : ℤ) {k : ℕ} (hk : 0 < k) : |(((z + 2 ^ (k - 1)) / 2 ^ k : ℤ) : ℝ) - (z : ℝ) / 2 ^ k| ≤ 1 / 2 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hp : (0 : ℤ) < 2 ^ (r + 1) := by positivity
  have h1 := Int.emod_add_mul_ediv (z + 2 ^ r) (2 ^ (r + 1))
  have h2 := Int.emod_nonneg (z + 2 ^ r) hp.ne'
  have h3 := Int.emod_lt_of_pos (z + 2 ^ r) hp
  set q : ℤ := (z + 2 ^ r) / 2 ^ (r + 1)
  set s : ℤ := (z + 2 ^ r) % 2 ^ (r + 1)
  have hR : (0 : ℝ) < 2 ^ (r + 1) := by positivity
  have e1 : (s : ℝ) + 2 ^ (r + 1) * q = z + 2 ^ r := by exact_mod_cast h1
  have e2 : (0 : ℝ) ≤ s := by exact_mod_cast h2
  have e3 : (s : ℝ) < 2 ^ (r + 1) := by exact_mod_cast h3
  have e4 : (q : ℝ) - z / 2 ^ (r + 1) = (2 ^ r - s) / 2 ^ (r + 1) := by
    field_simp; linarith
  have e5 : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by ring
  rw [e4, abs_le]
  constructor
  · rw [le_div_iff₀ hR]; linarith
  · rw [div_le_iff₀ hR]; linarith
theorem mI_err {su : ℕ} (hs : 0 < su) (X Y : ℤ) : |(mI su X Y : ℝ) - (X : ℝ) * Y / 2 ^ su| ≤ 1 / 2 := by
  have := floor_err (X * Y) hs
  push_cast at this
  unfold mI; exact this
def hornerI (su : ℕ) (T : ℤ) (l : List ℕ) (last : ℤ) : ℤ := l.foldr (fun (C : ℕ) (ih : ℤ) => (C : ℤ) - mI su T ih) last
theorem horner_err {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) {su : ℕ} (hs : 24 ≤ su) {τ η E : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 83 / 100)
    (e1 : η ≤ 1) (hE : E * (1 - τ) = 151 / 100 + η / 2) {T last : ℤ} (hT : |(T : ℝ) - 2 ^ su * τ| ≤ 1 / 2) (l : List ℕ) :
    ∀ m : ℕ, a (m + 1) ≤ η → 0 ≤ η → (∀ j < l.length, |((l.getD j 0 : ℕ) : ℝ) - 2 ^ su * a (m + j)| ≤ 1) → |(last : ℝ) - 2 ^ su * a (m + l.length)| ≤ 1 →
      |(hornerI su T l last : ℝ) - 2 ^ su * HR a τ l.length m| ≤ E := by
  have hS : (2 : ℝ) ^ 24 ≤ 2 ^ su := pow_le_pow_right₀ (by norm_num) hs
  have hS0 : (0 : ℝ) < 2 ^ su := by positivity
  induction l with
  | nil =>
    intro m _ hη _ hl
    simp only [hornerI, List.foldr_nil, List.length_nil, HR, add_zero] at hl ⊢
    have : 1 ≤ E := by nlinarith
    linarith
  | cons C l ih =>
    intro m hm hη hc hl
    have i1 := ih (m + 1) (le_trans (ha (m + 1)) hm) hη
      (by
        intro j hj
        have := hc (j + 1) (by simpa using hj)
        rwa [List.getD_cons_succ, show m + (j + 1) = m + 1 + j by ring] at this)
      (by rwa [List.length_cons, show m + (l.length + 1) = m + 1 + l.length by ring] at hl)
    have c0 := hc 0 (by simp)
    rw [List.getD_cons_zero, add_zero] at c0
    obtain ⟨b1, b2⟩ := HR_bd ha h0 t0 (by linarith : τ ≤ 1) l.length (m + 1)
    have e : hornerI su T (C :: l) last = (C : ℤ) - mI su T (hornerI su T l last) := rfl
    rw [e, List.length_cons, HR]
    set h : ℤ := hornerI su T l last
    set H : ℝ := HR a τ l.length (m + 1)
    have r := mI_err (su := su) (by omega) T h
    push_cast
    have E0 : 0 ≤ E := by nlinarith
    have E1 : E ≤ 13 := by nlinarith
    have hh : |(h : ℝ) / 2 ^ su| ≤ η + 1 / 1000000 := by
      rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
      have : |(h : ℝ)| ≤ |(h : ℝ) - 2 ^ su * H| + |2 ^ su * H| := by simpa using abs_add_le ((h : ℝ) - 2 ^ su * H) (2 ^ su * H)
      rw [abs_of_nonneg (mul_nonneg hS0.le b1)] at this
      have k1 : 2 ^ su * H ≤ 2 ^ su * η := mul_le_mul_of_nonneg_left (b2.trans hm) hS0.le
      have k2 : (13 : ℝ) ≤ 2 ^ su * (1 / 1000000) := by
        have : (13 : ℝ) ≤ 2 ^ 24 * (1 / 1000000) := by norm_num
        nlinarith
      nlinarith
    have k3 : (T : ℝ) * h / 2 ^ su - 2 ^ su * (τ * H) = τ * (h - 2 ^ su * H) + (T - 2 ^ su * τ) * (h / 2 ^ su) := by field_simp; ring
    have k4 : |τ * ((h : ℝ) - 2 ^ su * H)| ≤ τ * E := by rw [abs_mul, abs_of_nonneg t0]; exact mul_le_mul_of_nonneg_left i1 t0
    have k5 : |((T : ℝ) - 2 ^ su * τ) * (h / 2 ^ su)| ≤ 1 / 2 * (η + 1 / 1000000) := by
      rw [abs_mul]; exact mul_le_mul hT hh (abs_nonneg _) (by norm_num)
    have k6 : (C : ℝ) - (mI su T h : ℝ) - 2 ^ su * (a m - τ * H) =
        ((C : ℝ) - 2 ^ su * a m) - ((mI su T h : ℝ) - T * h / 2 ^ su) - (τ * (h - 2 ^ su * H) + (T - 2 ^ su * τ) * (h / 2 ^ su)) := by
      rw [← k3]; ring
    rw [k6]
    rw [abs_le] at c0 r k4 k5 ⊢
    constructor <;> nlinarith [c0.1, c0.2, r.1, r.2, k4.1, k4.2, k5.1, k5.2]
end E99Hoop.PairCert.Tab
end

section -- E99Hoop.Cert.Kernel
namespace E99Hoop.PairCert
def mapL {α β : Type} (f : α → β) (l : List α) : List β := @List.rec α (fun _ => List β) List.nil (fun a _ ih => List.cons (f a) ih) l
def zipL {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) : List γ :=
  @List.rec α (fun _ => List β → List γ) (fun _ => List.nil) (fun a _ ih m => @List.rec β (fun _ => List γ) List.nil (fun b t _ => List.cons (f a b) (ih t)) m) l m
def sumL (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) 0 (fun a _ ih => Nat.add a ih) l
def catL (w : Nat) (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.shiftLeft ih w)) l
def allL {α : Type} (f : α → Bool) (l : List α) : Bool := @List.rec α (fun _ => Bool) true (fun a _ ih => @Bool.rec (fun _ => Bool) false ih (f a)) l
def nthL {α : Type} (d : α) (l : List α) (i : Nat) : α :=
  @List.rec α (fun _ => Nat → α) (fun _ => d) (fun a _ ih i => @Nat.rec (fun _ => α) a (fun j _ => ih j) i) l i
def dropL {α : Type} (l : List α) (i : Nat) : List α :=
  @Nat.rec (fun _ => List α → List α) (fun l => l) (fun _ ih l => ih (@List.rec α (fun _ => List α) List.nil (fun _ t _ => t) l)) i l
def takeL {α : Type} (l : List α) (i : Nat) : List α :=
  @Nat.rec (fun _ => List α → List α) (fun _ => List.nil) (fun _ ih l => @List.rec α (fun _ => List α) List.nil (fun a t _ => List.cons a (ih t)) l) i l
def appL {α : Type} (l m : List α) : List α := @List.rec α (fun _ => List α) m (fun a _ ih => List.cons a ih) l
def rotL {α : Type} (l : List α) (i : Nat) : List α := appL (dropL l i) (takeL l i)
def iota (k n : Nat) : List Nat := @Nat.rec (fun _ => Nat → List Nat) (fun _ => List.nil) (fun _ ih k => List.cons k (ih (Nat.succ k))) n k
def copies {α : Type} (a : α) (n : Nat) : List α := @Nat.rec (fun _ => List α) List.nil (fun _ ih => List.cons a ih) n
def rep (w k : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w k)) 1) (Nat.sub (Nat.pow 2 w) 1)
structure Pr where
  re : Nat
  im : Nat
structure Par where
  F : Nat
  c : Nat
  nc : Nat
  sm : Nat
  sw : Nat
  se : Nat
  sx : Nat
  tt : Nat
  su : Nat
  L : Nat
  ff : Nat
structure Con where
  nn : Nat
  mm : Nat
  tau : Nat
  st : Nat
  ff : Nat
  FF : Nat
  w6 : Nat
  w2 : Nat
  c : Nat
  nc : Nat
  nc3 : Nat
  fc : Nat
  mc : Nat
  r1 : Nat
  rn : Nat
  su : Nat
  b1 : Nat
  topD : Nat
  r46 : Nat
  m47 : Nat
  topS : Nat
  kpD : Nat
  m48D : Nat
  q47 : Nat
  mU : Nat
  kU : Nat
  r45 : Nat
  m46 : Nat
  topQ : Nat
  kpE : Nat
  shE : Nat
  m47E : Nat
  topE : Nat
  s47 : Nat
  fn : Nat
  gk : Nat
  sw : Nat
  mG : Nat
  topG : Nat
  kpX : Nat
  shX : Nat
  m48X : Nat
  bX : Nat
  tt : Nat
  t48 : Nat
  r48 : Nat
  rc : Nat
  kY : Nat
  k0 : Nat
  w48 : Nat
  s48 : Nat
  m3 : Nat
  rA : Nat
  topA : Nat
  top : Nat
def Par.con (P : Par) : Con :=
  let B : Nat → Nat := fun k => Nat.pow 2 (Nat.mul P.F k)
  let n : Nat := Nat.mul P.c P.nc
  let b0 : Nat := Nat.pow 2 (Nat.add P.su 1)
  let bE : Nat := Nat.pow 2 (Nat.add P.se 1)
  let gb : Nat := Nat.pow 2 (Nat.add P.sm 2)
  let sX : Nat := Nat.sub (Nat.add P.sm (Nat.add P.se 1)) P.sx
  let tau : Nat := Nat.sub (Nat.add 20 P.ff) P.L
  { nn := Nat.mul 12 (Nat.pow 2 P.L)
    mm := Nat.div (Nat.mul 12 (Nat.pow 2 P.L)) n
    tau := tau
    st := Nat.div (Nat.mul 12 (Nat.pow 2 20)) n
    ff := P.ff
    FF := P.F
    w6 := Nat.mul 6 (Nat.pow 2 (Nat.sub (Nat.mul 3 tau) P.sw))
    w2 := Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.mul 3 tau) P.sw))
    c := P.c
    nc := P.nc
    nc3 := Nat.div P.nc 3
    fc := Nat.mul P.F P.c
    mc := Nat.sub (B P.c) 1
    r1 := rep P.F P.c
    rn := rep P.F n
    su := P.su
    b1 := Nat.mul b0 (rep P.F P.c)
    topD := Nat.sub (B P.c) (Nat.mul b0 (rep P.F P.c))
    r46 := rep (Nat.mul 46 P.F) P.c
    m47 := Nat.mul (Nat.sub (B 1) 1) (rep (Nat.mul 47 P.F) P.c)
    topS := Nat.sub (B (Nat.mul 47 P.c)) (Nat.mul b0 (rep (Nat.mul 47 P.F) P.c))
    kpD := Nat.mul (Nat.add (Nat.mul b0 (Nat.pow 2 P.su)) (Nat.pow 2 (Nat.sub P.su 1))) (rep P.F (Nat.add (Nat.mul 48 P.c) 1))
    m48D := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.su 2)) 1) (rep (Nat.mul 48 P.F) P.c)
    q47 := Nat.sub (B 47) 1
    mU := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.su 2)) 1) (rep P.F n)
    kU := Nat.mul (Nat.add (Nat.mul (Nat.pow 2 (Nat.add P.su 1)) b0) (Nat.pow 2 P.su)) (rep P.F n)
    r45 := rep (Nat.mul 45 P.F) P.c
    m46 := Nat.mul (Nat.sub (B 1) 1) (rep (Nat.mul 46 P.F) P.c)
    topQ := Nat.sub (B (Nat.mul 46 P.c)) (Nat.mul b0 (rep (Nat.mul 46 P.F) P.c))
    kpE := Nat.mul (Nat.add (Nat.pow 2 (Nat.add (Nat.mul 2 P.su) 1)) (Nat.pow 2 (Nat.sub (Nat.sub (Nat.mul 2 P.su) P.se) 1))) (rep P.F (Nat.add (Nat.mul 47 P.c) 1))
    shE := Nat.sub (Nat.mul 2 P.su) P.se
    m47E := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.se 2)) 1) (rep (Nat.mul 47 P.F) P.c)
    topE := Nat.sub (B (Nat.mul 47 P.c)) (Nat.mul bE (rep (Nat.mul 47 P.F) P.c))
    s47 := Nat.mul 47 P.F
    fn := Nat.mul P.F n
    gk := Nat.mul (Nat.add (Nat.mul gb (Nat.pow 2 P.sw)) (Nat.pow 2 (Nat.sub P.sw 1))) (rep P.F (Nat.mul 2 n))
    sw := P.sw
    mG := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.sm 3)) 1) (rep P.F n)
    topG := Nat.sub (B P.c) (Nat.mul gb (rep P.F P.c))
    kpX := Nat.mul (Nat.add (Nat.pow 2 (Nat.sub P.F 2)) (Nat.pow 2 (Nat.sub sX 1))) (rep P.F (Nat.add (Nat.mul 48 P.c) 1))
    shX := sX
    m48X := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub P.F sX)) 1) (rep (Nat.mul 48 P.F) P.c)
    bX := Nat.pow 2 (Nat.sub (Nat.sub P.F 2) sX)
    tt := P.tt
    t48 := Nat.mul P.tt (rep P.F 48)
    r48 := rep P.F 48
    rc := rep (Nat.mul 48 P.F) P.c
    kY := Nat.mul (Nat.pow 2 (Nat.add P.sx 4)) P.tt
    k0 := Nat.mul (Nat.pow 2 (Nat.add P.sx 4)) (Nat.mul P.tt P.tt)
    w48 := Nat.mul (Nat.mul 48 P.F) P.c
    s48 := Nat.mul 48 P.F
    m3 := Nat.sub (B 144) 1
    rA := rep P.F (Nat.mul 48 (Nat.add n 3))
    topA := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (rep P.F (Nat.mul 48 (Nat.add n 3)))
    top := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (rep P.F (Nat.mul 48 n)) }
variable (K : Con)
def mulD (x y : Nat) : Nat :=
  Nat.mod (Nat.land (Nat.shiftRight (Nat.add K.kpD (Nat.mul (Nat.add x K.topD) (Nat.add (Nat.land (Nat.mul y K.r46) K.m47) K.topS))) K.su) K.m48D) K.q47
structure Pw where
  re : List Nat
  im : List Nat
def subMul (C x y : Nat) : Nat := Nat.sub (Nat.mul (Nat.add C (Nat.pow 2 (Nat.add K.su 2))) K.r1) (mulD K x y)
def dblC (x : Nat) : Nat := Nat.sub (Nat.mul (Nat.mul 7 (Nat.pow 2 K.su)) K.r1) (Nat.mul 2 (mulD K x x))
def dblS (x y : Nat) : Nat := Nat.sub (Nat.mul 2 (mulD K x y)) K.b1
def horner (t : Nat) (l : List Nat) (last : Nat) : Nat := @List.rec Nat (fun _ => Nat) last (fun C _ ih => subMul K C t ih) l
def powersU (one zero c3 s3 : Nat) : Pw :=
  (fun d s : Nat => Pw.mk [one, c3, d, Nat.sub (Nat.add (mulD K d c3) K.b1) (mulD K s s3), dblC K s]
      [zero, s3, s, Nat.sub (Nat.add (mulD K d s3) (mulD K s c3)) K.b1, dblS K s d]) (dblC K s3) (dblS K s3 c3)
def dbl3 (one zero c0 s0 : Nat) : Pw :=
  (fun c1 s1 : Nat => (fun c2 s2 : Nat => powersU K one zero (dblC K s2) (dblS K s2 c2)) (dblC K s1) (dblS K s1 c1)) (dblC K s0) (dblS K s0 c0)
def powers (cs sn : List Nat) (cl sl one zero : Nat) (w : Nat) : Pw :=
  (fun t : Nat => dbl3 K one zero (horner K t cs cl) (mulD K w (horner K t sn sl))) (mulD K w w)
structure Wave where
  q : Nat
  up : Bool
def spreadQ (y : Nat) : Nat := Nat.add (Nat.land (Nat.mul y K.r45) K.m46) K.topQ
def cutE (P : Nat) : Nat := Nat.land (Nat.shiftRight P K.shE) K.m47E
def eChunk (up : Bool) (xr xi yr yi : Nat) : Pr :=
  @Bool.rec (fun _ => Pr)
    (Pr.mk (cutE K (Nat.add (Nat.add K.kpE (Nat.mul xr yr)) (Nat.mul xi yi))) (cutE K (Nat.sub (Nat.add K.kpE (Nat.mul xi yr)) (Nat.mul xr yi))))
    (Pr.mk (cutE K (Nat.sub (Nat.add K.kpE (Nat.mul xr yr)) (Nat.mul xi yi))) (cutE K (Nat.add (Nat.add K.kpE (Nat.mul xi yr)) (Nat.mul xr yi)))) up
def eTable (groups : List (List Wave)) (pw : List Pw) : List (List (List Pr)) :=
  (fun xs ys : List Pw => zipL (fun (p : Nat) (g : List Wave) => (fun x : List Pr => mapL (fun w : Wave =>
      zipL (fun (a : Pr) (y : Pw) => eChunk K w.up a.re a.im (nthL 0 y.re w.q) (nthL 0 y.im w.q)) x ys) g)
    (mapL (fun y : Pw => Pr.mk (Nat.add (nthL 0 y.re p) K.topD) (Nat.add (nthL 0 y.im p) K.topD)) xs)) (iota 0 5) groups)
    (rotL pw K.nc3) (mapL (fun y : Pw => Pw.mk (mapL (spreadQ K) y.re) (mapL (spreadQ K) y.im)) pw)
def wChunks (sinT cosT x1 x2 : Nat) : List Nat :=
  (fun v : Nat => mapL (fun z : Nat => Nat.land (Nat.shiftRight v (Nat.mul K.fc z)) K.mc) (iota 0 K.nc))
    (Nat.land (Nat.shiftRight (Nat.sub (Nat.add K.kU (Nat.add (Nat.mul x1 sinT) (Nat.mul x2 cosT))) (Nat.mul (Nat.mul (Nat.add x1 x2) (Nat.pow 2 K.su)) K.rn)) (Nat.succ K.su)) K.mU)
def turnE (rot : Nat) (es : List Pr) : List Pr :=
  (fun q lo hi m : Nat => (fun f : Nat → Nat → Nat => zipL (fun a b : Pr => Pr.mk (f a.re b.re) (f a.im b.im)) (rotL es q) (rotL es (Nat.succ q)))
      (fun a b : Nat => Nat.add (Nat.add (Nat.shiftRight a lo) (Nat.shiftLeft (Nat.land b m) hi)) K.topE))
    (Nat.div rot K.c) (Nat.mul K.s47 (Nat.mod rot K.c)) (Nat.mul K.s47 (Nat.sub K.c (Nat.mod rot K.c))) (Nat.sub (Nat.pow 2 (Nat.mul K.s47 (Nat.mod rot K.c))) 1)
structure Node where
  r : Nat
  s : Nat
  w : Nat
structure Corner where
  pos : List Node
  neg : List Node
  e : Nat
  rot : Nat
def nodeAt (i w : Nat) : Node :=
  (fun i : Nat => Node.mk (Nat.mod i K.mm) (Nat.mul K.FF (Nat.div i K.mm)) w) (Nat.mod i K.nn)
def interp (β : Nat) : List Node × List Node :=
  (fun i t D : Nat => (fun u0 u3 u2 : Nat =>
      Prod.mk [nodeAt K (Nat.add i K.nn) (Nat.sub (Nat.add (Nat.add (Nat.pow 2 K.sw) u0) u3) u2), nodeAt K (Nat.succ (Nat.add i K.nn)) u2]
        [nodeAt K (Nat.sub (Nat.add i K.nn) 1) u0, nodeAt K (Nat.add (Nat.add i K.nn) 2) u3])
    (Nat.succ (Nat.div (Nat.mul (Nat.mul t (Nat.sub D t)) (Nat.sub (Nat.mul 2 D) t)) K.w6)) (Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add D t) t) (Nat.sub D t)) K.w6))
    (Nat.div (Nat.mul (Nat.mul (Nat.add D t) t) (Nat.sub (Nat.mul 2 D) t)) K.w2))
    (Nat.shiftRight β K.tau) (Nat.mod β (Nat.pow 2 K.tau)) (Nat.pow 2 K.tau)
def cornerOf (pos Al Bl Ac Bc e : Nat) : Corner :=
  (fun l r : Nat => (fun p1 p2 p3 p4 : List Node × List Node =>
      Corner.mk (appL p1.1 (appL p2.1 (appL p3.2 p4.2))) (appL p1.2 (appL p2.2 (appL p3.1 p4.1))) e (Nat.div pos K.st))
    (interp K (Nat.add l Bl)) (interp K (Nat.sub l Bl)) (interp K (Nat.add r Bc)) (interp K (Nat.sub r Bc)))
    (Nat.shiftLeft (Nat.add (Nat.add pos Al) 3145728) K.ff) (Nat.shiftLeft (Nat.sub (Nat.add pos 9437184) Ac) K.ff)
abbrev Circ := List (List (List Pr))
def twice (T : Circ) : Circ :=
  mapL (fun a : List (List Pr) => mapL (fun b : List Pr => mapL (fun x : Pr => Pr.mk (Nat.add x.re (Nat.shiftLeft x.re K.fn)) (Nat.add x.im (Nat.shiftLeft x.im K.fn))) b) a) T
def nodeSum (T : Circ) (groups : List (List Wave)) (l : List Node) : List (List Pr) :=
  @List.rec Node (fun _ => List (List Pr)) (mapL (fun g : List Wave => mapL (fun _ : Wave => Pr.mk 0 0) g) groups)
    (fun nd _ ih => zipL (fun (a b : List Pr) => zipL (fun (x y : Pr) => Pr.mk (Nat.add (Nat.mul nd.w (Nat.shiftRight x.re nd.s)) y.re)
      (Nat.add (Nat.mul nd.w (Nat.shiftRight x.im nd.s)) y.im)) a b) (nthL List.nil T nd.r) ih) l
def cutG (p q : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.sub (Nat.add p K.gk) q) K.sw) K.mG
def cornerG (T : Circ) (groups : List (List Wave)) (C : Corner) : List (List Pr) :=
  zipL (fun (a b : List Pr) => zipL (fun (x y : Pr) => Pr.mk (cutG K x.re y.re) (cutG K x.im y.im)) a b) (nodeSum T groups C.pos) (nodeSum T groups C.neg)
structure Tr where
  re : Nat
  ng : Nat
  im : Nat
def addT (a b : Tr) : Tr := Tr.mk (Nat.add a.re b.re) (Nat.add a.ng b.ng) (Nat.add a.im b.im)
def chunkG (x z : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight x (Nat.mul K.fc z)) K.mc) K.topG
def prodC (g : Pr) (es : List Pr) : List Tr :=
  zipL (fun (z : Nat) (E : Pr) => (fun a b : Nat => Tr.mk (Nat.mul a E.re) (Nat.mul b E.im) (Nat.add (Nat.mul a E.im) (Nat.mul b E.re))) (chunkG K g.re z) (chunkG K g.im z))
    (iota 0 K.nc) es
def cornerT (T : Circ) (groups : List (List Wave)) (Es : List (List (List (List Pr)))) (C : Corner) : List (List (List Tr)) :=
  zipL (fun (e : List (List Pr)) (g : List Pr) => zipL (fun (es : List Pr) (x : Pr) => prodC K x (turnE K C.rot es)) e g) (nthL List.nil Es C.e) (cornerG K T groups C)
def addC (a b : List (List (List Tr))) : List (List (List Tr)) :=
  zipL (fun (x y : List (List Tr)) => zipL (fun (u v : List Tr) => zipL addT u v) x y) a b
def cutX (t : Tr) : Pr :=
  Pr.mk (Nat.land (Nat.shiftRight (Nat.sub (Nat.add K.kpX t.re) t.ng) K.shX) K.m48X) (Nat.land (Nat.shiftRight (Nat.add K.kpX t.im) K.shX) K.m48X)
structure Trig where
  c : List Nat
  s : List Nat
  s' : List Nat
def rowS (tr : Trig) (w : Wave) : Nat := nthL 0 (@Bool.rec (fun _ => List Nat) tr.s tr.s' w.up) w.q
def rowS' (tr : Trig) (w : Wave) : Nat := nthL 0 (@Bool.rec (fun _ => List Nat) tr.s' tr.s w.up) w.q
def waveY (tr : Trig) (w : Wave) (xs : List Tr) : List Tr :=
  mapL (fun t : Tr => (fun x : Pr => Tr.mk (Nat.add (Nat.mul x.re (nthL 0 tr.c w.q)) (Nat.mul x.im (rowS tr w))) (Nat.add x.re x.im)
    (Nat.add (Nat.mul x.im (nthL 0 tr.c w.q)) (Nat.mul x.re (rowS' tr w)))) (cutX K t)) xs
def groupY (tr : Trig) (g : List Wave) (x : List (List Tr)) : Pr :=
  (fun l : List Pr => Pr.mk (catL K.w48 (appL (mapL Pr.re l) [Nat.land (nthL 0 (mapL Pr.re l) 0) K.m3])) (catL K.w48 (appL (mapL Pr.im l) [Nat.land (nthL 0 (mapL Pr.im l) 0) K.m3])))
    ((fun a b b' : Nat => mapL (fun t : Tr => (fun q : Nat => Pr.mk (Nat.sub (Nat.add t.re a) (Nat.add q b)) (Nat.sub (Nat.add t.im a) (Nat.add q b'))) (Nat.mul t.ng K.t48))
        (@List.rec (List Tr) (fun _ => List Tr) (copies (Tr.mk 0 0 0) K.nc) (fun u _ ih => zipL addT u ih) (zipL (waveY K tr) g x)))
      (Nat.mul K.rc (Nat.mul (Nat.add K.kY (Nat.mul (Nat.mul 2 (Nat.mul K.bX K.tt)) (sumL (mapL (fun _ : Wave => 1) g)))) K.r48))
      (Nat.mul K.rc (Nat.mul K.bX (sumL (mapL (fun w : Wave => Nat.add (nthL 0 tr.c w.q) (rowS tr w)) g))))
      (Nat.mul K.rc (Nat.mul K.bX (sumL (mapL (fun w : Wave => Nat.add (nthL 0 tr.c w.q) (rowS' tr w)) g)))))
structure XRow where
  a : List Nat
  b : List Nat
def quick (t1 t6 w : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.land (Nat.sub t1 w) (Nat.sub (Nat.add (Nat.add t6 w) (Nat.shiftRight w (Nat.mul 2 K.s48))) (Nat.mul 8 (Nat.shiftRight w K.s48)))) K.top) K.top
def full (t w : Nat) : Bool :=
  (fun w1 w2 w3 : Nat => (fun A S : Nat => (fun P1 P2 u v : Nat =>
    Nat.beq (Nat.land (Nat.land (Nat.land (Nat.sub (Nat.add K.topA (Nat.mul t K.rA)) w) (Nat.sub (Nat.add P1 w) (Nat.add (Nat.mul 6 A) u)))
        (Nat.land (Nat.sub (Nat.add P2 w) (Nat.add (Nat.mul 27 A) u)) (Nat.sub (Nat.add (Nat.add K.topA (Nat.mul (Nat.mul 16 t) K.rA)) S) (Nat.mul 9 A))))
      (Nat.land (Nat.land (Nat.sub (Nat.add P2 w3) (Nat.add (Nat.mul 27 A) v)) (Nat.sub (Nat.add P1 w3) (Nat.add (Nat.mul 6 A) v))) K.top)) K.top)
    (Nat.add (Nat.add K.topA (Nat.mul (Nat.mul 36 t) K.rA)) S) (Nat.add (Nat.add K.topA (Nat.mul (Nat.mul 72 t) K.rA)) (Nat.mul 4 S)) (Nat.mul 27 w1) (Nat.mul 27 w2))
    (Nat.add w1 w2) (Nat.add w w3)) (Nat.shiftRight w K.s48) (Nat.shiftRight w (Nat.mul 2 K.s48)) (Nat.shiftRight w (Nat.mul 3 K.s48))
def test (t t1 t6 w : Nat) : Bool := @Bool.rec (fun _ => Bool) (full K t w) true (quick K t1 t6 w)
def testX (t t1 t6 Wr Wi : Nat) (Y : List Pr) (x : XRow) : Bool :=
  (fun C S ka kb : Nat =>
    @Bool.rec (fun _ => Bool) false
      (test K t t1 t6 (Nat.sub (Nat.add (Nat.add C S) (Nat.mul (Nat.sub (Nat.add K.k0 (Nat.mul 10 (Nat.mul K.kY K.tt))) (Nat.add ka kb)) K.rA))
        (Nat.add (Nat.add Wr Wi) (Nat.mul (Nat.sub (Nat.add ka kb) (Nat.add K.k0 (Nat.mul 10 (Nat.mul K.kY K.tt)))) K.rA))))
      (test K t t1 t6 (Nat.sub (Nat.add (Nat.add C Wi) (Nat.mul (Nat.sub (Nat.add K.k0 kb) ka) K.rA)) (Nat.add (Nat.add S Wr) (Nat.mul (Nat.sub ka (Nat.add K.k0 kb)) K.rA)))))
    (sumL (zipL (fun (a : Nat) (y : Pr) => Nat.mul a y.re) x.a Y)) (sumL (zipL (fun (b : Nat) (y : Pr) => Nat.mul b y.im) x.b Y))
    (Nat.mul K.kY (sumL x.a)) (Nat.mul K.kY (sumL x.b))
structure Off where
  f : Nat
  x1 : Nat
  x2 : Nat
structure Shape where
  b1 : Nat
  b2 : Nat
  B1 : Nat
  B2 : Nat
  B3 : Nat
  e2 : Nat
  e3 : Nat
  t : Nat
def corners (a : Nat) (s : Shape) : List Corner :=
  (fun A1 A2 : Nat => (fun A3 : Nat =>
      [cornerOf K 0 A3 s.B3 A2 s.B2 0, cornerOf K (Nat.mod (Nat.mul 2 A3) 12582912) A1 s.B1 A3 s.B3 s.e2,
        cornerOf K (Nat.mod (Nat.mul 2 (Nat.add A3 A1)) 12582912) A2 s.B2 A1 s.B1 s.e3]) (Nat.sub 6291456 (Nat.add A1 A2)))
    (Nat.add (Nat.add 1048576 a) s.b1) (Nat.add (Nat.add 1048576 a) s.b2)
def offsOK (a : Nat) (offs : List Off) (s : Shape) : Bool :=
  (fun f : Nat → Nat => @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (Nat.beq (f s.e3) (Nat.mod (Nat.sub 12582912 (Nat.mul 2 (Nat.add (Nat.add 1048576 a) s.b2))) K.st))
      (Nat.beq (f s.e2) (Nat.mod (Nat.mul 2 (Nat.sub 6291456 (Nat.add (Nat.add (Nat.add 1048576 a) s.b1) (Nat.add (Nat.add 1048576 a) s.b2)))) K.st))) (Nat.beq (f 0) 0))
    (fun e : Nat => Off.f (nthL (Off.mk 1 0 0) offs e))
structure Group where
  a : Nat
  offs : List Off
  shapes : List Shape
def shapeOK (T : Circ) (groups : List (List Wave)) (tr : Trig) (xs : List XRow) (a : Nat) (offs : List Off) (Es : List (List (List (List Pr)))) (s : Shape) : Bool :=
  @Bool.rec (fun _ => Bool) false
    ((fun Y : List Pr => allL (testX K s.t (Nat.add K.topA (Nat.mul s.t K.rA)) (Nat.add K.topA (Nat.mul (Nat.mul 6 s.t) K.rA))
        (Nat.mul K.tt (sumL (mapL Pr.re Y))) (Nat.mul K.tt (sumL (mapL Pr.im Y))) Y) xs)
      (zipL (groupY K tr) groups ((fun c : List (List (List (List Tr))) => addC (nthL List.nil c 0) (addC (nthL List.nil c 1) (nthL List.nil c 2)))
        (mapL (cornerT K T groups Es) (corners K a s)))))
    (offsOK K a offs s)
structure Glob where
  sinT : Nat
  cosT : Nat
  cs : List Nat
  sn : List Nat
  cl : Nat
  sl : Nat
  one : Nat
  zero : Nat
  tr : Trig
  groups : List (List Wave)
def groupOK (G : Glob) (T : Circ) (xs : List XRow) (g : Group) : Bool :=
  (fun (T2 : Circ) (Es : List (List (List (List Pr)))) => allL (shapeOK K T2 G.groups G.tr xs g.a g.offs Es) g.shapes) (twice K T)
    (mapL (fun o : Off => eTable K G.groups (mapL (powers K G.cs G.sn G.cl G.sl G.one G.zero) (wChunks K G.sinT G.cosT o.x1 o.x2))) g.offs)
end E99Hoop.PairCert
end

section -- E99Hoop.Dens.Defs
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
abbrev Pl := EuclideanSpace ℝ (Fin 2)
noncomputable def divg (P : Pl → Pl) (x : Pl) : ℝ :=
  ∑ k : Fin 2, (fderiv ℝ P x (EuclideanSpace.single k 1)) k
structure IsPartition {ι : Type*} (G : Set Pl) (E : ι → Set Pl) : Prop where
  meas : ∀ i, MeasurableSet (E i)
  disj : Pairwise (Function.onFun Disjoint E)
  sub : ∀ i, E i ⊆ G
  cover : volume (G \ ⋃ i, E i) = 0
def Iso {ι : Type*} (G : Set Pl) (m : Measure Pl) (E : ι → Set Pl) (C : ℝ) : Prop :=
  ∀ x : Pl, ∀ r : ℝ, 0 < r → closedBall x (2 * r) ⊆ G →
    ∃ i, volume.real (ball x r \ E i) ≤ C * m.real (closedBall x (2 * r)) ^ 2
def FillsHalf (E : Set Pl) (x u : Pl) : Prop :=
  Tendsto (fun r : ℝ => volume.real ({z ∈ ball x r | 0 < inner ℝ (z - x) u} \ E) / r ^ 2) (𝓝[>] 0) (𝓝 0)
structure FlatAt (m : Measure Pl) (x g : Pl) : Prop where
  dens : Tendsto (fun r : ℝ => m.real (closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 (1 / ‖g‖))
  off : ∀ h : ℝ, 0 < h →
    Tendsto (fun r : ℝ => m.real {z ∈ closedBall x r | h * r ≤ |inner ℝ (z - x) (‖g‖⁻¹ • g)|} / r) (𝓝[>] 0) (𝓝 0)
lemma volume_real_ball (x : Pl) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm, Real.pi_pos.le]
lemma volume_real_closedBall (x : Pl) {r : ℝ} (hr : 0 ≤ r) : volume.real (closedBall x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm, Real.pi_pos.le]
lemma measurable_mass (m : Measure Pl) [IsFiniteMeasure m] (r : ℝ) : Measurable fun x => m (closedBall x r) := by
  have h : MeasurableSet {p : Pl × Pl | dist p.2 p.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact measurable_measure_prodMk_left h
lemma ae_mass_div_tendsto_zero (m : Measure Pl) [IsFiniteMeasure m] :
    ∀ᵐ x ∂(volume : Measure Pl), Tendsto (fun r : ℝ => m.real (closedBall x r) / r) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv m (volume : Measure Pl), Measure.rnDeriv_lt_top m volume] with x hx hfin
  have h1 := (ENNReal.tendsto_toReal hfin.ne).comp hx
  have h2 : Tendsto (fun r : ℝ => Real.pi * r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => Real.pi * r) (𝓝 0) (𝓝 (Real.pi * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have hv := volume_real_closedBall x hr.le
  rw [measureReal_def] at hv
  simp only [Function.comp_apply, ENNReal.toReal_div, hv, measureReal_def]
  have := Real.pi_pos
  field_simp
end E99Hoop.Dens
end
