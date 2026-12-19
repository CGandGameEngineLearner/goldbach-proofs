module

public import EHP.ClippedRealRootStability

@[expose] public section

noncomputable section

open Polynomial Filter Set Metric
open scoped Topology Classical

namespace EHP

/-- A moving clipping inequality has the same sign as its limit at the
moving roots, provided no limiting root lies on the clipping boundary. -/
theorem eventually_same_sign_at_roots
    (P G : ℕ → ℝ[X]) (p g : ℝ[X]) (d e : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hG : ∀ k, (G k).natDegree ≤ e) (hg : g.natDegree ≤ e)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (hgc : ∀ j, Tendsto (fun k => (G k).coeff j) atTop (𝓝 (g.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hboundary : ∀ x ∈ K, p.eval x = 0 → g.eval x ≠ 0) :
    ∀ᶠ k in atTop, ∀ x ∈ K, (P k).eval x = 0 →
      (0 ≤ (G k).eval x ↔ 0 ≤ g.eval x) := by
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, ∃ x ∈ K, (P k).eval x = 0 ∧
      ¬ (0 ≤ (G k).eval x ↔ 0 ≤ g.eval x) := by
    simpa only [Filter.Frequently, not_exists, not_and, not_not] using hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  choose x hx hz hsign using hbad
  obtain ⟨a, haK, ψ, hψ, hlim⟩ := hK.tendsto_subseq hx
  have hcoeff (j : ℕ) : Tendsto (fun k => (P (φ (ψ k))).coeff j) atTop
      (𝓝 (p.coeff j)) := (hc j).comp (hφ.comp hψ).tendsto_atTop
  have hroot : p.eval a = 0 := by
    have H := tendsto_real_eval_of_coeff_tendsto (fun k => P (φ (ψ k))) p d
      (fun k => hP _) hp hcoeff (fun k => x (ψ k)) a hlim
    exact tendsto_nhds_unique H (by simpa only [hz] using
      (tendsto_const_nhds (x := (0 : ℝ))))
  have hGlim := tendsto_real_eval_of_coeff_tendsto (fun k => G (φ (ψ k))) g e
    (fun k => hG _) hg (fun j => (hgc j).comp (hφ.comp hψ).tendsto_atTop)
    (fun k => x (ψ k)) a hlim
  have hglim : Tendsto (fun k => g.eval (x (ψ k))) atTop (𝓝 (g.eval a)) :=
    g.continuous.continuousAt.tendsto.comp hlim
  have hevent : ∀ᶠ k in atTop,
      (0 ≤ (G (φ (ψ k))).eval (x (ψ k)) ↔ 0 ≤ g.eval (x (ψ k))) := by
    rcases lt_or_gt_of_ne (hboundary a haK hroot) with hneg | hpos
    · filter_upwards [hGlim.eventually (Iio_mem_nhds hneg),
        hglim.eventually (Iio_mem_nhds hneg)] with k hk hk'
      exact iff_of_false (not_le_of_gt hk) (not_le_of_gt hk')
    · filter_upwards [hGlim.eventually (Ioi_mem_nhds hpos),
        hglim.eventually (Ioi_mem_nhds hpos)] with k hk hk'
      exact iff_of_true hk.le hk'.le
  obtain ⟨k, hk⟩ := hevent.exists
  exact hsign (ψ k) hk

/-- Exact stability of real roots inside a moving polynomial cutoff.
The degree of the defining polynomial may drop at the limit. -/
theorem eventually_clipped_real_root_count_eq
    (P G : ℕ → ℝ[X]) (p g : ℝ[X]) (d e : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hG : ∀ k, (G k).natDegree ≤ e) (hg : g.natDegree ≤ e)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (hgc : ∀ j, Tendsto (fun k => (G k).coeff j) atTop (𝓝 (g.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hsimple : ∀ x ∈ K, p.eval x = 0 → p.derivative.eval x ≠ 0)
    (hinterior : ∀ x ∈ K, p.eval x = 0 → 0 ≤ g.eval x → x ∈ interior K)
    (hboundary : ∀ x ∈ K, p.eval x = 0 → g.eval x ≠ 0) :
    ∀ᶠ k in atTop,
      ((P k).roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ (G k).eval x)).card =
        (p.roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ g.eval x)).card := by
  let S := K ∩ g.eval ⁻¹' Ici 0
  have hS : IsCompact S := hK.inter_right (isClosed_Ici.preimage g.continuous)
  have hstab := eventually_realRootsIn_card_eq P p d hP hp hp0 hc S hS
    (fun x hx hz => hsimple x hx.1 hz) (fun x hx hz => by
      have hpos : 0 < g.eval x := lt_of_le_of_ne hx.2 (Ne.symm (hboundary x hx.1 hz))
      have hnb : S ∈ 𝓝 x := inter_mem
        (mem_interior_iff_mem_nhds.mp (hinterior x hx.1 hz hx.2))
        (g.continuous.continuousAt.preimage_mem_nhds (Ici_mem_nhds hpos))
      exact mem_interior_iff_mem_nhds.mpr hnb)
  have hsign := eventually_same_sign_at_roots P G p g d e hP hp hG hg hc hgc K hK hboundary
  filter_upwards [hstab, hsign] with k hk hks
  have heq : (P k).roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ (G k).eval x) =
      realRootsIn (P k) S := by
    ext x
    simp only [Finset.mem_filter, realRootsIn, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ici, S]
    constructor
    · rintro ⟨hx, hxK, hxg⟩
      exact ⟨hx, hxK, (hks x hxK (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))).mp hxg⟩
    · rintro ⟨hx, hxK, hxg⟩
      exact ⟨hx, hxK, (hks x hxK (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))).mpr hxg⟩
  rw [heq, hk]
  simp only [realRootsIn, S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]

end EHP
