module

public import EHP.RealRootCountStability
public import EHP.RealRootPersistence

@[expose] public section

noncomputable section

open Polynomial Filter Set Metric
open scoped Topology Classical

namespace EHP

def realRootsIn (p : ℝ[X]) (K : Set ℝ) : Finset ℝ :=
  p.roots.toFinset.filter (fun x => x ∈ K)

theorem mem_realRootsIn (p : ℝ[X]) (hp : p ≠ 0) (K : Set ℝ) (x : ℝ) :
    x ∈ realRootsIn p K ↔ p.eval x = 0 ∧ x ∈ K := by
  simp only [realRootsIn, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot]

/-- Roots outside the compact clipping set are irrelevant; the leading
coefficient is allowed to vanish in the limit. -/
theorem eventually_realRootsIn_card_le
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hsimple : ∀ x ∈ K, p.eval x = 0 → p.derivative.eval x ≠ 0) :
    ∀ᶠ k in atTop, (realRootsIn (P k) K).card ≤ (realRootsIn p K).card := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, (realRootsIn p K).card < (realRootsIn (P k) K).card := by
    simpa only [Filter.Frequently, not_lt] using hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  let m := (realRootsIn p K).card + 1
  have hex (k : ℕ) : ∃ f : Fin m ↪ ℝ, range f ⊆ realRootsIn (P (φ k)) K := by
    apply Function.Embedding.exists_of_card_le_finset
    simp only [Fintype.card_fin]
    exact hbad k
  choose f hf using hex
  have hzero (k : ℕ) (i : Fin m) : (P (φ k)).eval (f k i) = 0 :=
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hf k ⟨i, rfl⟩)).1)
  have hKin (k : ℕ) (i : Fin m) : f k i ∈ K :=
    (Finset.mem_filter.mp (hf k ⟨i, rfl⟩)).2
  obtain ⟨B, hB, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hmem (k : ℕ) : (fun i : Fin m => f k i) ∈ closedBall 0 B := by
    rw [mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hB.le).mpr (fun i => hbound _ (hKin k i))
  obtain ⟨v, _, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) B).tendsto_subseq hmem
  have hlimi (i : Fin m) : Tendsto (fun k => f (ψ k) i) atTop (𝓝 (v i)) :=
    (continuous_apply i).tendsto v |>.comp hlim
  have hvK (i : Fin m) : v i ∈ K :=
    hK.isClosed.mem_of_tendsto (hlimi i) (Eventually.of_forall (fun k => hKin (ψ k) i))
  have hcoeff (j : ℕ) : Tendsto (fun k => (P (φ (ψ k))).coeff j) atTop
      (𝓝 (p.coeff j)) := (hc j).comp (hφ.comp hψ).tendsto_atTop
  have hvroot (i : Fin m) : p.eval (v i) = 0 := by
    have H := tendsto_real_eval_of_coeff_tendsto (fun k => P (φ (ψ k))) p d
      (fun k => hP _) hp hcoeff (fun k => f (ψ k) i) (v i) (hlimi i)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := (0 : ℝ))))
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hcoll := derivative_zero_of_colliding_real_roots
      (fun k => P (φ (ψ k))) p d (fun k => hP _) hp hcoeff
      (fun k => f (ψ k) i) (fun k => f (ψ k) j) (v i)
      (hlimi i) (by simpa only [hij] using hlimi j)
      (fun k => ⟨hzero (ψ k) i, hzero (ψ k) j⟩)
      (fun k he => hne ((f (ψ k)).injective he))
    exact hsimple (v i) (hvK i) (hvroot i) hcoll
  let g : Fin m → realRootsIn p K :=
    fun i => ⟨v i, (mem_realRootsIn p hp0 K (v i)).mpr ⟨hvroot i, hvK i⟩⟩
  have hgi : Function.Injective g := by
    intro i j he
    exact hinj (congrArg Subtype.val he)
  have hcard := Fintype.card_le_of_injective g hgi
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  dsimp [m] at hcard
  omega

/-- On a compact set with no limiting zero on its boundary, the number
of real intersections eventually stabilizes exactly. -/
theorem eventually_realRootsIn_card_eq
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hsimple : ∀ x ∈ K, p.eval x = 0 → p.derivative.eval x ≠ 0)
    (hinterior : ∀ x ∈ K, p.eval x = 0 → x ∈ interior K) :
    ∀ᶠ k in atTop, (realRootsIn (P k) K).card = (realRootsIn p K).card := by
  have hle := eventually_realRootsIn_card_le P p d hP hp hp0 hc K hK hsimple
  have hge := eventually_real_root_count_in_open_le P p d hP hp hc (realRootsIn p K)
    (fun r hr => by
      obtain ⟨hzero, hmem⟩ := (mem_realRootsIn p hp0 K r).mp hr
      exact ⟨hzero, hsimple r hmem hzero⟩) (interior K) isOpen_interior
    (by
      intro r hr
      obtain ⟨hzero, hmem⟩ := (mem_realRootsIn p hp0 K r).mp hr
      exact hinterior r hmem hzero)
  filter_upwards [hle, hge] with k hk hk'
  apply Nat.le_antisymm hk
  apply hk'.trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxroot, hxint⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxroot, interior_subset hxint⟩

end EHP
