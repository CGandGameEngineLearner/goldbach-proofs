import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.ApproxGerm

namespace PRank
noncomputable section
open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain

namespace Approx
open Filter Topology Polynomial

variable {D : Type} [NormedField D] [IsAlgClosed D]

lemma little_root {p : D[X]} {x : D} {ε : ℝ} (hε : 0 < ε)
    (h : ‖p.eval x‖ < ‖p.leadingCoeff‖ * ε ^ p.natDegree) :
    ∃ y ∈ p.roots, ‖x-y‖ < ε := by
  by_contra! he
  have h1 := Multiset.prod_map_le_prod_map₀ (fun _ => ε) (fun y : D => ‖x-y‖)
    (fun _ _ => hε.le) he
  have h2 := IsAlgClosed.splits p
  have heq : ‖(p.roots.map fun y => x-y).prod‖ = (p.roots.map fun y => ‖x-y‖).prod := by
    exact (p.roots.prod_hom' (NormedField.toMulRingNorm D) (fun y => x-y)).symm
  rw [Multiset.map_const',Multiset.prod_replicate,← h2.natDegree_eq_card_roots] at h1
  rw [h2.eval_eq_prod_roots,norm_mul,heq] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

namespace Sample
variable {A : Type} [CommRing A] (s : Sample A D)

lemma near_root (p : A[X]) (hp : p ≠ 0) {x : D} (hx : p.eval₂ s.incl x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in u, ∃ y ∈ (p.map (s.atN n)).roots, ‖x-y‖ < ε := by
  have he := s.eval_limit p (tendsto_const_nhds (x:=x))
  rw [hx] at he
  have hf := (s.limits p.leadingCoeff).norm.mul_const (ε ^ p.natDegree)
  have hn := (map_ne_zero_iff s.incl s.inj).mpr (leadingCoeff_ne_zero.mpr hp)
  have hl : ‖(0:D)‖ < ‖s.incl p.leadingCoeff‖ * ε ^ p.natDegree := by
    rw [norm_zero];exact mul_pos (norm_pos_iff.mpr hn) (pow_pos hε _)
  filter_upwards [he.norm.eventually_lt hf hl,
    (s.limits p.leadingCoeff).eventually (eventually_ne_nhds hn)] with n h hn'
  apply little_root hε
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hn',natDegree_map_of_leadingCoeff_ne_zero _ hn',
    eval_map]
  exact h

lemma realize {F : Type} [Field F] [IsAlgClosed F] (i : F →+* D)
    (hf : ∀ n, ∃ g : A →+* F, s.atN n = i.comp g)
    {x : D} (hx : ∃ p : A[X], p ≠ 0 ∧ p.eval₂ s.incl x = 0) :
    ∃ f : ℕ → F, s.Near (fun n => i (f n)) x := by
  obtain ⟨p,hp,hx⟩ := hx
  let g (n : ℕ) := p.map (s.atN n)
  have hmin (n : ℕ) : ∃ z : F, ∀ y ∈ (g n).roots,
      i z ∈ (g n).roots ∧ ‖x-i z‖ ≤ ‖x-y‖ := by
    by_cases he : (g n).roots.toFinset.Nonempty
    · obtain ⟨t,ht,hb⟩ := Finset.exists_min_image _ (fun y => ‖x-y‖) he
      have hh := Multiset.mem_toFinset.mp ht
      obtain ⟨r,hr⟩ := hf n
      have hg : g n = (p.map r).map i := by rw [Polynomial.map_map,← hr]
      have hz : p.map r ≠ 0 := by
        intro hz
        rw [hg,hz,Polynomial.map_zero,roots_zero] at hh
        simp at hh
      obtain ⟨z,hz'⟩ := (IsAlgClosed.splits (p.map r)).mem_range_of_isRoot hz
        (i:=i) ((mem_roots (map_ne_zero hz)).mp (hg ▸ hh))
      exact ⟨z,fun y hy => by rw [hz'];exact ⟨hh,hb y (Multiset.mem_toFinset.mpr hy)⟩⟩
    exact ⟨0,fun y hy => (he ⟨y,Multiset.mem_toFinset.mpr hy⟩).elim⟩
  choose f h using hmin
  refine ⟨f,s.alg_iff.mpr ⟨p,hp,?_⟩,?_⟩
  · filter_upwards [s.near_root p hp hx zero_lt_one] with n hn
    obtain ⟨y,hy,_⟩ := hn
    rw [eval₂_eq_eval_map]
    exact (mem_roots (ne_zero_of_mem_roots hy)).mp (h n y hy).1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [s.near_root p hp hx hε] with n hn
  obtain ⟨y,hy,he⟩ := hn
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt (h n y hy).2 he
end Sample

end Approx

end
end PRank
