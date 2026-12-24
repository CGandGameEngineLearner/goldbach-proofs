import Mathlib
import Conjectures.QuantumProblems.BmvWordLower.Defs
import Conjectures.QuantumProblems.BmvWordLower.PinchingCore

/-!
Construction of the planar pinching measure `PinchingData` for Hermitian matrices
(Dinh--Le--Vuong, arXiv:2610.31851; Saturnboots 2026 Appendix A).
-/

open scoped ComplexOrder Matrix BigOperators Classical
open MeasureTheory Filter Topology Polynomial Complex

noncomputable section
namespace Conjectures.QuantumProblems.BmvWordLower
namespace PinchingInternal

/-! ### Section 3b: Conjugate Symmetry, Continuity, and Boundary / Pole / Infinity Limits -/

lemma resProd_charpoly_conj_symm {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d} (hS : S.IsHermitian)
    (a : ℝ) :
    (resProd a_vec S (a : ℂ)).charpoly.map (starRingEnd ℂ) =
      (resProd a_vec S (a : ℂ)).charpoly := by
  set D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => ((a : ℂ) - (a_vec i : ℂ))⁻¹)
  have hD_herm : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h
      simp [RCLike.star_def]
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  have h1 : ((resProd a_vec S (a : ℂ))ᴴ).charpoly =
      (resProd a_vec S (a : ℂ)).charpoly.map (starRingEnd ℂ) := by
    have hct : (resProd a_vec S (a : ℂ))ᴴ =
        (resProd a_vec S (a : ℂ))ᵀ.map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hct, Matrix.charpoly_map, Matrix.charpoly_transpose]
  have h2 : ((resProd a_vec S (a : ℂ))ᴴ).charpoly = (resProd a_vec S (a : ℂ)).charpoly := by
    have hmul : (resProd a_vec S (a : ℂ))ᴴ = D * S := by
      unfold resProd
      rw [Matrix.conjTranspose_mul, hD_herm, hS.eq]
    rw [hmul, Matrix.charpoly_mul_comm]
    rfl
  exact h1.symm.trans h2

lemma multiset_roots_conj_symm {p : ℂ[X]} (hp : p.map (starRingEnd ℂ) = p) :
    p.roots.map (starRingEnd ℂ) = p.roots := by
  have hcard : p.roots.card = p.natDegree := monic_roots_card p
  have hmap := Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective hcard
  rw [hp] at hmap
  exact hmap

lemma multiset_neg_im_sum_eq_half_abs_im (s : Multiset ℂ)
    (hs : s.map (starRingEnd ℂ) = s) :
    -(s.filter (fun w => w.im < 0)).sum.im =
      (1 / 2 : ℝ) * (s.map (fun w => |w.im|)).sum := by
  have hsplit : ∀ t : Multiset ℂ,
      (t.map (fun w => |w.im|)).sum =
        -(t.filter (fun w => w.im < 0)).sum.im + (t.filter (fun w => 0 < w.im)).sum.im := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rcases lt_trichotomy w.im 0 with hlt | heq | hgt
      · have hnot : ¬ (0 < w.im) := not_lt.mpr hlt.le
        rw [Multiset.filter_cons_of_pos (p := fun z : ℂ => z.im < 0) t hlt,
          Multiset.filter_cons_of_neg (p := fun z : ℂ => 0 < z.im) t hnot,
          Multiset.sum_cons, Complex.add_im, abs_of_neg hlt, ih]
        ring
      · have h1 : ¬ (w.im < 0) := by linarith
        have h2 : ¬ (0 < w.im) := by linarith
        rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => z.im < 0) t h1,
          Multiset.filter_cons_of_neg (p := fun z : ℂ => 0 < z.im) t h2, heq, abs_zero,
          zero_add, ih]
      · have hnot : ¬ (w.im < 0) := not_lt.mpr hgt.le
        rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => z.im < 0) t hnot,
          Multiset.filter_cons_of_pos (p := fun z : ℂ => 0 < z.im) t hgt,
          Multiset.sum_cons, Complex.add_im, abs_of_pos hgt, ih]
        ring
  have hconj_filt : (s.filter (fun w => 0 < w.im)).map (starRingEnd ℂ) =
      s.filter (fun w => w.im < 0) := by
    have h1 : (s.map (starRingEnd ℂ)).filter (fun w : ℂ => w.im < 0) =
        (s.filter (fun w : ℂ => (starRingEnd ℂ w).im < 0)).map (starRingEnd ℂ) :=
      Multiset.filter_map (fun w : ℂ => w.im < 0) (starRingEnd ℂ) s
    rw [hs] at h1
    rw [h1]
    congr 1
    refine Multiset.filter_congr fun w _ => ?_
    simp
  have him_conj : ∀ t : Multiset ℂ, (t.map (starRingEnd ℂ)).sum.im = -t.sum.im := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im, Complex.conj_im, ih]
      ring
  have heq_pos_neg : (s.filter (fun w => 0 < w.im)).sum.im =
      -(s.filter (fun w => w.im < 0)).sum.im := by
    have h := congrArg (fun t : Multiset ℂ => t.sum.im) hconj_filt
    rw [him_conj] at h
    linarith
  have hsp := hsplit s
  linarith

lemma multiset_sum_eq_sum_ball_filter {α : Type*} [AddCommMonoid α]
    (t : Multiset ℂ) (S : Finset ℂ) (ρ : ℝ) (g : ℂ → α)
    (hdisj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ → Disjoint (Metric.ball r₁ ρ) (Metric.ball r₂ ρ))
    (hcov : ∀ w ∈ t, ∃ r ∈ S, w ∈ Metric.ball r ρ) :
    (t.map g).sum = ∑ r ∈ S, ((t.filter (fun w => w ∈ Metric.ball r ρ)).map g).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons w t ih =>
    have hw := hcov w (Multiset.mem_cons_self w t)
    have ht : ∀ x ∈ t, ∃ r ∈ S, x ∈ Metric.ball r ρ :=
      fun x hx => hcov x (Multiset.mem_cons_of_mem hx)
    rcases hw with ⟨r₀, hr₀, hwr₀⟩
    have huniq : ∀ r ∈ S, w ∈ Metric.ball r ρ ↔ r = r₀ := by
      intro r hr
      constructor
      · intro hwr
        by_contra hne
        exact Set.disjoint_left.mp (hdisj r hr r₀ hr₀ hne) hwr hwr₀
      · rintro rfl; exact hwr₀
    have hstep : ∀ r ∈ S,
        (((w ::ₘ t).filter (fun x => x ∈ Metric.ball r ρ)).map g).sum =
        ((t.filter (fun x => x ∈ Metric.ball r ρ)).map g).sum + if r = r₀ then g w else 0 := by
      intro r hr
      by_cases heq : r = r₀
      · subst heq
        rw [Multiset.filter_cons_of_pos _ hwr₀, Multiset.map_cons, Multiset.sum_cons]
        simp [add_comm]
      · have hnot : w ∉ Metric.ball r ρ := fun h => heq ((huniq r hr).mp h)
        rw [Multiset.filter_cons_of_neg _ hnot]
        simp [heq]
    rw [Multiset.map_cons, Multiset.sum_cons, ih ht, Finset.sum_congr rfl hstep,
      Finset.sum_add_distrib, Finset.sum_ite_eq' S r₀]
    simp [hr₀, add_comm]

lemma multiset_norm_sum_sub_const_le (t : Multiset ℂ) (r : ℂ) (ρ : ℝ)
    (ht : ∀ w ∈ t, dist w r < ρ) :
    ‖t.sum - (t.card : ℂ) * r‖ ≤ (t.card : ℝ) * ρ := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons w t ih =>
    have hw : ‖w - r‖ < ρ := by simpa [dist_eq_norm] using ht w (Multiset.mem_cons_self w t)
    have ht' : ∀ x ∈ t, dist x r < ρ := fun x hx => ht x (Multiset.mem_cons_of_mem hx)
    have hrew : (w ::ₘ t).sum - (((w ::ₘ t).card : ℂ) * r) =
        (w - r) + (t.sum - (t.card : ℂ) * r) := by
      simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [hrew, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    calc ‖(w - r) + (t.sum - (t.card : ℂ) * r)‖
        ≤ ‖w - r‖ + ‖t.sum - (t.card : ℂ) * r‖ := norm_add_le _ _
      _ ≤ ρ + (t.card : ℝ) * ρ := add_le_add hw.le (ih ht')
      _ = ((t.card : ℝ) + 1) * ρ := by ring

lemma abs_im_sum_close_of_roots_near (p q : ℂ[X]) (ρ : ℝ) (hρ : 0 < ρ)
    (hdisj : ∀ r₁ ∈ p.roots, ∀ r₂ ∈ p.roots, r₁ ≠ r₂ → 2 * ρ ≤ dist r₁ r₂)
    (hcount : ∀ r ∈ p.roots, (q.roots.filter (fun w => w ∈ Metric.ball r ρ)).card = p.roots.count r)
    (hcov : ∀ w ∈ q.roots, ∃ r ∈ p.roots, w ∈ Metric.ball r ρ) :
    |(q.roots.map fun w => |w.im|).sum - (p.roots.map fun r => |r.im|).sum| ≤
      (p.natDegree : ℝ) * ρ := by
  set S : Finset ℂ := p.roots.toFinset
  have hballs_disj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint (Metric.ball r₁ ρ) (Metric.ball r₂ ρ) := by
    intro r₁ h₁ r₂ h₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have d1 : dist w r₁ < ρ := Metric.mem_ball.mp hw₁
    have d2 : dist w r₂ < ρ := Metric.mem_ball.mp hw₂
    have d12 := hdisj r₁ (Multiset.mem_toFinset.mp h₁) r₂ (Multiset.mem_toFinset.mp h₂) hne
    linarith [dist_triangle_left r₁ r₂ w]
  have hq_part := multiset_sum_eq_sum_ball_filter q.roots S ρ (fun w => |w.im|) hballs_disj
    (fun w hw => by rcases hcov w hw with ⟨r, hr, hb⟩; exact ⟨r, Multiset.mem_toFinset.mpr hr, hb⟩)
  have hp_part : (p.roots.map fun r => |r.im|).sum =
      ∑ r ∈ S, (p.roots.count r : ℝ) * |r.im| := by
    have h1 := multiset_sum_eq_sum_ball_filter p.roots S ρ (fun r => |r.im|) hballs_disj
      (fun r hr => ⟨r, Multiset.mem_toFinset.mpr hr, Metric.mem_ball_self hρ⟩)
    rw [h1]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrp : r ∈ p.roots := Multiset.mem_toFinset.mp hr
    have hfilt : p.roots.filter (fun w => w ∈ Metric.ball r ρ) =
        Multiset.replicate (p.roots.count r) r := by
      have h2 : p.roots.filter (fun w => w ∈ Metric.ball r ρ) = p.roots.filter (fun w => r = w) := by
        refine Multiset.filter_congr fun w hw => ?_
        constructor
        · intro hb; by_contra hne
          linarith [Metric.mem_ball.mp hb, hdisj w hw r hrp (Ne.symm hne)]
        · rintro rfl; exact Metric.mem_ball_self hρ
      rw [h2, Multiset.filter_eq]
    rw [hfilt, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  rw [hq_part, hp_part, ← Finset.sum_sub_distrib]
  have hterm : ∀ r ∈ S,
      |(((q.roots.filter (fun w => w ∈ Metric.ball r ρ)).map fun w => |w.im|).sum -
        ((p.roots.count r : ℝ) * |r.im|))| ≤ (p.roots.count r : ℝ) * ρ := by
    intro r hr
    have hrp : r ∈ p.roots := Multiset.mem_toFinset.mp hr
    set t := q.roots.filter (fun w => w ∈ Metric.ball r ρ)
    have htc : t.card = p.roots.count r := hcount r hrp
    rw [← htc]
    have haux : ∀ u : Multiset ℂ, (∀ w ∈ u, dist w r < ρ) →
        |((u.map fun w => |w.im|).sum - ((u.card : ℝ) * |r.im|))| ≤ (u.card : ℝ) * ρ := by
      intro u hu
      induction u using Multiset.induction_on with
      | empty => simp
      | cons w u ih =>
        have hw : ‖w - r‖ < ρ := by simpa [dist_eq_norm] using hu w (Multiset.mem_cons_self w u)
        have him : |(|w.im| - |r.im|)| ≤ ρ := by
          calc |(|w.im| - |r.im|)| ≤ |w.im - r.im| := abs_abs_sub_abs_le_abs_sub w.im r.im
            _ ≤ ‖w - r‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - r)
            _ ≤ ρ := hw.le
        have hrew : ((w ::ₘ u).map fun x => |x.im|).sum - (((w ::ₘ u).card : ℝ) * |r.im|) =
            (|w.im| - |r.im|) + ((u.map fun x => |x.im|).sum - (u.card : ℝ) * |r.im|) := by
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one]
          ring
        rw [hrew, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        calc |(|w.im| - |r.im|) + ((u.map fun x => |x.im|).sum - (u.card : ℝ) * |r.im|)|
            ≤ |(|w.im| - |r.im|)| + |((u.map fun x => |x.im|).sum - ((u.card : ℝ) * |r.im|))| :=
              abs_add_le _ _
          _ ≤ ρ + (u.card : ℝ) * ρ := add_le_add him (ih fun x hx => hu x (Multiset.mem_cons_of_mem hx))
          _ = ((u.card : ℝ) + 1) * ρ := by ring
    exact haux t (fun w hw => Metric.mem_ball.mp (Multiset.mem_filter.mp hw).2)
  calc |∑ r ∈ S, (((q.roots.filter (fun w => w ∈ Metric.ball r ρ)).map fun w => |w.im|).sum -
          (p.roots.count r : ℝ) * |r.im|)|
      ≤ ∑ r ∈ S, |(((q.roots.filter (fun w => w ∈ Metric.ball r ρ)).map fun w => |w.im|).sum -
          ((p.roots.count r : ℝ) * |r.im|))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ S, (p.roots.count r : ℝ) * ρ := Finset.sum_le_sum hterm
    _ = (∑ r ∈ S, (p.roots.count r : ℝ)) * ρ := (Finset.sum_mul _ _ _).symm
    _ = (p.natDegree : ℝ) * ρ := by
        congr 1
        have hsum : ∑ r ∈ S, p.roots.count r = p.natDegree := by
          rw [Multiset.toFinset_sum_count_eq, monic_roots_card]
        exact_mod_cast hsum

lemma lower_im_sum_close_of_roots_near (p q : ℂ[X]) (ρ : ℝ) (hρ : 0 < ρ)
    (hdisj : ∀ r₁ ∈ p.roots, ∀ r₂ ∈ p.roots, r₁ ≠ r₂ → 2 * ρ ≤ dist r₁ r₂)
    (him_sep : ∀ r ∈ p.roots, r.im ≠ 0 → ρ ≤ |r.im|)
    (hcount : ∀ r ∈ p.roots, (q.roots.filter (fun w => w ∈ Metric.ball r ρ)).card = p.roots.count r)
    (hcov : ∀ w ∈ q.roots, ∃ r ∈ p.roots, w ∈ Metric.ball r ρ) :
    |(q.roots.filter (fun w => w.im < 0)).sum.im - (p.roots.filter (fun r => r.im < 0)).sum.im| ≤
      (p.natDegree : ℝ) * ρ := by
  set S : Finset ℂ := p.roots.toFinset
  have hballs_disj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint (Metric.ball r₁ ρ) (Metric.ball r₂ ρ) := by
    intro r₁ h₁ r₂ h₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have d1 : dist w r₁ < ρ := Metric.mem_ball.mp hw₁
    have d2 : dist w r₂ < ρ := Metric.mem_ball.mp hw₂
    have d12 := hdisj r₁ (Multiset.mem_toFinset.mp h₁) r₂ (Multiset.mem_toFinset.mp h₂) hne
    linarith [dist_triangle_left r₁ r₂ w]
  have him_sum : ∀ t : Multiset ℂ, (t.filter (fun w => w.im < 0)).sum.im =
      (t.map fun w => if w.im < 0 then w.im else 0).sum := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      by_cases hw : w.im < 0
      · rw [Multiset.filter_cons_of_pos (p := fun z : ℂ => z.im < 0) t hw,
          Multiset.sum_cons, Complex.add_im, ih]
        simp [hw]
      · rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => z.im < 0) t hw, ih]
        simp [hw]
  rw [him_sum q.roots, him_sum p.roots]
  let g : ℂ → ℝ := fun w => if w.im < 0 then w.im else 0
  have hq_part := multiset_sum_eq_sum_ball_filter q.roots S ρ g hballs_disj
    (fun w hw => by rcases hcov w hw with ⟨r, hr, hb⟩; exact ⟨r, Multiset.mem_toFinset.mpr hr, hb⟩)
  have hp_part : (p.roots.map g).sum = ∑ r ∈ S, (p.roots.count r : ℝ) * g r := by
    have h1 := multiset_sum_eq_sum_ball_filter p.roots S ρ g hballs_disj
      (fun r hr => ⟨r, Multiset.mem_toFinset.mpr hr, Metric.mem_ball_self hρ⟩)
    rw [h1]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrp : r ∈ p.roots := Multiset.mem_toFinset.mp hr
    have hfilt : p.roots.filter (fun w => w ∈ Metric.ball r ρ) =
        Multiset.replicate (p.roots.count r) r := by
      have h2 : p.roots.filter (fun w => w ∈ Metric.ball r ρ) = p.roots.filter (fun w => r = w) := by
        refine Multiset.filter_congr fun w hw => ?_
        constructor
        · intro hb; by_contra hne
          linarith [Metric.mem_ball.mp hb, hdisj w hw r hrp (Ne.symm hne)]
        · rintro rfl; exact Metric.mem_ball_self hρ
      rw [h2, Multiset.filter_eq]
    rw [hfilt, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  rw [hq_part, hp_part, ← Finset.sum_sub_distrib]
  have hterm : ∀ r ∈ S,
      |((q.roots.filter (fun w => w ∈ Metric.ball r ρ)).map g).sum -
        (p.roots.count r : ℝ) * g r| ≤ (p.roots.count r : ℝ) * ρ := by
    intro r hr
    have hrp : r ∈ p.roots := Multiset.mem_toFinset.mp hr
    set t := q.roots.filter (fun w => w ∈ Metric.ball r ρ)
    have htc : t.card = p.roots.count r := hcount r hrp
    rw [← htc]
    have hg_close : ∀ w ∈ t, |g w - g r| ≤ ρ := by
      intro w hw
      have hdist : ‖w - r‖ < ρ := by simpa [dist_eq_norm] using Metric.mem_ball.mp (Multiset.mem_filter.mp hw).2
      have hdim : |w.im - r.im| < ρ :=
        lt_of_le_of_lt (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - r)) hdist
      rcases lt_trichotomy r.im 0 with hlt | heq | hgt
      · have hsep : ρ ≤ -r.im := by
          have := him_sep r hrp (ne_of_lt hlt)
          rwa [abs_of_neg hlt] at this
        have hw_neg : w.im < 0 := by linarith [(abs_lt.mp hdim).2]
        simp only [g, hw_neg, hlt, ↓reduceIte]
        exact hdim.le
      · simp only [g, heq, lt_irrefl, ↓reduceIte, sub_zero]
        by_cases hwn : w.im < 0
        · simp only [hwn, ↓reduceIte]
          rw [heq, sub_zero] at hdim
          exact hdim.le
        · simp only [hwn, ↓reduceIte, abs_zero]
          exact hρ.le
      · have hsep : ρ ≤ r.im := by
          have := him_sep r hrp (ne_of_gt hgt)
          rwa [abs_of_pos hgt] at this
        have hw_pos : 0 < w.im := by linarith [(abs_lt.mp hdim).1]
        have hw_nneg : ¬ (w.im < 0) := not_lt.mpr hw_pos.le
        have hr_nneg : ¬ (r.im < 0) := not_lt.mpr hgt.le
        simp only [g, hw_nneg, hr_nneg, ↓reduceIte, sub_self, abs_zero]
        exact hρ.le
    have haux : ∀ u : Multiset ℂ, (∀ w ∈ u, |g w - g r| ≤ ρ) →
        |(u.map g).sum - (u.card : ℝ) * g r| ≤ (u.card : ℝ) * ρ := by
      intro u hu
      induction u using Multiset.induction_on with
      | empty => simp
      | cons w u ih =>
        have hrew : ((w ::ₘ u).map g).sum - (((w ::ₘ u).card : ℝ) * g r) =
            (g w - g r) + ((u.map g).sum - (u.card : ℝ) * g r) := by
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one]
          ring
        rw [hrew, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        calc |(g w - g r) + ((u.map g).sum - (u.card : ℝ) * g r)|
            ≤ |g w - g r| + |(u.map g).sum - (u.card : ℝ) * g r| := abs_add_le _ _
          _ ≤ ρ + (u.card : ℝ) * ρ := by
              exact add_le_add (hu w (Multiset.mem_cons_self w u))
                (ih fun x hx => hu x (Multiset.mem_cons_of_mem hx))
          _ = ((u.card : ℝ) + 1) * ρ := by ring
    exact haux t hg_close
  calc |∑ r ∈ S, (((q.roots.filter (fun w => w ∈ Metric.ball r ρ)).map g).sum -
          (p.roots.count r : ℝ) * g r)|
      ≤ ∑ r ∈ S, |((q.roots.filter (fun w => w ∈ Metric.ball r ρ)).map g).sum -
          (p.roots.count r : ℝ) * g r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ S, (p.roots.count r : ℝ) * ρ := Finset.sum_le_sum hterm
    _ = (∑ r ∈ S, (p.roots.count r : ℝ)) * ρ := (Finset.sum_mul _ _ _).symm
    _ = (p.natDegree : ℝ) * ρ := by
        congr 1
        have hsum : ∑ r ∈ S, p.roots.count r = p.natDegree := by
          rw [Multiset.toFinset_sum_count_eq, monic_roots_card]
        exact_mod_cast hsum

/-- Local boundedness of `lowerEigSum` on compact intervals avoiding the eigenvalues of `A`. -/
lemma lowerEigSum_loc_bounded {d : ℕ} (a_vec : Fin d → ℝ) (S : Mat d)
    (a b : ℝ) (_hab : a ≤ b) (havoid : ∀ x ∈ Set.Icc a b, ∀ i : Fin d, x ≠ a_vec i) :
    ∃ B : ℝ, ∀ x ∈ Set.Icc a b, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      ‖lowerEigSum a_vec S ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤ B := by
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 0 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let M_fn : ℝ × ℝ → Mat d := fun p => resProd a_vec S ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hM_cont : ContinuousOn M_fn K := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hrew : (fun p : ℝ × ℝ => M_fn p i j) =
        fun p => S i j * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I - (a_vec j : ℂ))⁻¹ := by
      ext p; simp [M_fn, resProd, Matrix.mul_diagonal]
    rw [hrew]
    refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ ?_)
    · exact ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).sub continuous_const
      |>.continuousOn
    · intro p hp h0
      have him := congrArg Complex.im h0
      have hre := congrArg Complex.re h0
      simp at him hre
      exact havoid p.1 hp.1 j (sub_eq_zero.mp hre)
  have hbd_cont : ContinuousOn
      (fun p : ℝ × ℝ => 1 + ∑ k ∈ Finset.range d, ‖(M_fn p).charpoly.coeff k‖) K :=
    continuousOn_const.add (contOn_sum (Finset.range d)
      (fun k (p : ℝ × ℝ) => ‖(M_fn p).charpoly.coeff k‖) fun k _ =>
      ((continuous_charpoly_coeff k).comp_continuousOn hM_cont).norm)
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hbd_cont
  refine ⟨(d : ℝ) * max 0 M₀, fun x hx η hη => ?_⟩
  have hpK : (x, η) ∈ K := ⟨hx, ⟨hη.1.le, hη.2⟩⟩
  have hroot_le : ∀ w ∈ (M_fn (x, η)).charpoly.roots, ‖w‖ ≤ max 0 M₀ := by
    intro w hw
    have h1 := cauchy_root_bound _ (Matrix.charpoly_monic _) w (Polynomial.isRoot_of_mem_roots hw)
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    have h2 : ‖1 + ∑ k ∈ Finset.range d, ‖(M_fn (x, η)).charpoly.coeff k‖‖ ≤ M₀ := hM₀ (x, η) hpK
    have hnn : 0 ≤ 1 + ∑ k ∈ Finset.range d, ‖(M_fn (x, η)).charpoly.coeff k‖ := by
      have : 0 ≤ ∑ k ∈ Finset.range d, ‖(M_fn (x, η)).charpoly.coeff k‖ :=
        Finset.sum_nonneg fun k _ => norm_nonneg _
      linarith
    rw [Real.norm_of_nonneg hnn] at h2
    exact (h1.trans h2).trans (le_max_right 0 M₀)
  change ‖((M_fn (x, η)).charpoly.roots.filter (fun w => w.im < 0)).sum‖ ≤ _
  have haux : ∀ t : Multiset ℂ, (∀ w ∈ t, ‖w‖ ≤ max 0 M₀) →
      ‖t.sum‖ ≤ (t.card : ℝ) * max 0 M₀ := by
    intro t ht
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w t ih =>
      simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      have h1 := ht w (Multiset.mem_cons_self w t)
      have h2 := ih fun y hy => ht y (Multiset.mem_cons_of_mem hy)
      have h3 := norm_add_le w t.sum
      linarith
  calc ‖((M_fn (x, η)).charpoly.roots.filter (fun w => w.im < 0)).sum‖
      ≤ (((M_fn (x, η)).charpoly.roots.filter (fun w => w.im < 0)).card : ℝ) * max 0 M₀ :=
        haux _ (fun w hw => hroot_le w (Multiset.mem_filter.mp hw).1)
    _ ≤ (d : ℝ) * max 0 M₀ := by
        refine mul_le_mul_of_nonneg_right ?_ (le_max_left 0 M₀)
        have hcle : ((M_fn (x, η)).charpoly.roots.filter (fun w => w.im < 0)).card ≤ d := by
          calc _ ≤ (M_fn (x, η)).charpoly.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
            _ = (M_fn (x, η)).charpoly.natDegree := monic_roots_card _
            _ = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact_mod_cast hcle

/-- Boundary value of `-Im M(a + iη)` as `η ↓ 0` for `a ∉ range a_vec`. -/
lemma lowerEigSum_boundary_tendsto {d : ℕ} (a_vec : Fin d → ℝ) {B : Mat d} (hB : B.IsHermitian)
    (b a : ℝ) (ha : ∀ i : Fin d, a ≠ a_vec i) :
    Tendsto (fun η : ℝ => -(lowerEigSum a_vec (B - (b : ℂ) • (1 : Mat d))
        ((a : ℂ) + (η : ℂ) * Complex.I)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * diagDensity a_vec B a b)) := by
  set S : Mat d := B - (b : ℂ) • (1 : Mat d)
  have hS : S.IsHermitian := by
    change Sᴴ = S
    simp only [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hB.eq, RCLike.star_def, Complex.conj_ofReal]
  have hlim_eq : Real.pi * diagDensity a_vec B a b =
      -((resProd a_vec S (a : ℂ)).charpoly.roots.filter (fun w => w.im < 0)).sum.im := by
    unfold diagDensity
    rw [ite_eq_left ha]
    have hsym := multiset_roots_conj_symm (resProd_charpoly_conj_symm a_vec hS a)
    have hhalf := multiset_neg_im_sum_eq_half_abs_im (resProd a_vec S (a : ℂ)).charpoly.roots hsym
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hhalf]
    change Real.pi * (1 / (2 * Real.pi) * ((resProd a_vec S (a : ℂ)).charpoly.roots.map fun w => |w.im|).sum) = _
    field_simp [hpi]
  rw [hlim_eq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set p := (resProd a_vec S (a : ℂ)).charpoly
  have hp_monic : p.Monic := Matrix.charpoly_monic _
  have hp_deg : p.natDegree = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  -- Choose `ρ > 0` separating roots of `p`, bounding `d * ρ < ε`, and `ρ ≤ |r.im|` for nonreal `r`.
  let nonreal : Finset ℂ := p.roots.toFinset.filter (fun r => r.im ≠ 0)
  have hex_eps1 : ∃ ε₁ > 0, ε₁ < ε / (d + 1 : ℝ) ∧ ∀ r ∈ p.roots, r.im ≠ 0 → ε₁ ≤ |r.im| := by
    have he0 : 0 < ε / (2 * (d + 1 : ℝ)) := by positivity
    by_cases hnr : nonreal.Nonempty
    · obtain ⟨r₀, hr₀, hmin⟩ := nonreal.exists_min_image (fun r => |r.im|) hnr
      have hr₀_pos : 0 < |r₀.im| := abs_pos.mpr (Finset.mem_filter.mp hr₀).2
      refine ⟨min (ε / (2 * (d + 1 : ℝ))) |r₀.im|, lt_min he0 hr₀_pos, ?_, ?_⟩
      · have h1 : min (ε / (2 * (d + 1 : ℝ))) |r₀.im| ≤ ε / (2 * (d + 1 : ℝ)) := min_le_left _ _
        have h2 : ε / (2 * (d + 1 : ℝ)) < ε / (d + 1 : ℝ) := by
          have hd1 : (0 : ℝ) < d + 1 := by positivity
          rw [div_lt_div_iff₀ (by positivity) hd1]
          nlinarith
        linarith
      · intro r hr hne
        have hmem : r ∈ nonreal := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hne⟩
        exact (min_le_right _ _).trans (hmin r hmem)
    · refine ⟨ε / (2 * (d + 1 : ℝ)), he0, ?_, fun r hr hne => False.elim ?_⟩
      · have hd1 : (0 : ℝ) < d + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hd1]; nlinarith
      · exact hnr ⟨r, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hne⟩⟩
  rcases hex_eps1 with ⟨ε₁, hε₁_pos, hε₁_lt, hε₁_im⟩
  obtain ⟨ρ, hρ_pos, hρ_le, hρ_disj⟩ := exists_root_sep_radius p ε₁ hε₁_pos
  obtain ⟨δ, hδ_pos, hδ_near⟩ := roots_near_monic p hp_monic ρ hρ_pos hρ_disj
  -- Continuity of `η ↦ (resProd a_vec S (a + η I)).charpoly.coeff k` at `η = 0`.
  have hcont_mat : ContinuousAt (fun η : ℝ => resProd a_vec S ((a : ℂ) + (η : ℂ) * Complex.I)) 0 := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have hrew : (fun η : ℝ => resProd a_vec S ((a : ℂ) + (η : ℂ) * Complex.I) i j) =
        fun η : ℝ => S i j * ((a : ℂ) + (η : ℂ) * Complex.I - (a_vec j : ℂ))⁻¹ := by
      ext η; simp [resProd, Matrix.mul_diagonal]
    rw [hrew]
    refine continuousAt_const.mul (ContinuousAt.inv₀ ?_ ?_)
    · exact ((continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub
        continuousAt_const)
    · simp only [Complex.ofReal_zero, zero_mul, add_zero]
      exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (ha j))
  have hcont_coeff : ∀ k < d,
      ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
        ‖(resProd a_vec S ((a : ℂ) + (η : ℂ) * Complex.I)).charpoly.coeff k - p.coeff k‖ < δ := by
    intro k _
    have hca : ContinuousAt
        (fun η : ℝ => (resProd a_vec S ((a : ℂ) + (η : ℂ) * Complex.I)).charpoly.coeff k) 0 :=
      (continuous_charpoly_coeff k).continuousAt.comp hcont_mat
    have hval : (resProd a_vec S ((a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).charpoly.coeff k = p.coeff k := by
      simp [p]
    have ht := Metric.tendsto_nhds.mp
      (hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) δ hδ_pos
    simpa [dist_eq_norm, hval] using ht
  have hall_coeff : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      ∀ k < p.natDegree,
        ‖(resProd a_vec S ((a : ℂ) + (η : ℂ) * Complex.I)).charpoly.coeff k - p.coeff k‖ < δ := by
    rw [hp_deg]
    have hfin : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
        ∀ k ∈ Finset.range d,
          ‖(resProd a_vec S ((a : ℂ) + (η : ℂ) * Complex.I)).charpoly.coeff k - p.coeff k‖ < δ :=
      Filter.eventually_all_finset (Finset.range d) |>.mpr fun k hk =>
        hcont_coeff k (Finset.mem_range.mp hk)
    exact hfin.mono fun η h k hk => h k (Finset.mem_range.mpr hk)
  filter_upwards [hall_coeff] with η hη
  have hq_deg : (resProd a_vec S ((a : ℂ) + (η : ℂ) * Complex.I)).charpoly.natDegree = p.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hp_deg]
  obtain ⟨hcnt, hcov⟩ := hδ_near _ (Matrix.charpoly_monic _) hq_deg hη
  have hcl := lower_im_sum_close_of_roots_near p _ ρ hρ_pos hρ_disj
    (fun r hr hne => hρ_le.trans (hε₁_im r hr hne)) hcnt hcov
  rw [Real.dist_eq]
  have hneg : |-(lowerEigSum a_vec S ((a : ℂ) + (η : ℂ) * Complex.I)).im -
      (-(p.roots.filter (fun w => w.im < 0)).sum.im)| =
      |(lowerEigSum a_vec S ((a : ℂ) + (η : ℂ) * Complex.I)).im -
        (p.roots.filter (fun w => w.im < 0)).sum.im| := by
    rw [← abs_neg]; congr 1; ring
  rw [hneg]
  have hdp_lt : (p.natDegree : ℝ) * ρ < ε := by
    rw [hp_deg]
    have hd1 : (0 : ℝ) < d + 1 := by positivity
    calc (d : ℝ) * ρ ≤ (d : ℝ) * ε₁ := mul_le_mul_of_nonneg_left hρ_le (Nat.cast_nonneg d)
      _ ≤ (d + 1 : ℝ) * ε₁ := by nlinarith
      _ < (d + 1 : ℝ) * (ε / (d + 1 : ℝ)) := mul_lt_mul_of_pos_left hε₁_lt hd1
      _ = ε := mul_div_cancel₀ ε hd1.ne'
  exact lt_of_le_of_lt hcl hdp_lt

/-- Continuity of `(a, b) ↦ diagDensity a_vec B a b` away from `{a ∈ range a_vec} × ℝ`. -/
lemma continuousOn_diagDensity_off_spec {d : ℕ} (a_vec : Fin d → ℝ) (B : Mat d) :
    ContinuousOn (fun p : ℝ × ℝ => diagDensity a_vec B p.1 p.2)
      {p : ℝ × ℝ | ∀ i : Fin d, p.1 ≠ a_vec i} := by
  intro p₀ hp₀
  have hopen : IsOpen {p : ℝ × ℝ | ∀ i : Fin d, p.1 ≠ a_vec i} := by
    have heq : {p : ℝ × ℝ | ∀ i : Fin d, p.1 ≠ a_vec i} =
        ⋂ i : Fin d, {p : ℝ × ℝ | p.1 ≠ a_vec i} := by ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage continuous_fst
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M_fn : ℝ × ℝ → Mat d := fun p => resProd a_vec (B - (p.2 : ℂ) • (1 : Mat d)) (p.1 : ℂ)
  set P₀ := (M_fn p₀).charpoly
  have hP₀_monic : P₀.Monic := Matrix.charpoly_monic _
  have hP₀_deg : P₀.natDegree = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hρ_bound : 0 < Real.pi * ε / (d + 1 : ℝ) := by positivity
  obtain ⟨ρ, hρ_pos, hρ_le, hρ_disj⟩ := exists_root_sep_radius P₀ (Real.pi * ε / (d + 1 : ℝ)) hρ_bound
  obtain ⟨δ, hδ_pos, hδ_near⟩ := roots_near_monic P₀ hP₀_monic ρ hρ_pos hρ_disj
  have hM_cont : ContinuousAt M_fn p₀ := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have hrew : (fun p : ℝ × ℝ => M_fn p i j) =
        fun p => (B i j - (p.2 : ℂ) * (1 : Mat d) i j) * ((p.1 : ℂ) - (a_vec j : ℂ))⁻¹ := by
      ext p; simp [M_fn, resProd, Matrix.mul_diagonal]
    rw [hrew]
    refine (continuousAt_const.sub ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul
      continuousAt_const)).mul (ContinuousAt.inv₀ ?_ ?_)
    · exact (Complex.continuous_ofReal.comp continuous_fst).continuousAt.sub continuousAt_const
    · exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hp₀ j))
  have hall_near : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
      (∀ i : Fin d, p.1 ≠ a_vec i) ∧
      (∀ k < P₀.natDegree, ‖(M_fn p).charpoly.coeff k - P₀.coeff k‖ < δ) := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, ∀ i : Fin d, p.1 ≠ a_vec i := hopen.mem_nhds hp₀
    refine h1.and ?_
    rw [hP₀_deg]
    have hfin : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
        ∀ k ∈ Finset.range d, ‖(M_fn p).charpoly.coeff k - P₀.coeff k‖ < δ :=
      Filter.eventually_all_finset (Finset.range d) |>.mpr fun k _ => by
        have hca : ContinuousAt (fun p => (M_fn p).charpoly.coeff k) p₀ :=
          (continuous_charpoly_coeff k).continuousAt.comp hM_cont
        simpa [dist_eq_norm, P₀] using Metric.tendsto_nhds.mp hca.tendsto δ hδ_pos
    exact hfin.mono fun p h k hk => h k (Finset.mem_range.mpr hk)
  rw [Metric.eventually_nhds_iff] at hall_near
  rcases hall_near with ⟨r, hr_pos, hr⟩
  refine ⟨r, hr_pos, fun p hp => ?_⟩
  rcases hr hp with ⟨hp_ne, hcoeff⟩
  have hdeg : (M_fn p).charpoly.natDegree = P₀.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hP₀_deg]
  obtain ⟨hcnt, hcov⟩ := hδ_near _ (Matrix.charpoly_monic _) hdeg hcoeff
  have hcl := abs_im_sum_close_of_roots_near P₀ (M_fn p).charpoly ρ hρ_pos hρ_disj hcnt hcov
  rw [Real.dist_eq]
  have hp₀_ne : ∀ i : Fin d, p₀.1 ≠ a_vec i := hp₀
  unfold diagDensity
  rw [ite_eq_left hp_ne, ite_eq_left hp₀_ne]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  rw [hP₀_deg] at hcl
  calc (1 / (2 * Real.pi)) *
        |((M_fn p).charpoly.roots.map fun w => |w.im|).sum - (P₀.roots.map fun r => |r.im|).sum|
      ≤ (1 / (2 * Real.pi)) * ((d : ℝ) * ρ) :=
        mul_le_mul_of_nonneg_left hcl (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ((d : ℝ) * (Real.pi * ε / (d + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_le (Nat.cast_nonneg d)) (by positivity)
    _ < ε := by
        have h1 : (1 / (2 * Real.pi)) * ((d : ℝ) * (Real.pi * ε / (d + 1 : ℝ))) =
            (d : ℝ) / (2 * (d + 1 : ℝ)) * ε := by
          field_simp [hpi.ne', hd1.ne']
        rw [h1]
        have hlt : (d : ℝ) / (2 * (d + 1 : ℝ)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith

lemma measurable_indicator_of_continuousOn {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {s : Set α} (hs : MeasurableSet s) {f : α → β} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  intro t ht
  have hres : MeasurableSet ((s.domRestrict f) ⁻¹' t) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable ht
  rw [MeasurableSpace.measurableSet_comap] at hres
  rcases hres with ⟨u, hu, hu_eq⟩
  have hpre : (s.indicator f) ⁻¹' t = (s ∩ u) ∪ (if (0 : β) ∈ t then sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ s
    · have hxu : x ∈ u ↔ f x ∈ t := by
        have h1 : (⟨x, hx⟩ : s) ∈ Subtype.val ⁻¹' u ↔ (⟨x, hx⟩ : s) ∈ (s.domRestrict f) ⁻¹' t := by
          rw [hu_eq]
        simpa [Set.domRestrict] using h1
      simp [hx, hxu]
    · by_cases h0 : (0 : β) ∈ t <;> simp [hx, h0]
  rw [hpre]
  refine (hs.inter hu).union ?_
  split_ifs
  · exact hs.compl
  · exact MeasurableSet.empty

lemma measurable_diagDensity {d : ℕ} (a_vec : Fin d → ℝ) (B : Mat d) :
    Measurable (fun p : ℝ × ℝ => diagDensity a_vec B p.1 p.2) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ i : Fin d, p.1 ≠ a_vec i}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin d, {p : ℝ × ℝ | p.1 ≠ a_vec i} := by ext p; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage continuous_fst
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hcont_on : ContinuousOn (fun p : ℝ × ℝ => diagDensity a_vec B p.1 p.2) U :=
    continuousOn_diagDensity_off_spec a_vec B
  have h_eq : (fun p : ℝ × ℝ => diagDensity a_vec B p.1 p.2) =
      U.indicator (fun p : ℝ × ℝ => diagDensity a_vec B p.1 p.2) := by
    ext p
    by_cases hp : p ∈ U
    · simp [Set.indicator_of_mem hp]
    · simp only [Set.indicator_of_notMem hp, diagDensity]
      have hnot : ¬ (∀ i : Fin d, p.1 ≠ a_vec i) := hp
      simp [hnot]
  rw [h_eq]
  exact measurable_indicator_of_continuousOn hU_meas hcont_on

/-! ### Charpoly Scaling, Shifting, and Unified Pole / Infinity Limit Theorem -/

lemma charpoly_smul_roots {d : ℕ} {c : ℂ} (hc : c ≠ 0) (M : Mat d) :
    (c • M).charpoly.roots = M.charpoly.roots.map (c * ·) := by
  have hpoly : (c • M).charpoly = (M.charpoly.roots.map fun r => X - C (c * r)).prod := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, Polynomial.eval_multiset_prod]
    have hmat : Matrix.scalar (Fin d) t - c • M = c • (Matrix.scalar (Fin d) (c⁻¹ * t) - M) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; field_simp [hc]
      · simp [hij]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, ← Matrix.eval_charpoly]
    have hprod := monic_eq_prod_roots M.charpoly (Matrix.charpoly_monic M)
    have hcard : M.charpoly.roots.card = d := by
      rw [monic_roots_card, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hpow : c ^ d = c ^ M.charpoly.roots.card := congrArg (c ^ ·) hcard.symm
    rw [hpow]
    conv_lhs => arg 2; rw [← hprod, Polynomial.eval_multiset_prod]
    have haux : ∀ s : Multiset ℂ,
        c ^ s.card * (Multiset.map (Polynomial.eval (c⁻¹ * t)) (Multiset.map (fun r => X - C r) s)).prod =
        (Multiset.map (Polynomial.eval t) (Multiset.map (fun r => X - C (c * r)) s)).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, pow_succ']
        calc c * c ^ s.card * ((c⁻¹ * t - r) * (Multiset.map (Polynomial.eval (c⁻¹ * t))
                (Multiset.map (fun r => X - C r) s)).prod)
            = (c * (c⁻¹ * t - r)) * (c ^ s.card * (Multiset.map (Polynomial.eval (c⁻¹ * t))
                (Multiset.map (fun r => X - C r) s)).prod) := by ring
          _ = (t - c * r) * (Multiset.map (Polynomial.eval t)
                (Multiset.map (fun r => X - C (c * r)) s)).prod := by
              rw [ih]
              congr 1
              field_simp [hc]
    exact haux M.charpoly.roots
  rw [hpoly]
  have hne : (0 : ℂ[X]) ∉ M.charpoly.roots.map (fun r => X - C (c * r)) := by
    intro h0
    rcases Multiset.mem_map.mp h0 with ⟨r, _, hr⟩
    exact Polynomial.X_sub_C_ne_zero _ hr
  rw [Polynomial.roots_multiset_prod _ hne]
  have hbind : ∀ s : Multiset ℂ, (s.map (fun r => X - C (c * r))).bind Polynomial.roots =
      s.map (c * ·) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.map_cons, Multiset.cons_bind, Polynomial.roots_X_sub_C,
        Multiset.singleton_add, ih]
  exact hbind M.charpoly.roots

lemma charpoly_sub_smul_one_roots {d : ℕ} (u : ℂ) (M : Mat d) :
    (M - u • (1 : Mat d)).charpoly.roots = M.charpoly.roots.map (· - u) := by
  have hpoly : (M - u • (1 : Mat d)).charpoly = (M.charpoly.roots.map fun r => X - C (r - u)).prod := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, Polynomial.eval_multiset_prod]
    have hmat : Matrix.scalar (Fin d) t - (M - u • (1 : Mat d)) = Matrix.scalar (Fin d) (t + u) - M := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    rw [hmat, ← Matrix.eval_charpoly]
    have hprod := monic_eq_prod_roots M.charpoly (Matrix.charpoly_monic M)
    conv_lhs => rw [← hprod, Polynomial.eval_multiset_prod]
    rw [Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hpoly]
  have hne : (0 : ℂ[X]) ∉ M.charpoly.roots.map (fun r => X - C (r - u)) := by
    intro h0
    rcases Multiset.mem_map.mp h0 with ⟨r, _, hr⟩
    exact Polynomial.X_sub_C_ne_zero _ hr
  rw [Polynomial.roots_multiset_prod _ hne]
  have hbind : ∀ s : Multiset ℂ, (s.map (fun r => X - C (r - u))).bind Polynomial.roots =
      s.map (· - u) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simp only [Multiset.map_cons, Multiset.cons_bind, Polynomial.roots_X_sub_C,
        Multiset.singleton_add, ih]
  exact hbind M.charpoly.roots

private lemma eq_of_locallyConstant_on {α β : Type*} [TopologicalSpace α]
    {Ω : Set α} (hΩ : IsPreconnected Ω) (f : α → β)
    (hloc : ∀ w₀ ∈ Ω, ∀ᶠ w in 𝓝 w₀, f w = f w₀) {x y : α} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    f x = f y := by
  have hlc : IsLocallyConstant (fun z : Ω => f z.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    rw [nhds_induced]
    exact Filter.eventually_comap.mpr ((hloc z.1 z.2).mono fun w hw u huw => by subst huw; exact hw)
  have hpre : IsPreconnected (Set.univ : Set Ω) :=
    (Subtype.preconnectedSpace hΩ).isPreconnected_univ
  exact hlc.apply_eq_of_isPreconnected hpre (Set.mem_univ (⟨x, hx⟩ : Ω)) (Set.mem_univ (⟨y, hy⟩ : Ω))

set_option maxHeartbeats 800000 in
/-- Unified limit theorem for `w * lowerEigSum` on a connected upper-half-plane domain `Ω`. -/
lemma scaled_lowerEigSum_close {d : ℕ} (Y : ℂ → Mat d) (L : Mat d)
    (hL_real : ∀ r ∈ L.charpoly.roots, r.im = 0)
    (Ω : Set ℂ) (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_im : ∀ w ∈ Ω, 0 < w.im)
    (hY_cont : ContinuousOn Y Ω)
    (hY_noreal : ∀ w ∈ Ω, ∀ ξ ∈ (Y w).charpoly.roots, ξ ≠ 0 → (ξ / w).im ≠ 0)
    (h_imag_pt : ∃ η : ℝ, 0 < η ∧ (η : ℂ) * Complex.I ∈ Ω)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hρ_sep : ∀ r₁ ∈ L.charpoly.roots, ∀ r₂ ∈ L.charpoly.roots, r₁ ≠ r₂ → 2 * ρ ≤ dist r₁ r₂)
    (hρ_nz : ∀ r ∈ L.charpoly.roots, r ≠ 0 → 2 * ρ ≤ |r.re|)
    (hY_near : ∀ w ∈ Ω,
      (∀ r ∈ L.charpoly.roots,
        ((Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ)).card = L.charpoly.roots.count r) ∧
      (∀ ξ ∈ (Y w).charpoly.roots, ∃ r ∈ L.charpoly.roots, ξ ∈ Metric.ball r ρ)) :
    ∀ w ∈ Ω,
      ‖((Y w).charpoly.roots.filter (fun ξ => (ξ / w).im < 0)).sum -
        (L.charpoly.roots.filter (fun r => 0 < r.re)).sum‖ ≤ (d : ℝ) * ρ := by
  set S : Finset ℂ := L.charpoly.roots.toFinset
  have hballs_disj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint (Metric.ball r₁ ρ) (Metric.ball r₂ ρ) := by
    intro r₁ h₁ r₂ h₂ hne
    rw [Set.disjoint_left]
    intro ξ hξ₁ hξ₂
    have d1 : dist ξ r₁ < ρ := Metric.mem_ball.mp hξ₁
    have d2 : dist ξ r₂ < ρ := Metric.mem_ball.mp hξ₂
    have d12 := hρ_sep r₁ (Multiset.mem_toFinset.mp h₁) r₂ (Multiset.mem_toFinset.mp h₂) hne
    linarith [dist_triangle_left r₁ r₂ ξ]
  -- For each nonzero root `r ∈ S`, prove the count of selected roots in `ball r ρ` is constant on `Ω`.
  have hcnt_const : ∀ r ∈ S, r ≠ 0 → ∀ w ∈ Ω,
      ((Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ ∧ (ξ / w).im < 0)).card =
        if 0 < r.re then L.charpoly.roots.count r else 0 := by
    intro r hr hr_ne
    have hrL : r ∈ L.charpoly.roots := Multiset.mem_toFinset.mp hr
    let cnt : ℂ → ℕ := fun w =>
      ((Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ ∧ (ξ / w).im < 0)).card
    -- Prove `cnt` is locally constant on `Ω`.
    have hloc : ∀ w₀ ∈ Ω, ∀ᶠ w in 𝓝 w₀, cnt w = cnt w₀ := by
      intro w₀ hw₀
      set P₀ := (Y w₀).charpoly
      have hP₀_monic : P₀.Monic := Matrix.charpoly_monic _
      have hP₀_deg : P₀.natDegree = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      -- Pick `ρ' > 0` separating all roots of `P₀` and staying strictly inside/outside `ball r ρ`
      -- and away from `{ξ : (ξ / w₀).im = 0}` for roots inside `ball r ρ`!
      have hgap_ball : ∀ ξ ∈ P₀.roots, ξ ∉ Metric.sphere r ρ := by
        intro ξ hξ hsp
        obtain ⟨r', hr', hball'⟩ := (hY_near w₀ hw₀).2 ξ hξ
        by_cases heq : r' = r
        · subst heq; linarith [Metric.mem_sphere.mp hsp, Metric.mem_ball.mp hball']
        · have d1 : dist ξ r = ρ := Metric.mem_sphere.mp hsp
          have d2 : dist ξ r' < ρ := Metric.mem_ball.mp hball'
          have d12 := hρ_sep r hrL r' hr' (Ne.symm heq)
          linarith [dist_triangle_left r r' ξ]
      have hgap_im : ∀ ξ ∈ P₀.roots, ξ ∈ Metric.ball r ρ → (ξ / w₀).im ≠ 0 := by
        intro ξ hξ hball
        have hξ_ne : ξ ≠ 0 := by
          intro h0; subst h0
          have h1 : ‖r‖ < ρ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hball
          have h2 := hρ_nz r hrL hr_ne
          have h3 : |r.re| = ‖r‖ := by
            have hr_eq : r = (r.re : ℂ) := Complex.ext rfl (by simp [hL_real r hrL])
            conv_rhs => rw [hr_eq]
            rw [Complex.norm_real, Real.norm_eq_abs]
          linarith
        exact hY_noreal w₀ hw₀ ξ hξ hξ_ne
      -- Pick a single positive `ρ' > 0` working for every `ξ ∈ P₀.roots.toFinset`.
      have hex_ρ' : ∃ ρ' > 0,
          (∀ ξ₁ ∈ P₀.roots, ∀ ξ₂ ∈ P₀.roots, ξ₁ ≠ ξ₂ → 2 * ρ' ≤ dist ξ₁ ξ₂) ∧
          (∀ ξ ∈ P₀.roots, ξ ∈ Metric.ball r ρ → Metric.closedBall ξ ρ' ⊆ Metric.ball r ρ) ∧
          (∀ ξ ∈ P₀.roots, ξ ∉ Metric.ball r ρ → Disjoint (Metric.ball ξ ρ') (Metric.ball r ρ)) ∧
          (∀ ξ ∈ P₀.roots, ξ ∈ Metric.ball r ρ →
            ∀ ζ ∈ Metric.closedBall ξ ρ',
              ((ζ / w₀).im < 0 ↔ (ξ / w₀).im < 0) ∧ (ζ / w₀).im ≠ 0) := by
        have h_each : ∀ ξ ∈ P₀.roots.toFinset, ∃ e > 0,
            (ξ ∈ Metric.ball r ρ → Metric.closedBall ξ e ⊆ Metric.ball r ρ) ∧
            (ξ ∉ Metric.ball r ρ → Disjoint (Metric.ball ξ e) (Metric.ball r ρ)) ∧
            (ξ ∈ Metric.ball r ρ → ∀ ζ ∈ Metric.closedBall ξ e,
              ((ζ / w₀).im < 0 ↔ (ξ / w₀).im < 0) ∧ (ζ / w₀).im ≠ 0) := by
          intro ξ hξ
          have hξp : ξ ∈ P₀.roots := Multiset.mem_toFinset.mp hξ
          by_cases hmem : ξ ∈ Metric.ball r ρ
          · have hopen1 : Metric.ball r ρ ∈ 𝓝 ξ := Metric.isOpen_ball.mem_nhds hmem
            have hne_im := hgap_im ξ hξp hmem
            have hw₀_ne : w₀ ≠ 0 := fun h0 => by
              have := hΩ_im w₀ hw₀; simp [h0] at this
            have hcont_im : Continuous (fun ζ : ℂ => (ζ / w₀).im) :=
              Complex.continuous_im.comp (continuous_id.div_const w₀)
            have hopen2 : {ζ : ℂ | ((ζ / w₀).im < 0 ↔ (ξ / w₀).im < 0) ∧ (ζ / w₀).im ≠ 0} ∈ 𝓝 ξ := by
              rcases lt_or_gt_of_ne hne_im with hlt | hgt
              · have ho : IsOpen {ζ : ℂ | (ζ / w₀).im < 0} := isOpen_lt hcont_im continuous_const
                filter_upwards [ho.mem_nhds hlt] with ζ hζ
                exact ⟨by simp [hζ, hlt], ne_of_lt hζ⟩
              · have ho : IsOpen {ζ : ℂ | 0 < (ζ / w₀).im} := isOpen_lt continuous_const hcont_im
                filter_upwards [ho.mem_nhds hgt] with ζ hζ
                exact ⟨by simp [not_lt.mpr hζ.le, not_lt.mpr hgt.le], ne_of_gt hζ⟩
            obtain ⟨e, he_pos, he_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hopen1 hopen2)
            refine ⟨e / 2, half_pos he_pos, ?_, fun h => False.elim (h hmem), ?_⟩
            · intro _ ζ hζ
              exact (he_sub (Metric.closedBall_subset_ball (half_lt_self he_pos) hζ)).1
            · intro _ ζ hζ
              exact (he_sub (Metric.closedBall_subset_ball (half_lt_self he_pos) hζ)).2
          · have hgt : ρ < dist ξ r := by
              have hge : ρ ≤ dist ξ r := not_lt.mp (by simpa [Metric.mem_ball] using hmem)
              exact lt_of_le_of_ne hge (fun heq => hgap_ball ξ hξp (Metric.mem_sphere.mpr heq.symm))
            refine ⟨dist ξ r - ρ, sub_pos.mpr hgt, fun h => False.elim (hmem h), ?_, fun h => False.elim (hmem h)⟩
            intro _
            rw [Set.disjoint_left]
            intro ζ hζ₁ hζ₂
            have d1 : dist ζ ξ < dist ξ r - ρ := Metric.mem_ball.mp hζ₁
            have d2 : dist ζ r < ρ := Metric.mem_ball.mp hζ₂
            linarith [dist_triangle_left ξ r ζ]
        choose e_fn he_pos he_prop using h_each
        have hex_e0 : ∃ e₀ > 0, ∀ ξ (hξ : ξ ∈ P₀.roots.toFinset), e₀ ≤ e_fn ξ hξ := by
          by_cases hne : P₀.roots.toFinset.Nonempty
          · let f : ℂ → ℝ := fun ξ => if hξ : ξ ∈ P₀.roots.toFinset then e_fn ξ hξ else 1
            obtain ⟨ξ₀, hξ₀, hmin⟩ := P₀.roots.toFinset.exists_min_image f hne
            refine ⟨f ξ₀, by simp only [f, hξ₀, ↓reduceDIte]; exact he_pos ξ₀ hξ₀, fun ξ hξ => ?_⟩
            have h1 := hmin ξ hξ; simp only [f, hξ, ↓reduceDIte] at h1; exact h1
          · exact ⟨1, zero_lt_one, fun ξ hξ => False.elim (hne ⟨ξ, hξ⟩)⟩
        rcases hex_e0 with ⟨e₀, he₀_pos, he₀_le⟩
        obtain ⟨ρ', hρ'_pos, hρ'_le, hρ'_disj⟩ := exists_root_sep_radius P₀ e₀ he₀_pos
        refine ⟨ρ', hρ'_pos, hρ'_disj, ?_, ?_, ?_⟩
        · intro ξ hξ hmem
          have hξf : ξ ∈ P₀.roots.toFinset := Multiset.mem_toFinset.mpr hξ
          exact (Metric.closedBall_subset_closedBall (hρ'_le.trans (he₀_le ξ hξf))).trans
            ((he_prop ξ hξf).1 hmem)
        · intro ξ hξ hnot
          have hξf : ξ ∈ P₀.roots.toFinset := Multiset.mem_toFinset.mpr hξ
          exact ((he_prop ξ hξf).2.1 hnot).mono_left
            (Metric.ball_subset_ball (hρ'_le.trans (he₀_le ξ hξf)))
        · intro ξ hξ hmem ζ hζ
          have hξf : ξ ∈ P₀.roots.toFinset := Multiset.mem_toFinset.mpr hξ
          exact (he_prop ξ hξf).2.2 hmem ζ
            (Metric.closedBall_subset_closedBall (hρ'_le.trans (he₀_le ξ hξf)) hζ)
      rcases hex_ρ' with ⟨ρ', hρ'_pos, hρ'_disj, hρ'_in, hρ'_out, hρ'_sign⟩
      obtain ⟨δ', hδ'_pos, hδ'_near⟩ := roots_near_monic P₀ hP₀_monic ρ' hρ'_pos hρ'_disj
      -- For `w` close to `w₀`: coefficients of `(Y w).charpoly` are within `δ'` of `P₀`,
      -- AND for each `ξ ∈ P₀.roots ∩ ball r ρ`, `(ζ / w).im` keeps the same sign on `closedBall ξ ρ'`!
      have hsign_nhds : ∀ ξ ∈ P₀.roots.toFinset, ξ ∈ Metric.ball r ρ →
          ∀ᶠ w in 𝓝 w₀, ∀ ζ ∈ Metric.closedBall ξ ρ', ((ζ / w).im < 0 ↔ (ξ / w₀).im < 0) := by
        intro ξ hξ hmem
        have hξp : ξ ∈ P₀.roots := Multiset.mem_toFinset.mp hξ
        have hcomp : IsCompact (Metric.closedBall ξ ρ') := isCompact_closedBall ξ ρ'
        have hne_cb : (Metric.closedBall ξ ρ').Nonempty := ⟨ξ, Metric.mem_closedBall_self hρ'_pos.le⟩
        have hw₀_ne : w₀ ≠ 0 := fun h0 => by have := hΩ_im w₀ hw₀; simp [h0] at this
        have hcont0 : ContinuousOn (fun ζ : ℂ => |(ζ / w₀).im|) (Metric.closedBall ξ ρ') :=
          (Complex.continuous_im.comp (continuous_id.div_const w₀)).abs.continuousOn
        obtain ⟨ζ₀, hζ₀, hmin⟩ := hcomp.exists_isMinOn hne_cb hcont0
        have hm_pos : 0 < |(ζ₀ / w₀).im| := abs_pos.mpr ((hρ'_sign ξ hξp hmem ζ₀ hζ₀).2)
        -- Use uniform continuity of `(ζ, w) ↦ (ζ / w).im` on `closedBall ξ ρ' × closedBall w₀ (w₀.im / 2)`.
        have hδw : 0 < w₀.im / 2 := half_pos (hΩ_im w₀ hw₀)
        let Kb : Set (ℂ × ℂ) := Metric.closedBall ξ ρ' ×ˢ Metric.closedBall w₀ (w₀.im / 2)
        have hKb_comp : IsCompact Kb := hcomp.prod (isCompact_closedBall _ _)
        have hKb_cont : ContinuousOn (fun p : ℂ × ℂ => (p.1 / p.2).im) Kb := by
          refine Complex.continuous_im.comp_continuousOn (continuousOn_fst.div continuousOn_snd ?_)
          intro p hp h0
          have hdist : ‖p.2 - w₀‖ ≤ w₀.im / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hp.2
          have him : |p.2.im - w₀.im| ≤ ‖p.2 - w₀‖ := by
            simpa [Complex.sub_im] using Complex.abs_im_le_norm (p.2 - w₀)
          rw [h0, zero_sub, norm_neg] at hdist
          rw [h0] at him
          simp only [Complex.zero_im, zero_sub, abs_neg, norm_neg] at him
          have hpos := hΩ_im w₀ hw₀
          rw [abs_of_pos hpos] at him
          linarith
        have huc := hKb_comp.uniformContinuousOn_of_continuous hKb_cont
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨ηw, hηw_pos, hηw⟩ := huc (|(ζ₀ / w₀).im| / 2) (half_pos hm_pos)
        filter_upwards [Metric.ball_mem_nhds w₀ (lt_min hδw hηw_pos)] with w hw ζ hζ
        have hw_cb : w ∈ Metric.closedBall w₀ (w₀.im / 2) :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hw)
        have hd_lt : dist (ζ, w) (ζ, w₀) < ηw := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)
        have hdiff := hηw (ζ, w) ⟨hζ, hw_cb⟩ (ζ, w₀) ⟨hζ, Metric.mem_closedBall_self hδw.le⟩ hd_lt
        rw [Real.dist_eq] at hdiff
        have hge : |(ζ₀ / w₀).im| ≤ |(ζ / w₀).im| := hmin hζ
        have hs0 := (hρ'_sign ξ hξp hmem ζ hζ).1
        rw [← hs0]
        rcases lt_or_gt_of_ne (hρ'_sign ξ hξp hmem ζ hζ).2 with hlt | hgt
        · rw [abs_of_neg hlt] at hge
          have hlt' : (ζ / w).im < 0 := by linarith [(abs_lt.mp hdiff).2]
          simp [hlt, hlt']
        · rw [abs_of_pos hgt] at hge
          have hgt' : 0 < (ζ / w).im := by linarith [(abs_lt.mp hdiff).1]
          simp [not_lt.mpr hgt.le, not_lt.mpr hgt'.le]
      have hsign_all : ∀ᶠ w in 𝓝 w₀,
          ∀ ξ ∈ P₀.roots.toFinset, ξ ∈ Metric.ball r ρ →
            ∀ ζ ∈ Metric.closedBall ξ ρ', ((ζ / w).im < 0 ↔ (ξ / w₀).im < 0) := by
        refine (Filter.eventually_all_finset P₀.roots.toFinset).mpr fun ξ hξ => ?_
        by_cases hmem : ξ ∈ Metric.ball r ρ
        · exact (hsign_nhds ξ hξ hmem).mono fun w hw _ => hw
        · exact Filter.Eventually.of_forall fun w h => False.elim (hmem h)
      have hcoeff_all : ∀ᶠ w in 𝓝 w₀,
          ∀ k < P₀.natDegree, ‖(Y w).charpoly.coeff k - P₀.coeff k‖ < δ' := by
        have hY_ca : ContinuousAt Y w₀ := (hY_cont w₀ hw₀).continuousAt (hΩ_open.mem_nhds hw₀)
        rw [hP₀_deg]
        have hfin : ∀ᶠ w in 𝓝 w₀,
            ∀ k ∈ Finset.range d, ‖(Y w).charpoly.coeff k - P₀.coeff k‖ < δ' :=
          (Filter.eventually_all_finset (Finset.range d)).mpr fun k _ => by
            have hca : ContinuousAt (fun w => (Y w).charpoly.coeff k) w₀ :=
              (continuous_charpoly_coeff k).continuousAt.comp hY_ca
            simpa [dist_eq_norm, P₀] using Metric.tendsto_nhds.mp hca.tendsto δ' hδ'_pos
        exact hfin.mono fun w h k hk => h k (Finset.mem_range.mpr hk)
      filter_upwards [hΩ_open.mem_nhds hw₀, hsign_all, hcoeff_all] with w hw hsign hcoeff
      have hdeg_w : (Y w).charpoly.natDegree = P₀.natDegree := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hP₀_deg]
      obtain ⟨hcnt_w, hcov_w⟩ := hδ'_near _ (Matrix.charpoly_monic _) hdeg_w hcoeff
      -- Partition `(Y w).charpoly.roots` by `ξ ∈ P₀.roots.toFinset`!
      have hballs_disj' : ∀ ξ₁ ∈ P₀.roots.toFinset, ∀ ξ₂ ∈ P₀.roots.toFinset, ξ₁ ≠ ξ₂ →
          Disjoint (Metric.ball ξ₁ ρ') (Metric.ball ξ₂ ρ') := by
        intro ξ₁ h₁ ξ₂ h₂ hne
        rw [Set.disjoint_left]
        intro ζ hζ₁ hζ₂
        linarith [Metric.mem_ball.mp hζ₁, Metric.mem_ball.mp hζ₂,
          hρ'_disj ξ₁ (Multiset.mem_toFinset.mp h₁) ξ₂ (Multiset.mem_toFinset.mp h₂) hne,
          dist_triangle_left ξ₁ ξ₂ ζ]
      let ind_w : ℂ → ℕ := fun ζ => if ζ ∈ Metric.ball r ρ ∧ (ζ / w).im < 0 then 1 else 0
      let ind_0 : ℂ → ℕ := fun ξ => if ξ ∈ Metric.ball r ρ ∧ (ξ / w₀).im < 0 then 1 else 0
      have hcard_as_sum : ∀ (t : Multiset ℂ) (P : ℂ → Prop) [DecidablePred P],
          (t.filter P).card = (t.map fun x => if P x then 1 else 0).sum := by
        intro t P _
        induction t using Multiset.induction_on with
        | empty => simp
        | cons x t ih =>
          by_cases hx : P x
          · rw [Multiset.filter_cons_of_pos (p := P) t hx, Multiset.card_cons, Multiset.map_cons,
              Multiset.sum_cons, ih]
            simp only [hx, ↓reduceIte]; ring
          · rw [Multiset.filter_cons_of_neg (p := P) t hx, Multiset.map_cons, Multiset.sum_cons,
              ih]
            simp only [hx, ↓reduceIte, zero_add]
      change ((Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ ∧ (ξ / w).im < 0)).card =
        (P₀.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ ∧ (ξ / w₀).im < 0)).card
      rw [hcard_as_sum (Y w).charpoly.roots (fun ξ => ξ ∈ Metric.ball r ρ ∧ (ξ / w).im < 0),
        hcard_as_sum P₀.roots (fun ξ => ξ ∈ Metric.ball r ρ ∧ (ξ / w₀).im < 0)]
      rw [multiset_sum_eq_sum_ball_filter (Y w).charpoly.roots P₀.roots.toFinset ρ' ind_w
          hballs_disj' (fun ζ hζ => by
            rcases hcov_w ζ hζ with ⟨ξ, hξ, hb⟩; exact ⟨ξ, Multiset.mem_toFinset.mpr hξ, hb⟩)]
      rw [multiset_sum_eq_sum_ball_filter P₀.roots P₀.roots.toFinset ρ' ind_0
          hballs_disj' (fun ξ hξ => ⟨ξ, Multiset.mem_toFinset.mpr hξ, Metric.mem_ball_self hρ'_pos⟩)]
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      have hξp : ξ ∈ P₀.roots := Multiset.mem_toFinset.mp hξ
      have hconst_w : ∀ ζ ∈ (Y w).charpoly.roots.filter (fun z => z ∈ Metric.ball ξ ρ'),
          ind_w ζ = ind_0 ξ := by
        intro ζ hζ
        have hζb : ζ ∈ Metric.ball ξ ρ' := (Multiset.mem_filter.mp hζ).2
        by_cases hmem : ξ ∈ Metric.ball r ρ
        · have hζr : ζ ∈ Metric.ball r ρ := hρ'_in ξ hξp hmem (Metric.ball_subset_closedBall hζb)
          have hsg := hsign ξ hξ hmem ζ (Metric.ball_subset_closedBall hζb)
          simp only [ind_w, ind_0, hζr, hmem, true_and, hsg]
        · have hζnot : ζ ∉ Metric.ball r ρ := Set.disjoint_left.mp (hρ'_out ξ hξp hmem) hζb
          simp only [ind_w, ind_0, hζnot, hmem, false_and, ↓reduceIte]
      have hconst_0 : ∀ ζ ∈ P₀.roots.filter (fun z => z ∈ Metric.ball ξ ρ'),
          ind_0 ζ = ind_0 ξ := by
        intro ζ hζ
        have hζp : ζ ∈ P₀.roots := (Multiset.mem_filter.mp hζ).1
        have hζb : ζ ∈ Metric.ball ξ ρ' := (Multiset.mem_filter.mp hζ).2
        have hEq : ζ = ξ := by
          by_contra hne
          linarith [Metric.mem_ball.mp hζb, hρ'_disj ζ hζp ξ hξp hne]
        rw [hEq]
      have hsum_const : ∀ (u : Multiset ℂ) (f : ℂ → ℕ) (c : ℕ),
          (∀ x ∈ u, f x = c) → (u.map f).sum = u.card * c := by
        intro u f c hu
        induction u using Multiset.induction_on with
        | empty => simp
        | cons x u ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
            hu x (Multiset.mem_cons_self x u), ih fun y hy => hu y (Multiset.mem_cons_of_mem hy)]
          ring
      rw [hsum_const _ ind_w (ind_0 ξ) hconst_w, hsum_const _ ind_0 (ind_0 ξ) hconst_0, hcnt_w ξ hξp]
      have hP0_cnt : (P₀.roots.filter (fun z => z ∈ Metric.ball ξ ρ')).card = P₀.roots.count ξ := by
        have h2 : P₀.roots.filter (fun z => z ∈ Metric.ball ξ ρ') = P₀.roots.filter (fun z => ξ = z) := by
          refine Multiset.filter_congr fun z hz => ?_
          constructor
          · intro hb; by_contra hne
            linarith [Metric.mem_ball.mp hb, hρ'_disj z hz ξ hξp (Ne.symm hne)]
          · rintro rfl; exact Metric.mem_ball_self hρ'_pos
        rw [h2, Multiset.count_eq_card_filter_eq]
      rw [hP0_cnt]
    -- Apply connectedness of `Ω` to compare `cnt w` with `cnt (η * I)`!
    rcases h_imag_pt with ⟨η, hη_pos, hη_mem⟩
    intro w hw
    have heq_imag : cnt w = cnt ((η : ℂ) * Complex.I) :=
      eq_of_locallyConstant_on hΩ_conn cnt hloc hw hη_mem
    change cnt w = _
    rw [heq_imag]
    -- Evaluate `cnt (η * I)`: `(ξ / (η * I)).im = -ξ.re / η`!
    have him_div_I : ∀ ξ : ℂ, (ξ / ((η : ℂ) * Complex.I)).im = -ξ.re / η := by
      intro ξ
      have h1 : ξ / ((η : ℂ) * Complex.I) = -(ξ * Complex.I) / (η : ℂ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
        field_simp [hI, hηc]
        simp [Complex.I_sq]
      rw [h1, Complex.div_ofReal_im, Complex.neg_im, Complex.mul_I_im]
    by_cases hr_pos : 0 < r.re
    · simp only [hr_pos, ↓reduceIte]
      have hall_in : ((Y ((η : ℂ) * Complex.I)).charpoly.roots.filter
          (fun ξ => ξ ∈ Metric.ball r ρ ∧ (ξ / ((η : ℂ) * Complex.I)).im < 0)) =
          ((Y ((η : ℂ) * Complex.I)).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ)) := by
        refine Multiset.filter_congr fun ξ _ => ?_
        constructor
        · exact fun h => h.1
        · intro hball
          refine ⟨hball, ?_⟩
          rw [him_div_I]
          have hdist : |ξ.re - r.re| < ρ :=
            lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (ξ - r))
              (by simpa [dist_eq_norm] using Metric.mem_ball.mp hball)
          have hsep : 2 * ρ ≤ r.re := by
            have := hρ_nz r hrL hr_ne
            rwa [abs_of_pos hr_pos] at this
          have hξ_pos : 0 < ξ.re := by linarith [(abs_lt.mp hdist).1]
          exact div_neg_of_neg_of_pos (by linarith) hη_pos
      simp only [cnt, hall_in]
      exact (hY_near _ hη_mem).1 r hrL
    · simp only [hr_pos, ↓reduceIte]
      have hr_neg : r.re < 0 := by
        have hne0 : r.re ≠ 0 := fun h0 => hr_ne (Complex.ext h0 (hL_real r hrL))
        exact lt_of_le_of_ne (not_lt.mp hr_pos) hne0
      have hnone : ((Y ((η : ℂ) * Complex.I)).charpoly.roots.filter
          (fun ξ => ξ ∈ Metric.ball r ρ ∧ (ξ / ((η : ℂ) * Complex.I)).im < 0)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro ξ _ hpair
        have hdist : |ξ.re - r.re| < ρ :=
          lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (ξ - r))
            (by simpa [dist_eq_norm] using Metric.mem_ball.mp hpair.1)
        have hsep : 2 * ρ ≤ -r.re := by
          have := hρ_nz r hrL hr_ne
          rwa [abs_of_neg hr_neg] at this
        have hξ_neg : ξ.re < 0 := by linarith [(abs_lt.mp hdist).2]
        have hpos : 0 < (ξ / ((η : ℂ) * Complex.I)).im := by
          rw [him_div_I]; exact div_pos (by linarith) hη_pos
        linarith [hpair.2]
      simp only [cnt, hnone, Multiset.card_zero]
  -- Now sum the errors over all `r ∈ S`!
  intro w hw
  have hq_sel_sum : ((Y w).charpoly.roots.filter (fun ξ => (ξ / w).im < 0)).sum =
      ∑ r ∈ S, (((Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ)).filter
        (fun ξ => (ξ / w).im < 0)).sum := by
    let gw : ℂ → ℂ := fun ξ => if (ξ / w).im < 0 then ξ else 0
    have hfilt_as_map : ∀ t : Multiset ℂ,
        (t.filter (fun ξ => (ξ / w).im < 0)).sum = (t.map gw).sum := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | cons ξ t ih =>
        by_cases h : (ξ / w).im < 0
        · rw [Multiset.filter_cons_of_pos (p := fun z : ℂ => (z / w).im < 0) t h, Multiset.sum_cons, Multiset.map_cons,
            Multiset.sum_cons, ih]; simp [gw, h]
        · rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => (z / w).im < 0) t h, Multiset.map_cons, Multiset.sum_cons, ih]
          simp [gw, h]
    rw [hfilt_as_map]
    rw [multiset_sum_eq_sum_ball_filter (Y w).charpoly.roots S ρ gw hballs_disj
        (fun ξ hξ => by rcases (hY_near w hw).2 ξ hξ with ⟨r, hr, hb⟩
                        exact ⟨r, Multiset.mem_toFinset.mpr hr, hb⟩)]
    refine Finset.sum_congr rfl fun r _ => (hfilt_as_map _).symm
  have hL_pos_sum : (L.charpoly.roots.filter (fun r => 0 < r.re)).sum =
      ∑ r ∈ S, if 0 < r.re then (L.charpoly.roots.count r : ℂ) * r else 0 := by
    let gL : ℂ → ℂ := fun r => if 0 < r.re then r else 0
    have hfilt_as_map : ∀ t : Multiset ℂ, (t.filter (fun r => 0 < r.re)).sum = (t.map gL).sum := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | cons r t ih =>
        by_cases h : 0 < r.re
        · rw [Multiset.filter_cons_of_pos (p := fun z : ℂ => 0 < z.re) t h, Multiset.sum_cons, Multiset.map_cons,
            Multiset.sum_cons, ih]; simp [gL, h]
        · rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => 0 < z.re) t h, Multiset.map_cons, Multiset.sum_cons, ih]
          simp [gL, h]
    rw [hfilt_as_map]
    rw [multiset_sum_eq_sum_ball_filter L.charpoly.roots S ρ gL hballs_disj
        (fun r hr => ⟨r, Multiset.mem_toFinset.mpr hr, Metric.mem_ball_self hρ⟩)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrL : r ∈ L.charpoly.roots := Multiset.mem_toFinset.mp hr
    have hfilt : L.charpoly.roots.filter (fun z => z ∈ Metric.ball r ρ) =
        Multiset.replicate (L.charpoly.roots.count r) r := by
      have h2 : L.charpoly.roots.filter (fun z => z ∈ Metric.ball r ρ) =
          L.charpoly.roots.filter (fun z => r = z) := by
        refine Multiset.filter_congr fun z hz => ?_
        constructor
        · intro hb; by_contra hne
          linarith [Metric.mem_ball.mp hb, hρ_sep z hz r hrL (Ne.symm hne)]
        · rintro rfl; exact Metric.mem_ball_self hρ
      rw [h2, Multiset.filter_eq]
    rw [hfilt, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    by_cases hpos : 0 < r.re <;> simp [gL, hpos]
  rw [hq_sel_sum, hL_pos_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ r ∈ S,
      ‖(((Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ)).filter
          (fun ξ => (ξ / w).im < 0)).sum -
        (if 0 < r.re then (L.charpoly.roots.count r : ℂ) * r else 0)‖ ≤
      (L.charpoly.roots.count r : ℝ) * ρ := by
    intro r hr
    have hrL : r ∈ L.charpoly.roots := Multiset.mem_toFinset.mp hr
    set t := (Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ)
    set t_sel := t.filter (fun ξ => (ξ / w).im < 0)
    have htc : t.card = L.charpoly.roots.count r := (hY_near w hw).1 r hrL
    have htsel_eq : t_sel = (Y w).charpoly.roots.filter
        (fun ξ => ξ ∈ Metric.ball r ρ ∧ (ξ / w).im < 0) := by
      simp [t_sel, t, Multiset.filter_filter, and_comm]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Complex.zero_re, lt_irrefl, ↓reduceIte, sub_zero]
      have hbd := multiset_norm_sum_sub_const_le t_sel 0 ρ
        (fun ξ hξ => Metric.mem_ball.mp (Multiset.mem_filter.mp (Multiset.mem_filter.mp hξ).1).2)
      simp only [mul_zero, sub_zero] at hbd
      have hle_card : (t_sel.card : ℝ) ≤ (L.charpoly.roots.count 0 : ℝ) := by
        rw [← htc]; exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
      exact hbd.trans (mul_le_mul_of_nonneg_right hle_card hρ.le)
    · have hc_sel := hcnt_const r hr hr0 w hw
      rw [← htsel_eq] at hc_sel
      by_cases hr_pos : 0 < r.re
      · simp only [hr_pos, ↓reduceIte] at hc_sel ⊢
        have ht_all : t_sel = t :=
          Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (by rw [hc_sel, htc])
        rw [ht_all, ← htc]
        exact multiset_norm_sum_sub_const_le t r ρ
          (fun ξ hξ => Metric.mem_ball.mp (Multiset.mem_filter.mp hξ).2)
      · simp only [hr_pos, ↓reduceIte] at hc_sel ⊢
        have ht_nil : t_sel = 0 := Multiset.card_eq_zero.mp hc_sel
        rw [ht_nil]
        simp only [Multiset.sum_zero, sub_zero, norm_zero]
        positivity
  calc ‖∑ r ∈ S, ((((Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ)).filter
          (fun ξ => (ξ / w).im < 0)).sum -
        (if 0 < r.re then (L.charpoly.roots.count r : ℂ) * r else 0))‖
      ≤ ∑ r ∈ S, ‖(((Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ)).filter
          (fun ξ => (ξ / w).im < 0)).sum -
        (if 0 < r.re then (L.charpoly.roots.count r : ℂ) * r else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ S, (L.charpoly.roots.count r : ℝ) * ρ := Finset.sum_le_sum hterm
    _ = (∑ r ∈ S, (L.charpoly.roots.count r : ℝ)) * ρ := (Finset.sum_mul _ _ _).symm
    _ = (d : ℝ) * ρ := by
        congr 1
        have hsum : ∑ r ∈ S, L.charpoly.roots.count r = d := by
          rw [Multiset.toFinset_sum_count_eq, monic_roots_card, Matrix.charpoly_natDegree_eq_dim,
            Fintype.card_fin]
        exact_mod_cast hsum

/-- Charpoly of the pole limit matrix `S * P_lam` in the pinching eigenbasis. -/
lemma charpoly_pole_limit_mat {d : ℕ} (a_vec d_vec : Fin d → ℝ) (S : Mat d) (b lam : ℝ)
    (hS_pinch : ∀ i j : Fin d, a_vec i = a_vec j →
      S i j = if i = j then ((d_vec i - b : ℝ) : ℂ) else 0) :
    (S * Matrix.diagonal (fun i => if a_vec i = lam then (1 : ℂ) else 0)).charpoly =
      ∏ i : Fin d, (X - C (if a_vec i = lam then ((d_vec i - b : ℝ) : ℂ) else 0)) := by
  let M : Matrix (Fin d) (Fin d) ℂ :=
    S * Matrix.diagonal (fun i => if a_vec i = lam then (1 : ℂ) else 0)
  let e : {i : Fin d // a_vec i = lam} ⊕ {i : Fin d // a_vec i ≠ lam} ≃ Fin d :=
    Equiv.sumCompl (fun i : Fin d => a_vec i = lam)
  rw [← Matrix.charpoly_reindex e.symm M]
  let D1 : Matrix {i : Fin d // a_vec i = lam} {i : Fin d // a_vec i = lam} ℂ :=
    Matrix.diagonal (fun i => ((d_vec i.1 - b : ℝ) : ℂ))
  have hblock : M.reindex e.symm e.symm =
      Matrix.fromBlocks D1 0 (Matrix.of fun i j => M i.1 j.1) 0 := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, M, D1, e, Equiv.sumCompl_apply_inl, Matrix.mul_diagonal,
        j.2, ↓reduceIte, mul_one, Matrix.diagonal_apply]
      rw [hS_pinch i.1 j.1 (i.2.trans j.2.symm)]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [hij, hne]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M, e, Equiv.sumCompl_apply_inl,
        Equiv.sumCompl_apply_inr, Matrix.mul_diagonal, j.2, ↓reduceIte, mul_zero]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply, e, Equiv.sumCompl_apply_inr,
        Equiv.sumCompl_apply_inl]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, M, e, Equiv.sumCompl_apply_inr,
        Matrix.mul_diagonal, j.2, ↓reduceIte, mul_zero]
  rw [hblock, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal, Matrix.charpoly_zero]
  have hpow : (X : ℂ[X]) ^ Fintype.card {i : Fin d // a_vec i ≠ lam} =
      ∏ _i : {i : Fin d // a_vec i ≠ lam}, (X - C (0 : ℂ)) := by
    simp
  rw [hpow]
  have hprod_sum :
      (∏ i : {i : Fin d // a_vec i = lam}, (X - C ((d_vec i.1 - b : ℝ) : ℂ))) *
        (∏ _i : {i : Fin d // a_vec i ≠ lam}, (X - C (0 : ℂ))) =
      ∏ x : {i : Fin d // a_vec i = lam} ⊕ {i : Fin d // a_vec i ≠ lam},
        (X - C (if a_vec (e x) = lam then ((d_vec (e x) - b : ℝ) : ℂ) else 0)) := by
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by simp [e, i.2]
    · refine Finset.prod_congr rfl fun i _ => by simp [e, i.2]
  rw [hprod_sum]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

/-- Helper: positive-part sum from a product of real linear factors. -/
lemma sum_pos_re_roots_prod_real {d : ℕ} (f : Fin d → ℝ) :
    ((∏ i : Fin d, (X - C (f i : ℂ))).roots.filter (fun r : ℂ => 0 < r.re)).sum =
      ((∑ i : Fin d, max (f i) 0 : ℝ) : ℂ) := by
  have hroots : (∏ i : Fin d, (X - C (f i : ℂ))).roots =
      Finset.univ.val.map (fun i => (f i : ℂ)) := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  rw [hroots, Complex.ofReal_sum]
  have haux : ∀ s : Finset (Fin d),
      ((s.val.map (fun i => (f i : ℂ))).filter (fun r : ℂ => 0 < r.re)).sum =
        ∑ i ∈ s, ((max (f i) 0 : ℝ) : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.sum_insert ha]
      by_cases hpos : 0 < f a
      · have hre : 0 < ((f a : ℂ)).re := by simpa using hpos
        rw [Multiset.filter_cons_of_pos (p := fun r : ℂ => 0 < r.re) (s.val.map fun i => (f i : ℂ)) hre,
          Multiset.sum_cons, ih, max_eq_left hpos.le]
      · have hre : ¬ (0 < ((f a : ℂ)).re) := by simpa using hpos
        rw [Multiset.filter_cons_of_neg (p := fun r : ℂ => 0 < r.re) (s.val.map fun i => (f i : ℂ)) hre,
          ih, max_eq_right (not_lt.mp hpos), Complex.ofReal_zero, zero_add]
  exact haux Finset.univ

/-- Nonzero eigenvalues of `resProd a_vec S z` for `Im z > 0` are strictly non-real. -/
lemma resProd_nonzero_root_im_ne_zero {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d} (hS : S.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) {μ : ℂ} (hμ : μ ∈ (resProd a_vec S z).charpoly.roots) (hμ0 : μ ≠ 0) :
    μ.im ≠ 0 := by
  rw [charpoly_resProd_eq_red a_vec hS z] at hμ
  have hne1 : (redResProd a_vec hS z).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hne2 : (X : ℂ[X]) ^ Fintype.card {i : Fin d // ¬ hS.eigenvalues i ≠ 0} ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Multiset.mem_add] at hμ
  have hred : μ ∈ (redResProd a_vec hS z).charpoly.roots := by
    rcases hμ with h | h
    · exact h
    · rw [Polynomial.roots_pow, Polynomial.roots_X, Multiset.mem_nsmul] at h
      exact False.elim (hμ0 (Multiset.mem_singleton.mp h.2))
  intro him0
  have hμ_real : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him0])
  have hev : (redResProd a_vec hS z).charpoly.eval (μ.re : ℂ) = 0 := by
    rw [← hμ_real]; exact Polynomial.isRoot_of_mem_roots hred
  exact redResProd_no_real_eigenvalue a_vec hS hz μ.re hev

lemma multiset_scaled_filter_sum (s : Multiset ℂ) {w : ℂ} (hw : w ≠ 0) :
    ((s.map (w * ·)).filter (fun ξ => (ξ / w).im < 0)).sum =
      w * (s.filter (fun μ => μ.im < 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons μ t ih =>
    rw [Multiset.map_cons]
    have hdiv : w * μ / w = μ := mul_div_cancel_left₀ μ hw
    by_cases h : μ.im < 0
    · have h' : (w * μ / w).im < 0 := by rwa [hdiv]
      rw [Multiset.filter_cons_of_pos (p := fun ξ : ℂ => (ξ / w).im < 0) (t.map (w * ·)) h',
        Multiset.filter_cons_of_pos (p := fun z : ℂ => z.im < 0) t h,
        Multiset.sum_cons, Multiset.sum_cons, ih]
      ring
    · have h' : ¬ ((w * μ / w).im < 0) := by rwa [hdiv]
      rw [Multiset.filter_cons_of_neg (p := fun ξ : ℂ => (ξ / w).im < 0) (t.map (w * ·)) h',
        Multiset.filter_cons_of_neg (p := fun z : ℂ => z.im < 0) t h, ih]

lemma exists_root_sep_nz_radius {d : ℕ} (L : Mat d)
    (hL_real : ∀ r ∈ L.charpoly.roots, r.im = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, (d : ℝ) * ρ < ε ∧
      (∀ r₁ ∈ L.charpoly.roots, ∀ r₂ ∈ L.charpoly.roots, r₁ ≠ r₂ → 2 * ρ ≤ dist r₁ r₂) ∧
      (∀ r ∈ L.charpoly.roots, r ≠ 0 → 2 * ρ ≤ |r.re|) := by
  let nz : Finset ℂ := L.charpoly.roots.toFinset.filter (fun r => r ≠ 0)
  have he0 : 0 < ε / (2 * (d + 1 : ℝ)) := by positivity
  have hex_e1 : ∃ e₁ > 0, e₁ < ε / (d + 1 : ℝ) ∧
      ∀ r ∈ L.charpoly.roots, r ≠ 0 → 2 * e₁ ≤ |r.re| := by
    by_cases hne : nz.Nonempty
    · obtain ⟨r₀, hr₀, hmin⟩ := nz.exists_min_image (fun r => |r.re|) hne
      have hr₀_mem : r₀ ∈ L.charpoly.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr₀).1
      have hr₀_ne : r₀ ≠ 0 := (Finset.mem_filter.mp hr₀).2
      have hr₀_re : r₀.re ≠ 0 := fun h0 => hr₀_ne (Complex.ext h0 (hL_real r₀ hr₀_mem))
      have hr₀_pos : 0 < |r₀.re| / 2 := half_pos (abs_pos.mpr hr₀_re)
      refine ⟨min (ε / (2 * (d + 1 : ℝ))) (|r₀.re| / 2), lt_min he0 hr₀_pos, ?_, ?_⟩
      · have h1 : min (ε / (2 * (d + 1 : ℝ))) (|r₀.re| / 2) ≤ ε / (2 * (d + 1 : ℝ)) := min_le_left _ _
        have hd1 : (0 : ℝ) < d + 1 := by positivity
        have h2 : ε / (2 * (d + 1 : ℝ)) < ε / (d + 1 : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hd1]; nlinarith
        linarith
      · intro r hr hne_r
        have hm : r ∈ nz := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hne_r⟩
        have hle := hmin r hm
        have hmin_r : min (ε / (2 * (d + 1 : ℝ))) (|r₀.re| / 2) ≤ |r₀.re| / 2 := min_le_right _ _
        linarith
    · refine ⟨ε / (2 * (d + 1 : ℝ)), he0, ?_, fun r hr hne_r => False.elim ?_⟩
      · have hd1 : (0 : ℝ) < d + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hd1]; nlinarith
      · exact hne ⟨r, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hne_r⟩⟩
  rcases hex_e1 with ⟨e₁, he₁_pos, he₁_lt, he₁_nz⟩
  obtain ⟨ρ, hρ_pos, hρ_le, hρ_sep⟩ := exists_root_sep_radius L.charpoly e₁ he₁_pos
  refine ⟨ρ, hρ_pos, ?_, hρ_sep, fun r hr hne_r => by linarith [he₁_nz r hr hne_r]⟩
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  calc (d : ℝ) * ρ ≤ (d : ℝ) * e₁ := mul_le_mul_of_nonneg_left hρ_le (Nat.cast_nonneg d)
    _ ≤ (d + 1 : ℝ) * e₁ := by nlinarith
    _ < (d + 1 : ℝ) * (ε / (d + 1 : ℝ)) := mul_lt_mul_of_pos_left he₁_lt hd1
    _ = ε := mul_div_cancel₀ ε hd1.ne'

/-- Pole limit of `(z - lam) * lowerEigSum` as `z → lam` from the upper half-plane. -/
lemma lowerEigSum_pole_tendsto {d : ℕ} (a_vec d_vec : Fin d → ℝ) {B : Mat d} (hB : B.IsHermitian)
    (hB_pinch : ∀ i j : Fin d, a_vec i = a_vec j → B i j = if i = j then (d_vec i : ℂ) else 0)
    (b lam : ℝ) :
    Tendsto (fun z : ℂ => (z - (lam : ℂ)) * lowerEigSum a_vec (B - (b : ℂ) • (1 : Mat d)) z)
      (𝓝[{z : ℂ | 0 < z.im}] (lam : ℂ))
      (𝓝 (((∑ i : Fin d, if a_vec i = lam then max (d_vec i - b) 0 else 0 : ℝ) : ℂ))) := by
  set S : Mat d := B - (b : ℂ) • (1 : Mat d)
  have hS : S.IsHermitian := by
    change Sᴴ = S
    simp only [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hB.eq, RCLike.star_def, Complex.conj_ofReal]
  have hS_pinch : ∀ i j : Fin d, a_vec i = a_vec j →
      S i j = if i = j then ((d_vec i - b : ℝ) : ℂ) else 0 := by
    intro i j hij
    simp only [S, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hB_pinch i j hij]
    by_cases h : i = j <;> simp [h]
  let L : Mat d := S * Matrix.diagonal (fun i => if a_vec i = lam then (1 : ℂ) else 0)
  have hL_cp := charpoly_pole_limit_mat a_vec d_vec S b lam hS_pinch
  have hL_roots : L.charpoly.roots =
      Finset.univ.val.map (fun i => ((if a_vec i = lam then d_vec i - b else 0 : ℝ) : ℂ)) := by
    have h1 : L.charpoly = ∏ i : Fin d,
        (X - C ((if a_vec i = lam then d_vec i - b else 0 : ℝ) : ℂ)) := by
      rw [hL_cp]; refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hL_real : ∀ r ∈ L.charpoly.roots, r.im = 0 := by
    intro r hr; rw [hL_roots] at hr
    rcases Multiset.mem_map.mp hr with ⟨i, _, rfl⟩; simp
  have hL_pos_sum : (L.charpoly.roots.filter (fun r => 0 < r.re)).sum =
      ((∑ i : Fin d, if a_vec i = lam then max (d_vec i - b) 0 else 0 : ℝ) : ℂ) := by
    have h1 : L.charpoly = ∏ i : Fin d,
        (X - C ((if a_vec i = lam then d_vec i - b else 0 : ℝ) : ℂ)) := by
      rw [hL_cp]; refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1, sum_pos_re_roots_prod_real]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [← hL_pos_sum]
  let Y : ℂ → Mat d := fun w =>
    S * Matrix.diagonal (fun j => if a_vec j = lam then (1 : ℂ) else w * ((lam : ℂ) + w - (a_vec j : ℂ))⁻¹)
  have hY_0 : Y 0 = L := by
    ext i j
    simp only [Y, L, Matrix.mul_diagonal]
    by_cases hj : a_vec j = lam <;> simp [hj]
  have hY_eq : ∀ w : ℂ, w ≠ 0 → Y w = w • resProd a_vec S ((lam : ℂ) + w) := by
    intro w hw
    ext i j
    simp only [Y, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, resProd]
    by_cases hj : a_vec j = lam
    · simp only [hj, ↓reduceIte, mul_one]
      have hsub : (lam : ℂ) + w - (lam : ℂ) = w := by ring
      rw [hsub]
      calc S i j = S i j * (w * w⁻¹) := by rw [mul_inv_cancel₀ hw, mul_one]
        _ = w * (S i j * w⁻¹) := by ring
    · simp only [hj, ↓reduceIte]; ring
  have hY_cont0 : ContinuousAt Y 0 := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have hrew : (fun w : ℂ => Y w i j) =
        fun w => S i j * (if a_vec j = lam then (1 : ℂ) else w * ((lam : ℂ) + w - (a_vec j : ℂ))⁻¹) := by
      ext w; simp [Y, Matrix.mul_diagonal]
    rw [hrew]
    by_cases hj : a_vec j = lam
    · simp only [hj, ↓reduceIte]; exact continuousAt_const
    · simp only [hj, ↓reduceIte]
      refine continuousAt_const.mul (continuousAt_id.mul (ContinuousAt.inv₀ ?_ ?_))
      · exact (continuousAt_const.add continuousAt_id).sub continuousAt_const
      · simp only [add_zero]
        exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm hj))
  have hY_cont_uhp : ContinuousOn Y {w : ℂ | 0 < w.im} := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hrew : (fun w : ℂ => Y w i j) =
        fun w => S i j * (if a_vec j = lam then (1 : ℂ) else w * ((lam : ℂ) + w - (a_vec j : ℂ))⁻¹) := by
      ext w; simp [Y, Matrix.mul_diagonal]
    rw [hrew]
    by_cases hj : a_vec j = lam
    · simp only [hj, ↓reduceIte]; exact continuousOn_const
    · simp only [hj, ↓reduceIte]
      refine continuousOn_const.mul (continuousOn_id.mul (ContinuousOn.inv₀ ?_ ?_))
      · exact (continuousOn_const.add continuousOn_id).sub continuousOn_const
      · intro w hw h0
        have him := congrArg Complex.im h0
        simp at him
        have hw' : 0 < w.im := hw
        linarith
  have hY_noreal : ∀ w : ℂ, 0 < w.im → ∀ ξ ∈ (Y w).charpoly.roots, ξ ≠ 0 → (ξ / w).im ≠ 0 := by
    intro w hw ξ hξ hξ0
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
    rw [hY_eq w hw0, charpoly_smul_roots hw0] at hξ
    rcases Multiset.mem_map.mp hξ with ⟨μ, hμ, rfl⟩
    have hμ0 : μ ≠ 0 := fun h0 => hξ0 (by simp [h0])
    rw [mul_div_cancel_left₀ μ hw0]
    exact resProd_nonzero_root_im_ne_zero a_vec hS (by simpa using hw) hμ hμ0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, hρ_pos, hdρ_lt, hρ_sep, hρ_nz⟩ := exists_root_sep_nz_radius L hL_real hε
  obtain ⟨δ, hδ_pos, hδ_near⟩ := roots_near_monic L.charpoly (Matrix.charpoly_monic L) ρ hρ_pos hρ_sep
  have hL_deg : L.charpoly.natDegree = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hall_w : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ),
      ∀ k < L.charpoly.natDegree, ‖(Y w).charpoly.coeff k - L.charpoly.coeff k‖ < δ := by
    rw [hL_deg]
    have hfin : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ),
        ∀ k ∈ Finset.range d, ‖(Y w).charpoly.coeff k - L.charpoly.coeff k‖ < δ :=
      (Filter.eventually_all_finset (Finset.range d)).mpr fun k _ => by
        have hca : ContinuousAt (fun w => (Y w).charpoly.coeff k) 0 :=
          (continuous_charpoly_coeff k).continuousAt.comp hY_cont0
        simpa [dist_eq_norm, hY_0] using Metric.tendsto_nhds.mp hca.tendsto δ hδ_pos
    exact hfin.mono fun w h k hk => h k (Finset.mem_range.mpr hk)
  rcases Metric.eventually_nhds_iff.mp hall_w with ⟨r₀, hr₀_pos, hr₀⟩
  let Ω : Set ℂ := {w : ℂ | 0 < w.im ∧ ‖w‖ < r₀}
  have hΩ_open : IsOpen Ω := by
    change IsOpen ({w : ℂ | 0 < w.im} ∩ {w : ℂ | ‖w‖ < r₀})
    exact (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_norm continuous_const)
  have hΩ_conv : Convex ℝ Ω := by
    have h1 : Convex ℝ {w : ℂ | 0 < w.im} := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      by_cases ha0 : a = 0
      · subst ha0; simp only [zero_add] at hab; subst hab; simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hby : 0 ≤ b * y.im := mul_nonneg hb hy.le
        have hax : 0 < a * x.im := mul_pos ha_pos hx
        linarith
    have h2 : Convex ℝ {w : ℂ | ‖w‖ < r₀} := by
      convert convex_ball (0 : ℂ) r₀ using 1
      ext w; simp [Metric.mem_ball, dist_zero_right]
    exact h1.inter h2
  have h_imag : ∃ η : ℝ, 0 < η ∧ (η : ℂ) * Complex.I ∈ Ω := by
    refine ⟨r₀ / 2, half_pos hr₀_pos, ?_, ?_⟩
    · simp; linarith
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr₀_pos)]
      linarith
  have hY_near : ∀ w ∈ Ω,
      (∀ r ∈ L.charpoly.roots,
        ((Y w).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ)).card = L.charpoly.roots.count r) ∧
      (∀ ξ ∈ (Y w).charpoly.roots, ∃ r ∈ L.charpoly.roots, ξ ∈ Metric.ball r ρ) := by
    intro w hw
    have hw_dist : dist w 0 < r₀ := by simpa [dist_zero_right] using hw.2
    have hdeg_w : (Y w).charpoly.natDegree = L.charpoly.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hL_deg]
    exact hδ_near _ (Matrix.charpoly_monic _) hdeg_w (hr₀ hw_dist)
  have hclose := scaled_lowerEigSum_close Y L hL_real Ω hΩ_open hΩ_conv.isPreconnected
    (fun w hw => hw.1) (hY_cont_uhp.mono fun w hw => hw.1) (fun w hw => hY_noreal w hw.1)
    h_imag ρ hρ_pos hρ_sep hρ_nz hY_near
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (lam : ℂ) hr₀_pos] with z hz hz_im
  set w : ℂ := z - (lam : ℂ)
  have hw_im : 0 < w.im := by simpa [w] using hz_im
  have hw_norm : ‖w‖ < r₀ := by simpa [w, Metric.mem_ball, dist_eq_norm] using hz
  have hw_mem : w ∈ Ω := ⟨hw_im, hw_norm⟩
  have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw_im
  have hlamw : (lam : ℂ) + w = z := by ring
  have heq_sum : ((Y w).charpoly.roots.filter (fun ξ => (ξ / w).im < 0)).sum =
      w * lowerEigSum a_vec S z := by
    rw [hY_eq w hw0, charpoly_smul_roots hw0, multiset_scaled_filter_sum _ hw0, hlamw]
    rfl
  rw [dist_eq_norm, ← heq_sum]
  exact lt_of_le_of_lt (hclose w hw_mem) hdρ_lt

/-- Charpoly of any Hermitian matrix factors into real linear factors of its eigenvalues. -/
lemma hermitian_charpoly_eq_prod {d : ℕ} {M : Mat d} (hM : M.IsHermitian) :
    M.charpoly = ∏ j : Fin d, (X - C (hM.eigenvalues j : ℂ)) := by
  set U := hM.eigenvectorUnitary
  set D : Mat d := Matrix.diagonal (fun j => (hM.eigenvalues j : ℂ))
  have hspec : M = U.val * D * star U.val := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.spectral_theorem
  calc M.charpoly = (U.val * (D * star U.val)).charpoly := by rw [hspec, Matrix.mul_assoc]
    _ = (D * star U.val * U.val).charpoly := Matrix.charpoly_mul_comm _ _
    _ = D.charpoly := by rw [Matrix.mul_assoc, Unitary.coe_star_mul_self U, Matrix.mul_one]
    _ = ∏ j : Fin d, (X - C (hM.eigenvalues j : ℂ)) := Matrix.charpoly_diagonal _

lemma hermitian_sub_smul_charpoly {d : ℕ} {B : Mat d} (hB : B.IsHermitian) (b : ℝ) :
    (B - (b : ℂ) • (1 : Mat d)).charpoly =
      ∏ j : Fin d, (X - C ((hB.eigenvalues j - b : ℝ) : ℂ)) := by
  set U := hB.eigenvectorUnitary
  set D : Mat d := Matrix.diagonal (fun j => ((hB.eigenvalues j - b : ℝ) : ℂ))
  have hspec : B = U.val * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) * star U.val := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
  have hS_spec : B - (b : ℂ) • (1 : Mat d) = U.val * D * star U.val := by
    have h1 : (b : ℂ) • (1 : Mat d) = U.val * Matrix.diagonal (fun _ : Fin d => (b : ℂ)) * star U.val := by
      have hdiag_b : Matrix.diagonal (fun _ : Fin d => (b : ℂ)) = (b : ℂ) • (1 : Mat d) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
      rw [hdiag_b, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  calc (B - (b : ℂ) • (1 : Mat d)).charpoly
      = (U.val * (D * star U.val)).charpoly := by rw [hS_spec, Matrix.mul_assoc]
    _ = (D * star U.val * U.val).charpoly := Matrix.charpoly_mul_comm _ _
    _ = D.charpoly := by rw [Matrix.mul_assoc, Unitary.coe_star_mul_self U, Matrix.mul_one]
    _ = ∏ j : Fin d, (X - C ((hB.eigenvalues j - b : ℝ) : ℂ)) := Matrix.charpoly_diagonal _

lemma sum_fn_eigenvalues_eq_of_charpoly_prod {d : ℕ} {M : Mat d} (hM : M.IsHermitian)
    (v : Fin d → ℝ) (hcp : M.charpoly = ∏ j : Fin d, (X - C (v j : ℂ))) (f : ℝ → ℝ) :
    ∑ j : Fin d, f (hM.eigenvalues j) = ∑ j : Fin d, f (v j) := by
  have hroots1 : M.charpoly.roots = Finset.univ.val.map (fun j => (hM.eigenvalues j : ℂ)) := by
    rw [hermitian_charpoly_eq_prod hM,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hroots2 : M.charpoly.roots = Finset.univ.val.map (fun j => (v j : ℂ)) := by
    rw [hcp,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hmult : Finset.univ.val.map (fun j => (hM.eigenvalues j : ℂ)) =
      Finset.univ.val.map (fun j => (v j : ℂ)) := hroots1.symm.trans hroots2
  have hsum := congrArg (fun s : Multiset ℂ => (s.map (fun z : ℂ => f z.re)).sum) hmult
  simpa [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using hsum

lemma trace_cfc_re_eq_of_charpoly_eq {d : ℕ} {M₁ M₂ : Mat d}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (hcp : M₁.charpoly = M₂.charpoly) (f : ℝ → ℝ) :
    (cfc f M₁).trace.re = (cfc f M₂).trace.re := by
  rw [trace_cfc_re hM₁ f, trace_cfc_re hM₂ f]
  exact sum_fn_eigenvalues_eq_of_charpoly_prod hM₁ hM₂.eigenvalues
    (hcp.trans (hermitian_charpoly_eq_prod hM₂)) f

/-- Infinity limit of `z * lowerEigSum` as `‖z‖ → ∞` in the open upper half-plane. -/
lemma lowerEigSum_inf_tendsto {d : ℕ} (a_vec : Fin d → ℝ) {B : Mat d} (hB : B.IsHermitian) (b : ℝ) :
    Tendsto (fun z : ℂ => z * lowerEigSum a_vec (B - (b : ℂ) • (1 : Mat d)) z)
      (Filter.comap norm Filter.atTop ⊓ Filter.principal {z : ℂ | 0 < z.im})
      (𝓝 (((∑ j : Fin d, max (hB.eigenvalues j - b) 0 : ℝ) : ℂ))) := by
  set S : Mat d := B - (b : ℂ) • (1 : Mat d)
  have hS : S.IsHermitian := by
    change Sᴴ = S
    simp only [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hB.eq, RCLike.star_def, Complex.conj_ofReal]
  have hS_cp : S.charpoly = ∏ j : Fin d, (X - C ((hB.eigenvalues j - b : ℝ) : ℂ)) :=
    hermitian_sub_smul_charpoly hB b
  have hS_roots : S.charpoly.roots =
      Finset.univ.val.map (fun j => ((hB.eigenvalues j - b : ℝ) : ℂ)) := by
    rw [hS_cp,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hS_real : ∀ r ∈ S.charpoly.roots, r.im = 0 := by
    intro r hr; rw [hS_roots] at hr
    rcases Multiset.mem_map.mp hr with ⟨j, _, rfl⟩; simp
  have hS_pos_sum : (S.charpoly.roots.filter (fun r => 0 < r.re)).sum =
      ((∑ j : Fin d, max (hB.eigenvalues j - b) 0 : ℝ) : ℂ) := by
    rw [hS_cp]; exact sum_pos_re_roots_prod_real (fun j => hB.eigenvalues j - b)
  rw [← hS_pos_sum]
  let Y : ℂ → Mat d := fun z => S * Matrix.diagonal (fun j => (1 - (a_vec j : ℂ) / z)⁻¹)
  have hY_eq : ∀ z : ℂ, z ≠ 0 → Y z = z • resProd a_vec S z := by
    intro z hz
    ext i j
    simp only [Y, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, resProd]
    have hsub : z - (a_vec j : ℂ) = z * (1 - (a_vec j : ℂ) / z) := by
      field_simp [hz]
    rw [hsub, mul_inv]
    calc S i j * (1 - (a_vec j : ℂ) / z)⁻¹
        = (z * z⁻¹) * (S i j * (1 - (a_vec j : ℂ) / z)⁻¹) := by rw [mul_inv_cancel₀ hz, one_mul]
      _ = z * (S i j * (z⁻¹ * (1 - (a_vec j : ℂ) / z)⁻¹)) := by ring
  have hdiv_zero : ∀ c : ℂ, Tendsto (fun z : ℂ => c / z) (Filter.comap norm Filter.atTop) (𝓝 (0 : ℂ)) := by
    intro c
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    filter_upwards [Filter.Ioi_mem_atTop (‖c‖ / ε)] with R hR z hz
    have hzn : ‖c‖ / ε < ‖z‖ := by rwa [hz]
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hzn
    rw [dist_zero_right, norm_div]
    exact (div_lt_iff₀ hz_pos).mpr ((div_lt_iff₀ hε).mp hzn |>.trans_eq (mul_comm _ _))
  have hY_lim : Tendsto Y (Filter.comap norm Filter.atTop) (𝓝 S) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hrew : (fun z : ℂ => Y z i j) = fun z => S i j * (1 - (a_vec j : ℂ) / z)⁻¹ := by
      ext z; simp [Y, Matrix.mul_diagonal]
    rw [hrew]
    have h1 : Tendsto (fun z : ℂ => 1 - (a_vec j : ℂ) / z) (Filter.comap norm Filter.atTop) (𝓝 (1 : ℂ)) := by
      simpa using tendsto_const_nhds.sub (hdiv_zero (a_vec j : ℂ))
    have h2 : Tendsto (fun z : ℂ => (1 - (a_vec j : ℂ) / z)⁻¹) (Filter.comap norm Filter.atTop) (𝓝 (1 : ℂ)) := by
      simpa using h1.inv₀ one_ne_zero
    simpa using tendsto_const_nhds.mul h2
  have hY_cont_uhp : ContinuousOn Y {z : ℂ | 0 < z.im} := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hrew : (fun z : ℂ => Y z i j) = fun z => S i j * (1 - (a_vec j : ℂ) / z)⁻¹ := by
      ext z; simp [Y, Matrix.mul_diagonal]
    rw [hrew]
    have hne_z : ∀ z ∈ {z : ℂ | 0 < z.im}, z ≠ 0 := fun z hz h0 => by simp [h0] at hz
    refine continuousOn_const.mul (ContinuousOn.inv₀
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id hne_z)) ?_)
    intro z hz h0
    have hz0 : z ≠ 0 := hne_z z hz
    have heq : z = (a_vec j : ℂ) := by
      have : (a_vec j : ℂ) / z = 1 := (sub_eq_zero.mp h0).symm
      exact ((div_eq_one_iff_eq hz0).mp this).symm
    have him := congrArg Complex.im heq
    simp at him
    have hz' : 0 < z.im := hz
    linarith
  have hY_noreal : ∀ z : ℂ, 0 < z.im → ∀ ξ ∈ (Y z).charpoly.roots, ξ ≠ 0 → (ξ / z).im ≠ 0 := by
    intro z hz ξ hξ hξ0
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
    rw [hY_eq z hz0, charpoly_smul_roots hz0] at hξ
    rcases Multiset.mem_map.mp hξ with ⟨μ, hμ, rfl⟩
    have hμ0 : μ ≠ 0 := fun h0 => hξ0 (by simp [h0])
    rw [mul_div_cancel_left₀ μ hz0]
    exact resProd_nonzero_root_im_ne_zero a_vec hS hz hμ hμ0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, hρ_pos, hdρ_lt, hρ_sep, hρ_nz⟩ := exists_root_sep_nz_radius S hS_real hε
  obtain ⟨δ, hδ_pos, hδ_near⟩ := roots_near_monic S.charpoly (Matrix.charpoly_monic S) ρ hρ_pos hρ_sep
  have hS_deg : S.charpoly.natDegree = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hall_z : ∀ᶠ z : ℂ in Filter.comap norm Filter.atTop,
      ∀ k < S.charpoly.natDegree, ‖(Y z).charpoly.coeff k - S.charpoly.coeff k‖ < δ := by
    rw [hS_deg]
    have hfin : ∀ᶠ z : ℂ in Filter.comap norm Filter.atTop,
        ∀ k ∈ Finset.range d, ‖(Y z).charpoly.coeff k - S.charpoly.coeff k‖ < δ :=
      (Filter.eventually_all_finset (Finset.range d)).mpr fun k _ => by
        have ht : Tendsto (fun z => (Y z).charpoly.coeff k) (Filter.comap norm Filter.atTop)
            (𝓝 (S.charpoly.coeff k)) :=
          ((continuous_charpoly_coeff k).continuousAt.tendsto).comp hY_lim
        simpa [dist_eq_norm] using Metric.tendsto_nhds.mp ht δ hδ_pos
    exact hfin.mono fun z h k hk => h k (Finset.mem_range.mpr hk)
  rw [Filter.eventually_comap] at hall_z
  rcases Filter.eventually_atTop.mp hall_z with ⟨R₁, hR₁⟩
  set R₀ : ℝ := max R₁ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Ω : Set ℂ := {z : ℂ | 0 < z.im ∧ R₀ < ‖z‖}
  have hΩ_open : IsOpen Ω := by
    change IsOpen ({z : ℂ | 0 < z.im} ∩ {z : ℂ | R₀ < ‖z‖})
    exact (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_const continuous_norm)
  have hΩ_conn : IsPreconnected Ω := by
    let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hφ_cont : Continuous φ :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    let T : Set (ℝ × ℝ) := Set.Ioi R₀ ×ˢ Set.Ioo 0 Real.pi
    have hT_conn : IsPreconnected T := isPreconnected_Ioi.prod isPreconnected_Ioo
    have himg : φ '' T = Ω := by
      ext z
      constructor
      · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
        have hr_pos : 0 < r := lt_trans hR₀_pos hr
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
            (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
          rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        refine ⟨?_, ?_⟩
        · have him : (φ (r, θ)).im = r * Real.sin θ := by
            change ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ
            rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
          rw [him]
          exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
        · simp only [φ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr
      · intro hz
        refine ⟨(‖z‖, z.arg), ⟨hz.2, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
        have hzn_pos : 0 < ‖z‖ := lt_trans hR₀_pos hz.2
        have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) =
            (Real.cos z.arg : ℂ) + (Real.sin z.arg : ℂ) * Complex.I := by
          rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        have hzim : z.im = ‖z‖ * Real.sin z.arg := by
          conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
          rw [hexp]; simp
        have hsin_pos : 0 < Real.sin z.arg := by
          by_contra hle
          have hmul : ‖z‖ * Real.sin z.arg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hzn_pos.le (not_lt.mp hle)
          linarith [hz.1]
        constructor
        · by_contra hle
          have hnonneg : 0 ≤ -z.arg := by linarith
          have hle_pi : -z.arg ≤ Real.pi := by linarith [Complex.neg_pi_lt_arg z]
          have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hle_pi
          rw [Real.sin_neg] at hsn
          linarith
        · exact lt_of_le_of_ne (Complex.arg_le_pi z) fun heq => by
            change z.arg = Real.pi at heq
            rw [heq, Real.sin_pi] at hsin_pos; linarith
    rw [← himg]
    exact hT_conn.image φ hφ_cont.continuousOn
  have h_imag : ∃ η : ℝ, 0 < η ∧ (η : ℂ) * Complex.I ∈ Ω := by
    refine ⟨R₀ + 1, by linarith, ?_, ?_⟩
    · simp; linarith
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
  have hY_near : ∀ z ∈ Ω,
      (∀ r ∈ S.charpoly.roots,
        ((Y z).charpoly.roots.filter (fun ξ => ξ ∈ Metric.ball r ρ)).card = S.charpoly.roots.count r) ∧
      (∀ ξ ∈ (Y z).charpoly.roots, ∃ r ∈ S.charpoly.roots, ξ ∈ Metric.ball r ρ) := by
    intro z hz
    have hR1_le : R₁ ≤ ‖z‖ := (le_max_left R₁ 1).trans hz.2.le
    have hdeg_z : (Y z).charpoly.natDegree = S.charpoly.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hS_deg]
    exact hδ_near _ (Matrix.charpoly_monic _) hdeg_z (hR₁ ‖z‖ hR1_le z rfl)
  have hclose := scaled_lowerEigSum_close Y S hS_real Ω hΩ_open hΩ_conn
    (fun z hz => hz.1) (hY_cont_uhp.mono fun z hz => hz.1) (fun z hz => hY_noreal z hz.1)
    h_imag ρ hρ_pos hρ_sep hρ_nz hY_near
  have hmem_filt : Ω ∈ Filter.comap norm Filter.atTop ⊓ Filter.principal {z : ℂ | 0 < z.im} := by
    have h1 : {z : ℂ | R₀ < ‖z‖} ∈ Filter.comap norm Filter.atTop :=
      Filter.mem_comap.mpr ⟨Set.Ioi R₀, Filter.Ioi_mem_atTop R₀, fun z hz => hz⟩
    have h2 : {z : ℂ | 0 < z.im} ∈ Filter.principal {z : ℂ | 0 < z.im} :=
      Filter.mem_principal_self _
    have hinter : {z : ℂ | 0 < z.im} ∩ {z : ℂ | R₀ < ‖z‖} = Ω := by ext z; simp [Ω]
    rw [← hinter]
    exact Filter.inter_mem (Filter.mem_inf_of_right h2) (Filter.mem_inf_of_left h1)
  filter_upwards [hmem_filt] with z hz
  have hz0 : z ≠ 0 := fun h0 => by
    have h1 : 0 < z.im := hz.1
    rw [h0] at h1; simp at h1
  have heq_sum : ((Y z).charpoly.roots.filter (fun ξ => (ξ / z).im < 0)).sum =
      z * lowerEigSum a_vec S z := by
    rw [hY_eq z hz0, charpoly_smul_roots hz0, multiset_scaled_filter_sum _ hz0]
    rfl
  rw [dist_eq_norm, ← heq_sum]
  exact lt_of_le_of_lt (hclose z hz) hdρ_lt


end PinchingInternal
end Conjectures.QuantumProblems.BmvWordLower
end
