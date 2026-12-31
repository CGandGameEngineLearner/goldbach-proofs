-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.LargeExtensions.Splitting.Defs
import GaussianModel.Foundations.LargeExtensions.Roots.ConstantSummands

noncomputable section
namespace GaussianFoundations.Splitting.Tilt
open Lin.Sub Topology Roots
open Filter hiding map comap
variable {L : Lin} {ι α : Type} [Finite ι] {X Y Z : L.Sub ι} {s s' ε : ℝ}

section
variable [Ranked L] [Degrees L] (t : Tilt (L.Sub ι)) {t' : Tilt (L.Sub ι)} (D : ι → L.Div)

protected theorem le_h0 (x : Bdl X) (w) : t.deg D X + w * rk X ≤ t.h0 D w := by simpa using (t.hn D).le_h0 (isSubbundlePair_bot Bdl.top) x bot_le le_top w

protected theorem h0_le {w m} (h : ∀ X, Bdl X → t.deg D X + w * rk X ≤ m) : t.h0 D w ≤ m :=
  (t.hn D).h0_le (isSubbundlePair_bot Bdl.top) fun X x _ _ => by simpa using h X x

theorem abs_deg_sub_le {t : Tilt α} {f g : α → L.Sub ι} (h : t.All fun Z => dist (f Z ⊓ Y) (g Z ⊓ Y) ≤ ε) (l : X ≤ Y) :
    |(t.map f).deg D X - (t.map g).deg D X| ≤ t.weight * ε := by
  simp only [Tilt.deg, add_sub_add_left_eq_sub, sum_map]
  refine (h.imp fun Z h => (abs_rk_sub_le ..).trans (le_trans ?_ h)).abs_sub_le
  simpa [inf_comm _ Y, ← inf_assoc, inf_eq_right.2 l] using dist_inf_inf X (f Z ⊓ Y) X (g Z ⊓ Y)

theorem h0_le_add {t : Tilt α} {f g : α → L.Sub ι} (h : t.All fun Z => dist (f Z) (g Z) ≤ ε) (w) :
    (t.map f).h0 D w ≤ (t.map g).h0 D w + t.weight * ε := Tilt.h0_le _ D fun X x => by
  linarith [(t.map g).le_h0 D x w, le_of_abs_le (abs_deg_sub_le D (t := t) (f := f) (g := g) (ε := ε) (by simpa) (le_top (a := X)))]

variable [Complete L]

protected theorem bundle_tilt_step (s) : Bdl (t.step D s) := (t.hn D).step_mem (isSubbundlePair_bot Bdl.top) s
protected theorem h0_step (s) : t.h0 D (-s) = t.deg D (t.step D s) - s * rk (t.step D s) := by simpa using (t.hn D).h0_step (isSubbundlePair_bot Bdl.top) s
theorem deg_le_step (x : Bdl X) (s) : t.deg D X - s * rk X ≤ t.deg D (t.step D s) - s * rk (t.step D s) := by
  linarith [t.le_h0 D x (-s), t.h0_step D s]

protected theorem le_step (x : Bdl X) (h : t.deg D (t.step D s) - s * rk (t.step D s) ≤ t.deg D X - s * rk X) : X ≤ t.step D s :=
  (t.hn D).le_step_of_max (isSubbundlePair_bot Bdl.top) x bot_le le_top (by simpa [t.h0_step] using h)

theorem exists_step_near (Z : L.Sub ι) (e : 0 < ε) : ∃ a s, dist ((cons a Z nil).step 0 s) Z < ε := by
  obtain ⟨X, x, d⟩ := Metric.mem_closure_iff.1 (Degrees.dense Z) ε e
  obtain ⟨n, h⟩ := exists_nat_gt (ht X / (ε - dist Z X))
  rw [div_lt_iff₀ (sub_pos.2 d), dist_comm] at h
  refine ⟨2 * n, n, lt_of_mul_lt_mul_left ?_ n.cast_nonneg⟩
  have k := (cons (2 * n) Z nil).deg_le_step 0 x n
  have p := ht_nonneg ((cons (2 * n) Z nil).bundle_tilt_step 0 n)
  generalize (cons (2 * n) Z nil).step 0 n = Y at k p
  simp [Tilt.deg] at k; rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at h ⊢; linarith

variable {t} {c : Cut L}

theorem All.splits (h : t.All c.Splits) (s) : c.Splits (t.step D s) ∧
    ∀ Y, Bdl Y → Y ≤ c.E.pow ι → t.deg D Y - s * rk Y ≤ t.deg D (c.part (t.step D s)) - s * rk (c.part (t.step D s)) := by
  have x := t.bundle_tilt_step D s
  set X := t.step D s
  have y := Bdl.sup x c.neutral_pow.1
  have top : t.deg D ⊤ = t.deg D (c.E.pow ι) + t.deg D (c.symm.E.pow ι) := by
    have d := Cut.Splits.deg_eq (c := c) (by simp [Cut.Splits, Cut.part, c.pow_sup]) D Bdl.top
    have e := (h.imp fun _ h => h.rk_eq).sum_eq
    simp only [Tilt.deg, Cut.part, top_inf_eq, sum_add, inf_comm (pow ι _)] at *; linarith
  have g := (t.hn D).supermodular x c.neutral_pow.1
  have g' := (t.hn D).supermodular y c.symm.neutral_pow.1
  have r := rk_sup_add_inf (X ⊔ c.E.pow ι) (c.symm.E.pow ι)
  rw [sup_assoc, c.pow_sup, sup_top_eq] at g' r
  replace r : rk X = rk (c.part X) + rk (c.symm.part (X ⊔ c.E.pow ι)) := by
    have := rk_sup_add_inf X (c.E.pow ι); simp only [Cut.part, rk_top, rk_pow, c.rk_symm] at *; linarith
  have k {Y} (b : Bdl Y) : t.deg D X - t.deg D (c.part X) + t.deg D (c.part Y) ≤ t.deg D (c.part Y ⊔ c.symm.part (X ⊔ c.E.pow ι)) := by
    have := (t.hn D).supermodular (c.bundle_part b) (c.symm.bundle_part y)
    rw [c.part_inf_symm, t.deg_bot] at this; simp only [Cut.part] at *; linarith
  have b {Y} (b : Bdl Y) := Bdl.sup (c.bundle_part b) (c.symm.bundle_part y)
  refine ⟨?_, fun Y m l => ?_⟩
  · rw [← c.rk_sup] at r
    have e : _ = X := eq_of_le_of_rk_le (t.le_step D (b x) (by rw [← r]; linarith [k x])) r.le
    exact e ▸ c.splits_sup_part
  have a := t.deg_le_step D (b m) s; have k := k m
  rw [c.rk_sup] at a; rw [show c.part Y = Y from inf_eq_left.2 l] at a k
  linear_combination a + k - s * r

end

variable [Sited L] [Degrees L] [Invariant L] [Complete L] (t : Tilt (L.Sub ι)) (D : ι → L.Div)

theorem harderNarasimhan_step_perm (p : IsSubbundlePair X Y) (g s) : ((t.map (perm g ·)).hn D).step (perm g X) (perm g Y) s = perm g ((t.hn D).step X Y s) :=
  (HarderNarasimhanLattice.Scales.of_surjective (φ := (perm g ·)) p zero_le_one (fun Z z l l' => by simp [z, l, l', p.1, Tilt.deg, deg_perm, ← Hom.map_inf])
    fun Z z l l' => ⟨perm g⁻¹ Z, by simpa, (perm g).le_iff.1 (by simpa), (perm g).le_iff.1 (by simpa), by simp⟩).step_eq s

variable {t} {S : Set Site} (h : t.All (On S).Mem)
include h

theorem All.on_harderNarasimhan_step (x : On S X) (y : On S Y) (p : IsSubbundlePair X Y) (s) : On S ((t.hn D).step X Y s) := by
  obtain ⟨R, c, k, a, b⟩ := Site.exists_large ((t.all eventually_on).eventually.and ((eventually_on X).and (eventually_on Y)))
  refine ⟨S ∩ R, Set.inter_subset_left, c.mono Set.inter_subset_right, fun g f => ?_⟩
  rw [← t.harderNarasimhan_step_perm D p, ((h.and k).imp fun Z o => On.fixed (On.inter o.1 o.2) f).map_eq, map_id, On.fixed (On.inter x a) f, On.fixed (On.inter y b) f]

theorem All.on_step (s) : On S (t.step D s) := h.on_harderNarasimhan_step D (On _).bot (On _).top (isSubbundlePair_bot Bdl.top) s

end GaussianFoundations.Splitting.Tilt
