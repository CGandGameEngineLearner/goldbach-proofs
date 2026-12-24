import Conjectures.Bsd.ClosureC08Persistence.Atlas

/-!
Discrepancy audit (`disc_fixed`, `disc_cheap_zero`) and core-family lattice/length/uniqueness
lemmas for `Conjectures.Bsd.ClosureC08Persistence`.
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C08/Core/{Audit,Family}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC08PersistenceAux

open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine

section AuditSection
variable {W : Coh} [W.Strict] {G : QGroup} (R : Rotor W G) [R.Law]
variable {b : ℝ} (hb : 0 < b) {A : W.C.Ob} {X Y : W.G.Cut}
include hb

lemma r_eval_integrable (p : R.base.good) (a : W.Bundle A) {U : W.C.Cut}
    (h : U ≤ (rStrip R p b A).full) :
    Integrable (fun ω => R.eval p ω U) (R.base.μ p) := by
  have m := Rotor.Law.measurable (R := R) p (local_red (R.v p) (r_duration_nonneg R p hb) A) h
  refine .of_bound m.aestronglyMeasurable (b * W.r A * pWeight p.val) (.of_forall fun ω => ?_)
  have top := r_strip_local R p hb ω A
  rw [Real.norm_eq_abs, abs_of_nonneg ((R.eval p ω).nonneg (top.of_le h)),
    ← (div_eq_iff (pWeight_pos _).ne').mp (r_scaled_strip R p hb ω a)]
  exact (R.eval p ω).mono top h

lemma r_integral_discObs_place (p : R.base.good) (hx : W.Visible A X) (Y : W.G.Cut) :
    Integrable (fun ω => discObs R ⟨p, ω⟩ b A X Y) (R.base.μ p) ∧
    pWeight p.val * ∫ ω, discObs R ⟨p, ω⟩ b A X Y ∂(R.base.μ p) =
      cohCutDefect W (R.v p) (R.duration p b) A.id X Y := by
  have h1 := r_spec_le R p hb hx
  have h2 : R.spec p b A X ⊓ R.spec p b A Y ≤ (rStrip R p b A).full := inf_le_left.trans h1
  have i1 := r_eval_integrable R hb p hx.bundle h1
  have i2 := r_eval_integrable R hb p hx.bundle h2
  have ig := (i1.sub i2).div_const (pWeight p.val)
  simp only [Pi.sub_apply] at ig
  have loc := local_red (R.v p) (r_duration_nonneg R p hb) A
  simp only [discObs, dropObs, LocLen.gap]
  refine ⟨(integrable_const _).sub ig, ?_⟩
  rw [integral_sub (integrable_const _) ig, integral_const, probReal_univ, one_smul,
    integral_div, integral_sub i1 i2,
    Rotor.Law.integral (R := R) p loc h1, Rotor.Law.integral (R := R) p loc h2,
    mul_sub, mul_div_cancel₀ _ (pWeight_pos _).ne',
    cohCutDefect_id (R.v p) (r_duration_nonneg R p hb)
      (Rotor.Law.extended (R := R) p) hx.toHost Y,
    Rotor.Law.weight (R := R) p, one_mul]
  congr 1
  rw [Rotor.duration, ← mul_assoc, mul_comm _ b]

lemma r_integral_discObs (hx : W.Reg A X) (hy : W.Reg A Y) :
    Integrable (fun i => discObs R i b A X Y) R.base.β ∧
    ∫ i, discObs R i b A X Y ∂R.base.β ≤
      W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) - W.deg A X - W.deg A Y := by
  have hxV : W.Visible A X := ⟨hx.toHost, subset_closure hx⟩
  have hyV : W.Visible A Y := ⟨hy.toHost, subset_closure hy⟩
  refine eb_integral_le R.base _
    (fun i => r_discObs_nonneg R hb i hxV hyV)
    (fun p => (r_integral_discObs_place R hb p hxV Y).1) fun s => ?_
  rw [Finset.sum_congr rfl (fun p _ => (r_integral_discObs_place R hb p hxV Y).2)]
  exact sum_cohCutDefect_id_le s R.v (fun p => R.duration p b)
    (fun _ _ _ _ ne => Rotor.Law.coprime (R := R) ne)
    (fun i _ => Rotor.Law.extended (R := R) i)
    (fun _ _ => r_duration_nonneg R _ hb) hx hy

lemma r_disc_fixed_regular (g : Germ R.rotation) (hx : W.Reg A X) (hy : W.Reg A Y) :
    disc R g b A (fun _ => X) (fun _ => Y) = 0 :=
  tendsto_nhds_unique
    (r_tendsto_discObs R hb g (fun _ => ⟨hx.toHost, subset_closure hx⟩)
      (fun _ => ⟨hy.toHost, subset_closure hy⟩))
    (germ_tendsto_zero_fixed g (r_integral_discObs R hb hx hy).1)

lemma r_disc_fixed (g : Germ R.rotation) (hx : W.Visible A X) (hy : W.Visible A Y) :
    disc R g b A (fun _ => X) (fun _ => Y) = 0 := by
  obtain ⟨c, hc⟩ := exists_wChart R g hb hx.bundle
  obtain ⟨v, hv, tv⟩ := vis_approx hx
  obtain ⟨w, hw, tw⟩ := vis_approx hy
  apply tendsto_nhds_unique
    (cPin_tendsto_disc_const g hb c hc
      (fun i => ⟨(hv i).toHost, subset_closure (hv i)⟩)
      (fun i => ⟨(hw i).toHost, subset_closure (hw i)⟩)
      hx hy tv tw)
  exact tendsto_const_nhds.congr fun i => (r_disc_fixed_regular R hb g (hv i) (hw i)).symm

lemma r_disc_cost_zero (g : Germ R.rotation) (a : W.Neutral A)
    {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Reg A (x n)) (hy : ∀ n, W.Reg A (y n))
    (dx : Tendsto (fun n => W.deg A (x n)) (germU g).toFilter (𝓝 0))
    (dy : Tendsto (fun n => W.deg A (y n)) (germU g).toFilter (𝓝 0)) :
    disc R g b A x y = 0 := by
  let obs (n : ℝ) (j : R.base.Site) := discObs R j b A (x n) (y n)
  have hn n j : 0 ≤ obs n j :=
    r_discObs_nonneg R hb j ⟨(hx n).toHost, subset_closure (hx n)⟩ ⟨(hy n).toHost, subset_closure (hy n)⟩
  have hi n := r_integral_discObs R hb (hx n) (hy n)
  apply tendsto_nhds_unique
    (r_tendsto_discObs R hb g
      (fun n => ⟨(hx n).toHost, subset_closure (hx n)⟩)
      (fun n => ⟨(hy n).toHost, subset_closure (hy n)⟩))
  apply germ_tendsto_zero_of_integral g obs hn (fun n => (hi n).1)
  have h n : ∫ j, obs n j ∂R.base.β ≤ 0 - W.deg A (x n) - W.deg A (y n) :=
    (hi n).2.trans (sub_le_sub_right
      (sub_le_sub_right
        (add_nonpos (a.le (reg_inf (hx n) (hy n))) (a.le (reg_sup (hx n) (hy n)))) _) _)
  exact squeeze_zero (fun n => integral_nonneg (hn n)) h
    (by simpa using ((tendsto_const_nhds (x := (0 : ℝ))).sub dx).sub dy)

lemma r_disc_cheap_zero [W.Metric] (g : Germ R.rotation) (a : W.Neutral A)
    {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n))
    (cx : W.Cheap A (germU g).toFilter x) (cy : W.Cheap A (germU g).toFilter y) :
    disc R g b A x y = 0 := by
  obtain ⟨c, hc⟩ := exists_wChart R g hb a.bundle
  obtain ⟨x', hx', tx, dx⟩ := cheap_approx cx a
  obtain ⟨y', hy', ty, dy⟩ := cheap_approx cy a
  exact (cPin_disc_eq_of_close g hb c hc hx hy
    (fun n => ⟨(hx' n).toHost, subset_closure (hx' n)⟩)
    (fun n => ⟨(hy' n).toHost, subset_closure (hy' n)⟩) tx ty).trans
    (r_disc_cost_zero R hb g a hx' hy' dx dy)

end AuditSection

/-! ### Core family lattice closure, constant length, and uniqueness -/

section FamilySection
variable {W : Coh} [W.Strict] [W.Metric] {G : QGroup} {R : Rotor W G} [R.Law]
variable {A : W.C.Ob} {x y : Z G → W.G.Cut}

def rHigh (x : Z G → W.G.Cut) (z : Z G) : ℝ → W.G.Cut := fun _ => x z
def rLow (x : Z G → W.G.Cut) (g : Germ R.rotation) (z : Z G) : ℝ → W.G.Cut :=
  fun n => x (z * g.z⁻¹ * Z.tau (-n))

lemma r_family_inf (hx : R.Family A x) (hy : R.Family A y) :
    R.Family A (fun z => x z ⊓ y z) where
  neutral := hx.neutral
  visible z := vis_inf (hx.visible z) (hy.visible z)
  continuous := hx.continuous.inf hy.continuous
  cheap u := cheap_inf (hx.cheap u) (hy.cheap u) hx.neutral
  matching ε hε := by
    obtain ⟨δ1, hδ1, m1⟩ := hx.matching (ε / 2) (half_pos hε)
    obtain ⟨δ2, hδ2, m2⟩ := hy.matching (ε / 2) (half_pos hε)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun g z b hb hbd => ?_⟩
    rw [min_mul_of_nonneg _ _ (z_R_pos z).le, le_min_iff] at hbd
    obtain ⟨c, hc⟩ := exists_wChart R g hb hx.neutral.bundle
    letI := c.ms
    letI := c.vl
    have hlx : ∀ n, W.Visible A (rLow x g z n) := fun _ => hx.visible _
    have hly : ∀ n, W.Visible A (rLow y g z n) := fun _ => hy.visible _
    have hdx : disc R g b A (fun _ => x z) (fun _ => y z) = 0 :=
      r_disc_fixed R hb g (hx.visible z) (hy.visible z)
    have hdl : disc R g b A (rLow x g z) (rLow y g z) = 0 :=
      r_disc_cheap_zero R hb g hx.neutral hlx hly
        ((hx.cheap _).mono_left (germ_U_le g)) ((hy.cheap _).mono_left (germ_U_le g))
    have heq : R.miss g b A (fun _ => x z ⊓ y z) (fun n => x (z * g.z⁻¹ * Z.tau (-n)) ⊓ y (z * g.z⁻¹ * Z.tau (-n))) ≤
        R.miss g b A (rHigh x z) (rLow x g z) + R.miss g b A (rHigh y z) (rLow y g z) := by
      change R.miss g b A ((fun _ => x z) ⊓ (fun _ => y z)) (rLow x g z ⊓ rLow y g z) ≤
        R.miss g b A (fun _ => x z) (rLow x g z) + R.miss g b A (fun _ => y z) (rLow y g z)
      have h1 := cPin_dist g hb c hc (x := (fun _ => x z) ⊓ (fun _ => y z))
        (y := rLow x g z ⊓ rLow y g z)
        (fun _ => vis_inf (hx.visible z) (hy.visible z)) (fun n => vis_inf (hlx n) (hly n))
      have h2 := cPin_dist g hb c hc (x := fun _ => x z) (y := rLow x g z)
        (fun _ => hx.visible z) hlx
      have h3 := cPin_dist g hb c hc (x := fun _ => y z) (y := rLow y g z)
        (fun _ => hy.visible z) hly
      rw [← h1, ← h2, ← h3,
          cPin_inf_of_disc g hb c hc (fun _ => hx.visible z) (fun _ => hy.visible z) hdx,
          cPin_inf_of_disc g hb c hc hlx hly hdl,
          c.dist_eq_d1, c.dist_eq_d1, c.dist_eq_d1]
      exact val_d1_inf_le (lenVal c.Lat) _ _ _ _
    have hm1 : R.miss g b A (rHigh x z) (rLow x g z) ≤ ε / 2 * b := m1 g z b hb hbd.1
    have hm2 : R.miss g b A (rHigh y z) (rLow y g z) ≤ ε / 2 * b := m2 g z b hb hbd.2
    linarith

lemma r_family_sup (hx : R.Family A x) (hy : R.Family A y) :
    R.Family A (fun z => x z ⊔ y z) where
  neutral := hx.neutral
  visible z := vis_sup (hx.visible z) (hy.visible z)
  continuous := hx.continuous.sup hy.continuous
  cheap u := cheap_sup (hx.cheap u) (hy.cheap u) hx.neutral
  matching ε hε := by
    obtain ⟨δ1, hδ1, m1⟩ := hx.matching (ε / 2) (half_pos hε)
    obtain ⟨δ2, hδ2, m2⟩ := hy.matching (ε / 2) (half_pos hε)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun g z b hb hbd => ?_⟩
    rw [min_mul_of_nonneg _ _ (z_R_pos z).le, le_min_iff] at hbd
    obtain ⟨c, hc⟩ := exists_wChart R g hb hx.neutral.bundle
    letI := c.ms
    letI := c.vl
    have hlx : ∀ n, W.Visible A (rLow x g z n) := fun _ => hx.visible _
    have hly : ∀ n, W.Visible A (rLow y g z n) := fun _ => hy.visible _
    have hdx : disc R g b A (fun _ => x z) (fun _ => y z) = 0 :=
      r_disc_fixed R hb g (hx.visible z) (hy.visible z)
    have hdl : disc R g b A (rLow x g z) (rLow y g z) = 0 :=
      r_disc_cheap_zero R hb g hx.neutral hlx hly
        ((hx.cheap _).mono_left (germ_U_le g)) ((hy.cheap _).mono_left (germ_U_le g))
    have heq : R.miss g b A (fun _ => x z ⊔ y z) (fun n => x (z * g.z⁻¹ * Z.tau (-n)) ⊔ y (z * g.z⁻¹ * Z.tau (-n))) ≤
        R.miss g b A (rHigh x z) (rLow x g z) + R.miss g b A (rHigh y z) (rLow y g z) := by
      change R.miss g b A ((fun _ => x z) ⊔ (fun _ => y z)) (rLow x g z ⊔ rLow y g z) ≤
        R.miss g b A (fun _ => x z) (rLow x g z) + R.miss g b A (fun _ => y z) (rLow y g z)
      have h1 := cPin_dist g hb c hc (x := (fun _ => x z) ⊔ (fun _ => y z))
        (y := rLow x g z ⊔ rLow y g z)
        (fun _ => vis_sup (hx.visible z) (hy.visible z)) (fun n => vis_sup (hlx n) (hly n))
      have h2 := cPin_dist g hb c hc (x := fun _ => x z) (y := rLow x g z)
        (fun _ => hx.visible z) hlx
      have h3 := cPin_dist g hb c hc (x := fun _ => y z) (y := rLow y g z)
        (fun _ => hy.visible z) hly
      rw [← h1, ← h2, ← h3,
          cPin_sup_of_disc g hb c hc (fun _ => hx.visible z) (fun _ => hy.visible z) hdx,
          cPin_sup_of_disc g hb c hc hlx hly hdl,
          c.dist_eq_d1, c.dist_eq_d1, c.dist_eq_d1]
      exact val_d1_sup_le (lenVal c.Lat) _ _ _ _
    have hm1 : R.miss g b A (rHigh x z) (rLow x g z) ≤ ε / 2 * b := m1 g z b hb hbd.1
    have hm2 : R.miss g b A (rHigh y z) (rLow y g z) ≤ ε / 2 * b := m2 g z b hb hbd.2
    linarith

lemma r_family_len_eq_ulow (hx : R.Family A x) (g : Germ R.rotation) (z : Z G) :
    len (x z) = ulen (germU g) (rLow x g z) := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hm⟩ := hx.matching ε hε
  have hb : 0 < δ * z.R := mul_pos hδ (z_R_pos z)
  obtain ⟨c, hc⟩ := exists_wChart R g hb hx.neutral.bundle
  letI := c.vl
  letI := c.ms
  have h1 : (δ * z.R) * |len (x z) - ulen (germU g) (rLow x g z)| ≤
      R.miss g (δ * z.R) A (rHigh x z) (rLow x g z) := by
    have hhi : len (cPin g c (b := δ * z.R) (A := A) (rHigh x z)) = (δ * z.R) * len (x z) := by
      have := cPin_len g hb c hc (x := rHigh x z) (fun _ => hx.visible z)
      rwa [show rHigh x z = fun _ => x z from rfl, ulen_const] at this
    have hlo : len (cPin g c (b := δ * z.R) (A := A) (rLow x g z)) =
        (δ * z.R) * ulen (germU g) (rLow x g z) :=
      cPin_len g hb c hc (x := rLow x g z) (fun _ => hx.visible _)
    have hd := cPin_dist g hb c hc (x := rHigh x z) (y := rLow x g z)
      (fun _ => hx.visible z) (fun _ => hx.visible _)
    have hval := val_abs_sub_le_d1 (lenVal c.Lat)
      (cPin g c (b := δ * z.R) (A := A) (rHigh x z))
      (cPin g c (b := δ * z.R) (A := A) (rLow x g z))
    change |len (cPin g c (b := δ * z.R) (A := A) (rHigh x z)) -
        len (cPin g c (b := δ * z.R) (A := A) (rLow x g z))| ≤
      d1 (cPin g c (b := δ * z.R) (A := A) (rHigh x z))
        (cPin g c (b := δ * z.R) (A := A) (rLow x g z)) at hval
    rw [hhi, hlo, ← mul_sub, abs_mul, abs_of_pos hb, ← c.dist_eq_d1, hd] at hval
    exact hval
  have h2 := hm g z (δ * z.R) hb le_rfl
  exact le_of_mul_le_mul_left (h1.trans (h2.trans_eq (mul_comm _ _))) hb

lemma r_family_length (hx : R.Family A x) (z : Z G) : len (x z) = len (x 1) := by
  have h (w : Z G) : len (x w) = ulen (Ultrafilter.of atTop) (fun n => x (Z.tau (-n))) := by
    obtain ⟨g, hu, hz⟩ := haar_exists_germ (Rotor.Law.haar (R := R)) (Ultrafilter.of_le atTop) w
    rw [r_family_len_eq_ulow hx g w, hu]
    congr 1; funext n; simp [rLow, hz]
  exact (h z).trans (h 1).symm

lemma r_family_dist_eq (hx : R.Family A x) (hy : R.Family A y) (z : Z G) :
    dist (x z) (y z) = dist (x 1) (y 1) := by
  have hd (u v : W.G.Cut) : dist u v = 2 * len (u ⊔ v) - len u - len v := by
    rw [cut_dist_eq]
    have hv := len_val u v
    unfold d1 gap; rw [inf_comm v u]; linarith
  rw [hd, hd, r_family_length (r_family_sup hx hy) z,
    r_family_length hx z, r_family_length hy z]

lemma r_family_unique (hx : R.Family A x) (hy : R.Family A y) (he : x 1 = y 1) : x = y := by
  funext z
  rw [← dist_eq_zero, r_family_dist_eq hx hy z, he, dist_self]

end FamilySection

end Conjectures.Bsd.ClosureC08PersistenceAux
