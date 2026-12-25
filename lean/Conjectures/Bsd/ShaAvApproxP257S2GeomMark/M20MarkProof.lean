import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M19MarkSetup

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Layer 5/5 (part 3): Outer, inertia_parameter, Mark.Lifting, and Mark.Target proofs.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Filter MvPowerSeries

namespace MarkProof

/-! ### Quantitative transversality away from marked disks (`Mark.Outer`) -/

variable [NNData]

def Outer (X : SAV.AV) {p : Nat.Primes} (e : Pad p) (L : ℕ)
    {ι : Type} (z : ι → X.pts) (t : Fin (SAV.AV.g X) → X.pts → ℂ) : Prop :=
  ∀ x, (∀ a, 1 ≤ X.toPV.chord (.fin e) (z a) x) →
    ∀ j, X.toPV.Peak (.fin e) x j → MarkH.Sharp (.fin e) (fun i => markJet X x j L (t i))

lemma Outer.perturb {X : SAV.AV} [X.Standard] [X.Algebraic] [SAV.MetricKit]
    {p : Nat.Primes} {e : Pad p} {L : ℕ} {ι : Type} {z : ι → X.pts}
    {t f : Fin (SAV.AV.g X) → X.pts → ℂ} (h : Outer X e L z t)
    (g : MarkSetup.Good X e) (ht : ∀ i, t i ∈ X.toPV.forms L) (hf : ∀ i, f i ∈ X.toPV.forms L)
    {B : ℝ} (hB : B < 1) (hb : ∀ i x, fee X 1 L (.fin e) (f i - t i) x ≤ B) :
    Outer X e L z f := by
  intro x hx j hj
  refine (h x hx j hj).perturb hB fun i d => ?_
  rw [← MarkH.jet_sub (PktWorld.peak_ne X.toPV (.fin e) x j hj) (hf i) (ht i)]
  exact MarkH.jet_coeff_le g.disc g.slack hj ((X.toPV.forms L).sub_mem (hf i) (ht i)) (hb i) d

lemma Outer.simple {X : SAV.AV} [X.Standard] [X.Algebraic] [SAV.MetricKit] [SmoothKit]
    {p : Nat.Primes} {e : Pad p} {L : ℕ} {ι : Type} {z : ι → X.pts}
    {f : Fin (SAV.AV.g X) → X.pts → ℂ} (h : Outer X e L z f)
    (g : MarkSetup.Good X e) (hf : ∀ i, f i ∈ X.toPV.forms L)
    (hb : ∀ i x, fee X 1 L (.fin e) (f i) x ≤ 1)
    {x : X.pts} (hx : ∀ a, 1 ≤ X.toPV.chord (.fin e) (z a) x) (hx' : x ∈ zeros f) :
    TransverseAt X.toPV x L f ∧ ∀ y ∈ zeros f, X.toPV.chord (.fin e) y x < 1 → y = x := by
  letI := X.add
  obtain ⟨j, hj⟩ := PktWorld.exists_peak X.toPV (.fin e) x
  have hz (i : Fin (SAV.AV.g X)) : constantCoeff (markJet X x j L (f i)) = 0 := by
    rw [MarkH.jet_const, hx' i, zero_div]
  have hsharp := h x hx j hj
  refine ⟨(MarkH.jet_transverse_iff hf (PktWorld.peak_ne X.toPV (.fin e) x j hj) hx').mpr
    (hsharp.injective hz), ?_⟩
  intro y hy hy'
  obtain ⟨t, ht, rfl⟩ := g.disc.addSurj (x := x) (y := y) (by simpa)
  have ht0 : t = 0 := by
    refine hsharp.isolated hz (fun i => MarkH.jet_coeff_le g.disc g.slack hj (hf i) (hb i)) ht ?_
    intro i
    have hs := MarkH.jet_hasSeries g.disc hj (hf i) t fun k => (PktWorld.le_sup (.fin e) t k).trans_lt ht
    simpa only [MarkH.localFn, hy i, zero_div] using hs
  rw [ht0, g.disc.zero, add_zero]

private def ccLM {σ : Type} : MvPowerSeries σ ℂ →ₗ[ℂ] ℂ where
  toFun := constantCoeff
  map_add' := map_add _
  map_smul' := by simp

lemma Setup.outer [PacketKit] {X : SAV.AV} [X.Standard] [X.Algebraic] [SAV.MetricKit] [SmoothKit]
    {p : Nat.Primes} {e : Pad p} {K : Amb} {m L : ℕ}
    {ι : Type} [Fintype ι] {z : ι → X.pts} {k : ι → X.ι}
    (S : MarkSetup.Setup X e K m L z k)
    (hArc : MarkSetup.arcRat ((avParam X).arc 0) K) (hRob : MarkSetup.Robust X L e)
    (b : Fin (SAV.AV.g X) → ι → MvPowerSeries (Fin (SAV.AV.g X)) ℂ)
    (hb : ∀ i a d, coeff d (b i a) ∈ K) (hi : ∀ i a d, (World.fin e).v (coeff d (b i a)) ≤ 1) :
    ∃ t : Fin (SAV.AV.g X) → X.pts → ℂ,
      (∀ i, t i ∈ X.toPV.forms L) ∧ (∀ i, Covariant X.toPV.act K (t i)) ∧
      (∀ i x, fee X 1 L (.fin e) (t i) x ≤ 1) ∧
      (∀ i a d, Finsupp.weight (avWt X) d ≤ m * avE X →
        coeff d (markJet X (z a) (k a) L (t i)) = coeff d (b i a)) ∧
      Outer X e L z t := by
  let bad := fun r : Fin (SAV.AV.g X) → MarkLin.Row X L =>
    ¬ Transverse X.toPV L (fun i => (MarkLin.rowForm X L (r i)).val)
  obtain ⟨t, hsmall, hfix, hsolve, havoid⟩ :=
    MarkLin.avoid (World.fin e).v Ultra.na S.system (fun i => MarkSetup.packet X m (b i))
      bad {g | Fixes g K} p.val
      (by rw [PktWorld.v_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt))
      (by exact_mod_cast p.property.ne_zero)
      (fun i => S.solve (hi i))
      (fun _ hg i _ => S.galois hArc (hb i) hg)
      (fun r T hT => by
        obtain ⟨c, hc, hfix, h⟩ := hRob r T hT
        exact ⟨c, hc, fun g _ => hfix g, fun _ hc' => not_not.mpr (h _ hc')⟩)
  refine ⟨fun i => (MarkLin.rowForm X L (t i)).val,
    fun i => (MarkLin.rowForm X L (t i)).property,
    fun i => MarkLin.rowForm_cov S.defined fun g hg => hfix g hg i,
    fun i => MarkLin.rowForm_fee S.good.slack (hsmall i),
    fun i => S.system_eq.mp (hsolve i), ?_⟩
  intro x hx j hj h hh
  let J := (MarkH.jetLM (PktWorld.peak_ne X.toPV (.fin e) x j hj) L).comp (MarkLin.rowForm X L)
  apply havoid (ccLM.comp J) ((MarkH.slope h).comp J)
  · intro r hr
    exact MarkH.first_le hh (MarkH.jet_coeff_le S.good.disc S.good.slack hj
      (MarkLin.rowForm X L r).property (MarkLin.rowForm_fee S.good.slack hr))
  · exact S.controls hx hj hh (by simp) (by simp)
  · exact S.controls hx hj hh (by simp) (by simp)
  intro r hr htrans
  have hx' : x ∈ zeros (fun i => (MarkLin.rowForm X L (r i)).val) := fun i => by
    have hci : constantCoeff (markJet X x j L (MarkLin.rowForm X L (r i)).val) = 0 := (hr i).1
    simpa [MarkH.jet_const, PktWorld.peak_ne X.toPV (.fin e) x j hj] using hci
  have hz := (MarkH.jet_transverse_iff (fun i => (MarkLin.rowForm X L (r i)).property)
    (PktWorld.peak_ne X.toPV (.fin e) x j hj) hx').mp (htrans x hx') h (fun i => (hr i).2)
  rw [hz, PktWorld.sup_zero] at hh
  exact zero_ne_one hh

/-! ### Inertia preserves residue disks and parameter residues (`Metric.Inertia`, `Mark.Inertia`) -/

lemma chord_inertia [Pads] {X : SAV.PV} {p : Nat.Primes} {e : Pad p} {x : X.pts} {g : AutC}
    (hx : X.Rat (padAlg e) x) (hg : X.Stable g) (hi : g ∈ inertia e) :
    X.chord (.fin e) (X.act g x) x < 1 := by
  let w := World.fin e
  obtain ⟨i, hp⟩ := PktWorld.exists_peak X w x
  have hpi : w.v (X.coord x i) = X.size w x := hp
  have hsz_x : 0 < X.size w x := PktWorld.size_pos X w x
  have hsz_gx : 0 < X.size w (X.act g x) := PktWorld.size_pos X w (X.act g x)
  have hxi_ne : X.coord x i ≠ 0 := PktWorld.peak_ne X w x i hp
  have hres (j : X.ι) : w.v (g (X.coord x j / X.coord x i) - X.coord x j / X.coord x i) < 1 :=
    Pads.residue hi (div_mem (hx j) (hx i)) (by
      change w.v (X.coord x j / X.coord x i) ≤ 1
      rw [map_div₀, hpi]; exact (div_le_one hsz_x).mpr (PktWorld.le_size X w x j))
  have hle_aff (j : X.ι) : w.v (X.coord x j / X.coord x i) ≤ 1 := by
    rw [map_div₀, hpi]; exact (div_le_one hsz_x).mpr (PktWorld.le_size X w x j)
  have hg_pos : 0 < w.v (g (X.coord x i)) := w.v.pos ((map_ne_zero g).mpr hxi_ne)
  have hg_le : w.v (g (X.coord x i)) ≤ X.size w (X.act g x) := by
    rw [← hg.coord_act]; exact PktWorld.le_size X w (X.act g x) i
  unfold SAV.PV.chord World.wedge
  rw [div_lt_one (mul_pos hsz_gx hsz_x)]
  refine MarkH.sup_lt_of_forall w (mul_pos hsz_gx hsz_x) fun jk => ?_
  let j := jk.1; let k := jk.2
  change w.v (X.coord (X.act g x) j * X.coord x k - X.coord (X.act g x) k * X.coord x j) <
    X.size w (X.act g x) * X.size w x
  have hnum_eq : X.coord (X.act g x) j * X.coord x k - X.coord (X.act g x) k * X.coord x j =
      (g (X.coord x i) * X.coord x i) *
      ((g (X.coord x j / X.coord x i) - X.coord x j / X.coord x i) * (X.coord x k / X.coord x i) -
       (g (X.coord x k / X.coord x i) - X.coord x k / X.coord x i) * (X.coord x j / X.coord x i)) := by
    rw [hg.coord_act, hg.coord_act]
    have hgi : g (X.coord x i) ≠ 0 := (map_ne_zero g).mpr hxi_ne
    simp only [map_div₀]
    field_simp [hxi_ne, hgi]; ring
  rw [hnum_eq, map_mul, map_mul, ← hpi]
  have hbr : w.v ((g (X.coord x j / X.coord x i) - X.coord x j / X.coord x i) * (X.coord x k / X.coord x i) -
      (g (X.coord x k / X.coord x i) - X.coord x k / X.coord x i) * (X.coord x j / X.coord x i)) < 1 := by
    refine (PktWorld.ultra_sub _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_right (w.v.nonneg _) (hle_aff k)).trans_lt (hres j)
    · rw [map_mul]; exact (mul_le_of_le_one_right (w.v.nonneg _) (hle_aff j)).trans_lt (hres k)
  calc w.v (g (X.coord x i)) * w.v (X.coord x i) * _
      < (w.v (g (X.coord x i)) * w.v (X.coord x i)) * 1 :=
          mul_lt_mul_of_pos_left hbr (mul_pos hg_pos (hpi.symm ▸ hsz_x))
    _ = w.v (g (X.coord x i)) * w.v (X.coord x i) := mul_one _
    _ ≤ X.size w (X.act g x) * w.v (X.coord x i) :=
          mul_le_mul_of_nonneg_right hg_le (w.v.nonneg _)

lemma inertia_parameter [NNTheory] [Pads] {X : SAV.AV} {K : Amb} {p : Nat.Primes} {e : Pad p}
    (hK : X.Defined K) (hpad : K ≤ padAlg e) {z x : X.pts} (hz : X.toPV.Rat K z)
    (hx : X.toPV.Rat (padAlg e) x) {g : AutC} (hg : g ∈ inertia e) (hfix : Fixes g K)
    {i : Fin (SAV.AV.g X)} {n : ℕ}
    (h : letI := X.add; (World.fin e).v ((avParam X).eval (x - z) i) = (p.val : ℝ)⁻¹ ^ n) :
    letI := X.add
    (World.fin e).v ((avParam X).eval (X.toPV.act g x - z) i - (avParam X).eval (x - z) i) <
      (p.val : ℝ)⁻¹ ^ n := by
  letI := X.add
  letI := X.fin
  let t (y : X.pts) := (avParam X).eval (y - z) i / (p.val : ℂ) ^ n
  have hpd := NNTheory.param_defined X hK
  have ht (σ : AutC) (hσ : Fixes σ K) : σ (t x) = t (X.toPV.act σ x) := by
    simp only [t, map_div₀, map_pow, map_natCast]
    have hact_eq : X.toPV.act σ (x - z) = X.toPV.act σ x - z := by
      rw [MarkGal.act_sub (hK hσ), MarkGal.rat_act hz (hK hσ).toStable hσ]
    rw [← hact_eq]
    congr 1
    change σ (∑ j, (avParam X).mat i j * (X.coord (x - z) j / X.coord (x - z) (SAV.AV.den X))) =
      ∑ j, (avParam X).mat i j * (X.coord (X.toPV.act σ (x - z)) j / X.coord (X.toPV.act σ (x - z)) (SAV.AV.den X))
    simp only [map_sum, map_mul, map_div₀, (hK hσ).toStable.coord_act, hσ _ (hpd i _)]
  have hm : t x ∈ padAlg e :=
    MarkGal.mem_iff_fixed.mpr fun σ hσ => by
      have hσK : Fixes σ K := fun y hy => hσ y (hpad hy)
      rw [ht σ hσK, MarkGal.rat_act hx ((hK hσK).toStable) hσ]
  have hp : 0 < (p.val : ℝ)⁻¹ ^ n := pow_pos (inv_pos.mpr (by exact_mod_cast p.property.pos)) _
  have hb : (World.fin e).v (t x) ≤ 1 := by
    unfold t; rw [map_div₀, map_pow, PktWorld.v_p, h, div_self hp.ne']
  have hr : (World.fin e).v (g (t x) - t x) < 1 := Pads.residue hg hm hb
  rw [ht g hfix] at hr
  unfold t at hr
  rwa [← sub_div, map_div₀, map_pow, PktWorld.v_p, div_lt_one hp] at hr

/-! ### `Setup.success`, `Mark.Target`, and `Mark.Lifting` (`Mark.Target`, `Mark.Lifting`) -/

lemma Setup.success [NNTheory] [SAV.MetricKit] [SmoothKit] [Pads]
    {X : SAV.AV} [X.Standard] [X.Algebraic]
    {p : Nat.Primes} {e : Pad p} {K : Amb} {m L : ℕ}
    {ι : Type} [Fintype ι] {z : ι → X.pts} {k : ι → X.ι}
    (S : MarkSetup.Setup X e K m L z k) (hg : 0 < SAV.AV.g X)
    {f : Fin (SAV.AV.g X) → X.pts → ℂ} (hf : ∀ i, f i ∈ X.toPV.forms L)
    (hb : ∀ i x, fee X 1 L (.fin e) (f i) x ≤ 1)
    (outer : Outer X e L z f)
    (inner : ∀ a, Inner.Results X (.fin e) (z a)
      (fun i => m * MarkLin.factor X i) (fun i => (p.val : ℝ)⁻¹ ^ avWt X i) L f) :
    Mark.Success X e K m L z f where
  count a := by
    rw [(inner a).count, Finset.prod_mul_distrib, MarkLin.factor_prod X hg]
    simp [mul_comm]
  transverse x hx := by
    by_cases h : ∀ a, 1 ≤ X.toPV.chord (.fin e) (z a) x
    · exact (outer.simple S.good hf hb h hx).1
    push Not at h
    obtain ⟨a, ha⟩ := h
    have ha' : X.toPV.chord (.fin e) x (z a) < 1 := by
      have : X.toPV.chord (.fin e) x (z a) = X.toPV.chord (.fin e) (z a) x := by
        unfold SAV.PV.chord; rw [PktWorld.wedge_comm (.fin e), mul_comm]
      rwa [this]
    exact (inner a).transverse hx ha'
  fixed hpad x hx hrat g hi hfix hy := by
    have hc := chord_inertia hrat (S.defined hfix).toStable hi
    by_cases h : ∀ a, 1 ≤ X.toPV.chord (.fin e) (z a) x
    · exact (outer.simple S.good hf hb h hx).2 _ hy hc
    push Not at h
    obtain ⟨a, ha⟩ := h
    have ha' : X.toPV.chord (.fin e) x (z a) < 1 := by
      have : X.toPV.chord (.fin e) x (z a) = X.toPV.chord (.fin e) (z a) x := by
        unfold SAV.PV.chord; rw [PktWorld.wedge_comm (.fin e), mul_comm]
      rwa [this]
    have hd : X.toPV.chord (.fin e) (X.toPV.act g x) (z a) < 1 :=
      (PatchProof.chord_triangle_ultra X.toPV (.fin e) _ x _).trans_lt (max_lt hc ha')
    exact (inner a).separated hy hd hx ha' fun i =>
      inertia_parameter S.defined hpad (S.rat a) hrat hi hfix ((inner a).radius hx ha' i)

theorem mark_target_proof [NNTheory] [SAV.MetricKit] [SmoothKit] [DiscKit]
    [BertiniTheory] [PacketKit] [Inner.PatchKit] [Pads] : Mark.Target where
  target X _ _ hg := by
    obtain ⟨C, hC⟩ := MarkSetup.marking_constants X
    refine ⟨C, ?_⟩
    intro m L hm ι _ hd p hp e K hK z hz hsep
    obtain ⟨good, hRob, hp', degree⟩ := hC m L _ hd p hp e
    let w := World.fin e
    choose k hk using fun a => PktWorld.exists_peak X.toPV w (z a)
    have S : MarkSetup.Setup X e K m L z k :=
      ⟨good, hK, hz, hk, fun {_ _} h => (hsep _ _ h).ge, degree⟩
    let n (i : Fin (SAV.AV.g X)) := m * MarkLin.factor X i
    let N := m * avE X
    let c := (p.val : ℂ) ^ N
    let r := (p.val : ℝ)⁻¹
    have hr : 0 < r := inv_pos.mpr (by exact_mod_cast p.property.pos)
    have hr' : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
    have hN : 0 < N := Nat.mul_pos hm (NNData.data X).e_pos
    have vc : w.v c = r ^ N := by simp [c, w, r, PktWorld.v_p]
    have hc : 0 < w.v c := vc.symm ▸ pow_pos hr _
    have hc' : w.v c < 1 := vc.trans_lt (pow_lt_one₀ hr.le hr' hN.ne')
    have hcK : c ∈ K := K.pow_mem (MarkGal.natCast_mem K p.val) N
    have hArc := MarkSetup.param_rat_arc_zero (NNTheory.param_defined X hK) hK
    obtain ⟨t, ht, hcov, hfee, hjet, houter⟩ :=
      Setup.outer S hArc hRob (fun i _ => binomial i (n i) c)
        (fun i _ => MarkLin.coeff_binomial_mem hcK i (n i))
        (fun i _ => MarkLin.coeff_binomial_int w hc'.le i (n i))
    refine ⟨t, ht, hcov, hfee, ?_⟩
    intro f hf happ hnear
    have bound (i : Fin (SAV.AV.g X)) (x : X.pts) : fee X 1 L w (f i) x ≤ 1 := by
      have : f i = (f i - t i) + t i := (sub_add_cancel _ _).symm
      rw [this]
      exact (MarkLin.fee_add_le 1 L e (f i - t i) (t i) x).trans (max_le ((happ i x).trans hr'.le) (hfee i x))
    apply Setup.success S hg hf bound (houter.perturb good ht hf hr' happ)
    intro a
    have hn (i : Fin (SAV.AV.g X)) : 0 < n i := Nat.mul_pos hm (MarkLin.factor_pos X i)
    have hu (i : Fin (SAV.AV.g X)) : w.v (n i : ℂ) = 1 := by
      have hl : n i ≤ m * avE X := Nat.mul_le_mul_left m (MarkLin.factor_le X i)
      exact (PktWorld.v_nat_unit e _).mpr (Nat.not_dvd_of_pos_of_lt (hn i) (hl.trans_lt hp'))
    have hw (i : Fin (SAV.AV.g X)) : n i * avWt X i = N := by
      simp [n, N, mul_assoc, MarkLin.factor_mul_wt]
    have scale (i : Fin (SAV.AV.g X)) : (r ^ avWt X i) ^ n i = w.v c := by
      rw [vc, pow_right_comm, ← pow_mul, hw]
    have hB : r ^ (N + 1) < w.v c := by
      rw [pow_succ, ← vc]; exact mul_lt_of_lt_one_right hc hr'
    refine Inner.PatchKit.patch good.disc good.slack (hk a) hn hu hc hc' (fun _ => pow_pos hr _)
      scale hN (fun i => (hw i).le) hf ht (fun i => hjet i a) bound hB ?_
    intro i s hs
    apply hnear i a
    have hs' : w.sup s ≤ r :=
      PktWorld.sup_le w hr.le fun j => (hs j).le.trans (pow_le_of_le_one hr.le hr'.le (by
        unfold avWt; split_ifs; exact one_ne_zero; exact (NNData.data X).e_pos.ne'))
    rw [PatchProof.add_chord_zero good.disc (z a) (hs'.trans_lt hr')]
    exact hs'

theorem mark_lifting_proof [NNTheory] [SAV.MetricKit] [SmoothKit] [DiscKit] [PacketKit] :
    Mark.Lifting where
  solveMarks X _ _ _ := by
    refine ⟨avJetSlack X + avE X + 3, ?_⟩
    filter_upwards [MarkSetup.eventually_good X] with p hp e K hK m L _ hL z hz i hi b hb hb'
    have S : MarkSetup.Setup X e K m L (fun _ : Unit => z) (fun _ => i) :=
      ⟨hp e, hK, fun _ => hz, fun _ => hi, by simp [Pairwise], by simp; omega⟩
    obtain ⟨r, hr, hri⟩ := S.solve (b := fun _ => b) (fun _ => hb')
    obtain ⟨P, hP, hsmall, huniq⟩ := MarkLin.column_projector (World.fin e).v Ultra.na S.system
    have hArc := MarkSetup.param_rat_arc_zero (NNTheory.param_defined X hK) hK
    refine ⟨(MarkLin.rowForm X L (P r)).val, (MarkLin.rowForm X L (P r)).property,
      MarkLin.rowForm_cov hK ?_, MarkLin.rowForm_fee (hp e).slack (hsmall r hri),
      S.system_eq.mp ((hP r).trans hr) ()⟩
    intro g hg
    exact huniq r _ ((S.galois hArc (fun _ => hb) hg ((hP r).trans hr)).trans hr.symm)
      (fun d hd => by simp [hd])
  observations X _ _ := by
    filter_upwards [MarkSetup.eventually_good X] with p hp e K hK n L z hz
    obtain ⟨i, hi⟩ := PktWorld.exists_peak X.toPV (.fin e) z
    have hArc := MarkSetup.param_rat_arc_zero (NNTheory.param_defined X hK) hK
    let σ : Fin (n ^ SAV.AV.g X) ≃ (Fin (SAV.AV.g X) → Fin n) := Fintype.equivOfCardEq (by simp)
    let β := fun j => Finsupp.equivFunOnFinite.symm (fun k => (σ j k).val)
    refine ⟨fun j => (coeff (β j)).comp (MarkH.jetLM (PktWorld.peak_ne X.toPV (.fin e) z i hi) L),
      fun f hf j => MarkSetup.jet_mem hK hArc hz i hf (β j), ?_⟩
    intro f hf
    refine ⟨fun j => MarkH.jet_coeff_le (hp e).disc (hp e).slack hi f.property hf (β j), ?_⟩
    intro h
    refine MarkH.jet_small (hp e).disc (hp e).slack hi f.property hf (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)) n ?_
    intro d hd
    obtain ⟨j, hj⟩ := σ.surjective (fun k => ⟨d k, (d.le_degree k).trans_lt hd⟩)
    have hβ : β j = d := by ext k; simp [β, hj]
    rw [← hβ]
    exact h j

end MarkProof
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
