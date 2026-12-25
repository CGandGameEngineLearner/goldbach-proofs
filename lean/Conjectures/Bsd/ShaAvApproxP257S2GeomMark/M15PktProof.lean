import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M14PktStandard

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Proves Conjectures.Bsd.ShaAvApproxBaseV1.PacketKit (S2_GeomMark Layer 3/5).

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

namespace PktProof

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open MvPowerSeries
open MvPolynomial (aeval)

/-! ### Valuation ring `ball e` -/

def ball {q : Nat.Primes} (e : Pad q) : Subring ℂ :=
  { carrier := {x | (World.fin e).v x ≤ 1}
    mul_mem' := fun {a b} ha hb => by change (World.fin e).v (a * b) ≤ 1; rw [map_mul]; exact mul_le_one₀ ha ((World.fin e).v.nonneg b) hb
    one_mem' := by simp , add_mem' := fun {a b} ha hb => (PktWorld.ultra_add a b).trans (max_le ha hb)
    zero_mem' := by simp
    neg_mem' := fun {a} ha => by change (World.fin e).v (-a) ≤ 1; rwa [(World.fin e).v.map_neg] }

lemma mem_ball {q : Nat.Primes} {e : Pad q} {x : ℂ} : x ∈ ball e ↔ (World.fin e).v x ≤ 1 := Iff.rfl

lemma ball_unit {q : Nat.Primes} {e : Pad q} {x : ball e} (h : 1 ≤ (World.fin e).v x) : IsUnit x := by
  have hi : (x : ℂ)⁻¹ ∈ ball e := by rw [mem_ball, map_inv₀]; exact inv_le_one_of_one_le₀ h
  have hx : (x : ℂ) ≠ 0 := fun hz => by rw [hz, map_zero] at h; exact not_le_of_gt zero_lt_one h
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

def pull {q : Nat.Primes} {e : Pad q} {σ : Type*} (y : MvPowerSeries σ ℂ)
    (hy : ∀ d, (World.fin e).v (coeff d y) ≤ 1) : MvPowerSeries σ (ball e) :=
  fun d => ⟨coeff d y, hy d⟩

lemma map_pull {q : Nat.Primes} {e : Pad q} {σ : Type*} (y : MvPowerSeries σ ℂ)
    (hy : ∀ d, (World.fin e).v (coeff d y) ≤ 1) :
    map (ball e).subtype (pull y hy) = y := by
  ext d; rw [coeff_map]; rfl

lemma map_injective {q : Nat.Primes} {σ : Type*} (e : Pad q) :
    Function.Injective (map (σ := σ) (ball e).subtype) := by
  intro x y h
  refine MvPowerSeries.ext fun d => ?_
  have := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at this
  exact Subtype.ext this

lemma lift_poly {q : Nat.Primes} {e : Pad q} {τ : Type*} {P : MvPolynomial τ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (hc : ∀ d, (World.fin e).v (P.coeff d) ≤ 1) :
    ∃ Q : MvPolynomial τ (ball e), Q.IsHomogeneous k ∧ Q.map (ball e).subtype = P := by
  have h : P ∈ Set.range (MvPolynomial.map (ball e).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc'
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc'
    exact ⟨⟨_, hc d⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := h
  exact ⟨Q, .of_map (ball e).subtype_injective hP, rfl⟩

lemma coeff_poly {q : Nat.Primes} {e : Pad q} {τ : Type*} (Q : MvPolynomial τ (ball e))
    (d : τ →₀ ℕ) : (World.fin e).v ((Q.map (ball e).subtype).coeff d) ≤ 1 := by
  rw [MvPolynomial.coeff_map]; exact (Q.coeff d).property

lemma map_aeval {q : Nat.Primes} {e : Pad q} {σ τ : Type*}
    (f : τ → MvPowerSeries σ (ball e)) (Q : MvPolynomial τ (ball e)) :
    map (ball e).subtype (aeval f Q) =
      aeval (fun i => map (ball e).subtype (f i)) (Q.map (ball e).subtype) := by
  rw [MvPolynomial.map_aeval]
  have h : (map (σ := σ) (ball e).subtype).comp (algebraMap _ _) =
      (algebraMap ℂ _).comp (ball e).subtype := RingHom.ext fun x => map_C (ball e).subtype x
  rw [h, ← MvPolynomial.eval₂Hom_map_hom]; rfl

/-! ### Frames and Good worlds -/

structure Frame {q : Nat.Primes} (X : SAV.AV) (e : Pad q) where
  z : X.pts
  i : X.ι
  peak : X.toPV.Peak (.fin e) z i

namespace Frame

variable {q : Nat.Primes} {X : SAV.AV} {e : Pad q} (a : Frame X e)

lemma exists_frame (e : Pad q) (z : X.pts) : ∃ a : Frame X e, a.z = z := by
  obtain ⟨i, hi⟩ := PktWorld.exists_peak X.toPV (.fin e) z
  exact ⟨⟨z, i, hi⟩, rfl⟩

def val (j : X.ι) : ball e :=
  ⟨PVH.aff X.toPV a.z a.i j, PktWorld.peak_aff_le X.toPV (.fin e) a.peak j⟩

lemma coe_val (j : X.ι) : (a.val j : ℂ) = PVH.aff X.toPV a.z a.i j := rfl

lemma peak_ne : X.coord a.z a.i ≠ 0 := PktWorld.peak_ne X.toPV (.fin e) a.z a.i a.peak

def arc [NNData] : Arc X.toPV (Fin (SAV.AV.g X)) :=
  Inf.lift X.toPV a.z + (avParam X).arc 0

lemma base_arc [NNData] [X.Standard] [X.Algebraic] {p : Params X} (hp : p.Disc (.fin e) 1) :
    (Inf.lift X.toPV a.z + p.arc 0).base = a.z := by
  letI := X.add
  have hb : (p.arc 0).base = 0 := by
    dsimp [Params.arc]; split_ifs with hex
    · exact hex.choose_spec.1
    · rfl
  change a.z + (p.arc 0).base = a.z
  rw [hb, add_zero]

lemma arc_base_eq [NNData] [X.Standard] [X.Algebraic]
    (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1) :
    a.arc.base = a.z := a.base_arc hd

lemma ne_arc [NNData] [X.Standard] [X.Algebraic]
    (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1) :
    X.coord a.arc.base a.i ≠ 0 := by
  rw [a.arc_base_eq hs hd]; exact a.peak_ne

lemma good_integ [NNData] [X.Standard] [X.Algebraic]
    (hd : (avParam X).Disc (.fin e) 1) (j : X.ι) (d : Fin (SAV.AV.g X) →₀ ℕ) :
    (World.fin e).v (coeff d (a.arc.aff a.i j)) ≤ 1 := by
  have hg := PktCauchy.add_gauss hd a.peak j
  have hc := PktCauchy.gauss_coeff_uniform (World.fin e) hg zero_lt_one d
  rw [one_pow, mul_one, PktWorld.loss_fin] at hc; exact hc

def series [NNData] [X.Standard] [X.Algebraic] (hd : (avParam X).Disc (.fin e) 1) (j : X.ι) :
    MvPowerSeries (Fin (SAV.AV.g X)) (ball e) :=
  pull _ (a.good_integ hd j)

lemma map_series [NNData] [X.Standard] [X.Algebraic] (hd : (avParam X).Disc (.fin e) 1) (j : X.ι) :
    map (ball e).subtype (a.series hd j) = a.arc.aff a.i j := map_pull _ _

lemma series_self [NNData] [X.Standard] [X.Algebraic]
    (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1) :
    a.series hd a.i = 1 :=
  map_injective e (by rw [a.map_series hd, map_one, SAV.PV.Inf.aff_self a.arc (a.ne_arc hs hd)])

lemma constantCoeff_series [NNData] [X.Standard] [X.Algebraic]
    (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1) (j : X.ι) :
    constantCoeff (a.series hd j) = a.val j := by
  apply (ball e).subtype_injective
  rw [← constantCoeff_map, a.map_series hd]
  change Aug.res (a.arc.aff a.i j) = PVH.aff X.toPV a.z a.i j
  rw [SAV.PV.Inf.res_aff a.arc a.i j, a.arc_base_eq hs hd]; rfl

def coords [NNData] [X.Standard] [X.Algebraic] (hd : (avParam X).Disc (.fin e) 1)
    (n : ℕ) (j : X.ι) : SAV.Taylor (avWt X) n (ball e) :=
  SAV.Taylor.cut (avWt X) n (a.series hd j)

def span [NNData] [X.Standard] [X.Algebraic] (hd : (avParam X).Disc (.fin e) 1) (n : ℕ) :
    Submodule (ball e) (SAV.Taylor (avWt X) n (ball e)) :=
  Submodule.span (ball e) (Set.range (a.coords hd n))

lemma mem_span [NNData] [X.Standard] [X.Algebraic] (hd : (avParam X).Disc (.fin e) 1)
    (n : ℕ) (j : X.ι) : a.coords hd n j ∈ a.span hd n :=
  Submodule.subset_span ⟨j, rfl⟩

lemma one_mem_span [NNData] [X.Standard] [X.Algebraic]
    (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1) (n : ℕ) :
    1 ∈ a.span hd n := by
  have h := a.mem_span hd n a.i
  rwa [coords, a.series_self hs hd, map_one] at h

lemma constantCoeff_coords [NNData] [X.Standard] [X.Algebraic]
    (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1) (n : ℕ) (j : X.ι) :
    SAV.Taylor.constantCoeff (a.coords hd n j) = a.val j := by
  rw [coords, SAV.Taylor.constantCoeff_cut, a.constantCoeff_series hs hd]

lemma map_aeval_coords [NNData] [X.Standard] [X.Algebraic] (hd : (avParam X).Disc (.fin e) 1)
    (n : ℕ) (Q : MvPolynomial X.ι (ball e)) :
    SAV.Taylor.map (ball e).subtype (aeval (a.coords hd n) Q) =
      SAV.Taylor.cut (avWt X) n (aeval (a.arc.aff a.i) (Q.map (ball e).subtype)) := by
  unfold coords
  rw [← MvPolynomial.comp_aeval_apply, SAV.Taylor.map_cut, map_aeval, funext (a.map_series hd)]

lemma fits [NNData] [X.Standard] [X.Algebraic] (hd : (avParam X).Disc (.fin e) 1) (n : ℕ)
    {Q : MvPolynomial X.ι (ball e)} {y : MvPowerSeries (Fin (SAV.AV.g X)) ℂ}
    (hy : ∀ d, (World.fin e).v (coeff d y) ≤ 1)
    (h : aeval (a.coords hd n) Q = SAV.Taylor.cut (avWt X) n (pull y hy)) :
    Packet.Fits X (Q.map (ball e).subtype) a.z a.i n y := by
  have := congrArg (SAV.Taylor.map (ball e).subtype) h
  rw [a.map_aeval_coords hd, SAV.Taylor.map_cut, map_pull, SAV.Taylor.cut_eq_cut_iff] at this
  exact this

/-! ### Origin span and separators -/

lemma sep [NNData] [X.Standard] [X.Algebraic] (hd : (avParam X).Disc (.fin e) 1)
    (a b : Frame X e) (n t : ℕ) (hs : X.slack.toFun (.fin e) = 1)
    (h : 1 ≤ X.toPV.chord (.fin e) a.z b.z) :
    SAV.Packet.Sep (ball e) (a.coords hd n) (b.coords hd t) (t + 1) := by
  letI := X.fin
  haveI : Nonempty X.ι := ⟨a.i⟩
  obtain ⟨⟨i, j⟩, hij⟩ := PktWorld.exists_eq_sup (World.fin e) fun p : X.ι × X.ι =>
    PVH.aff X.toPV a.z a.i p.1 * PVH.aff X.toPV b.z b.i p.2 -
      PVH.aff X.toPV a.z a.i p.2 * PVH.aff X.toPV b.z b.i p.1
  have hu : IsUnit (a.val i * b.val j - a.val j * b.val i) := by
    apply ball_unit
    have hch : X.toPV.chord (.fin e) a.z b.z =
        (World.fin e).wedge (PVH.aff X.toPV a.z a.i) (PVH.aff X.toPV b.z b.i) := by
      have ha_ne : X.coord a.z a.i ≠ 0 := a.peak_ne
      have hb_ne : X.coord b.z b.i ≠ 0 := b.peak_ne
      have hscale : (World.fin e).wedge (PVH.aff X.toPV a.z a.i) (PVH.aff X.toPV b.z b.i) =
          (World.fin e).wedge (X.coord a.z) (X.coord b.z) / (X.toPV.size (.fin e) a.z * X.toPV.size (.fin e) b.z) := by
        have hwa : ∀ p : X.ι × X.ι,
            (World.fin e).v (PVH.aff X.toPV a.z a.i p.1 * PVH.aff X.toPV b.z b.i p.2 -
              PVH.aff X.toPV a.z a.i p.2 * PVH.aff X.toPV b.z b.i p.1) =
            (World.fin e).v (X.coord a.z p.1 * X.coord b.z p.2 - X.coord a.z p.2 * X.coord b.z p.1) /
              (X.toPV.size (.fin e) a.z * X.toPV.size (.fin e) b.z) := fun p => by
          have heq : PVH.aff X.toPV a.z a.i p.1 * PVH.aff X.toPV b.z b.i p.2 -
              PVH.aff X.toPV a.z a.i p.2 * PVH.aff X.toPV b.z b.i p.1 =
              (X.coord a.z p.1 * X.coord b.z p.2 - X.coord a.z p.2 * X.coord b.z p.1) /
                (X.coord a.z a.i * X.coord b.z b.i) := by
            change (X.coord a.z p.1 / X.coord a.z a.i) * (X.coord b.z p.2 / X.coord b.z b.i) -
              (X.coord a.z p.2 / X.coord a.z a.i) * (X.coord b.z p.1 / X.coord b.z b.i) = _
            field_simp [ha_ne, hb_ne]
          rw [heq, map_div₀, map_mul, a.peak, b.peak]
        have hp : 0 < X.toPV.size (.fin e) a.z * X.toPV.size (.fin e) b.z :=
          mul_pos (PktWorld.size_pos X.toPV (.fin e) a.z) (PktWorld.size_pos X.toPV (.fin e) b.z)
        apply le_antisymm
        · refine PktWorld.sup_le _ (div_nonneg (PktWorld.wedge_nonneg _ _ _) hp.le) fun p => ?_
          rw [hwa p]
          exact div_le_div_of_nonneg_right (PktWorld.le_wedge _ _ _ p.1 p.2) hp.le
        · rw [div_le_iff₀ hp]
          refine PktWorld.sup_le _ (mul_nonneg (PktWorld.wedge_nonneg _ _ _) hp.le) fun p => ?_
          have h1 := PktWorld.le_sup (World.fin e) (fun q : X.ι × X.ι => PVH.aff X.toPV a.z a.i q.1 * PVH.aff X.toPV b.z b.i q.2 - PVH.aff X.toPV a.z a.i q.2 * PVH.aff X.toPV b.z b.i q.1) p
          rw [hwa p, div_le_iff₀ hp] at h1
          exact h1
      exact hscale.symm
    change 1 ≤ (World.fin e).v ((a.val i : ℂ) * b.val j - (a.val j : ℂ) * b.val i)
    change (World.fin e).v (PVH.aff X.toPV a.z a.i i * PVH.aff X.toPV b.z b.i j - PVH.aff X.toPV a.z a.i j * PVH.aff X.toPV b.z b.i i) ≥ 1
    rw [hij]
    exact h.trans_eq hch
  let L : MvPolynomial X.ι (ball e) := MvPolynomial.X i * MvPolynomial.C (b.val j) - MvPolynomial.X j * MvPolynomial.C (b.val i)
  have hL : L.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_C _ _)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_C _ _))
  have h0 (c : Frame X e) (k : ℕ) : SAV.Taylor.constantCoeff (aeval (c.coords hd k) L) =
      c.val i * b.val j - c.val j * b.val i := by
    rw [MvPolynomial.comp_aeval_apply, funext (c.constantCoeff_coords hs hd k), MvPolynomial.aeval_eq_eval]
    simp [L]
  refine ⟨L ^ (t + 1), by simpa only [one_mul] using hL.pow (t + 1), ?_, ?_⟩
  · rw [map_pow, SAV.Taylor.isUnit_iff_constantCoeff, map_pow, h0]; exact hu.pow _
  · rw [map_pow]
    exact SAV.Taylor.pow_eq_zero (fun k => by dsimp [avWt]; split_ifs with hk; exact Nat.one_pos; exact (NNData.data X).e_pos) (by rw [h0, mul_comm, sub_self]) (Nat.lt_succ_self _)

lemma exists_span_top [NNData] [SAV.MetricKit] [X.Standard] [X.Algebraic]
    (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1)
    (hg : GoodJet X q) {n m : ℕ} (hn : n ≤ m * avE X) :
    ∃ a : Frame X e, a.span hd n ^ (m + avJetSlack X) = ⊤ := by
  letI := X.add
  have hsz : X.toPV.size (.fin e) 0 = 1 := by
    have := PktWorld.weight_eq X hs 0
    rw [PktWorld.weight_zero X (.fin e)] at this
    exact (inv_eq_one.mp this.symm)
  let a : Frame X e := ⟨0, X.toPV.lead 0, by change (World.fin e).v (X.coord 0 (X.toPV.lead 0)) = _; rw [SAV.PV.coord_lead, map_one, hsz]⟩
  have ha : a.arc.aff a.i = ((avParam X).arc 0).coord := by
    have h0 : a.arc = (avParam X).arc 0 := by
      dsimp only [arc, a]; change Inf.lift X.toPV 0 + (avParam X).arc 0 = (avParam X).arc 0
      exact zero_add ((avParam X).arc 0)
    rw [h0]
    have hbase : ((avParam X).arc 0).base = 0 := by
      dsimp [Params.arc]; split_ifs with hex
      · exact hex.choose_spec.1
      · rfl
    funext j
    change ((avParam X).arc 0).coord j * Ring.inverse (((avParam X).arc 0).coord (X.toPV.lead 0)) = _
    rw [show X.toPV.lead 0 = X.toPV.lead ((avParam X).arc 0).base from congrArg X.toPV.lead hbase.symm,
        ((avParam X).arc 0).norm, Ring.inverse_one, mul_one]
  have hw : ∀ k, 0 < avWt X k := fun k => by dsimp [avWt]; split_ifs with hk; exact Nat.one_pos; exact (NNData.data X).e_pos
  haveI : Finite (SAV.Taylor.idx (avWt X) n) := by
    let e : SAV.Taylor.idx (avWt X) n → (Fin (SAV.AV.g X) → Fin (n + 1)) := fun d k =>
      ⟨d.val k, Nat.lt_succ_of_le (by
        have h1 : d.val k * avWt X k ≤ Finsupp.weight (avWt X) d.val := by
          change d.val k * avWt X k ≤ ∑ i ∈ d.val.support, d.val i * avWt X i
          by_cases h0 : d.val k = 0
          · simp [h0]
          · exact Finset.single_le_sum (f := fun i => d.val i * avWt X i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
        exact le_trans (Nat.le_mul_of_pos_right _ (hw k)) (h1.trans d.property))⟩
    exact Finite.of_injective e fun u v huv => by cases u; cases v; congr 1; exact Finsupp.ext fun k => congrArg Fin.val (congrFun huv k)
  letI : Fintype (SAV.Taylor.idx (avWt X) n) := Fintype.ofFinite _
  refine ⟨a, top_unique fun x _ => ?_⟩
  rw [← SAV.Taylor.sum_monomial_eq x]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hmem : SAV.Taylor.monomial d.val (1 : ball e) ∈ a.span hd n ^ (m + avJetSlack X) := by
    obtain ⟨F, -, hF⟩ := ‹X.Algebraic›.exists_defined
    have hi (j β) : letI : Fact q.val.Prime := ⟨q.property⟩; ‖e (coeff β (((avParam X).arc 0).coord j))‖ ≤ 1 := by
      have := a.good_integ hd j β
      rw [ha] at this; exact this
    obtain ⟨P, hP, hc, he⟩ := hg e hi F hF m d.val
    obtain ⟨Q, hQ, hmap⟩ := lift_poly (e := e) hP (fun idx => (hc idx).2)
    rw [span, SAV.Packet.mem_span_power]
    refine ⟨Q, hQ, SAV.Taylor.map_injective (ball e).subtype_injective ?_⟩
    rw [a.map_aeval_coords hd, hmap, ha, SAV.Taylor.map_monomial, map_one]
    refine SAV.Taylor.ext fun t ht => ?_
    rw [SAV.Taylor.coeff_cut ht, he t (ht.trans hn), SAV.Taylor.coeff_monomial ht]
  have h := Submodule.smul_mem _ (SAV.Taylor.coeff d.val x) hmem
  rwa [← map_smul, smul_eq_mul, mul_one] at h

/-! ### Dyadic transport (Taylor.Pair) -/

private def segre {X : SAV.AV} {e : Pad q} [NNData] [X.Standard] [X.Algebraic]
    (hd : (avParam X).Disc (.fin e) 1) (c s : Frame X e) (k : (X.toPV.prod X.toPV).ι) :
    MvPowerSeries (Fin (SAV.AV.g X)) (ball e) :=
  c.series hd (ofLex k).1 * MvPowerSeries.C (s.val (ofLex k).2)

private def scalar {X : SAV.AV} {e : Pad q} [NNData] (c s : Frame X e) :
    MvPowerSeries (Fin (SAV.AV.g X)) ℂ :=
  Ring.inverse (c.arc.coord c.i) * MvPowerSeries.C ((X.coord s.z s.i)⁻¹)

private lemma map_segre {X : SAV.AV} {e : Pad q} [NNData] [X.Standard] [X.Algebraic]
    (hd : (avParam X).Disc (.fin e) 1) (c s : Frame X e) :
    (fun k => map (ball e).subtype (segre hd c s k)) =
      scalar c s • (SAV.PV.Inf.pair c.arc (Inf.lift X.toPV s.z)).coord := by
  funext k
  rw [segre, map_mul, c.map_series hd, map_C]
  change c.arc.aff c.i (ofLex k).1 * MvPowerSeries.C (s.val (ofLex k).2 : ℂ) =
    scalar c s * (c.arc.coord (ofLex k).1 * MvPowerSeries.C (X.coord s.z (ofLex k).2))
  rw [s.coe_val, PVH.aff, div_eq_mul_inv, map_mul, Inf.aff, scalar]
  ring

private lemma mem_square {X : SAV.AV} {e : Pad q} [NNData] [X.Standard] [X.Algebraic]
    (hd : (avParam X).Disc (.fin e) 1) (c s : Frame X e) (n : ℕ)
    {Q : MvPolynomial (X.toPV.prod X.toPV).ι (ball e)} (hQ : Q.IsHomogeneous 2) :
    SAV.Taylor.cut (avWt X) n (aeval (segre hd c s) Q) ∈ c.span hd n ^ 2 := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : Submodule.span (ball e)
      (Set.range (fun k => SAV.Taylor.cut (avWt X) n (segre hd c s k))) ≤ c.span hd n := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change SAV.Taylor.cut (avWt X) n (segre hd c s k) ∈ c.span hd n
    rw [segre, map_mul, SAV.Taylor.cut_C, SAV.Taylor.C_eq_algebraMap, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (c.mem_span hd n _)
  apply pow_le_pow_left' h 2
  rw [SAV.Packet.mem_span_power]
  exact ⟨Q, hQ, rfl⟩

private def factor {X : SAV.AV} {e : Pad q} [NNData] (a b c s : Frame X e) :
    MvPowerSeries (Fin (SAV.AV.g X)) ℂ :=
  PktStd.para c.arc (Inf.lift X.toPV s.z) * scalar c s ^ 2 * (a.arc.coord a.i * b.arc.coord b.i)

lemma spans [NNData] [SAV.MetricKit] [X.Standard] [X.Algebraic]
    (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1) (hg : GoodJet X q)
    (z : Frame X e) {n m : ℕ} (hn : n ≤ m * avE X) :
    SAV.Packet.Spans (ball e) (z.coords hd n) (m + avJetSlack X + 2) := by
  letI := X.add
  have pair_lem (a b c s : Frame X e) (ha : a.z = c.z + s.z) (hb : b.z = c.z - s.z) :
      SAV.Packet.Below (a.span hd n * b.span hd n) (c.span hd n ^ 2) := by
    choose Q hQ hmap using fun i j =>
      lift_poly (e := e) (PktStd.addPoly_homogeneous i j)
        (fun d => (PktWorld.addPoly_coeff_le X (.fin e) i j d).trans hs.le)
    have feq (i j : X.ι) :
        map (ball e).subtype (aeval (segre hd c s) (Q i j)) =
          factor a b c s * (a.arc.aff a.i i * b.arc.aff b.i j) := by
      have ea : a.arc = c.arc + Inf.lift X.toPV s.z := by
        rw [arc, ha, SAV.PV.Inf.lift_add, arc, add_right_comm]
      have eb : b.arc = c.arc - Inf.lift X.toPV s.z := by
        rw [arc, hb, SAV.PV.Inf.lift_sub, arc]; exact sub_add_eq_add_sub _ _ _
      rw [map_aeval, map_segre hd, hmap i j,
          PVH.aeval_hom_smul (PktStd.addPoly_homogeneous i j),
          PktStd.addPoly_eval c.arc (Inf.lift X.toPV s.z) i j,
          ← ea, ← eb,
          ← SAV.PV.Inf.aff_mul_coord a.arc (a.ne_arc hs hd) i,
          ← SAV.PV.Inf.aff_mul_coord b.arc (b.ne_arc hs hd) j, factor]
      ring
    let u := aeval (segre hd c s) (Q a.i b.i)
    have hu : map (ball e).subtype u = factor a b c s := by
      dsimp only [u]
      rw [feq a.i b.i, SAV.PV.Inf.aff_self a.arc (a.ne_arc hs hd),
          SAV.PV.Inf.aff_self b.arc (b.ne_arc hs hd), mul_one, mul_one]
    have hnorm : (World.fin e).v (constantCoeff (factor a b c s)) = 1 := by
      have hv := PktWorld.weight_para X (.fin e) c.z s.z
      rw [← ha, ← hb] at hv
      simp only [PktWorld.weight_eq X hs] at hv
      have hres : constantCoeff (factor a b c s) =
          X.para c.z s.z * (X.coord c.z c.i)⁻¹ ^ 2 * (X.coord s.z s.i)⁻¹ ^ 2 *
            (X.coord a.z a.i * X.coord b.z b.i) := by
        change Aug.res (factor a b c s) = _
        dsimp only [factor, scalar]
        rw [map_mul, map_mul, map_pow, map_mul, map_mul,
            PktStd.res_para, c.arc_base_eq hs hd,
            (show Aug.res (Ring.inverse (c.arc.coord c.i)) = Ring.inverse (Aug.res (c.arc.coord c.i)) from by
              have hne : Aug.res (c.arc.coord c.i) ≠ 0 := by rw [c.arc.reduce c.i, c.arc_base_eq hs hd]; exact c.peak_ne
              have hu : IsUnit (c.arc.coord c.i) := Aug.unit hne
              have hm : Aug.res (c.arc.coord c.i) * Aug.res (Ring.inverse (c.arc.coord c.i)) = 1 := by rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
              rw [Ring.inverse_eq_inv]; exact eq_inv_of_mul_eq_one_right hm),
            show Aug.res (c.arc.coord c.i) = X.coord c.z c.i from (c.arc.reduce c.i).trans (by rw [c.arc_base_eq hs hd]),
            show Aug.res (a.arc.coord a.i) = X.coord a.z a.i from (a.arc.reduce a.i).trans (by rw [a.arc_base_eq hs hd]),
            show Aug.res (b.arc.coord b.i) = X.coord b.z b.i from (b.arc.reduce b.i).trans (by rw [b.arc_base_eq hs hd]),
            show Aug.res (MvPowerSeries.C ((X.coord s.z s.i)⁻¹)) = (X.coord s.z s.i)⁻¹ from constantCoeff_C _,
            show Ring.inverse (X.coord c.z c.i) = (X.coord c.z c.i)⁻¹ from Ring.inverse_eq_inv _]
        change X.para c.z s.z * ((X.coord c.z c.i)⁻¹ * (X.coord s.z s.i)⁻¹) ^ 2 * (X.coord a.z a.i * X.coord b.z b.i) = _
        ring
      rw [hres, map_mul, map_mul, map_mul, map_pow, map_pow, map_inv₀, map_inv₀, map_mul,
          a.peak, b.peak, c.peak, s.peak]
      have hsz_ne : X.toPV.size (.fin e) c.z ≠ 0 := (PktWorld.size_pos X.toPV (.fin e) c.z).ne'
      have hss_ne : X.toPV.size (.fin e) s.z ≠ 0 := (PktWorld.size_pos X.toPV (.fin e) s.z).ne'
      have hsa_ne : X.toPV.size (.fin e) a.z ≠ 0 := (PktWorld.size_pos X.toPV (.fin e) a.z).ne'
      have hsb_ne : X.toPV.size (.fin e) b.z ≠ 0 := (PktWorld.size_pos X.toPV (.fin e) b.z).ne'
      field_simp [hsz_ne, hss_ne, hsa_ne, hsb_ne] at hv ⊢
      linarith
    have hunit' : IsUnit u := by
      refine isUnit_iff_constantCoeff.mpr (ball_unit ?_)
      change 1 ≤ (World.fin e).v ((ball e).subtype (constantCoeff u))
      rw [← constantCoeff_map, hu, hnorm]
    refine SAV.Packet.Below.span_pair (hunit'.map (SAV.Taylor.cut (avWt X) n)) fun i j => ?_
    have he : u * (a.series hd i * b.series hd j) = aeval (segre hd c s) (Q i j) := by
      apply map_injective e
      rw [map_mul, map_mul, hu, a.map_series hd, b.map_series hd, feq i j]
    rw [coords, coords, ← map_mul, ← map_mul, he]
    exact mem_square hd c s n (hQ i j)
  obtain ⟨o, ho⟩ := exists_span_top hs hd hg hn
  refine SAV.Packet.spans_of_transport (fun t : Frame X e => t.coords hd n)
    (fun t => t.one_mem_span hs hd n) ?_ o _ ho z
  intro a c
  obtain ⟨s, hs'⟩ := exists_frame e (a.z - c.z)
  obtain ⟨b, hb'⟩ := exists_frame e (c.z - s.z)
  exact ⟨b, pair_lem a b c s (by rw [hs', add_sub_cancel]) hb'⟩

end Frame
end PktProof

theorem packetKit_proof [Conjectures.Bsd.ShaAvApproxBaseV1.NNData]
    [Conjectures.Bsd.ShaAvCoarseV1.SAV.MetricKit] :
    Conjectures.Bsd.ShaAvApproxBaseV1.PacketKit :=
  { interpolate := by
      intro X _ _ _ e hs hd hg M _ z i hi sep _ m hL y hy
      let f (a : M) : PktProof.Frame X e := ⟨z a, i a, hi a⟩
      obtain ⟨P, hP, he⟩ := SAV.Packet.interpolate (fun a => (f a).coords hd (m * Conjectures.Bsd.ShaAvApproxBaseV1.avE X))
        (fun a => (f a).spans hs hd hg (m := m) le_rfl)
        (fun {a b} h => (f a).sep hd (f b) _ _ hs (sep h))
        hL
        (fun a => SAV.Taylor.cut _ _ (PktProof.pull (y a) (hy a)))
      exact ⟨_, hP.map (PktProof.ball e).subtype, PktProof.coeff_poly P,
        fun a => (f a).fits hd _ (hy a) (he a)⟩
    mix := by
      intro X _ _ _ e hs hd hg M _ z i hi sep t j hj septr L m hL y hy v hv
      let f (a : M) : PktProof.Frame X e := ⟨z a, i a, hi a⟩
      let g : PktProof.Frame X e := ⟨t, j, hj⟩
      obtain ⟨P, hP, he, he'⟩ := SAV.Packet.interpolate_test (fun a => (f a).coords hd (m * Conjectures.Bsd.ShaAvApproxBaseV1.avE X))
        (fun a => (f a).spans hs hd hg (m := m) le_rfl)
        (fun {a b} h => (f a).sep hd (f b) _ _ hs (sep h))
        (g.coords hd (Conjectures.Bsd.ShaAvApproxBaseV1.avE X))
        (fun a => (f a).sep hd g _ _ hs (septr a))
        hL
        (fun a => SAV.Taylor.cut _ _ (PktProof.pull (y a) (hy a)))
        (SAV.Taylor.cut _ _ (PktProof.pull v hv))
        (g.spans hs hd hg (m := 1) (by rw [one_mul]) L (by omega) _)
      exact ⟨_, hP.map (PktProof.ball e).subtype, PktProof.coeff_poly P,
        fun a => (f a).fits hd _ (hy a) (he a), g.fits hd _ hv he'⟩ }

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
