import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.ResultantLink

noncomputable section
open Polynomial Finset GoldbachDesk.Hayes Function
open scoped Classical
namespace SunLow

section BranchProps

variable {k : Type} [Field k]

lemma branchTranslate_C (a c : k) :
    branchTranslate a (C c) = PowerSeries.C c := by
  change ((taylor a (C c) : k[X]) : PowerSeries k) = PowerSeries.C c
  rw [taylor_C, Polynomial.coe_C]

lemma branchTranslate_X (a : k) :
    branchTranslate a X = PowerSeries.C a + PowerSeries.X := by
  simp only [branchTranslate, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.taylorAlgHom_apply, taylor_X]
  change ((X + C a : k[X]) : PowerSeries k) = PowerSeries.C a + PowerSeries.X
  rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]

lemma branchTranslate_X_sub_C (a : k) :
    branchTranslate a (X - C a) = PowerSeries.X := by
  rw [map_sub, branchTranslate_X, branchTranslate_C]
  ring

lemma constantCoeff_branchTranslate (a : k) (p : k[X]) :
    PowerSeries.constantCoeff (branchTranslate a p) = p.eval a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  have h0 : PowerSeries.coeff 0 (branchTranslate a p) = (taylor a p).coeff 0 :=
    Polynomial.coeff_coe (taylor a p) 0
  rw [h0, taylor_coeff_zero]

lemma map_branchTranslate {L : Type} [Field L] (σ : k →+* L) (a : k) (p : k[X]) :
    PowerSeries.map σ (branchTranslate a p) = branchTranslate (σ a) (p.map σ) := by
  have hhom : (PowerSeries.map σ).comp (branchTranslate a) =
      (branchTranslate (σ a)).comp (Polynomial.mapRingHom σ) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [branchTranslate_C]
    · simp [branchTranslate_X]
  exact RingHom.congr_fun hhom p

lemma map_eval_branchTranslate {L : Type} [Field L] (σ : k →+* L) (a : k)
    (H : Polynomial k[X]) (y : PowerSeries k) :
    PowerSeries.map σ ((H.map (branchTranslate a)).eval y) =
      ((H.map (Polynomial.mapRingHom σ)).map (branchTranslate (σ a))).eval
        (PowerSeries.map σ y) := by
  rw [← eval_map_apply, Polynomial.map_map, Polynomial.map_map]
  congr 1
  congr 1
  apply RingHom.ext
  intro p
  exact map_branchTranslate σ a p

lemma order_map_eq {L : Type} [Field L] (σ : k →+* L) (s : PowerSeries k) :
    (PowerSeries.map σ s).order = s.order := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hn : (s.order.toNat : ℕ∞) = s.order := PowerSeries.coe_toNat_order hs
    rw [← hn]
    have hspec := PowerSeries.order_eq_nat.mp hn.symm
    apply PowerSeries.order_eq_nat.mpr
    refine ⟨?_, fun i hi => ?_⟩
    · rw [PowerSeries.coeff_map]
      exact (map_ne_zero σ).mpr hspec.1
    · rw [PowerSeries.coeff_map, hspec.2 i hi, map_zero]

lemma branch_unique {f : k[X]} {a b : k} (h4 : (4 : k) ≠ 0) (hb : b ≠ 0)
    {s₁ s₂ : PowerSeries k}
    (hc₁ : PowerSeries.constantCoeff s₁ = b) (hc₂ : PowerSeries.constantCoeff s₂ = b)
    (he₁ : ((model f).map (branchTranslate a)).eval s₁ = 0)
    (he₂ : ((model f).map (branchTranslate a)).eval s₂ = 0) :
    s₁ = s₂ := by
  have hp₁ : s₁ ^ 4 = branchTranslate a f := by
    simp only [model, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at he₁
    exact he₁
  have hp₂ : s₂ ^ 4 = branchTranslate a f := by
    simp only [model, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at he₂
    exact he₂
  let u : PowerSeries k := s₁ ^ 3 + s₁ ^ 2 * s₂ + s₁ * s₂ ^ 2 + s₂ ^ 3
  have hmul : (s₁ - s₂) * u = 0 := by
    dsimp only [u]
    calc
      (s₁ - s₂) * (s₁ ^ 3 + s₁ ^ 2 * s₂ + s₁ * s₂ ^ 2 + s₂ ^ 3) = s₁ ^ 4 - s₂ ^ 4 := by ring
      _ = 0 := by rw [hp₁, hp₂, sub_self]
  have hu : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have hcu : PowerSeries.constantCoeff u = 4 * b ^ 3 := by
      dsimp only [u]
      simp only [map_add, map_mul, map_pow, hc₁, hc₂]
      ring
    rw [hcu]
    exact mul_ne_zero h4 (pow_ne_zero 3 hb)
  have hsub : s₁ - s₂ = 0 := by
    obtain ⟨uu, huu⟩ := hu
    have h1 := congrArg (· * ((uu⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) hmul
    rw [zero_mul, mul_assoc, ← huu, Units.mul_inv, mul_one] at h1
    exact h1
  exact sub_eq_zero.mp hsub

def qBranch (f : k[X]) (a b : k) : PowerSeries k :=
  if h : (4 : k) ≠ 0 ∧ f.eval a ≠ 0 ∧ b ∈ fibreRoots f a then
    Classical.choose (model_lift h.1 h.2.1 h.2.2)
  else 0

lemma qBranch_spec {f : k[X]} {a b : k} (h4 : (4 : k) ≠ 0) (ha : f.eval a ≠ 0)
    (hb : b ∈ fibreRoots f a) :
    PowerSeries.constantCoeff (qBranch f a b) = b ∧
      ((model f).map (branchTranslate a)).eval (qBranch f a b) = 0 := by
  have h : (4 : k) ≠ 0 ∧ f.eval a ≠ 0 ∧ b ∈ fibreRoots f a := ⟨h4, ha, hb⟩
  simp only [qBranch, dite_eq_left h]
  exact Classical.choose_spec (model_lift h.1 h.2.1 h.2.2)

lemma qBranch_constantCoeff {f : k[X]} {a b : k} (h4 : (4 : k) ≠ 0) (ha : f.eval a ≠ 0)
    (hb : b ∈ fibreRoots f a) :
    PowerSeries.constantCoeff (qBranch f a b) = b :=
  (qBranch_spec h4 ha hb).1

lemma qBranch_eval_model {f : k[X]} {a b : k} (h4 : (4 : k) ≠ 0) (ha : f.eval a ≠ 0)
    (hb : b ∈ fibreRoots f a) :
    ((model f).map (branchTranslate a)).eval (qBranch f a b) = 0 :=
  (qBranch_spec h4 ha hb).2

lemma qBranch_pow_four {f : k[X]} {a b : k} (h4 : (4 : k) ≠ 0) (ha : f.eval a ≠ 0)
    (hb : b ∈ fibreRoots f a) :
    (qBranch f a b) ^ 4 = branchTranslate a f := by
  have h := qBranch_eval_model h4 ha hb
  simp only [model, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
    eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
  exact h

lemma qBranch_eq_of_spec {f : k[X]} {a b : k} (h4 : (4 : k) ≠ 0) (ha : f.eval a ≠ 0)
    (hb : b ∈ fibreRoots f a) {s : PowerSeries k}
    (hc : PowerSeries.constantCoeff s = b)
    (he : ((model f).map (branchTranslate a)).eval s = 0) :
    s = qBranch f a b := by
  have hb0 : b ≠ 0 := by
    intro h0
    have h4b := mem_fibreRoots.mp hb
    rw [h0] at h4b
    exact ha (by simpa using h4b.symm)
  exact branch_unique h4 hb0 hc (qBranch_constantCoeff h4 ha hb) he (qBranch_eval_model h4 ha hb)

lemma qBranch_map {L : Type} [Field L] (σ : k →+* L) {f : k[X]} {a b : k}
    (h4 : (4 : k) ≠ 0) (ha : f.eval a ≠ 0) (hb : b ∈ fibreRoots f a) :
    PowerSeries.map σ (qBranch f a b) = qBranch (f.map σ) (σ a) (σ b) := by
  have h4L : (4 : L) ≠ 0 := by
    have h4s : σ 4 = 4 := by rw [show (4 : k) = 1 + 1 + 1 + 1 by ring]; simp; ring
    rw [← h4s]
    exact (map_ne_zero σ).mpr h4
  have haL : (f.map σ).eval (σ a) ≠ 0 := by
    rw [eval_map_apply]
    exact (map_ne_zero σ).mpr ha
  have hbL : σ b ∈ fibreRoots (f.map σ) (σ a) := by
    rw [mem_fibreRoots, eval_map_apply, ← map_pow, mem_fibreRoots.mp hb]
  refine qBranch_eq_of_spec h4L haL hbL ?_ ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]
    exact congrArg σ (qBranch_constantCoeff h4 ha hb)
  · have hmod : (model f).map (Polynomial.mapRingHom σ) = model (f.map σ) := by
      simp [model]
    rw [← hmod, ← map_eval_branchTranslate, qBranch_eval_model h4 ha hb, map_zero]

theorem qBranch_order_sum [IsAlgClosed k] {f : k[X]} {a : k} (h4 : (4 : k) ≠ 0)
    (ha : f.eval a ≠ 0) (H : Polynomial k[X]) (hr : (model f).resultant H ≠ 0) :
    ∑ b ∈ fibreRoots f a, ((H.map (branchTranslate a)).eval (qBranch f a b)).order =
      (((model f).resultant H).rootMultiplicity a : ℕ∞) := by
  obtain ⟨y, hy, hsum⟩ := quartic_orders h4 ha H hr
  rw [← hsum]
  refine sum_congr rfl fun b hb => ?_
  rw [qBranch_eq_of_spec h4 ha hb (hy b hb).1 (hy b hb).2]

lemma qBranch_eval_ne_zero [IsAlgClosed k] {f : k[X]} {a b : k} (h4 : (4 : k) ≠ 0)
    (ha : f.eval a ≠ 0) (hb : b ∈ fibreRoots f a) (H : Polynomial k[X])
    (hr : (model f).resultant H ≠ 0) :
    (H.map (branchTranslate a)).eval (qBranch f a b) ≠ 0 := by
  intro h0
  have hsum := qBranch_order_sum h4 ha H hr
  have htop : ∑ c ∈ fibreRoots f a,
      ((H.map (branchTranslate a)).eval (qBranch f a c)).order = ⊤ := by
    rw [← add_sum_erase _ _ hb, h0, PowerSeries.order_zero, top_add]
  rw [htop] at hsum
  exact WithTop.top_ne_coe hsum

end BranchProps

section CycleConstruction

variable {q : ℕ} [Fact q.Prime]

lemma zmod_four_ne_zero (h3 : 3 < q) : (4 : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp (by simpa using h)
  have hle : q ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hprime : q ≠ 4 := by intro h4; subst h4; exact absurd (Fact.out : Nat.Prime 4) (by decide)
  omega

lemma clo_four_ne_zero (h3 : 3 < q) : (4 : Clo q) ≠ 0 := by
  have h4 : algebraMap (ZMod q) (Clo q) 4 = 4 := by
    rw [show (4 : ZMod q) = 1 + 1 + 1 + 1 by ring]; simp; ring
  rw [← h4]
  exact (map_ne_zero (algebraMap (ZMod q) (Clo q))).mpr (zmod_four_ne_zero h3)

lemma frobenius_comp_algebraMap :
    (frobenius (Clo q) q).comp (algebraMap (ZMod q) (Clo q)) = algebraMap (ZMod q) (Clo q) := by
  ext c
  change (algebraMap (ZMod q) (Clo q) c) ^ q = algebraMap (ZMod q) (Clo q) c
  rw [← map_pow, ZMod.pow_card]

lemma clo_pow_card_exists (x y : Clo q) :
    ∃ d : ℕ, 0 < d ∧ x ^ (q ^ d) = x ∧ y ^ (q ^ d) = y := by
  let E : IntermediateField (ZMod q) (Clo q) :=
    IntermediateField.adjoin (ZMod q) ({x, y} : Set (Clo q))
  have : FiniteDimensional (ZMod q) E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : Finite E := Module.finite_of_finite (ZMod q)
  let _ : Fintype E := Fintype.ofFinite E
  let d : ℕ := Module.finrank (ZMod q) E
  have hd : 0 < d := Module.finrank_pos
  have hcard : Fintype.card E = q ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card q]
  refine ⟨d, hd, ?_, ?_⟩
  · have hx : x ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
    have hpow := congrArg Subtype.val (FiniteField.pow_card (⟨x, hx⟩ : E))
    simpa [hcard] using hpow
  · have hy : y ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
    have hpow := congrArg Subtype.val (FiniteField.pow_card (⟨y, hy⟩ : E))
    simpa [hcard] using hpow

def baseF (G : (ZMod q)[X]) (b : ZMod q) : (ZMod q)[X] := C b⁻¹ * G

def curveF (G : (ZMod q)[X]) (b : ZMod q) : (Clo q)[X] :=
  (baseF G b).map (algebraMap (ZMod q) (Clo q))

lemma baseF_natDegree {G : (ZMod q)[X]} {b : ZMod q} (hb : b ≠ 0) :
    (baseF G b).natDegree = G.natDegree := by
  unfold baseF
  exact natDegree_C_mul (inv_ne_zero hb)

lemma curveF_natDegree {G : (ZMod q)[X]} {b : ZMod q} (hb : b ≠ 0) :
    (curveF G b).natDegree = G.natDegree := by
  rw [curveF, natDegree_map_eq_of_injective (algebraMap (ZMod q) (Clo q)).injective,
    baseF_natDegree hb]

lemma curveF_map_frobenius (G : (ZMod q)[X]) (b : ZMod q) :
    (curveF G b).map (frobenius (Clo q) q) = curveF G b := by
  rw [curveF, Polynomial.map_map, frobenius_comp_algebraMap]

lemma curveF_eval_iff {G : (ZMod q)[X]} {b : ZMod q} (hb : b ≠ 0) (a y : Clo q) :
    (curveF G b).eval a = y ^ 4 ↔
      (G.map (algebraMap (ZMod q) (Clo q))).eval a = algebraMap (ZMod q) (Clo q) b * y ^ 4 := by
  let ι := algebraMap (ZMod q) (Clo q)
  have hb' : ι b ≠ 0 := (map_ne_zero ι).mpr hb
  have he : (curveF G b).eval a = (ι b)⁻¹ * (G.map ι).eval a := by
    simp [curveF, baseF, ι]
  rw [he]
  constructor
  · intro h
    have h1 := congrArg (ι b * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ hb', one_mul] at h1
    exact h1
  · intro h
    have h1 := congrArg ((ι b)⁻¹ * ·) h
    rw [← mul_assoc, inv_mul_cancel₀ hb', one_mul] at h1
    exact h1

def mkPoint {G : (ZMod q)[X]} {b : ZMod q} (hb : b ≠ 0) {a y : Clo q}
    (ha : (curveF G b).eval a ≠ 0) (hy : y ∈ fibreRoots (curveF G b) a) : Point G b := by
  refine ⟨(a, y), ?_, ?_, clo_pow_card_exists a y⟩
  · intro hy0
    dsimp only at hy0
    have h4 := mem_fibreRoots.mp hy
    rw [hy0] at h4
    exact ha (by simpa using h4.symm)
  · exact (curveF_eval_iff hb a y).mp (mem_fibreRoots.mp hy).symm

lemma point_mem_fibreRoots {G : (ZMod q)[X]} {b : ZMod q} (hb : b ≠ 0) (P : Point G b) :
    P.val.2 ∈ fibreRoots (curveF G b) P.val.1 := by
  rw [mem_fibreRoots]
  exact ((curveF_eval_iff hb P.val.1 P.val.2).mpr P.property.2.1).symm

lemma point_eval_ne_zero {G : (ZMod q)[X]} {b : ZMod q} (hb : b ≠ 0) (P : Point G b) :
    (curveF G b).eval P.val.1 ≠ 0 := by
  rw [← mem_fibreRoots.mp (point_mem_fibreRoots hb P)]
  exact pow_ne_zero 4 P.property.1

def ptOrd {G : (ZMod q)[X]} {b : ZMod q} (H : Polynomial (Clo q)[X]) (P : Point G b) : ℕ :=
  (((H.map (branchTranslate P.val.1)).eval (qBranch (curveF G b) P.val.1 P.val.2)).order).toNat

lemma ptOrd_coe {G : (ZMod q)[X]} {b : ZMod q} (h3 : 3 < q) (hb : b ≠ 0)
    (H : Polynomial (Clo q)[X]) (hr : (model (curveF G b)).resultant H ≠ 0) (P : Point G b) :
    (ptOrd H P : ℕ∞) =
      ((H.map (branchTranslate P.val.1)).eval (qBranch (curveF G b) P.val.1 P.val.2)).order := by
  unfold ptOrd
  have hne := qBranch_eval_ne_zero (clo_four_ne_zero h3) (point_eval_ne_zero hb P)
    (point_mem_fibreRoots hb P) H hr
  exact PowerSeries.coe_toNat_order hne

lemma ptOrd_sum_fibre {G : (ZMod q)[X]} {b : ZMod q} (h3 : 3 < q) (hb : b ≠ 0)
    (H : Polynomial (Clo q)[X]) (hr : (model (curveF G b)).resultant H ≠ 0)
    {a : Clo q} (ha : (curveF G b).eval a ≠ 0) :
    ∑ y ∈ (fibreRoots (curveF G b) a).attach, ptOrd H (mkPoint hb ha y.property) =
      ((model (curveF G b)).resultant H).rootMultiplicity a := by
  have hcast : ((∑ y ∈ (fibreRoots (curveF G b) a).attach,
      ptOrd H (mkPoint hb ha y.property) : ℕ) : ℕ∞) =
      (((model (curveF G b)).resultant H).rootMultiplicity a : ℕ∞) := by
    rw [Nat.cast_sum]
    calc
      ∑ y ∈ (fibreRoots (curveF G b) a).attach,
          (ptOrd H (mkPoint hb ha y.property) : ℕ∞)
          = ∑ y ∈ (fibreRoots (curveF G b) a).attach,
              ((H.map (branchTranslate a)).eval (qBranch (curveF G b) a y.val)).order := by
            refine sum_congr rfl fun y _ => ?_
            exact ptOrd_coe h3 hb H hr (mkPoint hb ha y.property)
      _ = ∑ y ∈ fibreRoots (curveF G b) a,
            ((H.map (branchTranslate a)).eval (qBranch (curveF G b) a y)).order := by
            exact sum_attach (fibreRoots (curveF G b) a)
              (fun y => ((H.map (branchTranslate a)).eval (qBranch (curveF G b) a y)).order)
      _ = (((model (curveF G b)).resultant H).rootMultiplicity a : ℕ∞) :=
            qBranch_order_sum (clo_four_ne_zero h3) ha H hr
  exact Nat.cast_injective hcast

def secH (G : (ZMod q)[X]) (b : ZMod q) {d : ℕ} (ell0 : ZMod q) (v : Params q d) :
    Polynomial (Clo q)[X] :=
  sectionPoly (curveF G b) (algebraMap (ZMod q) (Clo q) ell0)
    (mapBox (algebraMap (ZMod q) (Clo q)) v)

def secNorm (G : (ZMod q)[X]) (b : ZMod q) {d : ℕ} (ell0 : ZMod q) (v : Params q d) :
    (Clo q)[X] :=
  pointNorm (curveF G b) (algebraMap (ZMod q) (Clo q) ell0)
    (mapBox (algebraMap (ZMod q) (Clo q)) v)

lemma secH_resultant (G : (ZMod q)[X]) (b : ZMod q) {d : ℕ} (ell0 : ZMod q) (v : Params q d) :
    (model (curveF G b)).resultant (secH G b ell0 v) = secNorm G b ell0 v :=
  model_resultant_section _ _ _

lemma secNorm_natDegree {G : (ZMod q)[X]} {b : ZMod q} (hb : b ≠ 0)
    (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4) {d : ℕ} (ell0 : ZMod q) (v : Params q d) :
    (secNorm G b ell0 v).natDegree = d + (3 * d + 256) := by
  refine norm_degree ?_ ?_ _ _
  · rw [curveF_natDegree hb]; omega
  · rw [curveF_natDegree hb]; exact hu

lemma secNorm_ne_zero {G : (ZMod q)[X]} {b : ZMod q} (hb : b ≠ 0)
    (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4) {d : ℕ} (ell0 : ZMod q) (v : Params q d) :
    secNorm G b ell0 v ≠ 0 := by
  intro h0
  have hd := secNorm_natDegree hb hl hu ell0 v
  rw [h0, natDegree_zero] at hd
  omega

lemma secNorm_root_eval_ne_zero {G : (ZMod q)[X]} {b : ZMod q}
    {d : ℕ} (ell0 : ZMod q) (v : Params q d) {a : Clo q}
    (ha : a ∈ (secNorm G b ell0 v).roots.toFinset) :
    (curveF G b).eval a ≠ 0 := by
  intro hf0
  have h1 := norm_avoids_zero (f := curveF G b) (algebraMap (ZMod q) (Clo q) ell0)
    (mapBox (algebraMap (ZMod q) (Clo q)) v) hf0
  have hroot : (secNorm G b ell0 v).eval a = 0 :=
    (mem_roots (ne_zero_of_mem_roots (Multiset.mem_toFinset.mp ha))).mp (Multiset.mem_toFinset.mp ha)
  rw [secNorm] at hroot
  rw [h1] at hroot
  exact one_ne_zero hroot

lemma secH_map_frobenius (G : (ZMod q)[X]) (b : ZMod q) {d : ℕ}
    (ell0 : ZMod q) (v : Params q d) :
    (secH G b ell0 v).map (Polynomial.mapRingHom (frobenius (Clo q) q)) = secH G b ell0 v := by
  unfold secH
  rw [sectionPoly_map, curveF_map_frobenius]
  have hfix : ∀ c : ZMod q, frobenius (Clo q) q (algebraMap (ZMod q) (Clo q) c) =
      algebraMap (ZMod q) (Clo q) c :=
    fun c => RingHom.congr_fun frobenius_comp_algebraMap c
  have hbox : mapBox (frobenius (Clo q) q) (mapBox (algebraMap (ZMod q) (Clo q)) v) =
      mapBox (algebraMap (ZMod q) (Clo q)) v := by
    ext j i
    exact hfix (v j i)
  rw [hfix ell0, hbox]

lemma ptOrd_secH_step {G : (ZMod q)[X]} {b : ZMod q} (h3 : 3 < q) (hb : b ≠ 0)
    {d : ℕ} (ell0 : ZMod q) (v : Params q d) (P : Point G b) :
    ptOrd (secH G b ell0 v) (step P) = ptOrd (secH G b ell0 v) P := by
  unfold ptOrd
  have hmap : PowerSeries.map (frobenius (Clo q) q)
      (((secH G b ell0 v).map (branchTranslate P.val.1)).eval
        (qBranch (curveF G b) P.val.1 P.val.2)) =
      (((secH G b ell0 v).map (branchTranslate (step P).val.1)).eval
        (qBranch (curveF G b) (step P).val.1 (step P).val.2)) := by
    rw [map_eval_branchTranslate, secH_map_frobenius,
      qBranch_map (frobenius (Clo q) q) (clo_four_ne_zero h3)
        (point_eval_ne_zero hb P) (point_mem_fibreRoots hb P),
      curveF_map_frobenius]
    rfl
  rw [← hmap, order_map_eq]

def zeroCycle (G : (ZMod q)[X]) (b : ZMod q) (hb : b ≠ 0)
    {d : ℕ} (ell0 : ZMod q) (v : Params q d) : Multiset (Point G b) :=
  let f := curveF G b
  let H := secH G b ell0 v
  let R := secNorm G b ell0 v
  ∑ a ∈ R.roots.toFinset,
    if ha : f.eval a ≠ 0 then
      ∑ y ∈ (fibreRoots f a).attach,
        ptOrd H (mkPoint hb ha y.property) • ({mkPoint hb ha y.property} : Multiset (Point G b))
    else 0

lemma zeroCycle_count {G : (ZMod q)[X]} {b : ZMod q} (h3 : 3 < q) (hb : b ≠ 0)
    (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4) {d : ℕ}
    (ell0 : ZMod q) (v : Params q d) (P : Point G b) :
    (zeroCycle G b hb ell0 v).count P = ptOrd (secH G b ell0 v) P := by
  unfold zeroCycle
  have hr : (model (curveF G b)).resultant (secH G b ell0 v) ≠ 0 := by
    rw [secH_resultant]; exact secNorm_ne_zero hb hl hu ell0 v
  rw [Multiset.count_sum']
  by_cases haR : P.val.1 ∈ (secNorm G b ell0 v).roots.toFinset
  · rw [Finset.sum_eq_single P.val.1]
    · have ha : (curveF G b).eval P.val.1 ≠ 0 := point_eval_ne_zero hb P
      rw [dite_eq_left ha, Multiset.count_sum']
      let yP : {y // y ∈ fibreRoots (curveF G b) P.val.1} :=
        ⟨P.val.2, point_mem_fibreRoots hb P⟩
      rw [Finset.sum_eq_single yP]
      · have hmk : mkPoint hb ha yP.property = P := Subtype.ext rfl
        rw [hmk, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
      · intro y _ hyne
        have hne : mkPoint hb ha y.property ≠ P := fun heq =>
          hyne (Subtype.ext (congrArg (fun x : Point G b => x.val.2) heq))
        rw [Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right hne.symm, mul_zero]
      · intro hnot; exact absurd (mem_attach _ _) hnot
    · intro a _ hane
      split_ifs with ha
      · rw [Multiset.count_sum']
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : mkPoint hb ha y.property ≠ P := fun heq =>
          hane (congrArg (fun x : Point G b => x.val.1) heq)
        rw [Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right hne.symm, mul_zero]
      · simp
    · intro hnot; exact absurd haR hnot
  · have hzero_lhs : ∑ a ∈ (secNorm G b ell0 v).roots.toFinset,
        Multiset.count P (if ha : (curveF G b).eval a ≠ 0 then
          ∑ y ∈ (fibreRoots (curveF G b) a).attach,
            ptOrd (secH G b ell0 v) (mkPoint hb ha y.property) •
              ({mkPoint hb ha y.property} : Multiset (Point G b)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a haR' => ?_
      have hane : a ≠ P.val.1 := fun heq => haR (heq ▸ haR')
      split_ifs with ha
      · rw [Multiset.count_sum']
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : mkPoint hb ha y.property ≠ P := fun heq =>
          hane (congrArg (fun x : Point G b => x.val.1) heq)
        rw [Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right hne.symm, mul_zero]
      · simp
    rw [hzero_lhs]
    symm
    have hrm : (secNorm G b ell0 v).rootMultiplicity P.val.1 = 0 := by
      rw [← Polynomial.count_roots]
      exact Multiset.count_eq_zero_of_notMem (fun hm => haR (Multiset.mem_toFinset.mpr hm))
    have hsum := ptOrd_sum_fibre h3 hb (secH G b ell0 v) hr (point_eval_ne_zero hb P)
    rw [secH_resultant, hrm] at hsum
    have hle : ptOrd (secH G b ell0 v) P ≤
        ∑ y ∈ (fibreRoots (curveF G b) P.val.1).attach,
          ptOrd (secH G b ell0 v) (mkPoint hb (point_eval_ne_zero hb P) y.property) := by
      let yP : {y // y ∈ fibreRoots (curveF G b) P.val.1} :=
        ⟨P.val.2, point_mem_fibreRoots hb P⟩
      have hmk : mkPoint hb (point_eval_ne_zero hb P) yP.property = P := Subtype.ext rfl
      conv_lhs => rw [← hmk]
      exact Finset.single_le_sum (f := fun y : {y // y ∈ fibreRoots (curveF G b) P.val.1} =>
        ptOrd (secH G b ell0 v) (mkPoint hb (point_eval_ne_zero hb P) y.property))
        (fun _ _ => Nat.zero_le _) (mem_attach _ yP)
    omega

lemma zeroCycle_card {G : (ZMod q)[X]} {b : ZMod q} (h3 : 3 < q) (hb : b ≠ 0)
    (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4) {d : ℕ}
    (ell0 : ZMod q) (v : Params q d) :
    (zeroCycle G b hb ell0 v).card = d + (3 * d + 256) := by
  unfold zeroCycle
  have hRne := secNorm_ne_zero hb hl hu ell0 v
  have hr : (model (curveF G b)).resultant (secH G b ell0 v) ≠ 0 := by
    rw [secH_resultant]; exact hRne
  rw [Multiset.card_sum]
  calc
    ∑ a ∈ (secNorm G b ell0 v).roots.toFinset,
        (if ha : (curveF G b).eval a ≠ 0 then
          ∑ y ∈ (fibreRoots (curveF G b) a).attach,
            ptOrd (secH G b ell0 v) (mkPoint hb ha y.property) •
              ({mkPoint hb ha y.property} : Multiset (Point G b)) else 0).card
        = ∑ a ∈ (secNorm G b ell0 v).roots.toFinset,
            (secNorm G b ell0 v).rootMultiplicity a := by
          refine sum_congr rfl fun a haR => ?_
          have ha := secNorm_root_eval_ne_zero ell0 v haR
          rw [dite_eq_left ha, Multiset.card_sum]
          have hsum := ptOrd_sum_fibre h3 hb (secH G b ell0 v) hr ha
          rw [secH_resultant] at hsum
          simpa using hsum
    _ = ∑ a ∈ (secNorm G b ell0 v).roots.toFinset,
          (secNorm G b ell0 v).roots.count a := by
          refine sum_congr rfl fun a _ => (Polynomial.count_roots _).symm
    _ = (secNorm G b ell0 v).roots.card := Multiset.toFinset_sum_count_eq _
    _ = (secNorm G b ell0 v).natDegree := (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    _ = d + (3 * d + 256) := secNorm_natDegree hb hl hu ell0 v

theorem zeroCycle_mem_divisors {G : (ZMod q)[X]} {b : ZMod q} (h3 : 3 < q) (hb : b ≠ 0)
    (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4) {d : ℕ}
    (ell0 : ZMod q) (v : Params q d) :
    zeroCycle G b hb ell0 v ∈ (orbitModel G b).divisors (d + (3 * d + 256)) := by
  rw [(orbitModel G b).memD]
  refine ⟨zeroCycle_card h3 hb hl hu ell0 v, fun x y hy => ?_⟩
  have hy' : y ∈ periodicOrbit step x :=
    (cyc_mem step x (periodic x) y).mp hy
  obtain ⟨k, rfl⟩ := (mem_periodicOrbit_iff (periodic x)).mp hy'
  rw [zeroCycle_count h3 hb hl hu ell0 v x, zeroCycle_count h3 hb hl hu ell0 v (step^[k] x)]
  clear hy hy'
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ptOrd_secH_step h3 hb ell0 v, ih]

end CycleConstruction

end SunLow
