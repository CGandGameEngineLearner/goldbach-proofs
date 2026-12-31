import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjSquare

noncomputable section
namespace HC10.Adj
open MeasureTheory Filter Topology Finset
open scoped Classical
variable {A : Type} [MeasurableSpace A] {m : ℕ} (μ : Fin m → Measure A)
  [∀ j, IsProbabilityMeasure (μ j)] {F G : Vec m A → ℝ} {e : A}
  (u : Fin m → ℝ) (D : ℝ)


variable {H : Vec m A → ℝ}
lemma cross_bound {L : ℝ} (hL : 0 ≤ L) (he : MeasurableSet ({e} : Set A))
    (hf : Bd F) (hg : Bd G) (hh : Bd H) (bf : ∀ x, |F x| ≤ 1)
    (bg : ∀ x, |G x| ≤ 1) {M t : ℝ} (hp : 0 < D) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ M)
    (ho : ∑ j, occ μ e j ≤ D) (ht : 0 ≤ t) (hm : M ≤ L) (ht' : t ≤ L) :
    (∫ x, (W u D (dn μ e F) x - t * G x)^2 ∂Measure.pi μ) ≤
     (2*L*(∫ x, |W u D (up μ e F) x - t*G x| ∂Measure.pi μ) +
       2*L*(∫ x, |W u D (up μ e G) x - t*H x| ∂Measure.pi μ) +
       2*t^2*(∫ x, G x^2 - F x*H x ∂Measure.pi μ)) + M^2/D := by
  let U := W u D (up μ e F)
  let V := W u D (up μ e G)
  let Z := W u D (dn μ e F)
  have bu : Bd U := W_bd u D (up_bd μ he hf)
  have bv : Bd V := W_bd u D (up_bd μ he hg)
  have bz : Bd Z := W_bd u D (dn_bd μ he hf)
  have hU (x) : |U x| ≤ L := by
    unfold U W
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ j, (L/D) * occ μ e j := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_of_nonneg (div_nonneg (hu j).1 hp.le)]
        exact mul_le_mul (div_le_div_of_nonneg_right ((hu j).2.trans hm) hp.le)
          (up_le μ he bf j x) (abs_nonneg _) (div_nonneg hL hp.le)
      _ ≤ L := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left ho (div_nonneg hL hp.le)).trans_eq
          (div_mul_cancel₀ L hp.ne')
  have B (x) : U x ^ 2 - 2*t*(V x * F x) + t^2*G x^2 ≤
      2*L*|U x - t*G x| + 2*L*|V x - t*H x| + 2*t^2*(G x^2 - F x*H x) := by
    have hp1 : |U x+t*G x| ≤ 2*L := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg ht]
      linarith only [hU x,(mul_le_of_le_one_right ht (bg x)).trans ht']
    have hp2 := mul_le_mul_of_nonneg_right hp1 (abs_nonneg (U x-t*G x))
    rw [← abs_mul] at hp2
    have hp3 : |2*t*F x| ≤ 2*L := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
      exact (mul_le_of_le_one_right (by positivity) (bf x)).trans
        (mul_le_mul_of_nonneg_left ht' (by norm_num))
    have hp4 := mul_le_mul_of_nonneg_right hp3 (abs_nonneg (V x-t*H x))
    rw [← abs_mul] at hp4
    linarith only [(le_abs_self _).trans hp2,(neg_le_abs _).trans hp4]
  have B₁ := bu.square.sub ((bv.mul hf).cm (2*t))
  have B₂ := ((bu.sub (hg.cm t)).ab.cm (2*L)).add ((bv.sub (hh.cm t)).ab.cm (2*L))
  have h := integral_mono ((B₁.add (hg.square.cm (t^2))).it (Measure.pi μ))
    ((B₂.add ((hg.square.sub (hf.mul hh)).cm (2*t^2))).it _) B
  rw [integral_add (B₁.it _) ((hg.square.cm _).it _),
    integral_sub (bu.square.it _) (((bv.mul hf).cm _).it _),
    integral_add (B₂.it _) (((hg.square.sub (hf.mul hh)).cm _).it _),
    integral_add (((bu.sub (hg.cm t)).ab.cm _).it _) (((bv.sub (hh.cm t)).ab.cm _).it _)] at h
  simp only [integral_const_mul] at h
  have heq (x) : (Z x-t*G x)^2 = Z x^2 - 2*t*(Z x*G x)+t^2*G x^2 := by ring
  change (∫ x, (Z x-t*G x)^2 ∂Measure.pi μ) ≤ _
  simp_rw [heq]
  rw [integral_add ((bz.square.sub ((bz.mul hg).cm (2*t))).it _) ((hg.square.cm _).it _),
    integral_sub (bz.square.it _) (((bz.mul hg).cm _).it _),
    integral_const_mul,integral_const_mul]
  have h₁ : (∫ x, Z x ^2 ∂Measure.pi μ) ≤ (∫ x, U x ^2 ∂Measure.pi μ) + M^2/D := diag μ u D he hf bf hp hu ho
  rw [show (∫ x, Z x*G x ∂Measure.pi μ) = ∫ x, V x*F x ∂Measure.pi μ from wdual μ u D he hf hg]
  exact le_trans (by linarith only [h₁] :
    _ ≤ ((∫ x, U x^2 ∂Measure.pi μ)-2*t*(∫ x, V x*F x ∂Measure.pi μ)+t^2*(∫ x, G x^2 ∂Measure.pi μ)) + M^2/D)
    (add_le_add h le_rfl)

lemma mean_square {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : Bd f) :
    (∫ x, |f x| ∂ν)^2 ≤ ∫ x, (f x)^2 ∂ν := by
  let a := ∫ x, |f x| ∂ν
  have h := integral_mono ((hf.ab.cm (2*a)).it ν) ((hf.square.add (Bd.const (a^2))).it ν)
    (fun x => by nlinarith only [sq_nonneg (|f x|-a),sq_abs (f x)])
  rw [integral_add (hf.square.it _) (integrable_const _), integral_const_mul,integral_const,
    probReal_univ,one_smul] at h
  unfold a at h
  linarith only [h]
end HC10.Adj
end
