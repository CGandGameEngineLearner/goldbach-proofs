import Mathlib
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.WattPackets
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.LargeSieve.AdditiveLargeSieve
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part014

/- Complete the congruence sums and control long sums by the additive large sieve. -/
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000

noncomputable section

-- Residues
section
open Finset
noncomputable section
namespace WattLocal

def SliceSupport (g : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, x < 1 / 2 ∨ 5 / 2 < x → g x = 0

theorem slice_range {D : ℝ} (hD : 0 < D) {g : ℝ → ℂ}
    (hg : SliceSupport g) {x : ℝ} (hx : g (x / D) ≠ 0) :
    0 < x ∧ x ≤ 3 * D := by
  have hh : ¬ (x / D < 1 / 2 ∨ 5 / 2 < x / D) := fun h => hx (hg _ h)
  push Not at hh
  have h1 := (le_div_iff₀ hD).mp hh.1
  have h2 := (div_le_iff₀ hD).mp hh.2
  constructor <;> linarith

/-- The support allows completion all the way to the two-sided lattice. -/
theorem residue_lattice {q t : ℕ} (ht : t < q) {D : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ} (hg : SliceSupport g) :
    (∑' j : ℤ, g (((t : ℝ) + q * (j : ℝ)) / D)) =
      ∑ d ∈ (Icc 1 ⌊3 * D⌋₊).filter (fun d : ℕ => d % q = t), g ((d : ℝ) / D) := by
  classical
  let S := (Icc 1 ⌊3 * D⌋₊).filter (fun d : ℕ => d % q = t)
  let J : ℕ → ℤ := fun d => ((d / q : ℕ) : ℤ)
  have hq : 0 < q := (Nat.zero_le t).trans_lt ht
  have hback (d : ℕ) (hd : d ∈ S) : t + q * (d / q) = d := by
    have he : d % q = t := (mem_filter.mp hd).2
    rw [← he, Nat.mod_add_div]
  have hi : Set.InjOn J (S : Set ℕ) := by
    intro a ha b hb hab
    have hab' : a / q = b / q := Int.ofNat_inj.mp hab
    exact (hback a ha).symm.trans (by rw [hab', hback b hb])
  have hz : ∀ j : ℤ, j ∉ S.image J → g (((t : ℝ) + q * (j : ℝ)) / D) = 0 := by
    intro j hj
    by_contra h
    obtain ⟨hlo,hhi⟩ := slice_range hD hg h
    have hj0 : 0 ≤ j := by
      by_contra! hn
      have h1 : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have h2 : (t : ℝ) < q := by exact_mod_cast ht
      nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) q)]
    apply hj
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    push_cast at hlo hhi
    let d := t + q * a
    have hd : (d : ℝ) = t + q * (a : ℝ) := by unfold d; push_cast; rfl
    have hp : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by rw [hd]; exact hlo)
    have hb : d ≤ ⌊3 * D⌋₊ := Nat.le_floor (hd.trans_le hhi)
    refine mem_image.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hb⟩, ?_⟩, ?_⟩
    · exact (Nat.add_mul_mod_self_left t q a).trans (Nat.mod_eq_of_lt ht)
    · unfold J d
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ht, Nat.zero_add]
  rw [tsum_eq_sum hz, sum_image hi]
  refine sum_congr rfl fun d hd => ?_
  have eq : (t : ℝ) + q * (J d : ℝ) = d := by
    unfold J
    exact_mod_cast hback d hd
  rw [eq]

theorem fiber_lattice {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ} (hg : SliceSupport g) (w : ℕ → ℂ) :
    (∑ d ∈ Icc 1 ⌊3 * D⌋₊, g ((d : ℝ) / D) * w (d % q)) =
    ∑ t ∈ range q, (∑' j : ℤ, g (((t : ℝ) + q * (j : ℝ)) / D)) * w t := by
  rw [← sum_fiberwise_of_maps_to (t := range q) (g := fun d : ℕ => d % q)
    (fun d _ => mem_range.mpr (Nat.mod_lt d hq))]
  refine sum_congr rfl fun t ht => ?_
  rw [residue_lattice (mem_range.mp ht) hD hg, sum_mul]
  exact sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2]

end WattLocal
end
end

-- Poisson
section
open Finset Filter Asymptotics
open scoped SchwartzMap FourierTransform ContDiff
noncomputable section
namespace WattLocal

def profile (g : ℝ → ℂ) (q : ℕ) (D x : ℝ) := g (q * x / D)

def fourierWeight (g : ℝ → ℂ) (q : ℕ) (D : ℝ) (m : ℤ) : ℂ :=
  𝓕 (profile g q D) (m : ℝ)

def additive (q t : ℕ) (m : ℤ) : ℂ :=
  fourier m (((t : ℝ) / q : ℝ) : UnitAddCircle)

theorem additive_norm (q t : ℕ) (m : ℤ) : ‖additive q t m‖ = 1 :=
  Circle.norm_coe _

theorem profile_compact {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ} (hg : SliceSupport g) : HasCompactSupport (profile g q D) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := 3 * D / q)) ?_
  intro x hx
  have hqr : (0 : ℝ) < q := by positivity
  have hr := slice_range hD hg (x := q * x) hx
  exact ⟨(pos_of_mul_pos_right hr.1 hqr.le).le, (le_div_iff₀ hqr).mpr (by rw [mul_comm]; exact hr.2)⟩

theorem profile_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (q : ℕ) (D : ℝ) :
    ContDiff ℝ ∞ (profile g q D) := by
  exact hg.comp (f := fun x : ℝ => (q : ℝ) * x / D) (by fun_prop)

theorem coeffs_summable {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ} (hg : SliceSupport g) (hs : ContDiff ℝ ∞ g) :
    Summable (fourierWeight g q D) := by
  let F := (profile_compact hq hD hg).toSchwartzMap (profile_smooth hs q D)
  have hh : Summable fun n : ℤ => 𝓕 F (n : ℝ) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 F).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  exact hh

theorem poisson_lattice {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ} (hg : SliceSupport g) (hs : ContDiff ℝ ∞ g) (t : ℕ) :
    (∑' j : ℤ, g (((t : ℝ) + q * (j : ℝ)) / D)) =
      ∑' m : ℤ, fourierWeight g q D m * additive q t m := by
  let F := (profile_compact hq hD hg).toSchwartzMap (profile_smooth hs q D)
  have hqr : (q : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑' j : ℤ, F ((t : ℝ) / q + j) := by
      refine tsum_congr fun j => ?_
      change _ = g ((q : ℝ) * (t / (q : ℝ) + j) / D)
      rw [mul_add, mul_div_cancel₀ _ hqr]
    _ = _ := F.tsum_eq_tsum_fourier _

/-- Completion modulo q with an arbitrary weight on residue classes. -/
theorem poisson_complete {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ} (hg : SliceSupport g) (hs : ContDiff ℝ ∞ g) (w : ℕ → ℂ) :
    (∑ d ∈ Icc 1 ⌊3 * D⌋₊, g ((d : ℝ) / D) * w (d % q)) =
    ∑' m : ℤ, fourierWeight g q D m * ∑ t ∈ range q, additive q t m * w t := by
  have hs1 := coeffs_summable hq hD hg hs
  have hf (t : ℕ) : Summable (fun m : ℤ => fourierWeight g q D m * additive q t m) :=
    Summable.of_norm_bounded hs1.norm (fun m => by rw [norm_mul, additive_norm, mul_one])
  rw [fiber_lattice hq hD hg]
  calc
    _ = ∑ t ∈ range q, ∑' m : ℤ, fourierWeight g q D m * additive q t m * w t := by
      refine sum_congr rfl fun t _ => ?_
      rw [poisson_lattice hq hD hg hs, (hf t).tsum_mul_right]
    _ = ∑' m : ℤ, ∑ t ∈ range q, fourierWeight g q D m * additive q t m * w t :=
      (Summable.tsum_finsetSum (s := range q) (fun t _ => (hf t).mul_right (w t))).symm
    _ = _ := by simp only [mul_sum, mul_assoc]

end WattLocal
end
end

-- Completion
section
open Finset
open scoped ContDiff
noncomputable section
namespace WattLocal

def phase (q : ℕ) (A : ℤ) (v : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (((A * ((ZMod.val ((v : ZMod q)⁻¹) : ℕ) : ℤ) : ℤ) : ℂ) / (q : ℂ)))

def inverseWeight (q r : ℕ) (A : ℤ) (t : ℕ) : ℂ :=
  if Nat.Coprime (r*t) q then phase q A (r*t) else 0

def completeSum (q r : ℕ) (A m : ℤ) : ℂ :=
  ∑ t ∈ range q, additive q t m * inverseWeight q r A t

theorem inverseWeight_mod (q r : ℕ) (A : ℤ) (d : ℕ) :
    inverseWeight q r A (d % q) = inverseWeight q r A d := by
  have h : Nat.Coprime (d % q) q ↔ Nat.Coprime d q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec, Nat.gcd_comm]
  simp only [inverseWeight, Nat.coprime_mul_iff_left, h, phase, Nat.cast_mul, ZMod.natCast_mod]

theorem complete_d {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ} (hg : SliceSupport g) (hs : ContDiff ℝ ∞ g) (r : ℕ) (A : ℤ) :
    (∑ d ∈ (Icc 1 ⌊3 * D⌋₊).filter (fun d : ℕ => Nat.Coprime (r * d) q),
      g ((d : ℝ) / D) * phase q A (r*d)) =
    ∑' m : ℤ, fourierWeight g q D m * completeSum q r A m := by
  rw [sum_filter]
  refine Eq.trans ?_ (poisson_complete hq hD hg hs (inverseWeight q r A))
  simp only [inverseWeight_mod]
  simp only [inverseWeight, mul_ite, mul_zero]

theorem slice_support_of_supported {Φ : Box} (hp : Supported Φ)
    (r s : ℕ) (x z : ℝ) : SliceSupport (fun y => Φ r s x y z) := by
  intro y hy
  apply hp
  tauto

theorem slice_smooth_of_bounds {B : ℕ → ℝ} {Φ : Box} (hb : SmoothBounds B Φ)
    (r s : ℕ) (x z : ℝ) : ContDiff ℝ ∞ (fun y => Φ r s x y z) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  simpa only [iteratedDeriv_zero] using hb.2.1 r s j 0 x z

def completedForm (R S N C D : ℝ) (sgn : ℤ) (w : ℕ → ℕ → ℂ)
    (a : ℕ → ℂ) (Φ : Box) : ℂ :=
  ∑ r ∈ Icc ⌊R⌋₊ ⌊2 * R⌋₊,
    ∑ s ∈ (Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
      w r s * ∑ n ∈ Icc 1 ⌊3 * N⌋₊,
        a n * ∑ c ∈ Icc 1 ⌊3 * C⌋₊,
          ∑' m : ℤ, fourierWeight (fun y => Φ r s (n/N) y (c/C)) (s*c) D m *
            completeSum (s*c) r (sgn*n) m

theorem form_eq_completedForm {R S N C D : ℝ} (hS : 1 ≤ S) (hD : 0 < D)
    (sgn : ℤ) (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ) {B : ℕ → ℝ} {Φ : Box}
    (hp : Supported Φ) (hb : SmoothBounds B Φ) :
    form R S N C D sgn w a Φ = completedForm R S N C D sgn w a Φ := by
  unfold form completedForm
  refine sum_congr rfl fun r _ => sum_congr rfl fun s hs => congrArg (w r s * ·) ?_
  refine sum_congr rfl fun n _ => congrArg (a n * ·) (sum_congr rfl fun c hc => ?_)
  have hs0 : 0 < s := ((Nat.one_le_floor_iff S).mpr hS).trans
    (mem_Icc.mp (mem_filter.mp hs).1).1
  have hc0 : 0 < c := (mem_Icc.mp hc).1
  exact complete_d (Nat.mul_pos hs0 hc0) hD (slice_support_of_supported hp r s (n/N) (c/C))
    (slice_smooth_of_bounds hb r s (n/N) (c/C)) r (sgn*n)

end WattLocal
end
end

-- KloostermanCompletion
section
open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace WattLocal

theorem phase_std (q : ℕ) [NeZero q] (A : ℤ) (x : ℕ) :
    phase q A x = ZMod.stdAddChar ((A : ZMod q) * (x : ZMod q)⁻¹) := by
  rw [← WideZero.cuspPhase_rep_eq_stdAddChar, phase, WideZero.cuspPhase]
  congr 1
  push_cast
  ring

theorem additive_std (q : ℕ) [NeZero q] (m : ℤ) (u : ZMod q) :
    additive q u.val m = ZMod.stdAddChar ((m : ZMod q) * u) := by
  rw [← WideZero.cuspPhase_rep_eq_stdAddChar, additive, fourier_coe_apply,
    WideZero.cuspPhase, Complex.ofReal_one, div_one]

theorem completeSum_zero_of_not_coprime {q r : ℕ} (hr : ¬ r.Coprime q) (A m : ℤ) :
    completeSum q r A m = 0 := by
  simp [completeSum, inverseWeight, Nat.coprime_mul_iff_left, hr]

theorem completeSum_kloosterman {q r : ℕ} [NeZero q] (hr : r.Coprime q) (A m : ℤ) :
    completeSum q r A m =
      kloostermanSum q (m : ZMod q) ((A : ZMod q) * (r : ZMod q)⁻¹) := by
  unfold completeSum kloostermanSum
  simp only [inverseWeight, Nat.coprime_mul_iff_left, mul_ite, mul_zero,
    ← sum_filter]
  symm
  refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      hr, (ZMod.isUnit_iff_coprime (u : ZMod q).val q).mp (by simp)⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a : ZMod q)) huv
  · intro x hx
    obtain ⟨hx, _, hcop⟩ := mem_filter.mp hx
    refine ⟨ZMod.unitOfCoprime x hcop, mem_univ _, ?_⟩
    simpa using ZMod.val_natCast_of_lt (mem_range.mp hx)
  · intro u _
    rw [AddChar.map_add_eq_mul, additive_std, phase_std, Nat.cast_mul, ZMod.natCast_zmod_val,
      ← ZMod.coe_unitOfCoprime r hr, ← Units.val_mul, ZMod.inv_coe_unit, ZMod.inv_coe_unit,
      mul_inv_rev, Units.val_mul]
    congr 2
    ring

theorem completeSum_zero_majorant {q : ℕ} [NeZero q] {A : ℤ} (hA : A ≠ 0) (r : ℕ) :
    ‖completeSum q r A 0‖ ≤
      ∑ l ∈ A.natAbs.divisors, if l ∣ q then (l : ℝ) else 0 := by
  by_cases hr : r.Coprime q
  · rw [completeSum_kloosterman hr, Int.cast_zero, ← ZMod.coe_unitOfCoprime r hr,
      ZMod.inv_coe_unit]
    exact WideZero.hbWide_zero_majorant hA _
  rw [completeSum_zero_of_not_coprime hr, norm_zero]
  exact sum_nonneg fun i _ => by split <;> positivity

end WattLocal
end
end

-- ZeroWeight
section
open MeasureTheory
open scoped FourierTransform
noncomputable section
namespace WattLocal

theorem slice_panel {B : ℕ → ℝ} {Φ : Box} (hb : SmoothBounds B Φ)
    (r s : ℕ) (x y z : ℝ) : ‖Φ r s x y z‖ ≤ B 0 := by
  simpa only [iteratedDeriv_zero, Nat.zero_add] using (hb.2.2.2 r s 0 0 0).2 x y z

theorem fourierWeight_zero_le {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ} (hg : SliceSupport g) {b : ℝ} (h : ∀ y, ‖g y‖ ≤ b) :
    ‖fourierWeight g q D 0‖ ≤ b * (3 * D / q) := by
  have hqr : 0 < (q : ℝ) := by positivity
  let J := Set.Icc (0 : ℝ) (3 * D / q)
  have hj : ∀ x, x ∉ J → profile g q D x = 0 := by
    intro x hx
    by_contra hh
    have hr := slice_range hD hg (x := q * x) hh
    exact hx ⟨(pos_of_mul_pos_right hr.1 hqr.le).le,
      (le_div_iff₀ hqr).mpr (by rw [mul_comm]; exact hr.2)⟩
  have hj' : volume J < ⊤ := isCompact_Icc.measure_lt_top
  have hh : fourierWeight g q D 0 = ∫ x in J, profile g q D x := by
    rw [fourierWeight, Real.fourier_real_eq_integral_exp_smul,
      setIntegral_eq_integral_of_forall_compl_eq_zero hj]
    simp
  rw [hh]
  have ha := norm_setIntegral_le_of_norm_le_const (f := profile g q D) (C := b)
    hj' (fun x _ => h _)
  rwa [show J = Set.Icc 0 (3 * D / q) from rfl,
    Real.volume_real_Icc_of_le (by positivity), sub_zero] at ha

theorem fourierWeight_slice_zero_le {s c : ℕ} (hs : 0 < s) (hc : 0 < c)
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) {B : ℕ → ℝ} (hB : 0 < B 0) {Φ : Box}
    (hp : Supported Φ) (hb : SmoothBounds B Φ) (r : ℕ) (x : ℝ) :
    ‖fourierWeight (fun y => Φ r s x y (c / C)) (s*c) D 0‖ ≤
      6 * B 0 * D / (s * C) := by
  have hs0 : (0 : ℝ) < s := by positivity
  have hc0 : (0 : ℝ) < c := by positivity
  by_cases hz : (c : ℝ) / C < 1 / 2
  · have ht : (fun y => Φ r s x y (c / C)) = 0 := by
      ext y
      apply hp
      tauto
    rw [ht]
    simp [fourierWeight, profile, Real.fourier_real_eq_integral_exp_smul]
    positivity
  have hz' : C ≤ 2 * (c : ℝ) := by
    have := (le_div_iff₀ hC).mp (le_of_not_gt hz)
    linarith
  refine (fourierWeight_zero_le (Nat.mul_pos hs hc) hD
    (slice_support_of_supported hp r s x (c / C))
    (fun y => slice_panel hb r s x y (c / C))).trans ?_
  rw [Nat.cast_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ B 0 * (3 * D) * (s * (2 * (c : ℝ))) := by gcongr
    _ = _ := by ring

end WattLocal
end
end

-- ZeroMode
section
open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace WattLocal

def zeroTerm (N C D : ℝ) (sgn : ℤ) (Φ : Box) (r s n : ℕ) : ℂ :=
  ∑ c ∈ Icc 1 ⌊3 * C⌋₊, fourierWeight
      (fun y => Φ r s (n/N) y (c/C)) (s*c) D 0 *
        completeSum (s*c) r (sgn*n) 0

theorem majorant_sum (s X n : ℕ) (hn : 0 < n) :
    (∑ c ∈ Icc 1 X, ∑ l ∈ n.divisors, if l ∣ s * c then (l : ℝ) else 0) ≤
      (X : ℝ) * n.divisors.card * n.gcd s := by
  have h := WideZero.abl_sum_common_divisors_le s X n hn
  have he : Ioc (0 : ℕ) X = Icc 1 X := by ext; simp [Nat.succ_le_iff]
  rw [he] at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at h'
  exact h'

theorem zeroTerm_bound {D C : ℝ} (hD : 0 < D) (hC : 0 < C) (N : ℝ)
    {B : ℕ → ℝ} (hB : 0 < B 0) {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    (r : ℕ) {s n : ℕ} (hs : 0 < s) (hn : 0 < n) {sgn : ℤ} (hsg : sgn = 1 ∨ sgn = -1) :
    ‖zeroTerm N C D sgn Φ r s n‖ ≤
      18 * B 0 * D * n.divisors.card * ((n.gcd s : ℝ) / s) := by
  have hA : (sgn * (n : ℤ)).natAbs = n := by rcases hsg with rfl | rfl <;> simp
  have hA0 : sgn * (n : ℤ) ≠ 0 := by
    intro hz
    rw [hz, Int.natAbs_zero] at hA
    exact hn.ne hA
  have hs' : 0 < (s : ℝ) := by positivity
  let b := 6 * B 0 * D / (s * C)
  have hb0 : 0 ≤ b := by unfold b; positivity
  unfold zeroTerm
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ c ∈ Icc 1 ⌊3 * C⌋₊, b *
        ∑ l ∈ n.divisors, if l ∣ s * c then (l : ℝ) else 0 := by
      refine sum_le_sum fun c hc => ?_
      have hc' : 0 < c := (mem_Icc.mp hc).1
      haveI : NeZero (s*c) := ⟨(Nat.mul_pos hs hc').ne'⟩
      rw [norm_mul]
      have hz := completeSum_zero_majorant (q := s*c) hA0 r
      rw [hA] at hz
      exact mul_le_mul (fourierWeight_slice_zero_le hs hc' hD hC hB hp hb r (n/N))
        hz (norm_nonneg _) hb0
    _ ≤ b * ((3 * C) * n.divisors.card * n.gcd s) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((majorant_sum s _ n hn).trans ?_) hb0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.floor_le (by positivity)) (by positivity)) (by positivity)
    _ = _ := by unfold b; field_simp; ring

end WattLocal
end
end

-- Divisor
section
/- Adapted from Goldbach Proofs, Apache-2.0.
   Source at be1ca7a30eb750c247b1e99a191f127329262970
   lean/Conjectures/Goldbach/DeshouillersIwaniec1982IncompleteKloostermanCompletion.lean
   Only the product and divisor estimates are extracted into a new namespace. -/
namespace WattLocal
open Finset BigOperators

private theorem farey_prod_rpow_eq {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (r : ℝ) :
    (∏ x ∈ S, f x) ^ r = ∏ x ∈ S, (f x) ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

theorem farey_divisors_card_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ M * (n : ℝ) ^ δ := by
  have h2δ : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  set c : ℝ := (2 : ℝ) ^ δ - 1
  have hc_pos : 0 < c := by linarith
  set B : ℝ := max 1 (1 / c)
  have hB1 : 1 ≤ B := le_max_left _ _
  set P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  refine ⟨B ^ P₀, one_le_pow₀ hB1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard_prod : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
      Nat.card_divisors hn0
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hn_prod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have h1 : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        rw [← Nat.support_factorization]; exact (Nat.prod_factorization_pow_eq_self hn0).symm
      conv_lhs => rw [h1]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
    rw [hfac, farey_prod_rpow_eq _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
  have hratio : (n.divisors.card : ℝ) / (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    rw [hcard_prod, hn_prod, Finset.prod_div_distrib]
  have hfactor_le : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p) ≤
        if p < P₀ then B else 1 := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    set e := n.factorization p
    have hpow_pos : (0 : ℝ) < ((p : ℝ) ^ δ) ^ e := by positivity
    split_ifs with hlt
    · have hbase : 1 + c ≤ (p : ℝ) ^ δ := by
        have : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
        linarith
      have hbern : 1 + (e : ℝ) * c ≤ ((p : ℝ) ^ δ) ^ e := by
        have h1 : 1 + (e : ℝ) * c ≤ (1 + c) ^ e := one_add_mul_le_pow (by linarith) e
        exact h1.trans (pow_le_pow_left₀ (by linarith) hbase e)
      rw [div_le_iff₀ hpow_pos]
      have hB_ge_inv : 1 / c ≤ B := le_max_right _ _
      have hBc : 1 ≤ B * c := by
        have := mul_le_mul_of_nonneg_right hB_ge_inv hc_pos.le
        rwa [one_div_mul_cancel hc_pos.ne'] at this
      calc
        (e : ℝ) + 1 ≤ B * 1 + (e : ℝ) * (B * c) := by nlinarith
        _ = B * (1 + (e : ℝ) * c) := by ring
        _ ≤ B * ((p : ℝ) ^ δ) ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)
    · have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have : Nat.ceil ((2 : ℝ) ^ (1 / δ)) ≤ p := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have hbase2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
      rw [div_le_one hpow_pos]
      have he2 : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) e
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
        linarith
      exact he2.trans (pow_le_pow_left₀ (by norm_num) hbase2 e)
  have hprod_le : (n.divisors.card : ℝ) / (n : ℝ) ^ δ ≤ B ^ P₀ := by
    rw [hratio]
    calc
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ δ) ^ (n.factorization p)
          ≤ ∏ p ∈ n.primeFactors, (if p < P₀ then B else 1) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hfactor_le
      _ = ∏ p ∈ n.primeFactors.filter (fun p => p < P₀), B := by
            rw [← Finset.prod_filter]
      _ = B ^ (n.primeFactors.filter (fun p => p < P₀)).card := by
            rw [Finset.prod_const]
      _ ≤ B ^ P₀ := by
            refine pow_le_pow_right₀ hB1 ?_
            have hsub : n.primeFactors.filter (fun p => p < P₀) ⊆ Finset.range P₀ := fun p hp =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀)
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) δ)] at hprod_le

end WattLocal
end

-- Comparison
section
noncomputable section
namespace WattLocal

theorem scale_ge {R S N C D : ℝ}
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hN : 1 ≤ N) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    N ≤ scale R S N C D := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hRS : 1 ≤ R * S := one_le_mul_of_one_le_of_one_le hR hS
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  calc
    N ≤ R * S * N := le_mul_of_one_le_left hN0 hRS
    _ ≤ R * S * N * C := le_mul_of_one_le_right (by positivity) hC
    _ ≤ R * S * N * C * D := le_mul_of_one_le_right (by positivity) hD

theorem twist_ge_one {R S N C : ℝ}
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hN : 1 ≤ N) (hC : 1 ≤ C) :
    1 ≤ twist R S N C := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hs : 0 < S := zero_lt_one.trans_le hS
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hc : 0 < C := zero_lt_one.trans_le hC
  unfold twist
  apply Real.one_le_rpow _ (by norm_num)
  exact le_add_of_nonneg_right (by positivity)

theorem cost_mono {R S N C D : ℝ}
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hN : 1 ≤ N) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    cost R S N C D ((1 + C ^ 2 / (R ^ 2 * S)) ^ (0 : ℝ)) ≤
      cost R S N C D (twist R S N C) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hs : 0 < S := zero_lt_one.trans_le hS
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hd : 0 < D := zero_lt_one.trans_le hD
  unfold cost
  rw [Real.rpow_zero]
  have htw := twist_ge_one hR hS hN hC
  gcongr

theorem absorb {δ N P K L W E T T' x : ℝ}
    (hδ : 0 < δ) (hN : 0 < N) (hNP : N ≤ P) (hK : 0 < K) (hL : 0 < L)
    (hW : 0 ≤ W) (_hE : 0 ≤ E) (hT : 0 ≤ T) (hTT : T ≤ T')
    (he : E ≤ L * N ^ δ * Real.sqrt N)
    (h : x ≤ K * P ^ δ * W * E * T) :
    x ≤ K * L * P ^ (δ + δ) * W * Real.sqrt N * T' := by
  have hP := hN.trans_le hNP
  have hT' := hT.trans hTT
  have he' : E ≤ L * P ^ δ * Real.sqrt N := by
    refine he.trans ?_
    gcongr
  calc
    x ≤ K * P ^ δ * W * E * T := h
    _ ≤ K * P ^ δ * W * (L * P ^ δ * Real.sqrt N) * T' := by gcongr
    _ = K * L * P ^ (δ + δ) * W * Real.sqrt N * T' := by
      rw [Real.rpow_add hP]
      ring

end WattLocal
end
end

-- Bilinear
section
open Finset
noncomputable section
namespace WattLocal

variable {ι κ : Type*}

theorem linear_norm_le (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ≤
      Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖x i‖) (fun i => ‖y i‖)

theorem matrix_norm_le (s : Finset ι) (t : Finset κ) (x : ι → ℂ)
    (y : κ → ℂ) (A : ι → κ → ℂ) :
    ‖∑ i ∈ s, x i * ∑ j ∈ t, y j * A i j‖ ≤
      Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ j ∈ t, ‖y j‖ ^ 2) *
      Real.sqrt (∑ i ∈ s, ∑ j ∈ t, ‖A i j‖ ^ 2) := by
  refine (linear_norm_le s x (fun i => ∑ j ∈ t, y j * A i j)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (by positivity), mul_sum]
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (linear_norm_le t y (A i)) 2
  rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h

def rBox (R : ℝ) := Icc ⌊R⌋₊ ⌊2 * R⌋₊
def sBox (S : ℝ) (r : ℕ) := (Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s)
def nBox (N : ℝ) := Icc 1 ⌊3 * N⌋₊

def block (R S N : ℝ) (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℂ) :=
  ∑ r ∈ rBox R, ∑ s ∈ sBox S r, w r s * ∑ n ∈ nBox N, a n * A r s n

def massSq (R S N : ℝ) (A : ℕ → ℕ → ℕ → ℂ) :=
  ∑ r ∈ rBox R, ∑ s ∈ sBox S r, ∑ n ∈ nBox N, ‖A r s n‖ ^ 2

theorem block_norm_le (R S N : ℝ) (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (A : ℕ → ℕ → ℕ → ℂ) :
    ‖block R S N w a A‖ ≤ weights R S w * energy N a * Real.sqrt (massSq R S N A) := by
  have h := matrix_norm_le ((rBox R).sigma (sBox S)) (nBox N)
    (fun p => w p.1 p.2) a (fun p => A p.1 p.2)
  simp only [sum_sigma] at h
  exact h

theorem sBox_pos {S : ℝ} (hS : 1 ≤ S) {r s : ℕ} (hs : s ∈ sBox S r) : 0 < s :=
  ((Nat.one_le_floor_iff S).mpr hS).trans (mem_Icc.mp (mem_filter.mp hs).1).1

theorem rBox_card_le {R : ℝ} (hR : 1 ≤ R) : ((rBox R).card : ℝ) ≤ 2 * R := by
  have h : (rBox R).card ≤ ⌊2 * R⌋₊ := by
    rw [rBox, Nat.card_Icc]
    have := (Nat.one_le_floor_iff R).mpr hR
    omega
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith))

theorem nBox_card_le {N : ℝ} (hN : 1 ≤ N) : ((nBox N).card : ℝ) ≤ 3 * N := by
  rw [nBox, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (by linarith)

end WattLocal
end
end

-- GcdSquare
section
open Finset
noncomputable section
namespace WattLocal

def squareTail : ℝ := 1 + ∑' m : ℕ, 1 / (m : ℝ) ^ 2

theorem squareTail_pos : 0 < squareTail :=
  add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun _ => by positivity)

theorem gcd_sq_sum_le (T : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ s ∈ T, ((n.gcd s : ℝ) / (s : ℝ)) ^ 2) ≤
      (n.divisors.card : ℝ) * squareTail := by
  let f := fun s : ℕ => (n.gcd s, s / n.gcd s)
  let W := T.image (fun s => s / n.gcd s)
  have he (s : ℕ) : (f s).2 * (f s).1 = s := Nat.div_mul_cancel (Nat.gcd_dvd_right n s)
  have hi : Function.Injective f :=
    Function.LeftInverse.injective (g := fun p : ℕ × ℕ => p.2 * p.1) he
  have hsub : T.image f ⊆ n.divisors ×ˢ W := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n s, hn.ne'⟩,
      mem_image.mpr ⟨s, hs, rfl⟩⟩
  have hW : (∑ m ∈ W, 1 / (m : ℝ) ^ 2) ≤ squareTail := by
    refine (Summable.sum_le_tsum W (fun m _ => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  calc
    _ = ∑ p ∈ T.image f, 1 / (p.2 : ℝ) ^ 2 := by
      rw [sum_image hi.injOn]
      refine sum_congr rfl fun s hs => ?_
      have hgs : 0 < (n.gcd s : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left s hn
      have hm : ((f s).2 : ℝ) * (n.gcd s : ℝ) = s :=
        by exact_mod_cast he s
      calc
        _ = ((1 : ℝ) / (f s).2) ^ 2 := by
          congr 1
          exact (congrArg (fun x : ℝ => (n.gcd s : ℝ) / x) hm.symm).trans
            (by simpa only [one_mul] using
              mul_div_mul_right (1 : ℝ) ((f s).2 : ℝ) hgs.ne')
        _ = _ := by rw [div_pow, one_pow]
    _ ≤ ∑ p ∈ n.divisors ×ˢ W, 1 / (p.2 : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (n.divisors.card : ℝ) * ∑ m ∈ W, 1 / (m : ℝ) ^ 2 := by
      rw [sum_product]
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)

end WattLocal
end
end

-- ZeroMass
section
open Finset
noncomputable section
namespace WattLocal

theorem zeroTerm_sum_sq {S N C D : ℝ} (hS : 1 ≤ S) (hC : 0 < C) (hD : 0 < D)
    {B : ℕ → ℝ} (hB : 0 < B 0) {Φ : Box} (hp : Supported Φ) (hb : SmoothBounds B Φ)
    (r : ℕ) {n : ℕ} (hn : 0 < n) {sgn : ℤ} (hsg : sgn = 1 ∨ sgn = -1) :
    (∑ s ∈ sBox S r, ‖zeroTerm N C D sgn Φ r s n‖ ^ 2) ≤
      (18 * B 0 * D) ^ 2 * (n.divisors.card : ℝ) ^ 3 * squareTail := by
  calc
    _ ≤ ∑ s ∈ sBox S r, (18 * B 0 * D * n.divisors.card) ^ 2 *
        ((n.gcd s : ℝ) / (s : ℝ)) ^ 2 := by
      refine sum_le_sum fun s hs => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (zeroTerm_bound hD hC N hB hp hb r (sBox_pos hS hs) hn hsg) 2
    _ ≤ (18 * B 0 * D * n.divisors.card) ^ 2 *
        ((n.divisors.card : ℝ) * squareTail) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (gcd_sq_sum_le _ hn) (by positivity)
    _ = _ := by ring

theorem tau_cube {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {N P : ℝ}, 1 ≤ N → N ≤ P →
      ∀ n ∈ nBox N, (n.divisors.card : ℝ) ^ 3 ≤ L * (P ^ δ) ^ 2 := by
  let η := 2 * δ / 3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨M, hM, h⟩ := farey_divisors_card_le_rpow η hη
  have hM' : 0 < M := by linarith
  refine ⟨(M * (3 : ℝ) ^ η) ^ 3, by positivity, ?_⟩
  intro N P hN hP n hn
  have hP' : 0 < P := by linarith
  obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
  have hn' : (n : ℝ) ≤ 3 * P :=
    (Nat.cast_le.mpr hn2).trans ((Nat.floor_le (by linarith)).trans (by linarith))
  calc
    _ ≤ (M * (3 * P) ^ η) ^ 3 :=
      pow_le_pow_left₀ (by positivity) ((h n hn1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn' hη.le) hM'.le)) _
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hP'.le, ← mul_assoc, mul_pow,
        ← Real.rpow_mul_natCast hP'.le, ← Real.rpow_mul_natCast hP'.le]
      congr 2
      unfold η
      push_cast
      ring

theorem zero_mass {δ : ℝ} (hδ : 0 < δ) (B : ℕ → ℝ) (hB : 0 < B 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R S N C D : ℝ},
      1 ≤ R → 1 ≤ S → 1 ≤ N → 1 ≤ C → 1 ≤ D →
      ∀ {sgn : ℤ}, (sgn = 1 ∨ sgn = -1) → ∀ {Φ : Box}, Supported Φ → SmoothBounds B Φ →
      massSq R S N (zeroTerm N C D sgn Φ) ≤
        (K * scale R S N C D ^ δ) ^ 2 * (D ^ 2 * N * R) := by
  obtain ⟨L, hL, ht⟩ := tau_cube hδ
  have ht0 := squareTail_pos
  let k := 6 * (18 * B 0) ^ 2 * L * squareTail
  have hk : 0 < k := by unfold k; positivity
  refine ⟨Real.sqrt k, by positivity, ?_⟩
  intro R S N C D hR hS hN hC hD sgn hsg Φ hp hb
  have hP := scale_ge hR hS hN hC hD
  let P := scale R S N C D
  have hP0 : 0 < P := zero_lt_one.trans_le (hN.trans hP)
  let M := (18 * B 0 * D) ^ 2 * (L * (P ^ δ) ^ 2) * squareTail
  have hM : 0 ≤ M := by unfold M; positivity
  have hn (r : ℕ) : (∑ s ∈ sBox S r, ∑ n ∈ nBox N, ‖zeroTerm N C D sgn Φ r s n‖ ^ 2)
      ≤ 3 * N * M := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _n ∈ nBox N, M := by
        refine sum_le_sum fun n hn => ?_
        refine (zeroTerm_sum_sq hS (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hD)
          hB hp hb r (mem_Icc.mp hn).1 hsg).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ht hN hP n hn) (sq_nonneg _)) ht0.le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (nBox_card_le hN) hM
  unfold massSq
  calc
    _ ≤ ∑ _r ∈ rBox R, 3 * N * M := sum_le_sum fun r _ => hn r
    _ ≤ 2 * R * (3 * N * M) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (rBox_card_le hR) (by positivity)
    _ = _ := by
      rw [mul_pow (Real.sqrt k), Real.sq_sqrt hk.le]
      unfold k M P
      ring

end WattLocal
end
end

-- SplitForm
section
open Finset
open scoped ContDiff
noncomputable section
namespace WattLocal

theorem zero_frequency_estimate {δ : ℝ} (hδ : 0 < δ) (B : ℕ → ℝ) (hB : 0 < B 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R S N C D : ℝ},
      1 ≤ R → 1 ≤ S → 1 ≤ N → 1 ≤ C → 1 ≤ D →
      ∀ {sgn : ℤ}, (sgn = 1 ∨ sgn = -1) → ∀ (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ)
        {Φ : Box}, Supported Φ → SmoothBounds B Φ →
      ‖block R S N w a (zeroTerm N C D sgn Φ)‖ ≤
        K * scale R S N C D ^ δ * weights R S w * energy N a * Real.sqrt (D ^ 2 * N * R) := by
  obtain ⟨K, hK, h⟩ := zero_mass hδ B hB
  refine ⟨K, hK, ?_⟩
  intro R S N C D hR hS hN hC hD sgn hsg w a Φ hp hb
  have hP : 0 < scale R S N C D :=
    zero_lt_one.trans_le (hN.trans (scale_ge hR hS hN hC hD))
  have hw : 0 ≤ weights R S w := Real.sqrt_nonneg _
  have ha : 0 ≤ energy N a := Real.sqrt_nonneg _
  refine (block_norm_le R S N w a _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (h hR hS hN hC hD hsg hp hb)) (mul_nonneg hw ha)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

def offTerm (N C D : ℝ) (sgn : ℤ) (Φ : Box) (r s n : ℕ) : ℂ :=
  ∑ c ∈ Icc 1 ⌊3 * C⌋₊, ∑' m : ℤ, if m = 0 then 0 else
    fourierWeight (fun y => Φ r s (n/N) y (c/C)) (s*c) D m *
      completeSum (s*c) r (sgn*n) m

theorem complete_summable {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ} (hg : SliceSupport g) (hs : ContDiff ℝ ∞ g) (r : ℕ) (A : ℤ) :
    Summable fun m : ℤ => fourierWeight g q D m * completeSum q r A m := by
  let M := ∑ t ∈ range q, ‖inverseWeight q r A t‖
  apply Summable.of_norm_bounded ((coeffs_summable hq hD hg hs).norm.mul_right M)
  intro m
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, additive_norm, one_mul, M, le_refl]

theorem tsum_split_zero {f : ℤ → ℂ} (h : Summable f) :
    ∑' m, f m = f 0 + ∑' m, if m = 0 then 0 else f m := by
  let g := fun m : ℤ => if m = 0 then f 0 else 0
  have hg : Summable g := (hasSum_ite_eq (0 : ℤ) (f 0)).summable
  have he (m : ℤ) : (if m = 0 then 0 else f m) = f m - g m := by
    by_cases hm : m = 0 <;> simp [hm, g]
  simp_rw [he]
  rw [h.tsum_sub hg]
  simp [g]

theorem split_form {R S N C D : ℝ} (hS : 1 ≤ S) (hD : 0 < D)
    (sgn : ℤ) (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ) {B : ℕ → ℝ} {Φ : Box}
    (hp : Supported Φ) (hb : SmoothBounds B Φ) :
    form R S N C D sgn w a Φ =
      block R S N w a (zeroTerm N C D sgn Φ) + block R S N w a (offTerm N C D sgn Φ) := by
  rw [form_eq_completedForm hS hD sgn w a hp hb]
  unfold completedForm block rBox sBox nBox zeroTerm offTerm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine congrArg (w r s * ·) (sum_congr rfl fun n _ => ?_)
  rw [← mul_add, ← sum_add_distrib]
  refine congrArg (a n * ·) (sum_congr rfl fun c hc => ?_)
  exact tsum_split_zero (complete_summable (Nat.mul_pos (sBox_pos hS hs) (mem_Icc.mp hc).1) hD
    (slice_support_of_supported hp r s (n/N) (c/C))
    (slice_smooth_of_bounds hb r s (n/N) (c/C)) r (sgn*n))

end WattLocal
end
end

-- Energy
section
noncomputable section
namespace WattLocal

theorem productSeq_bound {U V : ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (h₁ : ∀ x : ℝ, ‖ψ₁ x‖ ≤ B)
    (h₂ : ∀ x : ℝ, ‖ψ₂ x‖ ≤ B) (n : ℕ) :
    ‖productSeq U V ψ₁ ψ₂ n‖ ≤ (n.divisors.card : ℝ) * B ^ 2 := by
  unfold productSeq
  refine (norm_sum_le _ _).trans ?_
  have hh : ∀ u ∈ n.divisors,
      ‖ψ₁ ((u : ℝ) / U) * ψ₂ (((n / u : ℕ) : ℝ) / V)‖ ≤ B ^ 2 := by
    intro u _
    rw [norm_mul, sq]
    exact mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) hB
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hh

theorem energy_le {N L : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L)
    (a : ℕ → ℂ) (ha : ∀ n ∈ Finset.Icc 1 ⌊3 * N⌋₊, ‖a n‖ ≤ L) :
    energy N a ≤ (Real.sqrt 3 * L) * Real.sqrt N := by
  unfold energy
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  calc
    ∑ n ∈ Finset.Icc 1 ⌊3 * N⌋₊, ‖a n‖ ^ 2
        ≤ ∑ _n ∈ Finset.Icc 1 ⌊3 * N⌋₊, L ^ 2 := by
          exact Finset.sum_le_sum fun n hn =>
            pow_le_pow_left₀ (norm_nonneg _) (ha n hn) _
    _ = (⌊3 * N⌋₊ : ℝ) * L ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ (3 * N) * L ^ 2 := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sq_nonneg L)
    _ = (Real.sqrt 3 * L * Real.sqrt N) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sq_sqrt hN]
      ring

/-- Uniform in the two smooth factors and in the two lengths. Only the bounds
on the values, not the derivative bounds, enter this part. -/
theorem product_energy {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B) :
    ∃ L : ℝ, 0 < L ∧ ∀ U V : ℝ, 1 ≤ U → 1 ≤ V →
      ∀ ψ₁ ψ₂ : ℝ → ℂ, (∀ x : ℝ, ‖ψ₁ x‖ ≤ B) → (∀ x : ℝ, ‖ψ₂ x‖ ≤ B) →
        energy (U * V) (productSeq U V ψ₁ ψ₂) ≤
          L * (U * V) ^ δ * Real.sqrt (U * V) := by
  obtain ⟨M, hM, hdiv⟩ := farey_divisors_card_le_rpow δ hδ
  have hM' : 0 < M := zero_lt_one.trans_le hM
  refine ⟨Real.sqrt 3 * (M * (3 : ℝ) ^ δ * B ^ 2), by positivity, ?_⟩
  intro U V hU hV ψ₁ ψ₂ h₁ h₂
  have hUV : 0 < U * V := mul_pos (zero_lt_one.trans_le hU) (zero_lt_one.trans_le hV)
  let A := M * (3 * (U * V)) ^ δ * B ^ 2
  have hA : 0 ≤ A := by unfold A; positivity
  have hpoint : ∀ n ∈ Finset.Icc 1 ⌊3 * (U * V)⌋₊,
      ‖productSeq U V ψ₁ ψ₂ n‖ ≤ A := by
    intro n hn
    obtain ⟨hn1, hn3⟩ := Finset.mem_Icc.mp hn
    have hn' : (n : ℝ) ≤ 3 * (U * V) :=
      (Nat.cast_le.mpr hn3).trans (Nat.floor_le (by positivity))
    exact (productSeq_bound hB.le h₁ h₂ n).trans
      (mul_le_mul_of_nonneg_right ((hdiv n hn1).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg n) hn' hδ.le) hM'.le)) (sq_nonneg B))
  refine (energy_le hUV.le hA _ hpoint).trans_eq ?_
  unfold A
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hUV.le]
  ring

end WattLocal
end
end

-- Reduction
section
namespace WattLocal

def FactoredTarget : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∀ B : ℕ → ℝ, (∀ j, 0 < B j) →
    ∃ K : ℝ, 0 < K ∧
      ∀ R S U V C D : ℝ, 1 ≤ R → 1 ≤ S → 1 ≤ U → 1 ≤ V → 1 ≤ C → 1 ≤ D →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ (w : ℕ → ℕ → ℂ) (ψ₁ ψ₂ : ℝ → ℂ) (Φ : Box),
        (∀ t : ℝ, ‖ψ₁ t‖ ≤ B 0) → (∀ t : ℝ, ‖ψ₂ t‖ ≤ B 0) →
        Supported Φ → SmoothBounds B Φ →
        ‖form R S (U * V) C D σ w (productSeq U V ψ₁ ψ₂) Φ‖ ≤
          K * scale R S (U * V) C D ^ ε * weights R S w * Real.sqrt (U * V) *
          cost R S (U * V) C D (twist R S (U * V) C)

theorem factored_of_zero_bound (h : IncompleteBound 0) : FactoredTarget := by
  intro ε hε B hB
  have hd : 0 < ε / 2 := by positivity
  obtain ⟨K, hK, main⟩ := h (ε / 2) hd B hB
  obtain ⟨L, hL, en⟩ := product_energy hd (hB 0)
  refine ⟨K * L, mul_pos hK hL, ?_⟩
  intro R S U V C D hR hS hU hV hC hD σ hσ w ψ₁ ψ₂ Φ hψ₁ hψ₂ hs hb
  have hN := one_le_mul_of_one_le_of_one_le hU hV
  have e := en U V hU hV ψ₁ ψ₂ hψ₁ hψ₂
  have hm := main R S (U * V) C D hR hS hN hC hD σ hσ w (productSeq U V ψ₁ ψ₂) Φ hs hb
  have result := absorb hd (zero_lt_one.trans_le hN) (scale_ge hR hS hN hC hD)
      hK hL (show 0 ≤ weights R S w from Real.sqrt_nonneg _)
      (show 0 ≤ energy (U * V) (productSeq U V ψ₁ ψ₂) from Real.sqrt_nonneg _)
      (show 0 ≤ cost R S (U * V) C D ((1 + C^2 / (R^2 * S))^(0 : ℝ)) from Real.sqrt_nonneg _)
      (cost_mono hR hS hN hC hD) e hm
  rw [show ε / 2 + ε / 2 = ε by ring] at result
  exact result

private noncomputable def filterNat (s : Finset ℕ) (p : ℕ → Prop) : Finset ℕ :=
  @Finset.filter ℕ p (fun a => Classical.propDecidable (p a)) s

private theorem normalize_filter (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    s.filter p = filterNat s p := by
  unfold filterNat
  exact (Finset.filter_congr_decidable s p _).symm

set_option maxHeartbeats 1600000 in
theorem target_of_factored (h : FactoredTarget) : Target := by
  unfold Target
  intro ε hε B hB
  obtain ⟨K, hK, bound⟩ := h ε hε B hB
  refine ⟨K, hK, ?_⟩
  intro R S U V C D hR hS hU hV hC hD σ hσ w ψ₁ ψ₂ Φ _ _ hψ₁ hψ₂ hs hb
  have result := bound R S U V C D hR hS hU hV hC hD σ hσ w ψ₁ ψ₂ Φ
    (by simpa using (hψ₁ 0).2) (by simpa using (hψ₂ 0).2) hs hb
  simpa only [form, productSeq, scale, cost, weights, twist, normalize_filter,
    mul_assoc (3 : ℝ) U V, mul_assoc (R * S) U V] using result

theorem watt_of_zero_bound (h : IncompleteBound 0) : Target :=
  target_of_factored (factored_of_zero_bound h)

end WattLocal
end

-- Spacing
section
namespace WattLocal

def numer (q r d : ℕ) := ZMod.val (((r*d : ℕ) : ZMod q)⁻¹)

theorem numer_isUnit {q r d : ℕ} [NeZero q] (hu : (r*d).Coprime q) :
    (numer q r d).Coprime q := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [numer, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (r*d) hu,
    ZMod.inv_coe_unit]
  exact Units.isUnit _

theorem numer_inv {q r d : ℕ} [NeZero q] (hu : (r*d).Coprime q) :
    ((numer q r d : ZMod q)⁻¹) = ↑r * ↑d := by
  rw [numer, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (r*d) hu,
    ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_inv, ZMod.coe_unitOfCoprime, Nat.cast_mul]

theorem eq_in_layer {q r d e : ℕ} [NeZero q]
    (hu : (r*d).Coprime q) (hv : (r*e).Coprime q)
    (he : (numer q r d : ZMod q) = ↑(numer q r e)) (hl : d / q = e / q) : d = e := by
  have h := congrArg (fun x : ZMod q => x⁻¹) he
  change (↑(numer q r d) : ZMod q)⁻¹ = (↑(numer q r e) : ZMod q)⁻¹ at h
  rw [numer_inv hu, numer_inv hv] at h
  have hunit := (ZMod.isUnit_iff_coprime r q).mpr (Nat.coprime_mul_iff_left.mp hu).1
  have hd : d % q = e % q := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val (hunit.mul_left_cancel h)
  rw [← Nat.mod_add_div d q, hd, hl, Nat.mod_add_div]

theorem layer_unique {s c c' r d e : ℕ} (hs : 0 < s) (hc : 0 < c) (hc' : 0 < c')
    (hu : (r*d).Coprime (s*c)) (hv : (r*e).Coprime (s*c'))
    (hl : d / (s*c) = e / (s*c')) (m : ℤ)
    (h : (numer (s*c) r d : ℤ)*c' - (numer (s*c') r e : ℤ)*c + m*s*c*c' = 0) :
    c = c' ∧ d = e := by
  have : NeZero (s*c) := ⟨by positivity⟩
  have : NeZero (s*c') := ⟨by positivity⟩
  have h1 : c ∣ c' := by
    apply ((numer_isUnit hu).of_dvd_right (dvd_mul_left c s)).symm.dvd_of_dvd_mul_left
    rw [← ZMod.natCast_eq_zero_iff]
    have h0 := congrArg (fun a : ℤ => (a : ZMod c)) h
    simpa using h0
  have h2 : c' ∣ c := by
    apply ((numer_isUnit hv).of_dvd_right (dvd_mul_left c' s)).symm.dvd_of_dvd_mul_left
    rw [← ZMod.natCast_eq_zero_iff]
    have h0 := congrArg (fun a : ℤ => (a : ZMod c')) h
    simpa using h0
  obtain rfl := Nat.dvd_antisymm h1 h2
  refine ⟨rfl, eq_in_layer hu hv ?_ hl⟩
  have hi : (numer (s*c) r d : ℤ) + m*(s*c : ℕ) = (numer (s*c) r e : ℤ) := by
    apply mul_right_cancel₀ (show (c : ℤ) ≠ 0 by positivity)
    push_cast
    linear_combination h
  have h0 := congrArg (fun a : ℤ => (a : ZMod (s*c))) hi
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    add_zero] using h0

noncomputable def freq (r s : ℕ) (σ : ℤ) (p : ℕ × ℕ) : ℝ :=
  (σ : ℝ) * numer (s*p.1) r p.2 / ((s : ℝ) * p.1)

theorem layer_separation {s c c' r d e : ℕ} (hs : 0 < s) (hc : 0 < c) (hc' : 0 < c')
    (hu : (r*d).Coprime (s*c)) (hv : (r*e).Coprime (s*c'))
    (hl : d / (s*c) = e / (s*c')) (hp : (c,d) ≠ (c',e))
    {C : ℝ} (hC : 0 < C) (hcC : (c : ℝ) ≤ 3*C) (hcC' : (c' : ℝ) ≤ 3*C)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (m : ℤ) :
    (9 * (s : ℝ) * C^2)⁻¹ ≤ |freq r s σ (c,d) - freq r s σ (c',e) + m| := by
  let a := (numer (s*c) r d : ℤ)*c' - (numer (s*c') r e : ℤ)*c + (σ*m)*s*c*c'
  have ha : a ≠ 0 := by
    intro h
    have u := layer_unique hs hc hc' hu hv hl (σ*m) h
    exact hp (Prod.ext u.1 u.2)
  have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hr : (0 : ℝ) < s := by positivity
  have h2 : |(a : ℝ)| =
      (s : ℝ)*c*c' * |freq r s σ (c,d) - freq r s σ (c',e) + m| := by
    let x := freq r s σ (c,d) - freq r s σ (c',e) + m
    have heq : (a : ℝ) = (σ : ℝ) * ((s : ℝ)*c*c' * x) := by
      dsimp only [a, x, freq]
      rcases hσ with rfl | rfl <;> push_cast <;> field_simp <;> ring
    rw [heq, abs_mul, show |(σ : ℝ)| = 1 by rcases hσ with rfl | rfl <;> norm_num,
      one_mul, abs_mul, abs_of_pos (show 0 < (s : ℝ)*c*c' by positivity)]
  have h3 : (s : ℝ)*c*c' ≤ 9*s*C^2 := by
    calc
      _ ≤ (s : ℝ)*(3*C)*(3*C) := by gcongr
      _ = _ := by ring
  rw [h2] at h1
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr
    (by rw [mul_comm]; exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)))

end WattLocal
end

-- Layers
section
open Finset
noncomputable section

namespace WattLocal

def region (r s : ℕ) (C D : ℝ) : Finset (ℕ × ℕ) :=
  (nBox C ×ˢ nBox D).filter fun p => (r * p.2).Coprime (s * p.1) ∧ C ≤ 2 * (p.1 : ℝ)

def layer (s : ℕ) (p : ℕ × ℕ) : ℕ := p.2 / (s * p.1)

def layerBox (s : ℕ) (C D : ℝ) := range (⌊6 * D / (s * C)⌋₊ + 1)

variable {C D N : ℝ} {r s : ℕ} {p : ℕ × ℕ}

lemma mem_region (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : p ∈ region r s C D) :
    0 < p.1 ∧ (p.1 : ℝ) ≤ 3 * C ∧ (p.2 : ℝ) ≤ 3 * D ∧
      (r * p.2).Coprime (s * p.1) ∧ C ≤ 2 * (p.1 : ℝ) := by
  simp only [region, mem_filter, mem_product, nBox, mem_Icc] at hp
  exact ⟨hp.1.1.1, (Nat.cast_le.mpr hp.1.1.2).trans (Nat.floor_le (by linarith)),
    (Nat.cast_le.mpr hp.1.2.2).trans (Nat.floor_le (by linarith)), hp.2⟩

lemma region_card_le (r s : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ((region r s C D).card : ℝ) ≤ 9 * C * D := by
  have h : (region r s C D).card ≤ (nBox C ×ˢ nBox D).card := card_filter_le _ _
  rw [card_product] at h
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_mul]
  have hc := nBox_card_le hC
  have hd := nBox_card_le hD
  calc
    _ ≤ (3 * C) * (3 * D) := by gcongr <;> linarith [nBox_card_le hC]
    _ = _ := by ring

lemma mem_layerBox (hs : 0 < s) (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : p ∈ region r s C D) :
    layer s p ∈ layerBox s C D := by
  obtain ⟨_, _, hd, _, hc⟩ := mem_region hC hD hp
  have h : (layer s p : ℝ) * (s * (p.1 : ℝ)) ≤ p.2 := by
    exact_mod_cast Nat.div_mul_le_self p.2 (s * p.1)
  have hcp : 0 < C := by linarith
  have hdp : 0 < D := by linarith
  rw [layerBox, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity)]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (layer s p : ℝ) * (s * (2 * (p.1 : ℝ))) := by gcongr
    _ ≤ _ := by linarith

lemma layerBox_card_le (s : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ((layerBox s C D).card : ℝ) ≤ 1 + 6 * D / (s * C) := by
  rw [layerBox, card_range, Nat.cast_add, Nat.cast_one, add_comm]
  have : 0 < C := by linarith
  have : 0 < D := by linarith
  exact add_le_add_right (Nat.floor_le (by positivity)) 1

end WattLocal
end
end

-- GridSieve
section
open Finset
noncomputable section
namespace WattLocal

def poly (a : ℕ → ℂ) (x : ℝ) (J : ℕ) :=
  ∑ n ∈ Icc 1 J, a n * Complex.exp (2 * Real.pi * Complex.I * x * n)

variable {r s J : ℕ} {σ : ℤ} {C D N : ℝ}

lemma single_layer (r : ℕ) (hs : 0 < s) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hσ : σ = 1 ∨ σ = -1) (hN : 1 ≤ N) (hJ : J ≤ ⌊3 * N⌋₊) (a : ℕ → ℂ) (l : ℕ) :
    ∑ p ∈ (region r s C D).filter (fun p => layer s p = l), ‖poly a (freq r s σ p) J‖ ^ 2 ≤
      (3 * N + 9 * s * C ^ 2) * energy N a ^ 2 := by
  let P := (region r s C D).filter (fun p => layer s p = l)
  have hcp : 0 < C := by linarith
  have hnp : 0 < N := by linarith
  have hsp : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsep : ∀ p q : P, p ≠ q → ∀ m : ℤ, (9 * (s : ℝ) * C ^ 2)⁻¹ ≤
      |freq r s σ p - freq r s σ q + m| := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ hne m
    obtain ⟨hp, hl⟩ := mem_filter.mp hp
    obtain ⟨hq, hl'⟩ := mem_filter.mp hq
    obtain ⟨hc, hu, _, he, _⟩ := mem_region hC hD hp
    obtain ⟨hc', hu', _, he', _⟩ := mem_region hC hD hq
    exact layer_separation hs hc hc' he he' (hl.trans hl'.symm)
      (fun h => hne (Subtype.ext h)) hcp hu hu' hσ m
  have hl : 1 ≤ 9 * (s : ℝ) * C ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hsp)
      (one_le_pow₀ hC)
  have h := BuchstabSwitchingK2.External.additiveLargeSieve_Ico
    (x := fun p : P => freq r s σ p) (by positivity) (inv_le_one_of_one_le₀ hl) hsep 1 J a
  have hi : Ico 1 (1 + J) = Icc 1 J := by ext; simp; omega
  rw [hi, inv_inv] at h
  have he : energy N a ^ 2 = ∑ n ∈ nBox N, ‖a n‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [he]
  have hj : (J : ℝ) ≤ 3 * N := (Nat.cast_le.mpr hJ).trans (Nat.floor_le (by linarith))
  have hsub : Icc 1 J ⊆ nBox N := Icc_subset_Icc le_rfl hJ
  change ∑ p ∈ P, ‖poly a (freq r s σ p) J‖ ^ 2 ≤ _
  rw [← sum_coe_sort]
  refine h.trans (mul_le_mul (add_le_add_left hj _) ?_ (by positivity) (by positivity))
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

lemma all_layers (r : ℕ) (hs : 0 < s) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hσ : σ = 1 ∨ σ = -1) (hN : 1 ≤ N) (hJ : J ≤ ⌊3 * N⌋₊) (a : ℕ → ℂ) :
    ∑ p ∈ region r s C D, ‖poly a (freq r s σ p) J‖ ^ 2 ≤
      (1 + 6 * D / (s * C)) * (3 * N + 9 * s * C ^ 2) * energy N a ^ 2 := by
  have hl : ∀ p ∈ region r s C D, layer s p ∈ layerBox s C D :=
    fun _ hp => mem_layerBox hs hC hD hp
  rw [← sum_fiberwise_of_maps_to hl]
  refine (sum_le_sum (fun i _ => single_layer r hs hC hD hσ hN hJ a i)).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  have : 0 < N := by linarith
  gcongr
  exact layerBox_card_le s hC hD

def gridBound (s : ℕ) (N C D : ℝ) : ℝ :=
  9 * C * D * ((1 + 6 * D / (s * C)) * (3 * N + 9 * s * C ^ 2))

lemma layer_L1 (r : ℕ) (hs : 0 < s) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hσ : σ = 1 ∨ σ = -1) (hN : 1 ≤ N) (hJ : J ≤ ⌊3 * N⌋₊) (a : ℕ → ℂ) :
    ∑ p ∈ region r s C D, ‖poly a (freq r s σ p) J‖ ≤
      Real.sqrt (gridBound s N C D) * energy N a := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (region r s C D) (fun _ => (1 : ℝ))
    (fun p => ‖poly a (freq r s σ p) J‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  have hn : 0 < N := by linarith
  have he : 0 ≤ energy N a := Real.sqrt_nonneg _
  refine h.trans ?_
  rw [gridBound, Real.sqrt_mul (by positivity), mul_assoc, ← Real.sqrt_sq he]
  conv_rhs => rhs; rw [← Real.sqrt_mul (by positivity)]
  exact mul_le_mul (Real.sqrt_le_sqrt (region_card_le r s hC hD))
    (Real.sqrt_le_sqrt (all_layers r hs hC hD hσ hN hJ a)) (by positivity) (by positivity)

end WattLocal
end
end

-- Abel
section
open Finset
noncomputable section
namespace WattLocal

lemma abel_aux (f g : ℕ → ℂ) (L : ℕ) :
    (∑ n ∈ Icc 1 L, f n * g n) =
      (∑ j ∈ Icc 1 L, (g j - g (j+1)) * ∑ n ∈ Icc 1 j, f n) +
        g (L+1) * ∑ n ∈ Icc 1 L, f n := by
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [sum_Icc_succ_top (show 1 ≤ L + 1 by omega), ih]
    ring

variable {N C D : ℝ} {B : ℕ → ℝ} {Φ : Box}

def sliceX (N C D : ℝ) (Φ : Box) (r s : ℕ) (p : ℕ × ℕ) (j : ℕ) : ℂ :=
  Φ r s (j / N) (p.2 / D) (p.1 / C)

lemma sliceX_endpoint (hN : 0 < N) (hp : Supported Φ) (C D : ℝ)
    (r s : ℕ) (p : ℕ × ℕ) :
    sliceX N C D Φ r s p (⌊3*N⌋₊ + 1) = 0 := by
  refine hp _ _ _ _ _ (.inr (.inl ?_))
  rw [lt_div_iff₀ hN, Nat.cast_add, Nat.cast_one]
  linarith [Nat.lt_floor_add_one (3 * N)]

lemma sliceX_change (hN : 0 < N) (hb : SmoothBounds B Φ) (C D : ℝ)
    (r s : ℕ) (p : ℕ × ℕ) (j : ℕ) :
    ‖sliceX N C D Φ r s p j - sliceX N C D Φ r s p (j+1)‖ ≤ B 1 / N := by
  let f : ℝ → ℂ := fun x => Φ r s x (p.2 / D) (p.1 / C)
  have hf : Differentiable ℝ f := by
    simpa only [iteratedDeriv_zero] using hb.2.2.1 r s 0 0 0 (p.2 / D) (p.1 / C)
  have hdf : ∀ x : ℝ, ‖deriv f x‖ ≤ B 1 := fun x => by
    simpa only [iteratedDeriv_zero, iteratedDeriv_one, Nat.add_zero] using
      (hb.2.2.2 r s 1 0 0).2 x (p.2 / D) (p.1 / C)
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf x) (fun x _ => hdf x)
    (Set.mem_univ (j / N)) (Set.mem_univ (((j+1 : ℕ) : ℝ) / N))
  rw [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left,
    abs_of_pos (by positivity), ← mul_div_assoc, mul_one] at h
  rw [norm_sub_rev]
  simpa only [sliceX, Nat.cast_add, Nat.cast_one, f] using h

end WattLocal
end
end

-- GridCost
section
open Finset
noncomputable section
namespace WattLocal

def uniformGrid (S N C D : ℝ) : ℝ :=
  9 * C * D * ((1 + 12 * D / (S * C)) * (3 * N + 18 * S * C ^ 2))

variable {R S N C D : ℝ}

lemma sBox_card_le (hS : 1 ≤ S) (r : ℕ) : ((sBox S r).card : ℝ) ≤ 2 * S :=
  (Nat.cast_le.mpr (card_filter_le (rBox S) (fun s => Nat.Coprime r s))).trans (rBox_card_le hS)

lemma sBox_bounds (hS : 1 ≤ S) {r s : ℕ} (hs : s ∈ sBox S r) :
    S ≤ 2 * (s : ℝ) ∧ (s : ℝ) ≤ 2 * S := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hs).1
  have hlo' : (⌊S⌋₊ : ℝ) ≤ s := Nat.cast_le.mpr hlo
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast sBox_pos hS hs
  exact ⟨by linarith [Nat.lt_floor_add_one S],
    (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith))⟩

lemma uniformGrid_le_cost (hR : 1 ≤ R) (hS : 1 ≤ S) (hN : 1 ≤ N)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hbig : R*S*C*D ≤ N) :
    2 * R * (2 * S * uniformGrid S N C D) ≤ 90 ^ 2 * cost R S N C D 1 ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hS0 : 0 < S := by linarith
  have hN0 : 0 < N := by linarith
  have hC0 : 0 < C := by linarith
  have hD0 : 0 < D := by linarith
  have h1 := mul_le_mul_of_nonneg_right hbig (show 0 ≤ C ^ 2 * S by positivity)
  have h2 : C*D ≤ N := by
    apply le_trans _ hbig
    rw [mul_assoc (R*S)]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hR hS)
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ R*S*C*D by positivity)
  have h4 := mul_nonneg (show 0 ≤ C * S * (C + D * R) by positivity)
    (show 0 ≤ R * S by positivity)
  have h5 : 0 ≤ C^2 * S * N := by positivity
  have h6 : 0 ≤ R * S * C * D * N := by positivity
  have h7 : 0 ≤ D ^ 2 * N * R := by positivity
  have h : 2 * R * (2 * S * uniformGrid S N C D) =
      36 * (3*R*S*C*D*N + 36*R*D^2*N + 18*R*S^2*C^3*D + 216*R*S*C^2*D^2) := by
    unfold uniformGrid
    field_simp
    ring
  rw [h, cost, Real.sq_sqrt (by positivity)]
  linarith only [h1, h3, h4, h5, h6, h7]

end WattLocal
end
end

-- GridForm
section
open Finset
noncomputable section

namespace WattLocal

def gridSum (N C D : ℝ) (σ : ℤ) (a : ℕ → ℂ) (Φ : Box) (r s : ℕ) : ℂ :=
  ∑ p ∈ region r s C D, ∑ n ∈ nBox N,
    a n * Complex.exp (2 * Real.pi * Complex.I * freq r s σ p * n) * sliceX N C D Φ r s p n

lemma phase_freq (r s c d n : ℕ) (σ : ℤ) :
    phase (s*c) (σ*n) (r*d) =
    Complex.exp (2 * Real.pi * Complex.I * freq r s σ (c,d) * n) := by
  unfold phase freq numer
  congr 1
  dsimp only
  push_cast
  ring

theorem form_gridSum {R S N C D : ℝ} (hC : 0 < C)
    (σ : ℤ) (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ) {Φ : Box} (hp : Supported Φ) :
    form R S N C D σ w a Φ =
      ∑ r ∈ rBox R, ∑ s ∈ sBox S r, w r s * gridSum N C D σ a Φ r s := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => congrArg (w r s * ·) ?_
  rw [gridSum, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [region, sum_filter, sum_product, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  change a n * (if (r * d).Coprime (s * c) then
    Φ r s (n/N) (d/D) (c/C) * phase (s*c) (σ*n) (r*d) else 0) =
    if (r * d).Coprime (s * c) ∧ C ≤ 2 * (c : ℝ) then
      a n * Complex.exp (2 * Real.pi * Complex.I * freq r s σ (c,d) * n) *
         Φ r s (n/N) (d/D) (c/C) else 0
  by_cases h : (r*d).Coprime (s*c)
  · by_cases h' : C ≤ 2 * (c : ℝ)
    · rw [if_pos h, if_pos ⟨h, h'⟩, phase_freq]
      ring
    · have hz : Φ r s (n/N) (d/D) (c/C) = 0 :=
        hp _ _ _ _ _ (.inr (.inr (.inr (.inr (.inl ((div_lt_iff₀ hC).mpr (by linarith)))))))
      simp [hz, h']
  · simp [h]

theorem gridSum_abel {N C D : ℝ} (hN : 0 < N)
    (σ : ℤ) (a : ℕ → ℂ) {Φ : Box} (hp : Supported Φ) (r s : ℕ) :
    gridSum N C D σ a Φ r s =
      ∑ j ∈ nBox N, ∑ p ∈ region r s C D,
        (sliceX N C D Φ r s p j - sliceX N C D Φ r s p (j+1)) * poly a (freq r s σ p) j := by
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  unfold nBox poly
  rw [abel_aux (fun n => a n * Complex.exp (2 * Real.pi * Complex.I * freq r s σ p * n))
    (sliceX N C D Φ r s p), sliceX_endpoint hN hp, zero_mul, add_zero]

end WattLocal
end
end

-- GridNorm
section
open Finset
noncomputable section
namespace WattLocal

variable {N C D R S : ℝ} {B : ℕ → ℝ} {Φ : Box}

theorem gridSum_norm (hN : 1 ≤ N) (hC : 1 ≤ C) (hD : 1 ≤ D)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a : ℕ → ℂ) (hp : Supported Φ)
    (hb : SmoothBounds B Φ) (hB : 0 < B 1) (r : ℕ) {s : ℕ} (hs : 0 < s) :
    ‖gridSum N C D σ a Φ r s‖ ≤ 3 * B 1 * (Real.sqrt (gridBound s N C D) * energy N a) := by
  have hn : 0 < N := by linarith
  have he : 0 ≤ energy N a := Real.sqrt_nonneg _
  let L := Real.sqrt (gridBound s N C D) * energy N a
  have hL : 0 ≤ L := by unfold L; positivity
  rw [gridSum_abel hn σ a hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ nBox N, B 1 / N * L := by
      refine sum_le_sum fun j hj => (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (layer_L1 r hs hC hD hσ hN
        (mem_Icc.mp hj).2 a) (show 0 ≤ B 1 / N by positivity))
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (sliceX_change hn hb C D r s p j) (norm_nonneg _)
    _ ≤ 3 * N * (B 1 / N * L) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (nBox_card_le hN) (by positivity)
    _ = _ := by change 3 * N * (B 1 / N * L) = 3 * B 1 * L; field_simp

lemma gridBound_le_uniformGrid (hS : 1 ≤ S) (hN : 1 ≤ N)
    (hC : 1 ≤ C) (hD : 1 ≤ D) {r s : ℕ} (hs : s ∈ sBox S r) :
    gridBound s N C D ≤ uniformGrid S N C D := by
  have hp : 0 < s := sBox_pos hS hs
  obtain ⟨hs₁, hs₂⟩ := sBox_bounds hS hs
  have hS0 : 0 < S := by linarith
  have hC0 : 0 < C := by linarith
  have hN0 : 0 < N := by linarith
  have hD0 : 0 < D := by linarith
  have h : 6 * D / (s * C) ≤ 12 * D / (S * C) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hs₁ (show 0 ≤ C * D by positivity)]
  have h' : 9 * (s : ℝ) ≤ 18 * S := by linarith
  unfold gridBound uniformGrid
  gcongr

theorem weighted_sum_bound {V : ℕ → ℕ → ℂ} {U : ℝ}
    (hR : 1 ≤ R) (hS : 1 ≤ S) (w : ℕ → ℕ → ℂ)
    (hv : ∀ r ∈ rBox R, ∀ s ∈ sBox S r, ‖V r s‖ ≤ U) :
    ‖∑ r ∈ rBox R, ∑ s ∈ sBox S r, w r s * V r s‖ ≤
      weights R S w * Real.sqrt (2 * R * (2 * S * U^2)) := by
  have h := linear_norm_le ((rBox R).sigma (sBox S)) (fun p => w p.1 p.2)
    (fun p => V p.1 p.2)
  simp only [sum_sigma] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have hS0 : 0 < S := by linarith
  calc
    _ ≤ ∑ _r ∈ rBox R, (2 * S * U^2) := by
      refine sum_le_sum fun r hr => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (sBox_card_le hS r) (sq_nonneg U))
      rw [← nsmul_eq_mul, ← sum_const (s := sBox S r)]
      exact sum_le_sum fun s hs => pow_le_pow_left₀ (norm_nonneg _) (hv r hr s hs) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (rBox_card_le hR) (by positivity)

end WattLocal
end
end

-- LargeN
section
open Finset
noncomputable section
namespace WattLocal

/-- A separated additive large sieve controls the full long-n range. -/
theorem largeN {R S N C D : ℝ} (hR : 1 ≤ R) (hS : 1 ≤ S) (hN : 1 ≤ N)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hbig : R*S*C*D ≤ N) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ) {Φ : Box} {B : ℕ → ℝ} (hp : Supported Φ)
    (hb : SmoothBounds B Φ) (hB : 0 < B 1) :
    ‖form R S N C D σ w a Φ‖ ≤
      270 * B 1 * weights R S w * energy N a * cost R S N C D 1 := by
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  have hs : 0 < S := by linarith
  have hn : 0 < N := by linarith
  have he : 0 ≤ energy N a := Real.sqrt_nonneg _
  have hw : 0 ≤ weights R S w := Real.sqrt_nonneg _
  have hcost : 0 ≤ cost R S N C D 1 := Real.sqrt_nonneg _
  have hu : 0 ≤ uniformGrid S N C D := by unfold uniformGrid; positivity
  let U := 3 * B 1 * (Real.sqrt (uniformGrid S N C D) * energy N a)
  have h (r : ℕ) (_ : r ∈ rBox R) (s : ℕ) (hs' : s ∈ sBox S r) :
      ‖gridSum N C D σ a Φ r s‖ ≤ U := by
    refine (gridSum_norm hN hC hD hσ a hp hb hB r (sBox_pos hS hs')).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (gridBound_le_uniformGrid hS hN hC hD hs')) he) (by positivity)
  rw [form_gridSum hc σ w a hp]
  refine (weighted_sum_bound hR hS w h).trans ?_
  have hu' : 2*R*(2*S*U^2) ≤ (270 * B 1 * energy N a * cost R S N C D 1)^2 := by
    calc
      _ = 2 * R * (2 * S * uniformGrid S N C D) * (3 * B 1 * energy N a)^2 := by
        unfold U
        rw [mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt hu]
        ring
      _ ≤ 90 ^ 2 * cost R S N C D 1 ^ 2 * (3 * B 1 * energy N a)^2 :=
        mul_le_mul_of_nonneg_right (uniformGrid_le_cost hR hS hN hC hD hbig) (sq_nonneg _)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu') hw).trans_eq
  rw [Real.sqrt_sq (by positivity)]
  ring

end WattLocal
end
end

-- ShortReduction
section
open Finset
noncomputable section
namespace WattLocal

def ShortDualBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ B : ℕ → ℝ, (∀ j, 0 < B j) →
    ∃ K : ℝ, 0 < K ∧ ∀ {R S N C D : ℝ},
      1 ≤ R → 1 ≤ S → 1 ≤ N → 1 ≤ C → 1 ≤ D → N < R*S*C*D →
      ∀ {σ : ℤ}, (σ = 1 ∨ σ = -1) → ∀ (w : ℕ → ℕ → ℂ) (a : ℕ → ℂ)
        {Φ : Box}, Supported Φ → SmoothBounds B Φ →
        ‖block R S N w a (offTerm N C D σ Φ)‖ ≤
          K * scale R S N C D ^ δ * weights R S w * energy N a * cost R S N C D 1

theorem incomplete_of_short (h : ShortDualBound) : IncompleteBound 0 := by
  intro δ hδ B hB
  obtain ⟨Z, hZ, hz⟩ := zero_frequency_estimate hδ B (hB 0)
  obtain ⟨K, hK, hk⟩ := h δ hδ B hB
  let L := 270 * B 1
  have hL : 0 < L := mul_pos (by norm_num) (hB 1)
  refine ⟨L + (Z + K), by positivity, ?_⟩
  intro R S N C D hR hS hN hC hD σ hσ w a Φ hp hb
  have hn := zero_lt_one.trans_le hN
  have hr := zero_lt_one.trans_le hR
  have hs := zero_lt_one.trans_le hS
  have hc := zero_lt_one.trans_le hC
  have hd := zero_lt_one.trans_le hD
  have hp1 : 1 ≤ scale R S N C D ^ δ :=
    Real.one_le_rpow (hN.trans (scale_ge hR hS hN hC hD)) hδ.le
  have hw : 0 ≤ weights R S w := Real.sqrt_nonneg _
  have he : 0 ≤ energy N a := Real.sqrt_nonneg _
  have hcst : 0 ≤ cost R S N C D 1 := Real.sqrt_nonneg _
  rw [Real.rpow_zero]
  rcases le_or_gt (R*S*C*D) N with hbig|hsm
  · refine (largeN hR hS hN hC hD hbig hσ w a hp hb (hB 1)).trans ?_
    have hbase : 270 * B 1 ≤ (L + (Z + K)) * scale R S N C D ^ δ := by
      exact (show L ≤ L + (Z+K) from le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hp1)
    gcongr
  · rw [split_form hS hd σ w a hp hb]
    have hZ' := hz hR hS hN hC hD hσ w a hp hb
    have hK' := hk hR hS hN hC hD hsm hσ w a hp hb
    have h0 : Real.sqrt (D ^ 2 * N * R) ≤ cost R S N C D 1 :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have h' := hZ'.trans (mul_le_mul_of_nonneg_left h0 (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add h' hK').trans ?_)
    simp only [add_mul]
    exact le_add_of_nonneg_left (by positivity)

theorem watt_of_short (h : ShortDualBound) : Target :=
  watt_of_zero_bound (incomplete_of_short h)

end WattLocal
end
end
