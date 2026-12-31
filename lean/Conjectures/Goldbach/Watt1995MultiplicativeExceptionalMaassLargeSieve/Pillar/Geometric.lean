import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Smooth
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Reciprocity
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Signs
-- SPDX-License-Identifier: Apache-2.0

/-! ### Poisson -/

/-! Exact Poisson summation with the real lengths and the floor cutoff.
    The grouping by units follows Bfi1986, BfiS1Prep.s1_b_poisson_kloosterman.
    The lattice summation theorem is MaynardPascadi.Smooth.poisson_kloosterman_shifted. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus MaynardPascadi.Smooth
open scoped Classical SchwartzMap ContDiff FourierTransform

variable {B : ℕ → ℝ} {D : ℝ} {m r d : ℕ}

namespace Data
variable (a : Data B) (r s : ℕ) (x z : ℝ)

lemma d_supp (y : ℝ) (hy : y ∉ Set.Icc (1/2:ℝ) (5/2)) : a.test r s x y z = 0 := by
  apply a.ht
  by_cases h : y < 1/2
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl (lt_of_not_ge (fun h' => hy ⟨le_of_not_gt h,h'⟩)))))

lemma d_compact : HasCompactSupport (fun y => a.test r s x y z) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=(1/2:ℝ)) (b:=(5/2:ℝ)))
    (fun y hy => by_contra fun h => hy (a.d_supp r s x z y h))

lemma d_smooth : ContDiff ℝ ∞ (fun y => a.test r s x y z) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  simpa using a.mixedBound.2.1 r s j 0 x z

def slice : 𝓢(ℝ,ℂ) := (a.d_compact r s x z).toSchwartzMap (a.d_smooth r s x z)

lemma slice_apply (y : ℝ) : a.slice r s x z y = a.test r s x y z := rfl

end Data

lemma osc_char [NeZero m] (h : (r*d).Coprime m) (u : ℤ) :
    osc u m r d = ZMod.stdAddChar ((u : ZMod m) * (↑(ZMod.unitOfCoprime (r*d) h)⁻¹ : ZMod m)) := by
  unfold osc BettinChandee.invVal
  change crossCuspExp _ = _
  rw [←stdAddChar_intCast_eq_e,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    ←ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime]

def strip (D : ℝ) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) :=
  ∑ d ∈ (Icc 1 ⌊3*D⌋₊).filter (fun d : ℕ => Nat.Coprime (r*d) m),
    f (d/D) * osc u m r d

def harmonic (D : ℝ) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :=
  if h : r.Coprime m ∧ m ≠ 0 then
    letI : NeZero m := ⟨h.2⟩
    ((D/(m:ℝ):ℝ):ℂ) * (𝓕 (f : ℝ → ℂ) ((j:ℝ)*D/m) *
      kloostermanSum m (j:ZMod m) ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod m) * u))
  else 0

lemma harmonic_of_coprime [NeZero m] (hr : r.Coprime m) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :
    harmonic D m r u f j =
    ((D/(m:ℝ):ℝ):ℂ) * (𝓕 (f : ℝ → ℂ) ((j:ℝ)*D/m) *
      kloostermanSum m (j:ZMod m) ((↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod m) * u)) :=
  dite_eq_left ⟨hr,NeZero.ne _⟩

lemma strip_group [NeZero m] (hr : r.Coprime m) (u : ℤ) (f : 𝓢(ℝ,ℂ)) :
    strip D m r u f =
      ∑ x : (ZMod m)ˣ, ZMod.stdAddChar
        ((↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod m) * (u:ZMod m) * (↑x⁻¹ : ZMod m)) *
        (∑ d ∈ (Icc 1 ⌊3*D⌋₊).filter (fun d : ℕ => (d : ZMod m) = ((1:ℕ) : ZMod m) * (x : ZMod m)),
          f ((d:ℝ)/D)) := by
  simp only [strip,Nat.coprime_mul_iff_left,and_iff_right hr]
  rw [←sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod m)ˣ))
    (g := fun d => if h : d.Coprime m then ZMod.unitOfCoprime d h else 1)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  have he : ((Icc 1 ⌊3*D⌋₊).filter (fun d : ℕ => d.Coprime m)).filter
        (fun d => (if h : d.Coprime m then ZMod.unitOfCoprime d h else 1) = x) =
      (Icc 1 ⌊3*D⌋₊).filter (fun d : ℕ => (d : ZMod m) = ((1:ℕ) : ZMod m) * (x : ZMod m)) := by
    ext d
    simp only [mem_filter,Nat.cast_one,one_mul]
    constructor
    · rintro ⟨⟨hi,hd⟩,hu⟩
      rw [dite_eq_left hd] at hu
      exact ⟨hi,by rw [←hu,ZMod.coe_unitOfCoprime]⟩
    · rintro ⟨hi,hx⟩
      have hd := (ZMod.isUnit_iff_coprime d m).mp (hx ▸ x.isUnit)
      refine ⟨⟨hi,hd⟩,?_⟩
      rw [dite_eq_left hd]
      exact Units.ext hx
  rw [he]
  refine sum_congr rfl fun d hd => ?_
  have hx : (d:ZMod m) = (x:ZMod m) := by simpa using (mem_filter.mp hd).2
  have hrd := hr.mul_left ((ZMod.isUnit_iff_coprime d m).mp (hx ▸ x.isUnit))
  have hu : ZMod.unitOfCoprime (r*d) hrd = ZMod.unitOfCoprime r hr * x := by
    ext; simp [ZMod.coe_unitOfCoprime,hx]
  rw [osc_char hrd,hu,mul_inv_rev,Units.val_mul,mul_comm]
  congr 2
  ring

lemma strip_poisson (hD : 0 < D) (hm : 1 ≤ m) (r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ))
    (hf : ∀ y, y ∉ Set.Icc (1/2:ℝ) (5/2) → f y = 0) :
    strip D m r u f = ∑' j : ℤ, harmonic D m r u f j := by
  let : NeZero m := ⟨by omega⟩
  by_cases hr : r.Coprime m
  · rw [strip_group hr]
    have hceil : ⌊3*D⌋₊ ≤ ⌈3*D⌉₊ := Nat.floor_le_ceil _
    let M : ZMod m := (↑(ZMod.unitOfCoprime r hr)⁻¹ : ZMod m) * u
    refine Eq.trans ?_ ((poisson_kloosterman_shifted f hf hD hm (le_refl ⌈3*D⌉₊) 1 M).trans ?_)
    · apply sum_congr rfl
      intro x _
      apply congrArg (ZMod.stdAddChar (M * (↑x⁻¹ : ZMod m)) * ·)
      refine sum_subset (filter_subset_filter _ (Icc_subset_Icc_right hceil)) fun d hd hn => ?_
      have ht := (mem_filter.mp hd)
      have hn' : ⌊3*D⌋₊ < d := lt_of_not_ge
        (fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ht.1).1,h⟩,ht.2⟩))
      exact hf _ (fun h => by linarith only [Nat.lt_of_floor_lt hn',hD,(div_le_iff₀ hD).mp h.2])
    · rw [←tsum_mul_left]
      apply tsum_congr
      intro j
      rw [harmonic_of_coprime hr,Nat.cast_one,one_mul]
  · simp only [strip,Nat.coprime_mul_iff_left,hr,false_and,filter_false,sum_empty,
      harmonic,dite_false,tsum_zero]

end WattSum
end

/-! ### Frequencies -/

/-! Absolute convergence permits the same frequency index throughout the box. -/

noncomputable section
namespace WattSum
open Finset WattEnergy Goldbach.Dyadic2k.HighModulus
open scoped Classical SchwartzMap FourierTransform

variable {B : ℕ → ℝ} {D : ℝ} {m n r s : ℕ}

lemma harmonic_sum (hD : 0 < D) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) :
    Summable (harmonic D m r u f) := by
  by_cases h : r.Coprime m ∧ m ≠ 0
  · let : NeZero m := ⟨h.2⟩
    let w : ZMod m := (↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod m) * u
    let L := (m:ℝ)/D
    have hL : 0 < L := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2)) hD
    have hh := (summable_schwartz_fourier_scaled f hL).norm
    let H := ∑ z : ZMod m, ‖kloostermanSum m z w‖
    refine Summable.of_norm_bounded (hh.mul_right H) fun j => ?_
    have h1 : ‖kloostermanSum m (j:ZMod m) w‖ ≤ H :=
      single_le_sum (f:=fun z => ‖kloostermanSum m z w‖) (fun _ _ => norm_nonneg _) (mem_univ _)
    unfold L
    rw [harmonic_of_coprime h.1,←mul_assoc,norm_mul,inv_div,div_div_eq_mul_div]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  · unfold harmonic
    simp only [dite_eq_right h]
    exact summable_zero

lemma harmonic_vanish (D : ℝ) (m r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (hf : ∀ y, f y = 0) (j : ℤ) :
    harmonic D m r u f j = 0 := by
  have he : (f:ℝ → ℂ) = 0 := funext hf
  unfold harmonic
  split
  · simp [he,Real.fourier_eq]
  · rfl

namespace Box
variable (p : Box)

def term (a : Data B) (n r s c : ℕ) (j : ℤ) :=
  harmonic p.D (s*c) r (a.sign*n)
    (a.slice r s (n/p.N) (c/p.C)) j

def column (a : Data B) (j : ℤ) : Coef :=
  fun n r s => ∑ c ∈ Icc 1 ⌊3*p.C⌋₊, p.term a n r s c j

def pair (a : Data B) (w : Table) (z : Coef) :=
  ∑ n ∈ small p.nLen, ∑ r ∈ band p.R, ∑ s ∈ band p.S, p.coeff a w n r s * z n r s

def dual (a : Data B) (w : Table) (j : ℤ) := p.pair a w (p.column a j)
def nonzero (a : Data B) (w : Table) := ∑' j : ℤ, if j = 0 then 0 else p.dual a w j

lemma col_sum (a : Data B) (n r s : ℕ) :
    Summable (fun j => p.column a j n r s) :=
  summable_sum fun _ _ => harmonic_sum p.dp _ _ _ _

lemma col_total (a : Data B) (n r : ℕ) (hs : s ∈ band p.S) :
    HasSum (fun j => p.column a j n r s) (p.inner a n r s) := by
  have hs₁ := (mem_Icc.mp (band_sub _ hs)).1
  suffices he : (∑' j : ℤ, p.column a j n r s) = p.inner a n r s by
    rw [←he]
    exact (p.col_sum a n r s).hasSum
  unfold column inner term
  rw [Summable.tsum_finsetSum (fun c _ => harmonic_sum p.dp (s*c) r (a.sign*n)
    (a.slice r s (n/p.N) (c/p.C)))]
  refine sum_congr rfl fun c hc => ?_
  have hm : 1 ≤ s*c := Nat.mul_pos hs₁ (mem_Icc.mp hc).1
  exact (strip_poisson p.dp hm r (a.sign*n) (a.slice r s (n/p.N) (c/p.C))
    (a.d_supp r s (n/p.N) (c/p.C))).symm

lemma dual_total (a : Data B) (w : Table) :
    HasSum (p.dual a w) (p.form a w) := by
  rw [p.form_eq]
  exact hasSum_sum fun n _ => hasSum_sum fun r _ => hasSum_sum fun s hs =>
    (p.col_total a n r hs).mul_left _

theorem split_form (a : Data B) (w : Table) :
    p.form a w = p.dual a w 0 + p.nonzero a w :=
  (p.dual_total a w).tsum_eq.symm.trans ((p.dual_total a w).summable.tsum_eq_add_tsum_ite 0)

lemma term_outside (a : Data B) {c : ℕ} (hc : (c:ℝ) ≤ p.cLen/4) (n r s : ℕ) (j : ℤ) :
    p.term a n r s c j = 0 := by
  apply harmonic_vanish
  intro y
  rw [Data.slice_apply]
  apply a.ht
  right; right; right; right; left
  rw [div_lt_iff₀ p.cp]
  unfold cLen at hc
  linarith [p.cp]

lemma col_active (a : Data B) (j : ℤ) (n r s : ℕ) :
    p.column a j n r s = ∑ c ∈ active 1 0 p.cLen, p.term a n r s c j := by
  have he : residue 1 0 p.cLen = Icc 1 ⌊3*p.C⌋₊ := by
    simp only [residue,cLen,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Nat.mod_one,filter_true]
  rw [column,active,he]
  symm
  refine sum_subset (filter_subset ..) fun c hc h => ?_
  exact p.term_outside a (le_of_not_gt fun hh => h (mem_filter.mpr ⟨hc,hh⟩)) n r s j

end Box
end WattSum
end

/-! ### GeometricTerm -/

/-! Identifying the individual Poisson terms with the geometric side. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory Filter Goldbach.Dyadic2k.HighModulus WattSpec
open scoped FourierTransform SchwartzMap

variable {B : ℕ → ℝ} {m n q r s c : ℕ} {σ : ℤ}
def ys := Set.Icc (1/2:ℝ) (5/2)

lemma sign_move [NeZero q] (hσ : |σ| = 1) (v : ZMod q) (k : ℤ) :
    kloostermanSum q (↑(σ*m:ℤ)) (v * ↑(k*n:ℤ)) =
      kloostermanSum q m (v * ((↑(σ*k:ℤ) : ZMod q)*n)) := by
  rcases eq_or_eq_neg_of_abs_eq (hσ.trans (abs_one : |(1:ℤ)| = 1).symm) with h|h
  · simp [h]
  · have h' := kloostermanSum_transfer_unit q m (v * (k*n)) (-1 : (ZMod q)ˣ)
    simpa [h] using h'.symm

namespace Box
variable (p : Box)

def tone (σ : ℤ) (s m : ℕ) (y : ℝ) := -((σ:ℝ)*m)*p.D*y/(s*p.C)
def leftWave (σ : ℤ) (s : ℕ) (y : ℝ) (m : ℕ) := twist (p.tone σ s m y)
def rightWave (a : Data B) (r s : ℕ) (y : ℝ) (n : ℕ) := a.zLog r s (n/p.N) y

lemma tone_exact (hc : 0 < c) (σ : ℤ) (s m : ℕ) (y : ℝ) :
    p.tone σ s m y * Real.exp (-coord p.C c) = -((↑(σ*m:ℤ):ℝ)*p.D/(↑(s*c:ℕ):ℝ))*y := by
  rw [Real.exp_neg,exp_coord p.cp hc,tone]
  push_cast
  have := p.cp
  by_cases hs : s = 0
  · simp [hs]
  · field_simp

lemma wave_exact (a : Data B) (hc : 0 < c) (σ : ℤ) (s m r n : ℕ) (y : ℝ) :
    p.leftWave σ s y m (-coord p.C c) * p.rightWave a r s y n (coord p.C c) =
      wave (-((↑(σ*m:ℤ):ℝ)*p.D/(↑(s*c:ℕ):ℝ))*y) * a.test r s (n/p.N) y (c/p.C) := by
  by_cases h : p.rightWave a r s y n (coord p.C c) = 0
  · rw [rightWave,Data.zLog,exp_coord p.cp hc] at h
    rw [rightWave,Data.zLog,exp_coord p.cp hc,h,mul_zero,mul_zero]
  have hh : |coord p.C c| ≤ 2 := a.zLog_active _ _ _ _ h
  rw [leftWave,twist,cut_one (by rw [abs_neg]; linarith),one_mul,p.tone_exact hc,
    rightWave,Data.zLog,exp_coord p.cp hc]

lemma slice_hat (a : Data B) (hc : 0 < c) (σ : ℤ) (s m r n : ℕ) :
    𝓕 (a.slice r s (n/p.N) (c/p.C) : ℝ → ℂ) ((↑(σ*m:ℤ):ℝ)*p.D/(↑(s*c:ℕ):ℝ)) =
      ∫ y in ys, p.leftWave σ s y m (-coord p.C c) *
        p.rightWave a r s y n (coord p.C c) := by
  rw [Real.fourier_eq',setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul,Data.slice_apply,p.wave_exact a hc,RCLike.inner_apply,conj_trivial,wave]
    apply congrArg (fun z : ℂ => z * a.test r s (n/p.N) y (c/p.C))
    apply congrArg Complex.exp
    push_cast
    ring
  · intro y hy
    rw [p.wave_exact a hc,a.d_supp _ _ _ _ _ hy,mul_zero]

lemma term_exact (a : Data B) (hr : 0 < r) (hc : 0 < c) (hσ : |σ| = 1) (s m n : ℕ) :
    p.term a n r s c (σ*m) =
      ((p.D*Real.sqrt r:ℝ):ℂ) * (WattSpec.kernel r s c (σ*a.sign) m n *
        ∫ y in ys, p.leftWave σ s y m (-coord p.C c) *
          p.rightWave a r s y n (coord p.C c)) := by
  unfold term harmonic WattSpec.kernel BilateralLocal.geomTerm
  split
  next h =>
    let _ : NeZero (s*c) := ⟨h.2⟩
    dsimp only
    rw [p.slice_hat a hc,sign_move hσ]
    push_cast
    have hp : (Real.sqrt (r:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hs : 0 < s := Nat.pos_of_ne_zero fun hs => h.2 (by simp [hs])
    field_simp
  · rw [zero_mul,mul_zero]

lemma col_span (a : Data B) (j : ℤ) (n r s : ℕ) :
    p.column a j n r s = ∑ c ∈ spanC p.C, p.term a n r s c j := by
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.floor_mono ?_)) ?_
  · rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 10]) p.cp.le
  intro c hc h
  have h' : 3*p.C < c := lt_of_not_ge fun hh => h (mem_Icc.mpr ⟨(mem_Icc.mp hc).1,Nat.le_floor hh⟩)
  apply harmonic_vanish
  intro y
  rw [Data.slice_apply]
  apply a.ht
  right; right; right; right; right
  rw [lt_div_iff₀ p.cp]
  linarith [p.cp]

lemma wave_continuous (a : Data B) (σ : ℤ) (r s m n : ℕ) (x : ℝ) :
    Continuous (fun y => p.leftWave σ s y m (-x) * p.rightWave a r s y n x) := by
  have h : Continuous (fun y => p.tone σ s m y * Real.exp (-x)) := by
    unfold tone
    fun_prop
  exact (continuous_const.mul (smooth_wave.continuous.comp h)).mul
    (a.d_smooth r s (n/p.N) (Real.exp x)).continuous

end Box
end WattSum
end

/-! ### Fractions -/

/-! Relating the two normalizations of the geometric side term by term. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate Topology

variable {r s q m n c : ℕ} {ε : ℤ} {Y : ℝ}

lemma signed_abs (hε : |ε| = 1) (m : ℕ) : (ε*m).natAbs = m := by
  rcases eq_or_eq_neg_of_abs_eq (hε.trans (abs_one : |(1:ℤ)| = 1).symm) with h|h <;> simp [h]

lemma mixed_cop (z : MixedModulus r s) : r.Coprime (s*z.val) := by
  simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp z.property.2

set_option maxHeartbeats 900000 in
lemma mixed_klo (z : MixedModulus r s) (hε : |ε| = 1) (m n : ℕ) :
    star (mixedKloostermanSum z (ε*m) n) =
      Goldbach.Dyadic2k.HighModulus.kloostermanSum (s*z.val) m
        ((↑(ZMod.unitOfCoprime r (mixed_cop z))⁻¹ : ZMod (s*z.val)) * ((ε:ZMod (s*z.val))*n)) := by
  rw [star_mixedKloostermanSum]
  have h : ZMod.unitOfIsCoprime (r:ℤ) z.property.2 =
      ZMod.unitOfCoprime r (mixed_cop z) := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime,ZMod.coe_unitOfIsCoprime,Int.cast_natCast]
  let u := (ZMod.unitOfCoprime r (mixed_cop z))⁻¹
  unfold mixedKloostermanSum
  rw [h]
  change Goldbach.Dyadic2k.HighModulus.kloostermanSum (s*z.val) (↑(n:ℤ))
    (↑((ε*(m:ℤ)) * ((u : ZMod (s*z.val)).val : ℤ))) = _
  rw [Int.cast_natCast,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    mul_comm _ (u : ZMod (s*z.val)),kloostermanSum_transfer_unit,kloostermanSum_swap_args]
  have he := WattSum.sign_move (m:=m) (n:=n) hε (u : ZMod (s*z.val)) 1
  rw [one_mul,mul_one,Int.cast_natCast] at he
  exact he

lemma mixed_arg (z : MixedModulus r s) (hε : |ε| = 1) (m n : ℕ) :
    mixedPhysicalArgument (n:ℤ) (ε*m) z =
      4*Real.pi*Real.sqrt ((m:ℝ)*n) / ((↑(s*z.val:ℕ):ℝ)*Real.sqrt r) := by
  rw [mixedPhysicalArgument,signed_abs hε,Int.natAbs_natCast,mixedRealModulus,
    mul_comm (n:ℝ),mul_comm (Real.sqrt (r:ℝ))]

lemma mixed_term (z : MixedModulus r s) (hε : |ε| = 1) (m n : ℕ) (φ : ℝ → ℂ) :
    star (mixedKloostermanSum z (ε*m) n) *
        ((1/mixedRealModulus z) • φ (mixedPhysicalArgument n (ε*m) z)) =
      geomTerm r s z.val ε φ m n := by
  rw [geomTerm,dite_eq_left (show r.Coprime (s*z.val) ∧ s*z.val ≠ 0 from
    ⟨mixed_cop z,z.property.1.ne'⟩),mixed_arg z hε,mixed_klo z hε,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_one,mixedRealModulus,mul_comm (Real.sqrt (r:ℝ))]
  dsimp only
  ring

lemma ordinary_arg (z : Modulus s) (hε : |ε| = 1) (m n : ℕ) :
    ordinaryPhysicalArgument (n:ℤ) (ε*m) z =
      4*Real.pi*Real.sqrt ((m:ℝ)*n) / (z.val:ℝ) := by
  rw [ordinaryPhysicalArgument,signed_abs hε,Int.natAbs_natCast,mul_comm (n:ℝ)]

lemma ordinary_klo (q : ℕ) [NeZero q] (hε : |ε| = 1) (m n : ℕ) :
    conj (Kloosterman.sum q ((n:ℤ):ZMod q) ((ε*(m:ℤ):ℤ):ZMod q)) =
      Goldbach.Dyadic2k.HighModulus.kloostermanSum q m
        ((↑(ZMod.unitOfCoprime 1 (Nat.coprime_one_left q))⁻¹ : ZMod q) * ((ε:ZMod q)*n)) := by
  change star (MaassPoincare.kloostermanSum q n (ε*m)) = _
  rw [star_kloostermanSum]
  change Goldbach.Dyadic2k.HighModulus.kloostermanSum q (↑(n:ℤ)) (↑(ε*(m:ℤ):ℤ)) = _
  rw [←ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime,Nat.cast_one,ZMod.inv_one,Int.cast_natCast,
    kloostermanSum_swap_args]
  have he := WattSum.sign_move (m:=m) (n:=n) hε (1:ZMod q) 1
  rw [one_mul,mul_one,one_mul (n:ℤ),Int.cast_natCast] at he
  exact he

lemma ordinary_term (z : Modulus s) (hε : |ε| = 1) (m n : ℕ) (φ : ℝ → ℂ) :
    conj (Kloosterman.sum z.val ((n:ℤ):ZMod z.val) ((ε*(m:ℤ):ℤ):ZMod z.val)) *
        ((1/(z.val:ℝ)) • φ (ordinaryPhysicalArgument n (ε*m) z)) =
      geomTerm 1 s (z.val/s) ε φ m n := by
  obtain ⟨c,hc⟩ := z.property.2
  have hs : 0 < s := Nat.pos_of_dvd_of_pos z.property.2 z.property.1
  have hz : z.val/s = c := by rw [hc,Nat.mul_div_cancel_left c hs]
  have hq : 0 < s*c := hc ▸ z.property.1
  have eq : z = (⟨s*c,hq,dvd_mul_right _ _⟩ : Modulus s) := Subtype.ext hc
  rw [ordinary_arg z hε,ordinary_klo z.val hε,hz,eq]
  unfold geomTerm
  rw [dite_eq_left (show Nat.Coprime 1 (s*c) ∧ s*c ≠ 0 from
    ⟨Nat.coprime_one_left _,hq.ne'⟩)]
  dsimp only
  rw [Nat.cast_one,Real.sqrt_one,mul_one,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  ring

end WattMean
end

/-! ### Physical -/

/-! Passing from a finite list of physical moduli to the series over c. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight Finset
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate Topology

variable {r s q m n c : ℕ} {ε : ℤ} {Y : ℝ}

theorem physical_mixed (hr : 0 < r) (hs : 0 < s) (hε : |ε| = 1)
    (hn : (n:ℤ) ≠ 0) (hm : ε*(m:ℤ) ≠ 0) (g : LogTest Y) (hy : 0 < Y) :
    mixedPhysicalGeometricSum hr hs hn hm (div_pos (Real.exp_pos (-10)) hy) g.physical =
      geom r s ε g.physical m n := by
  let hl := div_pos (Real.exp_pos (-10)) hy
  let Z := mixedPhysicalModuli hr hs hn hm hl
  unfold mixedPhysicalGeometricSum geom
  rw [tsum_eq_sum (s:=Z.image (fun z : MixedModulus r s => z.val))]
  · have inj : Set.InjOn (fun z : MixedModulus r s => z.val) Z :=
      fun _ _ _ _ h => Subtype.ext h
    rw [sum_image inj]
    exact sum_congr rfl fun z hz => mixed_term z hε m n _
  intro c hc
  rw [geomTerm]
  split
  next h =>
    dsimp only
    have hc' : g.physical (4*Real.pi*Real.sqrt ((m:ℝ)*n) / ((↑(s*c:ℕ):ℝ)*Real.sqrt r)) = 0 := by
      by_contra hnz
      let z : MixedModulus r s := ⟨c,Nat.pos_of_ne_zero h.2,
        Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using h.1)⟩
      have hz : z ∈ Z := by
        unfold Z
        rw [mem_mixedPhysicalModuli_iff,mixed_arg z hε]
        exact (logTest_physical_support g hy hnz).1
      exact hc (mem_image.mpr ⟨z,hz,rfl⟩)
    rw [hc',zero_mul,zero_div]
  · rfl

theorem physical_ordinary (hs : 0 < s) (hε : |ε| = 1)
    (hn : (n:ℤ) ≠ 0) (hm : ε*(m:ℤ) ≠ 0) (g : LogTest Y) (hy : 0 < Y) :
    ordinaryPhysicalGeometricSum s hn hm (div_pos (Real.exp_pos (-10)) hy) g.physical =
      geom 1 s ε g.physical m n := by
  let hl := div_pos (Real.exp_pos (-10)) hy
  let Z := ordinaryPhysicalModuli s hn hm hl
  unfold ordinaryPhysicalGeometricSum geom
  rw [tsum_eq_sum (s:=Z.image (fun z => z.val/s))]
  · have inj : Set.InjOn (fun z : Modulus s => z.val/s) Z := by
      intro z hz w hw h
      apply Subtype.ext
      simpa only [Nat.mul_div_cancel' z.property.2,Nat.mul_div_cancel' w.property.2]
        using congrArg (fun k => s*k) h
    rw [sum_image inj]
    exact sum_congr rfl fun z hz => ordinary_term z hε m n _
  intro c hc
  rw [geomTerm]
  split
  next h =>
    dsimp only
    rw [Nat.cast_one,Real.sqrt_one,mul_one]
    have hc' : g.physical (4*Real.pi*Real.sqrt ((m:ℝ)*n) / (↑(s*c:ℕ):ℝ)) = 0 := by
      by_contra hnz
      let z : Modulus s := ⟨s*c,Nat.pos_of_ne_zero h.2,dvd_mul_right _ _⟩
      have hz : z ∈ Z := by
        unfold Z
        rw [mem_ordinaryPhysicalModuli_iff,ordinary_arg z hε]
        exact (logTest_physical_support g hy hnz).1
      exact hc (mem_image.mpr ⟨z,hz,Nat.mul_div_cancel_left c hs⟩)
    rw [hc',zero_mul,zero_div]
  · rfl

end WattMean
end

/-! ### Signed -/

/-! The same positive-frequency quadratic price applies to both signs. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight Finset
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate Topology

variable {r s q m n M N : ℕ} {I J : Finset ℕ} {Y P Q A B : ℝ}

def backwards (I : Finset ℕ) : Finset ℤ := (natCarrier I).image (fun n => -n)
def backwardsCoeff (a : ℕ → ℂ) (n : ℤ) := star (natCoefficient a (-n))

lemma positive_at (hi : ∀ m ∈ I, 0 < m) : ∀ m ∈ natCarrier I, 0 < m := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  change 0 < (m:ℤ)
  exact_mod_cast hi m hm

lemma negative_at (hi : ∀ m ∈ I, 0 < m) : ∀ m ∈ backwards I, m < 0 := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  exact neg_lt_zero.mpr (positive_at hi m hm)

lemma backwards_length (hi : ∀ m ∈ I, (m:ℝ) ≤ 2*P) :
    ∀ m ∈ backwards I, (m.natAbs:ℝ) ≤ 2*P := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  rw [Int.natAbs_neg]
  exact natCarrier_length I hi m hm

lemma backwards_sum (I : Finset ℕ) {E : Type*} [AddCommMonoid E] (f : ℤ → E) :
    ∑ m ∈ backwards I, f m = ∑ m ∈ I, f (-(m:ℤ)) := by
  rw [backwards,sum_image (fun _ _ _ _ h => neg_injective h)]
  exact natCarrier_sum I (fun n => f (-n))

lemma backwards_price (hq : 0 < q) (P A : ℝ) (a : ℕ → ℂ) (hi : ∀ m ∈ I, 0 < m) :
    cost hq P A (backwards I) (backwardsCoeff a) (fun m h => (negative_at hi m h).ne) =
      price hq P A I a hi := by
  rw [price,cost,cost,backwards_sum,natCoefficient_energy,MellinBudget.surfaceMass_negate hq A
    (natCarrier I) (natCoefficient a) (natCarrier_nonzero I hi)]
  simp only [backwardsCoeff,natCoefficient,neg_neg,Int.toNat_natCast,norm_star,backwards]
  rfl

lemma sum_attach {E : Type*} [AddCommMonoid E] {α β : Type} (S : Finset α) (T : Finset β)
    (f : α → β → E) :
    ∑ m : S, ∑ n : T, f m n = ∑ m ∈ S, ∑ n ∈ T, f m n := by
  rw [Finset.sum_coe_sort S (fun m => ∑ n : T, f m n)]
  exact sum_congr rfl fun m _ => Finset.sum_coe_sort T (fun n => f m n)

def raw (r s : ℕ) (ε : ℤ) (φ : ℝ → ℂ) (I J : Finset ℕ) (a b : ℕ → ℂ) :=
  ∑ m ∈ I, ∑ n ∈ J, conj (a m) * b n * geom r s ε φ m n

lemma sum_pos (r s : ℕ) (φ : ℝ → ℂ)
    (I J : Finset ℕ) (a b : ℕ → ℂ) :
    ∑ m : I, ∑ n : J, star (a m) * b n * geom r s 1 φ m n =
      raw r s 1 φ I J a b := by
  exact sum_attach I J (fun m n => conj (a m) * b n * geom r s 1 φ m n)

lemma sum_neg (r s : ℕ) (φ : ℝ → ℂ) (I J : Finset ℕ) (a b : ℕ → ℂ) :
    ∑ m : backwards I, ∑ n : natCarrier J,
      star (conj (backwardsCoeff a m)) * natCoefficient b n *
        geom r s (-1) φ m.val.natAbs n.val.natAbs =
      raw r s (-1) φ I J a b := by
  let f (m n : ℤ) := star (conj (backwardsCoeff a m)) * natCoefficient b n *
    geom r s (-1) φ m.natAbs n.natAbs
  rw [sum_attach (backwards I) (natCarrier J) f,backwards_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [natCarrier_sum]
  simp only [f,backwardsCoeff,natCoefficient,neg_neg,Int.toNat_natCast,Int.natAbs_neg,
    Int.natAbs_natCast,starRingEnd_apply,star_star]

end WattMean
end

/-! ### Raw -/

/-! Applying the weighted estimate to the Kloosterman matrix at arbitrary
coprime r,s with either sign. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight Finset
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate Topology

variable {r s q m n M N : ℕ} {I J : Finset ℕ} {Y P Q A B : ℝ}

lemma abs_pos_coe {n : ℤ} (hn : 0 < n) : (n.natAbs:ℤ) = n :=
  Int.natCast_natAbs n |>.trans (abs_of_pos hn)

lemma abs_neg_coe {m : ℤ} (hm : m < 0) : (-1:ℤ)*(m.natAbs:ℤ) = m := by
  rw [Int.natCast_natAbs,abs_of_neg hm]
  ring

set_option maxHeartbeats 900000 in
lemma raw_mixed_pos (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw r s 1 g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < r) hs) P A I (fun m => conj (a m)) hi) *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < r) hs) Q B J (fun n => conj (b n)) hj) := by
  have h := positive_mixed hr hs hrs hP hQ hA hB I J
    (fun m => conj (a m)) b hi hj hip hjq g hy
  simp only [Complex.conj_conj] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [←sum_pos]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  congr 1
  have hm : (1:ℤ)*(m.val:ℤ) ≠ 0 := by simpa using (hi m m.property).ne'
  have hn : (n.val:ℤ) ≠ 0 := by exact_mod_cast (hj n n.property).ne'
  have hh := physical_mixed (by omega : 0 < r) hs (abs_one : |(1:ℤ)| = 1)
    hn hm g (zero_lt_one.trans_le hy)
  simpa only [one_mul] using hh.symm

set_option maxHeartbeats 900000 in
lemma raw_mixed_neg (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw r s (-1) g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < r) hs) P A I a hi) *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < r) hs) Q B J (fun n => conj (b n)) hj) := by
  have h := negative_mixed hr hs hrs hP hQ hA hB (backwards I) (natCarrier J)
    (backwardsCoeff a) (natCoefficient b) (negative_at hi) (positive_at hj)
    (backwards_length hip) (natCarrier_length J hjq) g hy
  rw [backwards_price _ _ _ _ hi] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [←sum_neg]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  congr 1
  have hn := positive_at hj n n.property
  have hm := negative_at hi m m.property
  have hh := physical_mixed (by omega : 0 < r) hs (show |(-1:ℤ)| = 1 by norm_num)
    (show (n.val.natAbs:ℤ) ≠ 0 by rw [abs_pos_coe hn]; exact hn.ne')
    (show (-1:ℤ)*(m.val.natAbs:ℤ) ≠ 0 by rw [abs_neg_coe hm]; exact hm.ne)
    g (zero_lt_one.trans_le hy)
  simpa only [abs_pos_coe hn,abs_neg_coe hm] using hh.symm

set_option maxHeartbeats 900000 in
lemma raw_ordinary_pos (hs : 0 < s)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw 1 s 1 g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price hs P A I (fun m => conj (a m)) hi) *
      Real.sqrt (price hs Q B J (fun n => conj (b n)) hj) := by
  have h := positive_ordinary hs hP hQ hA hB I J
    (fun m => conj (a m)) b hi hj hip hjq g hy
  simp only [Complex.conj_conj] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [←sum_pos]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  congr 1
  have hm : (1:ℤ)*(m.val:ℤ) ≠ 0 := by simpa using (hi m m.property).ne'
  have hn : (n.val:ℤ) ≠ 0 := by exact_mod_cast (hj n n.property).ne'
  have hh := physical_ordinary hs (abs_one : |(1:ℤ)| = 1)
    hn hm g (zero_lt_one.trans_le hy)
  simpa only [one_mul] using hh.symm

set_option maxHeartbeats 900000 in
lemma raw_ordinary_neg (hs : 0 < s)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw 1 s (-1) g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price hs P A I a hi) *
      Real.sqrt (price hs Q B J (fun n => conj (b n)) hj) := by
  have h := negative_ordinary hs hP hQ hA hB (backwards I) (natCarrier J)
    (backwardsCoeff a) (natCoefficient b) (negative_at hi) (positive_at hj)
    (backwards_length hip) (natCarrier_length J hjq) g hy
  rw [backwards_price _ _ _ _ hi] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [←sum_neg]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  congr 1
  have hn := positive_at hj n n.property
  have hm := negative_at hi m m.property
  have hh := physical_ordinary hs (show |(-1:ℤ)| = 1 by norm_num)
    (show (n.val.natAbs:ℤ) ≠ 0 by rw [abs_pos_coe hn]; exact hn.ne')
    (show (-1:ℤ)*(m.val.natAbs:ℤ) ≠ 0 by rw [abs_neg_coe hm]; exact hm.ne)
    g (zero_lt_one.trans_le hy)
  simpa only [abs_pos_coe hn,abs_neg_coe hm] using hh.symm


def face (ε : ℤ) (a : ℕ → ℂ) : ℕ → ℂ :=
  if ε = 1 then fun m => conj (a m) else a

theorem raw_bound (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {ε : ℤ} (he : |ε| = 1)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖raw r s ε g.physical I J a b‖ ≤ barrier g A B *
      Real.sqrt (price (Nat.mul_pos hr hs) P A I (face ε a) hi) *
      Real.sqrt (price (Nat.mul_pos hr hs) Q B J (fun n => conj (b n)) hj) := by
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp he with rfl|rfl
  · rw [face,ite_eq_left rfl]
    rcases eq_or_lt_of_le (show 1 ≤ r from hr) with h|h
    · subst r
      simpa only [Nat.one_mul] using raw_ordinary_pos hs hP hQ hA hB a b hi hj hip hjq g hy
    exact raw_mixed_pos h hs hrs hP hQ hA hB a b hi hj hip hjq g hy
  · rw [face,ite_eq_right (by norm_num : (-1:ℤ) ≠ 1)]
    rcases eq_or_lt_of_le (show 1 ≤ r from hr) with h|h
    · subst r
      simpa only [Nat.one_mul] using raw_ordinary_neg hs hP hQ hA hB a b hi hj hip hjq g hy
    exact raw_mixed_neg h hs hrs hP hQ hA hB a b hi hj hip hjq g hy

end WattMean
end
