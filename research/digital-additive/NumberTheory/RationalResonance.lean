import Mathlib

/-!
# A resonance that survives parity averaging

Missing one residue class forces a large nonzero Fourier coefficient. In a prime
window starting above three, the frequency 1/3 remains visible even after parity
averaging. Integrating a short interval about this frequency gives a fourth-moment
lower bound and limits how strong an absolute energy estimate can be.

Selected from the digital central representations proof at commit d572a0651c84.
-/

namespace DigitalCentralArchive.RationalResonance

noncomputable section
open scoped Classical

-- Even moments of a signed digit sum are bounded by those of the full digit sum.
-- This is the orthogonality step used in Cumberbatch, arXiv:2402.07921, §4.
noncomputable def phase (z : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (z : ℂ) * (x : ℂ) * Complex.I)

private theorem phase_add (z w : ℤ) (x : ℝ) :
    phase (z+w) x = phase z x * phase w x := by
  unfold phase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem continuous_phase (z : ℤ) : Continuous (phase z) := by
  unfold phase
  fun_prop

-- Average the prime kernel over all translates a/Q before estimating its sign.
-- At scaled offset x only frequencies divisible by Q survive.
noncomputable def packetAverage (Q : ℕ) [NeZero Q] (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ a : ZMod Q, g ((x + a.val) / (Q : ℝ))) / Q

noncomputable def packetCos (z : ℤ) (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (z : ℝ) * x)

private theorem packetCos_eq_re (z : ℤ) (x : ℝ) : packetCos z x = (phase z x).re := by
  rw [phase, show 2 * (Real.pi : ℂ) * (z : ℂ) * (x : ℂ) * Complex.I =
    (((2 * Real.pi * (z : ℝ) * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact (Complex.exp_ofReal_mul_I_re _).symm

private theorem packet_character (Q : ℕ) [NeZero Q] (z : ℤ) (x : ℝ) :
    packetAverage Q (packetCos z) x =
      if (Q : ℤ) ∣ z then packetCos (z / Q) x else 0 := by
  classical
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have orth : (∑ a : ZMod Q, ZMod.stdAddChar ((z : ZMod Q) * a)) =
      if (Q : ℤ) ∣ z then (Q : ℂ) else 0 := by
    by_cases hz : (Q : ℤ) ∣ z
    · simp [hz, (ZMod.intCast_zmod_eq_zero_iff_dvd z Q).mpr hz, ZMod.card]
    · rw [ite_eq_right hz]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q
        (fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z Q).mp h)))
  have mix (a : ZMod Q) : phase z ((x + a.val) / (Q : ℝ)) =
      phase z (x / Q) * ZMod.stdAddChar ((z : ZMod Q) * a) := by
    have hcast : ((z * (a.val : ℤ) : ℤ) : ZMod Q) = (z : ZMod Q) * a := by
      push_cast
      simp
    rw [← hcast, ZMod.stdAddChar_coe, phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold packetAverage
  simp_rw [packetCos_eq_re, mix]
  rw [← Complex.re_sum, ← Finset.mul_sum, orth]
  split_ifs with hz
  · have he : (z : ℝ) = (Q : ℝ) * ((z / Q : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hz).symm
    have heq : phase z (x / Q) = phase (z / Q) x := by
      unfold phase
      congr 1
      have hc : (z : ℂ) = (Q : ℂ) * ((z / Q : ℤ) : ℂ) := by exact_mod_cast he
      push_cast
      rw [hc]
      field_simp [show (Q : ℂ) ≠ 0 by exact_mod_cast NeZero.ne Q]
    rw [heq]
    simp [Complex.mul_re, hQ]
  · simp

noncomputable def oddWindow (v w : ℕ) : Finset ℕ :=
  (Finset.Icc v (v+w)).filter (fun p => p.Prime ∧ Odd p)

noncomputable def primeWave (P : Finset ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ P, phase p x

private theorem continuous_primeWave (P : Finset ℕ) : Continuous (primeWave P) :=
  continuous_finsetSum _ (fun p _ => continuous_phase p)

private theorem continuous_packetAverage (Q : ℕ) [NeZero Q] {g : ℝ → ℝ}
    (hg : Continuous g) : Continuous (packetAverage Q g) := by
  unfold packetAverage
  fun_prop

-- Average the folded representation function over shifts -J,...,J.
-- Its Fourier multiplier equals one at each rational center a/Q.
noncomputable def shiftMean (J : ℕ) (x : ℝ) : ℝ :=
  (∑ l ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), packetCos l x) / (2*(J : ℝ)+1)

private theorem norm_phase_one (z : ℤ) (x : ℝ) : ‖phase z x‖ = 1 := by
  unfold phase
  rw [show 2*(Real.pi : ℂ)*z*x*Complex.I =
    (((2*Real.pi*(z : ℝ)*x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_offset (z : ℤ) (x y : ℝ) :
    phase z (x+y) = phase z x * phase z y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_increment (z : ℤ) (y : ℝ) :
    ‖phase z y - 1‖ ≤ 2*Real.pi*|(z : ℝ)| *|y| := by
  unfold phase
  rw [show 2*(Real.pi : ℂ)*z*y*Complex.I =
    Complex.I * ((2*Real.pi*(z : ℝ)*y : ℝ) : ℂ) by push_cast; ring]
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    abs_of_nonneg Real.pi_pos.le] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(z : ℝ)*y))

private theorem wave_increment (P : Finset ℕ) (v w : ℕ) (hP : P ⊆ Finset.Icc v (v+w))
    (x y : ℝ) : ‖primeWave P (x+y) - phase v y * primeWave P x‖ ≤
      (P.card : ℝ)*(2*Real.pi*w*|y|) := by
  unfold primeWave
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P, 2*Real.pi*w*|y| := by
      apply Finset.sum_le_sum
      intro p hp
      have he : phase p (x+y) - phase v y*phase p x =
          phase p x * phase v y * (phase ((p : ℤ)-v) y-1) := by
        rw [phase_offset, mul_sub_one, mul_assoc, ← phase_add, add_sub_cancel]
        ring
      obtain ⟨hp₀,hp₁⟩ := Finset.mem_Icc.mp (hP hp)
      have hd : |(((p : ℤ)-v : ℤ) : ℝ)| ≤ w := by
        exact_mod_cast (abs_le.mpr (show -((w : ℤ)) ≤ (p : ℤ)-v ∧ (p : ℤ)-v ≤ w by omega))
      rw [he, norm_mul, norm_mul, norm_phase_one, norm_phase_one, one_mul, one_mul]
      apply (phase_increment _ _).trans
      gcongr
    _ = _ := by simp

private theorem sixth_center (P : Finset ℕ) (hP : ∀ p ∈ P, Odd p ∧ ¬ 3 ∣ p) :
    (P.card : ℝ)/2 ≤ ‖primeWave P (1/6)‖ := by
  have hw (p : ℕ) (hp : p ∈ P) : packetCos p (1/6) = 1/2 := by
    obtain ⟨⟨k,hk⟩,hthree⟩ := hP p hp
    have cases : (p : ℤ) = 6 * ((p / 6 : ℕ) : ℤ)+1 ∨
        (p : ℤ) = 6 * (((p / 6 : ℕ) : ℤ)+1)-1 := by omega
    unfold packetCos
    push_cast
    rcases cases with h | h
    · have he : 2*Real.pi*(p : ℝ)*(1/6) = Real.pi/3+ ((p / 6 : ℕ) : ℝ)*(2*Real.pi) := by
        have hh : (p : ℝ) = 6*((p / 6 : ℕ) : ℝ)+1 := by exact_mod_cast h
        rw [hh]; ring
      rw [he]
      simpa only [Int.cast_natCast] using
        (Real.cos_add_int_mul_two_pi (Real.pi/3) ((p/6 : ℕ) : ℤ)).trans Real.cos_pi_div_three
    · let a : ℤ := ((p / 6 : ℕ) : ℤ)+1
      have hh : (p : ℝ) = 6*(a : ℝ)-1 := by exact_mod_cast h
      rw [hh, show 2*Real.pi*(6*(a : ℝ)-1)*(1/6) =
          -(Real.pi/3)+(a : ℝ)*(2*Real.pi) by ring, Real.cos_add_int_mul_two_pi,
        Real.cos_neg, Real.cos_pi_div_three]
  have he : (primeWave P (1/6)).re = (P.card : ℝ)/2 := by
    unfold primeWave
    rw [Complex.re_sum]
    simp_rw [← packetCos_eq_re]
    rw [Finset.sum_congr rfl hw]
    simp
    ring
  exact he ▸ Complex.re_le_norm _

private theorem shiftMean_off_center (J : ℕ) (hJ : 0 < J) (x : ℝ)
    (hx₀ : 1/4 ≤ x) (hx₁ : x ≤ 1/2) : 1/3 ≤ 1-shiftMean J x := by
  let z := phase 1 x
  let I := Finset.Icc (-(J : ℤ)) (J : ℤ)
  let N := 2*J+1
  have hn : ‖z‖ = 1 := norm_phase_one _ _
  have hz : 1 ≤ ‖z-1‖ := by
    have hc : Real.cos (2*Real.pi*x) ≤ 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hx₁ Real.pi_pos.le])
        (by nlinarith [mul_le_mul_of_nonneg_left hx₀ Real.pi_pos.le])
    have hr : z.re ≤ 0 := by simpa [z, ← packetCos_eq_re, packetCos] using hc
    have hd := (neg_le_abs (z-1).re).trans (Complex.abs_re_le_norm (z-1))
    simp only [Complex.sub_re,Complex.one_re] at hd
    linarith
  have hpow (i : ℕ) : phase i x = z^i := by
    induction i with
    | zero => simp [phase]
    | succ i ih => rw [Nat.cast_succ, phase_add, ih, pow_succ]
  have hshift : ∑ l ∈ I, phase l x = phase (-(J : ℤ)) x * ∑ i ∈ Finset.range N, z^i := by
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_nbij' (fun i : ℕ => (i : ℤ)-J) (fun l : ℤ => (l+J).toNat)
    · intro i hi
      have h := Finset.mem_range.mp hi
      apply Finset.mem_Icc.mpr
      dsimp [N] at h
      omega
    · intro l hl
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hl
      apply Finset.mem_range.mpr
      dsimp [N]; omega
    · intro i _; omega
    · intro l hl; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hl; omega
    · intro i _
      rw [← hpow, ← phase_add, neg_add_eq_sub]
  have hg := congrArg (fun t : ℂ => ‖t‖) (geom_sum_mul z N)
  simp only [norm_mul] at hg
  have hu : ‖z^N-1‖ ≤ 2 := by
    have := norm_sub_le (z^N) (1 : ℂ)
    norm_num [norm_pow, hn] at this ⊢
    exact this
  have hsum : ‖∑ l ∈ I, phase l x‖ ≤ 2 := by
    rw [hshift,norm_mul,norm_phase_one,one_mul]
    calc
      _ ≤ ‖∑ i ∈ Finset.range N, z^i‖ * ‖z-1‖ :=
        le_mul_of_one_le_right (norm_nonneg _) hz
      _ = _ := hg
      _ ≤ _ := hu
  have hreal : ∑ l ∈ I, packetCos l x ≤ 2 := by
    simp_rw [packetCos_eq_re]
    rw [← Complex.re_sum]
    exact (Complex.re_le_norm _).trans hsum
  have hden : 0 < 2*(J : ℝ)+1 := by positivity
  suffices hh : shiftMean J x ≤ 2/3 by linarith
  apply (div_le_iff₀ hden).mpr
  have hj : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  exact hreal.trans (by linarith)

/-- The interval immediately to the right of frequency 1/3 already carries this much fourth-moment mass. -/
theorem third_peak_energy_lower (v w J : ℕ) (hv : 3 < v) (hw : 0 < w) (hJ : w ≤ J) :
    let P := oddWindow v w
    let r := 1/(24*(w : ℝ))
    let g := fun x => (1-shiftMean J x)^2 * packetAverage 2 (fun y => ‖primeWave P y‖^4) x
    let A := (P.card : ℝ)^4/(110592*(w : ℝ))
    (A ≤ ∫ x in (1/3 : ℝ)..(1/3+r), g x) ∧
      (A ≤ ∫ x in (-(1/2) : ℝ)..(1/2 : ℝ), g x) := by
  intro P r g A
  let N := (P.card : ℝ)
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r ≤ 1/24 := by dsimp [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hP : P ⊆ Finset.Icc v (v+w) := Finset.filter_subset _ _
  have h6 := sixth_center P (fun p hp => by
    obtain ⟨hi,hp',hodd⟩ := Finset.mem_filter.mp hp
    refine ⟨hodd,fun hd => ?_⟩
    have h := (Nat.dvd_prime hp').mp hd
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hi
    omega)
  have hpeak (x : ℝ) (hx : x ∈ Set.Icc (1/3 : ℝ) (1/3+r)) :
      N^4/4608 ≤ g x := by
    let y := (x-1/3)/2
    have hy : 0 ≤ y := by dsimp [y]; linarith [hx.1]
    have hrw : r*(w : ℝ) = 1/24 := by dsimp [r]; field_simp
    have hwy : (w : ℝ)*|y| ≤ 1/48 := by
      rw [abs_of_nonneg hy]
      dsimp [y]
      nlinarith [mul_le_mul_of_nonneg_right hx.2 (show 0 ≤ (w : ℝ) by positivity)]
    have herr := wave_increment P v w hP (1/6) y
    rw [show (1/6 : ℝ)+y = x/2 by dsimp [y]; ring] at herr
    have htriangle := norm_sub_norm_le (phase v y * primeWave P (1/6)) (primeWave P (x/2))
    rw [norm_mul, norm_phase_one, one_mul, norm_sub_rev] at htriangle
    have heps : 2*Real.pi*(w : ℝ)*|y| ≤ 1/4 := by
      nlinarith only [mul_le_mul_of_nonneg_left hwy (show 0 ≤ 2*Real.pi by positivity),
        Real.pi_lt_four]
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hf : N/4 ≤ ‖primeWave P (x/2)‖ := by
      change ‖_‖ ≤ N*_ at herr
      change N/2 ≤ _ at h6
      linarith only [htriangle,h6,herr,mul_le_mul_of_nonneg_left heps hN]
    have ha : (N/4)^4/2 ≤ packetAverage 2 (fun y => ‖primeWave P y‖^4) x := by
      change (N/4)^4/2 ≤ (∑ a : ZMod 2, ‖primeWave P ((x+a.val)/2)‖^4)/2
      apply div_le_div_of_nonneg_right _ (by norm_num)
      calc
        _ ≤ ‖primeWave P (x/2)‖^4 := pow_le_pow_left₀ (by positivity) hf _
        _ ≤ _ := by
          simpa using Finset.single_le_sum (s := (Finset.univ : Finset (ZMod 2)))
            (f := fun a : ZMod 2 => ‖primeWave P ((x+a.val)/2)‖^4)
            (fun _ _ => by positivity) (Finset.mem_univ (0 : ZMod 2))
    have hd := shiftMean_off_center J (hw.trans_le hJ) x (by linarith [hx.1]) (by linarith [hx.2])
    change _ ≤ _ * _
    calc
      _ = (1/3 : ℝ)^2*((N/4)^4/2) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) hd 2) ha (by positivity) (by positivity)
  have hg : Continuous g := by
    apply Continuous.mul _ (continuous_packetAverage 2 ((continuous_primeWave P).norm.pow 4))
    unfold shiftMean packetCos
    fun_prop
  have hpos (x : ℝ) : 0 ≤ g x := by unfold g packetAverage; positivity
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : (1/3 : ℝ) ≤ 1/3+r)
    (intervalIntegrable_const (c := N^4/4608)) (hg.intervalIntegrable _ _) hpeak
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hleft := intervalIntegral.integral_nonneg_of_forall (μ := MeasureTheory.volume)
    (by norm_num : -(1/2 : ℝ) ≤ 1/3) hpos
  have hright := intervalIntegral.integral_nonneg_of_forall (μ := MeasureTheory.volume)
    (by linarith : (1/3 : ℝ)+r ≤ 1/2) hpos
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg.intervalIntegrable (-(1/2) : ℝ) (1/3)) (hg.intervalIntegrable (1/3) (1/3+r))
  have hadd' := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg.intervalIntegrable (-(1/2) : ℝ) (1/3+r)) (hg.intervalIntegrable (1/3+r) (1/2))
  have he : A = (1/3+r-1/3)*(N^4/4608) := by dsimp [A,N,r]; ring
  exact ⟨he.le.trans hi, he.le.trans (by linarith only [hi,hleft,hright,hadd,hadd'])⟩

/-- Normalized by the squared model main term, the parity-model energy grows at least linearly with window length. -/
theorem parity_energy_barrier (v w J : ℕ) (hv : 3 < v) (hw : 0 < w) (hJ : w ≤ J)
    (hne : (oddWindow v w).Nonempty) :
    let P := oddWindow v w
    let m := (P.card : ℝ)^2/(2*(J : ℝ)+1)
    (w : ℝ)/27648 ≤ (∫ x in (-(1/2) : ℝ)..(1/2 : ℝ), (1-shiftMean J x)^2 *
      packetAverage 2 (fun y => ‖primeWave P y‖^4) x)/m^2 := by
  intro P m
  have hn : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hm : 0 < m := by dsimp [m]; positivity
  have hj : (w : ℝ) ≤ J := by exact_mod_cast hJ
  apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
  apply le_trans _ (third_peak_energy_lower v w J hv hw hJ).2
  change (w : ℝ)/27648*((P.card : ℝ)^2/(2*(J : ℝ)+1))^2 ≤ (P.card : ℝ)^4/(110592*w)
  field_simp
  have hs : (2*(w : ℝ))^2 ≤ (2*(J : ℝ)+1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith only [hs]

/-- If every member of P avoids residue zero modulo d, a nonzero rational frequency has amplitude at least |P|/(d−1). -/
theorem missing_class_peak (d : ℕ) [NeZero d] (hd : 2 ≤ d) (P : Finset ℕ)
    (hP : ∀ p ∈ P, ¬ d ∣ p) :
    ∃ a : ZMod d, a ≠ 0 ∧ (P.card : ℝ)/((d : ℝ)-1) ≤ ‖primeWave P (a.val/(d : ℝ))‖ := by
  classical
  let I := (Finset.univ : Finset (ZMod d)).erase 0
  let f := fun a : ZMod d => (primeWave P (a.val/(d : ℝ))).re
  have hcard : I.card = d-1 := by simp [I,ZMod.card]
  have hz : f 0 = P.card := by simp [f,primeWave,phase]
  have htot : ∑ a, f a = 0 := by
    unfold f primeWave
    simp only [Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p hp
    have hnd : ¬ (d : ℤ) ∣ (p : ℤ) := by exact_mod_cast hP p hp
    have h := packet_character d (p : ℤ) 0
    simp only [packetAverage,zero_add,ite_eq_right hnd,packetCos_eq_re] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast NeZero.ne d)
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod d))) f (Finset.mem_univ 0)
  change ∑ a ∈ I, f a + f 0 = ∑ a, f a at hs
  rw [htot,hz] at hs
  have hden : 0 < (d : ℝ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < d by omega)
  have hconst : (∑ _a ∈ I, -((P.card : ℝ)/((d : ℝ)-1))) = -(P.card : ℝ) := by
    simp only [Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    field_simp
  have hex : ∃ a ∈ I, f a ≤ -((P.card : ℝ)/((d : ℝ)-1)) := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (show 0 < I.card by omega)) hall
    linarith only [hlt,hconst,hs]
  obtain ⟨a,ha,hfa⟩ := hex
  refine ⟨a,(Finset.mem_erase.mp ha).1,?_⟩
  change (primeWave P (a.val/(d : ℝ))).re ≤ _ at hfa
  have h := (neg_le_abs (primeWave P (a.val/(d : ℝ))).re).trans (Complex.abs_re_le_norm _)
  linarith

end
end DigitalCentralArchive.RationalResonance
