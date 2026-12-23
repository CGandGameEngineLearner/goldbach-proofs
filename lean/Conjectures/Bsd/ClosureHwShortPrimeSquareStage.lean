import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1

noncomputable section
open MeasureTheory Real Finset
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
namespace ShortSquareStage

private abbrev C : ℝ := (Real.log 4 + 4) * Real.exp 1
private def Q (S : Set Nat.Primes) (d : ℝ) : Finset PPIdx :=
  (patch S d).filter (fun q => q.2 = true)

private lemma mass_le (S : Set Nat.Primes) (d : ℝ) :
    ∑ q ∈ Q S d, weight q ≤ C := by
  classical
  let a := exp ((d-1)/2)
  let b := exp ((d+1)/2)
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hba : b = exp 1 * a := by dsimp [a,b]; rw [← Real.exp_add]; congr 1; ring
  have hq {q : PPIdx} (hq : q ∈ Q S d) :
      q.2 = true ∧ a ≤ (q.1.val : ℝ) ∧ (q.1.val : ℝ) ≤ b ∧
      weight q = logp q.1 / (q.1.val : ℝ) := by
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hq
    have hs := ((mem_patch S).mp hm).2
    have hshift : shift q = 2 * logp q.1 := by simp [shift,ppow,ht]
    rw [hshift, abs_le] at hs
    have hp : (0 : ℝ) < (q.1.val : ℝ) := by exact_mod_cast q.1.property.pos
    have he : exp (logp q.1) = (q.1.val : ℝ) := Real.exp_log hp
    refine ⟨ht, ?_, ?_, ?_⟩
    · rw [← he]; exact exp_le_exp.mpr (by linarith [hs.1, hs.2])
    · rw [← he]; exact exp_le_exp.mpr (by linarith [hs.1, hs.2])
    · rw [weight, hshift, show -(2 * logp q.1) / 2 = -logp q.1 by ring,
        Real.exp_neg, he, div_eq_mul_inv]
  let f := fun q : PPIdx => q.1.val
  have hinj : Set.InjOn f (↑(Q S d)) := by
    intro i hi j hj he
    exact Prod.ext (Subtype.ext he) ((hq hi).1.trans (hq hj).1.symm)
  have hsub : (Q S d).image f ⊆ Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor ((hq hq').2.2.1)), q.1.property⟩
  have hlogs : ∑ q ∈ Q S d, logp q.1 ≤ Chebyshev.theta b := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    calc
      _ = ∑ n ∈ (Q S d).image f, Real.log (n : ℝ) := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro n hn _; exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hn).2.one_le))
  have hmul : (∑ q ∈ Q S d, weight q) * a ≤ ∑ q ∈ Q S d, logp q.1 := by
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro q h
    rw [(hq h).2.2.2]
    have hp : 0 < (q.1.val : ℝ) := by exact_mod_cast q.1.property.pos
    calc
      _ ≤ (logp q.1 / (q.1.val : ℝ)) * q.1.val :=
        mul_le_mul_of_nonneg_left (hq h).2.1 (div_nonneg (logp_pos _).le hp.le)
      _ = _ := div_mul_cancel₀ _ hp.ne'
  have hl := hmul.trans (hlogs.trans (Chebyshev.theta_le_log4_mul_x hb.le))
  rw [hba, ← mul_assoc] at hl
  exact (le_of_mul_le_mul_right hl ha).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

private lemma weighted {S : Set Nat.Primes} {d : ℝ} {f : PPIdx → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ q ∈ Q S d, |f q| ≤ K) :
    |∑ q ∈ Q S d, weight q * f q| ≤ K * C := by
  calc
    _ ≤ ∑ q ∈ Q S d, |weight q * f q| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ q ∈ Q S d, weight q * K := by
      apply sum_le_sum; intro q hq; rw [abs_mul, abs_of_pos (weight_pos q)]
      exact mul_le_mul_of_nonneg_left (h q hq) (weight_pos q).le
    _ ≤ K*C := by rw [← Finset.sum_mul, mul_comm K]; gcongr; exact mass_le S d

private lemma kernel {S : Set Nat.Primes} {d : ℝ} (F : PPIdx → ℝ) (hf : ∀ q, |F q| ≤ 2) :
    |∑ q ∈ Q S d, weight q * tent (d-shift q) * F q| ≤ 2*C := by
  simp_rw [mul_assoc]; apply weighted (by norm_num)
  intro q _; rw [abs_mul, abs_of_nonneg (tent_nonneg _)]
  calc
    _ ≤ 1*2 := mul_le_mul ((tent_le _).trans (by norm_num [width])) (hf q) (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

private lemma strip_bound {d θ lo hi : ℝ} (R : Rail d θ) (n : ℕ) (hsize : hi-lo ≤ 1)
    (F : RailPoint → ℝ)
    (hF : ∀ z, |F z| ≤ 2 * (z.2.1 ^ 2 + (rot (n*θ) z.2).1 ^ 2)) :
    |∫ z, F z ∂R.strip (Set.Ioc lo hi)| ≤ 8 := by
  let v := volume.restrict (Set.Ioc lo hi)
  have : IsFiniteMeasure v := by dsimp [v]; infer_instance
  have hg : Integrable (fun y : ℝ × ℝ => y.2 ^ 2) (v.prod gauss) := gauss_intable_sq.comp_snd v
  have hgm : AEStronglyMeasurable (fun y : ℝ × ℝ => y.2 ^ 2) (v.prod gauss) := hg.aestronglyMeasurable
  have h1 := R.strip_marginal (s := Set.Ioc lo hi) measurableSet_Ioc
  have h2 := R.strip_rot (s := Set.Ioc lo hi) measurableSet_Ioc n
  have ix : Integrable (fun z : RailPoint => z.2.1^2) (R.strip (Set.Ioc lo hi)) :=
    h1.integrable_comp_of_integrable hg
  have iy : Integrable (fun z : RailPoint => (rot (n*θ) z.2).1 ^ 2) (R.strip (Set.Ioc lo hi)) :=
    h2.integrable_comp_of_integrable hg
  have hx := int_map h1 (fun y : ℝ × ℝ => y.2^2) hgm
  have hy := int_map h2 (fun y : ℝ × ℝ => y.2^2) hgm
  have hv : v.real Set.univ ≤ 1 := by
    simp only [v, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal']
    exact max_le hsize (by norm_num)
  have htot : (∫ y : ℝ × ℝ, y.2^2 ∂v.prod gauss) ≤ 2 := by
    rw [integral_fun_snd (fun x : ℝ => x^2), gauss_sq, smul_eq_mul]; linarith
  apply abs_int_bound _ ((ix.add iy).const_mul 2) hF
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add ix iy]
  change (∫ z, z.2.1^2 ∂R.strip (Set.Ioc lo hi)) = _ at hx
  change (∫ z, (rot (n*θ) z.2).1^2 ∂R.strip (Set.Ioc lo hi)) = _ at hy
  linarith [hx.trans_le htot, hy.trans_le htot]

private def angularTerm {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (R : Tracks S θ)
    (P : Palette) (u v t : ℝ) (q : PPIdx) (b : Two) :=
  ∫ z : RailPoint, (let b' : Two :=
      (P.atStyle (z.1 - (t+u)) b.1, P.atStyle (z.1+shift q-(t+v)) b.2)
    P.ff b' * (clip (P.C b'.1) z.2.1 * clip (P.C b'.2) (rot (ppAngle θ q) z.2).1))
    ∂R.strip q.1 (stripe u v q t)

private lemma angular_le {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (R : Tracks S θ)
    (P : Palette) (u v t : ℝ) (q : PPIdx) (b : Two) (hq : q ∈ Q S (v-u)) :
    |angularTerm R P u v t q b| ≤ 8 := by
  have hS := ((mem_patch S).mp (Finset.mem_filter.mp hq).1).1
  unfold angularTerm
  rw [Tracks.strip, dite_eq_left hS]
  apply strip_bound (R.rail q.1 hS) (ppow q)
  · have hmin := min_le_left u (v-shift q)
    have hmax := le_max_left u (v-shift q)
    change t + min u (v - shift q) + width - (t + max u (v - shift q)) ≤ 1
    linarith [width_lt_half]
  · intro z
    let b' : Two := (P.atStyle (z.1 - (t+u)) b.1, P.atStyle (z.1+shift q-(t+v)) b.2)
    let x := z.2.1
    let y := (rot (ppAngle θ q) z.2).1
    change |P.ff b' * (clip (P.C b'.1) x * clip (P.C b'.2) y)| ≤ 2*(x^2+y^2)
    rw [abs_mul, abs_mul, abs_of_pos (P.ff_pos _)]
    calc
      _ ≤ (2*2) * (|x| * |y|) := by
        apply mul_le_mul (P.ff_le b') _ (by positivity) (by norm_num)
        exact mul_le_mul (clip_le _ _) (clip_le _ _) (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := by nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

private lemma card_spaced {ι : Type*} (s : Finset ι) (x : ι → ℝ) (X : ℝ) (hX : 0 ≤ X)
    (hb : ∀ i ∈ s, x i ∈ Set.Icc 0 X) (hs : Spaced s x) :
    (s.card : ℝ) ≤ X+1 := by
  classical
  let f := fun i => ⌊x i⌋₊
  have hi : Set.InjOn f (s : Set ι) := by
    intro i hi j hj he
    by_contra hne
    have h := hs i hi j hj hne
    have ha := Nat.floor_le (hb i hi).1
    have hb' := Nat.floor_le (hb j hj).1
    have hc := Nat.lt_floor_add_one (x i)
    have hd := Nat.lt_floor_add_one (x j)
    change ⌊x i⌋₊ = ⌊x j⌋₊ at he
    rw [he] at ha hc
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith,by linarith⟩)) h
  have hsub : s.image f ⊆ range (⌊X⌋₊+1) := by
    intro k hk; obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hb i hi).2))
  have hnat := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi, Finset.card_range] at hnat
  have hcast : (s.card : ℝ) ≤ (⌊X⌋₊ : ℝ)+1 := by exact_mod_cast hnat
  linarith [Nat.floor_le hX]

private lemma off_bound {ι : Type*} (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hF : ∀ i ∈ s, ∀ j ∈ s, |F i j| ≤ K) :
    |off s m F| ≤ K * (s.card : ℝ) * ∑ i ∈ s, m i ^ 2 := by
  classical
  let G (p : ι × ι) := |m p.1| * |m p.2|
  have hsum : (∑ p ∈ s.offDiag, G p) ≤ (∑ i ∈ s, |m i|)^2 := by
    calc
      _ ≤ ∑ p ∈ s ×ˢ s, G p := Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => mem_product.mpr ⟨(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1⟩)
        (by intro p _ _; dsimp [G]; positivity)
      _ = _ := by rw [Finset.sum_product]; simp only [G, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hcs : (∑ i ∈ s, |m i|)^2 ≤ s.card * ∑ i ∈ s, m i ^ 2 := by
    simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |m i|)
  calc
    _ ≤ ∑ p ∈ s.offDiag, |m p.1 * m p.2 * F p.1 p.2| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ p ∈ s.offDiag, G p * K := by
      apply Finset.sum_le_sum; intro p hp
      rw [abs_mul, abs_mul]; apply mul_le_mul_of_nonneg_left
      · exact hF _ (mem_offDiag.mp hp).1 _ (mem_offDiag.mp hp).2.1
      · positivity
    _ = (∑ p ∈ s.offDiag, G p) * K := (Finset.sum_mul ..).symm
    _ ≤ (s.card * ∑ i ∈ s, m i ^ 2) * K := mul_le_mul_of_nonneg_right (hsum.trans hcs) hK
    _ = _ := by ring

private def angularSum {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (χ : Color)
    (R : Tracks S θ) (P : Palette) (t u v : ℝ) (b : Two) :=
  ∑ q ∈ Q S (v-u), weight q * hue χ q * angularTerm R P u v t q b

private lemma angularSum_le {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (χ : Color)
    (R : Tracks S θ) (P : Palette) (t u v : ℝ) (b : Two) :
    |angularSum χ R P t u v b| ≤ 8 * C := by
  unfold angularSum
  simp_rw [mul_assoc]; apply weighted (by norm_num)
  intro q h
  have hhue : hue χ q = 1 := by
    have ht := (Finset.mem_filter.mp h).2
    unfold hue; split <;> norm_num [ppow, ht]
  rw [hhue,one_mul]
  exact angular_le R P u v t q b h

private lemma echo_le (A : ℝ → ℝ → Two → ℝ) (hA : ∀ u v b, |A u v b| ≤ 8*C)
    {X g ζ : ℝ} (hX : 0 ≤ X) (hXg : X ≤ g) (hζ : |ζ| ≤ 1)
    (n : ℕ) (s : Finset (Fin n)) (x m σ : Fin n → ℝ) (a : Fin n → Style)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 X) (hspace : Spaced s x) (hσ : ∀ i ∈ s, |σ i| ≤ 1) :
    let E := fun (u v : ℝ) (b : Two) => A u v b + ζ*exp (-g/2)*(A (u-g) v b + A (v-g) u b.swap)
    |off s m (fun i j => σ i * σ j *
      (if x i < x j then E (x i) (x j) (a i, a j) else E (x j) (x i) (a j, a i)))| ≤
      24*C*(X+1)*∑ i ∈ s, m i^2 := by
  dsimp only
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfac : |ζ * exp (-g/2)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    simpa using mul_le_mul hζ (Real.exp_le_one_iff.mpr (by linarith : -g/2 ≤ 0)) (exp_pos _).le zero_le_one
  have hE (u v : ℝ) (b : Two) :
      |A u v b + ζ*exp (-g/2)*(A (u-g) v b + A (v-g) u b.swap)| ≤ 24*C := by
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have hsum := (abs_add_le (A (u-g) v b) (A (v-g) u b.swap)).trans
      (add_le_add (hA _ _ _) (hA _ _ _))
    have hmul := mul_le_mul hfac hsum (abs_nonneg _) zero_le_one
    linarith [hA u v b]
  refine (off_bound s m _ (by positivity : 0 ≤ 24*C) ?_).trans ?_
  · intro i hi j hj
    have hmark : |σ i * σ j| ≤ 1 := by
      rw [abs_mul]; simpa using mul_le_mul (hσ _ hi) (hσ _ hj) (abs_nonneg _) zero_le_one
    rw [abs_mul]
    split <;> simpa only [one_mul] using mul_le_mul hmark (hE _ _ _) (abs_nonneg _) zero_le_one
  · gcongr; exact card_spaced s x X hX hx hspace

end ShortSquareStage
open ShortSquareStage


theorem Conjectures.Bsd.ClosureHwShortPrimeSquareStage : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (χ : Conjectures.Bsd.SeedTests.Window.Color)
    (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ)
    (P : Conjectures.Bsd.SeedTests.Window.Palette) (t : ℝ),
  let C : ℝ := (Real.log 4 + 4) * Real.exp 1
  let Q : ℝ → Finset Conjectures.Bsd.SeedTests.Window.PPIdx :=
    fun d => (Conjectures.Bsd.SeedTests.Window.patch S d).filter (fun q => q.2 = true)
  let A : ℝ → ℝ → Conjectures.Bsd.SeedTests.Window.Two → ℝ :=
    fun u v b =>
      Finset.sum (Q (v - u)) (fun q =>
        Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.hue χ q *
          MeasureTheory.integral (R.strip q.1 (Conjectures.Bsd.SeedTests.Window.stripe u v q t))
            (fun z : Conjectures.Bsd.SeedTests.Window.RailPoint =>
              let b' : Conjectures.Bsd.SeedTests.Window.Two :=
                (P.atStyle (z.1 - (t + u)) b.1,
                 P.atStyle (z.1 + Conjectures.Bsd.SeedTests.Window.shift q - (t + v)) b.2)
              P.ff b' *
                (Conjectures.Bsd.SeedTests.Window.clip (P.C b'.1) z.2.1 *
                 Conjectures.Bsd.SeedTests.Window.clip (P.C b'.2)
                   (Conjectures.Bsd.SeedTests.Window.rot (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) z.2).1)))
  (∀ d : ℝ, Finset.sum (Q d) Conjectures.Bsd.SeedTests.Window.weight ≤ C) ∧
  (∀ d : ℝ,
    |Finset.sum (Q d) (fun q =>
      Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
        (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)))| ≤ 2 * C) ∧
  (∀ d a b : ℝ,
    |Finset.sum (Q d) (fun q =>
      Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
        Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q) a b)| ≤ 2 * C) ∧
  (∀ d h : ℝ,
    |Finset.sum (Q d) (fun q =>
      Conjectures.Bsd.SeedTests.Window.weight q * Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
        P.covAvg (Conjectures.Bsd.SeedTests.Window.ppAngle (Conjectures.Bsd.SeedTests.Window.colored θ χ) q) h)| ≤ 2 * C) ∧
  (∀ u v : ℝ, ∀ b : Conjectures.Bsd.SeedTests.Window.Two, |A u v b| ≤ 8 * C) ∧
  (∀ (X g ζ : ℝ), 0 ≤ X → X ≤ g → |ζ| ≤ 1 →
    ∀ (n : ℕ) (s : Finset (Fin n)) (x m σ : Fin n → ℝ)
      (a : Fin n → Conjectures.Bsd.SeedTests.Window.Style),
      (∀ i ∈ s, x i ∈ Set.Icc 0 X) →
      Conjectures.Bsd.SeedTests.Window.Spaced s x →
      (∀ i ∈ s, |σ i| ≤ 1) →
      let E : ℝ → ℝ → Conjectures.Bsd.SeedTests.Window.Two → ℝ :=
        fun u v b => A u v b + ζ * Real.exp (-g / 2) *
          (A (u - g) v b + A (v - g) u b.swap)
      |Conjectures.Bsd.SeedTests.Window.off s m (fun i j => σ i * σ j *
        (if x i < x j then E (x i) (x j) (a i, a j)
         else E (x j) (x i) (a j, a i)))| ≤
        24 * C * (X + 1) * Finset.sum s (fun i => m i ^ 2)) := by
  intro S θ χ R P t
  dsimp only
  refine ⟨mass_le S, ?_, ?_, ?_, angularSum_le χ R P t, ?_⟩
  · intro d; apply ShortSquareStage.kernel; intro q
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (ppAngle θ q)) (by norm_num : (0:ℝ) ≤ 2)
  · intro d a b; apply ShortSquareStage.kernel; exact fun q => clipCov_le _ _ _
  · intro d h; apply ShortSquareStage.kernel; exact fun q => P.covAvg_le _ _
  · intro X g ζ hX hXg hζ n s x m σ a hx hsp hσ
    exact echo_le (angularSum χ R P t) (angularSum_le χ R P t) hX hXg hζ n s x m σ a hx hsp hσ
