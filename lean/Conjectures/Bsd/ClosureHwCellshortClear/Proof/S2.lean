import Conjectures.Bsd.ClosureHwCellshortClear.Proof.S1

-- Harm10
section
noncomputable section
open Real Finset Filter Polynomial.Chebyshev
open Conjectures.Bsd.SeedEc FlipHarm FlipRect
namespace ShortPhase.PrimePair.OddEuler
open ShortPhase.PatchSquares ShortPhase.TailSquare

lemma trace_abs (n : ℕ) (t : ℝ) : |symTrace n t| ≤ (n:ℝ)+1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one =>
    simp [symTrace]
    nlinarith [abs_cos_le_one t]
  | more n h _ =>
    have e := congrArg (fun p : Polynomial ℝ => p.eval (cos t))
      (two_mul_T_eq_U_sub_U ℝ n)
    simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_ofNat,T_real_cos] at e
    change _ = symTrace (n+2 : ℤ) t - symTrace n t at e
    rw [abs_le] at h ⊢
    push_cast
    push_cast at e
    constructor <;> linarith [neg_one_le_cos (((n:ℝ)+2)*t), cos_le_one (((n:ℝ)+2)*t)]
def angle (e : Env) (p : Nat.Primes) :=
  arccos ((twistedTrace e p:ℝ) / (2 * √(p.val:ℝ)))
lemma mem_primes (p : Nat.Primes) (Y : ℝ) (b : Bool) :
    p ∈ primesBelow Y b ↔ (p.val:ℝ) ≤ Y ∧ (b = true ∨ (p.val:ℝ) < Y) := by
  rw [primesBelow,mem_filter,Set.Finite.mem_toFinset]
  rfl
lemma card_primes (Y : ℝ) (hy : 0 ≤ Y) :
    ((primesBelow Y true).card:ℝ) ≤ Y := by
  have h : (primesBelow Y true).card ≤ (Icc 1 ⌊Y⌋₊).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro p hp
    exact mem_Icc.mpr ⟨p.property.pos,Nat.le_floor ((mem_primes _ _ _).mp hp).1⟩
  simp [Nat.card_Icc] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hy)
def coeff (e : Env) (n j : ℕ) (p : Nat.Primes) :=
  symTrace n ((j:ℝ) * angle e p) / j
def higher (e : Env) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ range ⌊2*t⌋₊, ∑ p ∈ primesBelow (exp (t / (k+2:ℝ))) true,
    coeff e n (k+2) p
lemma higher_bound (e : Env) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |higher e n t| ≤ 2*t * exp (t/2) * ((n:ℝ)+1) := by
  have step (k : ℕ) :
      |∑ p ∈ primesBelow (exp (t / (k+2:ℝ))) true, coeff e n (k+2) p| ≤
        exp (t/2) * ((n:ℝ)+1) := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_sum (g := fun _ => (n:ℝ)+1) ?_)
    · rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (card_primes _ (exp_pos _).le).trans
      apply exp_le_exp.mpr
      exact div_le_div_of_nonneg_left ht (by norm_num) (by simp)
    · intro p _
      rw [coeff,abs_div,abs_of_nonneg (by positivity : 0 ≤ ((k+2:ℕ):ℝ))]
      exact (div_le_self (abs_nonneg _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])).trans
        (trace_abs n _)
  unfold higher
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun k _ => step k)
  rw [sum_const,card_range,nsmul_eq_mul,mul_assoc (2*t)]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
def logSum (e : Env) (n N : ℕ) :=
  (∑ p ∈ primesBelow (N:ℝ) true, symTrace n (angle e p)) + higher e n (log N)
end ShortPhase.PrimePair.OddEuler
end
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.PrimePair
open ShortPhase.PatchSquares ShortPhase.TailSquare

open scoped Classical
theorem reverse_far (T : Finset Event) (R : ℕ) (m : Event → ℝ) :
    far T R m ≤ (∑ q ∈ T, m q)^2 + ((2*(R:ℝ)+1)*6) * ∑ q ∈ T, m q^2 := by
  let a := fun q => |m q|
  have c := remove T R a
  have e : ∑ q ∈ T, a q^2 = ∑ q ∈ T, m q^2 := by simp [a]
  rw [e] at c
  have h : far T R m + far T R a ≤ (∑ q ∈ T, m q)^2 + (∑ q ∈ T, a q)^2 := by
    simp only [far,sq,sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro q _
    refine sum_le_sum fun r _ => ?_
    by_cases v : nearPrime R q r
    · simp only [ite_eq_left v,zero_add,a,←abs_mul]
      linarith only [neg_le_abs (m r*m q)]
    · simp only [ite_eq_right v,mul_comm (m q) (m r),mul_comm (a q) (a r),le_refl]
  linarith only [h,c]
variable {θ : Nat.Primes → ℝ} {X d : ℝ}
theorem pairs_first (P : Palette) (θ : Nat.Primes → ℝ) (χ : Color) (a : Two)
    (hx : 200 ≤ X) (hd : 0 ≤ d) (h : d ≤ X) :
    pairs P θ χ X d a ≤ (Short.first P (echoTracks Set.univ θ) χ 0 d a)^2 + 8*X^18 := by
  have xp : 0 ≤ X := by linarith
  have k := reverse_far ((primes d).disjSum (∅ : Finset (PPIdx ⊕ PPIdx))) (radius X)
    (Sum.elim (v P θ χ d a) (fun _ => 0))
  simp only [far,sum_disjSum,sum_empty,add_zero,Sum.elim_inl] at k
  simp only [Short.first,sub_zero]
  change pairs P θ χ X d a ≤ (∑ q ∈ primes d, v P θ χ d a q)^2 + 8*X^18
  apply k.trans
  apply add_le_add le_rfl
  have e := l2 P θ χ a (by linarith : 1 ≤ X) hd h
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2*(radius X:ℝ)+1)*6)).trans
  have m : (radius X:ℝ) ≤ X^17 / 10000 := Nat.floor_le (by positivity)
  have r : 45000 ≤ X^17 := by
    apply le_trans (b:=(200:ℝ)^17) (by norm_num)
    gcongr
  linarith only [xp,mul_le_mul_of_nonneg_right m xp, mul_le_mul_of_nonneg_right r xp]
end ShortPhase.PrimePair
end
noncomputable section
open MeasureTheory Real ProbabilityTheory
open Conjectures.Bsd.SeedTests.Window
namespace FlipBank.Angle
theorem cov_turn (φ a b : ℝ) : cov φ a b = cov (-φ) b a := by
  have hp : MeasurePreserving (rot φ) (gauss.prod gauss) (gauss.prod gauss) := by
    have h : rot φ = ⇑(ContinuousLinearMap.rotation (E := ℝ) φ) := by funext v; rfl
    rw [h]
    exact ⟨(ContinuousLinearMap.rotation (E := ℝ) φ).measurable,
      ProbabilityTheory.IsGaussian.map_rotation_eq_self (by simp [integral_id_gaussianReal]) φ⟩
  have eq := int_map hp (fun v : ℝ × ℝ => clip b v.1 * clip a (rot (-φ) v).1)
    (by unfold clip rot; fun_prop)
  rw [cov,cov,← eq]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  dsimp only
  rw [rot_rot,neg_add_cancel,rot_zero,mul_comm]
end FlipBank.Angle
end
noncomputable section
open Real Finset
namespace FlipRect

variable {ι : Type*}
def tails (s : Finset ι) (t : ι → ℝ) (a : ℝ) : Finset ι :=
  s.filter (fun i => a < t i)
theorem abel (s : Finset ι) (t ε : ι → ℝ) (f : ℝ → ι → ℝ) {D C : ℝ}
    (hd : 0 ≤ D) (hc : 0 ≤ C)
    (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ D)
    (hz : ∀ i ∈ s, f 0 i = 0)
    (hstep : ∀ a b, (a = 0 ∨ ∃ i ∈ s, t i = a) → (∃ i ∈ s, t i = b) → a < b →
      |∑ i ∈ tails s t a, ε i * (f b i - f a i)| ≤ C * (b-a)) :
    |∑ i ∈ s, ε i * f (t i) i| ≤ C * D := by
  classical
  have aux : ∀ V : Finset ι, ∀ a, (a = 0 ∨ ∃ i ∈ s, t i = a) → a ≤ D →
      V = tails s t a →
      |∑ i ∈ V, ε i * (f (t i) i - f a i)| ≤ C * (D-a) := by
    intro V
    induction V using Finset.strongInductionOn with
    | _ V ih =>
      intro a ha hu hV
      rcases V.eq_empty_or_nonempty with h|hne
      · simpa [h] using mul_nonneg hc (sub_nonneg.mpr hu)
      obtain ⟨j,hj,hmin⟩ := V.exists_min_image t hne
      have hm : j ∈ s ∧ a < t j := mem_filter.mp (hV ▸ hj : j ∈ tails s t a)
      have hb : ∃ i ∈ s, t i = t j := ⟨j,hm.1,rfl⟩
      have sub : tails s t (t j) ⊆ V := by
        rw [hV]
        exact fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
          hm.2.trans (mem_filter.mp hi).2⟩
      have ss : tails s t (t j) ⊂ V :=
        ⟨sub,fun h => lt_irrefl _ (mem_filter.mp (h hj)).2⟩
      have hp := ih _ ss (t j) (.inr hb) (ht j hm.1).2 rfl
      have he := hstep a (t j) ha hb hm.2
      rw [← hV] at he
      have hsplit : (∑ i ∈ V, ε i * (f (t i) i - f a i)) =
          (∑ i ∈ tails s t (t j), ε i * (f (t i) i - f (t j) i)) +
            ∑ i ∈ V, ε i * (f (t j) i - f a i) := by
        rw [Finset.sum_subset sub (f := fun i => ε i * (f (t i) i - f (t j) i)) ?_,
          ← Finset.sum_add_distrib]
        · refine sum_congr rfl fun i hi => ?_
          ring
        · intro i hi hni
          have hm' : i ∈ s := (mem_filter.mp (hV ▸ hi : i ∈ tails s t a)).1
          have hle := not_lt.mp (fun h => hni (mem_filter.mpr ⟨hm',h⟩))
          rw [le_antisymm hle (hmin i hi),sub_self,mul_zero]
      rw [hsplit]
      exact (abs_add_le ..).trans ((add_le_add hp he).trans (le_of_eq (by ring)))
  have hu := aux (tails s t 0) 0 (.inl rfl) hd rfl
  have hsum : (∑ i ∈ tails s t 0, ε i * (f (t i) i - f 0 i)) = ∑ i ∈ s, ε i * f (t i) i := by
    unfold tails
    rw [Finset.sum_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases hp : 0 < t i
    · simp [hp,hz i hi]
    · simp [le_antisymm (not_lt.mp hp) (ht i hi).1,hz i hi]
  rwa [hsum,sub_zero] at hu
end FlipRect
end
noncomputable section
open Filter Real Finset FlipReduction MeasureTheory
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipBank.Petite FlipBank.Angle
namespace FlipRect

def abscissa (d : ℝ) (q : PPIdx) := shift q - d + 2
def zone (d : ℝ) := (patch Set.univ (d-0)).filter (fun q => q.2 = false)
theorem coord {d : ℝ} {q : PPIdx} (hq : q ∈ zone d) :
    q.2 = false ∧ 1 ≤ abscissa d q ∧ abscissa d q ≤ 3 := by
  obtain ⟨hp,hf⟩ := mem_filter.mp hq
  have h := abs_le.mp (show q.1 ∈ (Set.univ : Set Nat.Primes) ∧ |d-0-shift q| ≤ 1 from
    (Set.Finite.mem_toFinset _).mp hp).2
  exact ⟨hf,by unfold abscissa; linarith only [h.2],by unfold abscissa; linarith only [h.1]⟩
def fac (X d : ℝ) := (X+1)*exp ((1-d)/2)
theorem fac_nn {X : ℝ} (hx : 1 ≤ X) (d : ℝ) : 0 ≤ fac X d :=
  mul_nonneg (by linarith) (exp_pos _).le
theorem scales {X d : ℝ} (hd : d ≤ X) {q : PPIdx} (hq : q ∈ zone d) :
    shift q = logp q.1 ∧ logp q.1 ≤ X+1 ∧ -shift q / 2 ≤ (1-d)/2 := by
  obtain ⟨hf,hl,hu⟩ := coord hq
  have hs : shift q = logp q.1 := by simp [shift,ppow,hf]
  unfold abscissa at hl hu
  exact ⟨hs,by linarith only [hu,hd,hs],by linarith only [hl]⟩
theorem wcap {X d : ℝ} (hd : d ≤ X) {q : PPIdx} (hq : q ∈ zone d) :
    weight q ≤ fac X d := by
  obtain ⟨_,h,h'⟩ := scales hd hq
  exact mul_le_mul h (exp_le_exp.mpr h') (exp_pos _).le ((logp_pos _).le.trans h)
private theorem exp_modulus {t u m : ℝ} (ht : t ≤ m) (hu : u ≤ m) :
    |exp t - exp u| ≤ exp m * |t-u| := by
  have aux {a b : ℝ} (ha : a ≤ m) (hab : b ≤ a) : exp a - exp b ≤ exp m * (a-b) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (exp_pos a).le
    rw [← Real.exp_add,add_sub_cancel] at h
    exact (show exp a - exp b ≤ exp a * (a-b) by linarith only [h]).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ha) (sub_nonneg.mpr hab))
  rcases le_total u t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux ht h
  · rw [abs_sub_comm,abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux hu h
theorem wlip {X d : ℝ} (hx : 1 ≤ X) (hd : d ≤ X)
    {q r : PPIdx} (hq : q ∈ zone d) (hr : r ∈ zone d) :
    |weight q - weight r| ≤ fac X d * |shift q - shift r| := by
  obtain ⟨hs,_,ha⟩ := scales hd hq
  obtain ⟨ht,hu,hb⟩ := scales hd hr
  have he := exp_modulus ha hb
  rw [show -shift q / 2 - -shift r / 2 = -((shift q - shift r)/2) by ring,
    abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  rw [show weight q - weight r =
    exp (-shift q / 2) * (shift q - shift r) +
    logp r.1 * (exp (-shift q / 2) - exp (-shift r / 2)) by unfold weight; rw [hs,ht]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (logp_pos _)]
  refine (add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ha) (abs_nonneg _))
    (mul_le_mul hu he (abs_nonneg _) (by linarith))).trans ?_
  unfold fac
  linarith only [mul_nonneg (sub_nonneg.mpr hx)
    (mul_nonneg (exp_pos ((1-d)/2)).le (abs_nonneg (shift q-shift r)))]
end FlipRect
end
noncomputable section
open Filter Real MeasureTheory AddCircle Finset
open Conjectures.Bsd.SeedTests.Window
open scoped Topology
namespace FlipHarm

variable {ι : Type*}
open ProbabilityTheory FlipBank.Angle
abbrev V := ℝ × ℝ
abbrev G := gauss.prod gauss
lemma cov_reflect (φ a b : ℝ) : cov (-φ) a b = cov φ a b := by
  have hr : MeasurePreserving (fun u => -u) gauss gauss :=
    ⟨by fun_prop, by rw [gauss, gaussianReal_map_neg, neg_zero]⟩
  have hh := int_map ((MeasurePreserving.id gauss).prod hr)
    (fun v : V => clip a v.1 * clip b (rot (-φ) v).1)
    (by unfold rot clip; fun_prop)
  unfold cov
  rw [← hh]
  apply integral_congr_ae
  filter_upwards with v
  change clip a v.1 * clip b (rot (-φ) (v.1,-v.2)).1 = _
  simp only [rot, cos_neg, sin_neg, neg_mul, mul_neg, neg_neg]
def style (s : Finset ι) (m x : ι → ℝ) (P : Palette) (r c t : ℝ) :=
  ∑ i ∈ s, m i * (P.f t * cov (x i) r (P.C (t,c)))
open FlipBank
def band (s : Finset ι) (m x : ι → ℝ) (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) (w : ℝ) :=
  ∑ i ∈ s, m i * density P q d a (x i) w
def amplitude (s : Finset ι) (m x : ι → ℝ) (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) :=
  ∑ i ∈ s, m i * profile P q 0 d a (x i)
lemma bandEq (s : Finset ι) (m x : ι → ℝ) (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) (w : ℝ) :
    band s m x P q d a w = P.f (P.atStyle w a.1).1 *
      style s m x P (P.C (P.atStyle w a.1)) a.2.2 (P.wrap (disp q d a + w)) := by
  have he : pairStyle P q 0 d 0 a w =
      (P.atStyle w a.1,(P.wrap (disp q d a + w),a.2.2)) := by
    simp only [pairStyle,Palette.atStyle,disp,zero_add,sub_zero,
      show w + shift q - d + a.2.1 = shift q - d + a.2.1 + w by ring]
  unfold style band
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [density,he,Palette.ff]
  ring
abbrev W := volume.restrict (Set.Ioc (0:ℝ) width)
lemma ampEq (s : Finset ι) (m x : ι → ℝ) (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) :
    amplitude s m x P q d a = ∫ w, cut (d-shift q) (band s m x P q d a) w ∂W := by
  have hi (i : ι) : Integrable (fun w => m i * cut (d-shift q) (density P q d a (x i)) w) W :=
    ((density_integrable P q d a (x i)).indicator measurableSet_Ioc).const_mul _
  unfold amplitude
  simp_rw [profile_eq, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  by_cases hw : w ∈ Set.Ioc (d-shift q) (d-shift q+width) <;> simp [cut,hw,band]
lemma ampInt (s : Finset ι) (m x : ι → ℝ) (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) :
    Integrable (cut (d-shift q) (band s m x P q d a)) W :=
  (integrable_finsetSum s (fun i _ => (density_integrable P q d a (x i)).const_mul (m i))).indicator
    measurableSet_Ioc
open FlipRect FlipReduction Conjectures.Bsd.SeedEc
lemma reward_eq (e : Env) (P : Palette) (d : ℝ) (a : Two) (q : PPIdx) (hq : q ∈ zone d) :
    clipReward P (echoTracks Set.univ e.θ) q 0 d 0 a 1 = profile P q 0 d a (e.θ q.1) := by
  have hR : Petite.Canonical (echoTracks Set.univ e.θ) := by intro p hp; rfl
  have hang : ppAngle e.θ q = e.θ q.1 := by simp [ppAngle,ppow,(coord hq).1]
  rw [clip_signed hR _ _ (Set.mem_univ _), hang, profile,profile,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [cov_signed (e.θ q.1),mul_left_comm]
def sectionPrimes (t : ℝ) (closed : Bool) : Finset PPIdx :=
  (finite_shift_le t).toFinset.filter (fun q => q.2 = false ∧ (closed = true ∨ shift q < t))
lemma mem_section (t : ℝ) (closed : Bool) (q : PPIdx) :
    q ∈ sectionPrimes t closed ↔
      shift q ≤ t ∧ q.2 = false ∧ (closed = true ∨ shift q < t) := by
  rw [sectionPrimes,mem_filter,Set.Finite.mem_toFinset]
  rfl
lemma in_exp (p : Nat.Primes) (t : ℝ) (c : Bool) :
    p ∈ primesBelow (exp t) c ↔ logp p ≤ t ∧ (c = true ∨ logp p < t) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [primesBelow,mem_filter,Set.Finite.mem_toFinset]
  change ((p.val:ℝ) ≤ exp t ∧ _) ↔ _
  rw [← Real.log_le_iff_le_exp hp, ← Real.log_lt_iff_lt_exp hp]
  rfl
lemma section_image (t : ℝ) (c : Bool) :
    sectionPrimes t c = (primesBelow (exp t) c).image (fun p => (p,false)) := by
  ext q
  rcases q with ⟨p,b⟩
  cases b <;> simp [mem_section,mem_image,in_exp,shift,ppow]
lemma abs_int_cast (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
lemma cosine_term (e : Env) (p : Nat.Primes) (n : ℤ) (ho : Odd n) :
    hue e.flip (p,false) * cos ((n:ℝ) * e.θ p) =
      cos ((n.natAbs:ℝ) * arccos ((twistedTrace e p:ℝ) / (2 * √(p.val:ℝ)))) := by
  have h (z : ℝ) : cos ((n.natAbs:ℝ)*z) = cos ((n:ℝ)*z) := by
    rw [abs_int_cast]
    rcases le_total 0 (n:ℝ) with hh|hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_nonpos hh,neg_mul,cos_neg]
  rw [h]
  cases hf : e.flip p
  · simp only [hue, ppow, twistedTrace, hf,Bool.false_eq_true,ite_false,pow_one,one_mul,Model.θ]
  · simp only [hue,ppow,twistedTrace,hf,Bool.false_eq_true,ite_false,ite_true,pow_one,Int.cast_neg,
      neg_div, arccos_neg, mul_sub, cos_sub,cos_int_mul_pi,sin_int_mul_pi,ho.neg_one_zpow,
      zero_mul,add_zero,Model.θ]
end FlipHarm
end
end

-- Joint10
section
noncomputable section
open Real Finset Filter
open Conjectures.Bsd.SeedEc FlipHarm FlipRect
namespace ShortPhase.PrimePair.OddEuler

def invLog (k : ℕ) := (log (max (k:ℝ) 2))⁻¹
lemma inv_mono {i j : ℕ} (h : i ≤ j) : invLog j ≤ invLog i := by
  unfold invLog
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (log_pos (by grind))
  exact log_le_log (by grind) (max_le_max (by exact_mod_cast h) le_rfl)
lemma inv_pos (k : ℕ) : 0 ≤ invLog k := by
  unfold invLog
  exact inv_nonneg.mpr (log_nonneg (by grind))
lemma inv_max (k : ℕ) : invLog k ≤ 2 := by
  apply (inv_mono (Nat.zero_le k)).trans
  unfold invLog
  rw [Nat.cast_zero,max_eq_right (by norm_num),inv_le_comm₀ (by linarith [log_two_gt_d9]) (by norm_num)]
  linarith [log_two_gt_d9]
lemma inv_tel (N i : ℕ) (h : i ≤ N) :
    invLog i = invLog N +
      ∑ k ∈ range N, (invLog k - invLog (k+1)) * (if i ≤ k then 1 else 0) := by
  induction N with
  | zero => simp [show i = 0 by omega]
  | succ N ih =>
    rw [sum_range_succ]
    by_cases e : i ≤ N
    · rw [ite_eq_left e,mul_one]
      linarith [ih e]
    · have k : ∑ j ∈ range N, (invLog j-invLog (j+1)) * (if i ≤ j then 1 else 0) = 0 :=
        sum_eq_zero fun j hj => by
          have := mem_range.mp hj
          rw [ite_eq_right (by omega),mul_zero]
      rw [k,ite_eq_right e,mul_zero,show i=N+1 by omega]
      ring
lemma deweight {ι : Type} (s : Finset ι) (x : ι → ℕ) (v : ι → ℝ)
    (N : ℕ) (h : ∀ i ∈ s, x i ≤ N) {B : ℝ} (hb : 0 ≤ B)
    (w : ∀ k : ℕ, k ≤ N → |∑ i ∈ s, if x i ≤ k then v i else 0| ≤ B) :
    |∑ i ∈ s, invLog (x i) * v i| ≤ 2*B := by
  let δ (k : ℕ) := invLog k - invLog (k+1)
  have z (k : ℕ) : 0 ≤ δ k := sub_nonneg.mpr (inv_mono (Nat.le_succ k))
  have a : |∑ i ∈ s, v i| ≤ B := by
    have t := w N le_rfl
    rw [sum_congr rfl (fun i hi => ite_eq_left (h i hi))] at t
    exact t
  have id : (∑ i ∈ s, invLog (x i) * v i) =
      invLog N * (∑ i ∈ s, v i) +
      ∑ k ∈ range N, δ k * (∑ i ∈ s, if x i ≤ k then v i else 0) := by
    simp only [mul_sum]
    rw [sum_comm (s := range N), ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [inv_tel N _ (h i hi),add_mul,sum_mul]
    simp [δ,ite_mul,mul_ite]
  rw [id]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (inv_pos _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left a (inv_pos N))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun k => δ k * B) ?_))).trans
  · rw [← sum_mul,← add_mul]
    have tel : invLog N + ∑ k ∈ range N, δ k = invLog 0 := by
      simpa [δ] using (inv_tel N 0 (by omega)).symm
    rw [tel]
    exact mul_le_mul_of_nonneg_right (inv_max _) hb
  · intro k hk
    rw [abs_mul,abs_of_nonneg (z k)]
    exact mul_le_mul_of_nonneg_left (w k (mem_range.mp hk).le) (z k)
/-- Index the prime powers occurring in log Euler coefficients. -/
abbrev Index := Nat.Primes ⊕ (Σ _ : ℕ, Nat.Primes)
def atoms (N : ℕ) : Finset Index :=
  (primesBelow (N:ℝ) true).disjSum
    ((range ⌊2*log N⌋₊).sigma fun k => primesBelow (exp (log N / (k+2:ℝ))) true)
def prime : Index → Nat.Primes := Sum.elim id Sigma.snd
def degree : Index → ℕ := Sum.elim (fun _ => 1) (fun q => q.1+2)
def size (i : Index) := (prime i).val ^ degree i
def weight (e : Env) (n : ℕ) (i : Index) :=
  log (prime i).val * symTrace n ((degree i : ℝ) * angle e (prime i))
lemma positive (i : Index) : 0 < degree i := by
  cases i <;> simp [degree]
lemma size_lower (i : Index) : 2 ≤ size i :=
  (prime i).property.two_le.trans
    (le_self_pow₀ (prime i).property.one_lt.le (positive i).ne')
lemma size_upper {N : ℕ} (hn : 2 ≤ N) (i : Index) (hi : i ∈ atoms N) : size i ≤ N := by
  cases i with
  | inl p =>
    simp only [atoms,inl_mem_disjSum,mem_primes] at hi
    simpa [size,prime,degree] using (Nat.cast_le (α := ℝ)).mp hi.1
  | inr q =>
    obtain ⟨j,p⟩ := q
    simp only [atoms,inr_mem_disjSum,mem_sigma,mem_primes] at hi
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) p.val) hi.2.1 (j+2)
    rw [← exp_nat_mul] at h
    push_cast at h
    rw [mul_div_cancel₀ _ (by positivity : (j:ℝ)+2 ≠ 0),
        exp_log (by positivity : 0 < (N:ℝ))] at h
    change p.val^(j+2) ≤ N
    exact_mod_cast h
lemma expand (e : Env) (n N : ℕ) : logSum e n N =
    ∑ i ∈ atoms N, invLog (size i) * weight e n i := by
  have aux (i : Index) : invLog (size i) * weight e n i =
      coeff e n (degree i) (prime i) := by
    have hp : (2:ℝ) ≤ (prime i).val := by exact_mod_cast (prime i).property.two_le
    have hp' : 0 < log (prime i).val := log_pos (by linarith)
    have hd : 0 < (degree i:ℝ) := by exact_mod_cast positive i
    rw [invLog,max_eq_left (by exact_mod_cast size_lower i),size,Nat.cast_pow,log_pow,weight,coeff]
    field_simp
  simp_rw [aux]
  rw [atoms,sum_disjSum,sum_sigma]
  unfold logSum higher
  simp [degree,prime,coeff]
def psi (e : Env) (n N k : ℕ) :=
  ∑ i ∈ atoms N, if size i ≤ k then weight e n i else 0
end ShortPhase.PrimePair.OddEuler
end
noncomputable section
open Real Finset Filter
open Conjectures.Bsd.SeedEc
namespace ShortPhase.PrimePair.OddEuler

def sizeBound (C : ℝ) (n N : ℕ) := C * (1 + log N)^8 * ((n:ℝ)+1)
end OddEuler
end PrimePair
end ShortPhase
end
end

-- OddGood
section
noncomputable section
open Real Finset Filter
open Conjectures.Bsd.SeedEc FlipHarm FlipRect
namespace ShortPhase.PrimePair.OddEuler

lemma degree_upper (N : ℕ) (i : Index) (hi : i ∈ atoms N) :
    degree i ≤ ⌊2*log N⌋₊ + 1 := by
  cases i with
  | inl p => simp [degree]
  | inr q =>
    obtain ⟨k,p⟩ := q
    simp only [atoms,inr_mem_disjSum,mem_sigma,mem_range] at hi
    change k+2 ≤ _
    omega
lemma tag_inj : Function.Injective (fun i : Index => (prime i,degree i)) := by
  rintro (p|⟨k,p⟩) (q|⟨l,q⟩) <;> simp [prime,degree]; grind
lemma bad_count (S : Finset Nat.Primes) (N : ℕ) :
    #((atoms N).filter fun i => prime i ∈ S) ≤ S.card * (⌊2*log N⌋₊+1) := by
  have eq : #(S ×ˢ Icc 1 (⌊2*log N⌋₊+1)) = S.card * (⌊2*log N⌋₊+1) := by
    simp [Nat.card_Icc]
  rw [← eq]
  apply card_le_card_of_injOn (fun i => (prime i,degree i)) _ tag_inj.injOn
  intro i hi
  obtain ⟨l,r⟩ := mem_filter.mp hi
  exact mem_product.mpr ⟨r,mem_Icc.mpr ⟨positive i,degree_upper N i l⟩⟩
def goodPsi (e : Env) (n N k : ℕ) :=
  ∑ i ∈ (atoms N).filter (fun i => prime i ∉ e.bad), if size i ≤ k then weight e n i else 0
def goodIntegral (e : Env) (n N : ℕ) (x : ℝ) :=
  ∑ i ∈ (atoms N).filter (fun i => prime i ∉ e.bad), weight e n i * max (x - size i) 0
lemma good_jump (e : Env) (n N k : ℕ) :
    goodIntegral e n N (k+1) - goodIntegral e n N k = goodPsi e n N k := by
  unfold goodIntegral goodPsi
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split
  next h =>
    have t : (size i : ℝ) ≤ k := by exact_mod_cast h
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  next h =>
    have t : (k:ℝ)+1 ≤ size i := by exact_mod_cast (show k+1 ≤ size i by omega)
    rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
lemma bad_bound (e : Env) (n k N : ℕ) (hn : 2 ≤ N) :
    |psi e n N k - goodPsi e n N k| ≤
      sizeBound (2*e.bad.card) n N * √N := by
  have q : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have l := log_natCast_nonneg N
  unfold psi goodPsi
  rw [← sum_filter_add_sum_filter_not (atoms N) (fun i => prime i ∈ e.bad),add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (g := fun _ => log N * ((n:ℝ)+1)) ?_)
  · rw [sum_const,nsmul_eq_mul]
    have c : ((#((atoms N).filter fun i => prime i ∈ e.bad)):ℝ) ≤
        (e.bad.card:ℝ)*(2*log N+1) := by
      have b := (Nat.cast_le (α := ℝ)).mpr (bad_count e.bad N)
      push_cast at b
      exact b.trans (mul_le_mul_of_nonneg_left
        (by linarith [Nat.floor_le (by positivity : 0 ≤ 2*log N)]) (by positivity))
    apply (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ log N * ((n:ℝ)+1))).trans
    have w : (2*log N+1)*log N ≤ 2*(1+log N)^8 := by
      have y : (1+log N)^2 ≤ (1+log N)^8 :=
        pow_le_pow_right₀ (by linarith) (by decide)
      nlinarith
    apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ sizeBound (2*e.bad.card) n N by
      unfold sizeBound; positivity) (show 1 ≤ √N by simpa using sqrt_le_sqrt q))
    unfold sizeBound
    linarith only [mul_le_mul_of_nonneg_right w
      (show 0 ≤ (e.bad.card:ℝ)*((n:ℝ)+1) by positivity)]
  · intro i hi
    split
    · rw [weight,abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
      have s : (prime i).val ≤ N :=
        (le_self_pow₀ (prime i).property.one_lt.le (positive i).ne').trans
          (size_upper hn i (mem_filter.mp hi).1)
      exact mul_le_mul (log_le_log (by exact_mod_cast (prime i).property.pos) (by exact_mod_cast s))
        (trace_abs n _) (abs_nonneg _) l
    · rw [abs_zero]
      positivity
end OddEuler
end PrimePair
end ShortPhase
end
end

-- Curve10
section
noncomputable section
open Real Finset Filter Polynomial.Chebyshev
open Conjectures.Bsd.SeedEc Conjectures.Bsd.SeedTests.Window FlipHarm FlipRect
namespace ShortPhase.PrimePair.OddEuler

def sym (A B : ℂ) (n : ℕ) := ∑ j ∈ range (n+1), A^j * B^(n-j)
lemma sym_succ (A B : ℂ) (n : ℕ) :
    sym A B (n+1) = sym A B n * B + A^(n+1) := by
  unfold sym
  rw [sum_range_succ, Nat.sub_self,pow_zero,mul_one,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i = n-i+1 by have := mem_range.mp hi; omega,pow_succ,mul_assoc]
lemma sym_eq (A B : ℂ) (t : ℝ) (ab : A*B=1) (s : A+B=2*(cos t : ℝ)) (n : ℕ) :
    sym A B n = (symTrace n t : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sym,symTrace]
  | one =>
    rw [sym_succ]
    simp [sym,symTrace,add_comm B A,s]
  | more n h h' =>
    have eq : sym A B (n+2) = (A+B)*sym A B (n+1) - sym A B n := by
      rw [sym_succ A B (n+1),sym_succ A B n,pow_succ A (n+1)]
      linear_combination -sym A B n * ab
    rw [eq,s,h,h']
    simp only [symTrace,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,U_add_two,Polynomial.eval_sub,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
def phase (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
lemma phase_add (t : ℝ) : phase t + phase (-t) = 2 * (cos t : ℝ) := by
  unfold phase
  rw [Complex.ofReal_neg,Complex.exp_mul_I,Complex.exp_mul_I,
    Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
  ring
lemma phase_mul (t : ℝ) : phase t * phase (-t) = 1 := by
  unfold phase
  rw [← Complex.exp_add,Complex.ofReal_neg,show (t:ℂ)*Complex.I + -t*Complex.I = 0 by ring,Complex.exp_zero]
lemma phase_pow (t : ℝ) (j : ℕ) : (phase t)^j = phase ((j:ℝ)*t) := by
  unfold phase
  rw [← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
lemma root_choice (A B : ℂ) (t : ℝ) (ab : A*B=1) (s : A+B=2*(cos t : ℝ)) :
    (A=phase t ∧ B=phase (-t)) ∨ (A=phase (-t) ∧ B=phase t) := by
  have e := s.trans (phase_add t).symm
  have q : (A-phase t)*(A-phase (-t)) = 0 := by
    linear_combination A * e - ab + phase_mul t
  rcases mul_eq_zero.mp q with h|h
  · left
    exact ⟨sub_eq_zero.mp h, by rw [sub_eq_zero.mp h] at e; exact add_left_cancel e⟩
  · right
    exact ⟨sub_eq_zero.mp h, by rw [sub_eq_zero.mp h,add_comm (phase (-t)) B] at e; exact add_right_cancel e⟩
def factor (W : WeierstrassCurve ℤ) (p : Nat.Primes) (A B : ℂ) : Prop :=
  A*B = 1 ∧ A+B = (curveTrace W p:ℂ) / (√(p.val:ℝ):ℂ)
lemma angle_eq (e : Env) (p : Nat.Primes) (hp : p ∉ e.bad) :
    2*√(p.val:ℝ)*cos (angle e p) = (curveTrace (ShortFrob.curve e true) p:ℝ) := by
  rw [← ShortFrob.curve_cos e true p hp]
  unfold angle twistedTrace ShortFrob.tint colored
  split
  next h =>
    rw [Int.cast_neg,neg_div,arccos_neg,cos_pi_sub]
    simp [h,Model.θ]
  next h => simp [h,Model.θ]
lemma roots (e : Env) (p : Nat.Primes) (hp : p ∉ e.bad) :
    factor (ShortFrob.curve e true) p (phase (angle e p)) (phase (-angle e p)) := by
  refine ⟨phase_mul _,?_⟩
  rw [phase_add]
  have pos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (by positivity : √(p.val:ℝ) ≠ 0))).mpr
  have h := congrArg Complex.ofReal (angle_eq e p hp)
  push_cast at h
  rw [← h,Complex.ofReal_cos]
  ring
lemma sym_power (e : Env) (p : Nat.Primes) (hp : p ∉ e.bad) (A B : ℂ)
    (hf : factor (ShortFrob.curve e true) p A B) (n k : ℕ) :
    (∑ j ∈ range (n+1), (A^j * B^(n-j))^k) =
      (symTrace n ((k:ℝ)*angle e p) : ℂ) := by
  have eq : A+B = 2*(cos (angle e p):ℝ) :=
    (hf.2.trans (roots e p hp).2.symm).trans (phase_add _)
  have q : (A^k+B^k) = 2*(cos ((k:ℝ)*angle e p):ℝ) := by
    rcases root_choice A B _ hf.1 eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [phase_pow,phase_pow,mul_neg,phase_add]
    · rw [add_comm,phase_pow,phase_pow,mul_neg,phase_add]
  rw [← sym_eq _ _ _ (show A^k * B^k = 1 by rw [← mul_pow,hf.1,one_pow]) q n]
  unfold sym
  apply sum_congr rfl
  intro i _
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm i k,mul_comm (n-i) k]
theorem mem_atoms {N : ℕ} (hn : 2 ≤ N) (i : Index) :
    i ∈ atoms N ↔ size i ≤ N := by
  refine ⟨size_upper hn i,?_⟩
  cases i with
  | inl p =>
    simp [size,prime,degree,atoms,mem_primes]
  | inr q =>
    obtain ⟨k,p⟩ := q
    intro h
    change p.val^(k+2) ≤ N at h
    have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have pp : 0 < (p.val:ℝ) := by linarith
    have j := log_le_log (show 0 < (p.val:ℝ)^(k+2) by positivity)
      (show (p.val:ℝ)^(k+2) ≤ N by exact_mod_cast h)
    rw [log_pow] at j
    have t : (1:ℝ)/2 ≤ log p.val :=
      le_trans (by linarith [log_two_gt_d9]) (log_le_log (by norm_num) hp)
    have y : ((k+2:ℕ):ℝ) ≤ 2 * log N := by
      linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) (k+2))]
    simp only [atoms,inr_mem_disjSum,mem_sigma,mem_range,mem_primes,true_or,and_true]
    refine ⟨by have := Nat.le_floor y; omega,?_⟩
    rw [← log_le_iff_le_exp pp, le_div_iff₀ (by positivity)]
    push_cast at j
    linarith
end OddEuler
end PrimePair
end ShortPhase
end
end

-- Site10
section
open AnalyticNumberTheory.RiemannZeta Conjectures.Bsd.SeedEc FlipReduction
namespace ShortPhase.PrimePair
theorem both_from_rh (rh : RiemannHypothesis)
    (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
    ¬e.Untwisted → Remote e.θ e.flip) : FlipGoal ∧ ClearGoal := by
  refine both_sources rh riemannHypothesisProp_iff_mathlib
    (fun {_} => xi_eq_zero_iff) xi_ne_zero_ofReal ?_ h
  intro hz hr
  obtain ⟨C,hC,H⟩ := Conjectures.Bsd.ClosureHwGroupedEndpointKernelEcho hz
    (fun s hs => hr s hs.1 hs.2.1 hs.2.2)
  exact ⟨C,hC,H⟩
end PrimePair
end ShortPhase
end

-- OddLocal
section
noncomputable section
open Real Finset Filter
open Conjectures.Bsd.SeedEc FlipHarm
namespace ShortPhase.PrimePair.OddEuler

def eigen (A B : ℂ) (n j : ℕ) := A^j * B^(n-j)
def locDen (p : Nat.Primes) (A B : ℂ) (n : ℕ) (s : ℂ) :=
  ∏ j ∈ range (n+1), (1 - eigen A B n j * (p.val:ℂ)^(-s))
lemma root_norm (e : Env) (p : Nat.Primes) (hp : p ∉ e.bad) (A B : ℂ)
    (hf : factor (ShortFrob.curve e true) p A B) : ‖A‖ = 1 ∧ ‖B‖ = 1 := by
  have eq : A+B = 2*(cos (angle e p):ℝ) :=
    (hf.2.trans (roots e p hp).2.symm).trans (phase_add _)
  rcases root_choice A B _ hf.1 eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [phase,Complex.norm_exp_ofReal_mul_I,and_self]
lemma loc_abs (p : Nat.Primes) (A B : ℂ) (hn : ‖A‖ = 1 ∧ ‖B‖ = 1)
    (n j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖eigen A B n j * (p.val:ℂ)^(-s)‖ < 1 := by
  rw [eigen,norm_mul,norm_mul,norm_pow,norm_pow,hn.1,hn.2,one_pow,one_pow,one_mul,one_mul,
    Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
  exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (neg_lt_zero.mpr hs)
lemma ne_one_sub {z : ℂ} (h : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro e
  rw [← sub_eq_zero.mp e,norm_one] at h
  exact lt_irrefl _ h
lemma loc_ne (p : Nat.Primes) (A B : ℂ) (hn : ‖A‖ = 1 ∧ ‖B‖ = 1)
    (n : ℕ) {s : ℂ} (hs : 0 < s.re) : locDen p A B n s ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => ne_one_sub (loc_abs p A B hn n j hs)
lemma dprod (p : Nat.Primes) (f : ℕ → ℂ) (r : Finset ℕ) (s : ℂ)
    (h : ∀ i ∈ r, ‖f i * (p.val:ℂ)^(-s)‖ < 1) :
    HasDerivAt (fun z : ℂ => ∏ i ∈ r, (1 - f i * (p.val:ℂ)^(-z)))
      ((∏ i ∈ r, (1 - f i * (p.val:ℂ)^(-s))) *
        ((log p.val:ℂ) * ∑ i ∈ r, (f i * (p.val:ℂ)^(-s))/(1-f i * (p.val:ℂ)^(-s)))) s := by
  induction r using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1:ℂ)
  | @insert i r hi ih =>
    have p0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    have pu : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.pos.ne'
    have w := ((hasDerivAt_id' s).neg.const_cpow (Or.inl pu)).const_mul (f i)
    have dg := (w.const_sub 1).fun_mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
    have ne := ne_one_sub (h i (mem_insert_self _ _))
    simp only [prod_insert hi,sum_insert hi]
    convert dg using 1
    rw [show Complex.log (p.val:ℂ) = (log p.val:ℂ) by
      simp]
    simp only [Pi.neg_apply]
    field_simp
theorem local_series (e : Env) (p : Nat.Primes) (hp : p ∉ e.bad) (A B : ℂ)
    (hf : factor (ShortFrob.curve e true) p A B) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ => (log p.val:ℂ) * (symTrace n (((k+1:ℕ):ℝ)*angle e p):ℂ) *
      ((p.val:ℂ)^(-s))^(k+1))
      (deriv (locDen p A B n) s / locDen p A B n s) := by
  have hn := root_norm e p hp A B hf
  have H (j : ℕ) := loc_abs p A B hn n j hs
  have D := dprod p (eigen A B n) (range (n+1)) s (fun j _ => H j)
  let z (j : ℕ) := eigen A B n j * (p.val:ℂ)^(-s)
  have he : deriv (locDen p A B n) s =
      locDen p A B n s * ((log p.val:ℂ) * ∑ j ∈ range (n+1), z j/(1-z j)) := D.deriv
  rw [he,mul_div_cancel_left₀ _ (loc_ne p A B hn n hs)]
  have a (j : ℕ) : HasSum (fun k : ℕ => (z j)^(k+1)) (z j/(1-z j)) := by
    rw [div_eq_mul_inv]
    exact ((hasSum_geometric_of_norm_lt_one (H j)).mul_left (z j)).congr_fun
      fun k => pow_succ' _ _
  apply ((hasSum_sum (s := range (n+1)) (fun j _ => a j)).mul_left (log p.val:ℂ)).congr_fun
  intro k
  rw [← sym_power e p hp A B hf n (k+1),mul_assoc, sum_mul]
  simp only [z,eigen,mul_pow]
end OddEuler
end PrimePair
end ShortPhase
end
end

-- OddGlobal
section
noncomputable section
open Real Finset Filter
open Conjectures.Bsd.SeedEc FlipHarm
namespace ShortPhase.PrimePair.OddEuler

abbrev Good (e : Env) := {p : Nat.Primes // p ∉ e.bad}
lemma prime_series (e : Env) {d : ℝ} (hd : 1 < d) :
    Summable (fun p : Good e => (p.val.val:ℝ)^(-d)) := by
  have j : Function.Injective (fun p : Good e => p.val.val) :=
    Subtype.val_injective.comp Subtype.val_injective
  exact (Real.summable_nat_rpow.mpr (show -d < -1 by linarith)).comp_injective j
lemma log_series (e : Env) {d : ℝ} (hd : 1 < d) :
    Summable (fun p : Good e => log (p.val.val:ℝ) * (p.val.val:ℝ)^(-d)) := by
  let u := (d-1)/2
  have hu : 0 < u := by unfold u; linarith
  have j := (prime_series e (show 1 < d-u by unfold u; linarith)).mul_right u⁻¹
  apply Summable.of_nonneg_of_le _ _ j
  · intro p
    exact mul_nonneg (log_natCast_nonneg _) (by positivity)
  intro p
  have hp : 0 < (p.val.val:ℝ) := by exact_mod_cast p.val.property.pos
  apply (mul_le_mul_of_nonneg_right (log_le_rpow_div hp.le hu)
    (by positivity : 0 ≤ (p.val.val:ℝ)^(-d))).trans
  rw [show -(d-u) = u + -d by ring,Real.rpow_add hp]
  exact le_of_eq (by ring)
lemma half_power (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    (p.val:ℝ)^(-s.re) ≤ 1/2 := by
  have t : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  apply (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (p.val:ℝ) by linarith)
    (show -s.re ≤ -1 by linarith)).trans
  rw [Real.rpow_neg_one]
  simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) t
def term (e : Env) (n : ℕ) (s : ℂ) (i : Good e × ℕ) :=
  (log i.1.val.val:ℂ) * (symTrace n (((i.2+1:ℕ):ℝ)*angle e i.1.val):ℂ) *
    ((i.1.val.val:ℂ)^(-s))^(i.2+1)
lemma term_norm (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) (i : Good e × ℕ) :
    ‖term e n s i‖ ≤ (log i.1.val.val * (i.1.val.val:ℝ)^(-s.re) * ((n:ℝ)+1)) * (1/2)^i.2 := by
  have hp := i.1.val.property.pos
  rw [term,norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (log_natCast_nonneg _),Complex.norm_natCast_cpow_of_pos hp,
    Complex.neg_re,pow_succ]
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (trace_abs _ _) (log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (half_power _ hs) i.2)
      (by positivity)) (by positivity) (mul_nonneg (log_natCast_nonneg _) (by positivity)))
  exact le_of_eq (by ring)
theorem absolute (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (term e n s) := by
  apply Summable.of_norm_bounded _ (term_norm e n hs)
  have a := (log_series e hs).mul_right ((n:ℝ)+1)
  have b := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact a.mul_of_nonneg b.summable (fun p =>
    mul_nonneg (mul_nonneg (log_natCast_nonneg p.val.val) (by positivity)) (by positivity))
      (fun k => by dsimp; positivity)
lemma small_prod (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) (f : ℕ → ℂ)
    (h : ∀ i, ‖f i‖ ≤ r) (m : ℕ) :
    ‖(∏ i ∈ range m, (1 - f i)) - 1‖ ≤ 3^m*r := by
  induction m with
  | zero => simpa using hr
  | succ m ih =>
    let y := ∏ i ∈ range m, (1 - f i)
    rw [prod_range_succ,show y*(1-f m)-1=(y-1)*(1-f m)-f m by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hn : ‖1-f m‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith [h m])
    apply (add_le_add (mul_le_mul ih hn (norm_nonneg _) (by positivity)) (h m)).trans
    rw [pow_succ]
    linarith [le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=m))]
def canon (e : Env) (n : ℕ) (p : Good e) (s : ℂ) :=
  locDen p.val (phase (angle e p.val)) (phase (-angle e p.val)) n s
def globalDen (e : Env) (n : ℕ) (s : ℂ) := ∏' p : Good e, canon e n p s
lemma canon_diff (e : Env) (n : ℕ) (p : Good e) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (canon e n p) s := by
  have h := roots e p.val p.property
  exact (dprod p.val (eigen _ _ n) (range (n+1)) s
    (fun j _ => loc_abs p.val _ _ (root_norm e _ p.property _ _ h) n j (by linarith : 0 < s.re))).differentiableAt
lemma canon_ne (e : Env) (n : ℕ) (p : Good e) {s : ℂ} (hs : 1 < s.re) :
    canon e n p s ≠ 0 :=
  loc_ne p.val _ _ (root_norm e _ p.property _ _ (roots e p.val p.property)) n (by linarith : 0 < s.re)
lemma canon_bound (e : Env) (n : ℕ) (p : Good e) {d : ℝ} (hd : 1 < d)
    {s : ℂ} (hs : d ≤ s.re) :
    ‖canon e n p s - 1‖ ≤ 3^(n+1) * (p.val.val:ℝ)^(-d) := by
  have hp : (1:ℝ) < p.val.val := by exact_mod_cast p.val.property.one_lt
  apply small_prod _ (by positivity) (rpow_lt_one_of_one_lt_of_neg hp (by linarith)).le
    (fun i => eigen (phase (angle e p.val)) (phase (-angle e p.val)) n i * (p.val.val:ℂ)^(-s)) _ (n+1)
  intro i
  simp only [eigen,norm_mul,norm_pow,phase,Complex.norm_exp_ofReal_mul_I,one_pow,one_mul,
    Complex.norm_natCast_cpow_of_pos p.val.property.pos,Complex.neg_re]
  exact rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)
theorem global_ne (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    globalDen e n s ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable (f := fun p => canon e n p s - 1)
    (fun p => by simpa using canon_ne e n p hs)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => canon_bound e n p hs le_rfl) ((prime_series e hs).mul_left _))
  simpa [globalDen] using h
def right (d : ℝ) := {s : ℂ | d < s.re}
lemma right_open (d : ℝ) : IsOpen (right d) :=
  isOpen_lt continuous_const Complex.continuous_re
lemma canon_on (e : Env) (n : ℕ) (p : Good e) {d : ℝ} (hd : 1 < d) :
    DifferentiableOn ℂ (canon e n p) (right d) :=
  fun _ hz => (canon_diff e n p (hd.trans hz)).differentiableWithinAt
lemma uniform (e : Env) (n : ℕ) {d : ℝ} (hd : 1 < d) :
    MultipliableLocallyUniformlyOn (canon e n) (right d) := by
  have h := Summable.multipliableLocallyUniformlyOn_one_add
    (f := fun p s => canon e n p s - 1) (right_open d)
    ((prime_series e hd).mul_left ((3:ℝ)^(n+1)))
    (.of_forall fun p s hs => canon_bound e n p hd (le_of_lt hs))
    (fun p => (canon_on e n p hd).continuousOn.sub continuousOn_const)
  simpa using h
theorem global_diff (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (globalDen e n) s := by
  obtain ⟨d,hd,hd'⟩ := exists_between hs
  have h : DifferentiableOn ℂ (globalDen e n) (right d) :=
    (uniform e n hd).hasProdLocallyUniformlyOn.differentiableOn
      (.of_forall fun S => by
        simpa only [Finset.prod_fn] using
          (DifferentiableOn.finsetProd (u := S) (f := canon e n) (fun p _ => canon_on e n p hd))) (right_open d)
  exact h.differentiableAt ((right_open d).mem_nhds hd')
theorem global_series (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (term e n s) (logDeriv (globalDen e n) s) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hs
  have abs := absolute e n hs
  have eq (p : Good e) : (∑' k, term e n s (p,k)) = logDeriv (canon e n p) s :=
    (local_series e p.val p.property _ _ (roots e p.val p.property) n
      (by linarith : 0 < s.re)).tsum_eq
  have m : Summable (fun p => logDeriv (canon e n p) s) := abs.prod.congr eq
  rw [abs.hasSum_iff,abs.tsum_prod]
  exact (tsum_congr eq).trans (logDeriv_tprod_eq_tsum (right_open d) hd'
    (fun p => canon_ne e n p hs) (fun p => canon_on e n p hd) m
    (uniform e n hd) (global_ne e n hs)).symm
end OddEuler
end PrimePair
end ShortPhase
end
end

-- OddMellin
section
noncomputable section
open Real Finset Filter MeasureTheory
open Conjectures.Bsd.SeedEc FlipHarm
namespace ShortPhase.PrimePair.OddEuler

def kernel (s : ℂ) (y : ℝ) (x : ℝ) :=
  (x:ℂ)^(-s-1:ℂ) - (y:ℂ)*(x:ℂ)^(-s-2:ℂ)
lemma kernel_eq (s : ℂ) (y : ℝ) {x : ℝ} (hx : 0 < x) :
    kernel s y x = ((x-y:ℝ):ℂ)*(x:ℂ)^(-s-2:ℂ) := by
  unfold kernel
  rw [show -s-1 = 1+(-s-2) by ring,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_one,Complex.ofReal_sub,sub_mul]
lemma kernel_int {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (kernel s y) (Set.Ioi y) volume := by
  have m : (-s-1).re < -1 := by simp; linarith
  have n : (-s-2).re < -1 := by simp; linarith
  exact (integrableOn_Ioi_cpow_of_lt m hy).sub
    ((integrableOn_Ioi_cpow_of_lt n hy).const_mul _)
lemma kernel_value {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    ∫ x in Set.Ioi y, kernel s y x = (y:ℂ)^(-s)/(s*(s+1)) := by
  have m : (-s-1).re < -1 := by simp; linarith
  have n : (-s-2).re < -1 := by simp; linarith
  have sn : s ≠ 0 := by intro e; rw [e,Complex.zero_re] at hs; linarith
  have sp : s+1 ≠ 0 := by
    intro e
    have j := congrArg Complex.re e
    simp at j
    linarith
  unfold kernel
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt m hy)
      ((integrableOn_Ioi_cpow_of_lt n hy).const_mul _), integral_const_mul,
    integral_Ioi_cpow_of_lt m hy,integral_Ioi_cpow_of_lt n hy]
  have h : (y:ℂ)^(-s) = (y:ℂ)*(y:ℂ)^(-s-1:ℂ) := by
    simpa only [Complex.cpow_one,show (1:ℂ)+(-s-1) = -s by ring] using
      Complex.cpow_add 1 (-s-1) (Complex.ofReal_ne_zero.mpr hy.ne')
  rw [show -s-1+1= -s by ring, show -s-2+1 = -s-1 by ring,h,
    show -s-1 = -(s+1) by ring]
  field_simp
  ring
lemma kernel_mass {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    ∫ x in Set.Ioi y, ‖kernel s y x‖ ≤ ‖(y:ℂ)^(-s)‖ := by
  have m : -s.re-1 < -1 := by linarith
  apply (setIntegral_mono_on (kernel_int hs hy).norm (integrableOn_Ioi_rpow_of_lt m hy)
    measurableSet_Ioi ?_).trans
  · rw [integral_Ioi_rpow_of_lt m hy, Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
      sub_add_cancel,neg_div_neg_eq]
    exact div_le_self (by positivity) hs.le
  intro x hx
  have h : y < x := hx
  have p := hy.trans h
  rw [kernel_eq s y p,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x-y),
    Complex.norm_cpow_eq_rpow_re_of_pos p,Complex.sub_re,Complex.neg_re,Complex.re_ofNat]
  apply (mul_le_mul_of_nonneg_right (show x-y ≤ x by linarith)
    (by positivity : 0 ≤ x^(-s.re-2))).trans_eq
  simpa only [Real.rpow_one,show (1:ℝ)+(-s.re-2) = -s.re-1 by ring] using
    (Real.rpow_add p 1 (-s.re-2)).symm
def tag {e : Env} (i : Good e × ℕ) : Index :=
  match i.2 with
  | 0 => .inl i.1.val
  | k+1 => .inr ⟨k,i.1.val⟩
lemma tag_prime {e : Env} (i : Good e × ℕ) : prime (tag i) = i.1.val := by
  rcases i with ⟨p,_|k⟩ <;> rfl
lemma tag_deg {e : Env} (i : Good e × ℕ) : degree (tag i) = i.2+1 := by
  rcases i with ⟨p,_|k⟩ <;> rfl
lemma tag_unique (e : Env) : Function.Injective (tag (e:=e)) := by
  intro a b h
  apply Prod.ext
  · apply Subtype.ext
    rw [← tag_prime a, ← tag_prime b,h]
  · exact Nat.add_right_cancel (show a.2+1=b.2+1 by rw [← tag_deg a,← tag_deg b,h])
lemma tag_range {e : Env} {i : Index} (hi : prime i ∉ e.bad) : i ∈ Set.range (tag (e:=e)) := by
  rcases i with p|⟨k,p⟩
  · exact ⟨(⟨p,hi⟩,0),rfl⟩
  · exact ⟨(⟨p,hi⟩,k+1),rfl⟩
lemma term_eq (e : Env) (n : ℕ) (s : ℂ) (i : Good e × ℕ) :
    term e n s i = (weight e n (tag i):ℂ) * ((size (tag i):ℝ):ℂ)^(-s) := by
  have hp : 0 < (i.1.val.val:ℝ) := by exact_mod_cast i.1.val.property.pos
  rw [weight,size,tag_prime,tag_deg,Complex.ofReal_mul,Nat.cast_pow,
    ← Real.rpow_natCast,← Complex.cpow_mul_ofReal_nonneg hp.le,Complex.ofReal_natCast,
    Complex.ofReal_natCast,Complex.cpow_nat_mul]
  rfl
def piece (e : Env) (n : ℕ) (s : ℂ) (i : Good e × ℕ) (x : ℝ) :=
  (weight e n (tag i):ℂ) *
    (Set.Ioi (size (tag i):ℝ)).indicator (kernel s (size (tag i))) x
lemma tag_pos {e : Env} (i : Good e × ℕ) : 0 < (size (tag i):ℝ) := by
  exact_mod_cast (show 0 < size (tag i) by have := size_lower (tag i); omega)
lemma piece_int (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) (i : Good e × ℕ) :
    Integrable (piece e n s i) volume :=
  ((integrable_indicator_iff measurableSet_Ioi).mpr (kernel_int hs (tag_pos i))).const_mul _
lemma piece_value (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) (i : Good e × ℕ) :
    ∫ x : ℝ, piece e n s i x = term e n s i / (s*(s+1)) := by
  unfold piece
  rw [integral_const_mul,integral_indicator measurableSet_Ioi,kernel_value hs (tag_pos i),
    term_eq,mul_div_assoc]
lemma piece_mass (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) (i : Good e × ℕ) :
    ∫ x : ℝ, ‖piece e n s i x‖ ≤ ‖term e n s i‖ := by
  simp only [piece,norm_mul,norm_indicator_eq_indicator_norm]
  rw [integral_const_mul,integral_indicator measurableSet_Ioi,term_eq,norm_mul]
  exact mul_le_mul_of_nonneg_left (kernel_mass hs (tag_pos i)) (norm_nonneg _)
lemma sum_piece (e : Env) (n : ℕ) (s : ℂ) (x : ℝ) :
    (∑' i : Good e × ℕ, piece e n s i x) =
      (goodIntegral e n (max 2 ⌊x⌋₊) x:ℂ) * (x:ℂ)^(-s-2:ℂ) := by
  let F (i : Index) : ℂ :=
    if prime i ∉ e.bad then ((weight e n i * max (x-size i) 0:ℝ):ℂ) * (x:ℂ)^(-s-2:ℂ) else 0
  have supp : Function.support F ⊆ Set.range (tag (e:=e)) := by
    intro i hi
    apply tag_range
    intro h
    exact hi (by simp [F,h])
  have eq (i : Good e × ℕ) : piece e n s i x = F (tag i) := by
    have v : prime (tag i) ∉ e.bad := by rw [tag_prime]; exact i.1.property
    unfold F piece
    rw [ite_eq_left v]
    by_cases h : (size (tag i):ℝ) < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (size (tag i):ℝ) from h),kernel_eq s _ ((tag_pos i).trans h),
        max_eq_left (by linarith),Complex.ofReal_mul,mul_assoc]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (size (tag i):ℝ) from h),
        max_eq_right (by linarith)]
      simp
  rw [tsum_congr eq,(tag_unique e).tsum_eq supp,tsum_eq_sum (s:=atoms (max 2 ⌊x⌋₊)) ?_]
  · unfold goodIntegral
    rw [Complex.ofReal_sum,sum_mul,sum_filter]
  · intro i hi
    rw [mem_atoms (le_max_left _ _)] at hi
    have r : ⌊x⌋₊ < size i := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hi)
    have u : x ≤ (size i:ℝ) := by
      have z : (⌊x⌋₊:ℝ)+1 ≤ size i := by exact_mod_cast (show ⌊x⌋₊+1 ≤ size i from r)
      exact (Nat.lt_floor_add_one x).le.trans z
    simp [F,max_eq_right (sub_nonpos.mpr u)]
theorem mellinIdentity (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ∫ x : ℝ, (goodIntegral e n (max 2 ⌊x⌋₊) x:ℂ) * (x:ℂ)^(-s-2:ℂ) =
      logDeriv (globalDen e n) s / (s*(s+1)) := by
  have h := Summable.of_nonneg_of_le (fun i => integral_nonneg (fun x => norm_nonneg _))
    (piece_mass e n hs) (absolute e n hs).norm
  have j := integral_tsum_of_summable_integral_norm (piece_int e n hs) h
  simp_rw [piece_value e n hs,sum_piece] at j
  rw [← j]
  exact ((global_series e n hs).div_const _).tsum_eq
end OddEuler
end PrimePair
end ShortPhase
end
end

-- OddLine
section
noncomputable section
open Real Finset Filter MeasureTheory
open Conjectures.Bsd.SeedEc FlipHarm
namespace ShortPhase.PrimePair.OddEuler

lemma norm_sum_bound {ι : Type} (f : ι → ℂ) : ‖∑' i, f i‖ₑ ≤ ∑' i, ‖f i‖ₑ := by
  by_cases h : Summable f
  · apply le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp h.hasSum)
    exact Eventually.of_forall fun s => (eNorm_sum_le _ _).trans (sum_le_tsum s)
  · simp [tsum_eq_zero_of_not_summable h]
def smooth (e : Env) (n : ℕ) (x : ℝ) : ℂ := (goodIntegral e n (max 2 ⌊x⌋₊) x : ℂ)
set_option maxHeartbeats 1800000 in
lemma smooth_fixed (e : Env) (n : ℕ) (x : ℝ) (N : ℕ) (hn : 2 ≤ N) (hx : x < N+1) :
    smooth e n x = (goodIntegral e n N x:ℂ) := by
  unfold smooth goodIntegral
  congr 1
  have h : max 2 ⌊x⌋₊ ≤ N := max_le hn (by
    by_cases pos : 0 ≤ x
    · exact Nat.le_of_lt_succ ((Nat.floor_lt pos).mpr (by push_cast; exact hx))
    rw [Nat.floor_of_nonpos (lt_of_not_ge pos).le]
    exact Nat.zero_le _)
  apply sum_subset
  · apply filter_subset_filter
    intro i hi
    rw [mem_atoms hn]
    exact (size_upper (le_max_left _ _) i hi).trans h
  · intro i hi hi'
    have u : size i > ⌊x⌋₊ := by
      by_contra! q
      exact hi' (mem_filter.mpr ⟨(mem_atoms (le_max_left _ _) i).mpr
        (q.trans (le_max_right _ _)),(mem_filter.mp hi).2⟩)
    have v : x < size i := (Nat.lt_floor_add_one x).trans_le
      (by exact_mod_cast (show ⌊x⌋₊+1 ≤ size i from u))
    rw [max_eq_right (by linarith),mul_zero]
lemma smooth_cont (e : Env) (n : ℕ) (x : ℝ) : ContinuousAt (smooth e n) x := by
  let N := max 2 ⌊x⌋₊
  have a : x < N+1 := (Nat.lt_floor_add_one x).trans_le
    (by gcongr; exact le_max_right _ _)
  have he : smooth e n =ᶠ[nhds x] (fun t => (goodIntegral e n N t:ℂ)) :=
    (gt_mem_nhds a).mono fun t ht => smooth_fixed e n t N (le_max_left _ _) ht
  rw [continuousAt_congr he]
  unfold goodIntegral
  fun_prop
lemma converges (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (smooth e n) (-s-1) := by
  have h := Summable.of_nonneg_of_le (fun i => integral_nonneg (fun x => norm_nonneg _))
    (piece_mass e n hs) (absolute e n hs).norm
  have hF : Integrable (fun x => ∑' i, piece e n s i x) volume := by
    refine ⟨AEStronglyMeasurable.tsum (fun i => (piece_int e n hs i).1),?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    apply lt_of_le_of_lt (lintegral_mono fun x => norm_sum_bound (fun i => piece e n s i x))
    rw [lintegral_tsum (fun i => (piece_int e n hs i).1.eNorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (piece_int e n hs _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (fun x => norm_nonneg _)) h]
    exact ENNReal.ofReal_lt_top
  simp_rw [sum_piece,mul_comm (goodIntegral _ _ _ _:ℂ)] at hF
  simpa only [MellinConvergent,smooth,smul_eq_mul,show -s-1-1= -s-2 by ring] using
    (hF.integrableOn (s:=Set.Ioi 0))
lemma transform (e : Env) (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mellin (smooth e n) (-s-1) = logDeriv (globalDen e n) s / (s*(s+1)) := by
  rw [← mellinIdentity e n hs, mellin,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from h)]
    rw [show -s-1-1= -s-2 by ring,smul_eq_mul,mul_comm]
    rfl
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from h),← sum_piece]
    have z (i : Good e × ℕ) : piece e n s i x = 0 := by
      unfold piece
      rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (size (tag i):ℝ) from
        not_lt.mpr ((le_of_not_gt h).trans (tag_pos i).le)),mul_zero]
    simp_rw [z,tsum_zero]
def vertical (d y : ℝ) : ℂ := (d:ℂ) - y * Complex.I
lemma vr (d y : ℝ) : (vertical d y).re = d := by simp [vertical]
lemma vi (d y : ℝ) : (vertical d y).im = -y := by simp [vertical]
def quotient (e : Env) (n : ℕ) (s : ℂ) := logDeriv (globalDen e n) s / (s*(s+1))
def major (e : Env) (n : ℕ) (d : ℝ) :=
  ∑' i, ‖term e n (d:ℂ) i‖
lemma vertical_eq (e : Env) (n : ℕ) {d : ℝ} (hd : 1 < d) (y : ℝ) :
    mellin (smooth e n) (((-d-1:ℝ):ℂ)+y*Complex.I) =
      quotient e n (vertical d y) := by
  rw [show ((-d-1:ℝ):ℂ)+y*Complex.I = -vertical d y -1 by unfold vertical; push_cast; ring]
  exact transform e n (by rwa [vr])
lemma denominator (d y : ℝ) (hd : 1 < d) :
    1+y^2 ≤ ‖vertical d y * (vertical d y+1)‖ := by
  have h : 1+y^2 ≤ ‖vertical d y‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,vr,vi]
    nlinarith
  have g : ‖vertical d y‖ ≤ ‖vertical d y+1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,vr,vi]
    nlinarith
  rw [norm_mul]
  rw [sq ‖vertical d y‖] at h
  exact h.trans (mul_le_mul_of_nonneg_left g (norm_nonneg _))
lemma vertical_bound (e : Env) (n : ℕ) {d : ℝ} (hd : 1 < d) (y : ℝ) :
    ‖quotient e n (vertical d y)‖ ≤ major e n d * (1+y^2)⁻¹ := by
  have h : ‖logDeriv (globalDen e n) (vertical d y)‖ ≤ major e n d := by
    apply (global_series e n (by rwa [vr] : 1 < (vertical d y).re)).norm_le_of_bounded
      (absolute e n (show 1 < (d:ℂ).re from hd)).norm.hasSum
    intro i
    simp only [term,norm_mul,norm_pow,Complex.norm_natCast_cpow_of_pos i.1.val.property.pos,
      Complex.neg_re,vr,Complex.ofReal_re,le_refl]
  rw [quotient,norm_div,← div_eq_mul_inv]
  exact div_le_div₀ ((norm_nonneg _).trans h) h (by positivity) (denominator d y hd)
lemma vertical_cont (e : Env) (n : ℕ) {d : ℝ} (hd : 1 < d) :
    Continuous (fun y => quotient e n (vertical d y)) := by
  have d0 : DifferentiableOn ℂ (globalDen e n) (right 1) :=
    fun _ hs => (global_diff e n hs).differentiableWithinAt
  rw [continuous_iff_continuousAt]
  intro y
  have a : 1 < (vertical d y).re := by rwa [vr]
  have b := ((d0.deriv (right_open 1)).differentiableAt ((right_open 1).mem_nhds a)).continuousAt
  have c := b.div (global_diff e n a).continuousAt (global_ne e n a)
  have j : vertical d y * (vertical d y+1) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (denominator d y hd))
  have f : ContinuousAt (quotient e n) (vertical d y) :=
    c.div (show ContinuousAt (fun z : ℂ => z*(z+1)) (vertical d y) by fun_prop) j
  exact f.comp (show ContinuousAt (vertical d) y by unfold vertical; fun_prop)
theorem perron (e : Env) (n : ℕ) {d x : ℝ} (hd : 1 < d) (hx : 0 < x) :
    (1 / (2 * π) : ℝ) • (∫ y : ℝ, (x:ℂ)^(vertical d y+1) * quotient e n (vertical d y)) =
      smooth e n x := by
  have h : Complex.VerticalIntegrable (mellin (smooth e n)) (-d-1) := by
    unfold Complex.VerticalIntegrable
    simp_rw [vertical_eq e n hd]
    exact (integrable_inv_one_add_sq.const_mul (major e n d)).mono'
      (vertical_cont e n hd).aestronglyMeasurable (.of_forall (vertical_bound e n hd))
  have f := mellinInv_mellin_eq (-d-1) (smooth e n) hx
    (by rw [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one]; exact converges e n hd)
    h (smooth_cont e n x)
  unfold mellinInv at f
  have t (y : ℝ) : -(((-d-1:ℝ):ℂ)+y*Complex.I) = vertical d y + 1 := by
    unfold vertical
    push_cast
    ring
  simp_rw [vertical_eq e n hd,t,smul_eq_mul] at f
  exact f
end OddEuler
end PrimePair
end ShortPhase
end
end

-- OddRect
section
noncomputable section
open Real Set Filter MeasureTheory Complex
namespace ShortPhase.PrimePair.OddEuler

def rect (a b T : ℝ) := Icc a b ×ℂ Icc (-T) T
def V (f : ℂ → ℂ) (a T : ℝ) := ∫ y : ℝ in -T..T, f (a + y*I)
def H (f : ℂ → ℂ) (a b y : ℝ) := ∫ x : ℝ in a..b, f (x + y*I)
lemma contour (f : ℂ → ℂ) {a b T : ℝ} (hab : a ≤ b) (ht : 0 ≤ T)
    (hd : DifferentiableOn ℂ f (rect a b T)) :
    H f a b (-T) - H f a b T + I • V f b T - I • V f a T = 0 := by
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-T⟩ ⟨b,T⟩
    (by simpa only [uIcc_of_le hab,uIcc_of_le (show -T ≤ T by linarith),rect] using hd)
lemma inv_line {T P : ℝ} (ht : 0 ≤ T) (f : ℝ → ℂ)
    (h : ∀ y ∈ Icc 0 T, ‖f y‖ ≤ P * (1/(1+y))) :
    ‖∫ y : ℝ in (0:ℝ)..T, f y‖ ≤ P * Real.log (1+T) := by
  have c : ContinuousOn (fun y : ℝ => P*(1/(1+y))) (uIcc 0 T) := by
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun y hy => by change 1+y ≠ 0; linarith [hy.1]))
  apply (intervalIntegral.norm_integral_le_of_norm_le ht
    (.of_forall fun y hy => h y ⟨hy.1.le,hy.2⟩) c.intervalIntegrable).trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_left
      (fun x : ℝ => 1/x) 1, add_zero,integral_one_div_of_pos (by norm_num) (by linarith),div_one]
lemma contour_bound (f : ℂ → ℂ) {a b T P Q : ℝ} (hab : a ≤ b) (ht : 0 ≤ T)
    (hd : DifferentiableOn ℂ f (rect a b T))
    (left : ∀ y : ℝ, |y| ≤ T → ‖f (a+y*I)‖ ≤ P*(1/(1+|y|)))
    (edges : ∀ u ∈ Icc a b, ∀ y : ℝ, |y| = T → ‖f (u+y*I)‖ ≤ Q) :
    ‖V f b T‖ ≤ 2*(P*Real.log (1+T)) + 2*Q*(b-a) := by
  have horiz (y : ℝ) (hy : |y| = T) : ‖H f a b y‖ ≤ Q*(b-a) := by
    unfold H
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hab]
    exact fun x hx => edges x ⟨hx.1.le,hx.2⟩ y hy
  let g := fun y : ℝ => f (a+y*I)
  have c : ContinuousOn g (Icc (-T) T) := by
    apply hd.continuousOn.comp (show ContinuousOn (fun y : ℝ => (a:ℂ)+y*I) _ by fun_prop)
    intro y hy
    simpa [rect,Complex.mem_reProdIm,hab] using (show a ∈ Icc a b ∧ y ∈ Icc (-T) T from ⟨⟨le_rfl,hab⟩,hy⟩)
  have pos := inv_line (P:=P) ht g (fun y hy => by
    simpa [g,abs_of_nonneg hy.1] using left y (by simpa [abs_of_nonneg hy.1] using hy.2))
  have neg := inv_line (P:=P) ht (fun y => g (-y)) (fun y hy => by
    simpa [g,abs_neg,abs_of_nonneg hy.1] using left (-y) (by simpa [abs_of_nonneg hy.1] using hy.2))
  rw [intervalIntegral.integral_comp_neg g,neg_zero] at neg
  have main : ‖V f a T‖ ≤ 2*(P*Real.log (1+T)) := by
    change ‖∫ y : ℝ in -T..T, g y‖ ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0:ℝ))
      ((c.mono (by rw [uIcc_of_le (by linarith : -T ≤ 0)]; exact Icc_subset_Icc_right ht)).intervalIntegrable)
      ((c.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Icc_left (by linarith : -T ≤ 0))).intervalIntegrable)]
    exact (norm_add_le _ _).trans (by linarith)
  have e : I • V f b T = I • V f a T - (H f a b (-T) - H f a b T) := by
    linear_combination (norm := abel) contour f hab ht hd
  have w := (norm_sub_le (I • V f a T) (H f a b (-T) - H f a b T))
  rw [← e,norm_smul,norm_smul,norm_I,one_mul,one_mul] at w
  linarith only [main,w,norm_sub_le (H f a b (-T)) (H f a b T),
    horiz T (abs_of_nonneg ht),horiz (-T) (by rw [abs_neg,abs_of_nonneg ht])]
lemma tail_line {T U C : ℝ} (p : 0 < T) (q : T ≤ U) (hc : 0 ≤ C) (f : ℝ → ℂ)
    (h : ∀ y : ℝ, ‖f y‖ ≤ C * (1+y^2)⁻¹) :
    ‖∫ y in T..U, f y‖ ≤ C/T := by
  have hm : ∀ y ∈ uIcc T U, 0 < y := by
    rw [uIcc_of_le q]
    exact fun _ hy => p.trans_le hy.1
  have c : ContinuousOn (fun y : ℝ => C * y^((-2):ℝ)) (uIcc T U) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun y hy => .inl (hm y hy).ne'))
  apply (intervalIntegral.norm_integral_le_of_norm_le q _ c.intervalIntegrable).trans
  · rw [intervalIntegral.integral_const_mul,
      integral_rpow (.inr ⟨by norm_num,fun e => (lt_irrefl _) (hm _ e)⟩),
      show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one,Real.rpow_neg_one,div_eq_mul_inv C]
    have t := mul_nonneg hc (inv_nonneg.mpr (p.trans_le q).le)
    linarith
  · exact .of_forall fun y hy => by
      apply (h y).trans
      apply mul_le_mul_of_nonneg_left _ hc
      have y0 := p.trans hy.1
      rw [Real.rpow_neg (by positivity),Real.rpow_two]
      exact one_div_le_one_div_of_le (show 0 < y^2 by positivity) (show y^2 ≤ 1+y^2 by linarith)
        |>.trans_eq' (one_div _) |>.trans_eq (one_div _)
lemma truncate_line {T C : ℝ} (p : 0 < T) (hc : 0 ≤ C) (f : ℝ → ℂ) (hf : Integrable f)
    (h : ∀ y : ℝ, ‖f y‖ ≤ C * (1+y^2)⁻¹) :
    ‖∫ y, f y‖ ≤ ‖∫ y in -T..T, f y‖ + 2*(C/T) := by
  have l := intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id
  apply le_of_tendsto l.norm
  filter_upwards [eventually_ge_atTop T] with U q
  have a := tail_line p q hc f h
  have b := tail_line p q hc (fun y => f (-y)) (fun y => by simpa using h (-y))
  rw [intervalIntegral.integral_comp_neg f] at b
  change ‖∫ y in -U..U, f y‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=T) hf.intervalIntegrable hf.intervalIntegrable,
    ← intervalIntegral.integral_add_adjacent_intervals (a:=-U) (b:=-T) hf.intervalIntegrable hf.intervalIntegrable]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) a).trans
  linarith
end OddEuler
end PrimePair
end ShortPhase
end
end

-- OddShift
section
noncomputable section
open Real Set Filter MeasureTheory Complex
namespace ShortPhase.PrimePair.OddEuler

def diffKernel (k : ℝ) (s : ℂ) :=
  (((k+1:ℝ):ℂ)^(s+1) - (k:ℂ)^(s+1))/(s+1)
def delta (f : ℂ → ℂ) (k : ℝ) (s : ℂ) := diffKernel k s * (f s / s)
lemma diffKernel_le {k : ℝ} (hk : 0 < k) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖diffKernel k s‖ ≤ (k+1)^s.re := by
  unfold diffKernel
  rw [← integral_cpow (.inl (by linarith : -1 < s.re))]
  have aux : ∀ x ∈ uIoc k (k+1), ‖(x:ℂ)^s‖ ≤ (k+1)^s.re := by
    rw [uIoc_of_le (by linarith : k ≤ k+1)]
    intro x hx
    have hp := hk.trans hx.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]
    exact Real.rpow_le_rpow hp.le hx.2 hs
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const aux
lemma delta_diff {k : ℝ} (hk : 0 < k) {f : ℂ → ℂ} {a b T : ℝ} (ha : 0 < a)
    (h : DifferentiableOn ℂ f (rect a b T)) :
    DifferentiableOn ℂ (delta f k) (rect a b T) := by
  intro s hs
  have p : 0 < s.re := ha.trans_le ((mem_reProdIm.mp hs).1).1
  have ne : s ≠ 0 := by intro j; rw [j,zero_re] at p; linarith
  have j : s+1 ≠ 0 := by
    intro t
    have w := congrArg Complex.re t
    simp at w
    linarith
  have u : DifferentiableAt ℂ (fun z : ℂ => z+1) s := by fun_prop
  have v (x : ℝ) (hx : 0 < x) := u.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have w : DifferentiableAt ℂ (diffKernel k) s :=
    ((v (k+1) (by linarith)).sub (v k hk)).div u j
  exact w.differentiableWithinAt.mul ((h s hs).div differentiableWithinAt_id ne)
lemma delta_le {k : ℝ} (hk : 0 < k) {f : ℂ → ℂ} {s : ℂ} (hs : 1/2 ≤ s.re)
    {B : ℝ} (h : ‖f s‖ ≤ B) :
    ‖delta f k s‖ ≤ 3*(k+1)^s.re*B * (1/(1+|s.im|)) := by
  have hn : 1+|s.im| ≤ 3*‖s‖ :=
    by linarith [abs_re_le_norm s,abs_im_le_norm s,le_abs_self s.re]
  have hp : 0 < ‖s‖ := by linarith [abs_nonneg s.im]
  have b0 := (norm_nonneg _).trans h
  rw [delta,norm_mul,norm_div]
  apply (mul_le_mul (diffKernel_le hk (by linarith : 0 ≤ s.re))
    (div_le_div_of_nonneg_right h hp.le) (by positivity) (by positivity)).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ (k+1)^s.re * B by positivity)]
def edge (X : ℝ) := 1/2 + 1/(1+Real.log (2*X))
lemma edge_range {X : ℝ} (hx : 1 ≤ X) : 1/2 ≤ edge X ∧ edge X ≤ 2 := by
  have p := Real.log_nonneg (show 1 ≤ 2*X by linarith)
  unfold edge
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by linarith : 1 ≤ 1+Real.log (2*X))]
lemma edge_pow {X k : ℝ} (hx : 1 ≤ X) (hk : 0 < k) (u : k ≤ X) :
    (k+1)^edge X ≤ 6*√X := by
  have a : 0 < 2*X := by linarith
  have p := Real.log_nonneg (show 1 ≤ 2*X by linarith)
  apply (Real.rpow_le_rpow (by positivity : 0 ≤ k+1) (show k+1 ≤ 2*X by linarith)
    (by linarith [(edge_range hx).1] : 0 ≤ edge X)).trans
  rw [edge,Real.rpow_add a,← Real.sqrt_eq_rpow, Real.rpow_def_of_pos a]
  have e : Real.log (2*X)*(1/(1+Real.log (2*X))) ≤ 1 := by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have j : √(2*X) ≤ 2*√X := by
    have z := sqrt_le_sqrt (show 2*X ≤ 4*X by linarith)
    rwa [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ)=2 by norm_num] at z
  exact (mul_le_mul j (show Real.exp _ ≤ 3 by
    linarith [Real.exp_le_exp.mpr e,Real.exp_one_lt_d9]) (by positivity) (by positivity)).trans_eq
      (by ring)
lemma delta_bound {X k B : ℝ} {f : ℂ → ℂ} (hx : 1 ≤ X) (hk : 1 ≤ k) (u : k ≤ X)
    (hb : 0 ≤ B) (h : DifferentiableOn ℂ f (rect (edge X) 2 (X^3)))
    (bd : ∀ z ∈ rect (edge X) 2 (X^3), ‖f z‖ ≤ B) :
    ‖V (delta f k) 2 (X^3)‖ ≤ 200*(1+Real.log X)*√X*B := by
  have r := edge_range hx
  have kp : 0 < k := by linarith
  have step (a y : ℝ) (l : a ∈ Icc (edge X) 2) (q : |y| ≤ X^3) :
      ‖delta f k (a+y*I)‖ ≤ 3*(k+1)^a*B*(1/(1+|y|)) := by
    have w : ((a:ℂ)+y*I) ∈ rect (edge X) 2 (X^3) := by
      simpa only [rect,mem_reProdIm,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero, add_zero,add_im,mul_I_im,zero_add] using
        (show a ∈ Icc (edge X) 2 ∧ y ∈ Icc (-(X^3)) (X^3) from ⟨l,abs_le.mp q⟩)
    have v := delta_le kp (show 1/2 ≤ ((a:ℂ)+y*I).re by simpa using r.1.trans l.1)
      (bd _ w)
    simpa using v
  have left (y : ℝ) (hy : |y| ≤ X^3) :
      ‖delta f k (edge X+y*I)‖ ≤ 18*√X*B*(1/(1+|y|)) := by
    apply (step _ y ⟨le_rfl,r.2⟩ hy).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hb
    linarith [edge_pow hx kp u]
  have sides (a : ℝ) (l : a ∈ Icc (edge X) 2) (y : ℝ) (q : |y| = X^3) :
      ‖delta f k (a+y*I)‖ ≤ 12*B := by
    apply (step a y l q.le).trans
    rw [q]
    have j : (k+1)^a ≤ 4*X^3 := by
      apply (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ k+1) l.2).trans
      rw [Real.rpow_two]
      nlinarith [pow_le_pow_left₀ (show 0 ≤ k+1 by linarith)
        (show k+1 ≤ 2*X by linarith) 2,
        pow_le_pow_right₀ hx (show 2 ≤ (3:ℕ) by decide)]
    rw [← mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right j hb]
  apply (contour_bound _ r.2 (by positivity) (delta_diff kp (by linarith [r.1]) h) left sides).trans
  have m : Real.log (1+X^3) ≤ 3*(1+Real.log X) := by
    have g := Real.log_le_log (show 0 < 1+X^3 by positivity)
      (show 1+X^3 ≤ 2*X^3 by linarith [one_le_pow₀ (n:=3) hx])
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at g
    push_cast at g
    linarith [Real.log_two_lt_d9]
  have v : 1 ≤ (1+Real.log X)*√X :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.log_nonneg hx])
      (by simpa using sqrt_le_sqrt hx)
  linarith only [hb,mul_le_mul_of_nonneg_right m (show 0 ≤ √X*B by positivity),
    mul_le_mul_of_nonneg_right v hb,mul_le_mul_of_nonneg_right r.1 hb]
end OddEuler
end PrimePair
end ShortPhase
end
end

-- OddRight
section
noncomputable section
open Real Set Filter MeasureTheory Complex
open Conjectures.Bsd.SeedEc
namespace ShortPhase.PrimePair.OddEuler

def mass₂ (e : Env) :=
  ∑' i : Good e × ℕ, Real.log i.1.val.val * (i.1.val.val:ℝ)^(-2:ℝ) * (1/2)^i.2
lemma mass_nonneg (e : Env) : 0 ≤ mass₂ e :=
  tsum_nonneg fun _ => mul_nonneg (mul_nonneg (log_natCast_nonneg _) (by positivity)) (by positivity)
lemma major_le (e : Env) (n : ℕ) : major e n 2 ≤ mass₂ e * ((n:ℝ)+1) := by
  have a := log_series e (show (1:ℝ)<2 by norm_num)
  have b := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have c := a.mul_of_nonneg b.summable (fun p =>
    mul_nonneg (log_natCast_nonneg p.val.val) (by positivity)) (fun k => by dsimp; positivity)
  unfold major mass₂
  rw [← tsum_mul_right]
  apply (absolute e n (by norm_num : 1 < ((2:ℝ):ℂ).re)).norm.tsum_le_tsum _
    (c.mul_right ((n:ℝ)+1))
  intro i
  have t := term_norm e n (by norm_num : 1 < ((2:ℝ):ℂ).re) i
  rw [Complex.ofReal_re] at t
  exact t.trans_eq (by ring)
def onRight (e : Env) (n : ℕ) (x y : ℝ) :=
  (x:ℂ)^(vertical 2 y+1)*quotient e n (vertical 2 y)
lemma right_bound (e : Env) (n : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖onRight e n x y‖ ≤ x^3 * major e n 2 * (1+y^2)⁻¹ := by
  rw [onRight,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,add_re,vr,one_re,
    show (2:ℝ)+1=3 by norm_num, Real.rpow_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (vertical_bound e n (by norm_num) y) (by positivity)
lemma right_integrable (e : Env) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Integrable (onRight e n x) := by
  have c : Continuous (onRight e n x) := by
    have h := vertical_cont e n (show (1:ℝ)<2 by norm_num)
    unfold onRight
    apply Continuous.mul _ h
    apply Continuous.const_cpow
    · unfold vertical
      fun_prop
    · exact .inl (Complex.ofReal_ne_zero.mpr hx.ne')
  exact (integrable_inv_one_add_sq.const_mul (x^3*major e n 2)).mono'
    c.aestronglyMeasurable (.of_forall (right_bound e n hx))
lemma diff_on_right (e : Env) (n : ℕ) (k y : ℝ) :
    onRight e n (k+1) y - onRight e n k y =
    delta (logDeriv (globalDen e n)) k (vertical 2 y) := by
  unfold onRight quotient delta diffKernel
  rw [← sub_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring
lemma finite_right (e : Env) (n : ℕ) {X k : ℝ} (hx : 1 ≤ X) (hk : 1 ≤ k) (u : k ≤ X)
    {B : ℝ} {f : ℂ → ℂ} (hb : 0 ≤ B)
    (h : DifferentiableOn ℂ f (rect (edge X) 2 (X^3)))
    (bd : ∀ z ∈ rect (edge X) 2 (X^3), ‖f z‖ ≤ B)
    (agree : ∀ z : ℂ, z.re = 2 → |z.im| ≤ X^3 → f z = logDeriv (globalDen e n) z) :
    ‖∫ y in -(X^3)..X^3, onRight e n (k+1) y - onRight e n k y‖ ≤
      200*(1+Real.log X)*√X*B := by
  have eq : (∫ y in -(X^3)..X^3, onRight e n (k+1) y - onRight e n k y) = V (delta f k) 2 (X^3) := by
    let g := fun t : ℝ => delta f k ((2:ℂ)+t*I)
    have j := intervalIntegral.integral_comp_neg (a:=-(X^3)) (b:=X^3) g
    rw [neg_neg] at j
    apply Eq.trans _ (show (∫ y in -(X^3)..X^3, g (-y)) = V (delta f k) 2 (X^3) by
      simpa [V,g] using j)
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by linarith [show 0 ≤ X^3 by positivity] : -(X^3) ≤ X^3)] at hy
    have a : vertical 2 y = ((2:ℂ)+(-y:ℝ)*I) := by simp [vertical,sub_eq_add_neg]
    change onRight e n (k+1) y - onRight e n k y = delta f k ((2:ℂ)+(-y:ℝ)*I)
    rw [diff_on_right,← a,delta,delta,agree _ (vr _ _) (by rw [vi,abs_neg]; exact abs_le.mpr hy)]
  rw [eq]
  exact delta_bound hx hk u hb h bd
lemma right_step (e : Env) (n : ℕ) {X k : ℝ} (hx : 1 ≤ X) (hk : 1 ≤ k) (u : k ≤ X)
    {B : ℝ} {f : ℂ → ℂ} (hb : 0 ≤ B)
    (h : DifferentiableOn ℂ f (rect (edge X) 2 (X^3)))
    (bd : ∀ z ∈ rect (edge X) 2 (X^3), ‖f z‖ ≤ B)
    (agree : ∀ z : ℂ, z.re = 2 → |z.im| ≤ X^3 → f z = logDeriv (globalDen e n) z) :
    ‖smooth e n (k+1) - smooth e n k‖ ≤
      200*(1+Real.log X)*√X*B + 18*(mass₂ e*((n:ℝ)+1)) := by
  have p : 0 < k := by linarith
  have q : 0 < k+1 := by positivity
  have px : 0 < X := by linarith
  let D := mass₂ e*((n:ℝ)+1)
  have hd : 0 ≤ D := mul_nonneg (mass_nonneg e) (by positivity)
  let g := fun y => onRight e n (k+1) y - onRight e n k y
  have b : ∀ y : ℝ, ‖g y‖ ≤ 9*X^3*D*(1+y^2)⁻¹ := by
    intro y
    apply (norm_sub_le _ _).trans
    apply (add_le_add (right_bound e n q y) (right_bound e n p y)).trans
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (mul_le_mul_of_nonneg_left (major_le e n) (by positivity : 0 ≤ (k+1)^3+k^3)).trans
    apply mul_le_mul_of_nonneg_right _ hd
    linarith only [pow_le_pow_left₀ q.le (show k+1 ≤ 2*X by linarith) 3, pow_le_pow_left₀ p.le u 3]
  have i := right_integrable e n q
  have j := right_integrable e n p
  have t := truncate_line (show 0<X^3 by positivity) (show 0≤9*X^3*D by positivity) g (i.sub j) b
  rw [show (9*X^3*D)/(X^3)=9*D by field_simp] at t
  have r := finite_right e n hx hk u hb h bd agree
  have s : ∀ x : ℝ, 0 < x → (1 / (2 * π) : ℝ) • (∫ y, onRight e n x y) = smooth e n x :=
    fun _ h' => perron e n (by norm_num : (1:ℝ)<2) h'
  rw [← s _ q, ← s _ p, ← smul_sub, ← integral_sub i j, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ)<1/(2*π))]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three])).trans
  exact t.trans (add_le_add r (by unfold D; linarith))
set_option maxHeartbeats 1800000 in
lemma smooth_closed (e : Env) (n : ℕ) (x : ℝ) (N : ℕ) (hn : 2 ≤ N) (hx : x ≤ N+1) :
    smooth e n x = (goodIntegral e n N x:ℂ) := by
  rw [smooth_fixed e n x (N+1) (by omega) (by push_cast;linarith)]
  unfold goodIntegral
  congr 1
  symm
  apply Finset.sum_subset
  · apply Finset.filter_subset_filter
    intro i hi
    rw [mem_atoms (by omega : 2 ≤ N+1)]
    exact (size_upper hn i hi).trans N.le_succ
  intro i hi h'
  rw [Finset.mem_filter,mem_atoms hn] at h'
  have s : N+1 ≤ size i := Nat.lt_of_not_ge fun h => h' ⟨h,(Finset.mem_filter.mp hi).2⟩
  have v : (N:ℝ)+1 ≤ size i := by exact_mod_cast s
  rw [max_eq_right (sub_nonpos.mpr (hx.trans v)),mul_zero]
end OddEuler
end PrimePair
end ShortPhase
end
end

-- OddBC
section
noncomputable section
open Metric Complex Set Filter Topology
open Conjectures.Bsd.SeedEc
namespace ShortPhase.PrimePair.OddEuler

lemma agree_inv (e : Env) (n : ℕ) {F : ℂ → ℂ}
    (h : DifferentiableOn ℂ F (right (1/2)))
    (matchR : ∀ z : ℂ, 1 < z.re → F z * globalDen e n z = 1)
    {z : ℂ} (hz : z.re = 2) :
    -logDeriv F z = logDeriv (globalDen e n) z := by
  have g : 1 < z.re := by linarith
  have a := h.differentiableAt ((right_open _).mem_nhds
    (show z ∈ right (1/2) from (show 1/2 < z.re by linarith)))
  have b := a.hasDerivAt.mul (global_diff e n g).hasDerivAt
  have t : (fun x => F x * globalDen e n x) =ᶠ[nhds z] fun _ => (1:ℂ) :=
    Filter.eventually_of_mem ((right_open 1).mem_nhds (show z ∈ right 1 from g))
      (fun w hw => matchR w hw)
  have u := (b.congr_of_eventuallyEq t.symm).unique (hasDerivAt_const z (1:ℂ))
  have l := left_ne_zero_of_mul (show F z * globalDen e n z ≠ 0 by rw [matchR z g]; norm_num)
  have r := global_ne e n g
  rw [logDeriv_apply,logDeriv_apply,← neg_div, div_eq_div_iff l r]
  linear_combination -u
end OddEuler
end PrimePair
end ShortPhase
end
end
