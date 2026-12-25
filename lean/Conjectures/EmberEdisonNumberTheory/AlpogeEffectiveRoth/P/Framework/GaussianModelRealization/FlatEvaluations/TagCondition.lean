module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.ExpNonnegRangeCons

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (Vleft)

theorem valuePos_10 (j : ℕ) : 0 < derivMemW j := Real.sqrt_pos.2 (by positivity)

theorem powIdentity_43 (j : ℕ) : derivMemW j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendstoAtTop_2 : Tendsto derivMemW atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def existsMvPolynomialAeval (j : ℕ) : ℝ := √(derivMemW j)

theorem valuePos_262 (j : ℕ) : 0 < existsMvPolynomialAeval j := Real.sqrt_pos.2 (valuePos_10 j)

theorem tendstoAtTop_21 : Tendsto existsMvPolynomialAeval atTop (𝓝 0) := Real.sqrt_zero ▸ tendstoAtTop_2.sqrt

theorem mulBoundInProof_444 (x : ℝ) : ∀ᶠ j in atTop, -existsMvPolynomialAeval j ≤ x * derivMemW j := by
  have h : Tendsto (fun j => x * existsMvPolynomialAeval j) atTop (𝓝 0) := by simpa using tendstoAtTop_21.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : existsMvPolynomialAeval j * existsMvPolynomialAeval j = derivMemW j := Real.mul_self_sqrt (valuePos_10 j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (existsMvPolynomialAeval j)]
  exact mul_le_mul_of_nonneg_right hj (valuePos_262 j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def tagInProof_9 (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * derivMemW j

def natDegreeNeEval (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := derivMemW j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def logCard_13 (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : mvPolynomialMatrix (CMFieldPropertiesLogCastSuccFinSum (n j)) :=
  recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) (axImpl (tagInProof_9 e j ξ)) (-natDegreeNeEval n e j ξ - existsMvPolynomialAeval j / 2 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum (n j))))

theorem logCardEqLog_2 (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (logCard_13 n e ξ j).up h =
    recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) (axImpl (tagInProof_9 e j ξ))
      (-natDegreeNeEval n e j ξ + h - existsMvPolynomialAeval j / 2 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum (n j)))) :=
  congrArg (recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) (axImpl (tagInProof_9 e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem atTopLogCard : TendstoIdealMembershipCondition atTop (logCard_13 n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : EuclideanPlane)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => existsMvPolynomialAeval j + (∑ r, |ξ r / √(e r)|) * derivMemW j) atTop (𝓝 0) := by
    simpa using tendstoAtTop_21.add (tendstoAtTop_2.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => mvPolynomialMatrix.valueNonneg_30 _) (fun j => ?_) hlim
  have : Nonempty (logCard_13 n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * derivMemW j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (valuePos_10 j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (valuePos_262 j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (valuePos_10 j).le
    rw [tagInProof_9, abs_mul, abs_of_pos (valuePos_10 j)]
    linarith [valuePos_262 j]

theorem addIdentity_737 (j : ℕ) (ξ finiteIndexInProof : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    axImpl (tagInProof_9 e j ((1 - θ) • ξ + θ • finiteIndexInProof)) = (1 - θ) • axImpl (tagInProof_9 e j ξ) + θ • axImpl (tagInProof_9 e j finiteIndexInProof) := by
  funext r
  ext i
  fin_cases i
  · simp [axImpl, tagInProof_9]
    ring
  · simp [axImpl]

theorem addIdentity_711 (j : ℕ) (ξ finiteIndexInProof : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    natDegreeNeEval n e j ((1 - θ) • ξ + θ • finiteIndexInProof) = (1 - θ) * natDegreeNeEval n e j ξ + θ * natDegreeNeEval n e j finiteIndexInProof := by
  simp only [natDegreeNeEval, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem logCardIdentity_2 (j : ℕ) (ξ finiteIndexInProof : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (logCard_13 n e ((1 - θ) • ξ + θ • finiteIndexInProof) j).up ((1 - θ) * h + θ * h') =
      recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) ((1 - θ) • axImpl (tagInProof_9 e j ξ) + θ • axImpl (tagInProof_9 e j finiteIndexInProof))
        ((1 - θ) * ((logCard_13 n e ξ j).up h).finsuppStrictBound + θ * ((logCard_13 n e finiteIndexInProof j).up h').finsuppStrictBound) := by
  rw [logCardEqLog_2, logCardEqLog_2, logCardEqLog_2, addIdentity_737, addIdentity_711]
  congr 1
  simp only [recElim]
  ring

def TagCondition_2 (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem tagInProof_6 (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : TagCondition_2 θ a a a :=
  Tag.ext (by module) (by ring)

theorem powBoundInProof_441 {𝒰 : Filter ℕ} [𝒰.NeBot] {r : CardMonoCondition _ _} (hr : TagMatrixCondition_3 F 𝒰 1 (logCard_13 n e) (logCard_13 n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' hMulLeMulOfNonnegLeftIdentity_12 : κ → Tag _} {a a' hSubalgebraEqAevalIdentity : ι → Tag _} (hb : ∀ k, TagCondition_2 θ (b k) (b' k) (hMulLeMulOfNonnegLeftIdentity_12 k))
    (ha : ∀ i, TagCondition_2 θ (a i) (a' i) (hSubalgebraEqAevalIdentity i)) :
    (r.N hMulLeMulOfNonnegLeftIdentity_12 hSubalgebraEqAevalIdentity m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr hMulLeMulOfNonnegLeftIdentity_12 hSubalgebraEqAevalIdentity m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have mulLeAdd := funext fun k => (congrArg₂ (fun ζ h => (logCard_13 n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (hMulLeMulOfNonnegLeftIdentity_12 k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (logCardIdentity_2 n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (logCard_13 n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (hSubalgebraEqAevalIdentity i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (logCardIdentity_2 n e j _ _ _ _ θ)
  rw [mulLeAdd, hcol]
  exact adjoinIdentityBound_9 F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem atTopInProof : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem tendstoGtLog_19 (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * derivMemW j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have oneLeExpExp : Tendsto (fun j => √(1 ^ 2 + (d * derivMemW j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tendstoAtTop_2.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div oneLeExpExp two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * derivMemW j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * derivMemW j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * derivMemW j) ^ 2) = s at hsq
  rw [mul_pow, powIdentity_43] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem tendstoGtLogCard (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (evalEqZero 1 (logCard_13 n e ζ j) (logCard_13 n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendstoGtLog_19 hn r (ξ r / √(e r) - ζ r / √(e r))
  have hvalImpl : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [hvalImpl] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [atTopInProof he hn, eventually_all.2 fun r => mulBoundInProof_444 (ξ r / √(e r)),
    eventually_all.2 fun r => mulBoundInProof_444 (ζ r / √(e r))] with j hpos hξ hζ
  have hupImpl : ∀ x : ℝ, (!₂[x, 0] : EuclideanPlane) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have hVleftIdentity_3 : ∀ r, Vleft ![mvPolynomialPolynomial (existsMvPolynomialAeval j), axImpl (tagInProof_9 e j ξ) r, mvPolynomialPolynomial (existsMvPolynomialAeval j) + !₂[0, 1], axImpl (tagInProof_9 e j ζ) r + !₂[0, 1]] =
      (tagInProof_9 e j ξ r + tagInProof_9 e j ζ r + 2 * existsMvPolynomialAeval j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * derivMemW j) ^ 2)) / 2 := fun r => by
    rw [mvPolynomialPolynomial, axImpl, axImpl, hupImpl, hupImpl, tagInProof_9, tagInProof_9, vleftEqPow (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [logCard_13, logCard_13, recElimEqExp F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, logIdentity_56 hpos]
  simp only [hVleftIdentity_3, natDegreeNeEval, tagInProof_9, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem tendstoGtTag {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : CardMonoCondition _ _} (hr : TagMatrixCondition_3 F 𝒰 1 (logCard_13 n e) (logCard_13 n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (adjoinIdentity 1 (fun k => (hend (n j) j (b k).c).up (-(b k).h))
      (fun i => (hend (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have hend : ∀ (ξ : Fin q → ℝ) j h, (logCard_13 n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) (axImpl fun i => ξ i * derivMemW j) (-(derivMemW j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        existsMvPolynomialAeval j / 2 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum (n j)))) := fun ξ j h => by
    have hcancelImpl : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [logCardEqLog_2]
    unfold tagInProof_9 natDegreeNeEval
    simp only [hcancelImpl]
  simp only [one_mul, Function.comp_apply, Tag.map, hend] at hL
  have hLogNonneg_2 : Tendsto (fun j => Real.exp (-(existsMvPolynomialAeval j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((tendstoAtTop_21.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((atTopInProof he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (CMFieldPropertiesLogCastSuccFinSum (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    logCard_12 F (n := n j) m (fun k i => (b k).c i * derivMemW j)
      (fun k => -(derivMemW j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * derivMemW j)
      (fun k => -(derivMemW j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (valuePos_262 j)
      (fun k i => mul_nonneg (hb k i) (valuePos_10 j).le) fun k i => mul_nonneg (ha k i) (valuePos_10 j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul hLogNonneg_2) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
