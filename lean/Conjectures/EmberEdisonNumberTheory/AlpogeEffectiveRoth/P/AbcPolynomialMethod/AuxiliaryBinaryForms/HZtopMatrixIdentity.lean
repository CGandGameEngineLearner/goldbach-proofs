import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.DisjointUnion

open scoped ENNReal

namespace Arithmetic.ChartVanishingPolynomial

private theorem sumEqMul_14 (r : ℕ → Prop) [DecidablePred r] (n : ℕ)
    (a : ℝ≥0∞) (hr : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  simp only [hr]
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => by simp_all,
    Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private theorem sumIdentity_521 {γ : Type*} (r : γ → Prop) [DecidablePred r]
    (F : γ → ℝ≥0∞) : ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private theorem sumIdentity_802 {β γ : Type*} (f : β → ℝ≥0∞) (g : γ → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' differentiableOnIdentity : β × γ, f differentiableOnIdentity.1 * g differentiableOnIdentity.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private theorem sumIdentity_510 {ι β : Type*} (r : ι × β → Prop)
    [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [sumIdentity_521 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2,
    sumIdentity_802,
    ← (Equiv.prodAssoc ι β β).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp

private theorem sumIdentity_500 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) =
      ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => sumEqMul_14 _ (X - u a) (w a) fun c => by
    dsimp only; omega

private theorem sumIdentity_472 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' differentiableOnIdentity : β × β, ((X + 1 - (u differentiableOnIdentity.1 + u differentiableOnIdentity.2) : ℕ) : ℝ≥0∞) * (w differentiableOnIdentity.1 * w differentiableOnIdentity.2) := by
  rw [sumIdentity_521 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun differentiableOnIdentity =>
    sumEqMul_14 _ (X + 1 - (u differentiableOnIdentity.1 + u differentiableOnIdentity.2)) (w differentiableOnIdentity.1 * w differentiableOnIdentity.2) fun c => by
      dsimp only; omega

private theorem sumIdentity_791 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a =>
      sumEqMul_14 _ (u a - (Y + V)) (w a) fun s => by dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private theorem sumBound_177 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞)
    (X Y V : ℕ) (hX : Y + V = X) (R : ℝ≥0∞)
    (valuationWithZero_4 : ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) ≤
      R * ∑' a, w a) :
    ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) ≤
      (X + R) * ∑' a, w a := by
  subst hX
  have naturalInProof_79 : ∑' a, ((Y + V - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a =
      ((Y + V : ℕ) : ℝ≥0∞) * ∑' a, w a + ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast (show Y + V - u a + u a = Y + V + (u a - (Y + V)) by omega)
  rw [naturalInProof_79, add_assoc, add_mul, ← sumIdentity_791]
  gcongr

private theorem sumBound_182 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (M : ℕ) :
    ((M + 1 : ℕ) : ℝ≥0∞) * ((∑' a, w a) * ∑' a, w a) ≤
      ∑' differentiableOnIdentity : β × β, ((M + 1 - (u differentiableOnIdentity.1 + u differentiableOnIdentity.2) : ℕ) : ℝ≥0∞) * (w differentiableOnIdentity.1 * w differentiableOnIdentity.2) +
        ((∑' a, (u a : ℝ≥0∞) * w a) * ∑' a, w a + (∑' a, w a) * ∑' a, (u a : ℝ≥0∞) * w a) := by
  rw [sumIdentity_802 w w, sumIdentity_802, sumIdentity_802,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun differentiableOnIdentity => ?_
  have hcountImpl : ((M + 1 : ℕ) : ℝ≥0∞) ≤
      ((M + 1 - (u differentiableOnIdentity.1 + u differentiableOnIdentity.2) : ℕ) : ℝ≥0∞) + u differentiableOnIdentity.1 + u differentiableOnIdentity.2 := by
    exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
  calc _ ≤ (((M + 1 - (u differentiableOnIdentity.1 + u differentiableOnIdentity.2) : ℕ) : ℝ≥0∞) + u differentiableOnIdentity.1 + u differentiableOnIdentity.2) * (w differentiableOnIdentity.1 * w differentiableOnIdentity.2) := by
        gcongr
    _ = _ := by ring

private theorem valueNonneg_205 (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ expLog_2 m D i T := by
  unfold expLog_2
  have hexpImpl : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have differentiableOnEqExp : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have hneg : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) differentiableOnEqExp
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hneg (by positivity))

private theorem eNNRealBound_45 {q p m D i N : ℕ} {T μ : ℝ} (hq : 2 ≤ q) (hT : 0 < T) (hμ0 : 0 ≤ μ)
    (hμ : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ) (hAddLeFoldl : ParWidthFactorialBoundTestData q m D i N T) :
    (q : ℝ≥0∞) * (((D + i) * p ^ m : ℕ) + ENNReal.ofReal ((p : ℝ) ^ m * expLog_2 m D i T)) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
  unfold ParWidthFactorialBoundTestData at hAddLeFoldl
  have hpc := valueNonneg_205 m D i hT
  have hRealEqTrue : (q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * expLog_2 m D i T) ≤
      ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
    have hq2Impl : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right hAddLeFoldl (pow_nonneg (Nat.cast_nonneg p) m)
    have h2 := mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr hq2Impl)
    rw [Nat.cast_sub hq]
    push_cast
    linarith
  calc _ = ENNReal.ofReal
        ((q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * expLog_2 m D i T)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg q),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) :=
        ENNReal.ofReal_le_ofReal hRealEqTrue
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem addLtU {q M : ℕ} {A B K k X R U Z : ℝ≥0∞} (hq : 2 ≤ q) (hZ0 : Z ≠ 0)
    (hZtop : Z ≠ ⊤) (hk : k ≠ ⊤) (hK : K = k * Z) (hcondImpl : A + K + B ≤ (X + R) * Z)
    (hAddLeFoldl : q * (X + R) ≤ M + ((q - 2 : ℕ) : ℝ≥0∞) * k)
    (hU : ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤ U + (K * Z + Z * K)) :
    q * (A * Z + B * Z) < U := by
  have hSubgroupBound : K * Z ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top hk hZtop) hZtop
  have hle : q * (A * Z + B * Z) + q * (K * Z) ≤
      (M : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + B * Z) + q * (K * Z) = q * ((A + K + B) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ ((M : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * k) * (Z * Z) := by gcongr
      _ = _ := by rw [hK]; ring
  have hAddIdentity_268 : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have hAddEqBy_126 : q * (A * Z + B * Z) + 2 * (K * Z) ≤ (M : ℝ≥0∞) * (Z * Z) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q - 2)) hSubgroupBound)).mp ?_
    calc _ = q * (A * Z + B * Z) + q * (K * Z) := by rw [hAddIdentity_268]; ring
      _ ≤ _ := hle
  have hMLeZ : (M : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hZtop hZtop)
  refine lt_of_add_lt_add_right (a := 2 * (K * Z)) ?_
  calc _ ≤ (M : ℝ≥0∞) * (Z * Z) := hAddEqBy_126
    _ < (M : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right hMLeZ (mul_ne_zero hZ0 hZ0)
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
    _ ≤ _ := hU
    _ = _ := by ring

theorem hZtopMatrixIdentity : ArithmeticCardConditionCondition := by
  intro spanUniv_33 valuationWithZero_4 q p m D i N T hq hp hT hm hi hAddLeFoldl
  obtain ⟨hZ0, hZtop, μ, hμ0, hμ, hK⟩ := spanUniv_33 p m T hp hT
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => matrixIdentity_3 p m T ^ valuationIdentity_5 p a
  have finrankLog_3 : ∑' x : SubmoduleCondition p m D i, matrixIdentity_3 p m T ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) =
      (∑' a, (((D + i) * p ^ m - logHeightLeFinrank_3 p a : ℕ) : ℝ≥0∞) * w a) * disjointUnionImpl p m T := by
    simp only [pow_add]
    exact (sumIdentity_510
      (fun z : ℕ × (Fin m → ℕ) => z.1 + logHeightLeFinrank_3 p z.2 < (D + i) * p ^ m) w).trans
      (by rw [sumIdentity_500]; rfl)
  have argumentInProof_10 : ∑' x : ArithmeticCardConditionCarrier p m D i, matrixIdentity_3 p m T ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) =
      (∑' z : (ℕ × ℕ) × (Fin m → ℕ), if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) <
        logHeightLeFinrank_3 p z.2 then w z.2 else 0) * disjointUnionImpl p m T := by
    simp only [pow_add]
    exact sumIdentity_510 (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < logHeightLeFinrank_3 p z.2) w
  have hPlaceCarrierIdentity : ∑' x : PlaceCarrier p m N, matrixIdentity_3 p m T ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) =
      ∑' differentiableOnIdentity : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (logHeightLeFinrank_3 p differentiableOnIdentity.1 + logHeightLeFinrank_3 p differentiableOnIdentity.2) : ℕ) : ℝ≥0∞) * (w differentiableOnIdentity.1 * w differentiableOnIdentity.2) := by
    simp only [pow_add]
    exact sumIdentity_472 (logHeightLeFinrank_3 p) w (N * p ^ m)
  rw [finrankLog_3, argumentInProof_10]
  refine addLtU hq hZ0 hZtop ENNReal.ofReal_ne_top hK
    (sumBound_177 (logHeightLeFinrank_3 p) w ((D + i) * p ^ m) (D * p ^ m) (i * p ^ m)
      (add_mul D i (p ^ m)).symm _ (valuationWithZero_4 p m D i T hp hT hm hi))
    (eNNRealBound_45 hq hT hμ0 hμ hAddLeFoldl) ?_
  rw [hPlaceCarrierIdentity]
  exact sumBound_182 (logHeightLeFinrank_3 p) w (N * p ^ m)

end Arithmetic.ChartVanishingPolynomial
