import Lib.CM.Integrality.ThetaExponentNormalForm
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Data.Nat.Choose.Dvd

/-! # The diagonal of a cubical comparison at an odd prime -/

noncomputable section

namespace ERH.CubicalMultiplication

open New MvPowerSeries Finset
open scoped Classical

private theorem pderiv_rename_perm {A σ : Type*} [CommRing A] [Fintype σ]
    (e : Equiv.Perm σ) (G : MvPowerSeries σ A) (j : σ) :
    pderiv (e j) (rename e G) = rename e (pderiv j G) := by
  classical
  simp only [rename_eq_subst, New.pderiv_subst (HasSubst.X_comp _), Function.comp_apply,
    pderiv_X, Pi.single_apply, e.injective.eq_iff]
  simp

/-- Differentiating a symmetric comparison on the diagonal produces one identical
summand for each copy, before any reduction of its coefficients. -/
theorem pderiv_diagonal {A I σ : Type*} [CommRing A] [Fintype I] [DecidableEq I] [Fintype σ]
    (a : I) (G : MvPowerSeries (I × σ) A)
    (hsym : ∀ j, rename ((Equiv.swap a j).prodCongr (Equiv.refl σ)) G = G) (i : σ) :
    pderiv i (rename Prod.snd G) =
      Fintype.card I • rename Prod.snd (pderiv (a,i) G) := by
  classical
  have h (j : I) : rename Prod.snd (pderiv (j,i) G) =
      rename Prod.snd (pderiv (a,i) G) := by
    let e := (Equiv.swap a j).prodCongr (Equiv.refl σ)
    have hdiff := pderiv_rename_perm e G (a,i)
    rw [show rename e G = G from hsym j, show e (a,i) = (j,i) by simp [e]] at hdiff
    rw [hdiff, rename_rename]
    rfl
  rw [rename_eq_subst, New.pderiv_subst (HasSubst.X_comp _)]
  simp only [Fintype.sum_prod_type, Function.comp_apply, pderiv_X, Pi.single_apply]
  simp [← rename_eq_subst, h]

/-- On an index outside the Frobenius image, one exponent is a p-adic unit.
Its partial derivative detects divisibility of the original coefficient. -/
private theorem dvd_coeff_of_dvd_pderiv {σ : Type*} {p : ℕ} [hp : Fact p.Prime]
    (F : MvPowerSeries σ (valRingCp p)) (h : ∀ i, C (p : valRingCp p) ∣ pderiv i F)
    (d : σ →₀ ℕ) (hd : ¬∃ e, d = p • e) : (p : valRingCp p) ∣ coeff d F := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ¬ p ∣ d i := by
    by_contra! hall
    exact hd ⟨d.mapRange (fun n ↦ n / p) (Nat.zero_div p),
      Finsupp.ext fun i ↦ Nat.eq_mul_of_div_eq_right (hall i) rfl⟩
  let b := d - Finsupp.single i 1
  have hpos : 1 ≤ d i := Nat.pos_of_ne_zero (fun h ↦ hi (h ▸ dvd_zero p))
  have he : b + Finsupp.single i 1 = d := by
    ext j
    by_cases hj : j = i
    · subst j; simp [b, Nat.sub_add_cancel hpos]
    · simp [b, hj]
  have hbi : b i + 1 = d i := by simpa using DFunLike.congr_fun he i
  obtain ⟨D, hD⟩ := h i
  have hcoe := congrArg (coeff b) hD
  rw [coeff_pderiv, he, ← Nat.cast_add_one, hbi, coeff_C_mul] at hcoe
  have hunit : IsUnit (d i : valRingCp p) :=
    isUnit_integer_iff_norm_eq_one.mpr ((hp.out.coprime_iff_not_dvd.mpr hi).norm_natCast_eq_one ℂ_[p])
  exact hunit.dvd_mul_right.mp ⟨_, hcoe⟩


section Cube

variable {I A : Type*} [DecidableEq I] [CommGroup A]

private def pairValue (f : Finset I → A) (t : Finset I) : A :=
  f t / ∏ i ∈ t, f {i}

/-- The value on all increments, divided by the single and two-increment contributions. -/
def cubeRemainder (f : Finset I → A) (S : Finset I) : A :=
  f S / ((∏ i ∈ S, f {i}) * ∏ t ∈ S.powersetCard 2, pairValue f t)

omit [DecidableEq I] in
private theorem map_cubeRemainder {B : Type*} [CommGroup B] (φ : A →* B) (f : Finset I → A)
    (S : Finset I) : φ (cubeRemainder f S) = cubeRemainder (φ ∘ f) S := by
  simp [cubeRemainder, pairValue, map_prod, map_div]

omit [DecidableEq I] in
private theorem cubeRemainder_perm (e : Equiv.Perm I) (f : Finset I → A) (S : Finset I) :
    cubeRemainder (fun t ↦ f (t.map e.toEmbedding)) S =
      cubeRemainder f (S.map e.toEmbedding) := by
  simp [cubeRemainder, pairValue, powersetCard_map, prod_map]

private theorem prod_pairs_insert (g : Finset I → A) {S : Finset I} {a : I} (ha : a ∉ S) :
    (∏ t ∈ (insert a S).powersetCard 2, g t) =
      (∏ t ∈ S.powersetCard 2, g t) * ∏ i ∈ S, g {a, i} := by
  rw [powersetCard_succ_insert ha 1, prod_union]
  · congr 1
    rw [prod_image, powersetCard_one, prod_map]
    · rfl
    · intro u hu v hv he
      have hau : a ∉ u := fun h ↦ ha ((mem_powersetCard.mp hu).1 h)
      have hav : a ∉ v := fun h ↦ ha ((mem_powersetCard.mp hv).1 h)
      simpa [hau, hav] using congrArg (fun w : Finset I ↦ w.erase a) he
  · rw [disjoint_left]
    intro t ht h
    obtain ⟨s, _, rfl⟩ := mem_image.mp h
    exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self ..))

/-- A rigidified cube identity in a quotient group controls all the higher comparisons.
Only specializations of the ternary cube to three disjoint blocks are used. -/
theorem cubeRemainder_mem (H : Subgroup A) (f : Finset I → A) (h₀ : f ∅ = 1)
    (hc : ∀ (S : Finset I) (i j : I), i ∉ S → j ∉ insert i S →
      f (insert i (insert j S)) * f S * f {i} * f {j} /
        (f (insert i S) * f (insert j S) * f {i,j}) ∈ H) (S : Finset I) :
    cubeRemainder f S ∈ H := by
  have step (T : Finset I) (i : I) (hi : i ∉ T) :
      f (insert i T) / (f T * f {i} * ∏ j ∈ T, pairValue f {i,j}) ∈ H := by
    induction T using Finset.induction_on with
    | empty => simp [h₀]
    | @insert j T hj ih =>
      have hi' : i ∉ T := fun h ↦ hi (mem_insert_of_mem h)
      have hij : i ≠ j := fun h ↦ hi (h ▸ mem_insert_self ..)
      have hj' : j ∉ insert i T := by simp [hj, Ne.symm hij]
      have h := H.mul_mem (ih hi') (hc T i j hi' hj')
      rw [prod_insert hj]
      convert h using 1
      unfold pairValue
      simp only [prod_insert (show i ∉ ({j} : Finset I) by simp [hij]), prod_singleton]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
  induction S using Finset.induction_on with
  | empty => simp [cubeRemainder, h₀, show (∅ : Finset I).powersetCard 2 = ∅ from powersetCard_eq_empty.mpr (by simp)]
  | @insert i S hi ih =>
    have h := H.mul_mem ih (step S i hi)
    unfold cubeRemainder at h ⊢
    rw [prod_insert hi, prod_pairs_insert _ hi]
    convert h using 1
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel

omit [DecidableEq I] in
private theorem diagonal_cubeRemainder [Fintype I] {B : Type*} [CommGroup B]
    (φ : A →* B) (f : Finset I → A) (v : ℕ → B) (h : ∀ S, φ (f S) = v S.card) :
    let n := Fintype.card I
    v n / v 1 ^ n ^ 2 =
      φ (cubeRemainder f univ) * (v 2 / v 1 ^ 4) ^ n.choose 2 := by
  classical
  let n := Fintype.card I
  let k := n.choose 2
  have hexp : n + 2 * k = n ^ 2 := by
    dsimp [k]
    cases n with
    | zero => decide
    | succ m =>
      have h := Nat.add_one_mul_choose_eq m 1
      simp only [Nat.choose_one_right] at h
      nlinarith
  have hpairs (t : Finset I) (ht : t ∈ univ.powersetCard 2) :
      pairValue (φ ∘ f) t = v 2 / v 1 ^ 2 := by
    have hc := (mem_powersetCard.mp ht).2
    simp [pairValue, h, hc]
  rw [map_cubeRemainder]
  simp only [cubeRemainder, Function.comp_apply, h, card_univ, card_singleton, prod_const,
    Finset.prod_congr rfl hpairs, Finset.card_powersetCard]
  change v n / v 1 ^ n ^ 2 = v n / (v 1 ^ n * (v 2 / v 1 ^ 2) ^ k) * (v 2 / v 1 ^ 4) ^ k
  rw [← hexp, pow_add, pow_mul, show (v 1 ^ 4) = (v 1 ^ 2) ^ 2 by rw [← pow_mul],
    div_pow, div_pow, pow_right_comm (v 1 ^ 2) 2 k, pow_two ((v 1 ^ 2) ^ k)]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

end Cube

section Series

variable {σ : Type} [Fintype σ] {p : ℕ} [hp : Fact p.Prime]

private abbrev integralUnits (τ : Type) :=
  (Units.map (seriesToCp (p := p) (σ := τ)).toMonoidHom).range

omit [Fintype σ] in
private theorem symmetric_integral_lift
    (f : Finset (Fin p) → (MvPowerSeries (Fin p × σ) ℂ_[p])ˣ)
    (hf : ∀ (e : Equiv.Perm (Fin p)) (S : Finset (Fin p)),
      Units.map (rename (e.prodCongr (Equiv.refl σ))).toMonoidHom (f S) = f (S.map e.toEmbedding))
    (hmem : cubeRemainder f univ ∈ integralUnits (p := p) (Fin p × σ)) :
    ∃ G : (MvPowerSeries (Fin p × σ) (valRingCp p))ˣ,
      Units.map seriesToCp.toMonoidHom G = cubeRemainder f univ ∧
      ∀ j, rename ((Equiv.swap (0 : Fin p) j).prodCongr (Equiv.refl σ)) G.val = G.val := by
  obtain ⟨G, hG⟩ := hmem
  refine ⟨G, hG, fun j ↦ ?_⟩
  let e := Equiv.swap (0 : Fin p) j
  let φ := Units.map (rename (R := ℂ_[p]) (e.prodCongr (Equiv.refl σ))).toMonoidHom
  have hs : φ (cubeRemainder f univ) = cubeRemainder f univ := by
    rw [map_cubeRemainder, show φ ∘ f = _ from funext (hf e), cubeRemainder_perm, map_univ_equiv]
  rw [← hG] at hs
  have hh := congrArg Units.val hs
  change rename (e.prodCongr (Equiv.refl σ)) (seriesToCp G.val) = seriesToCp G.val at hh
  rw [seriesToCp, rename_map] at hh
  ext d
  exact congrArg (coeff d) hh

/-- On the diagonal the product of a p-fold symmetric comparison and a p-th power
has integral coefficients and its partial derivatives are multiples of p. -/
private theorem dvd_coeff_diagonal_mul_pow
    (G : MvPowerSeries (Fin p × σ) (valRingCp p))
    (hsym : ∀ j, rename ((Equiv.swap (0 : Fin p) j).prodCongr (Equiv.refl σ)) G = G)
    (L : MvPowerSeries σ (valRingCp p)) {k : ℕ} (hk : p ∣ k)
    (d : σ →₀ ℕ) (hd : ¬∃ e, d = p • e) :
    (p : valRingCp p) ∣ coeff d (rename Prod.snd G * L ^ k) := by
  apply dvd_coeff_of_dvd_pderiv _ _ d hd
  intro i
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow,
    pderiv_diagonal (0 : Fin p) G hsym, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    map_natCast]
  exact dvd_add ((Nat.cast_dvd_cast hk).mul_right _ |>.mul_left _) ((dvd_mul_right ..).mul_left _)

/-- The integral cubical comparisons and the integral doubling comparison imply both
multiplication estimates. The frame values themselves are units over the fraction field. -/
private theorem bounds_of_comparisons (hodd : 3 ≤ p)
    (f : Finset (Fin p) → (MvPowerSeries (Fin p × σ) ℂ_[p])ˣ) (h₀ : f ∅ = 1)
    (hf : ∀ (e : Equiv.Perm (Fin p)) S,
      Units.map (rename (e.prodCongr (Equiv.refl σ))).toMonoidHom (f S) = f (S.map e.toEmbedding))
    (hc : ∀ S i j, i ∉ S → j ∉ insert i S →
      f (insert i (insert j S)) * f S * f {i} * f {j} /
        (f (insert i S) * f (insert j S) * f {i,j}) ∈ integralUnits (p := p) (Fin p × σ))
    (v : ℕ → (MvPowerSeries σ ℂ_[p])ˣ)
    (hv : ∀ S, Units.map (rename Prod.snd).toMonoidHom (f S) = v S.card)
    (h₂ : v 2 / v 1 ^ 4 ∈ integralUnits (p := p) σ) :
    ∃ Q : MvPowerSeries σ (valRingCp p), seriesToCp Q = (v p / v 1 ^ p ^ 2).val ∧
      ∀ d : σ →₀ ℕ, (¬∃ e, d = p • e) → (p : valRingCp p) ∣ coeff d Q := by
  obtain ⟨G, hG, hsym⟩ := symmetric_integral_lift f hf (cubeRemainder_mem _ f h₀ hc univ)
  obtain ⟨L, hL⟩ := h₂
  refine ⟨rename Prod.snd G.val * L.val ^ p.choose 2, ?_,
    dvd_coeff_diagonal_mul_pow G.val hsym L.val (hp.out.dvd_choose_self (by decide) hodd)⟩
  have hdiag := diagonal_cubeRemainder (Units.map (rename Prod.snd).toMonoidHom) f v hv
  simp only [Fintype.card_fin, ← hG, ← hL] at hdiag
  rw [map_mul, map_pow, seriesToCp, ← rename_map]
  exact (congrArg Units.val hdiag).symm

end Series

section Chart

variable {σ I : Type} [Fintype σ] [Fintype I] {p : ℕ} [hp : Fact p.Prime]
variable (Z : σ → MvPowerSeries σ ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)

/-- The logarithm of the sum of the formal chart points indexed by a face. -/
def blockLog (S : Finset I) (i : σ) : MvPowerSeries (I × σ) ℂ_[p] :=
  ∑ a ∈ S, rename (Prod.mk a) (Z i)

omit [Fintype I] in
include hZ in
private theorem blockLog_zero (S : Finset I) (i : σ) : constantCoeff (blockLog Z S i) = 0 := by
  simp [blockLog, constantCoeff_rename, hZ]

/-- Pull a frame back to the sum of independent formal chart points. -/
def blockFrame (u : (MvPowerSeries σ ℂ_[p])ˣ) (S : Finset I) : (MvPowerSeries (I × σ) ℂ_[p])ˣ :=
  Units.map (substAlgHom (hasSubst_of_constantCoeff_zero (blockLog_zero Z hZ S))).toMonoidHom u

/-- Evaluate the normalized physical frame at an integer multiple of the chart logarithm. -/
def multipleFrame (u : (MvPowerSeries σ ℂ_[p])ˣ) (n : ℕ) :=
  Units.map (substAlgHom (hasSubst_of_constantCoeff_zero (a := fun i ↦ n • Z i)
    (fun i ↦ by simp [hZ]))).toMonoidHom u

omit [Fintype I] in
theorem blockFrame_val (u : (MvPowerSeries σ ℂ_[p])ˣ) (S : Finset I) :
    (blockFrame Z hZ u S).val = u.val.subst (blockLog Z S) := substAlgHom_apply _ _

theorem multipleFrame_val (u : (MvPowerSeries σ ℂ_[p])ˣ) (n : ℕ) :
    (multipleFrame Z hZ u n).val = u.val.subst (fun i ↦ n • Z i) := substAlgHom_apply _ _

private theorem rename_subst_log {β τ : Type} [Fintype β] [Fintype τ] (g : β → τ)
    (a : σ → MvPowerSeries β ℂ_[p]) (ha : ∀ i, constantCoeff (a i) = 0) (F : MvPowerSeries σ ℂ_[p]) :
    rename g (F.subst a) = F.subst (fun i ↦ rename g (a i)) := by
  simp only [rename_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) (HasSubst.X_comp g)]

private theorem blockFrame_perm (u : (MvPowerSeries σ ℂ_[p])ˣ) (e : Equiv.Perm I) (S : Finset I) :
    Units.map (rename (e.prodCongr (Equiv.refl σ))).toMonoidHom (blockFrame Z hZ u S) =
      blockFrame Z hZ u (S.map e.toEmbedding) := by
  apply Units.ext
  change rename (e.prodCongr (Equiv.refl σ)) (blockFrame Z hZ u S).val = _
  simp only [blockFrame_val]
  rw [rename_subst_log _ _ (blockLog_zero Z hZ S)]
  congr 1
  funext i
  simp only [blockLog, map_sum, sum_map, rename_rename]
  rfl

private theorem blockFrame_diag (u : (MvPowerSeries σ ℂ_[p])ˣ) (S : Finset I) :
    Units.map (rename Prod.snd).toMonoidHom (blockFrame Z hZ u S) = multipleFrame Z hZ u S.card := by
  apply Units.ext
  change rename Prod.snd (blockFrame Z hZ u S).val = _
  simp only [blockFrame_val, multipleFrame_val]
  rw [rename_subst_log _ _ (blockLog_zero Z hZ S)]
  congr 1
  funext i
  simp only [blockLog, map_sum, rename_rename]
  change (∑ _a ∈ S, rename (id : σ → σ) (Z i)) = _
  rw [rename_id, AlgHom.id_apply, sum_const]

/-- An integral formal addition law, written in the physical chart, is carried to
ordinary addition by its logarithm. -/
def HasIntegralAddition : Prop :=
  ∃ A : σ → MvPowerSeries (Fin 2 × σ) (valRingCp p),
    (∀ i, constantCoeff (A i) = 0) ∧
    ∀ i, (Z i).subst (fun j ↦ seriesToCp (A j)) = blockLog Z univ i

private theorem subst_copy {J β : Type} [Fintype J] (b : J) (i : σ)
    (a : J × σ → MvPowerSeries β ℂ_[p]) (ha : HasSubst a) :
    (rename (Prod.mk b) (Z i)).subst a = (Z i).subst (fun j ↦ a (b,j)) := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) ha]
  simp only [Function.comp_apply, subst_X ha]

omit [Fintype I] in
include hZ in
private theorem blockLog_lift (hadd : HasIntegralAddition Z) (S : Finset I) :
    ∃ a : σ → MvPowerSeries (I × σ) (valRingCp p), (∀ j, constantCoeff (a j) = 0) ∧
      ∀ j, (Z j).subst (fun i ↦ seriesToCp (a i)) = blockLog Z S j := by
  classical
  obtain ⟨A, hA₀, hA⟩ := hadd
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, fun j ↦ ?_⟩
    simp only [Pi.zero_apply, map_zero, blockLog, sum_empty, ← Pi.zero_def, subst_zero_of_constantCoeff_zero (hZ j)]
  | @insert b S hb ih =>
    obtain ⟨a, ha, h⟩ := ih
    let B (x : Fin 2 × σ) : MvPowerSeries (I × σ) (valRingCp p) :=
      if x.1 = 0 then X (b, x.2) else a x.2
    have hB (x) : constantCoeff (B x) = 0 := by simp [B, apply_ite constantCoeff, ha]
    let v (x : Fin 2 × σ) := seriesToCp (B x)
    have hv : HasSubst v := (hasSubst_of_constantCoeff_zero hB).map _
    have hA' : HasSubst fun j ↦ seriesToCp (A j) := (hasSubst_of_constantCoeff_zero hA₀).map _
    refine ⟨fun i ↦ (A i).subst B,
      fun i ↦ constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hB) hB (hA₀ i), fun i ↦ ?_⟩
    have rel := congrArg (fun g : MvPowerSeries (Fin 2 × σ) ℂ_[p] ↦ g.subst v) (hA i)
    rw [subst_comp_subst_apply hA' hv] at rel
    simp only [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hB)]
    refine rel.trans ?_
    rw [blockLog, ← coe_substAlgHom hv, map_sum, Fin.sum_univ_two,
      coe_substAlgHom hv, subst_copy Z 0 i v hv, subst_copy Z 1 i v hv]
    simp only [v, B, ite_true, one_ne_zero, ite_false, seriesToCp, map_X, ← rename_eq_subst,
      show (fun j ↦ X (b,j) : σ → MvPowerSeries (I × σ) ℂ_[p]) = X ∘ Prod.mk b from rfl]
    change rename (Prod.mk b) (Z i) + (Z i).subst (fun j ↦ seriesToCp (a j)) = blockLog Z (insert b S) i
    rw [h]
    simp only [blockLog, sum_insert hb]

/-- The ordinary ternary cube quotient of the physical frame in chart coordinates. -/
def ternaryQuotient {A : Type*} [CommGroup A] (f : Finset (Fin 3) → A) : A :=
  f univ * f {0} * f {1} * f {2} / (f {0,1} * f {0,2} * f {1,2})

/-- The cubical comparison extends as a unit on the threefold product of the chart. -/
def HasIntegralCube (u : (MvPowerSeries σ ℂ_[p])ˣ) : Prop :=
  ternaryQuotient (blockFrame Z hZ u) ∈ integralUnits (p := p) (Fin 3 × σ)

/-- Evaluate the physical frame at a scalar multiple of the chart logarithm. -/
def scalarFrame (u : (MvPowerSeries σ ℂ_[p])ˣ) (c : ℂ_[p]) : (MvPowerSeries σ ℂ_[p])ˣ :=
  Units.map (substAlgHom (hasSubst_of_constantCoeff_zero (a := fun i ↦ c • Z i)
    (fun i ↦ by simp [smul_eq_C_mul, hZ]))).toMonoidHom u

theorem scalarFrame_val (u : (MvPowerSeries σ ℂ_[p])ˣ) (c : ℂ_[p]) :
    (scalarFrame Z hZ u c).val = u.val.subst (fun i ↦ c • Z i) := substAlgHom_apply _ _

private theorem scalarFrame_nat (u : (MvPowerSeries σ ℂ_[p])ˣ) (n : ℕ) :
    scalarFrame Z hZ u n = multipleFrame Z hZ u n := by
  apply Units.ext
  rw [scalarFrame_val, multipleFrame_val]
  simp only [Nat.cast_smul_eq_nsmul]

private theorem integralUnit_of_regular {β : Type} (v : (MvPowerSeries β ℂ_[p])ˣ)
    (hv : v.val ∈ seriesToCp.range) (h₀ : constantCoeff v.val = 1) :
    v ∈ integralUnits (p := p) β := by
  obtain ⟨G, hG⟩ := hv
  have hG₀ : constantCoeff G = 1 := Subtype.ext (hG ▸ h₀ : constantCoeff (seriesToCp G) = 1)
  have hGu : IsUnit G := isUnit_iff_constantCoeff.mpr (hG₀ ▸ isUnit_one)
  refine ⟨hGu.unit, Units.ext ?_⟩
  change seriesToCp hGu.unit.val = v.val
  rw [hGu.unit_spec, hG]

theorem ternaryQuotient_origin (u : (MvPowerSeries σ ℂ_[p])ˣ) (h : constantCoeff u.val = 1) :
    constantCoeff (ternaryQuotient (blockFrame Z hZ u)).val = 1 := by
  have hb (S : Finset (Fin 3)) : constantCoeff (blockFrame Z hZ u S).val = 1 := by
    rw [blockFrame_val]
    have hsub := hasSubst_of_constantCoeff_zero (blockLog_zero Z hZ S)
    have h0 := constantCoeff_subst_eq_zero hsub (blockLog_zero Z hZ S) (by
      rw [map_sub, h, map_one, sub_self] : constantCoeff (u.val - 1) = 0)
    rw [← coe_substAlgHom hsub, map_sub, map_one, coe_substAlgHom hsub, map_sub, map_one,
      sub_eq_zero] at h0
    exact h0
  change (Units.map constantCoeff.toMonoidHom (ternaryQuotient (blockFrame Z hZ u))).val = 1
  have hu (S : Finset (Fin 3)) : Units.map constantCoeff.toMonoidHom (blockFrame Z hZ u S) = 1 :=
    Units.ext (hb S)
  simp only [ternaryQuotient, map_div, map_mul, hu, mul_one, div_one, Units.val_one]

/-- At an odd prime, integrality of the square of the ternary cube quotient implies
`HasIntegralCube`. -/
theorem hasIntegralCube_of_square (hp3 : 3 ≤ p) (u : (MvPowerSeries σ ℂ_[p])ˣ)
    (h : constantCoeff u.val = 1)
    (hsq : (ternaryQuotient (blockFrame Z hZ u)).val ^ 2 ∈ seriesToCp.range) :
    HasIntegralCube Z hZ u := by
  have h₀ := ternaryQuotient_origin Z hZ u h
  have hcop : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
  set F := (ternaryQuotient (blockFrame Z hZ u)).val
  have hF_exp : expSubst (mvLogOf F) = F := expSubst_mvLogOf h₀
  have hlog₀ : constantCoeff (mvLogOf F) = 0 := constantCoeff_mvLogOf h₀
  have hF_mem : F ∈ seriesToCp.range := by
    rw [← hF_exp]
    exact New.Raynaud.expSubst_mem_range_of_pow hcop hlog₀ (by rwa [hF_exp])
  exact integralUnit_of_regular _ hF_mem h₀

/-- The symmetric doubling comparison extends as a unit on the chart. -/
def HasIntegralDoubling (u : (MvPowerSeries σ ℂ_[p])ˣ) : Prop :=
  multipleFrame Z hZ u 2 / multipleFrame Z hZ u 1 ^ 4 ∈ integralUnits (p := p) σ

/-- Substitute the increments x, x, -x in the ternary cube. For an odd chart
logarithm the symmetry comparison is sufficient for the doubling isomorphism. -/
theorem doubling_of_cube_symmetry (u : (MvPowerSeries σ ℂ_[p])ˣ) (h₀ : constantCoeff u.val = 1)
    (hneg : ∀ j, rescale (fun _ ↦ (-1 : ℂ_[p])) (Z j) = -Z j)
    (hc : HasIntegralCube Z hZ u)
    (hs : (scalarFrame Z hZ u (-1) / multipleFrame Z hZ u 1).val ∈ seriesToCp.range) :
    HasIntegralDoubling Z hZ u := by
  let f := scalarFrame Z hZ u
  have fs (c : ℂ_[p]) : constantCoeff (f c).val = 1 := by
    rw [show (f c).val = _ from scalarFrame_val Z hZ u c]
    exact New.Raynaud.constantCoeff_subst_of_one h₀ (fun i ↦ by simp [smul_eq_C_mul, hZ])
  have hzero : f 0 = 1 := by
    apply Units.ext
    rw [show (f 0).val = _ from scalarFrame_val Z hZ u 0]
    simp only [zero_smul, ← Pi.zero_def, subst_zero_eq_C_constantCoeff, h₀, map_one, Units.val_one]
  have sym : f (-1) / f 1 ∈ integralUnits (p := p) σ := by
    apply integralUnit_of_regular
    · simpa only [f, ← scalarFrame_nat Z hZ u 1, Nat.cast_one] using hs
    · change (Units.map constantCoeff.toMonoidHom (f (-1) / f 1)).val = 1
      rw [map_div, show Units.map constantCoeff.toMonoidHom (f (-1)) = 1 from Units.ext (fs _),
        show Units.map constantCoeff.toMonoidHom (f 1) = 1 from Units.ext (fs _), div_one, Units.val_one]
  let c : Fin 3 → valRingCp p := ![1,1,-1]
  let B (v : Fin 3 × σ) : MvPowerSeries σ (valRingCp p) := c v.1 • X v.2
  have hB := hasSubst_of_constantCoeff_zero (a := B) (fun v ↦ by simp [B, smul_eq_C_mul])
  let v (x : Fin 3 × σ) := seriesToCp (B x)
  have hv : HasSubst v := hB.map _
  let φ := Units.map (substAlgHom (R := ℂ_[p]) hv).toMonoidHom
  have hZc (a : Fin 3) (j : σ) : (Z j).subst (fun i ↦ v (a,i)) = (c a : ℂ_[p]) • Z j := by
    have hh : (fun i ↦ v (a,i)) = (fun _ : σ ↦ (c a : ℂ_[p])) • X := by
      funext i
      simp only [v, B, seriesToCp_smul, Pi.smul_apply', seriesToCp, map_X]
    rw [hh, ← rescale_eq_subst]
    fin_cases a <;> simp [c, ← Pi.one_def, hneg]
  have pull (S : Finset (Fin 3)) :
      φ (blockFrame Z hZ u S) = f (∑ a ∈ S, (c a : ℂ_[p])) := by
    apply Units.ext
    change substAlgHom hv (blockFrame Z hZ u S).val = _
    rw [substAlgHom_apply, blockFrame_val, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (blockLog_zero Z hZ S)) hv,
      show (f _).val = _ from scalarFrame_val Z hZ u _]
    congr 1
    funext j
    simp only [blockLog, ← coe_substAlgHom hv, map_sum, coe_substAlgHom hv, subst_copy Z _ _ v hv,
      hZc, Finset.sum_smul]
  obtain ⟨G, hG⟩ := hc
  have hφ : φ (ternaryQuotient (blockFrame Z hZ u)) ∈ integralUnits (p := p) σ := by
    refine ⟨Units.map (substAlgHom (R := valRingCp p) hB).toMonoidHom G, ?_⟩
    rw [← hG]
    apply Units.ext
    change seriesToCp (substAlgHom hB G.val) = substAlgHom hv (seriesToCp G.val)
    simpa only [substAlgHom_apply] using (map_subst (h := (valRingCp p).subtype) hB G.val)
  have ht : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  simp [ternaryQuotient, map_div, map_mul, pull, ht, c, hzero] at hφ
  norm_num at hφ
  have h := (integralUnits (p := p) σ).div_mem sym hφ
  unfold HasIntegralDoubling
  rw [← scalarFrame_nat, ← scalarFrame_nat, Nat.cast_ofNat, Nat.cast_one]
  convert h using 1
  change f 2 / f 1 ^ 4 = _
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_pow]
  abel

omit [Fintype I] in
private theorem cube_on_blocks [DecidableEq I] (hadd : HasIntegralAddition Z)
    (u : (MvPowerSeries σ ℂ_[p])ˣ) (hc : HasIntegralCube Z hZ u)
    (S : Finset I) (a b : I) (ha : a ∉ S) (hb : b ∉ insert a S) :
    let f := blockFrame Z hZ u
    f (insert a (insert b S)) * f S * f {a} * f {b} /
      (f (insert a S) * f (insert b S) * f {a,b}) ∈ integralUnits (p := p) (I × σ) := by
  classical
  let T : Fin 3 → Finset I := ![S, {a}, {b}]
  have hd (i j : Fin 3) (hij : i ≠ j) : Disjoint (T i) (T j) := by
    have hba : b ≠ a := fun h ↦ hb (mem_insert.mpr (Or.inl h))
    have hbS : b ∉ S := fun h ↦ hb (mem_insert_of_mem h)
    fin_cases i <;> fin_cases j <;> simp_all [T, ne_comm]
  choose A hA₀ hA using (fun i ↦ blockLog_lift Z hZ hadd (T i))
  let B (v : Fin 3 × σ) := A v.1 v.2
  have hB := hasSubst_of_constantCoeff_zero (fun v : Fin 3 × σ ↦ hA₀ v.1 v.2)
  let v (i : Fin 3 × σ) := seriesToCp (B i)
  have hv : HasSubst v := hB.map _
  let φ := Units.map (substAlgHom (R := ℂ_[p]) hv).toMonoidHom
  have hφ (J : Finset (Fin 3)) : φ (blockFrame Z hZ u J) = blockFrame Z hZ u (J.biUnion T) := by
    apply Units.ext
    change substAlgHom hv (blockFrame Z hZ u J).val = _
    simp only [blockFrame_val, substAlgHom_apply]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (blockLog_zero Z hZ J)) hv]
    congr 1
    funext j
    simp only [blockLog, ← coe_substAlgHom hv, map_sum, coe_substAlgHom hv, subst_copy Z _ _ v hv]
    rw [sum_biUnion (fun i _ j _ hij ↦ hd i j hij)]
    exact sum_congr rfl fun i _ ↦ hA i j
  obtain ⟨U, hU⟩ := hc
  refine ⟨Units.map (substAlgHom (R := valRingCp p) hB).toMonoidHom U, ?_⟩
  have hmap : Units.map seriesToCp.toMonoidHom
      (Units.map (substAlgHom (R := valRingCp p) hB).toMonoidHom U) =
        φ (Units.map seriesToCp.toMonoidHom U) := by
    apply Units.ext
    change seriesToCp (substAlgHom hB U.val) = substAlgHom hv (seriesToCp U.val)
    simp only [substAlgHom_apply, seriesToCp, map_subst hB]
    rfl
  rw [hmap, hU, ternaryQuotient]
  simp only [map_div, map_mul, hφ]
  have ht : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  simp [ht, T]

/-- Cubical and doubling isomorphisms on the unscaled integral group chart imply
integral multiplication with Frobenius support modulo the full ideal generated by p. -/
theorem multiplication_of_cube (hodd : 3 ≤ p) (hadd : HasIntegralAddition Z)
    (u : (MvPowerSeries σ ℂ_[p])ˣ) (h₀ : constantCoeff u.val = 1)
    (hc : HasIntegralCube Z hZ u) (h₂ : HasIntegralDoubling Z hZ u) :
    ∃ Q : MvPowerSeries σ (valRingCp p),
      seriesToCp Q = (multipleFrame Z hZ u p / multipleFrame Z hZ u 1 ^ p ^ 2).val ∧
      ∀ d : σ →₀ ℕ, (¬∃ e, d = p • e) → (p : valRingCp p) ∣ coeff d Q := by
  refine bounds_of_comparisons hodd (blockFrame (I := Fin p) Z hZ u) ?_
    (blockFrame_perm Z hZ u) (cube_on_blocks (I := Fin p) Z hZ hadd u hc)
    (multipleFrame Z hZ u) (blockFrame_diag Z hZ u) h₂
  apply Units.ext
  rw [blockFrame_val]
  change u.val.subst (blockLog Z (∅ : Finset (Fin p))) = 1
  rw [show blockLog Z (∅ : Finset (Fin p)) = 0 by funext i; simp [blockLog],
    subst_zero_eq_C_constantCoeff, h₀, map_one, map_one]

end Chart

end ERH.CubicalMultiplication
