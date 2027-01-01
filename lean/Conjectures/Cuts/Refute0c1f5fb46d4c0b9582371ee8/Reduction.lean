import Mathlib

noncomputable section
namespace AU
open IsDedekindDomain HeightOneSpectrum WithZero
open scoped Polynomial
abbrev k := ZMod 2
abbrev F := RatFunc k
local instance decF : DecidableEq F := Classical.decEq _
abbrev Ainf := (RatFunc.inftyValuation k).valuationSubring.toSubring
abbrev Afin := FunctionField.ringOfIntegers k F
abbrev FinP := HeightOneSpectrum (↥Afin)
abbrev InfP := HeightOneSpectrum (↥Ainf)

local instance dvr : IsDiscreteValuationRing Ainf :=
  inferInstanceAs (IsDiscreteValuationRing (RatFunc.inftyValuation k).valuationSubring)
local instance frac : IsFractionRing Ainf F :=
  inferInstanceAs (IsFractionRing (RatFunc.inftyValuation k).valuationSubring F)

def wInf : InfP := IsDiscreteValuationRing.maximalIdeal Ainf

theorem inf_unique (w : InfP) : w = wInf :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)

theorem inf_equiv : (wInf.valuation F).IsEquiv (RatFunc.inftyValuation k) :=
  (IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv
    (RatFunc.inftyValuation k).valuationSubring).trans
      (RatFunc.inftyValuation k).isEquiv_valuation_valuationSubring.symm

theorem poly_surjective : Function.Surjective (algebraMap k[X] Afin) := by
  intro y
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (show IsIntegral k[X] (y : F) from y.property)
  exact ⟨p, Subtype.ext hp⟩

local instance pid : IsPrincipalIdealRing Afin :=
  IsPrincipalIdealRing.of_surjective _ poly_surjective

section PID
variable {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L]
  [Algebra R L] [IsFractionRing R L]

theorem approx_local (v : HeightOneSpectrum R) (x : v.adicCompletion L) :
    ∃ y : L, Valued.v (x - algebraMap L _ y) < 1 := by
  have h := (Valued.isOpen_ball (v.adicCompletion L) 1).preimage
    (continuous_const.sub continuous_id : Continuous fun t : v.adicCompletion L => x - t)
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap L).exists_mem_open h
    ⟨x, by simp⟩
  exact ⟨y, (Valued.v.restrict_lt_one_iff).mp hy⟩

variable [IsPrincipalIdealRing R]

/-- 主理想的生成元给出只在指定素点非平凡的赋值。 -/
theorem single_value (L : Type) [Field L] [Algebra R L] [IsFractionRing R L]
    (v : HeightOneSpectrum R) (a : ℤᵐ⁰) (ha : a ≠ 0) :
    ∃ y : Lˣ, v.valuation L y = a ∧ ∀ w : HeightOneSpectrum R, w ≠ v → w.valuation L y = 1 := by
  let p := Submodule.IsPrincipal.generator v.asIdeal
  have hp : v.asIdeal = Ideal.span {p} :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hn : p ≠ 0 := fun h => v.ne_bot (hp.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hp' : algebraMap R L p ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors
    (algebraMap R L) (IsFractionRing.injective R L) (mem_nonZeroDivisors_of_ne_zero hn)
  refine ⟨Units.mk0 ((algebraMap R L p)⁻¹ ^ a.log)
    (zpow_ne_zero _ (inv_ne_zero hp')), ?_, ?_⟩
  · rw [Units.val_mk0, map_zpow₀, map_inv₀, valuation_of_algebraMap,
      v.intValuation_singleton hn hp, exp_neg, inv_inv]
    simpa using (exp_log ha)
  · intro w hw
    have h : w.valuation L (algebraMap R L p) = 1 := by
      rw [valuation_eq_one_iff_notMem]
      intro hg
      exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isMaximal.ne_top
        (by rw [hp]; exact (Ideal.span_singleton_le_iff_mem _).mpr hg)).symm)
    simp only [Units.val_mk0, map_zpow₀, map_inv₀, h, inv_one, one_zpow]

theorem match_values (L : Type) [Field L] [Algebra R L] [IsFractionRing R L]
    (a : HeightOneSpectrum R → ℤᵐ⁰) (ha : ∀ v, a v ≠ 0) (hf : {v | a v ≠ 1}.Finite) :
    ∃ y : Lˣ, ∀ v : HeightOneSpectrum R, v.valuation L y = a v := by
  classical
  choose t ht hn using fun v => single_value L v (a v) (ha v)
  refine ⟨∏ v ∈ hf.toFinset, t v, fun v => ?_⟩
  change v.valuation L ((Units.coeHom L) _) = _
  rw [map_prod, map_prod, Finset.prod_eq_single v]
  · exact ht v
  · exact fun w _ h => hn w v (Ne.symm h)
  · intro h
    exact (ht v).trans (by simpa using h)

theorem single_approx (v : HeightOneSpectrum R) (x : v.adicCompletion L) :
    ∃ y : L, Valued.v (x - algebraMap L _ y) ≤ 1 ∧
      ∀ w : HeightOneSpectrum R, w ≠ v → w.valuation L y ≤ 1 := by
  obtain ⟨z, hz⟩ := approx_local v x
  by_cases h : z = 0
  · exact ⟨z, hz.le, fun w _ => by simp [h]⟩
  have hn : v.valuation L z ≠ 0 := by simp [h]
  obtain ⟨d, hd, he⟩ := single_value L v _ (inv_ne_zero hn)
  have hd0 : 0 < v.valuation L d := pos_of_ne_zero (by simp)
  have hi : v.valuation L (d.val * z) ≤ 1 := by rw [map_mul, hd, inv_mul_cancel₀ hn]
  obtain ⟨r, hr⟩ := v.exists_valuation_sub_lt_of_integer hi
    (Units.mk0 (v.valuation L d) (by simp))
  let y := algebraMap R L r / d.val
  have hy : v.valuation L (z - y) ≤ 1 := by
    have hz' : z - y = (d.val * z - algebraMap R L r) / d.val := by
      unfold y
      field_simp
    rw [hz', map_div₀, div_le_one₀ hd0, Valuation.map_sub_swap]
    exact hr.le
  refine ⟨y, ?_, fun w hw => ?_⟩
  · rw [show x - algebraMap L _ y = (x - algebraMap L _ z) + algebraMap L _ (z-y) by
      rw [map_sub]; abel]
    apply Valuation.map_add_le _ hz.le
    exact (v.valuedAdicCompletion_eq_valuation' (z-y)).trans_le hy
  · unfold y
    rw [map_div₀, he w hw, div_one]
    exact w.valuation_le_one _


theorem finite_approx (x : FiniteAdeleRing R L) :
    ∃ y : L, ∀ v : HeightOneSpectrum R, Valued.v (x v - algebraMap L _ y) ≤ 1 := by
  classical
  choose t ht hn using fun v => single_approx v (x v)
  let s := x.finite_valued_one_lt.toFinset
  refine ⟨∑ v ∈ s, t v, fun v => ?_⟩
  have aux (u : Finset (HeightOneSpectrum R)) (hu : v ∉ u) :
      Valued.v (algebraMap L (v.adicCompletion L) (∑ w ∈ u, t w)) ≤ 1 :=
    (v.valuedAdicCompletion_eq_valuation' _).trans_le <|
      Valuation.map_sum_le _ fun w hw => hn w v (by rintro rfl; contradiction)
  by_cases hv : v ∈ s
  · rw [← Finset.add_sum_erase _ _ hv, map_add, ← sub_sub]
    exact Valuation.map_sub_le _ (ht v) (aux _ (Finset.notMem_erase _ _))
  · have h : Valued.v (x v) ≤ 1 := by simpa [s] using hv
    exact Valuation.map_sub_le _ h (aux _ hv)

end PID

theorem polynomial_part (x : F) :
    ∃ p : k[X], RatFunc.inftyValuation k (x - algebraMap k[X] F p) < 1 := by
  let f := algebraMap k[X] F
  have hd := x.denom_ne_zero
  have hne : f x.denom ≠ 0 := by simpa [f] using hd
  refine ⟨x.num / x.denom, ?_⟩
  have h : x - f (x.num / x.denom) = f (x.num % x.denom) / f x.denom := by
    rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, sub_div,
      mul_div_cancel_left₀ _ hne, show f x.num / f x.denom = x from x.num_div_denom]
  rw [h, map_div₀, div_lt_one₀ (pos_of_ne_zero (by simp [hne]))]
  by_cases hn : x.num % x.denom = 0
  · rw [hn, map_zero, map_zero]
    exact pos_of_ne_zero (by simp [hne])
  change RatFunc.inftyValuationDef k _ < RatFunc.inftyValuationDef k _
  rw [RatFunc.inftyValuation.polynomial k hn, RatFunc.inftyValuation.polynomial k hd]
  exact exp_lt_exp.mpr (Int.ofNat_lt.mpr
    (Polynomial.natDegree_lt_natDegree hn (Polynomial.degree_mod_lt _ hd)))

abbrev Af := FiniteAdeleRing (↥Afin) F
abbrev A := Af × (∀ w : InfP, w.adicCompletion F)
def O_A : Subring A :=
  {/- 逐处取整 -/carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
   /- 乘法封闭 -/mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
   /- 乘法单位 -/one_mem' := ⟨fun _ => Subring.one_mem _, fun _ => Subring.one_mem _⟩
   /- 加法封闭 -/add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
   /- 加法单位 -/zero_mem' := ⟨fun _ => Subring.zero_mem _, fun _ => Subring.zero_mem _⟩
   /- 取负封闭 -/neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
abbrev G := Matrix.GeneralLinearGroup (Fin 2) A
def K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
def diagEmb : F →+* A := RingHom.prod (FiniteAdeleRing.algebraMap Afin F)
  (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))
def G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
def scalarGL : Aˣ →* G :=
  { toFun := fun z => Units.mk (Matrix.diagonal (fun _ : Fin 2 => (z : A))) (Matrix.diagonal (fun _ : Fin 2 => z.inv))
      (by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact z.val_inv)
      (by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact z.inv_val)
    map_one' := by apply Units.ext; exact Matrix.diagonal_one
    map_mul' := fun a b => by apply Units.ext; exact (Matrix.diagonal_mul_diagonal (fun _ : Fin 2 => (a : A)) (fun _ : Fin 2 => (b : A))).symm }

def fv (v : FinP) : Valuation A ℤᵐ⁰ :=
  Valued.v.comap (show A →+* v.adicCompletion F from
    { toFun := fun a => a.1 v
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl })

def iv : Valuation A ℤᵐ⁰ :=
  Valued.v.comap ((Pi.evalRingHom _ wInf).comp (RingHom.snd Af (∀ w : InfP, w.adicCompletion F)))

theorem memO {x : A} : x ∈ O_A ↔ (∀ v, fv v x ≤ 1) ∧ iv x ≤ 1 :=
  ⟨fun h => ⟨h.1, h.2 wInf⟩, fun h => ⟨h.1, fun w => by rw [inf_unique w]; exact h.2⟩⟩

theorem fv_diag (v : FinP) (x : F) : fv v (diagEmb x) = v.valuation F x :=
  v.valuedAdicCompletion_eq_valuation' x
theorem iv_diag (x : F) : iv (diagEmb x) = wInf.valuation F x :=
  wInf.valuedAdicCompletion_eq_valuation' x

/-- 在有限处同时取整，再减去无穷处的多项式部分。 -/
theorem global_approx (x : A) :
    ∃ y : F, (∀ v, fv v (x - diagEmb y) ≤ 1) ∧ iv (x - diagEmb y) < 1 := by
  obtain ⟨z, hz⟩ := finite_approx x.1
  let b := x - diagEmb z
  obtain ⟨t, ht⟩ := approx_local wInf (b.2 wInf)
  obtain ⟨p, hp⟩ := polynomial_part t
  let a : F := algebraMap k[X] F p
  refine ⟨z + a, ?_⟩
  rw [map_add, ← sub_sub]
  refine ⟨fun v => (fv v).map_sub_le (hz v) ?_, ?_⟩
  · rw [fv_diag]
    exact v.valuation_le_one (algebraMap k[X] Afin p)
  · change iv (b - diagEmb a) < 1
    rw [show b - diagEmb a = (b - diagEmb t) + diagEmb (t - a) by rw [map_sub]; abel]
    refine iv.map_add_lt ht ?_
    rw [iv_diag]
    exact inf_equiv.lt_one_iff_lt_one.mpr hp

theorem global_constant (x : F) (h : diagEmb x ∈ O_A) : ∃ c : k, RatFunc.C c = x := by
  obtain ⟨hf,hi⟩ := memO.mp h
  simp only [fv_diag] at hf
  rw [iv_diag, inf_equiv.le_one_iff_le_one] at hi
  obtain ⟨r, rfl⟩ := mem_integers_of_valuation_le_one F x hf
  obtain ⟨p, rfl⟩ := poly_surjective r
  change RatFunc.inftyValuationDef k (algebraMap k[X] F p) ≤ 1 at hi
  change ∃ c : k, RatFunc.C c = algebraMap k[X] F p
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  rw [RatFunc.inftyValuation.polynomial k hp] at hi
  have he : p.natDegree = 0 := by simpa using hi
  exact ⟨p.coeff 0, by rw [← RatFunc.algebraMap_C, ← Polynomial.eq_C_of_natDegree_eq_zero he]⟩


abbrev GLtwo (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R
def D := G_F ⊔ scalarGL.range
def constEmb : GLtwo k →* G := Matrix.GeneralLinearGroup.map (diagEmb.comp RatFunc.C)

theorem scalar_comm (z : Aˣ) (g : G) : scalarGL z * g = g * scalarGL z :=
  Matrix.GeneralLinearGroup.scalar_commute z g

theorem scalar_apply (z : Aˣ) (g : G) (i j : Fin 2) :
    (scalarGL z * g).val i j = z.val * g.val i j :=
  Matrix.diagonal_mul _ _ _ _

theorem split_D {g : G} (hg : g ∈ D) :
    ∃ z : Aˣ, ∃ m : GLtwo F, g = scalarGL z * Matrix.GeneralLinearGroup.map diagEmb m := by
  have hc : scalarGL.range ≤ Subgroup.center G := by
    rintro _ ⟨z, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun x => (scalar_comm z x).symm
  let _ : scalarGL.range.Normal := Subgroup.normal_of_le_center hc
  obtain ⟨a, ⟨m,rfl⟩, b, ⟨z,rfl⟩, h⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  exact ⟨z,m, h.symm.trans (scalar_comm z _).symm⟩

theorem K_entry {g : G} (hg : g ∈ K0) (i j : Fin 2) : g.val i j ∈ O_A := by
  obtain ⟨u,rfl⟩ := hg
  exact (u.val i j).property

/-- 取逆矩阵的一个非零系数，乘原矩阵的任一系数，标量因子恰好抵消。 -/
theorem split_constant (g : K0) (hg : g.val ∈ D) :
    ∃ c : GLtwo k, ∃ z : Aˣ, g.val = scalarGL z * constEmb c := by
  obtain ⟨z, m, hm⟩ := split_D hg
  have he (i j : Fin 2) : g.val.val i j = z.val * diagEmb (m.val i j) := by
    rw [hm, scalar_apply]; rfl
  have hf (i j : Fin 2) : (g.val⁻¹).val i j = (z⁻¹).val * diagEmb ((m⁻¹).val i j) := by
    rw [hm, mul_inv_rev, ← map_inv, ← map_inv, ← scalar_comm, scalar_apply]; rfl
  classical
  obtain ⟨p,q,hpq⟩ : ∃ p q, (m⁻¹).val p q ≠ 0 := by
    by_contra! h
    exact (m⁻¹).ne_zero (Matrix.ext h)
  let u : Fˣ := Units.mk0 ((m⁻¹).val p q) hpq
  have ex (i j : Fin 2) : ∃ r : k, RatFunc.C r = u.val * m.val i j := by
    apply global_constant
    have h := O_A.mul_mem (K_entry (K0.inv_mem g.property) p q) (K_entry g.property i j)
    rw [hf, he, mul_mul_mul_comm, Units.inv_mul, one_mul, ← map_mul] at h
    exact h
  choose c hc using ex
  let C : Matrix (Fin 2) (Fin 2) k := Matrix.of c
  have hC : C.map (RatFunc.C : k →+* F) =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u * m).val := by
    ext i j
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_mul]
    exact hc i j
  have hn : C.det ≠ 0 := by
    intro h
    apply Matrix.GeneralLinearGroup.det_ne_zero
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u * m)
    rw [← hC]
    exact (RingHom.map_det (RatFunc.C : k →+* F) C).symm.trans (by rw [h, map_zero])
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero C hn,
    z * (Units.map diagEmb u)⁻¹, Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  rw [he, scalar_apply, Units.val_mul]
  change _ = z.val * _ * diagEmb (RatFunc.C (c i j))
  rw [hc, map_mul, mul_assoc]
  let w : Aˣ := Units.map diagEmb u
  change _ = z.val * ((w⁻¹).val * (w.val * diagEmb (m.val i j)))
  rw [← mul_assoc (w⁻¹).val, Units.inv_mul, one_mul]

section Row
variable {L : Type} [Field L] (v : Valuation L ℤᵐ⁰)
theorem local_row (x y : L) :
    ∃ u t q r : v.valuationSubring,
      x * r.val = y * q.val ∧ u.val * q.val + t.val * r.val = 1 := by
  rcases le_total (v x) (v y) with h | h
  · by_cases hy : y = 0
    · have hx : x = 0 := by simpa [hy] using h
      exact ⟨0,1,0,1,by simp [hx], by simp⟩
    have hp : 0 < v y := pos_of_ne_zero (by simp [hy])
    refine ⟨0, 1, ⟨x / y, show v (x/y) ≤ 1 by rw [map_div₀, div_le_one₀ hp]; exact h⟩, 1,
      ?_, by simp⟩
    change x * 1 = y * (x / y)
    field_simp
  · by_cases hx : x = 0
    · have hy : y = 0 := by simpa [hx] using h
      exact ⟨1,0,1,0,by simp [hy], by simp⟩
    have hp : 0 < v x := pos_of_ne_zero (by simp [hx])
    refine ⟨1, 0, 1, ⟨y / x, show v (y/x) ≤ 1 by rw [map_div₀, div_le_one₀ hp]; exact h⟩,
      ?_, by simp⟩
    change x * (y / x) = y * 1
    field_simp
end Row

def glue (x : ∀ v : FinP, v.adicCompletionIntegers F)
    (y : ∀ w : InfP, w.adicCompletionIntegers F) : O_A :=
  ⟨(⟨fun v => (x v).val, Filter.Eventually.of_forall fun v => (x v).property⟩,
    fun w => (y w).val), fun v => (x v).property, fun w => (y w).property⟩

theorem adele_row (x y : A) :
    ∃ u t q r : O_A, x * r.val = y * q.val ∧ u * q + t * r = 1 := by
  choose u t q r he hd using fun v : FinP => local_row Valued.v (x.1 v) (y.1 v)
  choose u' t' q' r' he' hd' using fun w : InfP => local_row Valued.v (x.2 w) (y.2 w)
  refine ⟨glue u u', glue t t', glue q q', glue r r', ?_, ?_⟩
  · exact Prod.ext (FiniteAdeleRing.ext F he) (funext he')
  · exact Subtype.ext (Prod.ext (FiniteAdeleRing.ext F hd) (funext hd'))

section Matrices
variable {R : Type} [CommRing R]

def tri (a : Rˣ) (b : R) (c : Rˣ) : GLtwo R :=
  Matrix.GeneralLinearGroup.mk'' !![a.val, b; 0, c.val] (by
    rw [Matrix.det_fin_two]
    simp)

def un (b : R) : GLtwo R := tri 1 b 1
def dgl (a : Rˣ) : GLtwo R := tri a 0 1

@[simp] theorem tri_val (a : Rˣ) (b : R) (c : Rˣ) :
    (tri a b c).val = !![a.val, b; 0, c.val] := rfl

def rowGL (u t q r : R) (h : u * q + t * r = 1) : GLtwo R :=
  Matrix.GeneralLinearGroup.mk'' !![r, u; -q, t] (by
    rw [Matrix.det_fin_two]
    simpa [mul_comm, add_comm] using (show IsUnit (u*q+t*r) by rw [h]; exact isUnit_one))

end Matrices

/-- 把各处的本原行拼成行列式为 1 的整矩阵，右乘后消去左下角。 -/
theorem iwasawa (g : G) : ∃ (k₀ : K0) (a : Aˣ) (b : A) (c : Aˣ),
    g * k₀.val = tri a b c ∧ a.val * c.val = g.val.det ∧
    ∀ v : Valuation A ℤᵐ⁰, (∀ x ∈ O_A, v x ≤ 1) →
      v c.val ≤ max (v (g.val 1 0)) (v (g.val 1 1)) := by
  obtain ⟨u,t,q,r,hr,he⟩ := adele_row (g.val 1 0) (g.val 1 1)
  let k₀ : K0 := ⟨Matrix.GeneralLinearGroup.map O_A.subtype (rowGL u t q r he), _, rfl⟩
  have hk : k₀.val.val = !![r.val, u.val; -q.val, t.val] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  let h := g * k₀.val
  have h10 : h.val 1 0 = 0 := by
    change (g.val * k₀.val.val) 1 0 = 0
    simp [hk, Matrix.mul_apply, Fin.sum_univ_two, hr]
  have hdet : h.val 0 0 * h.val 1 1 = g.val.det := by
    have e : k₀.val.val.det = 1 := by
      rw [hk, Matrix.det_fin_two]
      change r.val * t.val - u.val * -q.val = 1
      rw [mul_neg, sub_neg_eq_add, mul_comm r.val, add_comm]
      exact congrArg Subtype.val he
    rw [← mul_one g.val.det, ← e, ← Matrix.det_mul]
    change _ = h.val.det
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  have hu : IsUnit (h.val 0 0 * h.val 1 1) := hdet.symm ▸ g.det.isUnit
  let a := (isUnit_of_mul_isUnit_left hu).unit
  let c := (isUnit_of_mul_isUnit_right hu).unit
  refine ⟨k₀,a,h.val 0 1,c,?_,hdet,?_⟩
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    change h.val i j = _
    rw [tri_val]
    fin_cases i <;> fin_cases j <;> first | rfl | exact h10
  · intro v hv
    change v ((g.val * k₀.val.val) 1 1) ≤ _
    rw [hk, Matrix.mul_apply, Fin.sum_univ_two]
    apply v.map_add_le
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hv u.val u.property)).trans (le_max_left _ _)
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hv t.val t.property)).trans (le_max_right _ _)

theorem vunit (v : Valuation A ℤᵐ⁰) (u : Aˣ) : v u.val ≠ 0 :=
  (u.isUnit.map v).ne_zero

theorem vinv (v : Valuation A ℤᵐ⁰) (u : Aˣ) : v (u⁻¹).val = (v u.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, Units.inv_mul, map_one]

def place (g : G) := DoubleCoset.mk D K0 g

theorem place_left (g d : G) (hd : d ∈ D) : place g = place (d * g) :=
  DoubleCoset.eq.mpr ⟨d, hd, 1, K0.one_mem, by rw [mul_one]⟩

theorem place_right (g t : G) (ht : t ∈ K0) : place g = place (g * t) :=
  DoubleCoset.eq.mpr ⟨1, D.one_mem, t, ht, by rw [one_mul]⟩

theorem un_D (y : F) : un (diagEmb y) ∈ D := by
  apply (le_sup_left : G_F ≤ D)
  refine ⟨un y, Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  rw [Matrix.GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp [un]

theorem un_K (x : A) (hx : x ∈ O_A) : un x ∈ K0 := by
  refine ⟨un (⟨x,hx⟩ : O_A), Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> rfl

theorem dgl_K (x : Aˣ) (hx : x.val ∈ O_A) (hy : (x⁻¹).val ∈ O_A) : dgl x ∈ K0 := by
  let u : O_Aˣ := ⟨⟨x.val,hx⟩,⟨(x⁻¹).val,hy⟩,Subtype.ext x.val_inv,Subtype.ext x.inv_val⟩
  refine ⟨dgl u, Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> rfl

theorem scalar_tri (a c : Aˣ) (b : A) :
    place (tri a b c) = place (tri (c⁻¹*a) ((c⁻¹).val*b) 1) := by
  rw [place_left _ _ ((le_sup_right : scalarGL.range ≤ D) (show scalarGL c⁻¹ ∈ scalarGL.range from ⟨_,rfl⟩))]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [scalar_apply, tri_val, tri_val]
  fin_cases i <;> fin_cases j <;> simp

theorem normalize_finite (a : Aˣ) (b : A) :
    ∃ a' : Aˣ, ∃ b' : A, (∀ v, fv v a'.val = 1) ∧
      place (tri a b 1) = place (tri a' b' 1) := by
  let af : Afˣ := Units.map (RingHom.fst Af (∀ w : InfP, w.adicCompletion F)) a
  have hf : {v | fv v a.val ≠ 1}.Finite :=
    FiniteAdeleRing.hasFiniteMulSupport_valued af
  obtain ⟨x, hx⟩ := match_values F (fun v => fv v a.val) (fun v => vunit _ a) hf
  let u : Aˣ := Units.map diagEmb x
  have hu : dgl u⁻¹ ∈ D := by
    apply (le_sup_left : G_F ≤ D)
    refine ⟨dgl x⁻¹, Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
    rw [Matrix.GeneralLinearGroup.map_apply]
    fin_cases i <;> fin_cases j <;> simp [dgl, u]
  refine ⟨u⁻¹*a, (u⁻¹).val*b, fun v => ?_, ?_⟩
  · rw [Units.val_mul, map_mul, vinv, show fv v u.val = fv v a.val from
      (fv_diag v x).trans (hx v), inv_mul_cancel₀ (vunit _ _)]
  · rw [place_left _ _ hu]
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [dgl]

theorem reduce_upper (a : Aˣ) (b : A) :
    ∃ b' : A, (∀ v, fv v b' ≤ 1) ∧ iv b' < 1 ∧
      place (tri a b 1) = place (tri a b' 1) := by
  obtain ⟨y, h, h'⟩ := global_approx b
  refine ⟨_, h, h', ?_⟩
  rw [place_left _ _ (un_D (-y))]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [un, sub_eq_add_neg]

theorem rotate (a : Aˣ) (b : A) :
    ∃ g : G, place (tri a b 1) = place g ∧ g.val = !![0,-1;a.val,b] := by
  let w : GLtwo F := rowGL (-1) 0 (-1) 0 (by simp)
  let s : G := Matrix.GeneralLinearGroup.map diagEmb w
  have hs : s ∈ D := (le_sup_left : G_F ≤ D) (show s ∈ G_F from ⟨w,rfl⟩)
  have he : s.val = !![0,-1;1,0] := by
    apply Matrix.ext
    intro i j
    change (Matrix.GeneralLinearGroup.map diagEmb w).val i j = _
    rw [Matrix.GeneralLinearGroup.map_apply]
    fin_cases i <;> fin_cases j <;> simp [w, rowGL]
  refine ⟨_, place_left _ _ hs, ?_⟩
  apply Matrix.ext
  intro i j
  rw [Units.val_mul, he, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

theorem lower_bound (g : G) (k₀ : K0) (a : Aˣ) (b : A) (c : Aˣ)
    (h : g * k₀.val = tri a b c) (v : Valuation A ℤᵐ⁰) (hv : ∀ x ∈ O_A, v x ≤ 1) :
    v (g.val 1 0) ≤ v c.val := by
  have hg : g = tri a b c * k₀.val⁻¹ := by rw [← h, mul_inv_cancel_right]
  rw [hg, Units.val_mul, tri_val, Matrix.mul_apply, Fin.sum_univ_two]
  change v (0 * _ + c.val * (k₀.val⁻¹).val 1 0) ≤ _
  rw [zero_mul, zero_add, map_mul]
  exact mul_le_of_le_one_right zero_le (hv _ (K_entry (K0.inv_mem k₀.property) 1 0))

/-- 两个首行系数在无穷处都严格小于 1 时，换行后新的右下角 c 也严格小于 1。
    归一化把对角比的指数增加 -2 log |c|，同时保留所有有限处的单位条件。 -/
theorem step (a : Aˣ) (b : A) (ha : ∀ v, fv v a.val = 1) (hb : ∀ v, fv v b ≤ 1)
    (hi : iv a.val < 1) (hj : iv b < 1) :
    ∃ (a' : Aˣ) (b' : A), (∀ v, fv v a'.val = 1) ∧
      place (tri a b 1) = place (tri a' b' 1) ∧
      (-(iv a'.val).log).toNat < (-(iv a.val).log).toNat := by
  obtain ⟨g,hg,he⟩ := rotate a b
  obtain ⟨k₀,r,t,c,hk,hd,hv⟩ := iwasawa g
  have hdet : r.val * c.val = a.val := by
    rw [hd, he, Matrix.det_fin_two]
    simp
  have hrow : ∀ v : Valuation A ℤᵐ⁰, (∀ x ∈ O_A, v x ≤ 1) →
      v c.val ≤ max (v a.val) (v b) := by
    rw [he] at hv
    exact hv
  have hc (v : FinP) : fv v c.val = 1 := by
    have hO : ∀ x ∈ O_A, fv v x ≤ 1 := fun _ h => (memO.mp h).1 v
    have h₁ := lower_bound g k₀ r t c hk (fv v) hO
    rw [he] at h₁
    exact le_antisymm ((hrow _ hO).trans (max_le (ha v).le (hb v))) ((ha v).symm.le.trans h₁)
  have hc' : iv c.val < 1 :=
    (hrow iv (fun _ h => (memO.mp h).2)).trans_lt (max_lt hi hj)
  refine ⟨c⁻¹*r, (c⁻¹).val*t, ?_, ?_, ?_⟩
  · intro v
    have e := congrArg (fv v) hdet
    rw [map_mul, hc, mul_one, ha] at e
    rw [Units.val_mul, map_mul, vinv, hc, e, inv_one, mul_one]
  · exact hg.trans ((place_right g _ k₀.property).trans (by rw [hk]; exact scalar_tri _ _ _))
  · have hlog : (iv a.val).log < 0 := by
      simpa using (log_lt_log (vunit iv a) one_ne_zero).mpr hi
    have hlc : (iv c.val).log < 0 := by
      simpa using (log_lt_log (vunit iv c) one_ne_zero).mpr hc'
    have heq := congrArg (fun x => (iv x).log) hdet
    change (iv (r.val * c.val)).log = (iv a.val).log at heq
    rw [map_mul, log_mul (vunit _ _) (vunit _ _)] at heq
    rw [Units.val_mul, map_mul, log_mul (vunit _ _) (vunit _ _), vinv, log_inv]
    omega

theorem descent (a : Aˣ) (b : A) (ha : ∀ v, fv v a.val = 1) :
    ∃ (r : Aˣ) (t : A), (∀ v, fv v r.val = 1) ∧ 1 ≤ iv r.val ∧ t ∈ O_A ∧
      place (tri a b 1) = place (tri r t 1) := by
  obtain ⟨y,hf,hi,hp⟩ := reduce_upper a b
  rcases le_or_gt 1 (iv a.val) with h | h
  · exact ⟨a,y,ha,h,memO.mpr ⟨hf,hi.le⟩,hp⟩
  obtain ⟨a',b',ha',he,hn⟩ := step a y ha hf h hi
  obtain ⟨r,t,hr,ht,ht',h'⟩ := descent a' b' ha'
  exact ⟨r,t,hr,ht,ht',hp.trans (he.trans h')⟩
termination_by (-(iv a.val).log).toNat

theorem splitting (g : G) :
    ∃ (a : Aˣ) (b : A), (∀ v, fv v a.val = 1) ∧ 1 ≤ iv a.val ∧ b ∈ O_A ∧
      place g = place (tri a b 1) := by
  obtain ⟨k₀,a,b,c,hk,_,_⟩ := iwasawa g
  obtain ⟨r,t,hf,hp⟩ := normalize_finite (c⁻¹*a) ((c⁻¹).val*b)
  obtain ⟨r',t',hr',hi,ht',he⟩ := descent r t hf
  refine ⟨r',t',hr',hi,ht',?_⟩
  rw [place_right _ _ k₀.property, hk, scalar_tri, hp, he]

theorem un_tri (a : Aˣ) (b : A) : un b * dgl a = tri a b 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [un,dgl]

theorem tri_un (a : Aˣ) (b : A) :
    tri a b 1 * un (a⁻¹).val = un 1 * tri a b 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [un, add_comm]

def UpperSign (τ : K0 →* ℂˣ) : Prop :=
  ∀ (g : K0) (b : A), g.val.val = !![1,b;0,1] → (∀ v, fv v b = 1) → iv b < 1 → τ g = -1

/-- 在非零次胞上，共轭常矩阵的上幺幂元。其上角在有限处是单位，在无穷处落入极大理想。 -/
theorem signed_stabilizer (τ : K0 →* ℂˣ) (hu : UpperSign τ) (x : G)
    (hx : ¬ ∃ k₀ : K0, x * k₀.val⁻¹ ∈ D) :
    ∃ k₀ : K0, τ k₀ = -1 ∧ x * k₀.val * x⁻¹ ∈ D := by
  obtain ⟨a,b,hf,hi,hb,hp⟩ := splitting x
  obtain ⟨d,hd,t,ht,he⟩ := DoubleCoset.eq.mp hp.symm
  have hfa (v : FinP) : fv v (a⁻¹).val = 1 := by rw [vinv, hf, inv_one]
  have hinv : iv (a⁻¹).val ≤ 1 := by rw [vinv]; exact inv_le_one_of_one_le₀ hi
  have ha : (a⁻¹).val ∈ O_A := memO.mpr ⟨fun v => (hfa v).le, hinv⟩
  have hi' : 1 < iv a.val := by
    by_contra! hle
    have h : a.val ∈ O_A := memO.mpr ⟨fun v => (hf v).le, hle⟩
    have hk : tri a b 1 ∈ K0 := by
      rw [← un_tri]
      exact K0.mul_mem (un_K b hb) (dgl_K a h ha)
    apply hx
    refine ⟨⟨tri a b 1 * t,K0.mul_mem hk ht⟩,?_⟩
    change x * (tri a b 1 * t)⁻¹ ∈ D
    rw [he, mul_assoc d (tri a b 1) t, mul_inv_cancel_right]
    exact hd
  let u : K0 := ⟨un (a⁻¹).val, un_K _ ha⟩
  let s : K0 := ⟨t,ht⟩
  have hs : τ u = -1 := hu u _ rfl hfa (by rw [vinv]; exact inv_lt_one_of_one_lt₀ hi')
  refine ⟨s⁻¹ * u * s, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, hs, mul_comm (τ s)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  · change x * (t⁻¹ * un (a⁻¹).val * t) * x⁻¹ ∈ D
    rw [he, show d * tri a b 1 * t * (t⁻¹ * un (a⁻¹).val * t) * (d * tri a b 1 * t)⁻¹ =
      d * (tri a b 1 * un (a⁻¹).val) * (tri a b 1)⁻¹ * d⁻¹ by group,
      tri_un, ← mul_assoc d (un 1), mul_inv_cancel_right]
    exact D.mul_mem (D.mul_mem hd (by simpa only [map_one] using un_D 1)) (D.inv_mem hd)

theorem other (τ : K0 →* ℂˣ) (hu : UpperSign τ) (x : G)
    (hx : ¬ ∃ k₀ : K0, x * k₀.val⁻¹ ∈ D) :
    ∃ k₀ : K0, (τ k₀ : ℂ) ≠ 1 ∧ x * k₀.val * x⁻¹ ∈ D := by
  obtain ⟨k₀,h,h'⟩ := signed_stabilizer τ hu x hx
  exact ⟨k₀, by rw [h]; norm_num, h'⟩

theorem stabilizer (τ : K0 →* ℂˣ) (hu : UpperSign τ) (x : G) :
    (∃ γ ∈ G_F, ∃ z : Aˣ, ∃ k₀ ∈ K0, x = γ * scalarGL z * k₀) ∨
    ∃ h ∈ D, ∃ hk : x⁻¹ * h * x ∈ K0, τ ⟨x⁻¹ * h * x, hk⟩ = -1 := by
  by_cases hx : ∃ k₀ : K0, x * k₀.val⁻¹ ∈ D
  · obtain ⟨k₀,hk⟩ := hx
    obtain ⟨z,m,he⟩ := split_D hk
    exact Or.inl ⟨_, ⟨m,rfl⟩, z,k₀.val,k₀.property, by
      rw [← scalar_comm, ← he, inv_mul_cancel_right]⟩
  · obtain ⟨k₀,hs,hd⟩ := signed_stabilizer τ hu x hx
    have he : x⁻¹ * (x * k₀.val * x⁻¹) * x = k₀.val := by group
    refine Or.inr ⟨_,hd, he.symm ▸ k₀.property, ?_⟩
    exact (congrArg τ (Subtype.ext he)).trans hs

end AU
end
