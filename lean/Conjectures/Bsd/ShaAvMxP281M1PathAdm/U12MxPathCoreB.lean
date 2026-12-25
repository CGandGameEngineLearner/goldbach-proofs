import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U12MxPathCoreA

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX
open Conjectures.Bsd.ShaAvArenaV2

local instance : CoeFun Slack (fun _ => World → ℝ) := ⟨Slack.toFun⟩
local instance : One Slack := ⟨Sl.one⟩
local instance : Mul Slack := ⟨Sl.mul⟩
local instance : Max Slack := ⟨Sl.sup⟩
local instance : Pow Slack ℕ := ⟨Sl.pow⟩
private lemma mul_apply' (c d : Slack) (w : World) : (c * d) w = c w * d w := rfl
private lemma sup_apply' (c d : Slack) (w : World) : (c ⊔ d) w = max (c w) (d w) := rfl
private lemma arch_apply' (r : ℝ) (w : World) : (Sl.arch r) w = max 1 (w.loss r) := rfl
private lemma le_alg (K : Amb) [NumberField K] : K ≤ alg := fun c hc => by
  obtain ⟨Q, hQ0, hQx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨c, hc⟩ : K)
  exact mem_algebraicClosure_iff.mpr ⟨Q, hQ0, by have := congrArg K.val hQx; simpa [Polynomial.aeval_def] using this⟩

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Scalar.lean -/
/-!
# Reversion with scalar differential
-/

section
noncomputable section

open MvPowerSeries Finsupp OAI.NumberTheory.ShaFiniteness

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path

variable {σ : Type} {c : ℂ} {f : σ → MvPowerSeries σ ℂ}

/-- Pointed with invertible scalar differential at zero. -/
structure ScalarJet (c : ℂ) (f : σ → MvPowerSeries σ ℂ) : Prop where
  cc i : constantCoeff (f i) = 0
  ne : c ≠ 0
  lin i j : coeff (single j 1) (f i) = c * coeff (single j 1) (X i)

/-- Inverse series for scalar differential. -/
def scalarInverse (c : ℂ) (f : σ → MvPowerSeries σ ℂ) (i : σ) : MvPowerSeries σ ℂ :=
  subst (fun j => c⁻¹ • X j) (revert (fun j => c⁻¹ • f j) i)

namespace ScalarJet

private lemma unip (h : ScalarJet c f) : Unipotent (fun j => c⁻¹ • f j) where
  cc i := by simp [h.cc]
  lin i j := by rw [map_smul, h.lin, smul_eq_mul, inv_mul_cancel_left₀ h.ne]

variable [Finite σ]

private lemma scale : HasSubst (fun j : σ => c⁻¹ • (X j : MvPowerSeries σ ℂ)) :=
  hasSubst_of_constantCoeff_zero (by simp)

lemma hasSubst (h : ScalarJet c f) : HasSubst f :=
  hasSubst_of_constantCoeff_zero h.cc

lemma inverse_hasSubst (h : ScalarJet c f) : HasSubst (scalarInverse c f) := by
  unfold scalarInverse
  simpa using h.unip.revert.hasSubst.comp (scale (c := c))


lemma inverse_cc (h : ScalarJet c f) (i) :
    constantCoeff (scalarInverse c f i) = 0 :=
  (h.inverse_hasSubst.const_coeff i).eq_zero

lemma subst_inverse (h : ScalarJet c f) (i) :
    subst (scalarInverse c f) (f i) = X i := by
  have t := subst_comp_subst_apply h.unip.revert.hasSubst (scale (c := c)) (c⁻¹ • f i)
  rw [h.unip.subst_revert_left, subst_X scale] at t
  change _ = subst (scalarInverse c f) _ at t
  rw [subst_smul h.inverse_hasSubst] at t
  exact smul_right_injective _ (inv_ne_zero h.ne) t.symm

lemma inverse_subst (h : ScalarJet c f) (i) :
    subst f (scalarInverse c f i) = X i := by
  rw [scalarInverse, subst_comp_subst_apply scale h.hasSubst]
  simp only [subst_smul h.hasSubst, subst_X h.hasSubst]
  exact h.unip.subst_revert_right i

lemma adm_inverse [AdmKit] {K : Amb} [NumberField K] (h : ScalarJet c f)
    (hc : c ∈ K) (hf : ∀ i, Adm K (f i)) (i) :
    Adm K (scalarInverse c f i) :=
  (AdmKit.revert h.unip (fun j => (hf j).smul (K.inv_mem hc)) i).subst scale
    (fun _ => (Adm.X _).smul (K.inv_mem hc))

end ScalarJet
end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Change.lean -/
/-!
# Change of probe
-/

section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path

/-- An admissible reparametrization. -/
structure Change (K : Amb) where
  var : Unit → MvPowerSeries Unit ℂ
  cc (i) : constantCoeff (var i) = 0
  adm (i) : Adm K (var i)
  inv : Unit → MvPowerSeries Unit ℂ
  inv_cc (i) : constantCoeff (inv i) = 0
  inv_adm (i) : Adm K (inv i)
  left (i) : subst var (inv i) = X i
  right (i) : subst inv (var i) = X i

namespace Change

variable {K : Amb} (c : Change K)

def symm : Change K where
  var := c.inv
  cc := c.inv_cc
  adm := c.inv_adm
  inv := c.var
  inv_cc := c.cc
  inv_adm := c.adm
  left := c.right
  right := c.left

@[simp] lemma symm_symm : c.symm.symm = c := rfl

lemma hs : HasSubst c.var :=
  hasSubst_of_constantCoeff_zero c.cc

lemma subst_symm_var (i) : subst c.var (c.symm.var i) = X i :=
  c.left i

lemma symm_subst_var (i) : subst c.symm.var (c.var i) = X i :=
  c.right i

variable (σ : Type)

/-- Probe reparametrization with packet variables present. -/
def extVar : Unit ⊕ σ → MvPowerSeries (Unit ⊕ σ) ℂ :=
  extendInl σ c.var


@[simp] lemma extVar_inl (i) : c.extVar σ (.inl i) = rename Sum.inl (c.var i) := rfl
@[simp] lemma extVar_inr (i) : c.extVar σ (.inr i) = X (.inr i) := rfl

lemma extVar_cc (i) : constantCoeff (c.extVar σ i) = 0 := cc_extendInl c.cc i

variable [Finite σ]

lemma hs_extVar : HasSubst (c.extVar σ) :=
  hasSubst_of_constantCoeff_zero (c.extVar_cc σ)

lemma subst_rename (f : MvPowerSeries Unit ℂ) :
    subst (c.extVar σ) (rename Sum.inl f) = rename Sum.inl (subst c.var f) := by
  rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) (c.hs_extVar σ),
    rename_eq_subst, subst_comp_subst_apply c.hs (.X_comp _)]
  simp only [Function.comp_apply, subst_X (c.hs_extVar σ), extVar_inl, rename_eq_subst]

lemma subst_symm_extVar (i) : subst (c.extVar σ) (c.symm.extVar σ i) = X i := by
  cases i
  · rw [extVar_inl, subst_rename, subst_symm_var, rename_X]
  rw [extVar_inr, subst_X (c.hs_extVar σ), extVar_inr]

lemma subst_subst_extVar (f : MvPowerSeries (Unit ⊕ σ) ℂ) :
    subst (c.extVar σ) (subst (c.symm.extVar σ) f) = f := by
  rw [subst_comp_subst_apply (c.symm.hs_extVar σ) (c.hs_extVar σ),
    funext (c.subst_symm_extVar σ), subst_self, id_eq]


lemma tracks :
    Tracks (· ≤ ·) ((substAlgHom (R := ℂ) (c.hs_extVar σ)).toLinearMap) := by
  refine Tracks.subst _ le_rfl (fun h₁ h₂ => add_le_add h₁ h₂) ?_
  intro i d hd
  have hdiv : X i ∣ c.extVar σ i := by
    cases i with
    | inr j => rw [extVar_inr]
    | inl u =>
      rw [extVar_inl, ← rename_X]
      apply map_dvd
      refine X_dvd_iff.mpr fun e he => ?_
      rw [show e = 0 from Finsupp.ext (fun _ => he), coeff_zero_eq_constantCoeff_apply, c.cc]
  exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mt (X_dvd_iff.mp hdiv d) hd))

variable [AdmKit] [NumberField K]

lemma extVar_adm (i) : Adm K (c.extVar σ i) := by
  cases i
  · exact (c.adm _).rename _
  · exact Adm.X _

lemma exists_change {f : MvPowerSeries Unit ℂ} (h : Adm K f) (hc : constantCoeff f = 0)
    (hl : coeff (Finsupp.single () 1) f ≠ 0) :
    ∃ c : Change K, c.var = fun _ => f := by
  have hs : ScalarJet _ (fun _ => f) := ⟨fun _ => hc, hl, by rintro ⟨⟩ ⟨⟩; simp [coeff_X]⟩
  exact ⟨⟨(fun _ => f), hs.cc, (fun _ => h), _, hs.inverse_cc,
    hs.adm_inverse (h.mem _) (fun _ => h), hs.inverse_subst, hs.subst_inverse⟩, rfl⟩

end Change
end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Kit.lean -/
/-!
# Arcs around grid points
-/

section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

class PathKit : Prop extends AdmKit where
  nsmul_inc {X : AV} (p : X.Params) (l : ℕ) :
    (2^l : ℕ) • p.inc l = p.arc 0
  nsmul_inj {X : AV} (p : X.Params) {σ : Type} [Finite σ] (l : ℕ) {y z : X.Arc σ} :
    y.base = 0 → z.base = 0 → (2^l : ℕ) • y = (2^l : ℕ) • z → y = z
  adm_arc {X : AV} (p : X.Params) {K : Amb} [NumberField K] (hX : X.Defined K)
      (hp : p.Defined K) {x : X} (hx : X.Rat K x) (hr : p.Reg x) :
    (p.arc x).Adm K
  adm_inc {X : AV} (p : X.Params) {K : Amb} [NumberField K] (hX : X.Defined K)
      (hp : p.Defined K) (l : ℕ) :
    (p.inc l).Adm K
  gauss_inc {X : AV} (p : X.Params) {K : Amb} [NumberField K] (hX : X.Defined K)
      (hp : p.Defined K) :
    ∃ C : Slack, ∀ l (w : World) i,
      w.Gauss (fun _ => (C w)⁻¹ ^ (l+1)) ((p.inc l).coord i) (C w)

lemma Adm.uniform {σ ι : Type*} [Finite ι] {f : ι → MvPowerSeries σ ℂ} {K : Amb}
    (hf : ∀ i, Adm K (f i)) :
    ∃ C : Slack, ∀ (w : World) i, w.Gauss (fun _ => (C w)⁻¹) (f i) (C w) := by
  choose c hc using fun i => (hf i).gauss
  obtain ⟨C,hC⟩ := Sl.uniform c
  refine ⟨C, fun w i => ?_⟩
  have hsub : w.disc (fun _ : σ => (C w)⁻¹) ⊆ w.disc (fun _ => (c i w)⁻¹) :=
    fun _ hx j => (hx j).trans_le (inv_anti₀ (Sl.pos (c i) w) (hC i w))
  exact ⟨fun x hx => (hc i w).converges x (hsub hx),
    fun x hx => ((hc i w).bound x (hsub hx)).trans (hC i w)⟩

namespace AV.Params

export PathKit (nsmul_inc nsmul_inj adm_arc adm_inc gauss_inc)

variable [PathKit] {X : AV} (p : X.Params)

@[simp] lemma inc_zero : p.inc 0 = p.arc 0 := by
  simpa using p.nsmul_inc 0

lemma double_inc (l : ℕ) :
    (2 : ℕ) • p.inc (l+1) = p.inc l := by
  refine p.nsmul_inj l (by simp) (by simp) ?_
  rw [← mul_smul, ← pow_succ, p.nsmul_inc, p.nsmul_inc]

variable {K : Amb} [NumberField K]

lemma adm_axis (hX : X.Defined K) (hp : p.Defined K) (i : Fin X.g) :
    (p.axis i).Adm K := by
  apply (p.adm_arc hX hp (fun i => Gal.mem_iff_fixed.mpr fun g hg => by
    have hz : X.toPV.act g 0 = 0 := by have e := (hX hg).act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [← (hX hg).toStable.coord_act, hz]) p.reg_zero).subst
  · apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro j; split <;> simp
  · intro j
    split
    · exact Adm.X _
    · exact Adm.zero

lemma gauss_axis (hX : X.Defined K) (hp : p.Defined K) :
    ∃ C : Slack, ∀ i (w : World) j,
      w.Gauss (fun _ => (C w)⁻¹) ((p.axis i).coord j) (C w) := by
  obtain ⟨C,hC⟩ := Adm.uniform
    (fun a : Fin X.g × X.ι => (p.adm_axis hX hp a.1).coord a.2)
  exact ⟨C, fun i w j => hC w (i,j)⟩

end AV.Params

end Conjectures.Bsd.ShaAvCoarseV1.SAV
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Chain.lean -/
/-!
# Path decomposition

Summing chart axes is a unipotent change of parameters at zero. If an arc
has all velocity components nonzero, the resulting axis reparametrizations
are invertible. To avoid zero velocities, write a general arc as a sum of two
in good position.
-/

section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path

variable {X : AV} (p : X.Params)

private def axes : X.Arc (Fin X.g) :=
  ∑ i, (p.axis i).rename (fun _ => i)

private lemma base_sum {σ ι : Type} (s : Finset ι) (y : ι → X.Arc σ) :
    (∑ i ∈ s, y i).base = ∑ i ∈ s, (y i).base :=
  map_sum (Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf.infBaseAux X _) y s


private lemma axes_base : (axes p).base = 0 := by
  rw [axes, base_sum]; simp

private def move := p.evalInf (axes p)

private def lin {σ : Type} (i : Fin X.g) (j : σ) (y : X.Arc σ) :=
  coeff (Finsupp.single j 1) (p.evalInf y i)

private lemma lin_sum {σ ι : Type} {y : ι → X.Arc σ} (hy : ∀ t, (y t).base = 0)
    (i j) (s : Finset ι) :
    lin p i j (∑ t ∈ s, y t) = ∑ t ∈ s, lin p i j (y t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lin, p.lin_center_zero]
  | @insert t s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    exact p.lin_center_add (hy t) (by rw [base_sum]; simp [hy]) i j


variable [SmoothKit]

private lemma eval_axis (i j : Fin X.g) :
    p.evalInf (p.axis i) j = if j = i then MvPowerSeries.X () else 0 := by
  have h : HasSubst (fun j => if j = i then MvPowerSeries.X (R := ℂ) () else 0) :=
    hasSubst_of_constantCoeff_zero (by intro; split <;> simp)
  rw [AV.Params.axis, p.evalInf_subst _ h, p.evalInf_arc_zero, subst_X h]

private lemma unip : Unipotent (move p) where
  cc := p.cc_center (axes_base p)
  lin i j := by
    change lin p i j (axes p) = _
    rw [axes, lin_sum p (by simp), Finset.sum_eq_single i]
    · rw [lin, p.evalInf_rename, eval_axis, if_pos rfl, rename_X]
    · intro t _ h
      rw [lin, p.evalInf_rename, eval_axis, if_neg (Ne.symm h), map_zero, map_zero]
    · simp

variable [PathKit] {K : Amb} [NumberField K] (hX : X.Defined K) (hp : p.Defined K)
variable {y : X.Arc Unit}

include hX hp

private lemma round (hy : y.base = 0) (ha : y.Adm K) (hne : ∀ i, lin p i () y ≠ 0) :
    ∃ c : Fin X.g → Change K, ∑ i, (p.axis i).subst (c i).var = y := by
  let a i := subst (p.evalInf y) (revert (move p) i)
  have ht := p.hs_center hy
  have hs : HasSubst a := by simpa [a] using (unip p).revert.hasSubst.comp ht
  have hl (i) : coeff (Finsupp.single () 1) (a i) ≠ 0 := by
    unfold a
    rw [coeff_single_subst (p.cc_center hy)]
    simpa [lin, (unip p).revert.lin, coeff_X, Finsupp.single_left_inj] using hne i
  have hm (i) : Adm K (move p i) :=
    p.adm_evalInf hp (PV.Inf.adm_sum hX (fun j _ => (p.adm_axis hX hp j).rename _)) i
  have hb (i) : Adm K (a i) :=
    (AdmKit.revert (unip p) hm i).subst ht (p.adm_evalInf hp ha)
  choose c hc using fun i =>
    Change.exists_change (hb i) (hs.const_coeff i).eq_zero (hl i)
  refine ⟨c, ?_⟩
  trans (axes p).subst a
  · rw [axes, PV.Inf.sum_subst]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, PV.Inf.subst_rename _ _ hs]
    rfl
  refine p.ext_center (axes_base p) hy fun i => ?_
  rw [p.evalInf_subst _ hs]
  change subst _ (move p i) = _
  rw [← subst_comp_subst_apply (unip p).revert.hasSubst ht,
    (unip p).subst_revert_left, subst_X ht]

private lemma rounds (hy : y.base = 0) (ha : y.Adm K) :
    ∃ c : Bool × Fin X.g → Change K, ∑ i, (p.axis i.2).subst (c i).var = y := by
  have h (i) : ∃ c : ℂ, c ∈ K ∧ c ≠ 0 ∧ c ≠ lin p i () y := by
    by_cases t : 1 = lin p i () y
    · exact ⟨2, ofNat_mem K _, by norm_num, by rw [← t]; norm_num⟩
    · exact ⟨1, K.one_mem, one_ne_zero, t⟩
  choose c hc hn ht using h
  let a i := c i • MvPowerSeries.X (R := ℂ) ()
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero (by simp [a])
  let z := (p.arc 0).subst a
  have hz : z.base = 0 := by simp [z]
  have hz' : (y-z).base = 0 := by simp [hy, hz]
  have hzA : z.Adm K := (p.adm_arc hX hp (fun i => Gal.mem_iff_fixed.mpr fun g hg => by
    have hz : X.toPV.act g 0 = 0 := by have e := (hX hg).act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [← (hX hg).toStable.coord_act, hz]) p.reg_zero).subst hs
    (fun i => (Adm.X _).smul (hc i))
  have hl (i) : lin p i () z = c i := by
    rw [lin, p.evalInf_subst _ hs, p.evalInf_arc_zero, subst_X hs]
    simp only [a, map_smul, coeff_X, if_pos, smul_eq_mul, mul_one]
  have hl' (i) : lin p i () (y-z) ≠ 0 := by
    intro hi
    apply ht i
    have he : lin p i () (y-z+z) = lin p i () (y-z) + lin p i () z :=
      p.lin_center_add hz' hz i ()
    rwa [sub_add_cancel, hi, zero_add, hl, eq_comm] at he
  obtain ⟨f,hf⟩ := round p hX hp hz hzA (fun i => by rw [hl]; exact hn i)
  obtain ⟨g,hg⟩ := round p hX hp hz' (ha.sub hzA hX) hl'
  refine ⟨fun i => cond i.1 (g i.2) (f i.2), ?_⟩
  simp [Fintype.sum_prod_type, hf, hg]

lemma exists_chain (hy : y.base = 0) (ha : y.Adm K) :
    ∃ b : ℕ → { z : X.Arc Unit // z.base = 0 ∧ z.Adm K },
      (b 0).1 = 0 ∧ (b (2 * X.g)).1 = y ∧
      ∀ i < 2 * X.g, ∃ j, ∃ c : Change K,
        (b (i+1)).1 = (b i).1 + (p.axis j).subst c.var := by
  obtain ⟨c,hc⟩ := rounds p hX hp hy ha
  let e : Fin (2 * X.g) ≃ Bool × Fin X.g := (Fintype.equivFinOfCardEq (by simp)).symm
  let f (i : Bool × Fin X.g) := (p.axis i.2).subst (c i).var
  let a i := if h : i < 2 * X.g then f (e ⟨i,h⟩) else 0
  have hbase (i) : (a i).base = 0 := by unfold a; split <;> simp [f]
  have had (i) : (a i).Adm K := by
    unfold a
    split
    · exact (p.adm_axis hX hp _).subst (c _).hs (c _).adm
    · exact PV.Inf.adm_zero hX
  refine ⟨fun n => ⟨∑ i ∈ Finset.range n, a i, by rw [base_sum]; simp [hbase],
    PV.Inf.adm_sum hX (fun i _ => had i)⟩, by simp, ?_, fun i hi => ?_⟩
  · dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [a] using (e.sum_comp f).trans hc
  · refine ⟨(e ⟨i,hi⟩).2, c (e ⟨i,hi⟩), ?_⟩
    simp [Finset.sum_range_succ, a, hi, f]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/AdmProof.lean -/
/-!
# Admissibility is preserved by algebra operations
-/

section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path

variable {σ τ : Type} {K : Amb} {f g : MvPowerSeries σ ℂ}

private lemma gauss_combine {f : MvPowerSeries σ ℂ} (A B : Slack)
    (h : ∀ w : World, w.Gauss (fun _ => (A w)⁻¹) f (B w)) :
    ∃ D : Slack, ∀ w : World, w.Gauss (fun _ => (D w)⁻¹) f (D w) :=
  ⟨A ⊔ B, fun w => ((h w).restrict (fun _ => inv_anti₀ (Sl.pos A w)
    (le_max_left _ _))).mono (le_max_right _ _)⟩

private lemma gauss_smaller [Finite σ] {w : World} {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : w.Gauss (fun _ => a⁻¹) f a) (hc : constantCoeff f = 0) :
    w.Gauss (fun _ => (a^2 * b)⁻¹) f b⁻¹ := by
  have ht := h.shrink hc (a := (a*b)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ha hb))
  rwa [show (a*b)⁻¹ * a = b⁻¹ by field_simp, show (a*b)⁻¹ * a⁻¹ = (a^2 * b)⁻¹ by field_simp] at ht

private lemma adm_C [NumberField K] {c : ℂ} (hc : c ∈ K) :
    Adm K (C c : MvPowerSeries σ ℂ) where
  mem d := by classical rw [coeff_C]; split <;> simp [hc]
  gauss := by
    obtain ⟨A,hA⟩ := Sl.exists_majorant_v (le_alg K hc)
    exact ⟨A, fun w => (w.gauss_C _ _).mono (hA w)⟩

private lemma adm_X (i : σ) : Adm K (X i) where
  mem d := by classical rw [coeff_X]; split <;> simp
  gauss := ⟨1, fun w => by simpa [show (1 : Slack) w = 1 from rfl] using w.gauss_X (fun _ => 1) i⟩

private lemma uniform₂ (hf : Adm K f) (hg : Adm K g) :
    ∃ A : Slack, ∀ w : World, w.Gauss (fun _ => (A w)⁻¹) f (A w) ∧
      w.Gauss (fun _ => (A w)⁻¹) g (A w) := by
  obtain ⟨A,hA⟩ := Adm.uniform (K := K) (f := (cond · f g))
    (by rintro (_ | _); exact hg; exact hf)
  exact ⟨A, fun w => ⟨hA w true, hA w false⟩⟩

private lemma adm_add (hf : Adm K f) (hg : Adm K g) : Adm K (f+g) where
  mem d := by rw [map_add]; exact K.add_mem (hf.mem d) (hg.mem d)
  gauss := by
    obtain ⟨A,h⟩ := uniform₂ hf hg
    refine gauss_combine A (Sl.arch 2 * A) fun w => ((h w).1.add (h w).2).mono ?_
    rw [max_self, mul_apply']
    exact mul_le_mul_of_nonneg_right (Sl.loss_le_arch _ _) (Sl.nonneg A w)

variable [Finite σ]

private lemma adm_mul (hf : Adm K f) (hg : Adm K g) : Adm K (f*g) where
  mem d := by
    classical
    rw [coeff_mul]
    exact K.sum_mem (fun _ _ => K.mul_mem (hf.mem _) (hg.mem _))
  gauss := by
    obtain ⟨A,h⟩ := uniform₂ hf hg
    exact gauss_combine A (A * A) fun w => (h w).1.mul (h w).2

private lemma adm_subst (hf : Adm K f) [Finite τ] {a : σ → MvPowerSeries τ ℂ}
    (hs : HasSubst a) (ha : ∀ i, Adm K (a i)) :
    Adm K (subst a f) where
  mem := PV.Inf.coeff_subst_mem hs (fun i => (ha i).mem) hf.mem
  gauss := by
    have hc (i) : constantCoeff (a i) = 0 := (hs.const_coeff i).eq_zero
    obtain ⟨A,hA⟩ := Adm.uniform ha
    obtain ⟨B,hB⟩ := hf.gauss
    exact gauss_combine (A^2 * B) B fun w => (hB w).subst
      (fun i => gauss_smaller (Sl.one_le A w) (Sl.one_le B w) (hA w i) (hc i))
      (fun _ => inv_pos.mpr (Sl.pos B w)) hc

private lemma adm_inverse [NumberField K] (hf : Adm K f) : Adm K (Ring.inverse f) := by
  by_cases hu : IsUnit f
  swap
  · simpa [Ring.inverse_non_unit _ hu] using adm_C (σ := σ) K.zero_mem
  refine ⟨PV.Inf.coeff_mem_iff_fixed.mpr ?_, ?_⟩
  · intro g hg
    rw [PV.Inf.map_series_inverse, PV.Inf.coeff_mem_iff_fixed.mp hf.mem g hg]
  have hinv : f⁻¹ = Ring.inverse f := hu.mul_left_cancel (by
    rw [Ring.mul_inverse_cancel _ hu, MvPowerSeries.mul_inv_cancel _ ((Aug.isUnit_iff f).mp hu)])
  rw [← hinv]
  have h : Adm K (f - C (constantCoeff f)) := by
    simpa [sub_eq_add_neg] using adm_add hf (adm_C (K.neg_mem hf.cc))
  obtain ⟨A,hA⟩ := h.gauss
  obtain ⟨B,hB⟩ := Sl.exists_majorant_v (le_alg K (K.inv_mem hf.cc))
  let D := Sl.arch 2 * B
  refine gauss_combine (A^2 * D) D fun w => ?_
  have hs := gauss_smaller (Sl.one_le A w) (Sl.one_le D w) (hA w) (by simp)
  rw [← inv_inv (D w)]
  refine hs.inv_loss (inv_pos.mpr (Sl.pos D w)) ?_
  have hv : 0 < w.v (constantCoeff f) := w.v.pos ((Aug.isUnit_iff _).mp hu)
  have hb := hB w
  rw [map_inv₀] at hb
  rw [← div_eq_mul_inv, div_le_iff₀ (Sl.pos D w), mul_comm, ← div_le_iff₀ hv, div_eq_mul_inv]
  exact mul_le_mul (Sl.loss_le_arch _ _) hb (by positivity) (Sl.nonneg (Sl.arch 2) w)

/-- Cost of iterated substitution: a fixed radius loss per step. -/
lemma gauss_sequence {ι : Type} [Finite ι]
    {f : ℕ → ι → MvPowerSeries σ ℂ}
    {a : σ → MvPowerSeries σ ℂ}
    (ha : ∀ i, Adm K (a i)) (hc : ∀ i, constantCoeff (a i) = 0)
    (hf : ∀ i, Adm K (f 0 i))
    (hs : ∀ n i, f (n+1) i = subst a (f n i)) :
    ∃ D : Slack, ∀ n (w : World) i, w.Gauss (fun _ => (D w)⁻¹^(n+1)) (f n i) (D w) := by
  obtain ⟨A,hA⟩ := Adm.uniform ha
  obtain ⟨B,hB⟩ := Adm.uniform hf
  let D := A^2 ⊔ B
  refine ⟨D, fun n w i => ?_⟩
  induction n with
  | zero =>
    have h : B w ≤ D w := le_max_right ..
    simpa using (((hB w i).mono h).restrict (fun _ => inv_anti₀ (Sl.pos B w) h))
  | succ n ih =>
    rw [hs]
    refine ih.subst (fun j => ?_)
      (fun _ => pow_pos (inv_pos.mpr (Sl.pos D w)) _) hc
    rw [inv_pow, inv_pow]
    refine (gauss_smaller (Sl.one_le A w) (one_le_pow₀ (Sl.one_le D w)) (hA w j) (hc j)).restrict
      (fun _ => inv_anti₀ (mul_pos (pow_pos (Sl.pos A w) _) (pow_pos (Sl.pos D w) _)) ?_)
    rw [pow_succ' (D w) (n+1)]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (Sl.nonneg D w) _)

private lemma adm_revert {f : σ → MvPowerSeries σ ℂ}
    (hu : Unipotent f) (hf : ∀ i, Adm K (f i)) (i) : Adm K (revert f i) where
  mem := PV.Inf.coeff_mem_iff_fixed.mpr fun g hg => by
    rw [hu.map_revert, funext (fun j => PV.Inf.coeff_mem_iff_fixed.mp (hf j).mem g hg)]
  gauss := by
    obtain ⟨A,hA⟩ := Adm.uniform hf
    let D := Sl.arch 8 * A ^ 3
    refine gauss_combine D (Sl.arch 2) fun w => ?_
    have hsmall : (D w)⁻¹ ≤ ((A w)⁻¹)^2 / (w.loss 8 * A w) := by
      have : 0 < w.loss 8 := by cases w <;> simp [World.loss]
      have ha := Sl.pos A w
      have h8 := Sl.pos (Sl.arch 8) w
      rw [show D w = Sl.arch 8 w * A w ^ 3 by rfl]
      field_simp
      exact Sl.loss_le_arch ..
    have hg := W.gauss_revert w hu (inv_pos.mpr (Sl.pos A w))
      ((inv_le_one_of_one_le₀ (Sl.one_le A w)).trans (Sl.one_le A w))
      (hA w) (inv_pos.mpr (Sl.pos D w)) hsmall i
    exact hg.mono (by
      simpa using mul_le_mul (Sl.loss_le_arch w 2)
        (inv_le_one_of_one_le₀ (Sl.one_le D w))
        (inv_pos.mpr (Sl.pos D w)).le (Sl.nonneg (Sl.arch 2) w))

theorem admKit : AdmKit where
  C := adm_C
  X := adm_X
  add := adm_add
  mul := adm_mul
  inverse := adm_inverse
  subst hf := adm_subst hf
  revert := adm_revert

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Proof.lean -/
/-!
# Construction of divided increments

The local inverse to doubling in parameters has admissible series.
Iteration then controls all grid levels.
-/

section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path

variable {X : AV} (p : X.Params) {σ : Type} {y z : X.Arc σ}

private def double (p : X.Params) := p.evalInf ((2 : ℕ) • p.arc 0)

private def half (p : X.Params) := scalarInverse 2 (double p)

variable [SmoothKit]

private lemma jet : ScalarJet 2 (double p) where
  cc := p.cc_center (by simp)
  ne := by norm_num
  lin i j := by
    rw [double, two_smul, p.lin_center_add (by simp) (by simp), p.evalInf_arc_zero, two_mul]

private lemma half_hs : HasSubst (half p) :=
  (jet p).inverse_hasSubst

private lemma half_divides :
    ((2 : ℕ) • p.arc 0).subst (half p) = p.arc 0 := by
  refine p.ext_center (by simp) (by simp) fun i => ?_
  rw [p.evalInf_subst _ (half_hs p), p.evalInf_arc_zero]
  exact (jet p).subst_inverse i

private lemma half_double (hy : y.base = 0) (i) :
    subst (p.evalInf ((2 : ℕ) • y)) (half p i) = p.evalInf y i := by
  have h : p.evalInf ((2 : ℕ) • y) =
      fun j => subst (p.evalInf y) (double p j) := by
    funext j
    rw [double, ← p.evalInf_subst _ (p.hs_center hy), PV.Inf.nsmul_subst, p.arc_center hy]
  rw [h, ← subst_comp_subst_apply (jet p).hasSubst (p.hs_center hy), half,
    (jet p).inverse_subst, subst_X (p.hs_center hy)]

include p in
private lemma double_inj (hy : y.base = 0) (hz : z.base = 0)
    (h : (2 : ℕ) • y = (2 : ℕ) • z) : y = z :=
  p.ext_center hy hz fun _ => by rw [← half_double p hy, ← half_double p hz, h]

include p in
private lemma inject (l : ℕ) (hy : y.base = 0) (hz : z.base = 0)
    (h : (2^l : ℕ) • y = (2^l : ℕ) • z) : y = z := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    apply ih
    apply double_inj p (by simp [hy]) (by simp [hz])
    simpa [pow_succ', mul_smul] using h

private lemma divides_step (l : ℕ) (h : (2^l : ℕ) • p.inc l = p.arc 0) :
    (2^(l+1) : ℕ) • (p.inc l).subst (half p) = p.arc 0 := by
  rw [← PV.Inf.nsmul_subst, pow_succ', mul_smul, h, half_divides]

private lemma divides (l : ℕ) : (2^l : ℕ) • p.inc l = p.arc 0 := by
  induction l with
  | zero => exact p.nsmul_inc_of_exists _ ⟨p.arc 0, by simp, by simp⟩
  | succ l ih => exact p.nsmul_inc_of_exists _ ⟨_, by simp, divides_step p l ih⟩

private lemma inc_zero : p.inc 0 = p.arc 0 := by simpa using divides p 0

private lemma inc_step (l : ℕ) : p.inc (l+1) = (p.inc l).subst (half p) :=
  inject p (l+1) (by simp) (by simp)
    ((divides p (l+1)).trans (divides_step p l (divides p l)).symm)

local instance : AdmKit := admKit

variable {K : Amb} [NumberField K]

private abbrev ArcGaussH : Prop := ∀ {X : AV} [X.Algebraic] {p : X.Params}, p.Defined alg →
  ∀ {x : X}, X.Rat alg x → p.Reg x →
    ∃ C : Slack, ∀ (w : World) j, w.Gauss (fun _ => (C.toFun w)⁻¹) ((p.arc x).coord j) (C.toFun w)
private lemma arc_adm (hArcGauss : ArcGaussH) (p : X.Params) (hX : X.Defined K) (hp : p.Defined K)
    {x : X} (hx : X.Rat K x) (hr : p.Reg x) : (p.arc x).Adm K := by
  haveI : X.Algebraic := ⟨⟨K, inferInstance, hX⟩⟩
  obtain ⟨C,hC⟩ := hArcGauss (hp.mono (le_alg K)) (fun i => le_alg K (hx i)) hr
  exact ⟨fun i => ⟨hp.rat_arc hX hx hr i, C, fun w => hC w i⟩⟩

private lemma half_adm (hArcGauss : ArcGaussH) (p : X.Params) (hX : X.Defined K) (hp : p.Defined K) (i) :
    Adm K (half p i) :=
  (jet p).adm_inverse (ofNat_mem K 2) (p.adm_evalInf hp
    ((arc_adm hArcGauss p hX hp (fun i => Gal.mem_iff_fixed.mpr fun g hg => by
    have hz : X.toPV.act g 0 = 0 := by have e := (hX hg).act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [← (hX hg).toStable.coord_act, hz]) p.reg_zero).nsmul 2 hX)) i

private lemma inc_adm (hArcGauss : ArcGaussH) (p : X.Params) (hX : X.Defined K) (hp : p.Defined K) (l : ℕ) :
    (p.inc l).Adm K := by
  induction l with
  | zero =>
    rw [inc_zero]
    exact arc_adm hArcGauss p hX hp (fun i => Gal.mem_iff_fixed.mpr fun g hg => by
    have hz : X.toPV.act g 0 = 0 := by have e := (hX hg).act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
    rw [← (hX hg).toStable.coord_act, hz]) p.reg_zero
  | succ l ih =>
    rw [inc_step]
    exact ih.subst (half_hs p) (half_adm hArcGauss p hX hp)

theorem pathKit (hArcGauss : ArcGaussH) : PathKit where
  toAdmKit := admKit
  nsmul_inc p l := divides p l
  nsmul_inj p _ _ l _ _ := inject p l
  adm_arc p _ _ hX := arc_adm hArcGauss p hX
  adm_inc p _ _ hX := inc_adm hArcGauss p hX
  gauss_inc p _ _ hX hp :=
    gauss_sequence (half_adm hArcGauss p hX hp) (jet p).inverse_cc (inc_adm hArcGauss p hX hp 0).coord
      (fun n i => by rw [inc_step, PV.Inf.subst_coord _ (half_hs p)])

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path
end
end
