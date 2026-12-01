import New.Derivatives.Sharpness.BoundAttained
import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Sharpness.ExitFractionAverage
import New.Derivatives.Divisibility.CMCartier

/-!
# Multi-Cycle Constructor of `SmallPrimeChartData` at the Actual Chart

**Team Lower Witness (`h_lw`, `ERH.LowerWitness S`).**
**Next consumer:** `New.Derivatives.Sharpness.H1FromCharts`
(`HasPowerOneCharts.ofActualSmallPrime`, `allDataH1LocalFormalModuleBound_of_actualSmallPrimeCharts`)
→ `New.Reduction.EndpointInputs` (`ERH.main_of_thetaModel_of_envelopeCharts`) → `ERH.main` (`Main.lean`).

Constructs `New.AllPrimeSharpness.SmallPrimeChartData` directly on the actual multi-cycle
Frobenius-orbit decomposition of `ERH.cmFieldWord D.E p` for EVERY totally real number field `kBase`,
EVERY `P : New.Parameters kBase`, EVERY `D : New.Data P`, EVERY `TM : ERH.ThetaModel P D.towerExp`,
and EVERY small odd unramified prime `3 ≤ p ≤ D.k` (`p.Coprime (P.q₁ D.towerExp)`, `p ≠ P.d`):

1. **§1. Canonical cycle decomposition (`New.PermCycleDecomp`):** decomposes any finite permutation
   `σ : Equiv.Perm α` into disjoint `ZMod (c b + 1)` cycles whose lengths sum to `Fintype.card α`.
2. **§2. Multi-cycle Frobenius word & radius recurrence (`ERH.NativeCMWord.nextMarkEquiv`,
   `ERH.NativeCMWord.radius_recurrence`, `ERH.NativeCMWord.cycleDecomp`):** for ANY unramified CM
   Frobenius word `W`, `W.predMark` and `W.nextMark` form a permutation of `W.Mark` satisfying the
   exact cyclic-carry radius recurrence
   `((p ^ W.predExp (W.nextMark m) : ℕ) : ℝ) * W.radius p m = W.radius p (W.nextMark m) + 1`,
   and its orbits partition `W.Mark` into `ZMod (c b + 1)` cycles of total length `Fintype.card W.Mark`.
3. **§3. Unconditional exact exit-sum equality (`New.Data.sum_frobExitSet_clipped_eq_exitSum_exitFraction`):**
   proves unconditionally for every totally real `kBase`, `D : Data P`, and unramified reading
   `ι : PrimePadicIso` (`p.Coprime (P.q₁ D.towerExp)`, `p ≠ P.d`) that
   `∑ τ, ∑' n, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ (D.weight τ / p ^ n - D.weight (P.partner D.towerExp p n τ))⁺) n = D.exitSum P.exitFraction (ι.placeBelow (galoisClosureC P.F))`,
   discharging `SmallPrimeChartData.hS_le` with equality.
4. **§4. Unconditional canonical scales and unit series (`actualVarpi`, `actualKappa`,
   `actualUnitSeries`):** constructs `ϖ_c τ` with `‖ϖ_c τ‖ = p ^ (-ρ_c τ)`, `κ_c` with
   `‖κ_c‖ = p ^ (1 - 1 / (p - 1))`, and the 1-copy realized constant-term-1 series `F₀` from
   `‖ιₚ (TM.K.val (constantCoeff TM.U))‖ = 1`.
5. **§5. Multi-cycle constructor (`ActualSmallPrimeChart`, `ActualSmallPrimeChart.toSmallPrimeChartData`):**
   packages ONLY the two genuine local formal-group chart relations on the canonical Frobenius orbits
   (Block 1 coupling normal form on `TM.U * g₁(TM.X)` and Block 2 per-orbit perturbed Frobenius
   formal-inverse chart on `TM.U * (g₂ idx)(TM.X)`), constructing `SmallPrimeChartData` with EVERY
   arithmetic, Frobenius, multi-cycle `CyclicBlockFamily` (`Bf.loss = D.f ≤ 2 * D.f`), exit-sum
   (`hS_le`), unit-series (`F₀`), and power-one-realization (`IsPowerOneRealized TM l`) obligation
   proved unconditionally.
-/

noncomputable section

open Finset MvPowerSeries NumberField New ERH

namespace New

/-! ## §1. Canonical cycle decomposition of a finite permutation -/

section PermCycles

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Two elements lie in the same forward orbit of a permutation `σ`. -/
def samePermOrbit (σ : Equiv.Perm α) (x y : α) : Prop :=
  ∃ n : ℕ, σ^[n] x = y

omit [Fintype α] [DecidableEq α] in
lemma perm_iterate_orderOf (σ : Equiv.Perm α) (x : α) :
    σ^[orderOf σ] x = x := by
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

omit [Fintype α] [DecidableEq α] in
lemma perm_iterate_mul_orderOf (σ : Equiv.Perm α) (k : ℕ) (x : α) :
    σ^[k * orderOf σ] x = x := by
  rw [Equiv.Perm.iterate_eq_pow, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  rfl

omit [DecidableEq α] in
lemma samePermOrbit_equivalence (σ : Equiv.Perm α) : Equivalence (samePermOrbit σ) where
  refl x := ⟨0, rfl⟩
  symm {x y} := by
    rintro ⟨n, rfl⟩
    refine ⟨n * (orderOf σ - 1), ?_⟩
    rw [← Function.iterate_add_apply]
    have hord : 1 ≤ orderOf σ := orderOf_pos σ
    have hmul : n * (orderOf σ - 1) + n = n * orderOf σ := by
      calc n * (orderOf σ - 1) + n = n * (orderOf σ - 1 + 1) := by ring
        _ = n * orderOf σ := by rw [Nat.sub_add_cancel hord]
    rw [hmul, perm_iterate_mul_orderOf]
  trans {x y z} := by
    rintro ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    exact ⟨n₂ + n₁, Function.iterate_add_apply σ n₂ n₁ x⟩

/-- The orbit setoid of a finite permutation `σ`. -/
def permOrbitSetoid (σ : Equiv.Perm α) : Setoid α where
  r := samePermOrbit σ
  iseqv := samePermOrbit_equivalence σ

/-- The minimal positive return period of `x` under a finite permutation `σ`. -/
def permPeriod (σ : Equiv.Perm α) (x : α) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, 0 < k ∧ σ^[k] x = x from
    ⟨orderOf σ, orderOf_pos σ, perm_iterate_orderOf σ x⟩)

lemma permPeriod_pos (σ : Equiv.Perm α) (x : α) : 0 < permPeriod σ x := by
  classical
  exact (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ σ^[k] x = x from
    ⟨orderOf σ, orderOf_pos σ, perm_iterate_orderOf σ x⟩)).1

lemma iterate_permPeriod (σ : Equiv.Perm α) (x : α) : σ^[permPeriod σ x] x = x := by
  classical
  exact (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ σ^[k] x = x from
    ⟨orderOf σ, orderOf_pos σ, perm_iterate_orderOf σ x⟩)).2

lemma iterate_ne_of_lt_permPeriod (σ : Equiv.Perm α) (x : α) {m : ℕ}
    (hm0 : 0 < m) (hmlt : m < permPeriod σ x) : σ^[m] x ≠ x := by
  classical
  exact fun h ↦ Nat.find_min (show ∃ k : ℕ, 0 < k ∧ σ^[k] x = x from
    ⟨orderOf σ, orderOf_pos σ, perm_iterate_orderOf σ x⟩) hmlt ⟨hm0, h⟩

lemma iterate_mod_permPeriod (σ : Equiv.Perm α) (x : α) (n : ℕ) :
    σ^[n % permPeriod σ x] x = σ^[n] x := by
  have hmul (q : ℕ) : σ^[permPeriod σ x * q] x = x := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, iterate_permPeriod, ih]
  conv_rhs => rw [← Nat.div_add_mod n (permPeriod σ x)]
  rw [add_comm, Function.iterate_add_apply, hmul]

/-- Canonical cycle decomposition of a finite permutation `σ : Equiv.Perm α` into `n` disjoint
cycles `ZMod (c b + 1)` (`b : Fin n`) with `∑ b, (c b + 1) = Fintype.card α`. -/
structure PermCycleDecomp (σ : Equiv.Perm α) where
  n : ℕ
  cls : α → Fin n
  c : Fin n → ℕ
  equiv : ∀ b : Fin n, ZMod (c b + 1) ≃ {x : α // cls x = b}
  equiv_add_one : ∀ (b : Fin n) (i : ZMod (c b + 1)), (equiv b (i + 1)).1 = σ (equiv b i).1
  equiv_sub_one : ∀ (b : Fin n) (i : ZMod (c b + 1)), (equiv b (i - 1)).1 = σ.symm (equiv b i).1
  sum_len : ∑ b : Fin n, (c b + 1) = Fintype.card α

/-- Construct the canonical cycle decomposition of any finite permutation `σ : Equiv.Perm α`. -/
def permCycleDecomp (σ : Equiv.Perm α) : PermCycleDecomp σ := by
  classical
  let Q := Quotient (permOrbitSetoid σ)
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let cls : α → Fin (Fintype.card Q) := fun x ↦ eQ (Quotient.mk (permOrbitSetoid σ) x)
  have hrep : ∀ b : Fin (Fintype.card Q), ∃ x : α, cls x = b := fun b ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (eQ.symm b)
    exact ⟨x, by simp [cls, hx]⟩
  choose rep hrep_cls using hrep
  have hcls_iff (b : Fin (Fintype.card Q)) (y : α) :
      cls y = b ↔ samePermOrbit σ (rep b) y := by
    have h1 : cls y = cls (rep b) ↔ samePermOrbit σ y (rep b) := by
      dsimp only [cls]
      rw [eQ.apply_eq_iff_eq, Quotient.eq]
      rfl
    rw [hrep_cls b] at h1
    exact h1.trans ⟨(samePermOrbit_equivalence σ).symm, (samePermOrbit_equivalence σ).symm⟩
  let c : Fin (Fintype.card Q) → ℕ := fun b ↦ permPeriod σ (rep b) - 1
  have hc_add (b : Fin (Fintype.card Q)) : c b + 1 = permPeriod σ (rep b) :=
    Nat.sub_add_cancel (permPeriod_pos σ (rep b))
  let toOrb (b : Fin (Fintype.card Q)) (i : ZMod (c b + 1)) : {x : α // cls x = b} :=
    ⟨σ^[i.val] (rep b), (hcls_iff b _).2 ⟨i.val, rfl⟩⟩
  have htoOrb_bij (b : Fin (Fintype.card Q)) : Function.Bijective (toOrb b) := by
    constructor
    · intro i j hij
      have hval : σ^[i.val] (rep b) = σ^[j.val] (rep b) := congrArg Subtype.val hij
      have hi : i.val < permPeriod σ (rep b) := hc_add b ▸ i.val_lt
      have hj : j.val < permPeriod σ (rep b) := hc_add b ▸ j.val_lt
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exfalso
        have hsub : σ^[j.val - i.val] (rep b) = rep b := by
          apply Function.Injective.iterate σ.injective i.val
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, hval]
        exact iterate_ne_of_lt_permPeriod σ (rep b) (by omega) (by omega) hsub
      · exact ZMod.val_injective _ heq
      · exfalso
        have hsub : σ^[i.val - j.val] (rep b) = rep b := by
          apply Function.Injective.iterate σ.injective j.val
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, hval]
        exact iterate_ne_of_lt_permPeriod σ (rep b) (by omega) (by omega) hsub
    · rintro ⟨y, hy⟩
      obtain ⟨m, rfl⟩ := (hcls_iff b y).1 hy
      refine ⟨(m : ZMod (c b + 1)), Subtype.ext ?_⟩
      change σ^[(m : ZMod (c b + 1)).val] (rep b) = σ^[m] (rep b)
      rw [ZMod.val_natCast, hc_add b, iterate_mod_permPeriod]
  let equiv (b : Fin (Fintype.card Q)) : ZMod (c b + 1) ≃ {x : α // cls x = b} :=
    Equiv.ofBijective (toOrb b) (htoOrb_bij b)
  have hequiv_add (b : Fin (Fintype.card Q)) (i : ZMod (c b + 1)) :
      (equiv b (i + 1)).1 = σ (equiv b i).1 := by
    change σ^[(i + 1).val] (rep b) = σ (σ^[i.val] (rep b))
    have hval : (i + 1).val = (i.val + 1) % (c b + 1) := by
      have h1 : ((i.val + 1 : ℕ) : ZMod (c b + 1)) = i + 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← h1, ZMod.val_natCast]
    have hmod : (i.val + 1) % (c b + 1) = (i.val + 1) % permPeriod σ (rep b) :=
      congrArg ((i.val + 1) % ·) (hc_add b)
    rw [hval, hmod, iterate_mod_permPeriod, Function.iterate_succ_apply']
  have hequiv_sub (b : Fin (Fintype.card Q)) (i : ZMod (c b + 1)) :
      (equiv b (i - 1)).1 = σ.symm (equiv b i).1 := by
    apply σ.injective
    rw [Equiv.apply_symm_apply, ← hequiv_add b (i - 1), sub_add_cancel]
  have hsum : ∑ b : Fin (Fintype.card Q), (c b + 1) = Fintype.card α := by
    have hcard (b : Fin (Fintype.card Q)) : c b + 1 = Fintype.card {x : α // cls x = b} := by
      rw [← ZMod.card (c b + 1)]
      exact Fintype.card_congr (equiv b)
    simp_rw [hcard]
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv cls)
  exact ⟨Fintype.card Q, cls, c, equiv, hequiv_add, hequiv_sub, hsum⟩

end PermCycles

end New

/-! ## §2. Multi-cycle Frobenius orbit decomposition & radius recurrence on `ERH.NativeCMWord` -/

namespace ERH.NativeCMWord

section NextMarkAndRecurrence

variable {R : Type} [Fintype R] [DecidableEq R] (W : NativeCMWord R)

omit [DecidableEq R] in
private theorem exists_mark_fwd (j : W.Mark) : ∃ k : ℕ, W.mark (W.g^[k] (W.g j.1)) := by
  refine ⟨orderOf W.g - 1, ?_⟩
  rw [← Function.iterate_succ_apply W.g (orderOf W.g - 1) j.1, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (orderOf_pos W.g), Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  exact j.2

/-- The next marked embedding reached from `j : W.Mark` by walking forward along `W.g`. -/
def nextMark (j : W.Mark) : W.Mark := by
  classical
  let h := W.exists_mark_fwd j
  exact ⟨W.g^[Nat.find h] (W.g j.1), Nat.find_spec h⟩

/-- The positive Frobenius distance from `j` to `W.nextMark j`. -/
def nextExp (j : W.Mark) : ℕ := by
  classical
  exact Nat.find (W.exists_mark_fwd j) + 1

omit [DecidableEq R] in
lemma nextExp_pos (j : W.Mark) : 0 < W.nextExp j := Nat.succ_pos _

omit [DecidableEq R] in
lemma one_le_nextExp (j : W.Mark) : 1 ≤ W.nextExp j := W.nextExp_pos j

omit [DecidableEq R] in
lemma one_le_predExp (j : W.Mark) : 1 ≤ W.predExp j := Nat.succ_pos _

omit [DecidableEq R] in
lemma nextMark_val (j : W.Mark) : (W.nextMark j).1 = W.g^[W.nextExp j] j.1 := by
  rw [nextMark, nextExp, Function.iterate_succ_apply]

omit [DecidableEq R] in
lemma predMark_val (j : W.Mark) : (W.predMark j).1 = W.g.symm^[W.predExp j] j.1 := by
  rw [predMark, predExp, Function.iterate_succ_apply]

omit [DecidableEq R] in
lemma not_mark_iterate_of_lt_nextExp (j : W.Mark) {m : ℕ} (hm0 : 0 < m) (hmlt : m < W.nextExp j) :
    ¬W.mark (W.g^[m] j.1) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
  rw [Function.iterate_succ_apply]
  exact Nat.find_min (W.exists_mark_fwd j) (Nat.succ_lt_succ_iff.1 hmlt)

omit [DecidableEq R] in
lemma not_mark_iterate_symm_of_lt_predExp (j : W.Mark) {m : ℕ} (hm0 : 0 < m)
    (hmlt : m < W.predExp j) : ¬W.mark (W.g.symm^[m] j.1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
  rw [Function.iterate_succ_apply]
  have hspec := (W.predExp_eq_iff j (W.predExp j - 1)).1 (Nat.sub_add_cancel (W.one_le_predExp j)).symm
  exact hspec.2 k (by omega)

omit [Fintype R] [DecidableEq R] in
lemma g_symm_iterate_cancel (k : ℕ) (r : R) : W.g.symm^[k] (W.g^[k] r) = r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]

omit [Fintype R] [DecidableEq R] in
lemma g_iterate_symm_cancel (k : ℕ) (r : R) : W.g^[k] (W.g.symm^[k] r) = r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]

omit [DecidableEq R] in
lemma predExp_nextMark (j : W.Mark) : W.predExp (W.nextMark j) = W.nextExp j := by
  have hk_def : W.nextExp j = (W.nextExp j - 1) + 1 := (Nat.sub_add_cancel (W.one_le_nextExp j)).symm
  rw [hk_def, W.predExp_eq_iff]
  constructor
  · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hk_def, W.nextMark_val,
      W.g_symm_iterate_cancel]
    exact j.2
  · intro m hm
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, W.nextMark_val]
    have hsplit : (m + 1) + (W.nextExp j - (m + 1)) = W.nextExp j := by omega
    have heq : W.g.symm^[m + 1] (W.g^[W.nextExp j] j.1) = W.g^[W.nextExp j - (m + 1)] j.1 := by
      calc W.g.symm^[m + 1] (W.g^[W.nextExp j] j.1)
          = W.g.symm^[m + 1] (W.g^[m + 1] (W.g^[W.nextExp j - (m + 1)] j.1)) := by
            rw [← Function.iterate_add_apply, hsplit]
        _ = W.g^[W.nextExp j - (m + 1)] j.1 := W.g_symm_iterate_cancel _ _
    rw [heq]
    exact W.not_mark_iterate_of_lt_nextExp j (by omega) (by omega)

omit [DecidableEq R] in
lemma predMark_nextMark (j : W.Mark) : W.predMark (W.nextMark j) = j := by
  apply Subtype.ext
  rw [W.predMark_val, W.predExp_nextMark, W.nextMark_val, W.g_symm_iterate_cancel]

omit [DecidableEq R] in
lemma nextExp_predMark (j : W.Mark) : W.nextExp (W.predMark j) = W.predExp j := by
  classical
  unfold nextExp
  have hne : W.predExp j = (W.predExp j - 1) + 1 := (Nat.sub_add_cancel (W.one_le_predExp j)).symm
  rw [hne, Nat.add_right_cancel_iff, Nat.find_eq_iff]
  constructor
  · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hne, W.predMark_val,
      W.g_iterate_symm_cancel]
    exact j.2
  · intro m hm
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, W.predMark_val]
    have hsplit : (m + 1) + (W.predExp j - (m + 1)) = W.predExp j := by omega
    have heq : W.g^[m + 1] (W.g.symm^[W.predExp j] j.1) = W.g.symm^[W.predExp j - (m + 1)] j.1 := by
      calc W.g^[m + 1] (W.g.symm^[W.predExp j] j.1)
          = W.g^[m + 1] (W.g.symm^[m + 1] (W.g.symm^[W.predExp j - (m + 1)] j.1)) := by
            rw [← Function.iterate_add_apply, hsplit]
        _ = W.g.symm^[W.predExp j - (m + 1)] j.1 := W.g_iterate_symm_cancel _ _
    rw [heq]
    exact W.not_mark_iterate_symm_of_lt_predExp j (by omega) (by omega)

omit [DecidableEq R] in
lemma nextMark_predMark (j : W.Mark) : W.nextMark (W.predMark j) = j := by
  apply Subtype.ext
  rw [W.nextMark_val, W.nextExp_predMark, W.predMark_val, W.g_iterate_symm_cancel]

/-- Forward/backward marked-return permutation on `W.Mark` (`toFun = nextMark`, `invFun = predMark`). -/
def nextMarkEquiv : Equiv.Perm W.Mark where
  toFun := W.nextMark
  invFun := W.predMark
  left_inv := W.predMark_nextMark
  right_inv := W.nextMark_predMark

omit [Fintype R] [DecidableEq R] in
lemma radius_nonneg (p : ℕ) (m : W.Mark) : 0 ≤ W.radius p m :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

omit [DecidableEq R] in
/-- **Exact cyclic-carry radius recurrence on any `NativeCMWord`:**
`((p ^ W.predExp (W.nextMark m) : ℕ) : ℝ) * W.radius p m = W.radius p (W.nextMark m) + 1`. -/
theorem radius_recurrence {p : ℕ} [hp : Fact p.Prime] (m : W.Mark) :
    ((p ^ W.predExp (W.nextMark m) : ℕ) : ℝ) * W.radius p m =
      W.radius p (W.nextMark m) + 1 := by
  classical
  rw [W.predExp_nextMark]
  set g : ℕ := W.nextExp m
  have hg_pos : 0 < g := W.nextExp_pos m
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp_pow_ne : ((p : ℝ) ^ g) ≠ 0 := pow_ne_zero g hp_pos.ne'
  have h_geom : Summable fun j : ℕ ↦ (p : ℝ)⁻¹ ^ j :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have h_summ_m : Summable fun j : ℕ ↦
      if 0 < j ∧ W.mark (W.g^[j] m.1) then (p : ℝ)⁻¹ ^ j else 0 :=
    h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs; exact le_rfl; positivity)
  have h_summ_next : Summable fun j : ℕ ↦
      if 0 < j ∧ W.mark (W.g^[j] (W.nextMark m).1) then (p : ℝ)⁻¹ ^ j else 0 :=
    h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs; exact le_rfl; positivity)
  -- Split `W.radius p m` into `j < g` (all zero), `j = g` (`p⁻¹ ^ g`), and `j = g + k` (`k > 0`).
  have h_shift : W.radius p m =
      (p : ℝ)⁻¹ ^ g + ∑' k : ℕ, if 0 < k ∧ W.mark (W.g^[k] (W.nextMark m).1) then
        (p : ℝ)⁻¹ ^ g * (p : ℝ)⁻¹ ^ k else 0 := by
    let f : ℕ → ℝ := fun j ↦ if 0 < j ∧ W.mark (W.g^[j] m.1) then (p : ℝ)⁻¹ ^ j else 0
    have hf_lt : ∀ j < g, f j = 0 := fun j hj ↦ by
      dsimp only [f]
      by_cases hj0 : 0 < j
      · rw [ite_eq_right fun h ↦ W.not_mark_iterate_of_lt_nextExp m hj0 hj h.2]
      · rw [ite_eq_right fun h ↦ hj0 h.1]
    have hsplit := h_summ_m.sum_add_tsum_nat_add g
    have hzero_sum : ∑ j ∈ Finset.range g, f j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hf_lt j (Finset.mem_range.1 hj)
    have hsplit1 : W.radius p m = ∑' k : ℕ, f (k + g) := by
      change ∑' j, f j = _
      rw [← hsplit, hzero_sum, zero_add]
    have hsumm_shift : Summable fun k : ℕ ↦ f (k + g) :=
      (summable_nat_add_iff g).2 h_summ_m
    have hsplit2 := hsumm_shift.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, zero_add] at hsplit2
    have hfg : f g = (p : ℝ)⁻¹ ^ g := by
      dsimp only [f]
      rw [ite_eq_left ⟨hg_pos, by rw [← W.nextMark_val]; exact (W.nextMark m).2⟩]
    rw [hsplit1, ← hsplit2, hfg]
    congr 1
    have h_tsum_succ : (∑' k : ℕ, if 0 < k ∧ W.mark (W.g^[k] (W.nextMark m).1) then
          (p : ℝ)⁻¹ ^ g * (p : ℝ)⁻¹ ^ k else 0) =
        ∑' k : ℕ, if 0 < k + 1 ∧ W.mark (W.g^[k + 1] (W.nextMark m).1) then
          (p : ℝ)⁻¹ ^ g * (p : ℝ)⁻¹ ^ (k + 1) else 0 := by
      have h_s1 : Summable fun k : ℕ ↦
          if 0 < k ∧ W.mark (W.g^[k] (W.nextMark m).1) then
            (p : ℝ)⁻¹ ^ g * (p : ℝ)⁻¹ ^ k else 0 := by
        simpa [mul_ite] using h_summ_next.mul_left ((p : ℝ)⁻¹ ^ g)
      have hs := h_s1.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one] at hs
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add] at hs
      exact hs.symm
    rw [h_tsum_succ]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f]
    have hpos1 : 0 < k + 1 + g := by omega
    have hpos2 : 0 < k + 1 := Nat.succ_pos k
    have hiter : W.g^[k + 1 + g] m.1 = W.g^[k + 1] (W.nextMark m).1 := by
      rw [Function.iterate_add_apply, ← W.nextMark_val]
    rw [hiter]
    by_cases hm : W.mark (W.g^[k + 1] (W.nextMark m).1)
    · rw [ite_eq_left ⟨hpos1, hm⟩, ite_eq_left ⟨hpos2, hm⟩, pow_add, mul_comm]
    · rw [ite_eq_right fun h ↦ hm h.2, ite_eq_right fun h ↦ hm h.2]
  have h_mul_eq : (∑' k : ℕ, if 0 < k ∧ W.mark (W.g^[k] (W.nextMark m).1) then
        (p : ℝ)⁻¹ ^ g * (p : ℝ)⁻¹ ^ k else 0) =
      (p : ℝ)⁻¹ ^ g * W.radius p (W.nextMark m) := by
    rw [radius, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    split_ifs <;> ring
  rw [h_shift, h_mul_eq, Nat.cast_pow, mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp_pos.ne',
    one_pow, one_mul, add_comm]

open scoped Classical in
/-- Canonical multi-cycle decomposition of `W.Mark` into orbits of `W.nextMarkEquiv`. -/
def cycleDecomp : PermCycleDecomp W.nextMarkEquiv :=
  permCycleDecomp W.nextMarkEquiv

end NextMarkAndRecurrence

end ERH.NativeCMWord

/-! ## §3. Unconditional exact exit-sum equality at every unramified prime -/

namespace New

section ExitSumEquality

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]

/-- At any prime `p` unramified in `P.F` (`¬(p : ℤ) ∣ discr P.F`), every `g ∈ inertiaSubgroup φ`
fixes `P.rootNegDelta ς` for every `ς : InfinitePlace kBase`. -/
private lemma inertiaSubgroup_fixes_rootNegDelta (P : Parameters kBase) {p : ℕ} [hp : Fact p.Prime]
    (hp_discrF : ¬(p : ℤ) ∣ NumberField.discr P.F)
    (φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p) {g : Gal(galoisClosureC P.F / ℚ)}
    (hg : g ∈ inertiaSubgroup φ) (ς : InfinitePlace kBase) :
    g (P.rootNegDelta ς) = P.rootNegDelta ς := by
  let L := galoisClosureC P.F
  -- Construct an embedding `σ : P.F →+* L` sending `P.rF` to `P.rootNegDelta ς`.
  -- Every `ς : InfinitePlace kBase` extends to a complex embedding `emb : P.F →+* ℂ` with
  -- `emb P.rF = P.rootNegDelta ς` (take the unique infinite place of `P.F` above `ς`).
  have h_exists_emb : ∃ emb : P.F →+* ℂ,
      emb.comp (algebraMap kBase P.F) = ς.embedding ∧ 0 < (emb P.rF).im := by
    have hstar_ς : star ς.embedding = ς.embedding :=
      InfinitePlace.isReal_iff.1 (NumberField.IsTotallyReal.isReal ς)
    have hreal_im (x : kBase) : (ς.embedding x).im = 0 :=
      Complex.conj_eq_iff_im.1 (RingHom.congr_fun hstar_ς x)
    obtain ⟨w, hw⟩ : ∃ w : InfinitePlace P.F, w.comap (algebraMap kBase P.F) = ς :=
      InfinitePlace.comap_surjective ς
    have hcomp_w : w.embedding.comp (algebraMap kBase P.F) = ς.embedding := by
      have h1 : InfinitePlace.mk (w.embedding.comp (algebraMap kBase P.F)) =
          InfinitePlace.mk ς.embedding := by
        rw [InfinitePlace.mk_embedding, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
        exact hw
      rcases InfinitePlace.mk_eq_iff.1 h1 with heq | hconj
      · exact heq
      · have hstar_eq : star (w.embedding.comp (algebraMap kBase P.F)) = ς.embedding := hconj
        rw [← hstar_ς, ← hstar_eq, star_star]
    have hsq_w : (w.embedding P.rF) ^ 2 = -ς.embedding (P.δ : kBase) := by
      rw [← map_pow, P.rF_sq, map_neg, ← RingHom.comp_apply, hcomp_w]
    have him_ne : (w.embedding P.rF).im ≠ 0 := by
      intro h0
      have hre_sq : ((w.embedding P.rF) ^ 2).re = (w.embedding P.rF).re ^ 2 := by
        rw [sq, Complex.mul_re, h0, mul_zero, sub_zero, sq]
      have hre_neg : ((w.embedding P.rF) ^ 2).re = -(ς.embedding (P.δ : kBase)).re := by
        rw [hsq_w, Complex.neg_re]
      nlinarith [sq_nonneg (w.embedding P.rF).re, P.δ_totPos ς.embedding]
    rcases lt_or_gt_of_ne him_ne with hneg | hpos
    · refine ⟨(starRingEnd ℂ).comp w.embedding, ?_, ?_⟩
      · ext x
        change star ((w.embedding.comp (algebraMap kBase P.F)) x) = ς.embedding x
        rw [hcomp_w]
        exact RingHom.congr_fun hstar_ς x
      · simp only [RingHom.comp_apply, Complex.conj_im]
        linarith
    · exact ⟨w.embedding, hcomp_w, hpos⟩
  obtain ⟨emb, hemb_k, hemb_im⟩ := h_exists_emb
  let σ : P.F →ₐ[ℚ] L := toGaloisClosureC P.F emb
  have hσ_rF : σ P.rF = P.rootNegDelta ς := by
    apply Subtype.ext
    have h1 : (emb P.rF) ^ 2 = -ς.embedding (P.δ : kBase) := by
      rw [← map_pow, P.rF_sq, map_neg, ← RingHom.comp_apply, hemb_k]
    have h2 : (P.rootNegDelta ς : ℂ) ^ 2 = -ς.embedding (P.δ : kBase) := by
      have hstar_ς : star ς.embedding = ς.embedding :=
        InfinitePlace.isReal_iff.1 (NumberField.IsTotallyReal.isReal ς)
      have hreal : (ς.embedding (P.δ : kBase)).im = 0 :=
        Complex.conj_eq_iff_im.1 (RingHom.congr_fun hstar_ς _)
      have hpos : 0 ≤ (ς.embedding (P.δ : kBase)).re := (P.δ_totPos ς.embedding).le
      have h_coe : ((ς.embedding (P.δ : kBase)).re : ℂ) = ς.embedding (P.δ : kBase) :=
        Complex.ext (by simp) (by simp [hreal])
      change (Complex.I * (Real.sqrt (ς.embedding (P.δ : kBase)).re : ℂ)) ^ 2 = _
      rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, Real.sq_sqrt hpos, h_coe]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans h2.symm) with hpos | hneg
    · exact hpos
    · exfalso
      have him2 : 0 < (P.rootNegDelta ς : ℂ).im := P.rootNegDelta_im_pos ς
      rw [hneg, Complex.neg_im] at hemb_im
      linarith
  have h_cong : ∀ x : 𝓞 P.F, (intQpBar p).valuation
      ((φ.comp (g.toAlgHom.comp σ)).toRingHom (x : P.F) - (φ.comp σ).toRingHom (x : P.F)) < 1 := by
    intro x
    let xL : 𝓞 L := ⟨σ (x : P.F), x.2.map σ.toRingHom.toIntAlgHom⟩
    have hnorm_lt : ‖φ (g (xL : L) - (xL : L))‖ < 1 := hg xL
    rw [map_sub] at hnorm_lt
    by_cases hz : φ (g (σ (x : P.F))) - φ (σ (x : P.F)) = 0
    · change (intQpBar p).valuation (φ (g (σ (x : P.F))) - φ (σ (x : P.F))) < 1
      rw [hz, map_zero]
      exact zero_lt_one
    · have h_not_inv : (φ (g (σ (x : P.F))) - φ (σ (x : P.F)))⁻¹ ∉ intQpBar p := by
        intro hmem
        have hle : ‖(φ (g (σ (x : P.F))) - φ (σ (x : P.F)))⁻¹‖ ≤ 1 := hmem
        rw [_root_.norm_inv] at hle
        exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 hz)).1 hle) hnorm_lt
      exact lt_of_not_ge fun hge ↦ h_not_inv <| by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge
  have h_eq : (φ.comp (g.toAlgHom.comp σ)).toRingHom = (φ.comp σ).toRingHom :=
    ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr (A := intQpBar p)
      (by simp [intQpBar, norm_p_lt_one]) hp_discrF h_cong
  have hr := RingHom.congr_fun h_eq P.rF
  exact φ.injective (by simpa [hσ_rF] using hr)

/-- For any prime `p ≠ P.d` and any real place `ς : InfinitePlace kBase`, `P.quadChar (primeBelow ς) ≠ 0`. -/
private lemma quadChar_primeBelow_ne_zero (P : Parameters kBase) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hp_d : p ≠ P.d) (ς : InfinitePlace kBase) :
    P.quadChar (primeBelow ς (p := p)).asIdeal ≠ 0 := by
  intro h0
  have h_ideal_eq : (primeBelow ς (p := p)).asIdeal = Ideal.span {P.δ} :=
    (P.quadChar_prime_eq_zero_iff (primeBelow ς (p := p))).1 h0
  have hle : Ideal.span {(p : 𝓞 kBase)} ≤ (primeBelow ς (p := p)).asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_primeBelow ς)
  rw [h_ideal_eq] at hle
  have h_norm := Ideal.absNorm_dvd_absNorm_of_le hle
  change P.d ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 kBase)}) at h_norm
  rw [Ideal.absNorm_span_singleton,
    show (p : 𝓞 kBase) = algebraMap ℤ (𝓞 kBase) (p : ℤ) by simp,
    Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at h_norm
  exact hp_d ((Nat.prime_dvd_prime_iff_eq P.d_prime hp.out).1 (P.d_prime.dvd_of_dvd_pow h_norm)).symm

/-- At any prime `p` unramified in `P.F` (`¬(p : ℤ) ∣ discr kBase` and `p ≠ P.d`), `P.exitFraction`
at `primeBelow (realPlaceGaloisClosureC P.F)` coincides identically with `P.frobPartnerWeight`. -/
theorem Parameters.exitFraction_eq_frobPartnerWeight_of_not_dvd_discr_F (P : Parameters kBase)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d) {e : ℕ} (he : e ≠ 0) :
    P.exitFraction p e (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) =
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e P.basePlace := by
  classical
  let L := galoisClosureC P.F
  let Lplus := NumberField.maximalRealSubfield L
  let incl := IsScalarTower.toAlgHom ℚ Lplus L
  let φ : L →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace L
  have hp_discrF : ¬(p : ℤ) ∣ NumberField.discr P.F := P.not_dvd_discr_F hp.out hp_discr hp_d
  have hw_eq : placeOfEmb (φ.comp incl).toRingHom =
      primeBelow (realPlaceGaloisClosureC P.F) (p := p) := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext x
    rw [mem_placeOfEmb]
    change ‖φ ((x : Lplus) : L)‖ < 1 ↔ ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding x)‖ < 1
    rw [realPlaceGaloisClosureC_embedding, ← algebraMap_padicEmbOfPlace, norm_algebraMap']
  have hq_ne0 : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 0 :=
    quadChar_primeBelow_ne_zero P hp_d P.basePlace
  rw [Parameters.exitFraction, ← hw_eq, P.exitFractionAt_eq_of_emb he P.basePlace φ,
    hw_eq, P.frobPartnerWeight_primeBelow hp_discr he P.basePlace, ite_eq_right hq_ne0]
  -- Every `h ∈ frobCoset φ e` agrees with `frobAtEmb φ ^ e` on `P.rootNegDelta P.basePlace`.
  have hall_eq : ∀ h ∈ frobCoset φ e,
      h (P.rootNegDelta P.basePlace) = (frobAtEmb φ ^ e) (P.rootNegDelta P.basePlace) := by
    intro h hh
    have hI : h * (frobAtEmb φ ^ e)⁻¹ ∈ inertiaSubgroup φ :=
      (mem_frobCoset_iff_mul_inv_mem_inertia φ e h).1 hh
    have hmul : h (P.rootNegDelta P.basePlace) =
        (h * (frobAtEmb φ ^ e)⁻¹) ((frobAtEmb φ ^ e) (P.rootNegDelta P.basePlace)) := by
      rw [← AlgEquiv.mul_apply, mul_assoc, inv_mul_cancel, mul_one]
    rw [hmul]
    rcases P.gal_rootNegDelta_eq_or_neg (frobAtEmb φ ^ e) P.basePlace with hpos | hneg
    · rw [hpos]
      exact inertiaSubgroup_fixes_rootNegDelta P hp_discrF φ hI _
    · rw [hneg, map_neg, inertiaSubgroup_fixes_rootNegDelta P hp_discrF φ hI _]
  have hcard_pos : (0 : ℝ) < ((frobCoset φ e).card : ℝ) := by
    exact_mod_cast card_frobCoset_pos φ e
  change (((frobCoset φ e).filter fun h ↦ ((h (P.rootNegDelta P.basePlace) : ℂ).im < 0)).card : ℝ) /
      ((frobCoset φ e).card : ℝ) =
    if (((frobAtEmb φ ^ e) (P.rootNegDelta P.basePlace) : ℂ).im < 0) then 1 else 0
  by_cases him : (((frobAtEmb φ ^ e) (P.rootNegDelta P.basePlace) : ℂ).im < 0)
  · rw [ite_eq_left him]
    have hfilt : (frobCoset φ e).filter (fun h ↦ ((h (P.rootNegDelta P.basePlace) : ℂ).im < 0)) =
        frobCoset φ e :=
      Finset.filter_true_of_mem fun h hh ↦ by rw [hall_eq h hh]; exact him
    rw [hfilt, div_self hcard_pos.ne']
  · rw [ite_eq_right him]
    have hfilt : (frobCoset φ e).filter (fun h ↦ ((h (P.rootNegDelta P.basePlace) : ℂ).im < 0)) =
        ∅ :=
      Finset.filter_false_of_mem fun h hh ↦ by rw [hall_eq h hh]; exact him
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

/-- For a reading `ι : PrimePadicIso` with `ιₚ = complexToCp ι.iso`,
the pullback of `ι.placeBelow (galoisClosureC P.F)` to `maximalRealSubfield (galoisClosureC P.F)`
is `primeBelow (realPlaceGaloisClosureC P.F)`. -/
lemma comap_placeBelow_galoisClosureC_eq_primeBelow (P : Parameters kBase) (ι : PrimePadicIso)
    [Fact (ι.prime : ℕ).Prime] [PadicPlace ι.prime]
    (hι : (ιₚ : ℂ →+* ℂ_[ι.prime]) = complexToCp ι.iso) :
    FinPlace.comap (IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (galoisClosureC P.F)) (galoisClosureC P.F)).toRingHom
      (ι.placeBelow (galoisClosureC P.F)) =
      primeBelow (realPlaceGaloisClosureC P.F) (p := ι.prime) := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [FinPlace.mem_comap, PrimePadicIso.placeBelow, mem_placeOfEmb]
  change ‖ι.iso ((x : NumberField.maximalRealSubfield (galoisClosureC P.F)) : ℂ)‖ < 1 ↔
    ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding x)‖ < 1
  rw [hι, realPlaceGaloisClosureC_embedding, complexToCp]
  change ‖ι.iso _‖ < 1 ↔ ‖algebraMap (PadicAlgCl ι.prime) ℂ_[ι.prime] (ι.iso _)‖ < 1
  rw [norm_algebraMap']

/-- **Unconditional exact weighted exit-sum equality** (for EVERY prime coprime to `P.q₁ D.towerExp`,
including the ramified auxiliary prime `p = P.d`): for EVERY totally real `kBase`, EVERY
`P : Parameters kBase`, EVERY `D : Data P`, and EVERY reading `ι : PrimePadicIso` with
`p.Coprime (P.q₁ D.towerExp)` and `ιₚ = complexToCp ι.iso`, the `P.frobPatternWeight`-weighted
clipped exit sum equals `D.exitSum P.exitFraction (ι.placeBelow (galoisClosureC P.F))`. -/
theorem Data.sum_frobPatternWeight_clipped_eq_exitSum {P : Parameters kBase} (D : Data P)
    (ι : PrimePadicIso) [Fact (ι.prime : ℕ).Prime] [PadicPlace ι.prime]
    (hι : (ιₚ : ℂ →+* ℂ_[ι.prime]) = complexToCp ι.iso)
    (hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp)) :
    (∑ τ : D.Φ, ∑' n : ℕ, P.frobPatternWeight D.towerExp ι.prime τ n *
      (Set.Ioi (0 : ℕ)).indicator
        (fun n ↦ ((D.weight τ : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n -
          (D.weight (P.partner D.towerExp ι.prime n τ) : ℝ))⁺) n) =
      D.exitSum P.exitFraction (ι.placeBelow (galoisClosureC P.F)) := by
  classical
  set p : ℕ := (ι.prime : ℕ)
  have hp : p.Prime := ι.prime.prop
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp := hp.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1
  have hw_eq := comap_placeBelow_galoisClosureC_eq_primeBelow P ι hι
  set w := primeBelow (realPlaceGaloisClosureC P.F) (p := p)
  have hq_base : FinPlace.comap (P.toMaxReal P.basePlace) w = primeBelow P.basePlace (p := p) := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext a
    rw [FinPlace.mem_comap]
    change ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding (P.toMaxReal P.basePlace (a : kBase)))‖ < 1 ↔
      ‖ιₚ (P.basePlace.embedding (a : kBase))‖ < 1
    rw [realPlaceGaloisClosureC_embedding]
    rfl
  have hw_mem : w ∈ finPlacesAbove (NumberField.maximalRealSubfield (galoisClosureC P.F)) p :=
    (mem_finPlacesAbove_iff hp).2 (natCast_mem_primeBelow (realPlaceGaloisClosureC P.F))
  have hoff_le_wt : ∀ σ : D.Φ, D.offWeight ≤ D.weight σ := fun σ ↦ by
    rw [D.weight_eq]
    split_ifs
    · have hx_le : D.natX ≤ D.natX₁ := by
        have h1 : D.x ≤ D.x₁ := D.le_of_hasLogBound
        exact_mod_cast (by simpa [Data.x, Data.x₁, D.exp_logX, D.exp_logX₁] using h1 :
          (D.natX : ℝ) ≤ (D.natX₁ : ℝ))
      exact Nat.div_le_of_le_mul (by
        calc D.a = D.natX * D.natB := rfl
          _ ≤ D.natX₁ * D.natB := Nat.mul_le_mul_right D.natB hx_le
          _ = D.natB * D.natX₁ := Nat.mul_comm _ _
          _ ≤ D.natX₁ * D.natB := (Nat.mul_comm _ _).le)
    · exact le_rfl
  have hoff_ge_one : 1 ≤ D.offWeight := by
    obtain ⟨c, hc⟩ := D.dvd_natB
    have hb_pos : 0 < D.natB := by
      have : (0 : ℝ) < D.natB := D.exp_logB ▸ Real.exp_pos _
      exact_mod_cast this
    have hx_pos : 0 < D.natX := by
      have : (0 : ℝ) < D.natX := D.exp_logX ▸ Real.exp_pos _
      exact_mod_cast this
    have hx1_pos : 0 < D.natX₁ := by
      have : (0 : ℝ) < D.natX₁ := D.exp_logX₁ ▸ Real.exp_pos _
      exact_mod_cast this
    have hc_pos : 0 < P.q₁ D.towerExp * c := by
      by_contra h0
      have hz : P.q₁ D.towerExp * c = 0 := by omega
      have hmul0 : P.q₁ D.towerExp * D.natX₁ * c = 0 := by
        calc P.q₁ D.towerExp * D.natX₁ * c = D.natX₁ * (P.q₁ D.towerExp * c) := by ring
          _ = 0 := by rw [hz, mul_zero]
      omega
    have hle : D.natX₁ ≤ D.a := by
      calc D.natX₁ = 1 * (D.natX₁ * 1) := by ring
        _ ≤ D.natX * (D.natX₁ * (P.q₁ D.towerExp * c)) :=
            Nat.mul_le_mul hx_pos (Nat.mul_le_mul_left _ hc_pos)
        _ = D.natX * D.natB := by rw [hc]; ring
        _ = D.a := rfl
    exact (Nat.le_div_iff_mul_le hx1_pos).2 (by simpa using hle)
  -- Unfold RHS `D.exitSum` into `∑ τ, ∑ ν ∈ Icc 1 D.a, D.exitTerm ...`.
  change _ = ∑ τ : D.Φ, ∑ ν ∈ Finset.Icc 1 D.a, D.exitTerm P.exitFraction _ ν τ
  rw [hw_eq]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : τ ∈ D.bPlaces
  · -- `τ ∈ D.bPlaces`: both sides sum over `n ≥ 1` with `p ^ n ≤ D.a`!
    have hrow_τ : P.placeRow D.towerExp τ = P.basePlace := D.placeRow_of_mem_bPlaces τ hτ
    -- Restrict the `tsum` on LHS to `n ∈ Finset.Icc 1 D.a` (in fact `p ^ n ≤ D.a` implies `n ≤ D.a`).
    have h_zero_gt : ∀ n : ℕ, D.a < p ^ n →
        P.frobPatternWeight D.towerExp p τ n * (Set.Ioi (0 : ℕ)).indicator
          (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
            (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n = 0 := by
      intro n hgt
      by_cases hn : n ∈ Set.Ioi (0 : ℕ)
      · rw [Set.indicator_of_mem hn]
        apply mul_eq_zero_of_right
        rw [posPart_eq_zero]
        have hwt_τ : D.weight τ = D.natB := by rw [D.weight_eq, ite_eq_left hτ]
        have h_one_le_x : (1 : ℝ) ≤ (D.natX : ℝ) := by
          have : 0 < D.natX := by
            have h : (0 : ℝ) < D.natX := D.exp_logX ▸ Real.exp_pos _
            exact_mod_cast h
          exact_mod_cast this
        have h_pow_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 hp.pos) n
        have h_pow_gt : (D.a : ℝ) < (p : ℝ) ^ n := by exact_mod_cast hgt
        have hdiv : (D.weight τ : ℝ) / (p : ℝ) ^ n ≤ 1 := by
          rw [hwt_τ, div_le_one h_pow_pos]
          have hb_le_a : (D.natB : ℝ) ≤ (D.a : ℝ) := by
            change (D.natB : ℝ) ≤ ((D.natX * D.natB : ℕ) : ℝ)
            rw [Nat.cast_mul]
            nlinarith [show (0 : ℝ) ≤ D.natB from Nat.cast_nonneg _]
          linarith
        have hpartner_ge : (1 : ℝ) ≤ (D.weight (P.partner D.towerExp p n τ) : ℝ) := by
          exact_mod_cast hoff_ge_one.trans (hoff_le_wt _)
        linarith
      · simp [hn]
    let S_n : Finset ℕ := (Finset.Icc 1 D.a).filter fun n ↦ p ^ n ≤ D.a
    have h_lhs_fin :
        (∑' n : ℕ, P.frobPatternWeight D.towerExp p τ n * (Set.Ioi (0 : ℕ)).indicator
          (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
            (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n) =
        ∑ n ∈ S_n, P.frobPatternWeight D.towerExp p τ n * (Set.Ioi (0 : ℕ)).indicator
          (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
            (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n := by
      refine tsum_eq_sum fun n hn ↦ ?_
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hgt : D.a < p ^ n := by
          by_contra hle
          push Not at hle
          have hn_le_a : n ≤ D.a := (Nat.lt_pow_self hp.one_lt).le.trans hle
          exact hn (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hn_le_a⟩, hle⟩)
        exact h_zero_gt n hgt
    rw [h_lhs_fin]
    -- On RHS, `D.exitTerm` is supported on `{p ^ n | n ∈ S_n}`!
    have h_inj : Set.InjOn (fun n : ℕ ↦ p ^ n) (S_n : Set ℕ) := fun a _ b _ hab ↦
      Nat.pow_right_injective hp.one_lt hab
    have h_img_sub : S_n.image (fun n ↦ p ^ n) ⊆ Finset.Icc 1 D.a := by
      intro ν hν
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hν
      exact Finset.mem_Icc.2 ⟨pow_pos hp.pos n, (Finset.mem_filter.1 hn).2⟩
    have h_rhs_sub : ∑ ν ∈ Finset.Icc 1 D.a, D.exitTerm P.exitFraction w ν τ =
        ∑ ν ∈ S_n.image (fun n ↦ p ^ n), D.exitTerm P.exitFraction w ν τ := by
      symm
      refine Finset.sum_subset h_img_sub fun ν hν hnot ↦ ?_
      unfold Data.exitTerm
      by_cases hcond : IsPrimePow ν ∧
          (ν.minFac : 𝓞 (NumberField.maximalRealSubfield (galoisClosureC P.F))) ∈ w.asIdeal
      · exfalso
        have hq : ν.minFac.Prime := Nat.minFac_prime hcond.1.ne_one
        have hmin_eq : ν.minFac = p :=
          eq_of_mem_finPlacesAbove_of_natCast_mem hp hq hw_mem hcond.2
        obtain ⟨q, k, hq_pr, hk_pos, hqk⟩ := hcond.1
        have hq_nat : q.Prime := Nat.prime_iff.2 hq_pr
        have hq_eq : q = p := by
          rw [← hmin_eq, ← hqk]
          have hpow_ne : q ^ k ≠ 1 := (one_lt_pow₀ hq_nat.one_lt hk_pos.ne').ne'
          have h_pr : (q ^ k).minFac.Prime := Nat.minFac_prime hpow_ne
          exact ((Nat.prime_dvd_prime_iff_eq h_pr hq_nat).1
            (h_pr.dvd_of_dvd_pow (Nat.minFac_dvd _))).symm
        subst hq_eq
        have hpk_le : p ^ k ≤ D.a := hqk ▸ (Finset.mem_Icc.1 hν).2
        have hk_le_a : k ≤ D.a := (Nat.lt_pow_self hp.one_lt).le.trans hpk_le
        exact hnot (Finset.mem_image.2 ⟨k, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨hk_pos, hk_le_a⟩, hpk_le⟩, hqk⟩)
      · rw [ite_eq_right hcond, zero_mul]
    rw [h_rhs_sub, Finset.sum_image (fun a ha b hb hab ↦ h_inj ha hb hab)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
    have hpp : IsPrimePow (p ^ n) := hp.isPrimePow.pow (by omega)
    have hmin : (p ^ n).minFac = p := by
      have hpow_ne : p ^ n ≠ 1 := (one_lt_pow₀ hp.one_lt (by omega)).ne'
      have h_pr : (p ^ n).minFac.Prime := Nat.minFac_prime hpow_ne
      exact (Nat.prime_dvd_prime_iff_eq h_pr hp).1 (h_pr.dvd_of_dvd_pow (Nat.minFac_dvd _))
    have hmem_w : ((p ^ n).minFac : 𝓞 (NumberField.maximalRealSubfield (galoisClosureC P.F))) ∈
        w.asIdeal := by
      rw [hmin]; exact (mem_finPlacesAbove_iff hp).1 hw_mem
    have hval : padicValNat p (p ^ n) = n := by
      rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    unfold Data.exitTerm
    have hwt_p : D.weight (P.partner D.towerExp p n τ) =
        D.partnerWeightAtDeg ((primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg ℤ) (p ^ n) τ :=
      D.weight_partner_eq_partnerWeightAtDeg hcop hn1 hrow_τ
    have hweight := P.frobPatternWeight_eq_frobPartnerWeight hp_q1 hp_discr (by omega : 0 < n) τ
    rw [P.frobPartnerWeight_eq_exitFractionAt, hrow_τ] at hweight
    rw [Set.indicator_of_mem (show n ∈ Set.Ioi 0 from hn1),
      ite_eq_left ⟨hpp, hmem_w⟩, hmin, hval, hq_base, Nat.cast_pow, ← hwt_p, hweight]
    rfl
  · -- `τ ∉ D.bPlaces`: `D.weight τ = D.offWeight`, so every `n ≥ 1` / `ν ≥ 2` clipped term is `0`!
    have hwt_τ : D.weight τ = D.offWeight := by rw [D.weight_eq, ite_eq_right hτ]; rfl
    have hlhs0 : (∑' n : ℕ, P.frobPatternWeight D.towerExp p τ n * (Set.Ioi (0 : ℕ)).indicator
        (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
          (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n) = 0 := by
      have hfun : (fun n : ℕ ↦ P.frobPatternWeight D.towerExp p τ n * (Set.Ioi (0 : ℕ)).indicator
          (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
            (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n) = fun _ ↦ 0 := by
        funext n
        by_cases hn : n ∈ Set.Ioi (0 : ℕ)
        · rw [Set.indicator_of_mem hn]
          apply mul_eq_zero_of_right
          rw [posPart_eq_zero, hwt_τ]
          have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (mod_cast hp.one_le)
          have hdiv : (D.offWeight : ℝ) / (p : ℝ) ^ n ≤ (D.offWeight : ℝ) :=
            div_le_self (Nat.cast_nonneg _) hp_ge1
          have hle : (D.offWeight : ℝ) ≤ (D.weight (P.partner D.towerExp p n τ) : ℝ) :=
            Nat.cast_le.2 (hoff_le_wt _)
          linarith
        · simp [hn]
      rw [hfun, tsum_zero]
    have hrhs0 : ∑ ν ∈ Finset.Icc 1 D.a, D.exitTerm P.exitFraction w ν τ = 0 := by
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      unfold Data.exitTerm
      by_cases hcond : IsPrimePow ν ∧
          (ν.minFac : 𝓞 (NumberField.maximalRealSubfield (galoisClosureC P.F))) ∈ w.asIdeal
      · have hν_ge1 : (1 : ℝ) ≤ (ν : ℝ) := Nat.one_le_cast.2 (Finset.mem_Icc.1 hν).1
        have hpw_ge : (D.offWeight : ℝ) ≤ (D.partnerWeightAtDeg
            ((FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ) ν τ : ℝ) := by
          unfold Data.partnerWeightAtDeg
          split_ifs
          · -- `D.offWeight ≤ D.natB`
            obtain ⟨σ, hσ⟩ := D.bPlaces_nonempty
            have hle := hoff_le_wt σ
            rw [D.weight_eq, ite_eq_left hσ] at hle
            exact Nat.cast_le.2 hle
          · exact le_rfl
        have hpos0 : ((D.weight τ : ℝ) / (ν : ℝ) -
            (D.partnerWeightAtDeg
              ((FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ) ν τ : ℝ))⁺ = 0 := by
          rw [posPart_eq_zero, hwt_τ]
          have hdiv : (D.offWeight : ℝ) / (ν : ℝ) ≤ (D.offWeight : ℝ) :=
            div_le_self (Nat.cast_nonneg _) hν_ge1
          linarith
        rw [hpos0, mul_zero]
      · rw [ite_eq_right hcond, zero_mul]
    rw [hlhs0, hrhs0]

/-- **Unconditional exact exit-sum equality** (`SmallPrimeChartData.hS_le` with equality!):
for EVERY totally real `kBase`, EVERY `P : Parameters kBase`, EVERY `D : Data P`, and EVERY
unramified reading `ι : PrimePadicIso` (`p.Coprime (P.q₁ D.towerExp)`, `p ≠ P.d`,
`ιₚ = complexToCp ι.iso`), the `P.frobExitSet`-clipped exit sum equals
`D.exitSum P.exitFraction (ι.placeBelow (galoisClosureC P.F))`. -/
theorem Data.sum_frobExitSet_clipped_eq_exitSum_exitFraction {P : Parameters kBase} (D : Data P)
    (ι : PrimePadicIso) [Fact (ι.prime : ℕ).Prime] [PadicPlace ι.prime]
    (hι : (ιₚ : ℂ →+* ℂ_[ι.prime]) = complexToCp ι.iso)
    (hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp)) (hp_d : (ι.prime : ℕ) ≠ P.d) :
    (∑ τ : D.Φ, ∑' n : ℕ, (P.frobExitSet D.towerExp ι.prime τ).indicator
      (fun n ↦ ((D.weight τ : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n -
        (D.weight (P.partner D.towerExp ι.prime n τ) : ℝ))⁺) n) =
      D.exitSum P.exitFraction (ι.placeBelow (galoisClosureC P.F)) := by
  rw [← D.sum_frobPatternWeight_clipped_eq_exitSum ι hι hcop]
  refine Finset.sum_congr rfl fun τ _ ↦ tsum_congr fun n ↦ ?_
  have hp_q1 := ι.prime.prop.coprime_iff_not_dvd.mp hcop
  have hp_discr := ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1
  have hnorm := (P.norm_phi_rE_eq_one_iff_quadChar_ne_zero τ).2
    (quadChar_primeBelow_ne_zero P hp_d (P.placeRow D.towerExp τ))
  by_cases hn : n ∈ P.frobExitSet D.towerExp ι.prime τ
  · have hpos : n ∈ Set.Ioi (0 : ℕ) := by
      rw [← ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ] at hn
      exact hn.1
    have hcp : P.IsConjugatePartner D.towerExp ι.prime n τ := hn
    simp [Set.indicator_of_mem hn, Set.indicator_of_mem hpos, Parameters.frobPatternWeight, hcp, hnorm]
  · have hcp : ¬P.IsConjugatePartner D.towerExp ι.prime n τ := hn
    simp [hn, Parameters.frobPatternWeight, hcp]

end ExitSumEquality

end New

/-! ## §4. Unconditional canonical scales and unit series on `ERH.ThetaModel` -/

namespace ERH.GeometricSuppliers

section CanonicalScales

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- Unconditional existence of `κ_c ∈ ℂ_[p]` with `‖κ_c‖ = p ^ (1 - 1 / (p - 1))`. -/
lemma exists_kappa_norm (p : ℕ) [hp : Fact p.Prime] :
    ∃ κ_c : ℂ_[p], ‖κ_c‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpm1_ne : ((p : ℝ) - 1) ≠ 0 := by linarith
  have hw_norm : ‖w‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    have hpow : ‖w‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
      rw [← norm_pow, hw, New.norm_p_eq_inv]
    have hpow' : (‖w‖ ^ (p - 1)) ^ (1 / ((p : ℝ) - 1)) =
        ((p : ℝ)⁻¹) ^ (1 / ((p : ℝ) - 1)) := congrArg (· ^ (1 / ((p : ℝ) - 1))) hpow
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_pred hp.out.pos,
      mul_one_div_cancel hpm1_ne, Real.rpow_one, Real.inv_rpow hp_pos.le,
      ← Real.rpow_neg hp_pos.le] at hpow'
    exact hpow'
  refine ⟨(p : ℂ_[p])⁻¹ * w, ?_⟩
  rw [norm_mul, norm_inv, New.norm_p_eq_inv, inv_inv, hw_norm]
  calc (p : ℝ) * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))
      = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by rw [Real.rpow_one]
    _ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) := by rw [← Real.rpow_add hp_pos, ← sub_eq_add_neg]

/-- Canonical scalar `κ_c ∈ ℂ_[p]` with `‖κ_c‖ = p ^ (1 - 1 / (p - 1))`. -/
def actualKappa (p : ℕ) [Fact p.Prime] : ℂ_[p] :=
  (exists_kappa_norm p).choose

lemma norm_actualKappa (p : ℕ) [Fact p.Prime] :
    ‖actualKappa p‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) :=
  (exists_kappa_norm p).choose_spec

/-- Canonical Cartier scale `ϖ_c τ ∈ ℂ_[p]` with exact norm
`‖ϖ_c τ‖ = p ^ (-(cmFieldWord D.E p).radius p ((cmFieldWord_markEquiv D.E p).symm τ))`. -/
def actualVarpi (D : New.Data P) (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (τ : D.Φ) : ℂ_[p] :=
  let hu := ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P (hp.out.coprime_iff_not_dvd.1 hcop) hp_d
  let W := ERH.cmFieldTorusWord D.E p hu
  ((W.varpi p ^ W.radiusExp p ((ERH.cmFieldTorus_markEquiv D.E p hu).symm τ) : New.valRingCp p) : ℂ_[p])

lemma norm_actualVarpi (D : New.Data P) (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (τ : D.Φ) :
    ‖actualVarpi D p hcop hp_d τ‖ =
      (p : ℝ) ^ (-(ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm τ)) := by
  unfold actualVarpi
  rw [TorusCMWord.norm_varpi_pow_radiusExp, ERH.cmFieldTorus_radius_eq]

/-- The 1-copy power-one realization of an integral series `g ∈ (valRingCp p)[[D.Φ]]` on `TM`:
`rename (fun τ ↦ (τ, ())) (TM.U(z) · g(TM.X(z)))`. -/
def oneCopySeries {D : New.Data P} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (TM : ERH.ThetaModel P D.towerExp) (g : MvPowerSeries D.Φ (New.valRingCp p)) :
    MvPowerSeries (D.Φ × Unit) ℂ_[p] :=
  MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, ()))
    (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
      (g.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
        (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)))

/-- Unconditional 1-copy realized constant-term-1 series `F₀` on `TM`, constructed from
`‖ιₚ (TM.K.val (constantCoeff TM.U))‖ = 1` via `g₀ = C (u₀⁻¹)`. -/
def actualUnitIntegralSeries {D : New.Data P} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1) :
    MvPowerSeries D.Φ (New.valRingCp p) :=
  MvPowerSeries.C ⟨(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])⁻¹, by
    change ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])⁻¹‖ ≤ 1
    rw [norm_inv, hU0, inv_one]⟩

lemma constantCoeff_oneCopySeries_actualUnit {D : New.Data P} {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1) :
    MvPowerSeries.constantCoeff (oneCopySeries TM (actualUnitIntegralSeries TM hU0)) = 1 := by
  have hne : (New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p]) ≠ 0 := by
    rw [← norm_ne_zero_iff, hU0]; exact one_ne_zero
  unfold oneCopySeries actualUnitIntegralSeries
  rw [MvPowerSeries.constantCoeff_rename, map_mul, MvPowerSeries.constantCoeff_map,
    MvPowerSeries.map_C, MvPowerSeries.subst_C, MvPowerSeries.constantCoeff_C]
  exact mul_inv_cancel₀ hne

end CanonicalScales

/-! ## §5. Multi-cycle constructor of `SmallPrimeChartData` at the actual chart -/

section SmallPrimeConstructor

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

open scoped Classical in
/-- **Canonical multi-cycle Frobenius-orbit data for `D : Data P` at an unramified prime `p`:**
the orbits of `nextMarkEquiv` on `(cmFieldWord D.E p).Mark ≃ D.Φ`. -/
def actualFrobCycles (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    New.PermCycleDecomp (ERH.cmFieldWord D.E p).nextMarkEquiv :=
  (ERH.cmFieldWord D.E p).cycleDecomp

open scoped Classical in
/-- **Actual multi-cycle small-prime chart on `ERH.ThetaModel`:**
packages ONLY the two genuine local formal-group chart relations on the canonical multi-cycle
Frobenius orbits `actualFrobCycles D p` (`S_ex := P.frobExitSet D.towerExp p`,
`ϖ_c := actualVarpi`, `κ_c := actualKappa`, `F₀ := oneCopySeries TM (actualUnitIntegralSeries TM hU0)`). -/
structure ActualSmallPrimeChart (D : New.Data P) (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (l : D.Φ → ℕ)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) where
  hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1
  -- Block 1 (3 copies): coupling normal form on `F₁ = oneCopySeries TM g₁`.
  g₁ : MvPowerSeries D.Φ (New.valRingCp p)
  l_c : D.Φ → ℕ → ℕ → New.valRingCp p
  W_c : MvPowerSeries (D.Φ × Unit) (New.valRingCp p)
  U_c : MvPowerSeries (D.Φ × Unit) (New.valRingCp p)
  δ₁ : Fin 3 → ℂ_[p]
  hl_c : ∀ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e' → IsUnit (l_c τ e' 0)
  hW_c : IsUnit W_c
  hU_c : U_c.constantCoeff = 1
  hF₁ : (oneCopySeries (D := D) TM g₁).rescale
      (fun x : D.Φ × Unit ↦ actualVarpi D p hcop hp_d x.1) =
    seriesToCp W_c *
      expSubst (actualKappa p • seriesToCp ((CouplingPattern.ofSourceExits
        (P.frobExitSet D.towerExp p) (P.partner D.towerExp p)).couplingSum l_c))
  hδ₁0 : δ₁ 0 = 1
  hδ₁ : ∀ i, ‖δ₁ i‖ ≤ 1
  h_p1 : ∏ i : Fin 3, ((oneCopySeries (D := D) TM g₁).rescale
      (fun x : D.Φ × Unit ↦ actualVarpi D p hcop hp_d x.1)).rescale (fun _ ↦ δ₁ i) =
    seriesToCp U_c
  -- Block 2 (3 copies): product-level multi-cycle residual chart on the canonical Frobenius orbits
  -- `decomp` (`#1872`, with `∀ i, ‖δ₂ i‖ ≤ 1`).
  g₂ : Fin 3 → MvPowerSeries D.Φ (New.valRingCp p)
  δ₂ : Fin 3 → ℂ_[p]
  hδ₂ : ∀ i, ‖δ₂ i‖ ≤ 1
  G_blk :
    let decomp := actualFrobCycles D p
    let eMark := ERH.cmFieldWord_markEquiv D.E p
    let cls : D.Φ × Unit → Fin decomp.n := fun x ↦ decomp.cls (eMark.symm x.1)
    ∀ b : Fin decomp.n, MvPowerSeries {x : D.Φ × Unit // cls x = b} ℂ_[p]
  hF₂ :
    let decomp := actualFrobCycles D p
    let eMark := ERH.cmFieldWord_markEquiv D.E p
    let cls : D.Φ × Unit → Fin decomp.n := fun x ↦ decomp.cls (eMark.symm x.1)
    ∏ i : Fin 3, (oneCopySeries (D := D) TM (g₂ i)).rescale (fun _ ↦ δ₂ i) =
      ∏ b : Fin decomp.n,
        MvPowerSeries.rename (Function.Embedding.subtype fun x : D.Φ × Unit ↦ cls x = b)
          (G_blk b)
  h_blk :
    let S_ex := P.frobExitSet D.towerExp p
    let decomp := actualFrobCycles D p
    let eMark := ERH.cmFieldWord_markEquiv D.E p
    let cls : D.Φ × Unit → Fin decomp.n := fun x ↦ decomp.cls (eMark.symm x.1)
    let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
    let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e' : ℕ, D.IsNearPair p S_ex τ e')
      (Classical.decPred _) Finset.univ
    let j (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then lF (τ, ()) / p ^ (D.nearPairExponent p S_ex) τ else 0
    let η : D.Φ × Unit →₀ ℕ :=
      lF - (powerDegree p Φ₀ (D.nearPairExponent p S_ex) j +
        partnerDegree (P.partner D.towerExp p) Φ₀ (D.nearPairExponent p S_ex) j)
    ∀ b : Fin decomp.n,
      let Y := {x : D.Φ × Unit // cls x = b}
      let ηb : Y →₀ ℕ := η.comapDomain Subtype.val Subtype.val_injective.injOn
      let rowOf : Y → ZMod (decomp.c b + 1) := fun y ↦ (decomp.equiv b).symm ⟨eMark.symm y.1.1, y.2⟩
      let g_gap : ZMod (decomp.c b + 1) → ℕ :=
        fun i ↦ (ERH.cmFieldWord D.E p).predExp (decomp.equiv b i).1
      let a_sc : ZMod (decomp.c b + 1) → ℂ_[p] :=
        fun i ↦ actualVarpi D p hcop hp_d (eMark (decomp.equiv b i).1)
      (ηb = 0 → ‖MvPowerSeries.constantCoeff (G_blk b)‖ = 1) ∧
      (ηb ≠ 0 →
        ∃ (u : ZMod (decomp.c b + 1) → ℂ_[p])
          (Δ : ZMod (decomp.c b + 1) → MvPowerSeries (ZMod (decomp.c b + 1)) ℂ_[p])
          (ε : ℝ),
          (∀ i, ‖u i‖ = 1) ∧
          (∀ i (α : ZMod (decomp.c b + 1) →₀ ℕ), α.degree ≤ 1 → MvPowerSeries.coeff α (Δ i) = 0) ∧
          0 ≤ ε ∧ ε < 1 ∧
          (∀ i, CyclicCarries.HasWeightedDerivs ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
            (ε * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) (Δ i)) ∧
          G_blk b =
            ∏ i : ZMod (decomp.c b + 1),
              (a_sc i • (CyclicCarries.formalInverse
                (fun j ↦ u j • (MvPowerSeries.X (j - 1) :
                    MvPowerSeries (ZMod (decomp.c b + 1)) ℂ_[p]) ^ (p ^ g_gap j) + Δ j) i).subst
                (fun j ↦ ∑ x ∈ Finset.univ.filter (fun x : Y ↦ rowOf x = j),
                  (a_sc j)⁻¹ • (MvPowerSeries.X x : MvPowerSeries Y ℂ_[p]))) ^
              CyclicCarries.carryRem (fun j ↦ p ^ g_gap j) (ηb.mapDomain rowOf) i)

/-- **MULTI-CYCLE CONSTRUCTOR OF `SmallPrimeChartData` AT THE ACTUAL CHART:**
from `ActualSmallPrimeChart`, constructs `New.AllPrimeSharpness.SmallPrimeChartData` directly for
any `h_val` bounding the clipped Frobenius exit sum (in particular `h_val = D.exitSum P.exitFraction
(ι.placeBelow (galoisClosureC P.F))` via `toSmallPrimeChartData_of_iso` below) and ANY realization
predicate `P_real` satisfied by 12-tuples of 1-copy series `oneCopySeries TM (g b)` (in particular
`IsPowerOneRealized TM l` in `H1FromCharts.lean`), discharging EVERY arithmetic, Frobenius,
multi-cycle `CyclicBlockFamily` (`Bf.loss = D.f ≤ 2 * D.f`), unit-series (`F₀`), and 12-copy
realization obligation unconditionally. -/
def ActualSmallPrimeChart.toSmallPrimeChartData {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {l : D.Φ → ℕ} {hcop : p.Coprime (P.q₁ D.towerExp)} {hp_d : p ≠ P.d}
    (C : ActualSmallPrimeChart D TM p l hcop hp_d) {h_val : ℝ}
    (h_exit_le : (∑ τ : D.Φ, ∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator
      (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
        (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n) ≤ h_val)
    {P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop}
    (h_oneCopy : ∀ g : Fin 12 → MvPowerSeries D.Φ (New.valRingCp p),
      P_real (fun b ↦ oneCopySeries (D := D) TM (g b))) :
    New.AllPrimeSharpness.SmallPrimeChartData D p l h_val P_real := by
  classical
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp := hp.out.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1
  let W := ERH.cmFieldWord D.E p
  let eMark := ERH.cmFieldWord_markEquiv D.E p
  let decomp := actualFrobCycles D p
  let S_ex : D.Φ → Set ℕ := P.frobExitSet D.towerExp p
  let ρ_c : D.Φ → ℝ := fun τ ↦ W.radius p (eMark.symm τ)
  let F₁ : MvPowerSeries (D.Φ × Unit) ℂ_[p] := oneCopySeries (D := D) TM C.g₁
  let F₂ : Fin 3 → MvPowerSeries (D.Φ × Unit) ℂ_[p] := fun idx ↦ oneCopySeries (D := D) TM (C.g₂ idx)
  let F₀ : MvPowerSeries (D.Φ × Unit) ℂ_[p] :=
    oneCopySeries (D := D) TM (actualUnitIntegralSeries TM C.hU0)
  have hS_eq : ∀ τ : D.Φ, W.exitTimes (eMark.symm τ) = S_ex τ := fun τ ↦
    ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ
  have hS0 : ∀ τ : D.Φ, 0 ∉ S_ex τ := fun τ h0 ↦ by
    rw [← hS_eq τ] at h0
    exact lt_irrefl 0 h0.1
  have hγ_c : ∀ τ : D.Φ, 1 / ((p : ℝ) - 1) - ρ_c τ =
      ∑' n : ℕ, (S_ex τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n := fun τ ↦ by
    have h1 := W.one_div_sub_radius_eq_tsum_exitTimes (p := p) (eMark.symm τ)
    change 1 / ((p : ℝ) - 1) - ρ_c τ = _ at h1
    rw [h1]
    refine tsum_congr fun n ↦ ?_
    rw [hS_eq τ]
    by_cases hn : n ∈ S_ex τ
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hS0 τ (h0 ▸ hn)
      rw [ite_eq_left ⟨hn, hn_pos⟩, Set.indicator_of_mem hn]
    · rw [ite_eq_right fun h ↦ hn h.1, Set.indicator_of_notMem hn]
  -- 12-copy realization via `h_oneCopy`.
  let g_all : Fin 12 → MvPowerSeries D.Φ (New.valRingCp p) := fun idx ↦
    if h1 : idx.val < 3 then C.g₁
    else if h2 : idx.val < 6 then C.g₂ ⟨idx.val - 3, by omega⟩
    else actualUnitIntegralSeries TM C.hU0
  have h_real : P_real (fun idx : Fin 12 ↦
      if h1 : idx.val < 3 then F₁
      else if h2 : idx.val < 6 then F₂ ⟨idx.val - 3, by omega⟩
      else F₀) := by
    have hfun : (fun idx : Fin 12 ↦
        if h1 : idx.val < 3 then F₁
        else if h2 : idx.val < 6 then F₂ ⟨idx.val - 3, by omega⟩
        else F₀) = fun idx ↦ oneCopySeries (D := D) TM (g_all idx) := by
      funext idx
      dsimp only [g_all]
      split_ifs <;> rfl
    rw [hfun]
    exact h_oneCopy g_all
  -- Construct the canonical `CyclicBlockFamily` on the residual degree `η` with `loss = D.f ≤ 2 * D.f`.
  refine
    { S_ex := S_ex
      ϖ_c := actualVarpi D p hcop hp_d
      ρ_c := ρ_c
      κ_c := actualKappa p
      l_c := C.l_c
      W_c := C.W_c
      U_c := C.U_c
      F₁ := F₁
      δ₁ := C.δ₁
      F₂ := F₂
      F₀ := F₀
      hS0 := hS0
      hcop := hcop
      hκ_n := norm_actualKappa p
      hϖ_c := norm_actualVarpi D p hcop hp_d
      hγ_c := hγ_c
      hl_c := C.hl_c
      hW_c := C.hW_c
      hU_c := C.hU_c
      hF₁ := C.hF₁
      hδ₁0 := C.hδ₁0
      hδ₁ := C.hδ₁
      h_p1 := C.h_p1
      hF₀ := constantCoeff_oneCopySeries_actualUnit TM C.hU0
      h_real := h_real
      h_res := ?_
      hS_le := h_exit_le }
  -- Build `Bf : CyclicBlockFamily` on the orbits `decomp` of `W.nextMarkEquiv`.
  intro lF Φ₀ j η
  let cls : D.Φ × Unit → Fin decomp.n := fun x ↦ decomp.cls (eMark.symm x.1)
  let Bf : New.AllPrimeSharpness.CyclicBlockFamily p 3
      (fun x : D.Φ × Unit ↦ ∑' m : ℕ, (S_ex x.1).indicator (fun m ↦ ((p : ℝ)⁻¹) ^ m) m) η F₂ :=
    { n := decomp.n
      cls := cls
      c := decomp.c
      d := fun _ _ ↦ (1 : ℝ)
      hd := fun b ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one
      δ := C.δ₂
      hδ := C.hδ₂
      G_blk := C.G_blk
      hF := C.hF₂
      h_blk := fun b ↦ by
        refine ⟨(C.h_blk b).1, fun hne ↦ ?_⟩
        obtain ⟨u, Δ, ε, hu, hΔ_deg, hε0, hε1, hΔ, h_rem⟩ := (C.h_blk b).2 hne
        let Y := {x : D.Φ × Unit // cls x = b}
        let rowOf : Y → ZMod (decomp.c b + 1) :=
          fun y ↦ (decomp.equiv b).symm ⟨eMark.symm y.1.1, y.2⟩
        let g_gap : ZMod (decomp.c b + 1) → ℕ :=
          fun i ↦ W.predExp (decomp.equiv b i).1
        let a_sc : ZMod (decomp.c b + 1) → ℂ_[p] :=
          fun i ↦ actualVarpi D p hcop hp_d (eMark (decomp.equiv b i).1)
        let ρ : ZMod (decomp.c b + 1) → ℝ :=
          fun i ↦ W.radius p (decomp.equiv b i).1
        refine ⟨{
          rowOf := rowOf
          g_gap := g_gap
          u := u
          Δ := Δ
          ε := ε
          a_sc := a_sc
          ρ := ρ
          hg := fun i ↦ W.one_le_predExp (decomp.equiv b i).1
          hu := hu
          hΔ_deg := hΔ_deg
          hε0 := hε0
          hε1 := hε1
          hΔ := hΔ
          ha_sc := fun i ↦ by
            dsimp only [a_sc, ρ]
            rw [norm_actualVarpi, eMark.symm_apply_apply]
          hρ0 := fun i ↦ W.radius_nonneg p (decomp.equiv b i).1
          h_rec := fun i ↦ by
            dsimp only [g_gap, ρ]
            have hstep : (decomp.equiv b (i + 1)).1 = W.nextMark (decomp.equiv b i).1 :=
              decomp.equiv_add_one b i
            rw [hstep]
            exact W.radius_recurrence (decomp.equiv b i).1
          hγ := fun y ↦ by
            dsimp only [ρ, rowOf]
            have h_eq : (decomp.equiv b ((decomp.equiv b).symm ⟨eMark.symm y.1.1, y.2⟩)).1 =
                eMark.symm y.1.1 := by
              rw [Equiv.apply_symm_apply]
            rw [h_eq]
            exact hγ_c y.1.1
          h_rem := h_rem }⟩ }
  refine ⟨Bf, ?_⟩
  -- Total loss `Bf.loss = ∑ b, (decomp.c b + 1) = Fintype.card W.Mark = D.f ≤ 2 * D.f`!
  have hloss : Bf.loss = (D.f : ℝ) := by
    change ∑ b : Fin decomp.n, ∑ _i : ZMod (decomp.c b + 1), (1 : ℝ) = (D.f : ℝ)
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_sum, decomp.sum_len]
    exact congrArg (Nat.cast (R := ℝ)) (Fintype.card_congr eMark)
  rw [hloss]
  linarith [show (0 : ℝ) ≤ (D.f : ℝ) from Nat.cast_nonneg _]

/-- **Multi-cycle constructor of `SmallPrimeChartData` directly at a `PrimePadicIso` reading `ι`
and `h_val := D.exitSum P.exitFraction (ι.placeBelow (galoisClosureC P.F))`:**
combines `ActualSmallPrimeChart.toSmallPrimeChartData` with the unconditional exit-sum equality
`Data.sum_frobExitSet_clipped_eq_exitSum_exitFraction`. -/
def ActualSmallPrimeChart.toSmallPrimeChartData_of_iso {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {ι : New.PrimePadicIso}
    [Fact (ι.prime : ℕ).Prime] [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    {l : D.Φ → ℕ} {hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp)} {hp_d : (ι.prime : ℕ) ≠ P.d}
    (C : ActualSmallPrimeChart D TM ι.prime l hcop hp_d)
    {P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[ι.prime]) → Prop}
    (h_oneCopy : ∀ g : Fin 12 → MvPowerSeries D.Φ (New.valRingCp ι.prime),
      P_real (fun b ↦ oneCopySeries (D := D) TM (g b))) :
    New.AllPrimeSharpness.SmallPrimeChartData D ι.prime l
      (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))) P_real :=
  C.toSmallPrimeChartData (D.sum_frobExitSet_clipped_eq_exitSum_exitFraction ι hι hcop hp_d).le
    h_oneCopy

/-- Any 12-tuple of `oneCopySeries TM (g b)` lies in `powerOneFormalModule TM |l|`. -/
theorem prod_rename_oneCopySeries_mem_powerOneFormalModule {D : New.Data P} {p : ℕ}
    [Fact p.Prime] [New.PadicPlace p] (TM : ERH.ThetaModel P D.towerExp) (l : D.Φ → ℕ)
    (g : Fin 12 → MvPowerSeries D.Φ (New.valRingCp p)) :
    New.JetModuleCriterion.jetTrunc (∑ τ : D.Φ, l τ)
      (∏ b : Fin 12, MvPowerSeries.rename (New.copyEmbedding b) (oneCopySeries (D := D) TM (g b))) ∈
      powerOneFormalModule (D := D) TM (∑ τ : D.Φ, l τ) := by
  have h_eq (b : Fin 12) :
      MvPowerSeries.rename (New.copyEmbedding b) (oneCopySeries (D := D) TM (g b)) =
        MvPowerSeries.rename (twelveCopyEmb D.Φ b)
          (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
            ((g b).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))) := by
    rw [oneCopySeries, MvPowerSeries.rename_rename]
    rfl
  simp only [h_eq]
  exact prod_rename_oneCopy_mem_powerOneFormalModule TM (∑ τ : D.Φ, l τ) g

/-- Opaque `Nonempty` form of `ActualSmallPrimeChart.toSmallPrimeChartData_of_iso` for fast
downstream kernel checking in `H1FromCharts.lean`. -/
theorem ActualSmallPrimeChart.nonempty_smallPrimeChartData_of_iso {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {ι : New.PrimePadicIso}
    [Fact (ι.prime : ℕ).Prime] [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    {l : D.Φ → ℕ} {hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp)} {hp_d : (ι.prime : ℕ) ≠ P.d}
    (hC : Nonempty (ActualSmallPrimeChart D TM ι.prime l hcop hp_d))
    (P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[ι.prime]) → Prop)
    (h_oneCopy : ∀ g : Fin 12 → MvPowerSeries D.Φ (New.valRingCp ι.prime),
      P_real (fun b ↦ oneCopySeries (D := D) TM (g b))) :
    Nonempty (New.AllPrimeSharpness.SmallPrimeChartData D ι.prime l
      (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))) P_real) :=
  let ⟨C⟩ := hC
  ⟨C.toSmallPrimeChartData_of_iso hι h_oneCopy⟩

open scoped Classical in
/-- **Zero-Block-1 constructor of `ActualSmallPrimeChart` when there are no near pairs**
(in particular, at EVERY completely split small prime `3 ≤ p ≤ D.k` where `P.frobExitSet = ∅`):
discharges ALL 12 fields of Block 1 (`g₁`, `l_c := 0`, `W_c := W₀`, `U_c := W₀ ^ 3`,
`δ₁ := fun _ ↦ 1`, `hl_c`, `hW_c`, `hU_c`, `hF₁`, `hδ₁0`, `hδ₁`, `h_p1`) unconditionally from
a single integral lift `W₀` of `(oneCopySeries TM (actualUnitIntegralSeries TM hU0)).rescale actualVarpi`! -/
def ActualSmallPrimeChart.of_noNearPairs {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p] {l : D.Φ → ℕ}
    {hcop : p.Coprime (P.q₁ D.towerExp)} {hp_d : p ≠ P.d}
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (h_no_np : ∀ τ e', ¬D.IsNearPair p (P.frobExitSet D.towerExp p) τ e')
    (W₀ : MvPowerSeries (D.Φ × Unit) (New.valRingCp p))
    (hW₀ : (oneCopySeries (D := D) TM (actualUnitIntegralSeries TM hU0)).rescale
        (fun x : D.Φ × Unit ↦ actualVarpi D p hcop hp_d x.1) = seriesToCp W₀)
    (g₂ : Fin 3 → MvPowerSeries D.Φ (New.valRingCp p))
    (δ₂ : Fin 3 → ℂ_[p]) (hδ₂ : ∀ i, ‖δ₂ i‖ ≤ 1)
    (G_blk :
      let decomp := actualFrobCycles D p
      let eMark := ERH.cmFieldWord_markEquiv D.E p
      let cls : D.Φ × Unit → Fin decomp.n := fun x ↦ decomp.cls (eMark.symm x.1)
      ∀ b : Fin decomp.n, MvPowerSeries {x : D.Φ × Unit // cls x = b} ℂ_[p])
    (hF₂ :
      let decomp := actualFrobCycles D p
      let eMark := ERH.cmFieldWord_markEquiv D.E p
      let cls : D.Φ × Unit → Fin decomp.n := fun x ↦ decomp.cls (eMark.symm x.1)
      ∏ i : Fin 3, (oneCopySeries (D := D) TM (g₂ i)).rescale (fun _ ↦ δ₂ i) =
        ∏ b : Fin decomp.n,
          MvPowerSeries.rename (Function.Embedding.subtype fun x : D.Φ × Unit ↦ cls x = b)
            (G_blk b))
    (h_blk :
      let S_ex := P.frobExitSet D.towerExp p
      let decomp := actualFrobCycles D p
      let eMark := ERH.cmFieldWord_markEquiv D.E p
      let cls : D.Φ × Unit → Fin decomp.n := fun x ↦ decomp.cls (eMark.symm x.1)
      let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
      let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e' : ℕ, D.IsNearPair p S_ex τ e')
        (Classical.decPred _) Finset.univ
      let j (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then lF (τ, ()) / p ^ (D.nearPairExponent p S_ex) τ else 0
      let η : D.Φ × Unit →₀ ℕ :=
        lF - (powerDegree p Φ₀ (D.nearPairExponent p S_ex) j +
          partnerDegree (P.partner D.towerExp p) Φ₀ (D.nearPairExponent p S_ex) j)
      ∀ b : Fin decomp.n,
        let Y := {x : D.Φ × Unit // cls x = b}
        let ηb : Y →₀ ℕ := η.comapDomain Subtype.val Subtype.val_injective.injOn
        let rowOf : Y → ZMod (decomp.c b + 1) := fun y ↦ (decomp.equiv b).symm ⟨eMark.symm y.1.1, y.2⟩
        let g_gap : ZMod (decomp.c b + 1) → ℕ :=
          fun i ↦ (ERH.cmFieldWord D.E p).predExp (decomp.equiv b i).1
        let a_sc : ZMod (decomp.c b + 1) → ℂ_[p] :=
          fun i ↦ actualVarpi D p hcop hp_d (eMark (decomp.equiv b i).1)
        (ηb = 0 → ‖MvPowerSeries.constantCoeff (G_blk b)‖ = 1) ∧
        (ηb ≠ 0 →
          ∃ (u : ZMod (decomp.c b + 1) → ℂ_[p])
            (Δ : ZMod (decomp.c b + 1) → MvPowerSeries (ZMod (decomp.c b + 1)) ℂ_[p])
            (ε : ℝ),
            (∀ i, ‖u i‖ = 1) ∧
            (∀ i (α : ZMod (decomp.c b + 1) →₀ ℕ), α.degree ≤ 1 → MvPowerSeries.coeff α (Δ i) = 0) ∧
            0 ≤ ε ∧ ε < 1 ∧
            (∀ i, CyclicCarries.HasWeightedDerivs ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
              (ε * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) (Δ i)) ∧
            G_blk b =
              ∏ i : ZMod (decomp.c b + 1),
                (a_sc i • (CyclicCarries.formalInverse
                  (fun j ↦ u j • (MvPowerSeries.X (j - 1) :
                      MvPowerSeries (ZMod (decomp.c b + 1)) ℂ_[p]) ^ (p ^ g_gap j) + Δ j) i).subst
                  (fun j ↦ ∑ x ∈ Finset.univ.filter (fun x : Y ↦ rowOf x = j),
                    (a_sc j)⁻¹ • (MvPowerSeries.X x : MvPowerSeries Y ℂ_[p]))) ^
                CyclicCarries.carryRem (fun j ↦ p ^ g_gap j) (ηb.mapDomain rowOf) i)) :
    ActualSmallPrimeChart D TM p l hcop hp_d := by
  have hW₀_const : W₀.constantCoeff = 1 := by
    have h1 := congrArg MvPowerSeries.constantCoeff hW₀
    have hresc0 : MvPowerSeries.constantCoeff
        ((oneCopySeries (D := D) TM (actualUnitIntegralSeries TM hU0)).rescale
          (fun x : D.Φ × Unit ↦ actualVarpi D p hcop hp_d x.1)) = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale,
        Finsupp.prod_zero_index, one_mul, MvPowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_oneCopySeries_actualUnit TM hU0]
    rw [hresc0] at h1
    change (1 : ℂ_[p]) = algebraMap (New.valRingCp p) ℂ_[p] W₀.constantCoeff at h1
    exact Subtype.ext h1.symm
  have hW₀_unit : IsUnit W₀ := MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hW₀_const]; exact isUnit_one)
  have h_csum0 :
      ((CouplingPattern.ofSourceExits (P.frobExitSet D.towerExp p)
        (P.partner D.towerExp p)).couplingSum (fun _ _ _ ↦ (0 : New.valRingCp p)) :
          MvPowerSeries (D.Φ × Unit) (New.valRingCp p)) = 0 := by
    ext d
    simp [CouplingPattern.couplingSum, CouplingPattern.labelSum]
  have h_exp0 : expSubst (actualKappa p • seriesToCp
      ((CouplingPattern.ofSourceExits (P.frobExitSet D.towerExp p)
        (P.partner D.towerExp p)).couplingSum (fun _ _ _ ↦ (0 : New.valRingCp p)) :
          MvPowerSeries (D.Φ × Unit) (New.valRingCp p))) = 1 := by
    rw [h_csum0, map_zero, smul_zero, expSubst, PowerSeries.subst]
    ext d
    rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ rfl),
      finsum_eq_single _ (0 : Unit →₀ ℕ)]
    · simp
    · intro e he
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 he
      have h0 : e.prod (fun _ n ↦ (0 : MvPowerSeries (D.Φ × Unit) ℂ_[p]) ^ n) = 0 := by
        rw [Finsupp.prod]; exact Finset.prod_eq_zero hu (zero_pow (Finsupp.mem_support_iff.1 hu))
      simp [h0]
  have h_rescale_one (F : MvPowerSeries (D.Φ × Unit) ℂ_[p]) : F.rescale (fun _ ↦ (1 : ℂ_[p])) = F := by
    ext d; simp [MvPowerSeries.coeff_rescale]
  exact
    { hU0 := hU0
      g₁ := actualUnitIntegralSeries TM hU0
      l_c := fun _ _ _ ↦ 0
      W_c := W₀
      U_c := W₀ ^ 3
      δ₁ := fun _ ↦ 1
      hl_c := fun τ e' hnp ↦ absurd hnp (h_no_np τ e')
      hW_c := hW₀_unit
      hU_c := by rw [map_pow, hW₀_const, one_pow]
      hF₁ := by rw [h_exp0, mul_one, hW₀]
      hδ₁0 := rfl
      hδ₁ := fun _ ↦ by simp
      h_p1 := by
        simp only [h_rescale_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hW₀,
          map_pow]
      g₂ := g₂
      δ₂ := δ₂
      hδ₂ := hδ₂
      G_blk := G_blk
      hF₂ := hF₂
      h_blk := h_blk }

end SmallPrimeConstructor

/-! ## §6. Canonical bad-prime support `(P.q₀.primeFactors, P.d)` (unconditionally closing `C/END-27`) -/

section CanonicalBadSupport

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]

/-- `2` belongs to the canonical fixed support `P.q₀.primeFactors` (`18480 ∣ P.q₀`). -/
lemma _root_.New.Parameters.two_mem_q₀_primeFactors (P : New.Parameters kBase) :
    2 ∈ P.q₀.primeFactors :=
  Nat.mem_primeFactors.2 ⟨Nat.prime_two, P.two_dvd_q₀, NeZero.ne P.q₀⟩

/-- The auxiliary norm prime `P.d` is disjoint from `P.q₀.primeFactors`. -/
lemma _root_.New.Parameters.d_notMem_q₀_primeFactors (P : New.Parameters kBase) :
    P.d ∉ P.q₀.primeFactors := fun hmem ↦
  P.not_dvd_d_of_dvd_q₁ P.d_prime
    ((Nat.mem_primeFactors.1 hmem).2.1.trans (dvd_mul_right P.q₀ (New.towerDeg 0))) dvd_rfl

/-- Every prime outside `P.q₀.primeFactors` is coprime to `P.q₁ s` at every stage `s`. -/
lemma _root_.New.Parameters.coprime_q₁_of_notMem_q₀_primeFactors (P : New.Parameters kBase)
    {p s : ℕ} (hp : p.Prime) (hp_not : p ∉ P.q₀.primeFactors) : p.Coprime (P.q₁ s) := by
  refine hp.coprime_iff_not_dvd.2 fun hdvd ↦ hp_not (Nat.mem_primeFactors.2 ⟨hp, ?_, NeZero.ne P.q₀⟩)
  obtain h_left | h_three | h_two := (hp.dvd_mul.1 hdvd).imp_right hp.dvd_mul.1
  · exact h_left
  · exact (hp.dvd_of_dvd_pow h_three).trans P.three_dvd_q₀
  · exact (hp.dvd_of_dvd_pow h_two).trans P.two_dvd_q₀

/-- **Unconditional bad-support budget (`C/END-27`):**
for EVERY totally real number field `kBase` and EVERY `P : Parameters kBase`, the canonical
fixed support `S = P.q₀.primeFactors` and auxiliary prime `P_aux = P.d` satisfy
`∑ p ∈ insert P.d P.q₀.primeFactors, log p + #(insert P.d P.q₀.primeFactors) ≤ P.constantBound`. -/
theorem _root_.New.Parameters.sum_log_add_card_insert_d_q₀_primeFactors_le_constantBound
    (P : New.Parameters kBase) :
    ∑ p ∈ insert P.d P.q₀.primeFactors, Real.log (p : ℝ) +
        ((insert P.d P.q₀.primeFactors).card : ℝ) ≤ P.constantBound := by
  have h_sum_le_prod : ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) → ∑ p ∈ S, p ≤ ∏ p ∈ S, p := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro h2
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha2 : 2 ≤ a := h2 a (Finset.mem_insert_self a s)
      have hs2 : ∀ p ∈ s, 2 ≤ p := fun p hp ↦ h2 p (Finset.mem_insert_of_mem hp)
      rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · simp
      · have hprod_ge2 : 2 ≤ ∏ p ∈ s, p := by
          calc 2 ≤ b := hs2 b hb
            _ ≤ ∏ p ∈ s, p := Nat.le_of_dvd
                (Finset.prod_pos fun p hp ↦ by have := hs2 p hp; omega)
                (Finset.dvd_prod_of_mem id hb)
        have hih := ih hs2
        nlinarith
  have h_log_add_one (n : ℕ) (hn : 1 ≤ n) : Real.log (n : ℝ) + 1 ≤ (n : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hS_sum : ∑ p ∈ P.q₀.primeFactors, Real.log (p : ℝ) + (P.q₀.primeFactors.card : ℝ) ≤
      (P.q₀ : ℝ) := by
    have h1 : ∑ p ∈ P.q₀.primeFactors, Real.log (p : ℝ) + (P.q₀.primeFactors.card : ℝ) =
        ∑ p ∈ P.q₀.primeFactors, (Real.log (p : ℝ) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ p ∈ P.q₀.primeFactors, (Real.log (p : ℝ) + 1) ≤
        ((∑ p ∈ P.q₀.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun p hp ↦ h_log_add_one p (Nat.prime_of_mem_primeFactors hp).one_le
    have h3 : ∑ p ∈ P.q₀.primeFactors, p ≤ P.q₀ :=
      (h_sum_le_prod P.q₀.primeFactors fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le).trans
        (Nat.le_of_dvd (NeZero.pos P.q₀) (Nat.prod_primeFactors_dvd P.q₀))
    exact (h1 ▸ h2).trans (mod_cast h3)
  have hd_le : Real.log (P.d : ℝ) + 1 ≤ (P.d : ℝ) := h_log_add_one P.d P.d_prime.one_le
  have hbase := P.baseAndCyclotomic_le_constantBound
  have hcyc_nn : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrest_nn : 0 ≤ (Module.finrank ℚ kBase : ℝ) + ((NumberField.discr kBase).natAbs : ℝ) +
      (New.minkowskiNormBound kBase : ℝ) + New.gainScalarConst kBase := by
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ kBase),
      Nat.cast_nonneg (α := ℝ) (NumberField.discr kBase).natAbs,
      Nat.cast_nonneg (α := ℝ) (New.minkowskiNormBound kBase),
      New.gainScalarConst_nonneg kBase]
  rw [Finset.sum_insert P.d_notMem_q₀_primeFactors,
    Finset.card_insert_of_notMem P.d_notMem_q₀_primeFactors, Nat.cast_add, Nat.cast_one]
  linarith

end CanonicalBadSupport

/-! ## §7. Concrete constructors of `LargePrimeMidChartData` at no-first-exit / completely-split
medium primes (`#1872`) -/

section LargePrimeMidConstructors

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- **No-first-exit / completely-split medium-prime constructor of `LargePrimeMidChartData` (`#1872`):**
for any `D : Data P`, `l` in the weight window, and medium prime `p`, constructs
`New.AllPrimeSharpness.LargePrimeMidChartData D p l h_val P_real` directly from five 1-copy
series `g₅ : Fin 5 → MvPowerSeries D.Φ (valRingCp p)` and `δ : Fin 5 → ℂ_[p]` (`‖δ i‖ ≤ 1`)
whose rescaled product attains the character bound `p ^ (-∑ γ τ * l τ)` with `0 ≤ γ τ ≤ 1/(p-1)`
and `γ τ ≤ 1/(p*(p-1))` on `D.bPlaces`. Discharges `B := D.bPlaces`, `hl_diff`, `hl_hv`, `hl_lt`,
`F₀`, `hF₀`, and `P_real` unconditionally. -/
def LargePrimeMidChartData.of_fiveCopyCharacter {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {l : D.Φ → ℕ} (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    {h_val : ℝ} (h_val_nn : 0 ≤ h_val)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop}
    (h_oneCopy : ∀ g : Fin 12 → MvPowerSeries D.Φ (New.valRingCp p),
      P_real (fun b ↦ oneCopySeries (D := D) TM (g b)))
    {γ : D.Φ → ℝ} (hγ0 : ∀ τ, 0 ≤ γ τ) (hγ_le : ∀ τ, γ τ ≤ 1 / ((p : ℝ) - 1))
    (hγ_hv : ∀ τ ∈ D.bPlaces, γ τ ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)))
    (g₅ : Fin 5 → MvPowerSeries D.Φ (New.valRingCp p)) (δ : Fin 5 → ℂ_[p])
    (hδ : ∀ i, ‖δ i‖ ≤ 1)
    (hchar : (p : ℝ) ^ (-∑ τ : D.Φ, γ τ * (l τ : ℝ)) ≤
      ‖((∏ x : D.Φ × Unit,
          ((Finsupp.equivFunOnFinite.symm fun x : D.Φ × Unit ↦ l x.1) x).factorial : ℕ) : ℂ_[p]) *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun x : D.Φ × Unit ↦ l x.1)
          (∏ i : Fin 5, (oneCopySeries (D := D) TM (g₅ i)).rescale (fun _ ↦ δ i))‖) :
    New.AllPrimeSharpness.LargePrimeMidChartData D p l h_val P_real := by
  have hk_pos : (0 : ℝ) < (D.k : ℝ) := mod_cast D.k_pos
  have hb_pos : (0 : ℝ) < D.b := Real.exp_pos _
  have hN_ge : 6 * D.b / (D.k : ℝ) ≤ (D.lossFactorCount : ℝ) := Nat.le_ceil _
  have hH_le_N : D.x ^ 42 ≤ (D.lossFactorCount : ℝ) := by
    have h1 : D.x ^ 42 ≤ D.b / (D.k : ℝ) := D.le_of_hasLogBound
    have h6 : D.b / (D.k : ℝ) ≤ 6 * D.b / (D.k : ℝ) := by
      rw [mul_div_assoc]; nlinarith [div_nonneg hb_pos.le hk_pos.le]
    linarith
  have hN_le_natB : D.lossFactorCount ≤ D.natB := by
    have hk12 : (12 : ℝ) ≤ (D.k : ℝ) := D.le_of_hasLogBound
    have h6_le : 6 * D.b / (D.k : ℝ) ≤ D.b / 2 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
    have h1_le_b2 : (1 : ℝ) ≤ D.b / 2 := by
      have : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound; linarith
    have hN_le_b : (D.lossFactorCount : ℝ) ≤ D.b := by
      have hceil : (D.lossFactorCount : ℝ) < 6 * D.b / (D.k : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    exact_mod_cast (by rwa [← D.cast_natB] at hN_le_b : (D.lossFactorCount : ℝ) ≤ (D.natB : ℝ))
  have hl_diff : ∀ τ : D.Φ, l τ - D.lossFactorCount ≤ D.weight τ := fun τ ↦ by
    have hle : (l τ : ℝ) ≤ (D.weight τ : ℝ) + (D.lossFactorCount : ℝ) := by
      linarith [(hl τ).2, hH_le_N]
    have hnat : l τ ≤ D.weight τ + D.lossFactorCount := by exact_mod_cast hle
    omega
  have hl_hv : ∀ τ ∈ D.bPlaces, D.lossFactorCount ≤ l τ := fun τ hτ ↦ by
    have hwt : D.weight τ = D.natB := by rw [D.weight_eq, ite_eq_left hτ]
    have hlo : D.natB ≤ l τ := by exact_mod_cast (hwt ▸ (hl τ).1 : (D.natB : ℝ) ≤ l τ)
    exact hN_le_natB.trans hlo
  have hl_lt : ∀ τ : D.Φ, τ ∉ D.bPlaces → l τ ≤ D.lossFactorCount := fun τ hτ ↦ by
    have hwt : D.weight τ = D.offWeight := by rw [D.weight_eq, ite_eq_right hτ]; rfl
    have hoff_le : (D.offWeight : ℝ) ≤ D.b / (D.k : ℝ) := by
      rw [D.cast_offWeight]
      exact D.le_of_hasLogBound
    have hH_le : D.x ^ 42 ≤ D.b / (D.k : ℝ) := D.le_of_hasLogBound
    have hle : (l τ : ℝ) ≤ (D.lossFactorCount : ℝ) := by
      have h2 := (hl τ).2
      rw [hwt] at h2
      have h6 : 2 * (D.b / (D.k : ℝ)) ≤ 6 * D.b / (D.k : ℝ) := by
        rw [mul_div_assoc]; nlinarith [div_nonneg hb_pos.le hk_pos.le]
      linarith
    exact_mod_cast hle
  let g_all : Fin 12 → MvPowerSeries D.Φ (New.valRingCp p) := fun idx ↦
    if h1 : idx.val < 5 then g₅ ⟨idx.val, h1⟩ else actualUnitIntegralSeries TM hU0
  have h_real : P_real (fun idx : Fin 12 ↦
      if h1 : idx.val < 5 then oneCopySeries (D := D) TM (g₅ ⟨idx.val, h1⟩)
      else oneCopySeries (D := D) TM (actualUnitIntegralSeries TM hU0)) := by
    have hfun : (fun idx : Fin 12 ↦
        if h1 : idx.val < 5 then oneCopySeries (D := D) TM (g₅ ⟨idx.val, h1⟩)
        else oneCopySeries (D := D) TM (actualUnitIntegralSeries TM hU0)) =
        fun idx ↦ oneCopySeries (D := D) TM (g_all idx) := by
      funext idx; dsimp only [g_all]; split_ifs <;> rfl
    rw [hfun]
    exact h_oneCopy g_all
  exact
    { B := D.bPlaces
      F₀ := oneCopySeries (D := D) TM (actualUnitIntegralSeries TM hU0)
      hl_diff := hl_diff
      hl_hv := hl_hv
      hl_lt := hl_lt
      hF₀ := constantCoeff_oneCopySeries_actualUnit TM hU0
      h_cases := Or.inr (Or.inr ⟨h_val_nn, γ, hγ0, hγ_le, hγ_hv,
        Or.inr ⟨fun i ↦ oneCopySeries (D := D) TM (g₅ i), δ, hδ, h_real, hchar⟩⟩) }

/-- **Completely-split medium-prime constructor of `LargePrimeMidChartData` (`#1872`):**
specialises `LargePrimeMidChartData.of_fiveCopyCharacter` to `γ = 0`, constructing
`LargePrimeMidChartData D p l h_val P_real` directly from any 5-copy rescaled character product
attaining unit norm `1 ≤ ‖(∏ (l τ)!) * coeff lF (∏ (oneCopySeries TM (g₅ i)).rescale δ_i)‖`. -/
def LargePrimeMidChartData.of_splitCompletely_fiveCopyCharacter {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {l : D.Φ → ℕ} (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    {h_val : ℝ} (h_val_nn : 0 ≤ h_val)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop}
    (h_oneCopy : ∀ g : Fin 12 → MvPowerSeries D.Φ (New.valRingCp p),
      P_real (fun b ↦ oneCopySeries (D := D) TM (g b)))
    (g₅ : Fin 5 → MvPowerSeries D.Φ (New.valRingCp p)) (δ : Fin 5 → ℂ_[p])
    (hδ : ∀ i, ‖δ i‖ ≤ 1)
    (hchar : (1 : ℝ) ≤
      ‖((∏ x : D.Φ × Unit,
          ((Finsupp.equivFunOnFinite.symm fun x : D.Φ × Unit ↦ l x.1) x).factorial : ℕ) : ℂ_[p]) *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun x : D.Φ × Unit ↦ l x.1)
          (∏ i : Fin 5, (oneCopySeries (D := D) TM (g₅ i)).rescale (fun _ ↦ δ i))‖) :
    New.AllPrimeSharpness.LargePrimeMidChartData D p l h_val P_real :=
  LargePrimeMidChartData.of_fiveCopyCharacter hl h_val_nn hU0 h_oneCopy (γ := fun _ ↦ 0)
    (fun _ ↦ le_rfl)
    (fun _ ↦ by
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < p := mod_cast hp.out.one_lt; linarith
      positivity)
    (fun _ _ ↦ by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < p := mod_cast hp.out.one_lt; linarith
      positivity)
    g₅ δ hδ (by simpa using hchar)

end LargePrimeMidConstructors

end ERH.GeometricSuppliers

end
