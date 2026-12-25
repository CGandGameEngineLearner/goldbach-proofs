module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.Matrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ComapSubmodule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

theorem aLeB_8 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace GNonnegMonoGNonnegData
variable (φ : GNonnegMonoGNonnegData V)

theorem valueEqZero_222 (T : (∀ v, X v) → ℚ) : φ.val (tensorPower 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : tensorPower 0 U ≠ 0 := fun h => by
    simpa [tensorPower] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (tensorPower 0 U) ≤ φ.val (tensorPower 0 W) :=
    φ.mono (notForallProdEqZero (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [tensorPower]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem mulBoundInProof_107 {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : zMemRange c T n τ ≠ 0) : φ.val (zMemRange c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (finProdFinEquivInProof_2 c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [valueEqZero_222]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact valueNeZero_54 hz (by simp [tensorPower])

def LogCondition_17 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
    φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem LogCondition_17.addLeCard_3 (h : φ.LogCondition_17 T wt s C)
    (hR : PolynomialCondition R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ gNonneg wt fun v a => τ v a then zMemRange (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then tensorPower n T z else 0 := by
    rw [sumIdentity_146 (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, logLeFinrank (fun a => a) (z v) = fun a => (finProdFinEquivInProof (fun _ a => a) z v a : ℕ) := fun _ => rfl
      simp only [hU, sumIdentity_38 (c := fun _ a => a) wt hz, ite_apply, iteEqLeftEq _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, valueEqZero_70 _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.aevalEqRange (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.lamNeZero h0)
  · rw [addEqCard] at h1
    have h2 := φ.valueNonnegPolynomialLe hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem LogCondition_17.le (h : φ.LogCondition_17 T wt s C)
    (hR : PolynomialCondition R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine aLeB_8 (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : PolynomialCondition (tensorPower m R) (fun _ => m * w) (tensorPower (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : PolynomialCondition (tensorPower m R) (fun _ => m * w) (tensorPower m (tensorPower n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.finrankEqSubmodule m
    refine hp.rename (fun v => (matrixInProof_137 (X v) m n).symm) (fun z => by rw [← matrixIdentity_246]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← matrixEqSum_6]; simp).le
  have := h.addLeCard_3 hm (valueNeZero_8 h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem addDistinct_9 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ zMemRange (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, sumIdentity_38 wt (finProdFinEquivEq hz), mul_sum]
  refine add_le_add (φ.mulBoundInProof_107 h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem logCondition_18 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : φ.LogCondition_17 T wt (φ.sSupInProof_2 T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [sumIdentity_38 wt (finProdFinEquivEq hz)] using φ.mulBoundInProof_107 h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.addDistinct_9 T wt) ⟨n, τ, hn, h, rfl⟩)

theorem addLeMul_5 (hR : PolynomialCondition R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sSupInProof_2 T wt := (φ.logCondition_18 T wt).le hR h0

theorem addLeMul_3 (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = tensorPower n T fun v => f v (x v)) (hR0Impl : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sSupInProof_2 T wt :=
  φ.addLeMul_5 ((PolynomialCondition.reflImpl _ _).comapSubmodule f p hR hR0Impl hw) h0

theorem sBound_5 (h0 : T ≠ 0) (h : ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
    φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ ≤ n * s) : φ.sSupInProof_2 T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (valueNeZero_8 h0 1)
    refine ⟨_, 1, fun v => logLeFinrank (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← iteEqLeftEq (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.ArithmeticProofFramework.FlatRealization.PolynomialCondition.zMemRange {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {isUnitInProof : (∀ v, Y v) → ℝ} (h : PolynomialCondition (tensorPower n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U isUnitInProof) :
    PolynomialCondition (zMemRange c T n τ) (fun _ => gNonneg β τ) U isUnitInProof :=
  h.comapSubmodule (fun _ a => a) (fun v a => logLeFinrank (c v) a = τ v) (fun _ => iteEqLeftEq c T)
    (fun _ => valueEqZero_70 c T) fun _ hx => (sumIdentity_38 β hx).le

theorem LogCondition_17.sBound_5 {φ : GNonnegMonoGNonnegData V} (h : φ.LogCondition_17 T wt s C) (h0 : T ≠ 0) : φ.sSupInProof_2 T wt ≤ s :=
  φ.sBound_5 h0 fun _ _ hp => h.le ((PolynomialCondition.reflImpl _ _).zMemRange (fun _ a => a) wt) hp

end GNonnegMonoGNonnegData
end ArithmeticProofFramework.FlatRealization
