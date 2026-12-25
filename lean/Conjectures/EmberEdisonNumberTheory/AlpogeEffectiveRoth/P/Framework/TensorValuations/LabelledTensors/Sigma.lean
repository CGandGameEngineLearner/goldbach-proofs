module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.IntegralIdentity

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def sumMemSubmodule {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def sigmaInProof_3 (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem sumIdentity_60 (T : ∀ i, (∀ v, W i v) → ℚ) : sumMemSubmodule T = ∑ i, sigmaInProof_3 T i := by
  funext z
  simp only [sumMemSubmodule, sigmaInProof_3, Finset.sum_apply]

theorem diteEqLeftGt (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    sigmaInProof_3 T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem iIdentity_8 {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : sigmaInProof_3 T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra hvImpl
  exact h (dite_eq_right fun hallImpl => hvImpl (hallImpl v))

theorem rangeMembership_3 {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : sigmaInProof_3 T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := iIdentity_8 h v
  exact ⟨(z v).2, rfl⟩

theorem sumIdentitySumApplyGt [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    sumMemSubmodule T (fun v => ⟨i, x v⟩) = T i x := by
  rw [sumIdentity_60, Finset.sum_apply, Fintype.sum_eq_single i, diteEqLeftGt]
  intro j hj
  by_contra hNeInProof
  exact hj (iIdentity_8 hNeInProof (Classical.arbitrary V)).symm

theorem existsSumIdentitySumApply {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : sumMemSubmodule T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [sumIdentity_60, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using rangeMembership_3 hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem sumIdentity_127 [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    applyTensorMaps A (sumMemSubmodule T) = ∑ i, applyTensorMaps (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [sumIdentity_60, sumIdentity_29]
  refine sum_congr rfl fun i _ => ?_
  rw [sumIdentityGt A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => rangeMembership_3]
  simp only [diteEqLeftGt]

end ArithmeticProofFramework
