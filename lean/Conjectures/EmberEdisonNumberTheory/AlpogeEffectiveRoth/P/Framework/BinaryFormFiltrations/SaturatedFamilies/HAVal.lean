module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def analyticAtIdentity (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem iffIffSub_3 {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ analyticAtIdentity A := Iff.rfl
theorem hALe {A B : M.Sub Unit} (h : A ≤ B) : analyticAtIdentity A ≤ analyticAtIdentity B := fun _ hw => h hw

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def aevalIdentity_6 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def natDegreeBound (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem valueEqZero_552 {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem arithmeticActionEqSum_2 {e : ℕ} (f : Fin e → M.W) : arithmeticAction M.W (ev K e) f () = ∑ i, f i := by simp [arithmeticActionEqSum, ev]

theorem sumIdentity_305 {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem arithmeticActionEqSum_4 {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    arithmeticAction M.W (natDegreeBound K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by simp [arithmeticActionEqSum, natDegreeBound]

private theorem sumEqAdd_7 {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  have : ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem arithmeticActionEqAdd {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (arithmeticAction M.W (natDegreeBound K e) f) = co (j + 1) f := by
  simp only [co, arithmeticActionEqSum_4, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sumEqAdd_7 (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem fEqZero_13 {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : arithmeticAction M.W (natDegreeBound K e) f = 0) : f = 0 := by
  have tail : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (arithmeticActionEqSum_4 f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have : ∑ k : Fin (e + 1), (if (i : ℕ) ≤ k then f k else 0) =
      f i + ∑ k : Fin (e + 1), (if (i : ℕ) + 1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have : (k : ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def mvPowerSeries_2 (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  piSubspace (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (piSubspace fun j : Fin e => P (l - j)).comap (aevalIdentity_6 K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (mvPowerSeries_2 A A' P e l).map (ev K e)

variable {A A' P}
theorem subIff_18 {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (mvPowerSeries_2 A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ analyticAtIdentity (A i) ∧ f i ∈ analyticAtIdentity (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ analyticAtIdentity (P (l - j)) := by
  refine and_congr (iffEquivIdentity _ _) ((iffEquivIdentity _ _).trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [valueEqZero_552 hj]; exact zero_mem _

theorem valIffSum {e : ℕ} {l : ℤ} {y : M.W} : y ∈ analyticAtIdentity (Val A A' P e l) ↔ ∃ f ∈ (mvPowerSeries_2 A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (arithmeticActionEqSum_2 f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (arithmeticActionEqSum_2 f).trans h⟩⟩

theorem valBound (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := valIffSum.1 (iffIffSub_3.1 hy)
  have := (subIff_18.1 hf).2 0
  rwa [sumIdentity_305, h, Nat.cast_zero, sub_zero] at this

theorem botIdentity_22 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : mvPowerSeries_2 A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have : (fun _ => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (subIff_18.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem arithmeticActionMemSub {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (mvPowerSeries_2 A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    arithmeticAction M.W (natDegreeBound K e) f ∈ (mvPowerSeries_2 A A' P e (l - 1)).1 := by
  obtain ⟨h₁, h₂⟩ := subIff_18.1 hf
  refine subIff_18.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have : arithmeticAction M.W (natDegreeBound K e) f i = -∑ k : Fin (e + 1), if (i : ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, arithmeticActionEqSum_4, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, hALe (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [arithmeticActionEqSum_4]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [hALe (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [arithmeticActionEqAdd, show l - 1 - j = l - (j + 1 : ℕ) by push_cast; ring]
    exact h₂ (j + 1)

theorem addLeVal_2 (e : ℕ) (l : ℤ) :
    rank (mvPowerSeries_2 A A' P (e + 1) l) ≤ rank (Val A A' P (e + 1) l) + rank (mvPowerSeries_2 A A' P e (l - 1)) := by
  set Z : M.Sub (Fin (e + 1)) := mvPowerSeries_2 A A' P (e + 1) l ⊓ SubmoduleSystem.Sub.comap (ev K (e + 1)) ⊥ with hZImpl
  have zero : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (arithmeticActionEqSum_2 f).symm.trans (congrFun hf.2 ())
  have ker : Z ⊓ SubmoduleSystem.Sub.comap (natDegreeBound K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf => fEqZero_13 (zero f hf.1) hf.2
  have im : Z.map (natDegreeBound K e) ≤ mvPowerSeries_2 A A' P e (l - 1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact arithmeticActionMemSub hA hA' hf.1 (zero f hf)
  rw [rank_eq_rank_map_add_rank_inf_ker (ev K (e + 1)), ← hZImpl, rank_eq_rank_map_add_rank_inf_ker (natDegreeBound K e) Z, ker, FiniteMassSubmoduleSystem.rank_bot, add_zero]
  exact add_le_add le_rfl (powLePowLeftSuccLeSuccLe im)

theorem addLeRange {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    rank (mvPowerSeries_2 A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, rank (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => simp [botIdentity_22 h, FiniteMassSubmoduleSystem.rank_bot]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (addLeVal_2 hA hA' (e + t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l - 1 - s = l - (s + 1 : ℕ) by push_cast; ring]

end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
