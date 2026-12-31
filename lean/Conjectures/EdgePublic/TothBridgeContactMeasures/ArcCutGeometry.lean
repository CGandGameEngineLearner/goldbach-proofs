import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
import Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov
import Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw

open scoped BigOperators Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry

noncomputable section

private lemma pow_lenK_eq {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin k) :
    (π ^ lenK k π x) x = x := by
  rw [Equiv.Perm.coe_pow]
  exact iterate_lenK k π x

private lemma lenK_le_of_pow_eq {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin k)
    {r : ℕ} (hr0 : 0 < r) (hrk : r ≤ k) (heq : (π ^ r) x = x) :
    lenK k π x ≤ r := by
  have hmem : r ∈ (List.range (k + 1)).filter (fun j => decide (0 < j ∧ Nat.iterate (π : Fin k → Fin k) j x = x)) := by
    rw [List.mem_filter]; refine ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hr0, ?_⟩⟩
    rwa [← Equiv.Perm.coe_pow]
  have hs : ((List.range (k + 1)).filter (fun j => decide (0 < j ∧ Nat.iterate (π : Fin k → Fin k) j x = x))).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_range (n := k + 1))
  unfold lenK
  cases hF : (List.range (k + 1)).filter (fun j => decide (0 < j ∧ Nat.iterate (π : Fin k → Fin k) j x = x)) with
  | nil => rw [hF] at hmem; cases hmem
  | cons u tl =>
    simp only [List.headD_cons]; rw [hF] at hmem hs
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hs).1 _ htl).le

private lemma pow_mod_lenK {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin k) (a : ℕ) :
    (π ^ (a % lenK k π x)) x = (π ^ a) x := by
  set L := lenK k π x
  have hL : (π ^ L) x = x := pow_lenK_eq π x
  have hq : ∀ q : ℕ, (π ^ (L * q + a % L)) x = (π ^ (a % L)) x := fun q => by
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [mul_add, mul_one, add_right_comm, pow_add, Equiv.Perm.mul_apply, hL, ihq]
  have h1 := hq (a / L)
  rw [Nat.div_add_mod] at h1
  exact h1.symm

private lemma lenK_pow_eq {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin k) (t : ℕ) :
    lenK k π ((π ^ t) x) = lenK k π x := by
  set L := lenK k π x
  refine lenK_eq_of_period (lenK_pos k π x) ?_ ?_
  · rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, pow_lenK_eq]
  · intro j hj0 hjL heq
    rw [← Equiv.Perm.coe_pow] at heq
    have h1 : (π ^ t) ((π ^ j) x) = (π ^ t) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply]; exact heq
    have hle := lenK_le_of_pow_eq π x hj0 (hjL.le.trans (lenK_le k π x)) ((π ^ t).injective h1)
    omega

/-- Injectivity of `r ↦ (π ^ r) x` on `Finset.range m` whenever `m ≤ lenK k π x`. -/
lemma injOn_pow_range_of_le_lenK {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin k)
    (m : ℕ) (hm : m ≤ lenK k π x) :
    Set.InjOn (fun r => (π ^ r) x) (Finset.range m) := by
  have hlt_imp : ∀ a b : ℕ, a < b → b < m → (π ^ a) x = (π ^ b) x → False := fun a b hab hbm heq => by
    have hfix : (π ^ (b - a)) x = x := by
      have h1 : (π ^ a) ((π ^ (b - a)) x) = (π ^ a) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]; exact heq.symm
      exact (π ^ a).injective h1
    have hle := lenK_le_of_pow_eq π x (by omega) ((by omega : b - a ≤ lenK k π x).trans (lenK_le k π x)) hfix
    omega
  intro a ha b hb hab
  have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact False.elim (hlt_imp a b hlt hb' hab)
  · rfl
  · exact False.elim (hlt_imp b a hgt ha' hab.symm)

private lemma mem_cycleFinset_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x y : α) :
    y ∈ CyclicFourierFejer.cycleFinset σ x ↔ ∃ r : ℕ, (⇑σ)^[r] x = y := by
  unfold CyclicFourierFejer.cycleFinset
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    have hpos : 0 < CyclicFourierFejer.cycleLen σ x := CyclicFourierFejer.cycleLen_pos σ x
    refine ⟨r % CyclicFourierFejer.cycleLen σ x, Nat.mod_lt r hpos, ?_⟩
    exact Function.iterate_mod_minimalPeriod_eq

private lemma card_cycleFinset_eq_torusLen {d l : ℕ} (σ : Equiv.Perm (TorusModel.X d l)) (x : TorusModel.X d l) :
    (CyclicFourierFejer.cycleFinset σ x).card = TorusModel.len d l σ x := by
  rw [CyclicFourierFejer.card_cycleFinset]
  set p := CyclicFourierFejer.cycleLen σ x
  have hp_pos : 0 < p := CyclicFourierFejer.cycleLen_pos σ x
  have hp_fix : (⇑σ)^[p] x = x := CyclicFourierFejer.iterate_cycleLen σ x
  have hp_le_V : p ≤ TorusModel.V d l := by
    have h1 : (CyclicFourierFejer.cycleFinset σ x).card ≤ Fintype.card (TorusModel.X d l) := Finset.card_le_univ _
    have hcard : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
      simp [TorusModel.X, TorusModel.V, ZMod.card]
    rw [CyclicFourierFejer.card_cycleFinset, hcard] at h1; exact h1
  have hp_min : ∀ r, 0 < r → r < p → (⇑σ)^[r] x ≠ x := fun r hr0 hrp heq => by
    have hdiv : p ∣ r := Function.IsPeriodicPt.minimalPeriod_dvd heq
    have := Nat.le_of_dvd hr0 hdiv; omega
  have hmem : p ∈ (List.range (TorusModel.V d l + 1)).filter (fun j => decide (0 < j ∧ (⇑σ)^[j] x = x)) := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hp_pos, hp_fix⟩⟩
  have hs : ((List.range (TorusModel.V d l + 1)).filter (fun j => decide (0 < j ∧ (⇑σ)^[j] x = x))).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_range (n := TorusModel.V d l + 1))
  unfold TorusModel.len
  cases hF : (List.range (TorusModel.V d l + 1)).filter (fun j => decide (0 < j ∧ (⇑σ)^[j] x = x)) with
  | nil => rw [hF] at hmem; cases hmem
  | cons u tl =>
    simp only [List.headD_cons]
    have hu : u ∈ (List.range (TorusModel.V d l + 1)).filter (fun j => decide (0 < j ∧ (⇑σ)^[j] x = x)) := by
      rw [hF]; exact List.mem_cons_self
    have hu_spec := of_decide_eq_true (List.mem_filter.mp hu).2
    have hule : u ≤ p := by
      rw [hF] at hmem hs
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hs).1 _ htl).le
    by_contra hne
    exact hp_min u hu_spec.1 (lt_of_le_of_ne hule (Ne.symm hne)) hu_spec.2

section RightRewireInvariance

private lemma iterate_mul_liftPerm_eq {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k))
    (i : Fin k) (m : ℕ) (hm : 1 ≤ m)
    (havoid : ∀ r, 1 ≤ r → r < m → ∀ j : Fin k, (⇑σ)^[r] (T (τ i)) ≠ T j) :
    (⇑(σ * BoxReconnectQ25.liftPerm T hT τ))^[m] (T i) = (⇑σ)^[m] (T (τ i)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  rw [add_comm] at havoid ⊢
  induction r with
  | zero =>
    simp only [zero_add, Function.iterate_one, Equiv.Perm.mul_apply]
    rw [BoxReconnectQ25.liftPerm_apply_mem hT τ i]
  | succ r ih =>
    have hprev : (⇑(σ * BoxReconnectQ25.liftPerm T hT τ))^[r + 1] (T i) = (⇑σ)^[r + 1] (T (τ i)) :=
      ih (fun t ht1 ht2 => havoid t ht1 (by omega))
    rw [Function.iterate_succ_apply' (⇑(σ * BoxReconnectQ25.liftPerm T hT τ)) (r + 1) (T i),
      Function.iterate_succ_apply' (⇑σ) (r + 1) (T (τ i)), hprev, Equiv.Perm.mul_apply]
    have hnot : ∀ j : Fin k, T j ≠ (⇑σ)^[r + 1] (T (τ i)) := fun j h =>
      havoid (r + 1) (by omega) (by omega) j h.symm
    rw [BoxReconnectQ25.liftPerm_apply_not_mem hT τ hnot]

lemma outLen_mul_liftPerm {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k)) (i : Fin k) :
    CutSegmentQ26.outLen d l (σ * BoxReconnectQ25.liftPerm T hT τ) T i =
      CutSegmentQ26.outLen d l σ T (τ i) := by
  set σ' := σ * BoxReconnectQ25.liftPerm T hT τ
  set L := CutSegmentQ26.outLen d l σ T (τ i)
  have hspec := CutSegmentQ26.outLen_spec σ T (τ i)
  have hL_pos : 0 < L := hspec.1
  have hL_hit : ∃ j : Fin k, (⇑σ)^[L] (T (τ i)) = T j := hspec.2.2.1
  have hL_min : ∀ r, 0 < r → r < L → ∀ j : Fin k, (⇑σ)^[r] (T (τ i)) ≠ T j := hspec.2.2.2
  have hspec' := CutSegmentQ26.outLen_spec σ' T i
  set L' := CutSegmentQ26.outLen d l σ' T i
  apply le_antisymm
  · by_contra hgt
    have hLt : L < L' := not_le.mp hgt
    have hhit' : (⇑σ')^[L] (T i) = (⇑σ)^[L] (T (τ i)) :=
      iterate_mul_liftPerm_eq σ T hT τ i L hspec.1 (fun r hr1 hr2 => hL_min r hr1 hr2)
    rcases hL_hit with ⟨j, hj⟩
    exact hspec'.2.2.2 L hL_pos hLt j (hhit'.trans hj)
  · by_contra hgt
    have hLt : L' < L := not_le.mp hgt
    have hhit' : (⇑σ')^[L'] (T i) = (⇑σ)^[L'] (T (τ i)) :=
      iterate_mul_liftPerm_eq σ T hT τ i L' hspec'.1 (fun r hr1 hr2 => hL_min r hr1 (lt_trans hr2 hLt))
    rcases hspec'.2.2.1 with ⟨j, hj⟩
    exact hL_min L' hspec'.1 hLt j (hhit'.symm.trans hj)

lemma segPerm_mul_liftPerm {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k)) :
    CutSegmentQ26.segPerm (σ * BoxReconnectQ25.liftPerm T hT τ) T hT =
      CutSegmentQ26.segPerm σ T hT * τ := by
  apply Equiv.ext; intro i
  apply hT
  have h1 := CutSegmentQ26.segPerm_spec (σ * BoxReconnectQ25.liftPerm T hT τ) T hT i
  have h2 := CutSegmentQ26.segPerm_spec σ T hT (τ i)
  rw [outLen_mul_liftPerm] at h1
  have hspec := CutSegmentQ26.outLen_spec σ T (τ i)
  have heq := iterate_mul_liftPerm_eq σ T hT τ i (CutSegmentQ26.outLen d l σ T (τ i)) hspec.1
    (fun r hr1 hr2 => hspec.2.2.2 r hr1 hr2)
  rw [heq] at h1
  simpa [Equiv.Perm.mul_apply] using h1.symm.trans h2

lemma inLen_mul_liftPerm {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    CutSegmentQ26.inLen (σ * BoxReconnectQ25.liftPerm T hT τ) T hT j =
      CutSegmentQ26.inLen σ T hT j := by
  unfold CutSegmentQ26.inLen
  rw [segPerm_mul_liftPerm, outLen_mul_liftPerm]
  simp [Equiv.Perm.mul_apply]

lemma inArc_mul_liftPerm {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    CutSegmentQ26.inArc (σ * BoxReconnectQ25.liftPerm T hT τ) T hT j =
      CutSegmentQ26.inArc σ T hT j := by
  unfold CutSegmentQ26.inArc
  rw [inLen_mul_liftPerm, segPerm_mul_liftPerm]
  refine Finset.image_congr fun m hm => ?_
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
  have hspec := CutSegmentQ26.outLen_spec σ T ((CutSegmentQ26.segPerm σ T hT)⁻¹ j)
  have heq := iterate_mul_liftPerm_eq σ T hT τ ((CutSegmentQ26.segPerm σ T hT * τ)⁻¹ j) m hm1
    (fun r hr1 hr2 i h => by
      have harg : τ ((CutSegmentQ26.segPerm σ T hT * τ)⁻¹ j) = (CutSegmentQ26.segPerm σ T hT)⁻¹ j := by
        simp [Equiv.Perm.mul_apply]
      rw [harg] at h
      exact hspec.2.2.2 r hr1 (lt_of_lt_of_le hr2 hm2) i h)
  rw [heq]
  have harg : τ ((CutSegmentQ26.segPerm σ T hT * τ)⁻¹ j) = (CutSegmentQ26.segPerm σ T hT)⁻¹ j := by
    simp [Equiv.Perm.mul_apply]
  rw [harg]

lemma segWeight_mul_liftPerm {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    CutSegmentQ26.segWeight (σ * BoxReconnectQ25.liftPerm T hT τ) T hT j =
      CutSegmentQ26.segWeight σ T hT j := by
  unfold CutSegmentQ26.segWeight; rw [inLen_mul_liftPerm]

lemma cutMass_mul_liftPerm {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k)) :
    CutSegmentQ26.cutMass (σ * BoxReconnectQ25.liftPerm T hT τ) T hT =
      CutSegmentQ26.cutMass σ T hT := by
  unfold CutSegmentQ26.cutMass; simp_rw [segWeight_mul_liftPerm]

lemma maxUncut_mul_liftPerm {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k)) :
    CutSegmentQ26.maxUncut (σ * BoxReconnectQ25.liftPerm T hT τ) T =
      CutSegmentQ26.maxUncut σ T := by
  set σ' := σ * BoxReconnectQ25.liftPerm T hT τ
  have hbi := CutSegmentQ26.biUnion_inArc_eq σ T hT
  have hbi' := CutSegmentQ26.biUnion_inArc_eq σ' T hT
  have hin : CutSegmentQ26.inArc σ' T hT = CutSegmentQ26.inArc σ T hT := funext (inArc_mul_liftPerm σ T hT τ)
  rw [hin] at hbi'
  have huncut_set : (Finset.univ.filter (fun v : TorusModel.X d l => ∀ j : Fin k, T j ∉ CyclicFourierFejer.cycleFinset σ' v)) =
      Finset.univ.filter (fun v : TorusModel.X d l => ∀ j : Fin k, T j ∉ CyclicFourierFejer.cycleFinset σ v) := by
    ext v
    have hv : (∃ j : Fin k, T j ∈ CyclicFourierFejer.cycleFinset σ' v) ↔
        (∃ j : Fin k, T j ∈ CyclicFourierFejer.cycleFinset σ v) := by
      have h1 : v ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT) ↔
          ∃ j : Fin k, T j ∈ CyclicFourierFejer.cycleFinset σ' v := by
        rw [hbi']; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 : v ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT) ↔
          ∃ j : Fin k, T j ∈ CyclicFourierFejer.cycleFinset σ v := by
        rw [hbi]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1.symm.trans h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j hj; exact absurd (hv.mpr ⟨j, hj⟩) (by push Not; exact h)
    · intro h j hj; exact absurd (hv.mp ⟨j, hj⟩) (by push Not; exact h)
  have hlen_eq : ∀ v ∈ Finset.univ.filter (fun v : TorusModel.X d l => ∀ j : Fin k, T j ∉ CyclicFourierFejer.cycleFinset σ v),
      TorusModel.len d l σ' v = TorusModel.len d l σ v := by
    intro v hv
    have hnot : ∀ r : ℕ, ∀ j : Fin k, T j ≠ (⇑σ)^[r] v := fun r j heq => by
      have hv' := (Finset.mem_filter.mp hv).2 j
      have hmem : (⇑σ)^[r] v ∈ CyclicFourierFejer.cycleFinset σ v :=
        (mem_cycleFinset_iff σ v _).mpr ⟨r, rfl⟩
      rw [← heq] at hmem; exact hv' hmem
    have hiter : ∀ r : ℕ, (⇑σ')^[r] v = (⇑σ)^[r] v := fun r => by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Equiv.Perm.mul_apply]
        rw [BoxReconnectQ25.liftPerm_apply_not_mem hT τ (hnot r)]
    unfold TorusModel.len
    congr 1; refine List.filter_congr fun j _ => ?_; rw [hiter j]
  unfold CutSegmentQ26.maxUncut
  congr 1
  rw [huncut_set]
  exact congrArg Nat.cast (Finset.sup_congr rfl hlen_eq)

end RightRewireInvariance

section CutArcDecomposition

/-- On an uncut cycle, `|arcP σ x n| ≤ maxUncut σ T * V`. -/
lemma card_arcP_le_maxUncut {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (x : TorusModel.X d l) (n : ℕ)
    (hn : n ≤ TorusModel.len d l σ x)
    (huncut : ∀ j : Fin k, T j ∉ CyclicFourierFejer.cycleFinset σ x) :
    ((arcP d l σ x n).card : ℝ) / (TorusModel.V d l : ℝ) ≤ CutSegmentQ26.maxUncut σ T := by
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  unfold CutSegmentQ26.maxUncut
  refine div_le_div_of_nonneg_right ?_ hV_pos.le
  have h1 : (arcP d l σ x n).card ≤ n := (Finset.card_image_le).trans_eq (Finset.card_range n)
  have h2 : TorusModel.len d l σ x ≤
      ({v : TorusModel.X d l | ∀ j : Fin k, T j ∉ CyclicFourierFejer.cycleFinset σ v} : Finset _).sup
        (fun v => TorusModel.len d l σ v) :=
    Finset.le_sup (f := fun v => TorusModel.len d l σ v) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, huncut⟩)
  exact_mod_cast (h1.trans hn).trans h2

/-- Iterating `σ` by the sum of `inLen` over `m` steps of `segPerm` lands on `T ((segPerm^m) i)`. -/
private lemma iterate_sum_inLen {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (i : Fin k) (m : ℕ) :
    let π := CutSegmentQ26.segPerm σ T hT
    (⇑σ)^[∑ r ∈ Finset.range m, CutSegmentQ26.inLen σ T hT ((π ^ (r + 1)) i)] (T i) = T ((π ^ m) i) := by
  intro π
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_comm, Function.iterate_add_apply, ih]
    have hin : CutSegmentQ26.inLen σ T hT ((π ^ (m + 1)) i) =
        CutSegmentQ26.outLen d l σ T ((π ^ m) i) := by
      unfold CutSegmentQ26.inLen
      have : π⁻¹ ((π ^ (m + 1)) i) = (π ^ m) i := by
        rw [pow_succ', Equiv.Perm.mul_apply]; simp
      rw [this]
    rw [hin, CutSegmentQ26.segPerm_spec σ T hT ((π ^ m) i), pow_succ', Equiv.Perm.mul_apply]

/-- Sum of `inLen` over one full cycle of `segPerm` equals `len d l σ (T i)`. -/
private lemma sum_inLen_cycle_eq_len {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (i : Fin k) :
    let π := CutSegmentQ26.segPerm σ T hT
    (∑ r ∈ Finset.range (lenK k π i), CutSegmentQ26.inLen σ T hT ((π ^ r) i)) =
      TorusModel.len d l σ (T i) := by
  intro π
  set L := lenK k π i
  have hL_pos : 0 < L := lenK_pos k π i
  have hL_pow : (π ^ L) i = i := pow_lenK_eq π i
  let S : Finset (Fin k) := (Finset.range L).image (fun r => (π ^ r) i)
  have hS_inj : Set.InjOn (fun r => (π ^ r) i) (Finset.range L) := injOn_pow_range_of_le_lenK π i L le_rfl
  have hcyc_eq : S.biUnion (CutSegmentQ26.inArc σ T hT) = CyclicFourierFejer.cycleFinset σ (T i) := by
    ext v
    simp only [Finset.mem_biUnion, S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨r, _, rfl⟩, hv⟩
      rcases Finset.mem_image.mp hv with ⟨m, _, rfl⟩
      have hsame1 : CyclicFourierFejer.cycleFinset σ ((⇑σ)^[m] (T (π⁻¹ ((π ^ r) i)))) =
          CyclicFourierFejer.cycleFinset σ (T (π⁻¹ ((π ^ r) i))) :=
        CyclicFourierFejer.cycleFinset_eq_of_mem σ ((mem_cycleFinset_iff σ _ _).mpr ⟨m, rfl⟩)
      have hpi_pow : ∀ t : ℕ, T ((π ^ t) i) ∈ CyclicFourierFejer.cycleFinset σ (T i) := fun t =>
        (mem_cycleFinset_iff σ _ _).mpr ⟨∑ u ∈ Finset.range t, CutSegmentQ26.inLen σ T hT ((π ^ (u + 1)) i), iterate_sum_inLen σ T hT i t⟩
      have hinv_pow : π⁻¹ ((π ^ r) i) = (π ^ (L - 1 + r)) i := by
        apply π.injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
          ← Equiv.Perm.mul_apply, ← pow_succ', show L - 1 + r + 1 = r + L by omega,
          pow_add, Equiv.Perm.mul_apply, hL_pow]
      have hmem0 : T (π⁻¹ ((π ^ r) i)) ∈ CyclicFourierFejer.cycleFinset σ (T i) := by
        rw [hinv_pow]; exact hpi_pow (L - 1 + r)
      have hsame2 := CyclicFourierFejer.cycleFinset_eq_of_mem σ hmem0
      rw [← hsame2, ← hsame1]; exact (mem_cycleFinset_iff σ _ _).mpr ⟨0, rfl⟩
    · intro hv
      have hbi := CutSegmentQ26.biUnion_inArc_eq σ T hT
      have hv_in : v ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT) := by
        rw [hbi, Finset.mem_filter]; refine ⟨Finset.mem_univ v, i, ?_⟩
        rw [CyclicFourierFejer.cycleFinset_eq_of_mem σ hv]; exact (mem_cycleFinset_iff σ _ _).mpr ⟨0, rfl⟩
      rcases Finset.mem_biUnion.mp hv_in with ⟨j, _, hvj⟩
      have hTj_mem : T j ∈ CyclicFourierFejer.cycleFinset σ (T i) := by
        rw [← CyclicFourierFejer.cycleFinset_eq_of_mem σ hv]
        rcases Finset.mem_image.mp hvj with ⟨m, hm, rfl⟩
        have h1 : (⇑σ)^[CutSegmentQ26.inLen σ T hT j - m] ((⇑σ)^[m] (T (π⁻¹ j))) = T j := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Finset.mem_Icc.mp hm).2]
          exact CutSegmentQ26.iterate_inLen_eq σ T hT j
        exact (mem_cycleFinset_iff σ _ _).mpr ⟨_, h1⟩
      rcases (mem_cycleFinset_iff σ (T i) (T j)).mp hTj_mem with ⟨N, hN⟩
      have hex_r : ∃ r : ℕ, (π ^ r) i = j := by
        have hgen : ∀ M : ℕ, ∀ i₀ : Fin k, (⇑σ)^[M] (T i₀) = T j → ∃ r : ℕ, (π ^ r) i₀ = j := by
          intro M
          induction M using Nat.strongRecOn with
          | ind M ih =>
            intro i₀ hM
            by_cases hM0 : M = 0
            · subst hM0; exact ⟨0, by simpa using hT hM⟩
            · have hspec := CutSegmentQ26.outLen_spec σ T i₀
              have hle : CutSegmentQ26.outLen d l σ T i₀ ≤ M := by
                by_contra hgt
                exact hspec.2.2.2 M (Nat.pos_of_ne_zero hM0) (not_le.mp hgt) j hM
              have hstep : (⇑σ)^[M - CutSegmentQ26.outLen d l σ T i₀] (T (π i₀)) = T j := by
                rw [← CutSegmentQ26.segPerm_spec σ T hT i₀, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
                exact hM
              obtain ⟨r, hr⟩ := ih (M - CutSegmentQ26.outLen d l σ T i₀) (by have := hspec.1; omega) (π i₀) hstep
              exact ⟨r + 1, by rw [pow_succ, Equiv.Perm.mul_apply]; exact hr⟩
        exact hgen N i hN
      rcases hex_r with ⟨r, rfl⟩
      exact ⟨(π ^ r) i, ⟨r % L, Nat.mod_lt r hL_pos, pow_mod_lenK π i r⟩, hvj⟩
  have hcard := congrArg Finset.card hcyc_eq
  rw [card_cycleFinset_eq_torusLen, Finset.card_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint σ T hT hab)] at hcard
  simp_rw [CutSegmentQ26.card_inArc] at hcard
  rw [Finset.sum_image hS_inj] at hcard
  exact hcard

/-- Any orbit arc `arcP σ x n` (`n ≤ len σ x`) on a cut cycle is sandwiched between a `segPerm`-arc
    union `A' = S.biUnion (inArc σ T hT)` and `A' ∪ inArc j₁ ∪ inArc j₂`! -/
lemma cut_arc_sandwich {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (x : TorusModel.X d l) (n : ℕ) (hn : n ≤ TorusModel.len d l σ x)
    (hcut : ∃ j : Fin k, T j ∈ CyclicFourierFejer.cycleFinset σ x) :
    let π := CutSegmentQ26.segPerm σ T hT
    ∃ (i₀ : Fin k) (m : ℕ) (j₁ j₂ : Fin k),
      m ≤ lenK k π i₀ ∧
      let S := (Finset.range m).image (fun r => (π ^ r) i₀)
      let A' := S.biUnion (CutSegmentQ26.inArc σ T hT)
      A' ⊆ arcP d l σ x n ∧
      arcP d l σ x n \ A' ⊆ CutSegmentQ26.inArc σ T hT j₁ ∪ CutSegmentQ26.inArc σ T hT j₂ := by
  intro π
  -- Locate `j₁` with `x ∈ inArc j₁`:
  have hx_mem : x ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT) := by
    rw [CutSegmentQ26.biUnion_inArc_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcut⟩
  rcases Finset.mem_biUnion.mp hx_mem with ⟨j₁, _, hxj1⟩
  rcases Finset.mem_image.mp hxj1 with ⟨p, hp, hpx⟩
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hp2⟩
  -- Remaining distance from `x` to `T j₁` is `d₁ = inLen j₁ - p`:
  set d₁ : ℕ := CutSegmentQ26.inLen σ T hT j₁ - p
  have hd1_hit : (⇑σ)^[d₁] x = T j₁ := by
    rw [← hpx, ← Function.iterate_add_apply, Nat.sub_add_cancel hp2]
    exact CutSegmentQ26.iterate_inLen_eq σ T hT j₁
  -- Case 1: `n ≤ d₁ + 1` → the entire `arcP σ x n` lies inside `inArc j₁`!
  by_cases hshort : n ≤ d₁ + 1
  · refine ⟨j₁, 0, j₁, j₁, Nat.zero_le _, by simp, fun v hv => ?_⟩
    rcases Finset.mem_sdiff.mp hv with ⟨hvA, _⟩
    rcases Finset.mem_image.mp hvA with ⟨t, ht, rfl⟩
    have ht_lt : t < n := Finset.mem_range.mp ht
    refine Finset.mem_union_left _ ?_
    unfold CutSegmentQ26.inArc
    refine Finset.mem_image.mpr ⟨p + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [add_comm, Function.iterate_add_apply, hpx]
  · -- Case 2: `d₁ + 1 < n`: after `d₁ + 1` steps we are at `σ (T j₁)`, starting `inArc (π j₁)`!
    let i₀ := π j₁
    set L := lenK k π i₀
    let rem := n - (d₁ + 1)
    let cum (m : ℕ) : ℕ := ∑ r ∈ Finset.range m, CutSegmentQ26.inLen σ T hT ((π ^ r) i₀)
    -- Choose maximal `m ≤ L` with `cum m ≤ rem`:
    let goodM := (Finset.range (L + 1)).filter (fun m => cum m ≤ rem)
    have hgood_ne : goodM.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos L), by simp [cum]⟩⟩
    let m := goodM.max' hgood_ne
    have hm_mem : m ∈ goodM := Finset.max'_mem goodM hgood_ne
    have hm_le_L : m ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hm_cum : cum m ≤ rem := (Finset.mem_filter.mp hm_mem).2
    let j₂ := (π ^ m) i₀
    refine ⟨i₀, m, j₁, j₂, hm_le_L, ?_, ?_⟩
    · -- Every vertex in `S.biUnion inArc` lies in `arcP σ x n`:
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨j, hjS, hvj⟩
      rcases Finset.mem_image.mp hjS with ⟨r, hr, rfl⟩
      have hr_lt : r < m := Finset.mem_range.mp hr
      rcases Finset.mem_image.mp hvj with ⟨q, hq, rfl⟩
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hq2⟩
      have harg : π⁻¹ ((π ^ r) i₀) = (π ^ r) j₁ := by
        apply π.injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
          show i₀ = π j₁ from rfl, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
      rw [harg]
      -- `(⇑σ)^[d₁ + cum r + q] x = (⇑σ)^[q] (T ((π ^ r) j₁))`!
      have hstep : (⇑σ)^[d₁ + cum r + q] x = (⇑σ)^[q] (T ((π ^ r) j₁)) := by
        rw [show d₁ + cum r + q = (q + cum r) + d₁ by omega, Function.iterate_add_apply, hd1_hit,
          Function.iterate_add_apply]
        congr 1
        have hcum_eq : cum r = ∑ u ∈ Finset.range r, CutSegmentQ26.inLen σ T hT ((π ^ (u + 1)) j₁) := by
          dsimp only [cum]; refine Finset.sum_congr rfl fun u _ => ?_
          congr 1
        rw [hcum_eq]
        exact iterate_sum_inLen σ T hT j₁ r
      have hcum_le : cum r + CutSegmentQ26.inLen σ T hT ((π ^ r) i₀) ≤ cum m := by
        have h1 : cum (r + 1) ≤ cum m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hr_lt)) (fun _ _ _ => Nat.zero_le _)
        rwa [show cum (r + 1) = cum r + CutSegmentQ26.inLen σ T hT ((π ^ r) i₀) from Finset.sum_range_succ _ r] at h1
      have hidx_lt : d₁ + cum r + q < n := by omega
      exact Finset.mem_image.mpr ⟨d₁ + cum r + q, Finset.mem_range.mpr hidx_lt, hstep⟩
    · -- Every vertex in `arcP σ x n \ A'` lies in `inArc j₁ ∪ inArc j₂`:
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvA, hvNot⟩
      rcases Finset.mem_image.mp hvA with ⟨t, ht, rfl⟩
      have ht_lt : t < n := Finset.mem_range.mp ht
      by_cases ht1 : t ≤ d₁
      · refine Finset.mem_union_left _ ?_
        unfold CutSegmentQ26.inArc
        refine Finset.mem_image.mpr ⟨p + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [add_comm, Function.iterate_add_apply, hpx]
      · -- `d₁ < t < n`, so `1 ≤ t - d₁ ≤ rem`!
        set u := t - d₁
        have hu_pos : 1 ≤ u := by omega
        have hu_le : u ≤ rem + 1 := by omega
        -- Check whether `u ≤ cum m` (in which case `(⇑σ)^[t] x ∈ A'`, contradicting `hvNot`!) or `u > cum m`:
        by_cases hu_in : u ≤ cum m
        · exfalso; apply hvNot
          -- Find the unique `r < m` with `cum r < u ≤ cum (r + 1)`:
          let R := (Finset.range m).filter (fun r => cum r < u)
          have hR_ne : R.Nonempty := by
            have hm_pos : 0 < m := by
              by_contra hm0; have hmEq : m = 0 := by omega
              rw [hmEq] at hu_in; simp [cum] at hu_in; omega
            exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, by simp [cum]; omega⟩⟩
          let r := R.max' hR_ne
          have hr_mem := Finset.max'_mem R hR_ne
          have hr_lt : r < m := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
          have hr_lo : cum r < u := (Finset.mem_filter.mp hr_mem).2
          have hr_hi : u ≤ cum (r + 1) := by
            by_cases hlast : r + 1 = m
            · rwa [hlast]
            · by_contra hgt
              have hmem' : r + 1 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_le.mp hgt⟩
              have := Finset.le_max' R (r + 1) hmem'; omega
          refine Finset.mem_biUnion.mpr ⟨(π ^ r) i₀, Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt, rfl⟩, ?_⟩
          unfold CutSegmentQ26.inArc
          have hq_le : u - cum r ≤ CutSegmentQ26.inLen σ T hT ((π ^ r) i₀) := by
            have hsucc : cum (r + 1) = cum r + CutSegmentQ26.inLen σ T hT ((π ^ r) i₀) := Finset.sum_range_succ _ r
            omega
          refine Finset.mem_image.mpr ⟨u - cum r, Finset.mem_Icc.mpr ⟨by omega, hq_le⟩, ?_⟩
          have harg : π⁻¹ ((π ^ r) i₀) = (π ^ r) j₁ := by
            apply π.injective
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
              show i₀ = π j₁ from rfl, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
          rw [harg]
          have hcum_eq : cum r = ∑ w ∈ Finset.range r, CutSegmentQ26.inLen σ T hT ((π ^ (w + 1)) j₁) := by
            dsimp only [cum]; refine Finset.sum_congr rfl fun w _ => ?_
            congr 1
          rw [← iterate_sum_inLen σ T hT j₁ r, ← hcum_eq, ← hd1_hit,
            ← Function.iterate_add_apply, ← Function.iterate_add_apply]
          congr 1; omega
        · -- `cum m < u`: then `u - cum m ≤ inLen j₂`, so `(⇑σ)^[t] x ∈ inArc j₂`!
          refine Finset.mem_union_right _ ?_
          have hq_le : u - cum m ≤ CutSegmentQ26.inLen σ T hT j₂ := by
            by_cases hmL : m = L
            · -- If `m = L`, `cum L = len σ (T i₀) = len σ x ≥ n > d₁ + u`, contradiction!
              have hlen_x : TorusModel.len d l σ x = TorusModel.len d l σ (T i₀) := by
                have hsame : CyclicFourierFejer.cycleFinset σ x = CyclicFourierFejer.cycleFinset σ (T i₀) := by
                  have h1 : T j₁ ∈ CyclicFourierFejer.cycleFinset σ x :=
                    (mem_cycleFinset_iff σ _ _).mpr ⟨d₁, hd1_hit⟩
                  have h2 : T i₀ ∈ CyclicFourierFejer.cycleFinset σ (T j₁) :=
                    (mem_cycleFinset_iff σ _ _).mpr ⟨CutSegmentQ26.outLen d l σ T j₁, CutSegmentQ26.segPerm_spec σ T hT j₁⟩
                  exact (CyclicFourierFejer.cycleFinset_eq_of_mem σ h1).symm.trans (CyclicFourierFejer.cycleFinset_eq_of_mem σ h2).symm
                have hc := congrArg Finset.card hsame
                rwa [card_cycleFinset_eq_torusLen, card_cycleFinset_eq_torusLen] at hc
              have hcumL : cum L = TorusModel.len d l σ (T i₀) := sum_inLen_cycle_eq_len σ T hT i₀
              rw [hmL, hcumL, ← hlen_x] at hu_in; omega
            · -- `m < L`, so by maximality of `m`, `rem < cum (m + 1) = cum m + inLen j₂`!
              have hnot : m + 1 ∉ goodM := fun hmem => by
                have := Finset.le_max' goodM (m + 1) hmem; omega
              have hgt : rem < cum (m + 1) := by
                by_contra hle
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp hle⟩)
              have hsucc : cum (m + 1) = cum m + CutSegmentQ26.inLen σ T hT j₂ := Finset.sum_range_succ _ m
              omega
          unfold CutSegmentQ26.inArc
          refine Finset.mem_image.mpr ⟨u - cum m, Finset.mem_Icc.mpr ⟨by omega, hq_le⟩, ?_⟩
          have harg : π⁻¹ j₂ = (π ^ m) j₁ := by
            apply π.injective
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
              show j₂ = (π ^ m) (π j₁) from rfl, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
          rw [harg]
          have hcum_eq : cum m = ∑ w ∈ Finset.range m, CutSegmentQ26.inLen σ T hT ((π ^ (w + 1)) j₁) := by
            dsimp only [cum]; refine Finset.sum_congr rfl fun w _ => ?_
            congr 1
          rw [← iterate_sum_inLen σ T hT j₁ m, ← hcum_eq, ← hd1_hit,
            ← Function.iterate_add_apply, ← Function.iterate_add_apply]
          congr 1; omega

end CutArcDecomposition

section CycleArcIntersection

/-- On `Fin k`, the sum of any `δ` over the intersection of two cycle arcs of `π` is bounded by `2 * M1`. -/
lemma abs_sum_inter_cycle_arcs_le {k : ℕ} (π : Equiv.Perm (Fin k)) (δ : Fin k → ℝ)
    (i₁ i₂ : Fin k) (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ lenK k π i₁) (hm₂ : m₂ ≤ lenK k π i₂) :
    let S₁ := (Finset.range m₁).image (fun r => (π ^ r) i₁)
    let S₂ := (Finset.range m₂).image (fun r => (π ^ r) i₂)
    let M1 : ℝ :=
      sSup {v : ℝ | ∃ (x : Fin k) (m : ℕ), m ≤ lenK k π x ∧ v = |∑ r ∈ Finset.range m, δ ((π ^ r) x)|}
    |∑ j ∈ S₁ ∩ S₂, δ j| ≤ 2 * M1 := by
  intro S₁ S₂ M1
  have hM1_bdd : BddAbove {v : ℝ | ∃ (x : Fin k) (m : ℕ), m ≤ lenK k π x ∧ v = |∑ r ∈ Finset.range m, δ ((π ^ r) x)|} := by
    refine ⟨∑ j : Fin k, |δ j|, ?_⟩
    rintro v ⟨x, m, hm, rfl⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_image (f := fun j => |δ j|) (g := fun r => (π ^ r) x) (injOn_pow_range_of_le_lenK π x m hm)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
  have hM1_ge : ∀ (x : Fin k) (m : ℕ), m ≤ lenK k π x → |∑ r ∈ Finset.range m, δ ((π ^ r) x)| ≤ M1 :=
    fun x m hm => le_csSup hM1_bdd ⟨x, m, hm, rfl⟩
  have hM1_nn : 0 ≤ M1 := by
    have := hM1_ge i₁ 0 (Nat.zero_le _); simpa using this
  by_cases hempty : (S₁ ∩ S₂) = ∅
  · rw [hempty, Finset.sum_empty, abs_zero]; linarith
  · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
    rcases Finset.mem_image.mp hz1 with ⟨r₁, hr1, hz1eq⟩
    rcases Finset.mem_image.mp hz2 with ⟨r₂, hr2, hz2eq⟩
    set L := lenK k π i₁
    have hL_pos : 0 < L := lenK_pos k π i₁
    have hL_i1 : (π ^ L) i₁ = i₁ := pow_lenK_eq π i₁
    -- Find `s < L` with `(π ^ s) i₁ = i₂`:
    have hex_s : ∃ s < L, (π ^ s) i₁ = i₂ := by
      have h1 : (π ^ r₁) i₁ = (π ^ r₂) i₂ := hz1eq.trans hz2eq.symm
      set r2m := r₂ % L
      have hr2_lt : r2m < L := Nat.mod_lt r₂ hL_pos
      have hL_i2 : lenK k π i₂ = L := by
        have h2 : lenK k π ((π ^ r₂) i₂) = lenK k π i₂ := lenK_pow_eq π i₂ r₂
        have h3 : lenK k π ((π ^ r₁) i₁) = L := lenK_pow_eq π i₁ r₁
        rw [← h2, ← h1, h3]
      have hr2_eq : (π ^ r2m) i₂ = (π ^ r₂) i₂ := by
        have := pow_mod_lenK π i₂ r₂; rwa [hL_i2] at this
      refine ⟨(r₁ + (L - r2m)) % L, Nat.mod_lt _ hL_pos, ?_⟩
      apply (π ^ r2m).injective
      rw [pow_mod_lenK, ← Equiv.Perm.mul_apply, ← pow_add, show r2m + (r₁ + (L - r2m)) = r₁ + L by omega,
        pow_add, Equiv.Perm.mul_apply, hL_i1, h1, hr2_eq]
    rcases hex_s with ⟨s, hsL, hs_eq⟩
    have hm2_le_L : m₂ ≤ L := by rw [← hs_eq, lenK_pow_eq] at hm₂; exact hm₂
    have hinjL : Set.InjOn (fun r => (π ^ r) i₁) (Finset.range L) := injOn_pow_range_of_le_lenK π i₁ L le_rfl
    have hint_le : ∀ a b : ℕ, a ≤ b → b ≤ L → |∑ r ∈ Finset.Ico a b, δ ((π ^ r) i₁)| ≤ M1 := fun a b hab hbL => by
      have heq : ∑ r ∈ Finset.Ico a b, δ ((π ^ r) i₁) =
          ∑ t ∈ Finset.range (b - a), δ ((π ^ t) ((π ^ a) i₁)) :=
        Finset.sum_bij (fun r _ => r - a)
          (fun r hr => Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩; omega))
          (fun r₁ hr1 r₂ hr2 h => by
            rcases Finset.mem_Ico.mp hr1 with ⟨h1, _⟩; rcases Finset.mem_Ico.mp hr2 with ⟨h2, _⟩; omega)
          (fun t ht => ⟨a + t, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
          (fun r hr => by
            rcases Finset.mem_Ico.mp hr with ⟨h1, _⟩
            congr 1; rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h1])
      rw [heq]
      exact hM1_ge ((π ^ a) i₁) (b - a) (by rw [lenK_pow_eq]; omega)
    let I₁ : Finset ℕ := Finset.Ico s (min m₁ (min L (s + m₂)))
    let I₂ : Finset ℕ := Finset.Ico 0 (min m₁ (s + m₂ - L))
    have hI_disj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]; intro r h1 h2
      rcases Finset.mem_Ico.mp h1 with ⟨h1a, _⟩
      rcases Finset.mem_Ico.mp h2 with ⟨_, h2b⟩
      omega
    have hI_sub : I₁ ∪ I₂ ⊆ Finset.range L := fun r hr => by
      rcases Finset.mem_union.mp hr with h1 | h2
      · rcases Finset.mem_Ico.mp h1 with ⟨_, h1b⟩; exact Finset.mem_range.mpr (by omega)
      · rcases Finset.mem_Ico.mp h2 with ⟨_, h2b⟩; exact Finset.mem_range.mpr (by omega)
    have hInter_eq : S₁ ∩ S₂ = (I₁ ∪ I₂).image (fun r => (π ^ r) i₁) := by
      ext y
      simp only [Finset.mem_inter, S₁, S₂, Finset.mem_image, Finset.mem_range, Finset.mem_union, I₁, I₂, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbeq⟩⟩
        rw [← hs_eq, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_mod_lenK π i₁ (b + s)] at hbeq
        have ha_eq : a = (b + s) % L := hinjL (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (Nat.mod_lt _ hL_pos)) hbeq.symm
        refine ⟨a, ?_, rfl⟩
        by_cases hbs : b + s < L
        · rw [Nat.mod_eq_of_lt hbs] at ha_eq
          exact Or.inl ⟨by omega, by omega⟩
        · have hmod_eq : (b + s) % L = b + s - L := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod_eq] at ha_eq
          exact Or.inr ⟨Nat.zero_le _, by omega⟩
      · rintro ⟨r, (⟨h1, h2⟩ | ⟨_, h2⟩), rfl⟩
        · refine ⟨⟨r, by omega, rfl⟩, ⟨r - s, by omega, ?_⟩⟩
          rw [← hs_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h1]
        · refine ⟨⟨r, by omega, rfl⟩, ⟨r + L - s, by omega, ?_⟩⟩
          rw [← hs_eq, ← Equiv.Perm.mul_apply, ← pow_add, show r + L - s + s = r + L by omega,
            pow_add, Equiv.Perm.mul_apply, hL_i1]
    rw [hInter_eq, Finset.sum_image (hinjL.mono hI_sub), Finset.sum_union hI_disj]
    have h1 : |∑ r ∈ I₁, δ ((π ^ r) i₁)| ≤ M1 := by
      by_cases hle : s ≤ min m₁ (min L (s + m₂))
      · exact hint_le s (min m₁ (min L (s + m₂))) hle (by omega)
      · have hemp : I₁ = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, abs_zero]; exact hM1_nn
    have h2 : |∑ r ∈ I₂, δ ((π ^ r) i₁)| ≤ M1 :=
      hint_le 0 (min m₁ (s + m₂ - L)) (Nat.zero_le _) (by omega)
    exact (abs_add_le _ _).trans (by linarith)

end CycleArcIntersection

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry
