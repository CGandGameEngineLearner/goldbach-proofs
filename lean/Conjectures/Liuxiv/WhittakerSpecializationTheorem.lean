import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.Perm.Basic

namespace Liuxiv.WhittakerSpecializationTheorem

universe u v u₁ u₂ u₃

/-! Whittaker specialization, v2 pp. 148–164.
The algebraic argument is independent of the geometric support inputs.
The two shifts in (12.36) are kept distinct throughout. -/

abbrev tensorLambda0 (H : ℤ → Type u) (d : ℤ) : Type u := H d × H (d - 1)

def BoundedGradedCohomology (H : ℤ → Type u) : Prop :=
    ∃ a b : ℤ, ∀ d : ℤ, Nontrivial (H d) → a ≤ d ∧ d ≤ b

def ConcentratedInAtMostOneDegree (M : ℤ → Type u) : Prop :=
    ∀ d₁ d₂ : ℤ, Nontrivial (M d₁) → Nontrivial (M d₂) → d₁ = d₂

theorem bounded_nonzero_has_min_max_deg {H : ℤ → Type u} (hbdd : BoundedGradedCohomology H) (hne :
    ∃ d₀ : ℤ, Nontrivial (H d₀)) : ∃ k₁ k₂ : ℤ, k₁ ≤ k₂ ∧ Nontrivial (H k₁) ∧ Nontrivial
    (H k₂) ∧ ∀ d : ℤ, Nontrivial (H d) → k₁ ≤ d ∧ d ≤ k₂ := by
  classical
  obtain ⟨a, b, h⟩ := hbdd
  let s := (Finset.Icc a b).filter fun d => Nontrivial (H d)
  have mem (d : ℤ) : d ∈ s ↔ Nontrivial (H d) :=
    ⟨fun hd => (Finset.mem_filter.mp hd).2,
      fun hd => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (h d hd), hd⟩⟩
  obtain ⟨d, hd⟩ := hne
  have hs : s.Nonempty := ⟨d, (mem d).mpr hd⟩
  exact ⟨s.min' hs, s.max' hs, s.min'_le _ (s.max'_mem hs),
    (mem _).mp (s.min'_mem hs), (mem _).mp (s.max'_mem hs),
    fun j hj => ⟨s.min'_le _ ((mem j).mpr hj), s.le_max' _ ((mem j).mpr hj)⟩⟩

theorem tensorLambda0_spread_two_degrees {H : ℤ → Type u} [∀ d, Nonempty (H d)]
    (hbdd : BoundedGradedCohomology H) (hne : ∃ d₀ : ℤ, Nontrivial (H d₀)) :
    ∃ k₁ k₂ : ℤ, k₁ < k₂ + 1 ∧ Nontrivial (tensorLambda0 H k₁) ∧ Nontrivial (tensorLambda0 H
    (k₂ + 1)) := by
  obtain ⟨a,b,hab,ha,hb,_⟩ := bounded_nonzero_has_min_max_deg hbdd hne
  refine ⟨a,b,by omega, ?_, ?_⟩
  · unfold tensorLambda0
    infer_instance
  · unfold tensorLambda0
    rw [Int.add_sub_cancel]
    infer_instance

theorem prop12_8_step4_vanishing_of_concentrated {H : ℤ → Type u} [∀ d, Nonempty (H d)]
    (hbdd : BoundedGradedCohomology H) (hconc : ConcentratedInAtMostOneDegree (tensorLambda0 H)) :
    ∀ d : ℤ, Subsingleton (H d) := by
  intro d
  apply not_nontrivial_iff_subsingleton.mp
  intro hd
  obtain ⟨i,j,h,hi,hj⟩ := tensorLambda0_spread_two_degrees hbdd ⟨d, hd⟩
  exact h.ne (hconc i (j + 1) hi hj)

theorem prop12_8_tensorLambda0_trivial_iff {H : ℤ → Type u} [∀ d, Nonempty (H d)] :
    (∀ d : ℤ, Subsingleton (tensorLambda0 H d)) ↔ (∀ d : ℤ, Subsingleton (H d)) := by
  constructor
  · intro h d
    obtain ⟨z⟩ := (inferInstance : Nonempty (H (d - 1)))
    exact ⟨fun x y => congrArg Prod.fst ((h d).elim (x, z) (y, z))⟩
  · intro h d
    unfold tensorLambda0
    infer_instance

def subsetVertex {n : ℕ} (s : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ s)

def totalCofiberSum {n : ℕ} {A : Type u} [AddCommGroup A] (M : (Fin n → Bool) → A) : A :=
    ∑ s : Finset (Fin n), ((-1 : ℤ) ^ (n - s.card)) • M (subsetVertex s)

theorem totalCofiberSum_comp_perm {n : ℕ} {A : Type u} [AddCommGroup A] (M :
    (Fin n → Bool) → A) (σ : Equiv.Perm (Fin n)) : totalCofiberSum (fun v => M
    (v ∘ σ)) = totalCofiberSum M := by
  unfold totalCofiberSum
  apply Fintype.sum_equiv σ.symm.finsetCongr
  intro s
  have hv : subsetVertex s ∘ σ = subsetVertex (s.map σ.symm.toEmbedding) := by
    ext i
    simp [subsetVertex, Finset.mem_map_equiv]
  change _ = ((-1 : ℤ) ^ (n - (s.map σ.symm.toEmbedding).card)) • _
  dsimp only
  rw [hv, Finset.card_map]
  rfl

theorem map_totalCofiberSum {n : ℕ} {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (M : (Fin n → Bool) → A) : φ (totalCofiberSum M) = totalCofiberSum (fun v => φ
    (M v)) := by
  simp only [totalCofiberSum, map_sum, map_zsmul]

private def tailSet {n : ℕ} (s : Finset (Fin n)) := s.map (Fin.succEmb n)

private theorem tail_mem {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ tailSet s ↔ i ∈ s := by
  simp [tailSet, Finset.mem_map]

private theorem tail_zero {n : ℕ} (s : Finset (Fin n)) : 0 ∉ tailSet s := by
  simp [tailSet, Finset.mem_map]

/-- Split the Boolean cube by presence of coordinate zero. Each face is
indexed once, with opposite signs after taking the alternating sum. -/
private theorem split_sum {n : ℕ} {A : Type u} [AddCommGroup A]
    (f : Finset (Fin (n+1)) → A) :
    ∑ t, f t = (∑ s, f (insert 0 (tailSet s))) + (∑ s, f (tailSet s)) := by
  let a : Finset (Fin n) → Finset (Fin (n+1)) := fun s => insert 0 (tailSet s)
  have inj : Function.Injective a := by
    intro s t h
    apply Finset.map_injective (Fin.succEmb n)
    have e := congrArg (fun u => u.erase 0) h
    simp only [a, Finset.erase_insert (tail_zero _)] at e
    exact e
  have disj : Disjoint (Finset.univ.image a) (Finset.univ.image tailSet) := by
    rw [Finset.disjoint_left]
    intro t h g
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp g
    exact tail_zero u (hu.symm ▸ (show 0 ∈ a s from Finset.mem_insert_self _ _))
  have cover : (Finset.univ : Finset (Finset (Fin (n+1)))) =
      (Finset.univ.image a) ∪ (Finset.univ.image tailSet) := by
    symm
    apply Finset.eq_univ_of_forall
    intro t
    let s := Finset.univ.filter fun i : Fin n => i.succ ∈ t
    by_cases e : 0 ∈ t
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩)
      ext i
      cases i using Fin.cases <;> simp [a, s, e, tail_mem]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩)
      ext i
      cases i using Fin.cases <;> simp [s, e, tail_mem, tail_zero]
  have hin : Function.Injective (@tailSet n) := Finset.map_injective (Fin.succEmb n)
  rw [cover, Finset.sum_union disj, Finset.sum_image inj.injOn,
    Finset.sum_image hin.injOn]

theorem totalCofiberSum_succ {n : ℕ} {A : Type u} [AddCommGroup A] (M :
    (Fin (n + 1) → Bool) → A) : totalCofiberSum M = totalCofiberSum (fun v : Fin n → Bool => M
    (Fin.cons true v)) - totalCofiberSum (fun v : Fin n → Bool => M (Fin.cons false v)) := by
  unfold totalCofiberSum
  rw [split_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    have hv : subsetVertex (insert 0 (tailSet s)) = Fin.cons true (subsetVertex s) := by
      ext i
      cases i using Fin.cases <;> simp [subsetVertex, tail_mem]
    rw [hv, Finset.card_insert_of_notMem (tail_zero s), Nat.add_sub_add_right]
    simp [tailSet]
  · apply Finset.sum_congr rfl
    intro s _
    have hv : subsetVertex (tailSet s) = Fin.cons false (subsetVertex s) := by
      ext i
      cases i using Fin.cases <;> simp [subsetVertex, tail_mem, tail_zero]
    have hle : s.card ≤ n := by simpa using s.card_le_univ
    rw [hv, show (tailSet s).card = s.card from Finset.card_map _,
      show n + 1 - s.card = n - s.card + 1 by omega, pow_succ, mul_neg_one, neg_zsmul]

theorem totalCofiberSum_eq_zero_of_indep {n : ℕ} {A : Type u} [AddCommGroup A] (M :
    (Fin n → Bool) → A) (i : Fin n) (hindep : ∀ v : Fin n → Bool, M (Function.update v i true) = M
    (Function.update v i false)) : totalCofiberSum M = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let σ := Equiv.swap i (0 : Fin (n + 1))
    rw [← totalCofiberSum_comp_perm M σ, totalCofiberSum_succ, sub_eq_zero]
    apply congrArg totalCofiberSum
    funext v
    let u := (Fin.cons false v : Fin (n+1) → Bool) ∘ σ
    have he (b : Bool) : Function.update u i b = (Fin.cons b v : Fin (n+1) → Bool) ∘ σ := by
      ext k
      by_cases h : k = i
      · simp [h, σ]
      · rw [Function.update_of_ne h]
        have ne : σ k ≠ 0 := fun heq => h (σ.injective
          (heq.trans (Equiv.swap_apply_left i 0).symm))
        change (Fin.cons false v : Fin (n+1) → Bool) (σ k) =
          (Fin.cons b v : Fin (n+1) → Bool) (σ k)
        generalize σ k = j at ne ⊢
        cases j using Fin.cases
        · exact (ne rfl).elim
        · simp
    simpa only [he] using hindep u

/-- Geometric inputs to the graded argument of Proposition 12.8(4).
The shift in the comparison for each perverse constituent is retained. -/
structure Prop128Data (FsPt : Type u₁) (UsPt : Type u₂) where
  orb : UsPt → FsPt
  Wi : ℤ → ℤ → Type u
  Wi_nonempty : ∀ i d : ℤ, Nonempty (Wi i d)
  Ri : ℤ → ℤ → Type u
  WTotal : ℤ → Type u
  WTotal_nonempty : ∀ d : ℤ, Nonempty (WTotal d)
  vanFZeroAt : FsPt → Prop
  vanBiZero : ℤ → Prop
  vanFZero : Prop
  specIsIso : Prop
  sBi : ℤ
  Wi_bounded : ∀ i : ℤ, BoundedGradedCohomology (Wi i)
  eq12_36_Bi : ∀ (i d : ℤ), Ri i (d + sBi) ≃ tensorLambda0 (Wi i) d
  supp_in_orb_implies_Ri_concentrated : (∀ y : FsPt, y ∉ Set.range orb → vanFZeroAt y) →
    ∀ i : ℤ, ConcentratedInAtMostOneDegree (Ri i) ∧ ((∀ d : ℤ, Subsingleton (Ri i d)) → vanBiZero i)
  perverse_conservative : (∀ i : ℤ, vanBiZero i) → vanFZero
  eq12_36_F : vanFZero → ∀ d : ℤ, Subsingleton (tensorLambda0 WTotal d)
  iso_of_cofib_zero : (∀ d : ℤ, Subsingleton (WTotal d)) → specIsIso

theorem prop12_8_part4_specialization_iso {FsPt : Type u₁} {UsPt : Type u₂}
    (ctx : Prop128Data.{u, u₁, u₂} FsPt UsPt) (hsupp :
    ∀ y : FsPt, y ∉ Set.range ctx.orb → ctx.vanFZeroAt y) : ctx.vanFZero ∧ (∀ i d : ℤ, Subsingleton
    (ctx.Wi i d)) ∧ (∀ d : ℤ, Subsingleton (ctx.WTotal d)) ∧ ctx.specIsIso := by
  have hw (i d : ℤ) : Subsingleton (ctx.Wi i d) := by
    let _ := ctx.Wi_nonempty i
    apply prop12_8_step4_vanishing_of_concentrated (ctx.Wi_bounded i) _ d
    intro a b ha hb
    have eq := (ctx.supp_in_orb_implies_Ri_concentrated hsupp i).1
      (a + ctx.sBi) (b + ctx.sBi) (ctx.eq12_36_Bi i a).nontrivial
      (ctx.eq12_36_Bi i b).nontrivial
    exact add_right_cancel eq
  have hF : ctx.vanFZero := by
    apply ctx.perverse_conservative
    intro i
    apply (ctx.supp_in_orb_implies_Ri_concentrated hsupp i).2
    intro d
    let _ := hw i
    have h := (ctx.eq12_36_Bi i (d - ctx.sBi)).subsingleton
    rwa [sub_add_cancel] at h
  let _ := ctx.WTotal_nonempty
  have hz := (prop12_8_tensorLambda0_trivial_iff (H := ctx.WTotal)).mp (ctx.eq12_36_F hF)
  exact ⟨hF, hw, hz, ctx.iso_of_cofib_zero hz⟩

inductive SpecializationCase | vertical | horizontal deriving DecidableEq

inductive VerticalEigenCondition | thm10_13_allLegs | cor10_14_family deriving DecidableEq

/-- The two cases of Theorem 12.9 use different support arguments. -/
structure Thm129Data (FsPt : Type u₁) (UsPt : Type u₂) (Comp : Type u₃) where
  mode : SpecializationCase
  prop128 : Prop128Data.{u, u₁, u₂} FsPt UsPt
  annihilatesBorel : FsPt → Comp → Prop
  borelDefinedOverFrac : FsPt → Comp → Prop
  hasOneLegHecke : Prop
  verticalCond : mode = .vertical → VerticalEigenCondition
  lemma11_2_and_11_3 : hasOneLegHecke → ∀ y : FsPt,
    (∃ c : Comp, ¬ annihilatesBorel y c) → prop128.vanFZeroAt y
  lemma12_7_part2 : ∀ y : FsPt, (∀ c : Comp, annihilatesBorel y c) →
    (y ∈ Set.range prop128.orb ↔ ∀ c : Comp, borelDefinedOverFrac y c)
  lemma12_7_part3_horizontal : mode = .horizontal → ∀ y : FsPt,
    (∀ c : Comp, annihilatesBorel y c) → ∀ c : Comp, borelDefinedOverFrac y c
  thm10_13_or_cor10_14_vertical : mode = .vertical → VerticalEigenCondition → ∀ y : FsPt,
    (∀ c : Comp, annihilatesBorel y c) → (∃ c : Comp, ¬ borelDefinedOverFrac y c) → prop128.vanFZeroAt y

theorem thm12_9_support_in_orbit {FsPt : Type u₁} {UsPt : Type u₂} {Comp : Type u₃}
    (ctx : Thm129Data.{u, u₁, u₂, u₃} FsPt UsPt Comp) (ha : ctx.hasOneLegHecke) :
    ∀ y : FsPt, y ∉ Set.range ctx.prop128.orb → ctx.prop128.vanFZeroAt y := by
  classical
  intro y hy
  by_cases h : ∀ c, ctx.annihilatesBorel y c
  · have hn := mt (ctx.lemma12_7_part2 y h).mpr hy
    cases hm : ctx.mode with
    | vertical =>
      exact ctx.thm10_13_or_cor10_14_vertical hm (ctx.verticalCond hm) y h (not_forall.mp hn)
    | horizontal =>
      exact (hn (ctx.lemma12_7_part3_horizontal hm y h)).elim
  · exact ctx.lemma11_2_and_11_3 ha y (not_forall.mp h)

theorem thm12_9_whittaker_specialization {FsPt : Type u₁} {UsPt : Type u₂} {Comp : Type u₃}
    (ctx : Thm129Data.{u, u₁, u₂, u₃} FsPt UsPt Comp)
    (ha : ctx.hasOneLegHecke) : ctx.prop128.vanFZero ∧ (∀ i d : ℤ, Subsingleton
    (ctx.prop128.Wi i d)) ∧ (∀ d : ℤ, Subsingleton (ctx.prop128.WTotal d)) ∧ ctx.prop128.specIsIso :=
  prop12_8_part4_specialization_iso ctx.prop128 (thm12_9_support_in_orbit ctx ha)

theorem thm12_9_automorphism_equivariance {n : ℕ} {A : Type u₁}
    {B : Type u₂} [AddCommGroup A] [AddCommGroup B] (spec : A ≃+ B) (uA : A ≃+ A) (uB : B ≃+ B)
    (hcomm : ∀ x : A, spec (uA x) = uB (spec x)) (σ : Equiv.Perm (Fin n)) (Ms :
    (Fin n → Bool) → A) (Mη : (Fin n → Bool) → B) (hspec :
    ∀ v : Fin n → Bool, spec (Ms v) = Mη v) : spec (totalCofiberSum Ms) = totalCofiberSum Mη ∧ spec
    (totalCofiberSum (fun v => uA (Ms (v ∘ σ)))) = uB (totalCofiberSum Mη) := by
  have h : spec (totalCofiberSum Ms) = totalCofiberSum Mη := by
    change spec.toAddMonoidHom (totalCofiberSum Ms) = _
    rw [map_totalCofiberSum]
    exact congrArg totalCofiberSum (funext hspec)
  refine ⟨h, ?_⟩
  rw [totalCofiberSum_comp_perm (fun v => uA (Ms v)) σ]
  change spec (totalCofiberSum (fun v => uA.toAddMonoidHom (Ms v))) = _
  rw [← map_totalCofiberSum uA.toAddMonoidHom Ms]
  exact (hcomm _).trans (congrArg uB h)

theorem sample_part3_concrete_checks :
    (let H : ℤ → Type := fun d => if d = 0 then ℤ else PUnit
     BoundedGradedCohomology H ∧ Nontrivial (tensorLambda0 H 0) ∧
       Nontrivial (tensorLambda0 H 1) ∧ ¬ ConcentratedInAtMostOneDegree (tensorLambda0 H)) ∧
    (let M : (Fin 2 → Bool) → ℤ := fun v =>
       match v 0, v 1 with
       | false, false => 1
       | true, false => 4
       | false, true => 6
       | true, true => 13
     let M₀ : (Fin 2 → Bool) → ℤ := fun v => if v 1 then 7 else 2
     totalCofiberSum M = 4 ∧
       totalCofiberSum (fun v => M (v ∘ Equiv.swap (0 : Fin 2) 1)) = 4 ∧
       totalCofiberSum M₀ = 0) ∧
    (∀ {FsPt UsPt Comp : Type} (ctx : Thm129Data.{0, 0, 0, 0} FsPt UsPt Comp),
      ctx.mode = .horizontal → ∀ y : FsPt, y ∉ Set.range ctx.prop128.orb →
        ∃ c : Comp, ¬ ctx.annihilatesBorel y c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H
    have h1 : Nontrivial (tensorLambda0 H 0) := by
      simp [tensorLambda0, H]; infer_instance
    have h2 : Nontrivial (tensorLambda0 H 1) := by
      simp [tensorLambda0, H]; infer_instance
    refine ⟨⟨0, 0, ?_⟩, h1, h2, fun h => zero_ne_one (h 0 1 h1 h2)⟩
    intro d hd
    by_cases e : d = 0
    · exact ⟨le_of_eq e.symm, le_of_eq e⟩
    · have h : Subsingleton (H d) := by simp [H, e]; infer_instance
      exact (not_nontrivial_iff_subsingleton.mpr h hd).elim
  · intro M M₀
    have hz (f : (Fin 0 → Bool) → ℤ) : totalCofiberSum f = f (fun _ => false) := by
      have hh : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext s
        rw [Finset.mem_singleton]
        exact iff_of_true (Finset.mem_univ s) (Subsingleton.elim _ _)
      unfold totalCofiberSum
      rw [hh, Finset.sum_singleton]
      simp
      exact congrArg f (Subsingleton.elim _ _)
    have h : totalCofiberSum M = 4 := by
      rw [totalCofiberSum_succ, totalCofiberSum_succ, totalCofiberSum_succ, hz, hz, hz, hz]
      rfl
    refine ⟨h, (totalCofiberSum_comp_perm M _).trans h, ?_⟩
    apply totalCofiberSum_eq_zero_of_indep M₀ 0
    intro v
    simp [M₀]
  · intro FsPt UsPt Comp ctx hm y hy
    apply not_forall.mp
    intro h
    exact hy ((ctx.lemma12_7_part2 y h).mpr (ctx.lemma12_7_part3_horizontal hm y h))

end Liuxiv.WhittakerSpecializationTheorem
