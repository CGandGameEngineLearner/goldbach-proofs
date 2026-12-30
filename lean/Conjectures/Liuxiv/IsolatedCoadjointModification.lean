import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Isolated coadjoint modifications, Lemma 11.2, v2 pp. 127–130

Algebraic, root-theoretic and formal-power-series core of steps 2–5 of
Lemma 11.2: the height-weighted κ-scaling and the Bruhat uniqueness of the
nilradical, height-ordered root conjugation, the two cases producing the
cocharacter λ, and the order-vanishing cancellation with finite-fibre
isolation.
-/

namespace Liuxiv.IsolatedCoadjointModification

universe u v u₁ u₂

/-- The height-weighted scaling `z ↦ z ^ (1 - ht) * val`: constant on simple
roots (`ht = 1`), a power `z ^ (1 - ht)` for `ht ≤ 0`, and zero for `ht ≥ 2`. -/
noncomputable def kappaScalePoly {R : Type u} [CommRing R] (ht : ℤ) (val : R) : Polynomial R :=
  if ht ≤ 1 then Polynomial.C val * Polynomial.X ^ (1 - ht).toNat else 0

theorem lemma11_2_step2_kappa_scaling_limit {k : Type u} [Field k] (val : k) :
    Polynomial.eval 0 (kappaScalePoly 1 val) = val ∧
      (∀ ht : ℤ, ht ≤ 0 → Polynomial.eval 0 (kappaScalePoly ht val) = 0) ∧
      (∀ ht : ℤ, 2 ≤ ht → Polynomial.eval 0 (kappaScalePoly ht val) = 0) ∧
      (∀ (ht : ℤ) (z : k), ht ≤ 1 → z ≠ 0 →
        Polynomial.eval z (kappaScalePoly ht val) = z ^ (1 - ht) * val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [kappaScalePoly]
  · intro ht hht
    have h1 : ht ≤ 1 := by omega
    have hpos : 0 < (1 - ht).toNat := by
      have hcast : ((1 - ht).toNat : ℤ) = 1 - ht := Int.toNat_of_nonneg (by omega)
      omega
    simp [kappaScalePoly, h1, Nat.ne_of_gt hpos]
  · intro ht hht
    have h1 : ¬ ht ≤ 1 := by omega
    simp [kappaScalePoly, h1]
  · intro ht z hht _hz
    have h1 : ht ≤ 1 := hht
    simp only [kappaScalePoly, h1, ite_true, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hcast : ((1 - ht).toNat : ℤ) = 1 - ht := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast (a := z) (n := (1 - ht).toNat)]
    rw [hcast]
    ring

theorem lemma11_2_step2_bruhat_unique_nilradical {SimpleRoot : Type u₁} {Weyl : Type u₂}
    {BMinus : Type u} {k : Type v} [One Weyl] [Zero k] (sendsNeg : Weyl → SimpleRoot → Prop)
    (hcoxeter : ∀ w : Weyl, w ≠ 1 → ∃ α : SimpleRoot, sendsNeg w α)
    (annihilates : BMinus → Weyl → Prop) (evalConj : BMinus → SimpleRoot → k)
    (hsimple_nz : ∀ (b : BMinus) (α : SimpleRoot), evalConj b α ≠ 0)
    (hmem_nil : ∀ (b : BMinus) (w : Weyl) (α : SimpleRoot), annihilates b w → sendsNeg w α →
      evalConj b α = 0)
    (b : BMinus) (w : Weyl) (hann : annihilates b w) : w = 1 := by
  by_contra hw
  obtain ⟨α, hα⟩ := hcoxeter w hw
  exact hsimple_nz b α (hmem_nil b w α hann hα)

def RootConjStep {PosRoot : Type u₁} {k : Type u} (conjStep : PosRoot → k → (PosRoot → k) → (PosRoot → k))
    (ψ₁ ψ₂ : PosRoot → k) : Prop :=
  ∃ (β : PosRoot) (c : k), ψ₂ = conjStep β c ψ₁

theorem lemma11_2_step3_reduce_to_11_3 {PosRoot : Type u₁} {k : Type u} [Fintype PosRoot]
    [Field k] (ht : PosRoot → ℕ) (h : PosRoot → k)
    (conjStep : PosRoot → k → (PosRoot → k) → (PosRoot → k))
    (hself : ∀ (β : PosRoot) (c : k) (ψ : PosRoot → k), conjStep β c ψ β = ψ β - c * h β)
    (hpreserve : ∀ (β β' : PosRoot) (c : k) (ψ : PosRoot → k), β' ≠ β → ht β' ≤ ht β →
      conjStep β c ψ β' = ψ β')
    (φ : PosRoot → k) :
    ∃ ψ : PosRoot → k, Relation.ReflTransGen (RootConjStep conjStep) φ ψ ∧
      ∀ β : PosRoot, ψ β ≠ 0 → h β = 0 := by
  classical
  have elim : ∀ (m : ℕ) (F : Finset PosRoot), (∀ β ∈ F, ht β = m) →
      (∀ β ∈ F, h β ≠ 0) → ∀ ψ : PosRoot → k, ∃ ψ' : PosRoot → k,
        Relation.ReflTransGen (RootConjStep conjStep) ψ ψ' ∧ (∀ β ∈ F, ψ' β = 0) ∧
          (∀ β : PosRoot, ht β ≤ m → β ∉ F → ψ' β = ψ β) := by
    intro m F
    induction F using Finset.induction_on with
    | empty =>
        intro _ _ ψ
        exact ⟨ψ, Relation.ReflTransGen.refl, by simp, by intro β _ _; rfl⟩
    | insert a F ha ih =>
        intro hFa hFane ψ
        have hFh' : ∀ γ ∈ F, ht γ = m := fun γ hγ => hFa γ (Finset.mem_insert_of_mem hγ)
        have hFhne' : ∀ γ ∈ F, h γ ≠ 0 := fun γ hγ => hFane γ (Finset.mem_insert_of_mem hγ)
        obtain ⟨ψ₁, hreach₁, hzeroF, hunchF⟩ := ih hFh' hFhne' ψ
        let c : k := ψ₁ a / h a
        have hane : h a ≠ 0 := hFane a (Finset.mem_insert_self a F)
        have haht : ht a = m := hFa a (Finset.mem_insert_self a F)
        refine ⟨conjStep a c ψ₁, Relation.ReflTransGen.tail hreach₁ ⟨a, c, rfl⟩, ?_, ?_⟩
        · intro γ hγ
          rcases Finset.mem_insert.mp hγ with hγeq | hγF
          · subst γ
            rw [hself a c ψ₁]
            simp only [c]
            rw [div_mul_cancel₀ _ hane, sub_self]
          · have hγne : γ ≠ a := fun h => ha (h ▸ hγF)
            have hht : ht γ ≤ ht a := by
              rw [haht, hFh' γ hγF]
            rw [hpreserve a γ c ψ₁ hγne hht]
            exact hzeroF γ hγF
        · intro γ hγle hγnot
          have hγne : γ ≠ a := by
            intro h
            exact hγnot (h ▸ Finset.mem_insert_self a F)
          have hht : ht γ ≤ ht a := by
            rw [haht]
            exact hγle
          rw [hpreserve a γ c ψ₁ hγne hht]
          exact hunchF γ hγle (by intro h; exact hγnot (Finset.mem_insert_of_mem h))
  have key : ∀ N : ℕ, ∀ ψ : PosRoot → k, ∃ ψ' : PosRoot → k,
      Relation.ReflTransGen (RootConjStep conjStep) ψ ψ' ∧
        (∀ β : PosRoot, ht β ≤ N → ψ' β ≠ 0 → h β = 0) := by
    intro N
    induction N with
    | zero =>
        intro ψ
        let F : Finset PosRoot := Finset.univ.filter (fun β => ht β = 0 ∧ h β ≠ 0)
        have hFh : ∀ β ∈ F, ht β = 0 := fun β hβ => (Finset.mem_filter.mp hβ).2.1
        have hFhne : ∀ β ∈ F, h β ≠ 0 := fun β hβ => (Finset.mem_filter.mp hβ).2.2
        obtain ⟨ψ', hreach, hzero, _hun⟩ := elim 0 F hFh hFhne ψ
        refine ⟨ψ', hreach, ?_⟩
        intro β hβle hψ'β
        have hβzero : ht β = 0 := by omega
        by_cases hhβ : h β = 0
        · exact hhβ
        · exfalso
          have hβF : β ∈ F := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ β, hβzero, hhβ⟩
          exact hψ'β (hzero β hβF)
    | succ N ih =>
        intro ψ
        obtain ⟨ψ₁, hreach₁, hgood₁⟩ := ih ψ
        let F : Finset PosRoot := Finset.univ.filter (fun β => ht β = N + 1 ∧ h β ≠ 0)
        have hFh : ∀ β ∈ F, ht β = N + 1 := fun β hβ => (Finset.mem_filter.mp hβ).2.1
        have hFhne : ∀ β ∈ F, h β ≠ 0 := fun β hβ => (Finset.mem_filter.mp hβ).2.2
        obtain ⟨ψ₂, hreach₂, hzero₂, hunch₂⟩ := elim (N + 1) F hFh hFhne ψ₁
        refine ⟨ψ₂, hreach₁.trans hreach₂, ?_⟩
        intro β hβle hψ₂β
        by_cases hcase : ht β ≤ N
        · have hβnot : β ∉ F := by
            intro hβF
            have := hFh β hβF
            omega
          have heq := hunch₂ β (by omega) hβnot
          rw [heq] at hψ₂β
          exact hgood₁ β hcase hψ₂β
        · have heq : ht β = N + 1 := by omega
          by_cases hhβ : h β = 0
          · exact hhβ
          · exfalso
            have hβF : β ∈ F := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ β, heq, hhβ⟩
            exact hψ₂β (hzero₂ β hβF)
  let N := Finset.univ.sup ht
  obtain ⟨ψ, hreach, hgood⟩ := key N φ
  exact ⟨ψ, hreach, fun β hβ => hgood β (Finset.le_sup (Finset.mem_univ β)) hβ⟩

theorem lemma11_2_step3_long_coroots_generate {I : Type u₁} {M : Type u} [AddCommGroup M]
    (coroot : I → M) (isLong : I → Prop) (adjNonInc : I → I → Prop)
    (hreach : ∀ j : I, ∃ i : I, isLong i ∧ Relation.ReflTransGen adjNonInc i j)
    (Λ : AddSubgroup M) (hlong : ∀ i : I, isLong i → coroot i ∈ Λ)
    (hstep : ∀ i j : I, coroot i ∈ Λ → adjNonInc i j → coroot i + coroot j ∈ Λ) :
    ∀ j : I, coroot j ∈ Λ := by
  have prop : ∀ {a b : I}, Relation.ReflTransGen adjNonInc a b → coroot a ∈ Λ → coroot b ∈ Λ := by
    intro a b hab
    induction hab with
    | refl => exact fun h => h
    | tail _ hst ih =>
        intro ha
        have hb := ih ha
        have := Λ.sub_mem (hstep _ _ hb hst) hb
        simpa using this
  intro j
  obtain ⟨i, hlongi, hrtg⟩ := hreach j
  exact prop hrtg (hlong i hlongi)

theorem lemma11_2_step3_case1_min_long_root {PosRoot : Type u₁} {LongRoot : Type u₂} {k : Type u}
    [Fintype LongRoot] [Zero k] (pair : PosRoot → LongRoot → ℤ) (rhoPair : LongRoot → ℤ)
    (hLong : LongRoot → k) (hPos : PosRoot → k) (phiNeg : PosRoot → k)
    (h11_3 : ∀ β : PosRoot, phiNeg β ≠ 0 → hPos β = 0)
    (hreflect : ∀ (β : PosRoot) (δ : LongRoot), 0 < pair β δ → hPos β = 0 → hLong δ ≠ 0 →
      ∃ δ' : LongRoot, hLong δ' = hLong δ ∧ rhoPair δ' < rhoPair δ)
    (hex : ∃ δ : LongRoot, hLong δ ≠ 0) :
    ∃ δ : LongRoot, hLong δ ≠ 0 ∧ ∀ β : PosRoot, 0 < pair β δ → phiNeg β = 0 := by
  classical
  let S : Finset LongRoot := Finset.univ.filter (fun δ => hLong δ ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨δ, hδ⟩ := hex
    refine ⟨δ, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ δ, hδ⟩
  obtain ⟨δ, hδS, hmin⟩ := Finset.exists_min_image S rhoPair hS
  have hδne : hLong δ ≠ 0 := (Finset.mem_filter.mp hδS).2
  refine ⟨δ, hδne, ?_⟩
  intro β hβp
  by_contra hβne
  have hβ0 : hPos β = 0 := h11_3 β hβne
  obtain ⟨δ', hδ'eq, hlt⟩ := hreflect β δ hβp hβ0 hδne
  have hδ'S : δ' ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ δ', by rw [hδ'eq]; exact hδne⟩
  have hle := hmin δ' hδ'S
  omega

theorem lemma11_2_step3_case2_minuscule_lift {LJ : Type u} {k : Type v} [AddCommGroup LJ]
    [AddCommGroup k] (LG ZJ : AddSubgroup LJ) (MinLift : Set LJ)
    (hMin_ne : MinLift.Nonempty)
    (hMin_Z : ∀ μ ∈ MinLift, ∀ z ∈ ZJ, μ + z ∈ MinLift)
    (hgen : AddSubgroup.closure ((LG : Set LJ) ∪ (ZJ : Set LJ) ∪ MinLift) = ⊤)
    (h : LJ →+ k) (hh_nz : h ≠ 0) (hh_G : ∀ v ∈ LG, h v = 0) :
    ∃ μ ∈ MinLift, h μ ≠ 0 := by
  by_contra hcon
  have hcon0 : ∀ μ ∈ MinLift, h μ = 0 := by
    intro μ hμ
    by_contra hne
    exact hcon ⟨μ, hμ, hne⟩
  have hZ : ∀ z ∈ ZJ, h z = 0 := by
    intro z hz
    obtain ⟨μ, hμ⟩ := hMin_ne
    have hsum := hcon0 (μ + z) (hMin_Z μ hμ z hz)
    rw [map_add] at hsum
    have hμ0 := hcon0 μ hμ
    rw [hμ0, zero_add] at hsum
    exact hsum
  let K : AddSubgroup LJ :=
    { carrier := {x | h x = 0}
      zero_mem' := map_zero h
      add_mem' := by
        intro a b ha hb
        change h (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      neg_mem' := by
        intro a ha
        change h (-a) = 0
        rw [map_neg, ha, neg_zero] }
  have hS : ((LG : Set LJ) ∪ (ZJ : Set LJ) ∪ MinLift) ⊆ (K : Set LJ) := by
    intro x hx
    simp only [Set.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hh_G x hx
    · exact hZ x hx
    · exact hcon0 x hx
  have hcl : AddSubgroup.closure ((LG : Set LJ) ∪ (ZJ : Set LJ) ∪ MinLift) ≤ K :=
    (AddSubgroup.closure_le K).mpr hS
  apply hh_nz
  ext x
  have hx : x ∈ AddSubgroup.closure ((LG : Set LJ) ∪ (ZJ : Set LJ) ∪ MinLift) := by
    rw [hgen]
    trivial
  have hxK : x ∈ K := hcl hx
  change h x = 0 at hxK
  exact hxK

theorem lemma11_2_step3_case2_antidominant_preserves_h {LJ : Type u} {k : Type v}
    [AddCommGroup LJ] [AddCommGroup k] (LG : AddSubgroup LJ) (h : LJ →+ k)
    (hh_G : ∀ v ∈ LG, h v = 0) (μ lam : LJ) (hdiff : lam - μ ∈ LG) (hμ : h μ ≠ 0) :
    h lam = h μ ∧ h lam ≠ 0 := by
  have h0 : h (lam - μ) = 0 := hh_G (lam - μ) hdiff
  rw [map_sub] at h0
  have heq : h lam = h μ := sub_eq_zero.mp h0
  exact ⟨heq, by rw [heq]; exact hμ⟩

def VanishesToOrder {k : Type u} [Zero k] (m : ℕ) (f : ℕ → k) : Prop :=
  ∀ j : ℕ, j < m → f j = 0

def shiftOrder1 {k : Type u} [Ring k] (c hδ : k) (f : ℕ → k) : ℕ → k :=
  fun n => if n = 1 then f 1 - c * hδ else f n

theorem lemma11_2_step4_and_step5_cancellation {k : Type u} [Field k] (hδ : k) (hhδ : hδ ≠ 0) :
    (∀ f : ℕ → k, VanishesToOrder 1 f → ∃! c : k, VanishesToOrder 2 (shiftOrder1 c hδ f)) ∧
      (∀ (f : ℕ → k) (c : k), VanishesToOrder 2 f →
        VanishesToOrder 2 (shiftOrder1 (-c) hδ f) → c = 0) := by
  constructor
  · intro f hf
    refine ⟨f 1 / hδ, ?_, ?_⟩
    · intro j hj
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [shiftOrder1, hf 0 (by norm_num)]
      · simp [shiftOrder1, hhδ]
    · intro c hc
      have h1 := hc 1 (by norm_num)
      simp only [shiftOrder1] at h1
      have hceq : c * hδ = f 1 := (sub_eq_zero.mp h1).symm
      rw [eq_div_iff hhδ]
      exact hceq
  · intro f c hf hshift
    have h1 := hshift 1 (by norm_num)
    simp only [shiftOrder1] at h1
    have hf1 := hf 1 (by norm_num)
    rw [hf1] at h1
    have h1' : c * hδ = 0 := by
      have := h1
      rw [zero_sub, neg_mul, neg_neg] at this
      exact this
    exact (mul_eq_zero.mp h1').resolve_right hhδ

theorem lemma11_2_step5_finite_fiber_isolation {Gr : Type u₁} {JP : Type u₂} (π : Gr → JP)
    (X : Set Gr) (x₀ : Gr) (hfin : (π '' X).Finite)
    (hfiber : ∀ x ∈ X, π x = π x₀ → x = x₀) :
    (π '' (X \ {x₀})).Finite ∧ π x₀ ∉ π '' (X \ {x₀}) ∧
      ∀ x ∈ X, π x = π x₀ ↔ x = x₀ := by
  have hsub : π '' (X \ {x₀}) ⊆ π '' X := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩
  refine ⟨hfin.subset hsub, ?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hx
    exact hx.2 (hfiber x hx.1 hxy)
  · intro x hx
    constructor
    · exact hfiber x hx
    · intro h
      rw [h]

theorem sample_lemma11_2_concrete_checks :
    (∀ (Λ : AddSubgroup (Fin 2 → ℤ)), (![1, 0] : Fin 2 → ℤ) ∈ Λ →
      ((![1, 0] : Fin 2 → ℤ) ∈ Λ → (![1, 0] : Fin 2 → ℤ) + ![0, 1] ∈ Λ) →
      ∀ j : Fin 2, (if j = 0 then (![1, 0] : Fin 2 → ℤ) else ![0, 1]) ∈ Λ) ∧
    (let LG : AddSubgroup (ℤ × ℤ) :=
      { carrier := {p | Even p.1 ∧ p.2 = 0}
        zero_mem' := ⟨⟨0, rfl⟩, rfl⟩
        add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, by simp [ha.2, hb.2]⟩
        neg_mem' := fun {a} ha => ⟨ha.1.neg, by simp [ha.2]⟩ }
     let MinLift : Set (ℤ × ℤ) := {p | Odd p.1}
     ∀ (h : (ℤ × ℤ) →+ ZMod 2), h ≠ 0 → (∀ v ∈ LG, h v = 0) →
       ∃ μ ∈ MinLift, h μ ≠ 0) ∧
    (let f : ℕ → ℚ := fun n => if n = 1 then 6 else if n = 2 then 5 else 0
     VanishesToOrder 2 (shiftOrder1 (2 : ℚ) (3 : ℚ) f) ∧
       ∀ c : ℚ, VanishesToOrder 2 (shiftOrder1 c (3 : ℚ) f) → c = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Λ h10 hsum
    have hs : (![1, 0] : Fin 2 → ℤ) + ![0, 1] ∈ Λ := hsum h10
    have h01 : (![0, 1] : Fin 2 → ℤ) ∈ Λ := by
      have := Λ.sub_mem hs h10
      simpa using this
    intro j
    fin_cases j <;> simp [h10, h01]
  · dsimp only
    intro h hh hhG
    have hexpand : ∀ x : ℤ × ℤ, h x = (x.1 : ZMod 2) * h (1, 0) + (x.2 : ZMod 2) * h (0, 1) := by
      intro x
      have hx : x = x.1 • ((1, 0) : ℤ × ℤ) + x.2 • ((0, 1) : ℤ × ℤ) := by
        ext <;> simp
      rw [hx, map_add, map_zsmul, map_zsmul]
      simp [zsmul_eq_mul]
    by_cases ha : h (1, 0) ≠ 0
    · refine ⟨(1, 0), ?_, ha⟩
      norm_num [Odd]
    · have ha0 : h (1, 0) = 0 := by
        by_contra hne
        exact ha hne
      have hb : h (0, 1) ≠ 0 := by
        intro hb0
        apply hh
        ext x
        rw [hexpand x, ha0, hb0]
        simp
      refine ⟨(1, 1), ?_, ?_⟩
      · norm_num [Odd]
      · rw [hexpand (1, 1)]
        simpa [ha0] using hb
  · dsimp only
    refine ⟨?_, ?_⟩
    · intro j hj
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [shiftOrder1]
      · simp [shiftOrder1]
        norm_num
    · intro c hc
      have h1 := hc 1 (by norm_num)
      simp only [shiftOrder1] at h1
      have h1' : c * 3 = 6 := (sub_eq_zero.mp h1).symm
      have hc2 : c = 6 / 3 := by simpa using congrArg (fun x : ℚ => x / 3) h1'
      norm_num at hc2
      exact hc2

end Liuxiv.IsolatedCoadjointModification
