module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.Restrict

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (Vleft)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : kroneckerMapTraceEnd}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem HaveIPropDecidableCondition.labLeExp [Nonempty M] (ha : HaveIPropDecidableCondition a μ φ) (lab : S → M) {U : Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀ : U → EuclideanPlane) (hk : ∀ u, LabCondition a φ (y₀ u) lab) (q : Q → EuclideanPlane) (hG : 0 < G) :
    (ext a μ φ lab q).ex F G ≤
      a.ex F G * Real.exp ((Vleft (Sum.elim y₀ q) - Vleft y₀) * Real.log (Fintype.card M) / G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ lab y₀
  have h₁ : HaveIPropDecidableCondition a₁ μ (lab_6 a μ φ lab y₀) := lab_4 lab y₀
  have hle : a₁.ex F G ≤ a.ex F G := by
    refine (h₁.evalDistinct ha ?_ fun s => (labIdentity_6 lab y₀ s).le).sumLeCard F hG
    rintro (v | u)
    exacts [labConditionGt v, hk u]
  let T : Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c : ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT : ∀ v ∈ T, ∃ u, v = .inr u := fun v hvImpl => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 hvImpl
    exact ⟨u, rfl⟩
  have hmem : ∀ u, (.inr u : a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have hInrBound : a₁.ExpMulCondition_2 T c := fun x hx u hu v hvImpl => by
    obtain ⟨s, rfl⟩ := h₁.submatrixIdentity_5 hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v hvImpl
    rfl
  have hrange : Set.range (fun v : T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, hvImpl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v hvImpl
    exact ⟨u, rfl⟩
  have hHKIdentity := kroneckerMapTraceEnd.expBound_16 F a₁ T c hInrBound (hmem u₀) q hG
  rw [vleftIdentity_2 _ y₀ hrange, vleftIdentity_2 _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hHKIdentity
  have himgImpl : (ext a μ φ lab q).ZXCondition (a₁.recGt (.inr u₀) (c (.inr u₀)) q) := by
    refine (lab_4 lab q).evalDistinct (h₁.recGt _ _ q) ?_ fun s =>
      ((labIdentity_6 lab q s).trans ((inlIdentity_6 _ _ q s).trans (labIdentity_6 lab y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (himgImpl.sumLeCard F hG).trans (hHKIdentity.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem xIdentity_127 {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act : Γ → X → X := fun g x => if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1 : ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0 : ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let : MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g * g') x = act g (act g' x)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩

theorem HaveIPropDecidableCondition.expBound_61 [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ} {φ : I × M → ∀ v, a.X v}
    (ha : HaveIPropDecidableCondition a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : LabCondition a φ (a.y v₀) Prod.snd) (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((Vleft (Sum.elim a.y q) - Vleft a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.valueEqZero_414, zero_mul]
    exact kroneckerMapTraceEnd.valueNonneg_16 F G _
  let y₀ : Unit → EuclideanPlane := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := lab_6 a (fun s => μ s.1) φ Prod.snd y₀
  have h₁ : HaveIPropDecidableCondition a₁ (fun s => μ s.1) φ₁ := lab_4 _ y₀
  have hle : a.ex F G ≤ a₁.ex F G :=
    (ha.evalDistinct h₁ (fun v => (labConditionGt v).ext _ _) fun s => (labIdentity_6 _ y₀ s).ge).sumLeCard F hG
  have hφ₁ : ∀ v (g : Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ hLamBound_4 using fun v => xIdentity_127 (fun s => φ₁ s v) (hφ₁ v)
  have hT : ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt : ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx : ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [hLamBound_4 v g x (not_exists.1 hx)]
  have hC := kroneckerMapTraceEnd.expBound_64 F a₁ ρ hT hwt (.inr ()) (fun m : M => m) (fun g m => hρ (.inr ()) g (i₀, m)) q hG
  have hrange : Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [vleftIdentity_2 a₁.y a.y hrange, vleftIdentity_2 (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have himgImpl : (a₁.recGt (.inr ()) (fun m : M => m) q).ZXCondition (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.recGt _ _ q).evalDistinct (lab_4 _ q) ?_ fun s =>
      (((inlIdentity_6 _ _ q s).trans (labIdentity_6 _ y₀ s)).trans (labIdentity_6 _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(labConditionGt v).ext _ _, hk.ext _ _, labConditionLab _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (himgImpl.sumLeCard F hG))

end action
end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
