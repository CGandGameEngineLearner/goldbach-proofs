module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.SubmoduleSystem
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {ι X submoduleSubmonoidEnd subringInProof_43 : Type} [Fintype X]

def ixImpl (z : X) : ℕ := Fintype.equivFin X z
lemma injectiveInProof_18 : (ixImpl : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma cardStrictBound_3 (z : X) : ixImpl z < card X := Fin.is_lt _

def epsilonInProof_3 (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, ComplIsComplStepRevData (ixImpl y) (a (ρ y)) (a y)

lemma iffEpsilonCard (ρ : Equiv.Perm X) : (∀ y i, epsilonInProof_3 ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, ComplIsComplStepRevData (ixImpl y) (b (ρ y)) (b y)) ↔ b = epsilonInProof_3 ρ) ∧
    ∀ y z, epsilonInProof_3 ρ y 0 = epsilonInProof_3 ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := existsEquivPerm ρ⁻¹ ixImpl injectiveInProof_18 cardStrictBound_3
  have a4Impl : ∀ b : X → Fin 3 → ℕ, (∀ y, ComplIsComplStepRevData (ixImpl y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => ComplIsComplStepRevData (ixImpl (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (a4Impl a).2 rfl
  obtain rfl : epsilonInProof_3 ρ = a := (a4Impl _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, ComplIsComplStepRevData (ixImpl y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, epsilonInProof_3 ρ y 1 = n → ∃ u, epsilonInProof_3 ρ u 1 = 0 ∧ epsilonInProof_3 ρ u 0 = epsilonInProof_3 ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold ComplIsComplStepRevData at this
      obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, wittVector.of_apply_right⟩
  refine ⟨a1, a4Impl, fun y z h => ?_⟩
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact wittVector.symm.trans v3

omit [Fintype X] in
lemma powDistinct_9 {μ σ : X → X} (hμ : μ.Involutive) (hZDistinct_2 : ∀ z, μ z ≠ z) (hZDistinct : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => hZDistinct_2 z h.symm
  | one => exact fun z h => hZDistinct z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def resultantIffRoots (μ σ : X → X) (z : X) : F := adjoinEqTop (epsilonInProof_3 (μ ∘ σ) z 0 < epsilonInProof_3 (μ ∘ σ) (μ z) 0)

lemma addIdentity_253 {μ σ : X → X} (hμ : μ.Involutive) (hZDistinct_2 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (hZDistinct : ∀ z, σ z ≠ z)
    (z : X) : resultantIffRoots μ σ (μ z) = resultantIffRoots μ σ z + 1 ∧ resultantIffRoots μ σ (σ z) = resultantIffRoots μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := iffEpsilonCard (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, epsilonInProof_3 (μ ∘ σ) (μ (σ y)) 0 = epsilonInProof_3 (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : epsilonInProof_3 (μ ∘ σ) z 0 ≠ epsilonInProof_3 (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact powDistinct_9 hμ hZDistinct_2 hZDistinct hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [resultantIffRoots, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma submoduleEqPowIdentity [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, CompCondition (a · i))
    (hb : ∀ i, CompCondition (b · i)) : SubmoduleValCondition (400 * (w + 1)) fun x =>
      adjoinEqTop (ComplIsComplStepRevData e (fun i => normedFieldEqNorm fun t => b x (i, t)) fun i => normedFieldEqNorm fun t => a x (i, t)) := by
  have v : CompCondition fun z : ι ⊕ Unit → F => z (.inr ()) := .existsArithmeticAbelianHeights _
  have z : ∀ i : Fin w, CompCondition fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, CompCondition fun _ : ι ⊕ Unit → F => valuationLeOne w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).supportEqAlgebraMap (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).supportEqAlgebraMap (κ := ι ⊕ Unit) Sum.inl
  have test := submoduleIdentity_8 v (submoduleGt_3 (submoduleGtAdd w (B 1) z (A 1) (.const 1)) (submoduleGtAdd w (A 2) z (B 2) (.const 1)))
    (submoduleGt_3 (submoduleGtAdd w c z (A 0) (.const 0)) (submoduleGt_3 (submoduleGtAdd w z z (A 1) (.const 0)) (submoduleGtAdd w z z (B 2) (.const 0))))
  simp only [submoduleInProof_163] at test
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3 (submoduleGtAdd w (B 0) z (A 0) (.const 0)) (DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 w (A 0) c (.const 0) v)) test)
    (fun x _ => adjoinEqTop (normedFieldEqNorm (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : normedFieldEqNorm (0 : Fin w → F) = 0 := by simp [sumIdentity]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, kIdentity he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, iffAIdentity, ComplIsComplStepRevData]
  eta_reduce
  generalize (normedFieldEqNorm fun t => a x (0, t)) = a0, (normedFieldEqNorm fun t => a x (1, t)) = a1, (normedFieldEqNorm fun t => a x (2, t)) = a2,
    (normedFieldEqNorm fun t => b x (0, t)) = b0Impl, (normedFieldEqNorm fun t => b x (1, t)) = b1Impl, (normedFieldEqNorm fun t => b x (2, t)) = b2Impl, (u () = 1) = g
  clear test
  grind

lemma submoduleSystemIdentity_17 [Fintype submoduleSubmonoidEnd] [Fintype subringInProof_43] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → submoduleSubmonoidEnd → F}
    {S : (ι → F) → X → subringInProof_43 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, CompCondition (T · z k)) (hS : ∀ z k, CompCondition (S · z k))
    (hr : ∀ z, CompCondition (r · z)) (hr' : ∀ z, CompCondition (r' · z)) (ho : ∀ z, CompCondition (o · z)) (μ σ : (ι → F) → X → X) :
    SubmoduleSystem (fun x => FlipCondition (T x) (r x) (μ x) ∧ FlipCondition (S x) (r' x) (σ x))
      (20000 * card X * (card submoduleSubmonoidEnd + card subringInProof_43 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = resultantIffRoots (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, oneGt, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, CompCondition (U n · z i) := fun _ _ _ => .existsArithmeticAbelianHeights _
  have f1 := submoduleSystemIdentity_21 hX.le (fun z k => (hT z k).supportEqAlgebraMap Sum.inl) (fun z => (hr z).supportEqAlgebraMap Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := submoduleSystemIdentity_21 hX.le (fun z k => (hS z k).supportEqAlgebraMap Sum.inl) (fun z => (hr' z).supportEqAlgebraMap Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have f3Impl := submoduleGt fun z => submoduleGt_3 (submoduleEqPowIdentity ((cardStrictBound_3 z).trans hX) (u 0 z) (u 2 z))
    (DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).supportEqAlgebraMap Sum.inl))
  refine (SubmoduleSystem.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).depGt ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).depGt (SubmoduleSystem.subringLinearMap f3Impl fun _ _ => .rfl))) (fun x t => valuationLeOne w (epsilonInProof_3 (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card submoduleSubmonoidEnd = k, card subringInProof_43 = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := iffEpsilonCard (Function.Involutive.toPerm _ h.1.xIdentity_14 * Function.Involutive.toPerm _ h.2.xIdentity_14)
  have extInProof_123 : ∀ y i, normedFieldEqNorm (valuationLeOne w (epsilonInProof_3 (μ x ∘ σ x) y i)) = epsilonInProof_3 (μ x ∘ σ x) y i := fun y i => kIdentity ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, resultantIffRoots, iffAIdentity]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, normedFieldEqNorm (fun t => b (0, z, i, t)) = epsilonInProof_3 (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => normedFieldEqNorm fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (aIdentity_2 (e0 z i)) t, (e1 ..).trans (congrFun (aIdentity_2 (e0 _ i)) t),
      (e2 ..).trans (congrFun (aIdentity_2 (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, extInProof_123]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
