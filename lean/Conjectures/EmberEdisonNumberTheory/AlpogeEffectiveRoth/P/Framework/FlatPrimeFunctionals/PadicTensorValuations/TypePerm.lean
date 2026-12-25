module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ScalarColumnImage
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.MaximalIdealIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory

def subgroupEquiv_14 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def subgroupEquivEquiv {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : subgroupEquiv_14 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (subgroupEquiv_14 T).subtype

theorem typeGt {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : zMemRange c T n τ (fun v k => e k v (z v (σ k))) = zMemRange c T n τ z := by
  have hcnt (v : V) : logLeFinrank (c v) (fun k => e k v (z v (σ k))) = logLeFinrank (c v) (z v) := by
    rw [← cardEquivGt (c v) (z v) σ]
    exact funext fun _ => cardEquivEquivEq fun k => by rw [hc]
  by_cases h : ∀ v, logLeFinrank (c v) (z v) = τ v
  · rw [iteEqLeftEq _ _ h, iteEqLeftEq _ _ fun v => (hcnt v).trans (h v), tensorPower, tensorPower,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [valueEqZero_70 _ _ h, valueEqZero_70 _ _ fun h' => h fun v => (hcnt v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

def equivPerm_30 (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (MoveCarrier_2 ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem equivPermEqInlLab (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : UniformDyadicSample I j) (v : MoveCarrier E) :
    equivPerm_30 g (inlLab s I E j r i ω v) = inlLab s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem equivPermIdentity_12 (g : Equiv.Perm (Fin (2 ^ j))) (z : MoveCarrier E → MoveCarrier_2 ρ κ I j) :
    tendstoGtElimDistinct s I E j (fun v => equivPerm_30 g (z v)) = tendstoGtElimDistinct s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = inlLab s I E j r i ω ↔ (fun v => equivPerm_30 g (z v)) = inlLab s I E j r i (g • ω) := by
    simp only [funext_iff, ← equivPermEqInlLab, Equiv.apply_eq_iff_eq]
  by_cases hz : z = inlLab s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → MoveCarrier_2 ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => equivPerm_30 (g k))

theorem moveMemSubgroupEquiv (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ subgroupEquiv_14 (moveCarrier s I E j n τ) :=
  typeGt σ (fun k _ => equivPerm_30 (g k)) (fun k => equivPermIdentity_12 (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem moveEqEvalIdentity (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → UniformDyadicSample I j) (v : MoveCarrier E) : move σ g (evalIdentity_2 s E r i ω v) =
      evalIdentity_2 s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => equivPermEqInlLab ..

theorem zModIdentity_3 (b : Bool) {x x' : MoveCarrier E → Fin n → MoveCarrier_2 ρ κ I j} (hx : moveCarrier s I E j n τ x ≠ 0)
    (hx' : moveCarrier s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := evalIdentityIdentity_5 hx
  obtain ⟨r', i', ω', ho', rfl⟩ := evalIdentityIdentity_5 hx'
  obtain ⟨σ, hσ⟩ := existsEquivPerm_2 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (moveEqEvalIdentity ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [comapDistinct] at hk <;> simp only [evalIdentity_2, inlLab, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem iIdentity_3 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → UniformDyadicSample I j}
    (h : evalIdentity_2 s E r i ω (.inl false) = evalIdentity_2 s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  simp only [funext_iff, evalIdentity_2, inlLab, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => UniformDyadicSample.injectiveCMFieldProperties (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem rIdentity {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → UniformDyadicSample I j}
    (h : evalIdentity_2 s E r i ω (.inl true) = evalIdentity_2 s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  simp only [funext_iff, evalIdentity_2, inlLab, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => UniformDyadicSample.injectiveCMFieldProperties (funext (h k).2)⟩

theorem valuePos_10 (j : ℕ) : 0 < derivMemW j := Real.sqrt_pos.2 (by positivity)

theorem inlInrIdentity_4 (E : Finset ℝ) (j : ℕ) (L : ℝ) : inlInr_8 E j L = inlInr_23 (fun e : E => e * derivMemW j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem subgroupEquivGt (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (hM0Impl : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : moveCarrier s I E j n τ ≠ 0) : EquivPermRangeChainData (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) (M * derivMemW j)
      (subgroupEquiv_14 (moveCarrier s I E j n τ)) (subgroupEquivEquiv _) where
  ne := h
  valueNonneg_42 := mul_nonneg hM0Impl (valuePos_10 j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (valuePos_10 j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (valuePos_10 j).le⟩
  zXConditionY x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := evalIdentityIdentity_5 hx
    obtain ⟨r', i', ω', -, rfl⟩ := evalIdentityIdentity_5 hx'
    obtain ⟨rfl, rfl⟩ := iIdentity_3 ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := evalIdentityIdentity_5 hx
    obtain ⟨r', i', ω', -, rfl⟩ := evalIdentityIdentity_5 hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [evalIdentity_2, inlLab, ← hi]
    rw [UniformDyadicSample.labIdentity_7 (hmono _ (le_of_mul_le_mul_right hee (valuePos_10 j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := zModIdentity_3 b hx hx'
    ⟨⟨_, moveMemSubgroupEquiv σ g⟩, hg⟩

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
