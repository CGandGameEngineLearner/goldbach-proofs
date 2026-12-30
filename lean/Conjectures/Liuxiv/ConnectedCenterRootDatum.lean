import Conjectures.Liuxiv.E6OppositionRootLattice
import Conjectures.Liuxiv.SplitExceptionalCartanData

/-! # Connected centre in Lemma 11.1, v2 pp. 125–127

Write characters in fundamental-weight coordinates. The second coordinate records
the central character. Subtracting its extension by zero leaves a row of the
root lattice. We dualize over ℤ, without passage to the rational vector space.
-/

open Matrix Liuxiv.E6OppositionRootLattice Liuxiv.SplitExceptionalCartanData

namespace Liuxiv.ConnectedCenterRootDatum

def ceilHalf (x : ℤ) : ℤ := (x + 1) / 2

theorem two_mul_ceilHalf_sub (x : ℤ) :
    (2 * ceilHalf x - x = 0 ∨ 2 * ceilHalf x - x = 1) ∧ (2 * ceilHalf x - x = 0 ↔ Even x) := by
  simp only [ceilHalf, Int.even_iff]
  omega

section Characters

variable {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (m : Finset (Fin r))

private def extendByZero : ({i : Fin r // i ∈ m} → ℤ) →ₗ[ℤ] (Fin r → ℤ) where
  toFun e i := if h : i ∈ m then e ⟨i, h⟩ else 0
  map_add' e f := by ext i; dsimp; split <;> simp
  map_smul' a e := by ext i; dsimp; split <;> simp

private theorem extend_unit (j : {i : Fin r // i ∈ m}) :
    extendByZero m (Pi.single j 1) = Pi.single j.val 1 := by
  ext i
  change (if h : i ∈ m then (Pi.single j 1 : ↥m → ℤ) ⟨i, h⟩ else (0 : ℤ)) = _
  split
  · simp [Pi.single_apply, Subtype.ext_iff]
  · have h : i ≠ j.val := by rintro rfl; exact ‹j.val ∉ m› j.property
    simp [h]

/-- The graph of the central congruence modulo the root lattice. -/
def charLatticeJ : Submodule ℤ ((Fin r → ℤ) × ({i : Fin r // i ∈ m} → ℤ)) :=
  { add_mem' := by
      rintro p q ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by simp only [Prod.fst_add, Prod.snd_add, ha, hb, add_vecMul, map_add, add_add_add_comm]⟩
    carrier := {p | ∃ a, p.1 = a ᵥ* C + extendByZero m p.2}
    zero_mem' := ⟨0, by simp⟩
    smul_mem' := by
      rintro t p ⟨a, ha⟩
      exact ⟨t • a, by simp only [Prod.smul_fst, Prod.smul_snd, ha, smul_vecMul,
        map_smul, smul_add]⟩ }

def alphaChar (i : Fin r) : charLatticeJ C m :=
  ⟨(C.row i, 0), Pi.single i 1, by simp [single_vecMul]⟩

-- Keep the weight executable when upstream project imports supply only oleans.
private def fundamentalWeight (i : Fin r) : Fin r → ℤ :=
  fun k => if k = i then 1 else 0

private theorem weight_eq (i : Fin r) : fundamentalWeight i = Pi.single i 1 := by
  ext k
  exact (Pi.single_apply i (1 : ℤ) k).symm

def chiChar (nVec : Fin r → ℤ) (j : {i : Fin r // i ∈ m}) : charLatticeJ C m :=
  ⟨(fundamentalWeight j.val - nVec j.val • C.row j.val, Pi.single j 1),
    -(nVec j.val • Pi.single j.val 1), by
      simp only [weight_eq, neg_vecMul, smul_vecMul, single_vecMul, one_smul, extend_unit,
        sub_eq_add_neg, add_comm]⟩

private def chart (n : Fin r → ℤ) :
    ((Fin r → ℤ) × ({i : Fin r // i ∈ m} → ℤ)) →ₗ[ℤ] charLatticeJ C m where
  toFun p :=
    ⟨((p.1 - n * extendByZero m p.2) ᵥ* C + extendByZero m p.2, p.2), _, rfl⟩
  map_add' p q := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    dsimp
    rw [map_add, mul_add, add_sub_add_comm, add_vecMul, add_add_add_comm]
  map_smul' a p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    dsimp
    rw [map_smul, mul_smul_comm, ← smul_sub, smul_vecMul, smul_add]

noncomputable def charLatticeJ_basisEquiv (hC : Function.Injective C.vecMul)
    (nVec : Fin r → ℤ) : ((Fin r → ℤ) × ({i : Fin r // i ∈ m} → ℤ)) ≃ₗ[ℤ]
    charLatticeJ C m :=
  LinearEquiv.ofBijective (chart C m nVec) (by
    constructor
    · rintro ⟨a, e⟩ ⟨b, f⟩ h
      have he : e = f := congrArg (fun x => x.val.2) h
      subst f
      exact Prod.ext (sub_left_inj.mp (hC (add_right_cancel
        (congrArg (fun x => x.val.1) h)))) rfl
    · rintro ⟨⟨u, e⟩, a, ha⟩
      refine ⟨(a + nVec * extendByZero m e, e), Subtype.ext (Prod.ext ?_ rfl)⟩
      change (a + _ - _) ᵥ* C + extendByZero m e = u
      rw [add_sub_cancel_right]
      exact ha.symm)

private theorem basis_alpha (hC : Function.Injective C.vecMul) (n : Fin r → ℤ) (i : Fin r) :
    charLatticeJ_basisEquiv C m hC n (Pi.single i 1, 0) = alphaChar C m i := by
  apply Subtype.ext
  simp [charLatticeJ_basisEquiv, chart, alphaChar, single_vecMul]

private theorem basis_chi (hC : Function.Injective C.vecMul) (n : Fin r → ℤ)
    (j : {i : Fin r // i ∈ m}) :
    charLatticeJ_basisEquiv C m hC n (0, Pi.single j 1) = chiChar C m n j := by
  have eq : n * Pi.single j.val 1 = n j.val • Pi.single j.val (1 : ℤ) := by
    ext i; by_cases h : i = j.val <;> simp [h]
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change (0 - n * extendByZero m (Pi.single j 1)) ᵥ* C +
    extendByZero m (Pi.single j 1) = fundamentalWeight j.val - n j.val • C.row j.val
  rw [weight_eq, extend_unit, eq, zero_sub, neg_vecMul, smul_vecMul, single_vecMul, one_smul,
    sub_eq_add_neg, add_comm]

variable (δ : Equiv.Perm (Fin r)) (hCδ : ∀ i j, C (δ i) (δ j) = C i j)
  (hmδ : ∀ i, δ i ∈ m ↔ i ∈ m)

private def permOnSet (hm : ∀ i, δ i ∈ m ↔ i ∈ m) : Equiv.Perm ↥m where
  toFun j := ⟨δ j, (hm j).mpr j.property⟩
  invFun j := ⟨δ.symm j, (hm _).mp (by simp)⟩
  left_inv j := Subtype.ext (δ.symm_apply_apply j)
  right_inv j := Subtype.ext (δ.apply_symm_apply j)

include hCδ hmδ in
private theorem perm_mem (p : charLatticeJ C m) :
    (p.val.1 ∘ δ.symm, p.val.2 ∘ (permOnSet m δ hmδ).symm) ∈ charLatticeJ C m := by
  obtain ⟨a, ha⟩ := p.property
  refine ⟨a ∘ δ.symm, ?_⟩
  ext i
  obtain ⟨k, rfl⟩ := δ.surjective i
  have he : extendByZero m (p.val.2 ∘ (permOnSet m δ hmδ).symm) (δ k) =
      extendByZero m p.val.2 k := by
    by_cases hk : k ∈ m
    · have h : (permOnSet m δ hmδ).symm ⟨δ k, (hmδ k).mpr hk⟩ = ⟨k, hk⟩ :=
        (permOnSet m δ hmδ).symm_apply_apply ⟨k, hk⟩
      simp [extendByZero, hk, (hmδ k).mpr hk, h]
    · simp [extendByZero, hk, hmδ]
  simp only [Function.comp_apply, δ.symm_apply_apply, ha, Pi.add_apply, he]
  congr 1
  unfold vecMul dotProduct
  rw [← Equiv.sum_comp δ (fun j => (a ∘ δ.symm) j * C j (δ k))]
  simp [hCδ]

def deltaActChar (hCδ : ∀ i j, C (δ i) (δ j) = C i j)
    (hmδ : ∀ i, δ i ∈ m ↔ i ∈ m) : charLatticeJ C m →ₗ[ℤ] charLatticeJ C m where
  toFun p := ⟨_, perm_mem C m δ hCδ hmδ p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem perm_unit {X : Type} [DecidableEq X] (σ : Equiv.Perm X) (i : X) :
    (Pi.single i 1 : X → ℤ) ∘ σ.symm = Pi.single (σ i) 1 := by
  ext j
  simp [Pi.single_apply, σ.symm_apply_eq]

include hCδ hmδ in
theorem deltaActChar_basis (nVec : Fin r → ℤ) (hnδ : ∀ i, nVec (δ i) = nVec i) :
    (∀ i, deltaActChar C m δ hCδ hmδ (alphaChar C m i) = alphaChar C m (δ i)) ∧
    (∀ j, deltaActChar C m δ hCδ hmδ (chiChar C m nVec j) =
      chiChar C m nVec ⟨δ j.val, (hmδ j.val).mpr j.property⟩) := by
  have eq (i : Fin r) : C.row i ∘ δ.symm = C.row (δ i) := by
    ext j
    obtain ⟨k, rfl⟩ := δ.surjective j
    exact (congrArg (C i) (δ.symm_apply_apply k)).trans (hCδ i k).symm
  refine ⟨fun i => Subtype.ext (Prod.ext (eq i) rfl), fun j => Subtype.ext
    (Prod.ext ?_ (perm_unit (permOnSet m δ hmδ) j))⟩
  change (fundamentalWeight j.val) ∘ δ.symm - nVec j.val • (C.row j.val ∘ δ.symm) =
    fundamentalWeight (δ j.val) - nVec (δ j.val) • C.row (δ j.val)
  rw [weight_eq, weight_eq, eq, hnδ, perm_unit]

abbrev cocharLatticeJ := charLatticeJ C m →ₗ[ℤ] ℤ

def cocharGToJ : (Fin r → ℤ) →ₗ[ℤ] cocharLatticeJ C m where
  toFun v :=
    { toFun := fun p => p.val.1 ⬝ᵥ v
      map_add' := fun p q => add_dotProduct p.val.1 q.val.1 v
      map_smul' := fun a p => smul_dotProduct a p.val.1 v }
  map_add' v w := LinearMap.ext fun p => dotProduct_add p.val.1 v w
  map_smul' a v := LinearMap.ext fun p => dotProduct_smul a p.val.1 v

def centerCocharToJ : (↥m → ℤ) →ₗ[ℤ] cocharLatticeJ C m where
  toFun v :=
    { toFun := fun p => p.val.2 ⬝ᵥ v
      map_add' := fun p q => add_dotProduct p.val.2 q.val.2 v
      map_smul' := fun a p => smul_dotProduct a p.val.2 v }
  map_add' v w := LinearMap.ext fun p => dotProduct_add p.val.2 v w
  map_smul' a v := LinearMap.ext fun p => dotProduct_smul a p.val.2 v

def cocharS (nVec : Fin r → ℤ) : Submodule ℤ (cocharLatticeJ C m) :=
  { add_mem' := fun {_ _} h k j => by
      rw [LinearMap.add_apply, h j, k j, add_zero]
    carrier := {l | ∀ j, l (chiChar C m nVec j) = 0}
    zero_mem' _ := rfl
    smul_mem' := fun a _ h j => by rw [LinearMap.smul_apply, h j, smul_zero] }

private theorem center_chi (n : Fin r → ℤ) (v : ↥m → ℤ) (j : ↥m) :
    centerCocharToJ C m v (chiChar C m n j) = v j :=
  (single_dotProduct v 1 j).trans (one_mul _)

theorem cochar_splitting_isCompl (nVec : Fin r → ℤ) :
    IsCompl (cocharS C m nVec) (LinearMap.range (centerCocharToJ C m)) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ h ⟨v, rfl⟩
    have hv : v = 0 := funext fun j => (center_chi C m nVec v j).symm.trans (h j)
    rw [hv, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro l _
    let v := fun j => l (chiChar C m nVec j)
    exact Submodule.mem_sup.mpr ⟨l - centerCocharToJ C m v,
      fun j => by rw [LinearMap.sub_apply, center_chi]; exact sub_self _,
      _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

private theorem pair_expansion (a : Fin r → ℤ) (e : ↥m → ℤ) :
    (a, e) = (∑ i, a i • (Pi.single i 1, (0 : ↥m → ℤ))) +
      (∑ j, e j • ((0 : Fin r → ℤ), Pi.single j 1)) := by
  ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

private theorem dual_ext (hC : Function.Injective C.vecMul) (n : Fin r → ℤ)
    {l l' : cocharLatticeJ C m} (ha : ∀ i, l (alphaChar C m i) = l' (alphaChar C m i))
    (he : ∀ j, l (chiChar C m n j) = l' (chiChar C m n j)) : l = l' := by
  apply LinearMap.ext
  intro x
  obtain ⟨⟨a, e⟩, rfl⟩ := (charLatticeJ_basisEquiv C m hC n).surjective x
  rw [pair_expansion m a e]
  simp only [map_add, map_sum, map_smul, basis_alpha, basis_chi, ha, he]

private def rootEvaluation (n : Fin r → ℤ) : cocharS C m n →ₗ[ℤ] (Fin r → ℤ) where
  toFun l i := l.val (alphaChar C m i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def cocharS_equiv_ad (hC : Function.Injective C.vecMul)
    (nVec : Fin r → ℤ) : cocharS C m nVec ≃ₗ[ℤ] (Fin r → ℤ) :=
  LinearEquiv.ofBijective (rootEvaluation C m nVec) (by
    constructor
    · intro l k h
      exact Subtype.ext (dual_ext C m hC nVec (congrFun h)
        fun j => (l.property j).trans (k.property j).symm)
    · intro v
      let B := charLatticeJ_basisEquiv C m hC nVec
      let l : cocharLatticeJ C m :=
        { toFun := fun p => (B.symm p).1 ⬝ᵥ v
          map_add' := by intros; rw [map_add, Prod.fst_add, add_dotProduct]
          map_smul' := by intros; rw [map_smul, Prod.smul_fst, smul_dotProduct]; rfl }
      refine ⟨⟨l, ?_⟩, ?_⟩
      · intro j
        change (B.symm (chiChar C m nVec j)).1 ⬝ᵥ v = 0
        rw [← basis_chi C m hC, B.symm_apply_apply]
        exact zero_dotProduct v
      · ext i
        change (B.symm (alphaChar C m i)).1 ⬝ᵥ v = v i
        rw [← basis_alpha C m hC nVec, B.symm_apply_apply]
        exact (single_dotProduct v 1 i).trans (one_mul _))

noncomputable def kappaCochar (hC : Function.Injective C.vecMul)
    (nVec : Fin r → ℤ) : cocharS C m nVec :=
  (cocharS_equiv_ad C m hC nVec).symm 1

end Characters

theorem kappaCochar_unique_and_delta_fixed {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (m : Finset (Fin r))
    (hC : Function.Injective C.vecMul) (nVec : Fin r → ℤ) :
    (∀ i : Fin r, (kappaCochar C m hC nVec).1 (alphaChar C m i) = 1) ∧
    (∀ lam : cocharS C m nVec, (∀ i : Fin r, lam.1 (alphaChar C m i) = 1) → lam = kappaCochar C m hC nVec) ∧
    (∀ (δ : Equiv.Perm (Fin r)) (hCδ : ∀ i j, C (δ i) (δ j) = C i j)
      (hmδ : ∀ i, δ i ∈ m ↔ i ∈ m) (_ : ∀ i, nVec (δ i) = nVec i)
      (x : charLatticeJ C m),
      (kappaCochar C m hC nVec).1 (deltaActChar C m δ hCδ hmδ x) = (kappaCochar C m hC nVec).1 x) := by
  let E := cocharS_equiv_ad C m hC nVec
  let k := kappaCochar C m hC nVec
  have hk (i : Fin r) : k.val (alphaChar C m i) = 1 :=
    congrFun (E.apply_symm_apply 1) i
  refine ⟨hk, ?_, ?_⟩
  · intro l hl
    exact E.injective ((funext hl : E l = 1).trans (E.apply_symm_apply 1).symm)
  · intro δ hδ hm hn x
    obtain ⟨ha, he⟩ := deltaActChar_basis C m δ hδ hm nVec hn
    have eq : k.val.comp (deltaActChar C m δ hδ hm) = k.val := by
      apply dual_ext C m hC nVec
      · intro i
        rw [LinearMap.comp_apply, ha, hk, hk]
      · intro j
        rw [LinearMap.comp_apply, he, k.property, k.property]
    exact LinearMap.congr_fun eq x

def zetaCochar {r : ℕ} (m : Finset (Fin r)) (twoRhoV : Fin r → ℤ) : {i : Fin r // i ∈ m} → ℤ :=
  fun j => 2 * ceilHalf (twoRhoV j.val) - twoRhoV j.val

private theorem on_root {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (m : Finset (Fin r))
    (v : Fin r → ℤ) (i : Fin r) :
    cocharGToJ C m v (alphaChar C m i) = (C *ᵥ v) i := rfl

theorem two_kappa_eq_twoRhoV_add_zeta {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (m : Finset (Fin r))
    (hC : Function.Injective C.vecMul) (twoRhoV : Fin r → ℤ) (htwo : ∀ i : Fin r, (C *ᵥ twoRhoV) i = 2) :
    let nVec : Fin r → ℤ := fun i => ceilHalf (twoRhoV i);
    (2 : ℤ) • (kappaCochar C m hC nVec).1 = cocharGToJ C m twoRhoV + centerCocharToJ C m (zetaCochar m twoRhoV) ∧
    (∀ j : {i : Fin r // i ∈ m}, (zetaCochar m twoRhoV j = 0 ∨ zetaCochar m twoRhoV j = 1) ∧
      (zetaCochar m twoRhoV j = 0 ↔ Even (twoRhoV j.1))) := by
  intro n
  let k := kappaCochar C m hC n
  have hk := (kappaCochar_unique_and_delta_fixed C m hC n).1
  refine ⟨dual_ext C m hC n ?_ ?_, fun j => two_mul_ceilHalf_sub _⟩
  · intro i
    rw [LinearMap.smul_apply, hk, LinearMap.add_apply, on_root, htwo]
    change (2 : ℤ) * 1 = 2 + (0 : ↥m → ℤ) ⬝ᵥ zetaCochar m twoRhoV
    rw [zero_dotProduct, add_zero, mul_one]
  · intro j
    rw [LinearMap.smul_apply, k.property, smul_zero, LinearMap.add_apply, center_chi]
    change 0 = (fundamentalWeight j.val - n j.val • C.row j.val) ⬝ᵥ twoRhoV +
      (2 * n j.val - twoRhoV j.val)
    rw [weight_eq, sub_dotProduct, single_dotProduct, smul_dotProduct]
    change 0 = 1 * twoRhoV j.val - n j.val * (C *ᵥ twoRhoV) j.val + _
    rw [htwo]
    ring

private theorem cancel_cochar {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {m : Finset (Fin r)}
    {d : ℤ} (hd : d ≠ 0) {x y : cocharLatticeJ C m} (h : d • x = d • y) : x = y :=
  LinearMap.ext fun p => mul_left_cancel₀ hd (LinearMap.congr_fun h p)

private theorem even_kappa {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (m : Finset (Fin r))
    (hC : Function.Injective C.vecMul) (v : Fin r → ℤ) (hv : ∀ i, (C *ᵥ v) i = 2)
    (u : Fin r → ℤ) (hu : (2 : ℤ) • u = v) :
    (kappaCochar C m hC (fun i => ceilHalf (v i))).val = cocharGToJ C m u := by
  obtain ⟨eq, hz⟩ := two_kappa_eq_twoRhoV_add_zeta C m hC v hv
  have h : zetaCochar m v = 0 := by
    ext j
    apply (hz j).2.mpr
    exact ⟨u j, by rw [← hu, Pi.smul_apply, smul_eq_mul, two_mul]⟩
  apply cancel_cochar (show (2 : ℤ) ≠ 0 by decide)
  rw [eq, h, map_zero, add_zero, ← map_smul, hu]

theorem cocharGToJ_injective_and_torsionFree {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (m : Finset (Fin r))
    (hC : Function.Injective C.vecMul) (hC_mul : Function.Injective C.mulVec)
    (hsurj : ∀ μ : Fin r → ℤ, ∃ p : charLatticeJ C m, p.1.1 = μ) :
    Function.Injective (cocharGToJ C m) ∧
    (∀ (d : ℤ) (lam : cocharLatticeJ C m), d ≠ 0 → d • lam ∈ LinearMap.range (cocharGToJ C m) →
      lam ∈ LinearMap.range (cocharGToJ C m)) ∧
    (∀ (k : Fin r) (d : ℤ) (lam : cocharLatticeJ C m), d • lam = cocharGToJ C m (Pi.single k 1) → d = 1 ∨ d = -1) ∧
    (∀ (twoRhoV : Fin r → ℤ), (∀ i : Fin r, (C *ᵥ twoRhoV) i = 2) →
      ((kappaCochar C m hC (fun i => ceilHalf (twoRhoV i))).1 ∈ LinearMap.range (cocharGToJ C m) ↔
        ∃ rhoV : Fin r → ℤ, (2 : ℤ) • rhoV = twoRhoV)) := by
  choose p hp using fun i => hsurj (Pi.single i 1)
  have eval (v : Fin r → ℤ) (i : Fin r) : cocharGToJ C m v (p i) = v i := by
    change (p i).val.1 ⬝ᵥ v = v i
    rw [hp, single_dotProduct, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w he
    ext i
    rw [← eval v i, ← eval w i, he]
  · rintro d l hd ⟨v, hv⟩
    let u := fun i => l (p i)
    have h : d • u = v := funext fun i =>
      (LinearMap.congr_fun hv.symm (p i)).trans (eval v i)
    exact ⟨u, cancel_cochar hd (by rw [← map_smul, h, hv])⟩
  · intro i d l h
    apply Int.isUnit_iff.mp
    apply IsUnit.of_mul_eq_one (l (p i))
    exact (LinearMap.congr_fun h (p i)).trans ((eval _ i).trans (Pi.single_eq_same i 1))
  · intro v hv
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, hC_mul ?_⟩
      ext i
      rw [mulVec_smul, Pi.smul_apply, ← on_root C m u i, hu,
        (kappaCochar_unique_and_delta_fixed C m hC _).1, smul_eq_mul, mul_one, hv]
    · rintro ⟨u, hu⟩
      exact ⟨u, (even_kappa C m hC v hv u hu).symm⟩

/-! For the three diagrams we only need an integral left inverse up to
a nonzero scalar. Symmetry of the Cartan matrix handles the row action. -/

private theorem injective_pair {r : ℕ} (C A : Matrix (Fin r) (Fin r) ℤ) (d : ℤ)
    (hd : d ≠ 0) (hs : Cᵀ = C) (h : A * C = d • (1 : Matrix (Fin r) (Fin r) ℤ)) :
    Function.Injective C.vecMul ∧ Function.Injective C.mulVec := by
  have hi : Function.Injective C.mulVec := by
    intro x y he
    have eq := congrArg A.mulVec he
    rw [mulVec_mulVec, mulVec_mulVec, h, smul_mulVec, smul_mulVec,
      one_mulVec, one_mulVec] at eq
    exact funext fun i => mul_left_cancel₀ hd (congrFun eq i)
  exact ⟨fun {x y} he => hi (by rwa [← hs, mulVec_transpose, mulVec_transpose]), hi⟩

/-- Solve the equations off m. The residual on m lifts to the centre. -/
private theorem lift_weight {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (m : Finset (Fin r))
    (μ a : Fin r → ℤ) (h : ∀ i, i ∉ m → (a ᵥ* C) i = μ i) :
    ∃ p : charLatticeJ C m, p.val.1 = μ := by
  let e := fun j : ↥m => μ j.val - (a ᵥ* C) j.val
  refine ⟨⟨(μ, e), a, ?_⟩, rfl⟩
  ext i
  by_cases hi : i ∈ m
  · simp [extendByZero, hi, e]
  · simp [extendByZero, hi, h i hi]

def cartanD4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0;
    -1, 2, -1, -1;
     0, -1, 2, 0;
     0, -1, 0, 2]

def twoRhoVD4 : Fin 4 → ℤ := ![6, 10, 6, 6]

def mD4 : Finset (Fin 4) := {0, 2, 3}

theorem lemma11_1_typeD4 : (∀ i : Fin 4, (cartanD4 *ᵥ twoRhoVD4) i = 2) ∧
    (∀ j : {i : Fin 4 // i ∈ mD4}, ceilHalf (twoRhoVD4 j.1) = 3 ∧ zetaCochar mD4 twoRhoVD4 j = 0) ∧
    (Function.Injective cartanD4.vecMul ∧ Function.Injective cartanD4.mulVec) ∧
    (∀ μ : Fin 4 → ℤ, ∃ p : charLatticeJ cartanD4 mD4, p.1.1 = μ) ∧
    (∀ (hC : Function.Injective cartanD4.vecMul),
      (kappaCochar cartanD4 mD4 hC (fun i => ceilHalf (twoRhoVD4 i))).1 =
        cocharGToJ cartanD4 mD4 ![3, 5, 3, 3]) := by
  have ht : ∀ i, (cartanD4 *ᵥ twoRhoVD4) i = 2 := by intro i; fin_cases i <;> decide
  let A : Matrix (Fin 4) (Fin 4) ℤ := !![2,2,1,1; 2,4,2,2; 1,2,2,1; 1,2,1,2]
  refine ⟨ht, ?_, injective_pair cartanD4 A 2 (by decide) (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide +revert), ?_, ?_⟩
  · rintro ⟨j, hj⟩
    fin_cases j <;> first | exact ⟨rfl, rfl⟩ | contradiction
  · intro μ
    apply lift_weight cartanD4 mD4 μ ![-μ 1, 0, 0, 0]
    intro i hi
    fin_cases i <;> simp [mD4] at hi
    simp [vecMul, dotProduct, Fin.sum_univ_succ, cartanD4]
  · intro hC
    apply even_kappa cartanD4 mD4 hC twoRhoVD4 ht
    ext i; fin_cases i <;> decide

def twoRhoVE6 : Fin 6 → ℤ := ![16, 22, 30, 42, 30, 16]

def mE6 : Finset (Fin 6) := {0, 5}

theorem lemma11_1_typeE6 : (∀ i : Fin 6, (cartanE6 *ᵥ twoRhoVE6) i = 2) ∧
    (∀ i : Fin 6, oppIndex i ∈ mE6 ↔ i ∈ mE6) ∧
    (∀ j : {i : Fin 6 // i ∈ mE6}, ceilHalf (twoRhoVE6 j.1) = 8 ∧ zetaCochar mE6 twoRhoVE6 j = 0) ∧
    (Function.Injective cartanE6.vecMul ∧ Function.Injective cartanE6.mulVec) ∧
    (∀ μ : Fin 6 → ℤ, ∃ p : charLatticeJ cartanE6 mE6, p.1.1 = μ) ∧
    (∀ (hC : Function.Injective cartanE6.vecMul),
      (kappaCochar cartanE6 mE6 hC (fun i => ceilHalf (twoRhoVE6 i))).1 =
        cocharGToJ cartanE6 mE6 ![8, 11, 15, 21, 15, 8]) := by
  have ht : ∀ i, (cartanE6 *ᵥ twoRhoVE6) i = 2 := by intro i; fin_cases i <;> decide
  refine ⟨ht, ?_, ?_, injective_pair cartanE6 adjE6 3 (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) adjE6_mul_cartanE6, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · rintro ⟨j, hj⟩
    fin_cases j <;> first | exact ⟨rfl, rfl⟩ | contradiction
  · intro μ
    let b := -μ 1
    let c := 2*b - μ 3
    apply lift_weight cartanE6 mE6 μ ![-b - μ 2, 0, 0, b, c, 2*c - b - μ 4]
    intro i hi
    fin_cases i <;> simp [mE6] at hi <;>
      simp [vecMul, dotProduct, Fin.sum_univ_succ, cartanE6, b, c] <;> ring
  · intro hC
    apply even_kappa cartanE6 mE6 hC twoRhoVE6 ht
    ext i; fin_cases i <;> decide

def twoRhoVE7 : Fin 7 → ℤ := ![34, 49, 66, 96, 75, 52, 27]

def mE7 : Finset (Fin 7) := {6}

theorem lemma11_1_typeE7 : (∀ i : Fin 7, (cartanE7 *ᵥ twoRhoVE7) i = 2) ∧ twoRhoVE7 6 = 27 ∧
    (∀ j : {i : Fin 7 // i ∈ mE7}, ceilHalf (twoRhoVE7 j.1) = 14 ∧ zetaCochar mE7 twoRhoVE7 j = 1) ∧
    (Function.Injective cartanE7.vecMul ∧ Function.Injective cartanE7.mulVec) ∧
    (∀ μ : Fin 7 → ℤ, ∃ p : charLatticeJ cartanE7 mE7, p.1.1 = μ) ∧
    (∀ (hC : Function.Injective cartanE7.vecMul),
      (2 : ℤ) • (kappaCochar cartanE7 mE7 hC (fun i => ceilHalf (twoRhoVE7 i))).1 =
        cocharGToJ cartanE7 mE7 twoRhoVE7 + centerCocharToJ cartanE7 mE7 (zetaCochar mE7 twoRhoVE7) ∧
    (kappaCochar cartanE7 mE7 hC (fun i => ceilHalf (twoRhoVE7 i))).1 ∉
        LinearMap.range (cocharGToJ cartanE7 mE7)) := by
  have ht : ∀ i, (cartanE7 *ᵥ twoRhoVE7) i = 2 := by intro i; fin_cases i <;> decide
  have hi := injective_pair cartanE7 adjE7 2 (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) adjE7_mul_cartanE7
  have hs : ∀ μ, ∃ p : charLatticeJ cartanE7 mE7, p.val.1 = μ := by
    intro μ
    let a := μ 2 - μ 1
    let b := a - μ 0
    let c := 2*a - μ 0
    let d := 2*b - μ 1
    let e := 2*d - b - c - μ 3
    let f := 2*e - d - μ 4
    apply lift_weight cartanE7 mE7 μ ![a, b, c, d, e, f, 2*f - e - μ 5]
    intro i hi'
    fin_cases i <;> simp [mE7] at hi' <;>
      simp [vecMul, dotProduct, Fin.sum_univ_succ, cartanE7, a, b, c, d, e, f] <;> ring
  refine ⟨ht, rfl, ?_, hi, hs, fun hC =>
    ⟨(two_kappa_eq_twoRhoV_add_zeta cartanE7 mE7 hC twoRhoVE7 ht).1, ?_⟩⟩
  · rintro ⟨j, hj⟩
    simp [mE7] at hj
    subst j
    exact ⟨rfl, rfl⟩
  · intro h
    obtain ⟨u, hu⟩ := ((cocharGToJ_injective_and_torsionFree cartanE7 mE7 hC
      hi.2 hs).2.2.2 twoRhoVE7 ht).mp h
    apply not_integrality_rhoDualE7
    refine ⟨u, fun i => ?_⟩
    have eq := ht i
    rw [← hu, mulVec_smul, Pi.smul_apply, smul_eq_mul] at eq
    omega

end Liuxiv.ConnectedCenterRootDatum
