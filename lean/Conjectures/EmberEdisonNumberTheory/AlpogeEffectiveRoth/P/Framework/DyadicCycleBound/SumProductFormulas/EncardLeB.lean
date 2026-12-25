module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.OwnBoth

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section

def powEqHasAntidiagonal (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (normedFieldEqNorm v : ℤ) - 2 ^ d)

abbrev snocLast (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def submoduleInProof_37 {i d : ℕ} (φ : snocLast i d → F) : submoduleInProof_3 := ∏ j : Fin (i + 1), mono j (powEqHasAntidiagonal d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma submoduleLePow_7 (hD : 2 ^ d ≤ D) (φ : snocLast i d → F) : idealEqLog D (submoduleInProof_37 φ) ≤ 2 ^ (i + 1) := by
  refine (prodBound _ _).trans ?_
  have h : ∀ j : Fin (i + 1), idealEqLog D (mono j (powEqHasAntidiagonal d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine monoBound ?_
    have h1 : ((normedFieldEqNorm fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast powStrictBound _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (normedFieldEqNorm fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [powEqHasAntidiagonal]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => valueNonneg _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma submoduleInProof_257 (φ : snocLast i d → F) : CoeffSupportCondition 0 (i + 1) (submoduleInProof_37 φ) :=
  CoeffSupportCondition.inlMemInr fun j _ => monoInProof_3 _ (Nat.zero_le _) j.2

lemma monoEqFinsupp {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = normEqCastGt (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = normEqCastGt (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [normEqCastGt, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, normEqCastGt, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma monoIdentity_9 (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : submoduleInProof_3) := by
  cases s <;> simp [mono]

def ackBound (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def encardLeB (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : snocLast i d) : F := valuationLeOne (d + 1) (ackBound d c p a.1) a.2

lemma ackBoundIdentity_2 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    normedFieldEqNorm (fun t => encardLeB d c p (j, t)) = ackBound d c p j := by
  refine kIdentity (n := d + 1) (k := ackBound d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [ackBound, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [ackBound, Fin.snoc_castSucc]; omega

lemma encardBound (h : c + m < 2 ^ d) : (encardLeB (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, ackBound d c p j = ackBound d c q j := fun j => by rw [← ackBoundIdentity_2 h, ← ackBoundIdentity_2 h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [ackBound] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [ackBound, Fin.snoc_last] at h1
    omega

lemma submoduleEqMono (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    submoduleInProof_37 (encardLeB d c p) = normEqCastGt (matrixInProof_384 Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [submoduleInProof_37, powEqHasAntidiagonal, ackBoundIdentity_2 h, Fin.prod_univ_castSucc, ackBound, Fin.snoc_last, Fin.snoc_castSucc, matrixInProof_384, ← monoEqFinsupp]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem existsSignTypeSubmodule {w : submoduleInProof_3} (hD : 0 < D) (hn : idealEqLog D w ≤ 2 ^ m) (he : CoeffSupportCondition 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (snocLast i d → F) → SignType, MatrixFinsuppCondition i (∑ φ, submoduleInProof_37 φ * (β φ : submoduleInProof_3)) w := by
  obtain ⟨b, hb⟩ := indicatorIdentity_2 (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (encardLeB d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (encardLeB d (D * m)) (encardBound h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(encardBound h).extend_apply, submoduleEqMono h, monoIdentity_9 i (b p.1 p.2), mul_assoc]

end
end ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
