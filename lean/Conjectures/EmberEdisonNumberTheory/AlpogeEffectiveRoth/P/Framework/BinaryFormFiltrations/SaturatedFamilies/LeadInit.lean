module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.FreeAlgebraLePow

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def matrixInProof_112 (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem arithmeticActionEqSum_3 {n : ℕ} (x : Fin n → M.W) : arithmeticAction M.W (matrixInProof_112 K n) x () = ∑ i, x i := by
  simp only [arithmeticActionEqSum, matrixInProof_112, one_smul]

variable (c : TopIntSmulSubData M) (n : ℕ) (N : ℤ)

def wittVector_3 : M.Sub (Fin n) := subInProof (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit := ((S ⊔ subInProof (mulEqDiagonal c.z) n (N + 1)) ⊓ wittVector_3 c n N).map (matrixInProof_112 K n)

def supportMonomial_16 (x : Fin n → M.W) : M.W := ∑ i : Fin n, degreeOfEqMinpoly c (N - i) (x i)

variable {c n N}

theorem subIdentity_63 (x : Fin n → M.W) (i : Fin n) : degreeOfEqMinpoly c (N - i) (supportMonomial_16 c n N x) = degreeOfEqMinpoly c (N - i) (x i) := by
  rw [supportMonomial_16, map_sum, Finset.sum_eq_single i (fun k _ hk => valueEqZero_144 c (by omega) _) (by simp), linearMapCongrFunEq_2]

theorem leadBound {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  monoIdentity _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem addIff_40 {x : Fin n → M.W} :
    x ∈ (subInProof (mulEqDiagonal c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (mulEqDiagonal c.z (N - i + 1)).analyticAtIdentity := by
  simp only [primeLePow, add_sub_right_comm]

private theorem subIdentity_145 {d : Fin n → M.W} (hd : d ∈ (wittVector_3 c n N).1) (i : Fin n) :
    degreeOfEqMinpoly c (N - i) (d i) = d i := wIdentity_6 (primeLePow.1 hd i).1 (primeLePow.1 hd i).2

private theorem subMemWittVector (x : Fin n → M.W) : (fun i : Fin n => degreeOfEqMinpoly c (N - i) (x i)) ∈ (wittVector_3 c n N).1 :=
  primeLePow.2 fun _ => iffIffAddIff.2 ⟨stepMembershipMem c _ _, stepIdentityCastNegMem c _ _⟩

variable {S : M.Sub (Fin n)} (hS : S ≤ subInProof (mulEqDiagonal c.z) n N)
include hS

theorem leadIff {w : M.W} : w ∈ (lead c n N S).analyticAtIdentity ↔ ∃ x ∈ S.1, supportMonomial_16 c n N x = w := by
  simp only [lead, arithmeticActionIff_3, arithmeticActionEqSum_3]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := addIff_3.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← subIdentity_145 hd' i, Pi.add_apply, map_add, iffSubIccIff.1 (addIff_40.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨addIff_3.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, subMemWittVector x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (addIff_40.2 fun i => subMemAdd (primeLePow.1 (hS hx) i))

theorem leadEqSub : FiniteMassSubmoduleSystem.rank (lead c n N S) = FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ subInProof (mulEqDiagonal c.z) n (N + 1)) := by
  set P := subInProof (mulEqDiagonal c.z) n (N + 1)
  have ker : (S ⊔ P) ⊓ wittVector_3 c n N ⊓ Sub.comap (matrixInProof_112 K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀ : supportMonomial_16 c n N d = 0 := by
      have := congrFun (subIff_3.1 (submoduleSystemIffArithmeticAction.1 hd.2)) ()
      rw [arithmeticActionEqSum_3] at this
      exact (Finset.sum_congr rfl fun i _ => subIdentity_145 hd.1.2 i).trans this
    refine subIff_3.2 (funext fun i => ?_)
    rw [← subIdentity_145 hd.1.2 i, ← subIdentity_63, h₀, map_zero, Pi.zero_apply]
  have disjointSpan : (S ⊔ P) ⊓ wittVector_3 c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    subIff_3.2 (funext fun i => valueEqZero_134 (addIff_40.1 hd.2 i) (primeLePow.1 hd.1.2 i).2)
  have span : (S ⊔ P) ⊓ wittVector_3 c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht : (x - fun i : Fin n => degreeOfEqMinpoly c (N - i) (x i)) ∈ P.1 :=
      addIff_40.2 fun i => subMemAdd (primeLePow.1 (hS hx) i)
    refine addIff_3.2 ⟨_, ⟨addIff_3.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, subMemWittVector x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (matrixInProof_112 K n) ((S ⊔ P) ⊓ wittVector_3 c n N)
  have h₂ := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf ((S ⊔ P) ⊓ wittVector_3 c n N) P
  have h₃ := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S P
  rw [ker, FiniteMassSubmoduleSystem.rank_bot] at h₁
  rw [disjointSpan, span, FiniteMassSubmoduleSystem.rank_bot] at h₂
  rw [lead]
  linarith
omit hS

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedFamily M)

def detLogIff (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g (2 * c.R + 1) c.R)

variable (hg : g.det ≠ 0)
include hg

theorem addIdentityBotIdentityEq (c : TopIntSmulSubData M) : FiniteMassSubmoduleSystem.rank (detLogIff 𝔟 g c) = 𝔟.rank := by
  rw [detLogIff, leadEqSub (infLeRightLe _ _), ← addIdentity_153 𝔟 (mulEqDiagonal c.z) hg (N := c.R) (n := 2 * c.R)
    (botIdentity_6 c.int (by omega)) (topIdentity_8 c.int (by omega)), freeAlgebraLePow, inf_assoc,
    inf_eq_right.2 (addBound_64 (antitoneInProof_2 _) _ _), freeAlgebraLePow]

private theorem leadIdentity_7 (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g (n + 1) (N + 1)) = lead c n N (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) := by
  have cons : ∀ x : Fin n → M.W, supportMonomial_16 c (n + 1) (N + 1) (Fin.cons 0 x) = supportMonomial_16 c n N x := fun x => by
    simp [supportMonomial_16, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [iffIffSub_3, iffIffSub_3, leadIff (infLeRightLe _ _), leadIff (infLeRightLe _ _),
    addEqPow_7 𝔟 _ hg (botIdentity_6 c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, arithmeticActionCons, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, arithmeticActionCons, cons]⟩

private theorem leadIdentity_8 (h : N - n < -c.R) :
    lead c (n + 1) N (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g (n + 1) N) = lead c n N (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) := by
  have init : ∀ x : Fin (n + 1) → M.W, supportMonomial_16 c (n + 1) N x = supportMonomial_16 c n N (arithmeticAction M.W (trunc K n (n + 1)) x) :=
    fun x => by
      rw [arithmeticActionEqCastLE n.le_succ, supportMonomial_16, Fin.sum_univ_castSucc, Fin.val_last, valueEqZero_175 h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [iffIffSub_3, iffIffSub_3, leadIff (infLeRightLe _ _), leadIff (infLeRightLe _ _),
    ← truncIdentity_10 𝔟 _ hg (topIdentity_8 c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩

theorem leadIdentity_2 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) = detLogIff 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩ : ∃ b, n = 2 * c.R + 1 + a + b := ⟨n - (2 * c.R + 1 + a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, leadIdentity_8 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [detLogIff, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← leadIdentity_7 𝔟 hg (N := c.R + a) (by omega), Nat.cast_succ, add_assoc (c.R : ℤ)]
      rfl

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
