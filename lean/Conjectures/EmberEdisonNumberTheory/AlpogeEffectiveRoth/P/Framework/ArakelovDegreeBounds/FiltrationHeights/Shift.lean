module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace ArithmeticProofFramework.PadicValIntPureTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem ClosedImpl BinaryForms ArithmeticGaussianGeometry

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := monomialRow (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := polyMulMatrix X n n

theorem depIdentity_2 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by simp [monomialRow]
theorem addIdentity_216 {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    polyMulMatrix (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  rw [polyMulMatrix, ← pow_succ', coeff_X_pow]
theorem matrixIdentity_116 (u : ℤ) (e : ℕ) : intMatrixCast ℚ (ev u e) = monomialRow ((u : ℚ), 1) e := by
  ext k i
  simp [monomialRow]
theorem shiftIdentity_3 (n : ℕ) : intMatrixCast ℚ (shift n) = polyMulMatrix X n n := by
  ext r i
  simp [addIdentity_216]
theorem truncIdentity_2 (n e : ℕ) : intMatrixCast ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [trunc]

theorem uDvdSub (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa only [depIdentity_2, sub_zero] using sub_dvd_pow_sub_pow u 0 i
private theorem prodDvdEval (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, u ^ (r : ℕ) * if (r : ℕ) = m then 1 else 0 := by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e), mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne, mul_zero], sub_zero]
    exact pow_dvd_pow u h
theorem powDvdTrunc (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  simpa only [Matrix.mul_apply, depIdentity_2, trunc] using prodDvdEval u n i
theorem powDvdMatrix (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i - (0 : Matrix Unit (Fin n) ℤ) k i := by
  have := prodDvdEval u n (i + 1)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, depIdentity_2, addIdentity_216, Matrix.zero_apply,
    sub_zero, smul_eq_mul, pow_succ'] using this

theorem univLeZ {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι : Type} [Fintype ι] (V : ι → M.Sub Unit)
    (c : Matrix Unit ι R) {Z : M.Sub Unit} (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).comap (matrixInProof_76 R fun _ : Unit => j)).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction M.W c x = ∑ j, arithmeticAction M.W (c () j • (1 : Matrix Unit Unit R)) fun _ => x j := by
    funext k
    simp [arithmeticActionEqSum]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_, comapSubmoduleIff_4.1 (infIff.1 hx j hj), rfl⟩

theorem addBound_108 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (piSubspace fun j : Fin n => U (j + (i + 1))).map (polyMulMatrix X n n) ≤ piSubspace fun j : Fin n => U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquivIdentity _ _).2 fun r => ?_
  have e : (fun _ : Unit => arithmeticAction M.W (polyMulMatrix (X : K[X]) n n) x r) =
      ∑ j, polyMulMatrix (X : K[X]) n n r j • fun _ : Unit => x j := by
    funext
    simp [arithmeticActionEqSum]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [addIdentity_216]
  split_ifs with h
  · rw [one_smul, h, add_right_comm]
    exact (iffEquivIdentity _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _

variable {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padicValIntIdentity_2 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  have := Fact.mk ℓ.2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul, padicValInt]

include hu

theorem relBound_16 (Γ : A.M.Sub (Fin e)) (hlg : FiniteMassSubmoduleSystem.rank (rationalImage (ev u e) Γ) = FiniteMassSubmoduleSystem.rank (rationalImage (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.realize ℓ (rationalImage (ev u e) Γ)) ((A.realize ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.scale (n * padicValInt ℓ u) (A.realize ℓ (rationalImage (ev u e) Γ))) ≤ n * A.localImageDefectENNReal ℓ (ev 0 e) Γ := by
  have hΓ := (A.isPure_and_localRank_eq_rank ℓ Γ).1
  refine (relBound_18 (A.isPure_and_localRank_eq_rank ℓ _).1.1 ((A.pl ℓ).T.map_mem_C _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [relIdentity_28 (A.isPure_and_localRank_eq_rank ℓ _).1 (A.isPure_and_localRank_eq_rank ℓ (rationalImage (ev 0 e) Γ)).1
    (by rw [(A.isPure_and_localRank_eq_rank ℓ _).2, (A.isPure_and_localRank_eq_rank ℓ _).2, hlg]) (A.map_realize_le ℓ _ Γ) (A.map_realize_le ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (padicValIntBound (A.subgroupEquivProd ℓ) hu (uDvdSub u) hΓ.2.1) le_sup_right)
      (sup_le (padicValIntBound (A.subgroupEquivProd ℓ) hu (fun k i => dvd_sub_comm.1 (uDvdSub u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.relBound _ le_sup_left

theorem grpOverBound {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (hJImpl : rationalImage (trunc ℤ n e) Γ ≤ H) :
    (A.realize ℓ Γ).map (ev u e) ≤ (A.realize ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.scale (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← padicValIntIdentity_2]
  refine (padicValIntBound (A.subgroupEquivProd ℓ) (pow_ne_zero n hu) (powDvdTrunc u n) (A.isPure_and_localRank_eq_rank ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.hIdentity]
  exact monoIdentity _ ((A.map_realize_le ℓ _ Γ).trans ((A.realize ℓ).mono hJImpl))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (hRingHomIdentity_2 : ∀ i : ℕ, (A.pl ℓ).T.scale (i * padicValInt ℓ u) (A.realize ℓ (U i)) ≤ 𝔫)
include mono top hRingHomIdentity_2

theorem relLeENNReal_3 {H : A.M.Sub (Fin n)} (hN : rationalImage (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.realize ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank (M := A.M) (H ⊓ piSubspace fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ piSubspace fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, subEqTop, inf_top_eq]
  have low : (A.pl ℓ).T.scale (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padicValIntIdentity_2, ← subIdentity_2, ← top]
    exact hRingHomIdentity_2 n
  have h := relLeENNReal_4 (H := fun i => A.realize ℓ (F i)) (Z := 𝔫.comap (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.isPure_and_localRank_eq_rank ℓ _).1)
    (fun i => (A.realize ℓ).mono (inf_le_inf_left H (subTopUniqueLe fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.isPure_and_localRank_eq_rank ℓ _).2, (A.isPure_and_localRank_eq_rank ℓ _).2, last, ← MeasuredSubmoduleSystem.relIdentity_6] at h
  ·
    refine ((A.realize ℓ).mono inf_le_right).trans (comapSubmoduleIff.1 ?_)
    rw [grpOverEqUniv]
    refine univLeZ _ _ fun j => ?_
    rw [depIdentity_2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPure_and_localRank_eq_rank ℓ _).1.1 _ (pow_ne_zero _ hu), padicValIntIdentity_2]
    exact hRingHomIdentity_2 j
  ·
    have pure := (A.isPure_and_localRank_eq_rank ℓ (F (i + 1))).1
    rw [← A.map_smul_eq_scale_padicValInt ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (addBound_21 _ _ _).trans (sup_le_sup ((A.map_realize_le ℓ _ _).trans ((A.realize ℓ).mono ?_)) (comapSubmoduleIff.1 ?_))
    · refine (leInfInfLeLeftLe _ _ _).trans (inf_le_inf hN ?_)
      rw [shiftIdentity_3]
      exact addBound_108 U n i
    · rw [Sub.hIdentity]
      refine (padicValIntBound (A.subgroupEquivProd ℓ) (pow_ne_zero n hu) (powDvdMatrix u) pure.2.1).trans ?_
      rwa [matrixEqBot, bot_sup_eq]

theorem relGrpOver_7 {Γ : A.M.Sub (Fin e)} (hlg : FiniteMassSubmoduleSystem.rank (rationalImage (ev u e) Γ) = FiniteMassSubmoduleSystem.rank (rationalImage (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (hJImpl : rationalImage (trunc ℤ n e) Γ ≤ H) (hN : rationalImage (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.realize ℓ (rationalImage (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank (M := A.M) (H ⊓ piSubspace fun j : Fin n => U j)) ≤
      n * A.localImageDefectENNReal ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank H) := by
  have low : (A.pl ℓ).T.scale (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← subIdentity_2, ← top]
    exact hRingHomIdentity_2 n
  have pure := (A.isPure_and_localRank_eq_rank ℓ (rationalImage (ev u e) Γ)).1
  have mid : (A.realize ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.scale (n * padicValInt ℓ u) (A.realize ℓ (rationalImage (ev u e) Γ)) ≤
      (A.pl ℓ).T.scale (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.realize ℓ H).map (ev u n) :=
    sup_le ((grpOverBound ℓ hu hJImpl).trans_eq (sup_comm _ _))
      (((monotoneInProof _ pure.1 hSSIdentityMem).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.relBound_3 mid 𝔫
  rw [MeasuredSubmoduleSystem.relIdentity_9 _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.relBound_2 _ _ 𝔫).trans (add_le_add (relBound_16 ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (relLeENNReal_3 ℓ hu mono top hRingHomIdentity_2 hN)

end ArithmeticProofFramework.PadicValIntPureTheory
