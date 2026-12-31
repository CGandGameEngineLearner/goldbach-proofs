import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Tangent

namespace OrbitFil

open LinearMap LieAlgebra

variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]

def C (U : LieSubalgebra K L) : ℕ → Submodule K L
  | 0 => U.toSubmodule
  | n+1 => Submodule.span K {z : L | ∃ u ∈ U, ∃ x ∈ C U n, ⁅u,x⁆ = z}

lemma step {U : LieSubalgebra K L} {n : ℕ} {x y : L}
    (hx : x ∈ U) (hy : y ∈ C U n) : ⁅x,y⁆ ∈ C U (n+1) :=
  Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

lemma antiC (U : LieSubalgebra K L) : Antitone (C U) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    rw [C]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact U.lie_mem hx hy
  | succ n ih =>
    rw [C]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact step hx (ih hy)

lemma subC (U : LieSubalgebra K L) (i : ℕ) :
    C U i ≤ (LieModule.lowerCentralSeries K U L i).toSubmodule := by
  induction i with
  | zero => exact fun x _ => LieSubmodule.mem_top x
  | succ i ih =>
    rw [C,LieModule.lowerCentralSeries_succ]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨x,hx⟩ : U)) (ih hy)

lemma engel [FiniteDimensional K L] (U : LieSubalgebra K L)
    (nil : ∀ x ∈ U, IsNilpotent (ad K L x)) :
    ∃ n, LieModule.lowerCentralSeries K U L n = ⊥ :=
  (LieModule.isNilpotent_iff K U L).mp
    ((LieModule.isNilpotent_iff_forall' (R:=K) (L:=U) (M:=L)).mpr (fun x => nil _ x.property))

lemma coiso [FiniteDimensional K L] (B : LinearMap.BilinForm K L)
    (inv : ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆)
    (p : Submodule K L) (U : LieSubalgebra K L)
    (norm : ∀ x, x ∈ p ↔ ∀ u ∈ U, ⁅x,u⁆ ∈ U)
    (rad : U.toSubmodule = p ⊓ B.orthogonal p)
    (nil : ∀ x ∈ U, IsNilpotent (ad K L x)) : B.orthogonal p = U.toSubmodule := by
  have hu : U.toSubmodule ≤ p := by rw [rad]; exact inf_le_left
  refine le_antisymm ?_ (by rw [rad]; exact inf_le_right)
  obtain ⟨n,hn⟩ := engel U nil
  let D := LieModule.lowerCentralSeries K U L
  have down (j : ℕ) : ∀ i, i+j=n → ∀ x ∈ B.orthogonal p, x ∈ D i → x ∈ U := by
    induction j with
    | zero =>
      intro i h x _ hx
      have e : D i = ⊥ := by rw [show i = n by omega]; exact hn
      rw [e, LieSubmodule.mem_bot] at hx
      rw [hx]
      exact U.zero_mem
    | succ j ih =>
      intro i eq x hx dx
      have xp : x ∈ p := by
        apply (norm x).mpr
        intro u h
        rw [← lie_skew]
        apply U.neg_mem
        apply ih (i+1) (by omega)
        · intro v hv
          rw [← inv]
          exact hx _ (hu ((norm v).mp hv u h))
        · unfold D
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨u,h⟩ : U)) dx
      change x ∈ U.toSubmodule
      rw [rad]
      exact ⟨xp,hx⟩
  exact fun x hx => down n 0 (by omega) x hx (LieSubmodule.mem_top x)

def F (B : LinearMap.BilinForm K L) (U : LieSubalgebra K L) (i : ℤ) : Submodule K L :=
  if 0 < i then C U (i-1).toNat else B.orthogonal (C U (-i).toNat)

variable {B : LinearMap.BilinForm K L} {U : LieSubalgebra K L}
lemma pos (n : ℕ) : F B U (n+1) = C U n := by
  simp [F]
lemma neg (n : ℕ) : F B U (-(n:ℤ)) = B.orthogonal (C U n) := by
  simp [F]

lemma dual [FiniteDimensional K L] (sm : B.IsSymm) (nd : B.Nondegenerate) (U : LieSubalgebra K L)
    (i : ℤ) : B.orthogonal (F B U i) = F B U (1-i) := by
  by_cases h : 0 < i
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n+1 := ⟨(i-1).toNat,by omega⟩
    rw [pos, show 1 - ((n:ℤ)+1) = -n by omega, neg]
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -(n:ℤ) := ⟨(-i).toNat,by omega⟩
  rw [neg, LinearMap.BilinForm.orthogonal_orthogonal nd sm.isRefl,
    show 1 - -(n:ℤ) = n+1 by omega, pos]

lemma bounded [FiniteDimensional K L] (B : LinearMap.BilinForm K L)
    (hn : ∀ x ∈ U, IsNilpotent (ad K L x)) :
    ∃ n : ℕ, F B U (-(n:ℤ)) = ⊤ ∧ F B U (n:ℤ) = ⊥ := by
  obtain ⟨n,he⟩ := engel U hn
  have zero : C U n = ⊥ := by
    have t := subC U n
    rw [he, LieSubmodule.bot_toSubmodule] at t
    exact le_bot_iff.mp t
  have e : C U (n+1) = ⊥ :=
    le_bot_iff.mp ((antiC U (Nat.le_succ n)).trans_eq zero)
  refine ⟨n+1,?_,?_⟩
  · rw [neg, e, LinearMap.BilinForm.orthogonal_bot]
  · rw [Nat.cast_add,Nat.cast_one,pos, zero]

lemma ant (sub : U.toSubmodule ≤ B.orthogonal U.toSubmodule) : Antitone (F B U) := by
  intro i j h
  unfold F
  split_ifs with hj hi hi
  · exact antiC U (by omega)
  · exact (antiC U (Nat.zero_le _)).trans
      (sub.trans (LinearMap.BilinForm.orthogonal_le (antiC U (Nat.zero_le _))))
  · omega
  · exact LinearMap.BilinForm.orthogonal_le (antiC U (by omega))

lemma first (inv : ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆)
    (normal : ∀ x ∈ B.orthogonal U.toSubmodule, ∀ u ∈ U, ⁅x,u⁆ ∈ U)
    (j : ℤ) (x y : L) (hx : x ∈ U) (hy : y ∈ F B U j) : ⁅x,y⁆ ∈ F B U (1+j) := by
  by_cases h : 0 < j
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = n+1 := ⟨(j-1).toNat,by omega⟩
    rw [pos] at hy
    rw [show 1 + ((n:ℤ)+1) = ((n+1:ℕ):ℤ) + 1 by omega, pos]
    exact step hx hy
  by_cases z : j = 0
  · subst j
    rw [← show -(0:ℤ) = 0 by simp] at hy
    change y ∈ F B U (-(↑(0:ℕ) : ℤ)) at hy
    rw [neg] at hy
    rw [← lie_skew]
    exact U.neg_mem (normal _ hy _ hx)
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = -((n+1:ℕ):ℤ) := ⟨(-j-1).toNat,by omega⟩
  rw [neg] at hy
  rw [show 1 + -((n+1:ℕ):ℤ) = -(n:ℤ) by omega, neg]
  intro v hv
  rw [← inv]
  apply hy
  rw [← lie_skew]
  exact (C U (n+1)).neg_mem (step hx hv)

lemma nonneg (inv : ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆)
    (normal : ∀ x ∈ B.orthogonal U.toSubmodule, ∀ u ∈ U, ⁅x,u⁆ ∈ U)
    (n : ℕ) (j : ℤ) (x y : L) (hx : x ∈ C U n) (hy : y ∈ F B U j) :
    ⁅x,y⁆ ∈ F B U (n+1+j) := by
  induction n generalizing j x y with
  | zero => simpa using first inv normal j x y hx hy
  | succ n ih =>
    rw [C] at hx
    induction hx using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨u,hu,v,hv,rfl⟩ := ht
      rw [lie_lie]
      apply Submodule.sub_mem
      · rw [show ((n+1:ℕ):ℤ)+1+j = 1+(n+1+j) by omega]
        exact first inv normal _ _ _ hu (ih _ _ _ hv hy)
      · rw [show ((n+1:ℕ):ℤ)+1+j = n+1+(1+j) by omega]
        exact ih _ _ _ hv (first inv normal _ _ _ hu hy)
    | zero => rw [zero_lie]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ c ha

lemma br [FiniteDimensional K L] (sm : B.IsSymm) (nd : B.Nondegenerate)
    (inv : ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆)
    (normal : ∀ x ∈ B.orthogonal U.toSubmodule, ∀ u ∈ U, ⁅x,u⁆ ∈ U)
    (i j : ℤ) (x y : L) (hx : x ∈ F B U i) (hy : y ∈ F B U j) :
    ⁅x,y⁆ ∈ F B U (i+j) := by
  have key : ∀ (s t : ℤ), 0 < s → ∀ u v, u ∈ F B U s → v ∈ F B U t →
      ⁅u,v⁆ ∈ F B U (s+t) := by
    intro s t hs u v hu hv
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, s = n+1 := ⟨(s-1).toNat,by omega⟩
    rw [pos] at hu
    exact nonneg inv normal _ _ _ _ hu hv
  by_cases hi : 0 < i
  · exact key i j hi _ _ hx hy
  by_cases hj : 0 < j
  · rw [← lie_skew,add_comm]
    exact Submodule.neg_mem _ (key j i hj _ _ hy hx)
  have d (t) : F B U t = B.orthogonal (F B U (1-t)) := by
    rw [dual sm nd, sub_sub_cancel]
  rw [d (i+j)]
  intro z hz
  rw [← inv]
  have hm := key _ _ (show 0 < 1-(i+j) by omega) z x hz hx
  rw [show 1-(i+j)+i = 1-j by omega] at hm
  rw [d j] at hy
  exact hy _ hm

lemma stable [FiniteDimensional K L] (σ : L ≃ₗ⁅K⁆ L)
    (iso : ∀ x y, B (σ x) (σ y) = B x y) (su : ∀ x ∈ U, σ x ∈ U) :
    ∀ i : ℤ, ∀ x ∈ F B U i, σ x ∈ F B U i := by
  have posC (n : ℕ) : ∀ x ∈ C U n, σ x ∈ C U n := by
    induction n with
    | zero => exact su
    | succ n ih =>
      intro x hx
      rw [C] at hx
      induction hx using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨u,hu,v,hv,rfl⟩ := ht
        rw [σ.map_lie]
        exact step (su _ hu) (ih _ hv)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  intro i x hx
  unfold F at *
  split_ifs at *
  · exact posC _ _ hx
  · let n := (-i).toNat
    let T := σ.toLinearEquiv.toLinearMap.restrict (posC n)
    have sur : Function.Surjective T := LinearMap.surjective_of_injective
      (fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h)))
    intro y hy
    obtain ⟨z,hz⟩ := sur ⟨y,hy⟩
    have e : σ z.val = y := congrArg Subtype.val hz
    rw [← e,iso]
    exact hx _ z.property

theorem filtration [FiniteDimensional K L] (B : LinearMap.BilinForm K L)
    (sm : B.IsSymm) (nd : B.Nondegenerate)
    (inv : ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆)
    (p : Submodule K L) (U : LieSubalgebra K L)
    (norm : ∀ x, x ∈ p ↔ ∀ u ∈ U, ⁅x,u⁆ ∈ U)
    (rad : U.toSubmodule = p ⊓ B.orthogonal p)
    (nil : ∀ x ∈ U, IsNilpotent (ad K L x)) :
    ∃ F : ℤ → Submodule K L, F 0 = p ∧ F 1 = U.toSubmodule ∧ Antitone F ∧
      (∃ n : ℕ, F (-(n:ℤ)) = ⊤ ∧ F (n:ℤ) = ⊥) ∧
      (∀ (i j : ℤ) (x y : L), x ∈ F i → y ∈ F j → ⁅x,y⁆ ∈ F (i+j)) ∧
      (∀ i : ℤ, B.orthogonal (F i) = F (1-i)) ∧
      (∀ σ : L ≃ₗ⁅K⁆ L, (∀ x y, B (σ x) (σ y) = B x y) →
        (∀ x ∈ U, σ x ∈ U) → ∀ i : ℤ, ∀ x ∈ F i, σ x ∈ F i) := by
  have ou : B.orthogonal U.toSubmodule = p := by
    rw [← coiso B inv p U norm rad nil, LinearMap.BilinForm.orthogonal_orthogonal nd sm.isRefl]
  have sub : U.toSubmodule ≤ B.orthogonal U.toSubmodule := by
    rw [ou, rad]
    exact inf_le_left
  have no : ∀ x ∈ B.orthogonal U.toSubmodule, ∀ u ∈ U, ⁅x,u⁆ ∈ U := by
    rw [ou]
    exact fun x => (norm x).mp
  exact ⟨F B U, ou, rfl, ant sub, bounded B nil, br sm nd inv no, dual sm nd U,
    fun σ h hs => stable σ h hs⟩

end OrbitFil
-- The interpolation and rational trace argument below are adapted from
-- Mathlib.Algebra.Lie.CartanCriterion (the normalizer criterion is new).
/-
Copyright (c) 2026 Janos Wolosz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Janos Wolosz
-/

namespace OrbitCartan
open Algebra Function LieAlgebra LinearMap Module Module.End Polynomial
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

lemma exists_polynomial_eval_sub_aux
    {ι R K : Type*} [Finite ι] [CommRing R] [Field K] [Algebra R K]
    {E : Submodule R K} (a : ι → K) (ha : ∀ i, a i ∈ E) (f : E →+ R) :
    ∃ r : K[X], ∀ i j, r.eval (a i - a j) =
      algebraMap R K (f ⟨a i, ha i⟩) - algebraMap R K (f ⟨a j, ha j⟩) := by
  suffices ∀ (ij kl : ι × ι) (hij : a ij.1 - a ij.2 = a kl.1 - a kl.2),
      algebraMap R K (f ⟨a ij.1, ha ij.1⟩) - algebraMap R K (f ⟨a ij.2, ha ij.2⟩) =
      algebraMap R K (f ⟨a kl.1, ha kl.1⟩) - algebraMap R K (f ⟨a kl.2, ha kl.2⟩) by
    obtain ⟨r, hr⟩ := (Polynomial.exists_eval_eq_iff _ _).mpr this
    exact ⟨r, fun i j ↦ hr (i, j)⟩
  rintro ⟨i, j⟩ ⟨k, l⟩ hij
  have heq : (⟨a i, ha i⟩ - ⟨a j, ha j⟩ : E) = ⟨a k, ha k⟩ - ⟨a l, ha l⟩ := Subtype.ext hij
  rw [← (algebraMap R K).map_sub, ← (algebraMap R K).map_sub, ← map_sub, ← map_sub, heq]


theorem nil {K M : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (X0 : End K M)
    (orth : ∀ y : End K M, (∃ q : K[X], q.aeval (ad K _ X0) = ad K _ y) →
        trace K M (X0 * y) = 0) : IsNilpotent X0 := by
  /- Using Jordan-Chevalley, let `s` and `n` be the semisimple and nilpotent parts of `X0`. -/
  obtain ⟨n, hn_adj, s, hns, hn_nil, hs_ss, hX_ns⟩ := X0.exists_isNilpotent_isSemisimple
  replace hns : Commute n s :=
    commute_of_mem_adjoin_singleton_of_commute hns (commute_of_mem_adjoin_self hn_adj).symm
  /- It suffices to prove `s = 0`. -/
  suffices s = 0 by aesop
  classical
  /- Decompose `M` as a direct sum of eigenspaces of `s`. -/
  let eigenDecomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    s.eigenspaces_iSupIndep hs_ss.iSup_eigenspace_eq_top
  let I := (ν : K) × Fin (finrank K (s.eigenspace ν))
  let v : Basis I K M := eigenDecomp.collectedBasis fun μ ↦ finBasis K (s.eigenspace μ)
  have : Fintype I := FiniteDimensional.fintypeBasisIndex v
  let μ : I → K := Sigma.fst
  have hsv (i : I) : s (v i) = μ i • v i :=
    mem_eigenspace_iff.mp (eigenDecomp.collectedBasis_mem _ i)
  /- Let `E ⊆ K` be the `ℚ`-submodule of scalars spanned by the eigenvalues of `s`. -/
  let E : Submodule ℚ K := Submodule.span ℚ (Set.range μ)
  have hμ (i : I) : μ i ∈ E := Submodule.subset_span (Set.mem_range_self i)
  /- It suffices to prove that the `ℚ`-dual of `E` is trivial.  This can be regarded as a trick to
     handle the fact that our scalars `K` are not ordered. -/
  suffices ∀ f : Dual ℚ E, f = 0 by
    suffices ∀ ν, s.HasEigenvalue ν → ν = 0 from hs_ss.eq_zero_iff_forall_eigenvalue.mpr this
    intro ν hν
    have : Nontrivial (s.eigenspace ν) :=
      Submodule.nontrivial_iff_ne_bot.mpr (hasEigenvalue_iff.mp hν)
    replace hν : ν ∈ E := Submodule.subset_span ⟨⟨ν, ⟨0, finrank_pos⟩⟩, rfl⟩
    have : Subsingleton E := (subsingleton_dual_iff ℚ).mp ⟨by aesop⟩
    simpa using! Subsingleton.elim (⟨ν, hν⟩ : E) 0
  intro f
  /- It suffices to show that any `f : Dual ℚ E` vanishes on all the eigenvalues of `s`. -/
  suffices ∀ i, f ⟨μ i, hμ i⟩ = 0 by
    rw [Submodule.linearMap_eq_zero_iff_of_eq_span f rfl]
    rintro ⟨-, ⟨i, rfl⟩⟩
    exact this i
  /- We will deduce this by proving that the sum of the squares of all such values vanishes. -/
  suffices ∑ i, f ⟨μ i, hμ i⟩ ^ 2 = 0 from fun i ↦ eq_zero_of_pow_eq_zero <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp this i (Finset.mem_univ _)
  /- Which will follow from the fact that the following `f`-linear expression vanishes. -/
  suffices ∑ i, (f ⟨μ i, hμ i⟩) • (⟨μ i, hμ i⟩ : E) = 0 by
    simpa only [map_sum, map_zero, map_smul, sq] using! f.congr_arg this
  let fμ (i : I) : K := f ⟨μ i, hμ i⟩
  /- Defining `fμ i = f ⟨μ i, hμ i⟩`, we can restate our goal as `∑ i, fμ i * μ i = 0`. -/
  suffices ∑ i, fμ i * μ i = 0 by simp [Subtype.ext_iff, fμ, ← this, smul_def]
  /- We will do this by constructing endomorphism `y` such that `trace K M (X0 * y) = 0` and also
     `trace K M (X0 * y) = ∑ i, fμ i * μ i`. -/
  suffices ∃ y : End K M, trace K M (X0 * y) = 0 ∧ trace K M (X0 * y) = ∑ i, fμ i * μ i by grind
  /- We define `y` diagonal wrt our basis `v` and takes the values `fμ` on the diagonal. -/
  let y : End K M := (Matrix.diagonal fμ).toLin v v
  have hyv (i : I) : y (v i) = fμ i • v i :=
    mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal fμ i v).1
  /- Using Lagrange interpolation, we can show that the representation is stable under `y`. -/
  have hqy : ∃ q : K[X], q.aeval (ad K _ X0) = ad K _ y := by
      obtain ⟨r, hr⟩ : ∃ r : K[X], r.aeval (ad K _ s) = ad K _ y := by
        have h₁ (i j : I) : ⁅s, v.end (i, j)⁆ = (μ i - μ j) • v.end (i, j) := by
          rw [instLieRingModule_eq, v.lie_end_of_apply_eq_smul μ s hsv]
        have h₂ (i j : I) : ⁅y, v.end (i, j)⁆ = (fμ i - fμ j) • v.end (i, j) := by
          rw [instLieRingModule_eq, v.lie_end_of_apply_eq_smul fμ y hyv]
        obtain ⟨r, hr⟩ := exists_polynomial_eval_sub_aux μ hμ f
        refine ⟨r, v.end.ext fun ⟨i, j⟩ ↦ ?_⟩
        rw [ad_apply, ← instLieRingModule_eq, aeval_apply_of_mem_apply_eq_smul (h₁ i j), hr, h₂]
        rfl
      obtain ⟨p, hp⟩ : ∃ p : K[X], p.aeval (ad K _ X0) = ad K _ s :=
        adjoin_mem_exists_aeval K _ <| by
          simpa only [← hX_ns] using! ad_mem_adjoin_of_isSemisimple hns hn_nil hs_ss
      exact ⟨r.comp p, by rw [aeval_comp, hp, hr]⟩
  /- Using Lagrange interpolation again we can show that `n` and `y` commute. -/
  have hny_comm : Commute n y := by
    suffices y ∈ K[s] from commute_of_mem_adjoin_singleton_of_commute this hns
    rw [adjoin_singleton_eq_range_aeval]
    obtain ⟨q, hq⟩ : ∃ q : K[X], ∀ i, q.eval (μ i) = fμ i :=
      (Polynomial.exists_eval_eq_iff μ fμ).mpr <| by aesop
    refine ⟨q, v.ext fun i ↦ ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply_of_mem_apply_eq_smul (hsv i), hq, hyv]
  /- By general results we need only prove `trace K M (X0 * y) = ∑ i, fμ i * μ i`. -/
  suffices trace K M (X0 * y) = ∑ i, fμ i * μ i from
    ⟨y, orth y hqy, this⟩
  /- And this is an easy calculation. -/
  have htr_n : trace K M (n * y) = 0 :=
    (isNilpotent_trace_of_isNilpotent (hny_comm.isNilpotent_mul_right hn_nil)).eq_zero
  have htr_s : trace K M (s * y) = ∑ i, fμ i * μ i := by
    rw [trace_eq_matrix_trace _ v, Matrix.trace]
    exact Finset.sum_congr rfl <| by simp [toMatrix_apply, hyv, hsv]
  rw [hX_ns, add_mul, map_add, htr_n, htr_s, zero_add]


variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]

lemma stable (U : LieSubalgebra K L) (x : L) (hx : x ∈ U.normalizer)
    (y : End K L) (q : K[X]) (hq : q.aeval (ad K _ (ad K L x)) = ad K _ y)
    (u : L) (hu : u ∈ U) : ∃ v ∈ U, ad K L v = ⁅y, ad K L u⁆ := by
  let S := U.toSubmodule.map (ad K L).toLinearMap
  have h : ad K L u ∈ S := ⟨u,hu,rfl⟩
  change ⁅y,ad K L u⁆ ∈ S
  rw [show ⁅y,ad K L u⁆ = ad K _ y (ad K L u) from rfl, ← hq]
  apply q.aeval_apply_smul_mem_of_le_comap h _ ?_
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨⁅x,w⁆,(U.mem_normalizer_iff _).mp hx _ hw, LieHom.map_lie (ad K L) x w⟩

lemma radical_nil [FiniteDimensional K L] [IsAlgClosed K] [CharZero K]
    (nd : (killingForm K L).Nondegenerate)
    (U : LieSubalgebra K L) (x : L) (hx : x ∈ U.normalizer)
    (ort : x ∈ (killingForm K L).orthogonal U.normalizer.toSubmodule) :
    IsNilpotent (ad K L x) := by
  apply nil
  rintro y ⟨q,hq⟩
  let ell : Module.Dual K L :=
    { toFun := fun a => LinearMap.trace K L (y * ad K L a)
      map_add' := by intros; simp only [map_add,mul_add]
      map_smul' := by intros; simp only [map_smul,mul_smul_comm,RingHom.id_apply] }
  obtain ⟨z,hz⟩ := ((killingForm K L).toDual nd).surjective ell
  have eq (a : L) : killingForm K L z a = LinearMap.trace K L (y * ad K L a) :=
    DFunLike.congr_fun hz a
  have zn : z ∈ U.normalizer := by
    rw [U.mem_normalizer_iff]
    intro u hu
    obtain ⟨v,hv,ev⟩ := stable U x hx y q hq u hu
    have t : ⁅z,u⁆ = v := by
      apply ((killingForm K L).toDual nd).injective
      apply LinearMap.ext
      intro a
      change killingForm K L ⁅z,u⁆ a = killingForm K L v a
      rw [show killingForm K L ⁅z,u⁆ a = killingForm K L z ⁅u,a⁆ from
        LieModule.traceForm_apply_lie_apply K L L z u a,eq,
        show ad K L ⁅u,a⁆ = ⁅ad K L u,ad K L a⁆ from LieHom.map_lie (ad K L) u a,
        ← LinearMap.trace_lie_mul_eq, ← ev]
      rfl
    exact t.symm ▸ hv
  rw [LinearMap.trace_mul_comm, ← eq]
  exact ort z zn

end OrbitCartan

namespace OrbitIter
open LieAlgebra Module

variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

noncomputable def up (U : LieSubalgebra K L) : LieSubalgebra K L where
  toSubmodule := U.normalizer.toSubmodule ⊓
    (killingForm K L).orthogonal U.normalizer.toSubmodule
  lie_mem' := by
    rintro x y ⟨hx,_⟩ ⟨hy,oy⟩
    refine ⟨U.normalizer.lie_mem hx hy,?_⟩
    intro z hz
    rw [← LieModule.traceForm_apply_lie_apply K L L]
    exact oy _ (U.normalizer.lie_mem hz hx)

omit [FiniteDimensional K L] in
lemma stable {U : LieSubalgebra K L} (x : L) (hx : x ∈ U.normalizer)
    (n : ℕ) (y : L) (hy : y ∈ LieModule.lowerCentralSeries K U L n) :
    ⁅x,y⁆ ∈ LieModule.lowerCentralSeries K U L n := by
  induction n generalizing y with
  | zero => exact LieSubmodule.mem_top _
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ] at hy ⊢
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,_,v,hv,rfl⟩ := ha
      change ⁅x,⁅u.val,v⁆⁆ ∈ _
      rw [leibniz_lie]
      apply add_mem
      · exact LieSubmodule.lie_mem_lie
          (LieSubmodule.mem_top (⟨⁅x,u.val⁆, (U.mem_normalizer_iff x).mp hx _ u.property⟩ : U)) hv
      · exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (ih v hv)
    | zero => rw [lie_zero]; exact LieSubmodule.zero_mem _
    | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    | smul c a _ ha => rw [lie_smul]; exact SMulMemClass.smul_mem c ha

lemma larger (U : LieSubalgebra K L)
    (hn : ∀ x ∈ U, IsNilpotent (ad K L x)) : U ≤ up U := by
  have e : LieModule.IsNilpotent U L :=
    (LieModule.isNilpotent_iff_forall' (R:=K) (L:=U) (M:=L)).mpr (fun x => hn _ x.property)
  obtain ⟨n,hz⟩ := (LieModule.isNilpotent_iff K U L).mp e
  intro u hu
  refine ⟨U.le_normalizer hu,?_⟩
  intro x hx
  have hit (i : ℕ) (y : L) :
      ((ad K L x * ad K L u)^i) y ∈ LieModule.lowerCentralSeries K U L i := by
    induction i with
    | zero => exact LieSubmodule.mem_top _
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      apply stable x hx
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨u,hu⟩ : U)) ih
  have np : IsNilpotent (ad K L x * ad K L u) := by
    refine ⟨n, LinearMap.ext (fun y => ?_)⟩
    have z := hit n y
    rw [hz,LieSubmodule.mem_bot] at z
    exact z
  exact (LinearMap.isNilpotent_trace_of_isNilpotent np).eq_zero

lemma preserve {T : Submodule K L} (σ : L ≃ₗ⁅K⁆ L)
    (hs : ∀ x ∈ T, σ x ∈ T) : ∀ y ∈ T, ∃ x ∈ T, σ x = y := by
  let A := σ.toLinearEquiv.toLinearMap.restrict hs
  have sur : Function.Surjective A := LinearMap.surjective_of_injective
    (fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h)))
  intro y hy
  obtain ⟨x,e⟩ := sur ⟨y,hy⟩
  exact ⟨x,x.property,congrArg Subtype.val e⟩

lemma stable_up {U : LieSubalgebra K L} (σ : L ≃ₗ⁅K⁆ L)
    (hs : ∀ x ∈ U, σ x ∈ U) : ∀ x ∈ up U, σ x ∈ up U := by
  have nrm : ∀ x ∈ U.normalizer, σ x ∈ U.normalizer := by
    intro x hx
    rw [U.mem_normalizer_iff]
    intro y hy
    obtain ⟨z,hz,rfl⟩ := preserve (T := U.toSubmodule) σ hs _ hy
    rw [← σ.map_lie]
    exact hs _ ((U.mem_normalizer_iff _).mp hx _ hz)
  rintro x ⟨hx,ox⟩
  refine ⟨nrm x hx,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := preserve (T := U.normalizer.toSubmodule) σ nrm _ hy
  change killingForm K L (σ z) (σ x) = 0
  rw [killingForm_of_equiv_apply]
  exact ox _ hz

theorem saturate (A : LieSubalgebra K L)
    (ha : ∀ x ∈ A, IsNilpotent (ad K L x))
    (nil : ∀ U : LieSubalgebra K L, ∀ x ∈ up U, IsNilpotent (ad K L x)) :
    ∃ U : LieSubalgebra K L, A ≤ U ∧ (∀ x ∈ U, IsNilpotent (ad K L x)) ∧
      (∀ σ : L ≃ₗ⁅K⁆ L, (∀ x ∈ A, σ x ∈ A) → ∀ x ∈ U, σ x ∈ U) ∧
      U.toSubmodule = U.normalizer.toSubmodule ⊓
        (killingForm K L).orthogonal U.normalizer.toSubmodule := by
  classical
  let good (U : LieSubalgebra K L) : Prop := A ≤ U ∧ (∀ x ∈ U, IsNilpotent (ad K L x)) ∧
      (∀ σ : L ≃ₗ⁅K⁆ L, (∀ x ∈ A, σ x ∈ A) → ∀ x ∈ U, σ x ∈ U)
  let p (n : ℕ) := ∃ U, good U ∧ finrank K U.toSubmodule = n
  have start : p (finrank K A.toSubmodule) := ⟨A,⟨le_rfl,ha,fun _ h => h⟩,rfl⟩
  obtain ⟨U,⟨sub,nu,su⟩,mx⟩ := Nat.findGreatest_spec (P := p) (Submodule.finrank_le _) start
  have le := larger U nu
  have u : good (up U) := ⟨sub.trans le,nil U,fun σ hs => stable_up σ (su σ hs)⟩
  refine ⟨U,sub,nu,su,?_⟩
  change U.toSubmodule = (up U).toSubmodule
  apply Submodule.eq_of_le_of_finrank_le (show U.toSubmodule ≤ (up U).toSubmodule from le)
  rw [mx]
  exact Nat.le_findGreatest (Submodule.finrank_le _) ⟨up U,u,rfl⟩

end OrbitIter

namespace LieGrad

open LieAlgebra

section Vector

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : ℤ → Submodule K V) (anti : Antitone F) (bd : ∃ n : ℕ, F (-(n:ℤ)) = ⊤ ∧ F (n:ℤ) = ⊥)

include anti bd in
theorem grading : ∃ D : Module.End K V,
    ∀ i : ℤ, ∀ x ∈ F i, D x - (i:K) • x ∈ F (i+1) := by
  classical
  obtain ⟨n,lo,hi⟩ := bd
  choose G h using fun i => Submodule.exists_isCompl (F i)
  let p : ℤ → Module.End K V := fun i => (F i).projection (G i) (h i)
  refine ⟨(∑ j ∈ Finset.Ioc (-(n:ℤ)) n, p j) - (n:K) • 1, ?_⟩
  intro i x hx
  by_cases h₀ : i < -(n:ℤ)
  · have e := anti (show i+1 ≤ -(n:ℤ) by omega)
    rw [lo] at e
    exact e Submodule.mem_top
  by_cases h₁ : (n:ℤ) ≤ i
  · have e := anti h₁ hx
    rw [hi,Submodule.mem_bot] at e
    simp [e]
  have h₂ : -(n:ℤ) ≤ i := by omega
  have h₃ : i ≤ (n:ℤ) := by omega
  have dj : Disjoint (Finset.Ioc (-(n:ℤ)) i) (Finset.Ioc i n) := by
    refine Finset.disjoint_left.mpr (fun j h₄ h₅ => ?_)
    exact (not_lt_of_ge (Finset.mem_Ioc.mp h₄).2) (Finset.mem_Ioc.mp h₅).1
  have bot : (∑ j ∈ Finset.Ioc (-(n:ℤ)) i, p j x) = ((i:K)+(n:K)) • x := by
    calc
      _ = ∑ _j ∈ Finset.Ioc (-(n:ℤ)) i, x := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Submodule.projection_apply_of_mem_left (h j) (anti (Finset.mem_Ioc.mp hj).2 hx)
      _ = _ := by
        rw [Finset.sum_const,← Nat.cast_smul_eq_nsmul K]
        have e := congrArg (fun a : ℤ => (a:K)) (Int.card_Ioc_of_le _ _ h₂)
        simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_neg,sub_neg_eq_add,Int.cast_add] using
          congrArg (fun t : K => t • x) e
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.add_apply,← Finset.Ioc_union_Ioc_eq_Ioc h₂ h₃,Finset.sum_union dj,bot,add_smul]
  convert! Submodule.sum_mem (F (i+1)) (t := Finset.Ioc i (n:ℤ)) (f := fun j => p j x)
    (fun j hj => anti (show i+1 ≤ j by have := (Finset.mem_Ioc.mp hj).1; omega)
      (Submodule.projection_apply_mem (h j) x)) using 1
  abel

include bd in
theorem raising_nil {f : Module.End K V} (hf : ∀ i : ℤ, ∀ x ∈ F i, f x ∈ F (i+1)) :
    IsNilpotent f := by
  obtain ⟨n,lo,hi⟩ := bd
  refine ⟨n+n,?_⟩
  apply LinearMap.ext
  intro x
  have step (m : ℕ) : (f ^ m) x ∈ F (-(n:ℤ) + (m:ℤ)) := by
    induction m with
    | zero => simp [lo]
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,← add_assoc]
      exact hf _ _ ih
  have hx := step (n+n)
  rw [show -(n:ℤ)+((n+n:ℕ):ℤ) = n by omega,hi,Submodule.mem_bot] at hx
  exact hx

include bd in
theorem raising_zero {f : Module.End K V} (hf : ∀ i : ℤ, ∀ x ∈ F i, f x ∈ F (i+1)) :
    LinearMap.trace K V f = 0 :=
  isNilpotent_iff_eq_zero.mp
    (LinearMap.isNilpotent_trace_of_isNilpotent (raising_nil F bd hf))

end Vector

variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  (F : ℤ → Submodule K L) (anti : Antitone F)
  (bd : ∃ n : ℕ, F (-(n:ℤ)) = ⊤ ∧ F (n:ℤ) = ⊥)
  (br : ∀ (i j : ℤ) (x y : L), x ∈ F i → y ∈ F j → ⁅x,y⁆ ∈ F (i+j))
  (ort : ∀ i : ℤ, (killingForm K L).orthogonal (F i) = F (1-i))

omit [FiniteDimensional K L] in
include br in
private theorem grade_bracket (D : Module.End K L)
    (hD : ∀ i : ℤ, ∀ x ∈ F i, D x - (i:K) • x ∈ F (i+1)) (i j : ℤ) (x y : L)
    (hx : x ∈ F i) (hy : y ∈ F j) :
    (⁅D,ad K L x⁆ - (i:K) • ad K L x) y ∈ F (i+j+1) := by
  have ha := hD (i+j) _ (br i j x y hx hy)
  have hb := br i (j+1) x _ hx (hD j y hy)
  rw [← add_assoc, lie_sub, lie_smul] at hb
  rw [Int.cast_add, add_smul] at ha
  change D ⁅x,y⁆ - ⁅x,D y⁆ - (i:K) • ⁅x,y⁆ ∈ _
  convert! (F (i+j+1)).sub_mem ha hb using 1
  abel

include anti bd br ort in
theorem innerGrade (nd : (killingForm K L).Nondegenerate) :
    ∃ z : L, ∀ i : ℤ, ∀ x ∈ F i, ⁅z,x⁆ - (i:K) • x ∈ F (i+1) := by
  obtain ⟨D,hD⟩ := grading F anti bd
  let ell : Module.Dual K L :=
    { toFun := fun x => LinearMap.trace K L (D * ad K L x)
      map_add' := by intros; simp only [map_add,mul_add]
      map_smul' := by intros; simp only [map_smul,mul_smul_comm,RingHom.id_apply] }
  obtain ⟨z,hz⟩ := ((killingForm K L).toDual nd).surjective ell
  have eq (x : L) : killingForm K L z x = LinearMap.trace K L (D * ad K L x) :=
    DFunLike.congr_fun hz x
  refine ⟨z,fun i x hx => ?_⟩
  rw [show i+1 = 1-(-i) by omega,← ort]
  intro y hy
  change killingForm K L y (⁅z,x⁆ - (i:K) • x) = 0
  rw [show killingForm K L y _ = killingForm K L _ y from LieModule.traceForm_comm K L L y _,
    map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    show killingForm K L ⁅z,x⁆ y = killingForm K L z ⁅x,y⁆ from
      LieModule.traceForm_apply_lie_apply K L L z x y,eq,show ad K L ⁅x,y⁆ = ⁅ad K L x,ad K L y⁆ from
      LinearMap.ext (fun t => lie_lie x y t),← LinearMap.trace_lie_mul_eq]
  change LinearMap.trace K L (⁅D,ad K L x⁆ * ad K L y) -
    (i:K) • LinearMap.trace K L (ad K L x * ad K L y) = 0
  rw [← map_smul,← smul_mul_assoc,← map_sub,← sub_mul]
  apply raising_zero F bd
  intro j a ha
  have e := grade_bracket F br D hD i (-i+j) x _ hx (br _ j y a hy ha)
  rwa [add_neg_cancel_left] at e


omit [FiniteDimensional K L] in
include bd br ort in
theorem degree_mem (z : L) (i : ℤ) (hz : ∀ j : ℤ, ∀ x ∈ F j, ⁅z,x⁆ ∈ F (i+j)) :
    z ∈ F i := by
  rw [show F i = (killingForm K L).orthogonal (F (1-i)) by rw [ort]; ring_nf]
  intro y hy
  change LinearMap.trace K L (ad K L y * ad K L z) = 0
  apply raising_zero F bd
  intro j x hx
  have h := br (1-i) (i+j) y _ hy (hz j x hx)
  rwa [show 1-i+(i+j) = j+1 by omega] at h

include anti bd br ort in
theorem gradingElement (nd : (killingForm K L).Nondegenerate) :
    ∃ z : L, z ∈ F 0 ∧ (∀ i : ℤ, ∀ x ∈ F i, ⁅z,x⁆ - (i:K) • x ∈ F (i+1)) ∧
      ∀ σ : L ≃ₗ⁅K⁆ L, (∀ (i : ℤ) (x : L), x ∈ F i → σ x ∈ F i) → σ z - z ∈ F 1 := by
  obtain ⟨z,hz⟩ := innerGrade F anti bd br ort nd
  refine ⟨z,?_,hz,?_⟩
  · apply degree_mem F bd br ort
    intro j x hx
    rw [zero_add]
    have h₁ := anti (show j ≤ j+1 by omega) (hz j x hx)
    simpa only [sub_add_cancel] using (F j).add_mem h₁ ((F j).smul_mem (j:K) hx)
  intro σ hs
  apply degree_mem F bd br ort
  intro j x hx
  let g := σ.toLinearEquiv
  have h₁ : (F j).map g.toLinearMap ≤ F j :=
    Submodule.map_le_iff_le_comap.mpr (fun _ h => hs j _ h)
  have h₂ := Submodule.eq_of_le_of_finrank_eq h₁ (g.finrank_map_eq (F j))
  have h₃ : x ∈ (F j).map g.toLinearMap := h₂.symm ▸ hx
  obtain ⟨y,hy,he⟩ := h₃
  change σ y = x at he
  have h := hs (j+1) _ (hz j y hy)
  rw [map_sub,LieEquiv.map_lie,map_smul,he] at h
  rw [sub_lie,add_comm]
  simpa only [sub_sub_sub_cancel_right] using (F (j+1)).sub_mem h (hz j x hx)


omit [FiniteDimensional K L] in
include anti bd in
theorem positive [CharZero K] (z : L)
    (hz : ∀ i : ℤ, ∀ x ∈ F i, ⁅z,x⁆ - (i:K) • x ∈ F (i+1))
    (W : Submodule K L) (hw : ∀ j : ℕ, 1 ≤ j → ∀ x : L, ⁅z,x⁆ = (j:K) • x → x ∈ W) :
    F 1 ≤ W := by
  obtain ⟨n,_,hi⟩ := bd
  let sp (i : ℕ) := Submodule.span K {x : L | ∃ j : ℕ, i ≤ j ∧ ⁅z,x⁆ = (j:K) • x}
  have step (i : ℕ) (ih : F ((i+1:ℕ):ℤ) ≤ sp (i+1)) : F (i:ℤ) ≤ sp i := by
    let D : Module.End K L := ad K L z - (i:K) • (1 : Module.End K L)
    have de (x : L) : D x = ⁅z,x⁆ - (i:K) • x := rfl
    have sub : sp (i+1) ≤ (sp i).map D := by
      apply Submodule.span_le.mpr
      rintro x ⟨j,hj,hx⟩
      have hne : (j:K)-(i:K) ≠ 0 := sub_ne_zero.mpr (fun e => (show j ≠ i by omega) (Nat.cast_injective (R := K) e))
      refine ⟨((j:K)-(i:K))⁻¹ • x,(sp i).smul_mem _
        (Submodule.subset_span (show ∃ j : ℕ, i ≤ j ∧ ⁅z,x⁆ = (j:K) • x from ⟨j,by omega,hx⟩)),?_⟩
      rw [map_smul,de,hx,← sub_smul,inv_smul_smul₀ hne]
    intro x hx
    have dx : D x ∈ F ((i+1:ℕ):ℤ) := by
      rw [de,Nat.cast_add,Nat.cast_one]
      simpa only [Int.cast_natCast] using hz i x hx
    obtain ⟨y,hy,hxy⟩ := sub (ih dx)
    have he := show D (x-y) = 0 by rw [map_sub,hxy,sub_self]
    rw [de,sub_eq_zero] at he
    have h : x-y ∈ sp i := Submodule.subset_span
      (show ∃ j : ℕ, i ≤ j ∧ ⁅z,x-y⁆ = (j:K) • (x-y) from ⟨i,le_rfl,he⟩)
    simpa using (sp i).add_mem h hy
  have gh (r i : ℕ) (q : n ≤ r+i) : F (i:ℤ) ≤ sp i := by
    induction r generalizing i with
    | zero =>
      have e := anti (show (n:ℤ) ≤ i by omega)
      exact e.trans (hi.le.trans bot_le)
    | succ r ih => exact step i (ih _ (by omega))
  have h₂ : sp 1 ≤ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,hj,hx⟩
    exact hw j hj x hx
  exact (gh n 1 (by omega)).trans h₂

end LieGrad

namespace OrbitFull

open LieAlgebra
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L]
  [LieAlgebra K L] [FiniteDimensional K L]

theorem solve (nd : (killingForm K L).Nondegenerate) (A : LieSubalgebra K L)
    (ha : ∀ x ∈ A, IsNilpotent (ad K L x)) :
    ∃ z : L, let W := Submodule.span K {x : L | ∃ j : ℕ, 1 ≤ j ∧ ⁅z,x⁆ = (j:K) • x}
             A.toSubmodule ≤ W ∧
             ∀ σ : L ≃ₗ⁅K⁆ L, (∀ x ∈ A, σ x ∈ A) → σ z - z ∈ W := by
  obtain ⟨U,au,nu,su,ru⟩ := OrbitIter.saturate A ha (by
    intro U x hx
    exact OrbitCartan.radical_nil nd U x hx.1 hx.2)
  obtain ⟨F,_,fu,anti,bd,br,ort,sv⟩ :=
    OrbitFil.filtration (killingForm K L) ⟨LieModule.traceForm_comm K L L⟩ nd
      (LieModule.traceForm_apply_lie_apply K L L) U.normalizer.toSubmodule U
      U.mem_normalizer_iff ru nu
  obtain ⟨z,_,hz,eq⟩ := LieGrad.gradingElement F anti bd br ort nd
  refine ⟨z,?_⟩
  let W := Submodule.span K {x : L | ∃ j : ℕ, 1 ≤ j ∧ ⁅z,x⁆ = (j:K) • x}
  have le : F 1 ≤ W := LieGrad.positive F anti bd z hz W
    (fun i hi x hx => Submodule.subset_span ⟨i,hi,hx⟩)
  have uw : U.toSubmodule ≤ W := fu ▸ le
  exact ⟨fun _ h => uw (au h),
    fun σ h => le (eq σ (sv σ (killingForm_of_equiv_apply σ) (su σ h)))⟩

end OrbitFull

namespace LieGrad

noncomputable section

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev T (k : Type) [Field k] (n m : ℕ) := MvPolynomial (Fin m × Fin n × Fin n) k

variable {k : Type} [Field k] {n m : ℕ}

def coords {B : Type} (A : Fin m → Mat B n) := fun t : Fin m × Fin n × Fin n =>
  A t.1 t.2.1 t.2.2

def conjugate (g : (Mat k n)ˣ) (A : Fin m → Mat k n) :=
  fun i => g.val * A i * (↑g⁻¹ : Mat k n)

def tupleD (m : ℕ) (z : Mat k n) : Derivation k (T k n m) (T k n m) :=
  MvPolynomial.mkDerivationEquiv k fun t =>
    (∑ i, z t.2.1 i • (MvPolynomial.X (t.1,i,t.2.2) : T k n m)) -
    (∑ i, z i t.2.2 • (MvPolynomial.X (t.1,t.2.1,i) : T k n m))

def tupleVan (H : Subgroup (Mat k n)ˣ) (A : Fin m → Mat k n) (f : T k n m) : Prop :=
  ∀ g : H, MvPolynomial.eval (coords (conjugate g.val A)) f = 0

end
end LieGrad

namespace LieGrad
open Polynomial
variable {k : Type} [Field k] {n m : ℕ}

theorem iter_zero [CharZero k] (p : k[X]) (h : ∀ r : ℕ, (derivative^[r] p).eval 1 = 0) :
    p = 0 := by
  suffices ∀ d : ℕ, ∀ q : k[X], q.natDegree ≤ d →
      (∀ r : ℕ, (derivative^[r] q).eval 1 = 0) → q = 0 from this _ p le_rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hq hn
    by_cases hz : q.natDegree = 0
    · have e : q.eval 1 = 0 := hn 0
      rw [eq_C_of_natDegree_eq_zero hz,eval_C] at e
      rw [eq_C_of_natDegree_eq_zero hz,e,map_zero]
    have hd := ih _ ((natDegree_derivative_lt hz).trans_le hq) q.derivative le_rfl
      (fun r => by simpa only [Function.iterate_succ_apply] using hn (r+1))
    exact (hz (derivative_eq_zero.mp hd)).elim

theorem euler_zero [CharZero k] {I : Type} (p : I → k[X]) (step : I → I)
    (e : ∀ i, (p i).derivative * X = p (step i)) (h : ∀ i, (p i).eval 1 = 0) : ∀ i, p i = 0 := by
  have aux (r : ℕ) : ∀ i, (derivative^[r] (p i)).eval 1 = 0 := by
    induction r with
    | zero => exact h
    | succ r ih =>
      intro i
      have a := ih (step i)
      rw [← e, iterate_derivative_derivative_mul_X,eval_add,eval_mul,eval_X,mul_one,
        eval_smul,ih,smul_zero,add_zero] at a
      exact a
  exact fun i => iter_zero _ (fun r => aux r i)

def euler (z : Mat k n) (P : Mat k[X] n) : Prop :=
  ∀ i j, (P i j).derivative * X =
    (∑ l, z i l • (P l j)) - (∑ l, z l j • (P i l))

theorem d_aeval (z : Mat k n) (P : Fin m → Mat k[X] n) (hp : ∀ i, euler z (P i))
    (f : T k n m) : (MvPolynomial.aeval (coords P) f).derivative * X =
      MvPolynomial.aeval (coords P) (tupleD m z f) := by
  let φ : T k n m →ₐ[k] k[X] := MvPolynomial.aeval (coords P)
  have hx (t : Fin m × Fin n × Fin n) : (φ (MvPolynomial.X t)).derivative * X =
      φ (tupleD m z (MvPolynomial.X t)) := by
    have h : tupleD m z (MvPolynomial.X t) =
        (∑ i, z t.2.1 i • (MvPolynomial.X (t.1,i,t.2.2) : T k n m)) -
          (∑ i, z i t.2.2 • (MvPolynomial.X (t.1,t.2.1,i) : T k n m)) :=
      MvPolynomial.mkDerivation_X k (fun w : Fin m × Fin n × Fin n =>
        (∑ i, z w.2.1 i • (MvPolynomial.X (w.1,i,w.2.2) : T k n m)) -
          (∑ i, z i w.2.2 • (MvPolynomial.X (w.1,w.2.1,i) : T k n m))) t
    unfold φ
    rw [h]
    simp only [map_sub,map_sum,map_smul,MvPolynomial.aeval_X]
    exact hp _ _ _
  change (φ f).derivative * X = φ _
  induction f using MvPolynomial.induction_on with
  | C c =>
    change (φ (algebraMap k _ c)).derivative * X = φ (tupleD _ _ (algebraMap k _ c))
    rw [AlgHom.commutes,Derivation.map_algebraMap,map_zero]
    simp
  | add f g hf hg => rw [map_add,map_add,map_add, map_add,add_mul,hf,hg]
  | mul_X f t h =>
    rw [map_mul,derivative_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,
      map_mul,← h,← hx]
    ring

theorem ev_aeval (P : Fin m → Mat k[X] n) (t : k) (f : T k n m) :
    (MvPolynomial.aeval (coords P) f).eval t =
      MvPolynomial.eval (fun u => (coords P u).eval t) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,eval_add,hf,hg,map_add]
  | mul_X f i h => rw [map_mul,eval_mul,h,MvPolynomial.aeval_X,map_mul,MvPolynomial.eval_X]

theorem specialize [CharZero k] (z : Mat k n) (P : Fin m → Mat k[X] n)
    (hp : ∀ i, euler z (P i)) (A B : Fin m → Mat k n)
    (a : ∀ i j r, (P i j r).eval 1 = A i j r)
    (b : ∀ i j r, (P i j r).eval 0 = B i j r)
    (S : T k n m → Prop) (hs : ∀ f, S f → S (tupleD m z f))
    (h : ∀ f, S f → MvPolynomial.eval (coords A) f = 0) :
    ∀ f, S f → MvPolynomial.eval (coords B) f = 0 := by
  let I := {f // S f}
  let p : I → k[X] := fun f => MvPolynomial.aeval (coords P) f.val
  let step : I → I := fun f => ⟨tupleD m z f.val,hs _ f.property⟩
  have h₁ : ∀ i, (p i).eval 1 = 0 := by
    intro i
    unfold p
    rw [ev_aeval, show (fun u => (coords P u).eval 1) = coords A by funext u; exact a _ _ _]
    exact h _ i.property
  have hz := euler_zero p step (fun i => d_aeval z P hp i.val) h₁
  intro f hf
  have eq := congrArg (eval (0:k)) (hz ⟨f,hf⟩)
  change (MvPolynomial.aeval (coords P) f).eval 0 = eval (0:k) 0 at eq
  rw [ev_aeval,eval_zero, show (fun u => (coords P u).eval 0) = coords B by
    funext u; exact b _ _ _] at eq
  exact eq

end LieGrad

namespace LieGrad

variable {k R : Type} [Field k] [Ring R] [Algebra k R]

noncomputable def delta (k : Type) [Field k] [Algebra k R] (z : R) : Module.End k R :=
  LinearMap.mul k R z - (LinearMap.mul k R).flip z

theorem d_eq (z a : R) : delta k z a = z*a - a*z := rfl

theorem d_mul (z a b : R) : delta k z (a*b) = delta k z a * b + a * delta k z b := by
  simp only [d_eq,sub_mul,mul_sub,mul_assoc]
  abel

def High (k : Type) [Field k] [Algebra k R] (z : R) (i : ℕ) : Submodule k R :=
  Submodule.span k {x : R | ∃ j : ℕ, i ≤ j ∧ delta k z x = (j:k) • x}

variable {z a b : R} {i j : ℕ}

theorem high_in (hi : i ≤ j) (ha : delta k z a = (j:k) • a) : a ∈ High k z i :=
  Submodule.subset_span (show ∃ j : ℕ, i ≤ j ∧ delta k z a = (j:k) • a from ⟨j,hi,ha⟩)

theorem high_anti (k : Type) [Field k] [Algebra k R] (z : R) : Antitone (High k z) := by
  intro i j hij
  apply Submodule.span_le.mpr
  rintro x ⟨t,ht,hx⟩
  exact high_in (hij.trans ht) hx

theorem high_mul (ha : a ∈ High k z i) (hb : b ∈ High k z j) : a*b ∈ High k z (i+j) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨r,hr,ea⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨t,ht,eb⟩ := hb
      apply high_in (show i+j ≤ r+t by omega)
      rw [d_mul,ea,eb,smul_mul_assoc,mul_smul_comm,Nat.cast_add,add_smul]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem high_up (ha : a ∈ High k z i) :
    delta k z a - (i:k) • a ∈ High k z (i+1) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨r,hr,ea⟩ := ha
    rcases hr.eq_or_lt with rfl | h
    · rw [ea,sub_self]; exact Submodule.zero_mem _
    · rw [ea,← sub_smul]; exact Submodule.smul_mem _ _ (high_in h ea)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,smul_add,add_sub_add_comm]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul,smul_comm (i:k),← smul_sub]; exact Submodule.smul_mem _ c hx

variable [CharZero k]

theorem high_down (ha : delta k z a - (i:k) • a ∈ High k z (i+1)) : a ∈ High k z i := by
  let D : Module.End k R := delta k z - (i:k) • (1 : Module.End k R)
  have de (x : R) : D x = delta k z x - (i:k) • x := rfl
  have sub : High k z (i+1) ≤ (High k z i).map D := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,hj,hx⟩
    have e : (j:k)-(i:k) ≠ 0 :=
      sub_ne_zero.mpr (fun h => (show j ≠ i by omega) (Nat.cast_injective (R := k) h))
    refine ⟨((j:k)-(i:k))⁻¹ • x,Submodule.smul_mem _ _ (high_in (by omega) hx),?_⟩
    rw [map_smul,de,hx,← sub_smul,inv_smul_smul₀ e]
  obtain ⟨b,hb,h⟩ := sub ha
  have e : D (a-b) = 0 := by rw [map_sub,h]; exact sub_self _
  rw [de,sub_eq_zero] at e
  simpa using Submodule.add_mem _ (high_in (le_refl i) e) hb

variable [FiniteDimensional k R]

theorem high_end (k : Type) [Field k] [CharZero k] [Algebra k R] [FiniteDimensional k R]
    (z : R) : ∃ N : ℕ, High k z N = ⊥ := by
  have fin : Set.Finite {j : ℕ | (delta k z).HasEigenvalue (j:k)} :=
    (delta k z).finite_hasEigenvalue.preimage (Nat.cast_injective (R := k)).injOn
  obtain ⟨N,hN⟩ := fin.bddAbove
  refine ⟨N+1,eq_bot_iff.mpr (Submodule.span_le.mpr ?_)⟩
  rintro x ⟨j,hj,hx⟩
  rw [SetLike.mem_coe,Submodule.mem_bot]
  by_contra h
  have hj' : j ≤ N := hN (show (delta k z).HasEigenvalue (j:k) from
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx,h⟩)
  omega

theorem high_disj (ha : a ∈ High k z 1) (h : delta k z a = 0) : a = 0 := by
  obtain ⟨N,hN⟩ := high_end k z
  have step (i : ℕ) : a ∈ High k z (i+1) := by
    induction i with
    | zero => exact ha
    | succ i ih =>
      have e := high_up ih
      rw [h,zero_sub] at e
      have hn : ((i+1:ℕ):k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa only [inv_smul_smul₀ hn] using
        (High k z (i+1+1)).smul_mem ((↑(i+1:ℕ):k)⁻¹) ((High k z _).neg_mem_iff.mp e)
  have e := high_anti k z (show N ≤ N+1 by omega) (step N)
  rwa [hN,Submodule.mem_bot] at e

theorem nonneg (a u : R) (hu : u ∈ High k z 1) (eq : delta k z a = u*a) :
    a ∈ High k z 0 := by
  obtain ⟨N,hN⟩ := high_end k z
  have step (r i : ℕ) (hi : N ≤ r+i) (x : R) (hx : x ∈ High k z i) :
      x*a ∈ High k z i := by
    induction r generalizing i x with
    | zero =>
      have h := high_anti k z (show N ≤ i by omega) hx
      rw [hN,Submodule.mem_bot] at h
      rw [h,zero_mul]; exact Submodule.zero_mem _
    | succ r ih =>
      apply high_down
      have e : delta k z (x*a) - (i:k) • (x*a) =
          ((delta k z x - (i:k) • x) + x*u)*a := by
        rw [d_mul,eq,add_mul,sub_mul,smul_mul_assoc,mul_assoc,add_sub_right_comm]
      rw [e]
      exact ih (i+1) (by omega) _ (Submodule.add_mem _ (high_up hx) (high_mul hx hu))
  have he : delta k z 1 = ((0:ℕ):k) • (1:R) := by simp [d_eq]
  simpa using step N 0 (by omega) 1 (high_in le_rfl he)

end LieGrad

namespace LieGrad
open Polynomial

variable {k : Type} [Field k] {n m : ℕ}

theorem ePath (z a : Mat k n) (ha : a ∈ High k z 0) :
    ∃ (P : Mat k[X] n) (b : Mat k n), euler z P ∧ (∀ i j, (P i j).eval 1 = a i j) ∧
      (∀ i j, (P i j).eval 0 = b i j) ∧ delta k z b = 0 ∧ a-b ∈ High k z 1 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨r,_,hr⟩ := ha
    let P : Mat k[X] n := Matrix.of fun i j => a i j • (X ^ r : k[X])
    have he : euler z P := by
      intro i j
      have e := congrArg (fun M : Mat k n => M i j) hr
      simp only [d_eq,Matrix.sub_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul] at e
      simp only [P,Matrix.of_apply,smul_smul,← Finset.sum_smul]
      have ex : (∑ l, z l j * a i l) = ∑ l, a i l * z l j :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [ex,← sub_smul,e,smul_eq_C_mul,smul_eq_C_mul,derivative_C_mul,derivative_X_pow,map_mul]
      cases r with
      | zero => simp
      | succ r =>
        rw [Nat.succ_sub_one,pow_succ]
        ring
    have one (i j) : (P i j).eval 1 = a i j := by simp [P]
    cases r with
    | zero =>
      refine ⟨P,a,he,one,?_,?_,?_⟩
      · simp [P]
      · simpa using hr
      · simp
    | succ r =>
      refine ⟨P,0,he,one,?_,map_zero _,?_⟩
      · simp [P]
      rw [sub_zero]
      exact high_in (by omega) hr
  | zero => exact ⟨0,0,by simp [euler],by simp,by simp,map_zero _,by simp⟩
  | add a c _ _ ha hc =>
    obtain ⟨P,b,hp,pa,pb,hb,hab⟩ := ha
    obtain ⟨Q,d,hq,qc,qd,hd,hcd⟩ := hc
    refine ⟨P+Q,b+d,?_,?_,?_,?_,?_⟩
    · intro i j
      simp only [Matrix.add_apply,map_add,add_mul,hp i j,hq i j,smul_add,
        Finset.sum_add_distrib,sub_add_sub_comm]
    · simp [pa,qc]
    · simp [pb,qd]
    · rw [map_add,hb,hd,zero_add]
    · rw [add_sub_add_comm]; exact Submodule.add_mem _ hab hcd
  | smul c a _ ha =>
    obtain ⟨P,b,hp,pa,pb,hb,hab⟩ := ha
    refine ⟨c • P,c • b,?_,?_,?_,?_,?_⟩
    · intro i j
      simp only [Matrix.smul_apply,map_smul,smul_mul_assoc,hp i j,
        smul_comm _ c,← Finset.smul_sum,smul_sub]
    · simp [pa]
    · simp [pb]
    · rw [map_smul,hb,smul_zero]
    · rw [← smul_sub]; exact Submodule.smul_mem _ _ hab

end LieGrad

namespace LieGrad

variable {k : Type} [Field k] [CharZero k] {n m : ℕ}

theorem limitAlg {R : Type} [Ring R] [Algebra k R] (z : R) (a b : Fin m → R)
    (hδ : ∀ i, delta k z (b i) = 0) (hd : ∀ i, a i - b i ∈ High k z 1)
    (g : Rˣ) (hg : ∀ i, g.val * a i * (↑g⁻¹ : R) = b i)
    (u : R) (hu : u ∈ Algebra.adjoin k (Set.range a)) (hpu : u ∈ High k z 1)
    [FiniteDimensional k R] : u = 0 := by
  let c : R → R := fun x => g.val * x * (↑g⁻¹ : R)
  have hc₁ (x : R) (hx : x ∈ Algebra.adjoin k (Set.range a)) :
      delta k z (c x) = 0 ∧ x - c x ∈ High k z 1 := by
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      have e : c (a i) = b i := hg i
      rw [e]
      exact ⟨hδ i,hd i⟩
    | algebraMap r =>
      have e : c (algebraMap k R r) = algebraMap k R r := by
        simp [c,Algebra.algebraMap_eq_smul_one]
      rw [e,d_eq,Algebra.commutes,sub_self,sub_self]
      exact ⟨rfl,Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      have e : c (x+y) = c x + c y := by simp [c,mul_add,add_mul]
      rw [e,map_add,hx.1,hy.1,zero_add,add_sub_add_comm]
      exact ⟨rfl,Submodule.add_mem _ hx.2 hy.2⟩
    | mul x y _ _ hx hy =>
      have e : c (x*y) = c x * c y := by simp [c,mul_assoc]
      rw [e,d_mul,hx.1,hy.1,zero_mul,mul_zero,zero_add]
      refine ⟨rfl,?_⟩
      have hy' : y ∈ High k z 0 := by
        apply high_down
        rw [Nat.cast_zero,zero_smul,sub_zero]
        have hm := high_up (high_anti k z (show 0 ≤ 1 by decide) hy.2)
        simpa [hy.1] using hm
      have hx' : c x ∈ High k z 0 := high_in (le_refl 0) (by simp [hx.1])
      have h₁ : (x-c x)*y ∈ High k z 1 := high_mul (i:=1) (j:=0) hx.2 hy'
      have h₂ : c x*(y-c y) ∈ High k z 1 := high_mul (i:=0) (j:=1) hx' hy.2
      convert! (High k z 1).add_mem h₁ h₂ using 1
      rw [sub_mul,mul_sub,sub_add_sub_cancel]
  obtain ⟨d,e⟩ := hc₁ u hu
  have v : c u ∈ High k z 1 := by simpa using (High k z 1).sub_mem hpu e
  have eq := high_disj v d
  have eq' := congrArg (fun x : R => (↑g⁻¹ : R) * x * g.val) eq
  simpa [c,mul_assoc] using eq'

theorem limit (H : Subgroup (Mat k n)ˣ) (A : Fin m → H) (z : Mat k n)
    (hs : ∀ f, tupleVan H (fun i => (A i).val.val) f →
      tupleVan H (fun i => (A i).val.val) (tupleD m z f))
    (hc : ∀ B : Fin m → Mat k n,
      (∀ f, tupleVan H (fun i => (A i).val.val) f → MvPolynomial.eval (coords B) f = 0) →
      ∃ g : H, conjugate g.val (fun i => (A i).val.val) = B)
    (hp : ∀ i : Fin m, (A i).val.val * z * (↑((A i).val⁻¹) : Mat k n) - z ∈ High k z 1)
    (u : Mat k n) (hu : u ∈ Algebra.adjoin k (Set.range fun i => (A i).val.val))
    (hpu : u ∈ High k z 1) : u = 0 := by
  let a := fun i => (A i).val.val
  have h₁ (i) : a i ∈ High k z 0 := by
    apply nonneg _ _ ((High k z 1).neg_mem (hp i))
    simp [d_eq,a,sub_mul,mul_assoc]
  choose P b hb hpa hpb hδ hd using fun i => ePath z (a i) (h₁ i)
  have h₀ (f) (hf : tupleVan H a f) : MvPolynomial.eval (coords a) f = 0 := by
    have he : conjugate (1 : H).val a = a := by funext; simp [conjugate]
    have e := hf 1
    rwa [he] at e
  obtain ⟨g,hg⟩ := hc b (specialize z P hb a b hpa hpb (tupleVan H a) hs h₀)
  exact limitAlg z a b hδ hd g.val (fun i => congrFun hg i) u hu hpu

end LieGrad
namespace LieGrad

noncomputable section
open MvPolynomial TupleDer

namespace OrbitJet

variable {k : Type} [Field k] {n : ℕ} {H : Subgroup (Mat k n)ˣ} {z : Mat k n}

def atG (g : H) : R k n →+* k := eval fun t => g.val.val t.1 t.2

def J (z : Mat k n) (f : H → k) (a : k) : Prop :=
  ∃ p q : R k n, (∀ g : H, atG g p = atG g q * f g) ∧
    atG (1 : H) q = 1 ∧ atG (1 : H) (d z p) = atG (1 : H) (d z q) * f 1 + a

variable {f g : H → k} {a b : k}

theorem J.zero (hf : J z f a) (hz : z ∈ lie H) (h : ∀ x, f x = 0) : a = 0 := by
  obtain ⟨p,q,hp,_,hd⟩ := hf
  have vanp : van H p := fun x => (hp x).trans (by rw [h, mul_zero])
  have e : atG (1 : H) (d z p) = 0 := hz _ vanp 1
  rw [e,h,mul_zero,zero_add] at hd
  exact hd.symm

theorem const (H : Subgroup (Mat k n)ˣ) (z : Mat k n) (c : k) :
    J z (fun _ : H => c) 0 := by
  refine ⟨algebraMap k (R k n) c,1, ?_, map_one _, ?_⟩
  · intro g
    simp [atG]
  · simp

theorem J.add (hf : J z f a) (hg : J z g b) : J z (fun x => f x + g x) (a+b) := by
  obtain ⟨p,q,hp,hq,hd⟩ := hf
  obtain ⟨r,s,hr,hs,he⟩ := hg
  refine ⟨p*s+r*q,q*s,?_,by rw [map_mul,hq,hs,one_mul],?_⟩
  · intro x
    rw [map_add,map_mul,map_mul,map_mul,hp,hr]
    ring
  · simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,hp,hq,hr,hs,hd,he]
    ring

theorem J.mul (hf : J z f a) (hg : J z g b) :
    J z (fun x => f x * g x) (f 1 * b + g 1 * a) := by
  obtain ⟨p,q,hp,hq,hd⟩ := hf
  obtain ⟨r,s,hr,hs,he⟩ := hg
  refine ⟨p*r,q*s,?_,by rw [map_mul,hq,hs,one_mul],?_⟩
  · intro x
    rw [map_mul,map_mul,hp,hr]
    ring
  · simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,hp,hq,hr,hs,hd,he]
    ring

theorem sum {ι : Type} [Fintype ι] (f : ι → H → k) (a : ι → k) (hf : ∀ i, J z (f i) (a i)) :
    J z (fun x => ∑ i, f i x) (∑ i, a i) := by
  classical
  suffices ∀ s : Finset ι, J z (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _ _ _
  | @insert i s h ih => simp only [Finset.sum_insert h]; exact (hf i).add ih

theorem entry (H : Subgroup (Mat k n)ˣ) (z : Mat k n) (i j : Fin n) :
    J z (fun x : H => x.val.val i j) (z i j) := by
  refine ⟨X (i,j),1,?_,map_one _,?_⟩
  · intro g
    simp [atG]
  · simp [act,atG,Algebra.smul_def,Matrix.one_apply]

theorem mulMat (A B : H → Mat k n) (U V : Mat k n)
    (hA : ∀ i j, J z (fun x => A x i j) (U i j))
    (hB : ∀ i j, J z (fun x => B x i j) (V i j)) (i j : Fin n) :
    J z (fun x => (A x * B x) i j) ((A 1 * V + U * B 1) i j) := by
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  apply sum (fun l x => A x i l * B x l j)
  intro l
  rw [mul_comm (U i l)]
  exact (hA i l).mul (hB l j)

theorem invJ (hz : z ∈ lie H) (i j : Fin n) :
    J z (fun g : H => (↑g.val⁻¹ : Mat k n) i j) ((-z) i j) := by
  let Z : Mat (R k n) n := Matrix.of fun i j => X (i,j)
  have eZ (g : H) : (atG g).mapMatrix Z = g.val.val := by
    ext i j
    simp [RingHom.mapMatrix_apply,atG,Z]
  let U : Mat k n := Matrix.of fun i j =>
    atG (1 : H) (d z (Z.adjugate i j)) - atG (1 : H) (d z Z.det) * (1 : Mat k n) i j
  have hU (i j : Fin n) : J z (fun g : H => (↑g.val⁻¹ : Mat k n) i j) (U i j) := by
    refine ⟨Z.adjugate i j,Z.det,?_,?_,?_⟩
    · intro g
      change (atG g).mapMatrix Z.adjugate i j = _
      rw [RingHom.map_det,RingHom.map_adjugate,eZ]
      have aj : g.val.val.adjugate = g.val.val.det • (↑g.val⁻¹ : Mat k n) := by
        rw [← one_mul g.val.val.adjugate,← Units.inv_mul g.val,mul_assoc,
          Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
      rw [aj,Matrix.smul_apply,smul_eq_mul]
    · rw [RingHom.map_det,eZ,Subgroup.coe_one,Units.val_one,Matrix.det_one]
    · simp only [Subgroup.coe_one,inv_one,Units.val_one,U,Matrix.of_apply]
      ring
  have eq : U = -z := by
    apply eq_neg_of_add_eq_zero_left
    ext i j
    have h := mulMat (fun g : H => g.val.val) (fun g : H => (↑g.val⁻¹ : Mat k n)) z U
      (entry H z) hU i j
    simp only [Units.mul_inv,Subgroup.coe_one,Units.val_one,inv_one,one_mul,mul_one] at h
    have h' := h.add (const H z (-(1 : Mat k n) i j))
    rw [add_zero] at h'
    exact h'.zero hz (fun _ => add_neg_cancel _)
  rw [← eq]
  exact hU _ _


variable {m : ℕ}

theorem jetCoords (hz : z ∈ lie H) (B : Fin m → Mat k n) (t : Fin m × Fin n × Fin n) :
    J z (fun g : H => coords (conjugate g.val B) t)
      (eval (coords B) (tupleD m z (X t))) := by
  have step := mulMat (fun g : H => g.val.val) (fun _ => B t.1) z 0 (entry H z)
    (fun i j => const H z (B t.1 i j))
  simp only [mul_zero,zero_add] at step
  have hh := mulMat (fun g : H => g.val.val * B t.1) (fun g => (↑g.val⁻¹ : Mat k n))
    (z * B t.1) (-z) step (invJ hz) t.2.1 t.2.2
  simp only [Subgroup.coe_one,Units.val_one,inv_one,one_mul,mul_one,mul_neg,add_comm,
    ← sub_eq_add_neg] at hh
  convert hh using 1
  · rfl
  unfold tupleD
  rw [show ∀ v : (Fin m × Fin n × Fin n) → T k n m, mkDerivationEquiv k v (X t) = v t from fun v => mkDerivation_X k v t]
  simp [coords,Algebra.smul_def,Matrix.mul_apply,mul_comm]

theorem jetEval (hz : z ∈ lie H) (B : Fin m → Mat k n) (p : T k n m) :
    J z (fun g : H => eval (coords (conjugate g.val B)) p)
      (eval (coords B) (tupleD m z p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change J z (fun g : H => eval _ (algebraMap k (T k n m) c))
      (eval _ (tupleD m z (algebraMap k (T k n m) c)))
    rw [Derivation.map_algebraMap,map_zero]
    simp only [algebraMap_eq,eval_C]
    exact const _ _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p t hp =>
    have he := hp.mul (jetCoords hz B t)
    have idc : conjugate (1 : (Mat k n)ˣ) B = B := by ext; simp [conjugate]
    simp only [Subgroup.coe_one,idc] at he
    simp only [map_mul,eval_X,Derivation.leibniz,smul_eq_mul,map_add]
    exact he

end OrbitJet

theorem van_preserved {k : Type} [Field k] {n m : ℕ} (H : Subgroup (Mat k n)ˣ)
    (A : Fin m → Mat k n) (z : Mat k n) (hz : z ∈ TupleDer.lie H) :
    ∀ f, tupleVan H A f → tupleVan H A (tupleD m z f) := by
  intro f hf g
  refine (OrbitJet.jetEval hz (conjugate g.val A) f).zero hz (fun h => ?_)
  have eq : conjugate h.val (conjugate g.val A) = conjugate (h*g).val A := by
    funext i
    simp [conjugate,mul_assoc]
  rw [eq]
  exact hf _

end
end LieGrad

namespace OrbitKill
open TupleDer Module.End LieAlgebra

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
local instance : LieRing (M k n) := LieRing.ofAssociativeRing

theorem nilComm (x y : M k n) (h : (x*y-y*x)*y = y*(x*y-y*x)) :
    IsNilpotent (x*y-y*x) := by
  let A := x*y-y*x
  have hn : IsNilpotent A.toLin' := by
    apply TraceWeight.vanish
    intro w
    obtain ⟨T,hT⟩ := SpecLift.scale A.toLin' (iSup_maxGenEigenspace_eq_top _) w
    let B := LinearMap.toMatrix' T
    have wt : ∀ t, ∀ v ∈ maxGenEigenspace A.toLin' t, B.toLin' v = w t • v := by
      simpa only [B,Matrix.toLin'_toMatrix'] using hT
    refine ⟨B.toLin',wt,?_⟩
    rw [← Matrix.toLin'_mul,Matrix.trace_toLin'_eq]
    have e : B*y = y*B := by
      have comm : Commute A.toLin' y.toLin' := by
        change A.toLin' ∘ₗ y.toLin' = y.toLin' ∘ₗ A.toLin'
        rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul]
        exact congrArg Matrix.toLin' h
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,Matrix.toLin'_mul,← sub_eq_zero,← LinearMap.ker_eq_top]
      apply top_unique
      rw [← iSup_maxGenEigenspace_eq_top A.toLin']
      refine iSup_le (fun t v hv => LinearMap.mem_ker.mpr ?_)
      rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        wt t _ (mapsTo_maxGenEigenspace_of_comm comm t hv),wt t v hv,map_smul,sub_self]
    unfold A
    rw [mul_sub,← mul_assoc,← mul_assoc,e,Matrix.trace_sub,Matrix.trace_mul_cycle B x y,sub_self]
  obtain ⟨d,hd⟩ := hn
  refine ⟨d,Matrix.toLin'.injective ?_⟩
  change Matrix.toLin' (A ^ d) = _
  rwa [Matrix.toLin'_pow,map_zero]

theorem nilTr (L : LieSubalgebra k (M k n)) (N : Submodule k (M k n))
    (le : N ≤ L.toSubmodule) (nor : ∀ x ∈ L, ∀ y ∈ N, x*y-y*x ∈ N)
    (hn : ∀ x ∈ N, IsNilpotent x)
    (x : M k n) (hx : x ∈ N) (y : M k n) (hy : y ∈ L) :
    Matrix.trace (x*y) = 0 := by
  let e : M k n ≃ₐ[k] Module.End k (Fin n → k) := Matrix.toLinAlgEquiv'
  rw [← Matrix.trace_toLin'_eq,Matrix.toLin'_mul]
  refine LieWeyl.nil_ideal (L.toSubmodule.map e.toLinearMap) (N.map e.toLinearMap) ?_
    (Submodule.map_mono le) ?_ ?_ (e x) ⟨x,hx,rfl⟩ (e y) ⟨y,hy,rfl⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨a*b-b*a,L.lie_mem ha hb,by simp⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨a*b-b*a,nor a ha b hb,by simp⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (hn a ha).map e

theorem nd (L : LieSubalgebra k (M k n))
    (ht : ∀ X ∈ L, (∀ Y ∈ L, Matrix.trace (X*Y)=0) → X=0)
    (hz : ∀ X ∈ L, (∀ Y ∈ L, X*Y=Y*X) → X=0) :
    (killingForm k L).Nondegenerate := by
  suffices HasTrivialRadical k L from IsKilling.killingForm_nondegenerate _ _
  rw [hasTrivialRadical_iff_no_abelian_ideals]
  intro I hi
  let P := I.toSubmodule.map L.toSubmodule.subtype
  have le : P ≤ L.toSubmodule := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have stab : ∀ x ∈ L, ∀ y ∈ P, x*y-y*x ∈ P := by
    rintro x hx _ ⟨y,hy,rfl⟩
    exact ⟨⁅(⟨x,hx⟩ : L),y⁆,I.lie_mem hy,rfl⟩
  have comm : ∀ x ∈ P, ∀ y ∈ P, Commute x y := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have e : ⁅(⟨x,hx⟩ : I),(⟨y,hy⟩ : I)⁆ = 0 := LieModule.IsTrivial.trivial _ _
    exact sub_eq_zero.mp (congrArg (fun t : I => t.val.val) e)
  let N : Submodule k (M k n) :=
    ⟨⟨⟨{x | x ∈ P ∧ IsNilpotent x}, fun {x y} hx hy =>
      ⟨P.add_mem hx.1 hy.1,(comm _ hx.1 _ hy.1).isNilpotent_add hx.2 hy.2⟩⟩,
      ⟨P.zero_mem,⟨1,pow_one _⟩⟩⟩,fun a _ hx => ⟨P.smul_mem a hx.1,hx.2.smul a⟩⟩
  have sub : N ≤ L.toSubmodule := fun _ h => le h.1
  have nr : ∀ x ∈ L, ∀ y ∈ P, x*y-y*x ∈ N := by
    intro x hx y hy
    have h := stab x hx y hy
    exact ⟨h,nilComm x y (comm _ h _ hy)⟩
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  apply Subtype.ext
  apply hz _ x.property
  intro y hy
  have q := nr y hy x.val ⟨x,hx,rfl⟩
  have z := ht _ (sub q) (nilTr L N sub (fun a ha b hb => nr a ha b hb.1) (fun _ h => h.2) _ q)
  exact (sub_eq_zero.mp z).symm

end OrbitKill

namespace LieGrad
open TupleDer MvPolynomial Module.End
variable {k : Type} [Field k] {n : ℕ}
local instance : LieRing (M k n) := LieRing.ofAssociativeRing

theorem mono {G H : Subgroup (M k n)ˣ} (h : G ≤ H) : lie G ≤ lie H := by
  intro x hx p hp g
  let t : R k n →ₐ[k] R k n :=
    aeval fun e => ∑ j, g.val.val e.1 j • (X (j,e.2) : R k n)
  have tx (e : Fin n × Fin n) : t (X e) = ∑ j, g.val.val e.1 j • (X (j,e.2) : R k n) :=
    aeval_X _ _
  have ev (u : M k n) (q) :
      eval (fun e => u e.1 e.2) (t q) = eval (fun e => (g.val.val*u) e.1 e.2) q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [t]
    | add a b ha hb => simp only [map_add,ha,hb]
    | mul_X a e ha => simp [ha,tx,Matrix.mul_apply,Algebra.smul_def]
  have de (q) : d x (t q) = t (d x q) := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      change d x (t (algebraMap k _ c)) = t (d x (algebraMap k _ c))
      rw [AlgHom.commutes,Derivation.map_algebraMap,map_zero]
    | add a b ha hb => simp only [map_add,ha,hb]
    | mul_X a e ha =>
      have e₁ : d x (t (X e)) = t (d x (X e)) := by
        simp only [tx,map_sum,map_smul,Derivation.map_smul,act,Finset.smul_sum,smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
      simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,ha,e₁]
  have hv : van G (t p) := by
    intro u
    rw [ev]
    exact hp (g * (⟨u.val,h u.property⟩ : H))
  have e := hx _ hv 1
  rw [de,ev,Subgroup.coe_one,Units.val_one,mul_one] at e
  exact e

def cent (S : LieSubalgebra k (M k n)) : Submodule k (M k n) :=
  S.toSubmodule ⊓ ⨅ y : S, LinearMap.ker
    (LinearMap.mul k (M k n) y.val - (LinearMap.mul k (M k n)).flip y.val)

theorem mem_cent (S : LieSubalgebra k (M k n)) (x : M k n) :
    x ∈ cent S ↔ x ∈ S ∧ ∀ y ∈ S, x*y = y*x := by
  simp only [cent,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,
    LinearMap.sub_apply,LinearMap.mul_apply',LinearMap.flip_apply,sub_eq_zero,Subtype.forall]
  exact and_congr_right (fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm)

def matForm (k : Type) [Field k] (n : ℕ) : LinearMap.BilinForm k (M k n) :=
  (LinearMap.mul k _).compr₂ (Matrix.traceLinearMap _ _ _)

def ortho (S : LieSubalgebra k (M k n)) (Z : Submodule k (M k n))
    (nor : ∀ x ∈ S, ∀ z ∈ Z, ⁅x,z⁆ ∈ Z) : LieSubalgebra k (M k n) :=
  ⟨S.toSubmodule ⊓ (matForm k n).orthogonal Z, by
    intro x y hx hy
    refine ⟨S.lie_mem hx.1 hy.1,fun z hz => ?_⟩
    have e : Matrix.trace ((x*z-z*x)*y) = 0 := hy.2 _ (nor x hx.1 z hz)
    change Matrix.trace (z*(x*y-y*x)) = 0
    rw [sub_mul,Matrix.trace_sub,Matrix.trace_mul_cycle x z y,Matrix.trace_mul_cycle y x z] at e
    rw [mul_sub,Matrix.trace_sub,← mul_assoc,← mul_assoc,sub_eq_zero]
    exact (sub_eq_zero.mp e).symm⟩

def ss (S : LieSubalgebra k (M k n)) :=
  ortho S (cent S) (by
    intro x hx z hz
    have e := ((mem_cent _ _).mp hz).2 x hx
    rw [Ring.lie_def,e,sub_self]
    exact Submodule.zero_mem _)

def rad (S : LieSubalgebra k (M k n)) :=
  ortho S S.toSubmodule (fun _ hx _ hz => S.lie_mem hx hz)

theorem mem_rad (S : LieSubalgebra k (M k n)) (x : M k n) :
    x ∈ rad S ↔ x ∈ S ∧ ∀ y ∈ S, Matrix.trace (x*y) = 0 := by
  change (_ ∧ ∀ y ∈ S, Matrix.trace (y*x) = 0) ↔ _
  exact and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => by
    rw [Matrix.trace_mul_comm]

theorem mem_ss (S : LieSubalgebra k (M k n)) (x : M k n) :
    x ∈ ss S ↔ x ∈ S ∧ ∀ y ∈ cent S, Matrix.trace (x*y) = 0 := by
  change (_ ∧ ∀ y ∈ cent S, Matrix.trace (y*x) = 0) ↔ _
  exact and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => by
    rw [Matrix.trace_mul_comm]

variable [IsAlgClosed k] [CharZero k]

theorem cnil (H : Subgroup (M k n)ˣ) (x : M k n) (hx : x ∈ cent (lie H))
    (hr : ∀ y ∈ cent (lie H), Matrix.trace (x*y) = 0) : IsNilpotent x := by
  obtain ⟨hm,hc⟩ := (mem_cent _ _).mp hx
  have hn : IsNilpotent x.toLin' := by
    apply TraceWeight.vanish
    intro w
    obtain ⟨B,hb,wt⟩ := TupleDer.closedWeights H x hm w
    refine ⟨B.toLin',wt,?_⟩
    rw [← Matrix.toLin'_mul,Matrix.trace_toLin'_eq,Matrix.trace_mul_comm]
    apply hr
    refine (mem_cent _ _).mpr ⟨hb,fun y hy => ?_⟩
    have comm : Commute x.toLin' y.toLin' := by
      change x.toLin' ∘ₗ y.toLin' = y.toLin' ∘ₗ x.toLin'
      rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,hc y hy]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,← sub_eq_zero,← LinearMap.ker_eq_top]
    apply top_unique
    rw [← iSup_maxGenEigenspace_eq_top x.toLin']
    refine iSup_le (fun t v hv => LinearMap.mem_ker.mpr ?_)
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      wt t _ (mapsTo_maxGenEigenspace_of_comm comm t hv),wt t v hv,map_smul,sub_self]
  obtain ⟨d,hd⟩ := hn
  refine ⟨d,Matrix.toLin'.injective ?_⟩
  rwa [Matrix.toLin'_pow,map_zero]


theorem nd_ss (H : Subgroup (M k n)ˣ)
    (nd : ∀ x ∈ lie H, (∀ y ∈ lie H, Matrix.trace (x*y) = 0) → x = 0) :
    (∀ x ∈ ss (lie H), (∀ y ∈ ss (lie H), Matrix.trace (x*y)=0) → x=0) ∧
    (∀ x ∈ ss (lie H), (∀ y ∈ ss (lie H), x*y=y*x) → x=0) := by
  let S := lie H
  let Z := cent S
  have cen (x) (hx : x ∈ Z) (hz : ∀ y ∈ Z, Matrix.trace (x*y) = 0) : x = 0 := by
    obtain ⟨hs,hc⟩ := (mem_cent _ _).mp hx
    refine nd x hs (fun y hy => ?_)
    exact (Matrix.isNilpotent_trace_of_isNilpotent
      (Commute.isNilpotent_mul_right (hc y hy) (cnil H x hx hz))).eq_zero
  let B := (matForm k n).restrict Z
  have nb : B.Nondegenerate := by
    refine ⟨fun x hx => Subtype.ext (cen x.val x.property (fun y hy => hx ⟨y,hy⟩)),?_⟩
    intro x hx
    refine Subtype.ext (cen _ x.property (fun y hy => ?_))
    rw [Matrix.trace_mul_comm]
    exact hx ⟨y,hy⟩
  have splitS (x) (hx : x ∈ S) : ∃ y ∈ Z, x-y ∈ ss S := by
    obtain ⟨y,hy⟩ := (B.toDual nb).surjective ((matForm k n x).comp Z.subtype)
    refine ⟨y.val,y.property,(mem_ss _ _).mpr
      ⟨S.sub_mem hx ((mem_cent _ _).mp y.property).1,fun z hz => ?_⟩⟩
    rw [sub_mul,Matrix.trace_sub,sub_eq_zero]
    exact (DFunLike.congr_fun hy ⟨z,hz⟩).symm
  constructor
  · intro x hx h
    obtain ⟨xs,xz⟩ := (mem_ss _ _).mp hx
    refine nd _ xs (fun y hy => ?_)
    obtain ⟨t,ht,hs⟩ := splitS y hy
    have he := h _ hs
    rwa [mul_sub,Matrix.trace_sub,xz _ ht,sub_zero] at he
  intro x hx h
  obtain ⟨xs,xz⟩ := (mem_ss _ _).mp hx
  refine cen x ((mem_cent _ _).mpr ⟨xs,fun y hy => ?_⟩) xz
  obtain ⟨t,ht,hs⟩ := splitS y hy
  have he := h _ hs
  rw [mul_sub,sub_mul,((mem_cent _ _).mp ht).2 x xs] at he
  simpa using congrArg (fun a => a + x*t) he

end LieGrad

namespace LieGrad
open TupleDer
variable {k : Type} [Field k] {n : ℕ}
local instance : LieRing (M k n) := LieRing.ofAssociativeRing

def ac (g : (M k n)ˣ) (x : M k n) := g.val * x * (↑g⁻¹ : M k n)
lemma ac_inv (g : (M k n)ˣ) (x : M k n) : ac g (ac g⁻¹ x) = x := by
  simp [ac,mul_assoc]
lemma ac_mul (g : (M k n)ˣ) (x y : M k n) : ac g (x*y) = ac g x * ac g y := by
  simp [ac,mul_assoc]
lemma ac_tr (g : (M k n)ˣ) (x y : M k n) :
    Matrix.trace (ac g x * y) = Matrix.trace (x * ac g⁻¹ y) := by
  simp only [ac,mul_assoc,inv_inv]
  rw [Matrix.trace_mul_comm g.val, mul_assoc, mul_assoc]

variable {H : Subgroup (M k n)ˣ}
lemma ac_mem (g : H) {x : M k n} (hx : x ∈ lie H) : ac g.val x ∈ lie H := by
  simpa only [ac,Subgroup.coe_inv,inv_inv] using invariant g⁻¹ hx

lemma ac_cent (g : H) {x : M k n} (hx : x ∈ cent (lie H)) :
    ac g.val x ∈ cent (lie H) := by
  obtain ⟨ha,hc⟩ := (mem_cent _ _).mp hx
  refine (mem_cent _ _).mpr ⟨ac_mem g ha,fun y hy => ?_⟩
  have e := congrArg (ac g.val) (hc _ (ac_mem g⁻¹ hy))
  rwa [Subgroup.coe_inv,ac_mul,ac_mul,ac_inv] at e

lemma ac_ss (g : H) {x : M k n} (hx : x ∈ ss (lie H)) :
    ac g.val x ∈ ss (lie H) := by
  obtain ⟨ha,hc⟩ := (mem_ss _ _).mp hx
  refine (mem_ss _ _).mpr ⟨ac_mem g ha,fun y hy => ?_⟩
  rw [ac_tr]
  exact hc _ (ac_cent g⁻¹ hy)

lemma ac_rad (g : H) {x : M k n} (hx : x ∈ rad (lie H)) :
    ac g.val x ∈ rad (lie H) := by
  obtain ⟨ha,hc⟩ := (mem_rad _ _).mp hx
  refine (mem_rad _ _).mpr ⟨ac_mem g ha,fun y hy => ?_⟩
  rw [ac_tr]
  exact hc _ (ac_mem g⁻¹ hy)

def sig (g : H) : ss (lie H) ≃ₗ⁅k⁆ ss (lie H) where
  toFun x := ⟨ac g.val x.val,ac_ss g x.property⟩
  invFun x := ⟨ac (g⁻¹).val x.val,ac_ss g⁻¹ x.property⟩
  left_inv x := Subtype.ext (by change ac _ (ac _ _) = _; simp [ac,mul_assoc])
  right_inv x := Subtype.ext (ac_inv g.val x.val)
  map_add' x y := Subtype.ext (by
    change ac _ (x.val + y.val) = ac _ x.val + ac _ y.val
    simp [ac,mul_add,add_mul])
  map_smul' c x := Subtype.ext (by
    change ac _ (c • x.val) = c • ac _ x.val
    simp [ac])
  map_lie' := by
    intro x y
    apply Subtype.ext
    change ac g.val (x.val*y.val - y.val*x.val) =
      ac g.val x.val * ac g.val y.val - ac g.val y.val * ac g.val x.val
    rw [← ac_mul,← ac_mul]
    simp [ac,mul_sub,sub_mul]

end LieGrad

namespace LieGrad
open LieAlgebra

theorem kill {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] {n m : ℕ}
    (H : Subgroup (Mat k n)ˣ) (A : Fin m → H)
    (hc : ∀ B : Fin m → Mat k n,
      (∀ f, tupleVan H (fun i => (A i).val.val) f → MvPolynomial.eval (coords B) f = 0) →
      ∃ g : H, conjugate g.val (fun i => (A i).val.val) = B)
    (nd : (killingForm k L).Nondegenerate) (ρ : L →ₗ[k] Mat k n)
    (lie : ∀ x y, ρ ⁅x,y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hs : ∀ z : L, ∀ f, tupleVan H (fun i => (A i).val.val) f →
      tupleVan H (fun i => (A i).val.val) (tupleD m (ρ z) f))
    (U : LieSubalgebra k L) (hn : ∀ x ∈ U, IsNilpotent (ad k L x))
    (σ : Fin m → L ≃ₗ⁅k⁆ L) (hu : ∀ i, ∀ x ∈ U, σ i x ∈ U)
    (he : ∀ i x, ρ (σ i x) = (A i).val.val * ρ x * (↑((A i).val⁻¹) : Mat k n))
    (u : L) (hy : u ∈ U)
    (ha : ρ u ∈ Algebra.adjoin k (Set.range fun i => (A i).val.val)) : ρ u = 0 := by
  obtain ⟨z,hz⟩ := OrbitFull.solve nd U hn
  let W := Submodule.span k {x : L | ∃ i : ℕ, 1 ≤ i ∧ ⁅z,x⁆ = (i:k) • x}
  have sub : W ≤ (High k (ρ z) 1).comap ρ := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,hi,hx⟩
    show ρ x ∈ High k (ρ z) 1
    apply high_in hi
    rw [d_eq,← lie,hx,map_smul]
  refine limit H A (ρ z) (hs z) hc ?_ (ρ u) ha (sub (hz.1 hy))
  intro i
  have eq : ρ (σ i z - z) ∈ High k (ρ z) 1 := sub (hz.2 (σ i) (hu i))
  rwa [map_sub,he] at eq

end LieGrad

namespace LieGrad
open TupleDer LieAlgebra
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n m : ℕ}
local instance : LieRing (M k n) := LieRing.ofAssociativeRing

theorem descend (H : Subgroup (M k n)ˣ) (A : Fin m → H)
    (hc : ∀ B : Fin m → Mat k n,
      (∀ f, tupleVan H (fun i => (A i).val.val) f → MvPolynomial.eval (coords B) f = 0) →
      ∃ g : H, conjugate g.val (fun i => (A i).val.val) = B)
    (nd : ∀ X ∈ lie H, (∀ Y ∈ lie H, Matrix.trace (X*Y) = 0) → X = 0)
    (Γ : Subgroup (M k n)ˣ) (hΓ : Γ ≤ H) (ha : ∀ i, (A i).val ∈ Γ)
    (hr : ∀ X ∈ lie Γ, X ∈ Algebra.adjoin k (Set.range (fun i => (A i).val.val))) :
    ∀ X ∈ lie Γ, (∀ Y ∈ lie Γ, Matrix.trace (X*Y) = 0) → X = 0 := by
  let L := ss (lie H)
  let U := (rad (lie Γ)).comap L.incl
  obtain ⟨ht,hz⟩ := nd_ss H nd
  have nk := OrbitKill.nd L ht hz
  have nil (x : L) (hx : x ∈ U) : IsNilpotent (ad k L x) := by
    have hx' : x.val ∈ rad (lie Γ) := hx
    obtain ⟨hm,he⟩ := (mem_rad _ _).mp hx'
    exact isNilpotent_ad_of_isNilpotent (R:=k) (radical Γ x.val hm he)
  have st (i) (x : L) (hx : x ∈ U) : sig (A i) x ∈ U :=
    ac_rad (⟨(A i).val,ha i⟩ : Γ) (show x.val ∈ rad (lie Γ) from hx)
  have hv (x : L) := van_preserved H (fun i => (A i).val.val) x.val
    ((mem_ss _ _).mp x.property).1
  intro x hx he
  have hl : x ∈ L := by
    refine (mem_ss _ _).mpr ⟨mono hΓ hx,fun y hy => ?_⟩
    have hxy : Commute x y := (((mem_cent _ _).mp hy).2 _ (mono hΓ hx)).symm
    exact (Matrix.isNilpotent_trace_of_isNilpotent
      (hxy.isNilpotent_mul_right (radical Γ x hx he))).eq_zero
  have hu : (⟨x,hl⟩ : L) ∈ U := (mem_rad _ _).mpr ⟨hx,he⟩
  exact kill H A hc nk L.toSubmodule.subtype (fun _ _ => rfl) hv U nil
    (fun i => sig (A i)) st (fun _ _ => rfl) _ hu (hr x hx)

end LieGrad
