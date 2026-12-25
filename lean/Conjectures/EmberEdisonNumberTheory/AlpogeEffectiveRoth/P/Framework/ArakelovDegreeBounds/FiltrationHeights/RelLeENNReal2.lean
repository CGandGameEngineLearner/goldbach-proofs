module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ZeroNeTopSupMemTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSubmoduleSystem.Sub ι} {n : T.toSubmoduleSystem.Sub Unit}

theorem comapDistinctEqZero (X : T.toSubmoduleSystem.Sub ι) : T.comapDistinct X X = 0 := sub_self _

theorem comapDistinctEqRel_2 (h : X ≤ Y) : T.comapDistinct X Y = -(T.rel Y X).toReal := by
  rw [comapDistinct, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, zero_sub]

theorem comapDistinctEqRel (h : Y ≤ X) : T.comapDistinct X Y = (T.rel X Y).toReal := by
  rw [comapDistinct, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]

theorem comapDistinctBound_2 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.comapDistinct X S ≤ T.comapDistinct Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.relBound_3 h S)) (ENNReal.toReal_mono hX (T.relBound S h))

theorem relDistinct_10 {Z : T.toSubmoduleSystem.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.relBound_2 X Y Z)

theorem relDistinct (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  relDistinct_10 (relDistinct_3 hX) (T.fin Y hY).2

theorem submoduleSystemSubMem_2 : T.o ∈ T.L Unit := SubmoduleSystem.Sub.nIdentity T.o ▸ T.pow_mem Unit

theorem valueNonneg_36 (S : T.toSubmoduleSystem.Sub ι) : 0 ≤ T.localRank S := ENNReal.toReal_nonneg

theorem hSLe (hS' : T.IsPure S') (h : S ≤ S') : T.localRank S ≤ T.localRank S' :=
  ENNReal.toReal_mono (relDistinct hS'.1 (hSTendstoMem 1 (T.pow_mem ι))) (T.relBound_3 h _)

theorem inrBoundEqS (hS : T.IsPure S) : T.inrBound S = S :=
  le_antisymm (inrBoundBound_2 hS.1 hS le_rfl) (inrBoundBound hS.1 hS.2.1).2.1

theorem pureSubNonnegEq (hS : T.IsPure S) {r s : ℝ} (h : r ≤ s) : T.scale r S ⊓ T.scale s (T.o.pow ι) = T.scale s S := by
  have e : s = r + (s - r) := by ring
  rw [e, singleEqMul _ _ hS.1, singleEqMul _ _ hSSIdentityMem, ← infMemHSEq r hS.1 (T.scale_mem_C _ _ hSSIdentityMem), hS.2.2 _ (sub_nonneg.2 h)]

theorem relEqENNReal_45 (hS : T.IsPure S) (r s : ℝ) :
    T.rel (T.scale r S) (T.scale s S) = ENNReal.ofReal ((s - r) * T.localRank S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.relEqENNReal (sub_nonneg.2 h), ← relEqENNReal r hS.1 (T.scale_mem_C _ _ hS.1), ← singleEqMul _ _ hS.1, ← e]
  · rw [T.rel_eq_zero_of_le (subAddCancelSubNonnegLe h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (valueNonneg_36 S))]

theorem relEqENNReal_27 (hS : T.IsPure S) (r : ℝ) : T.rel (T.scale r S) S = ENNReal.ofReal (-r * T.localRank S) := by
  simpa only [sIdentity hS.1, zero_sub] using relEqENNReal_45 hS r 0

theorem relEqENNReal_28 (hS : T.IsPure S) (r : ℝ) : T.rel S (T.scale r S) = ENNReal.ofReal (r * T.localRank S) := by
  simpa only [sIdentity hS.1, sub_zero] using relEqENNReal_45 hS 0 r

theorem comapDistinctEqMul (hS : T.IsPure S) (φ : ℝ) : T.comapDistinct (T.scale (-φ) S) S = φ * T.localRank S := by
  rw [comapDistinct, relEqENNReal_27, relEqENNReal_28, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem addLeS {S'' : T.toSubmoduleSystem.Sub ι} (hS : T.IsPure S) (hS' : T.IsPure S') (hS'' : T.IsPure S'') (h : S ⊔ S' ≤ S'') :
    T.localRank S + T.localRank S' ≤ T.localRank S'' + T.localRank (S ⊓ S') := by
  have e := inrBoundIdentity_3 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [inrBoundEqS hS, inrBoundEqS hS', inrBoundEqS (hS.degreeOfLeN hS')] at e
  linarith [hSLe hS'' (inrBoundBound_2 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem comapSubmoduleBound_3 (t : Matrix κ ι ℤ) {B : T.toSubmoduleSystem.Sub κ} (hS : T.IsPure S) (hK : T.IsPure (S ⊓ Sub.comap t ⊥))
    (hB : T.IsPure B) (h : S.map t ≤ B) : T.localRank S ≤ T.localRank (S ⊓ Sub.comap t ⊥) + T.localRank B := by
  have e := inrBoundIdentity_2 t hS.1 hS.2.1
  rw [inrBoundEqS hS, inrBoundEqS hK] at e
  linarith [hSLe hB (inrBoundBound_2 (T.map_mem_C t S hS.1) hB h)]

theorem relDistinct_14 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.scale φ S) (n.pow ι) ≠ ∞ :=
  relDistinct (T.scale_mem_C φ S hS.1) (subUnivIdentityMem hn)

theorem relDistinct_19 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.scale φ S) (n.pow ι ⊓ T.scale φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf]
  exact relDistinct_14 hS hn φ

theorem relDistinct_8 (hS : T.IsPure S) {φ : ℝ} (h : X ≤ T.scale φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.relBound_3 h S).trans (relEqENNReal_27 hS φ).le)

theorem relDistinct_9 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.scale φ S) ≠ ∞ :=
  relDistinct_10 ((relEqENNReal_28 hS φ).trans_ne ENNReal.ofReal_ne_top) (relDistinct_19 hS hn φ)

theorem comapDistinctEqRel_3 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S =
    φ * T.localRank S - (T.rel (T.scale (-φ) S) (n.pow ι)).toReal := by
  rw [comapDistinctIdentity_2 (S' := T.scale (-φ) S) ((T.rel_eq_zero_of_le inf_le_right).trans_ne ENNReal.zero_ne_top)
    (relDistinct_19 hS hn _) (relDistinct_8 hS le_rfl)
    ((relEqENNReal_28 hS _).trans_ne ENNReal.ofReal_ne_top), comapDistinctEqMul hS, comapDistinctEqRel_2 inf_le_right, inf_comm, T.rel_inf]
  ring

theorem comapDistinctLeRel (hS : T.IsPure S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (subUnivIdentityMem hn)).1 ?_)
  have e := pureSubNonnegEq hS (neg_nonpos.2 h)
  rw [sIdentity hSSIdentityMem, sIdentity hS.1] at e
  calc T.rel (n.pow ι ⊓ T.scale (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.scale (-φ) S) (n.pow ι ⊓ T.scale (-φ) S ⊓ T.o.pow ι) :=
        T.relBound _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.rel_inf _ _).trans_le (T.relBound_3 inf_le_left _)

theorem iocIdentity (hS : T.IsPure S) {φ ψ : ℝ} (h : n ≤ T.scale (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.scale (-ψ) S = n.pow ι ⊓ T.scale (-φ) S := by
  have hn : n.pow ι ≤ T.scale (-φ) (T.o.pow ι) := by
    rw [univIdentitySupIdentityEq _ (T.L_le_C _ submoduleSystemSubMem_2)]
    exact relLe h
  rw [← pureSubNonnegEq hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem valueNonneg_80 {φ : ℝ} (h : T.scale φ T.o ≤ T.scale (-φ) T.o) : 0 ≤ φ := by
  have := (T.toLatticeSystem.strictMonoGtIntegralIdentity Unit).monotone
    (show (⟨_, hSTendstoMem φ submoduleSystemSubMem_2⟩ : T.L Unit) ≤ ⟨_, hSTendstoMem (-φ) submoduleSystemSubMem_2⟩ from h)
  simp only [integralIdentityIdentity_6 _ submoduleSystemSubMem_2, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem relLeENNReal_6 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale φ T.o ≤ n) : T.rel (T.scale (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.localRank S' - T.localRank S)) + T.rel (T.scale (-φ) S) (n.pow ι) := by
  have ho : T.scale φ (T.o.pow ι) ≤ n.pow ι := by
    rw [univIdentitySupIdentityEq _ (T.L_le_C _ submoduleSystemSubMem_2)]
    exact relLe hn
  refine (T.relBound_2 _ (T.scale (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.relIdentity _ _).le)
  have hw := hS'.relLeENNReal_2 hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, subInProof, ← relEqENNReal (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.scale_mem_C _ _ hSSIdentityMem)),
    supMemHSEq _ hS.1 (T.scale_mem_C _ _ hSSIdentityMem), ← singleEqMul _ _ hSSIdentityMem, show -φ + 2 * φ = φ by ring] at hw
  exact (T.relBound _ (sup_le_sup_left ho _)).trans hw

end ArithmeticProofFramework.ZeroNeTopSupMemTheory
