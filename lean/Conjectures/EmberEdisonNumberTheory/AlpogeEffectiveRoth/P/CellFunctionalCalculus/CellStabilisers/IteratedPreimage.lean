module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IciIciInterIioTheory
open ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section General
variable {e f g : mvPolynomialMatrix M} {A B : M.Sub Unit}

theorem aIdentity_91 (he : e * e = e) (h : A ≤ integrableGtNorm e) : A.subInProof_3 e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((SubmoduleSystem.Sub.subIff_15 he).1 (h hx))
  exact le_antisymm (SubmoduleSystem.Sub.iffSub_2.2 fun x hx => (fix x hx).symm ▸ hx) fun x hx => ⟨x, hx, fix x hx⟩

theorem evalIffRingHom : A ≤ SubmoduleSystem.Sub.subInProof_18 f ⊥ ↔ A.subInProof_3 f = ⊥ := by
  rw [← le_bot_iff]
  exact ((SubmoduleSystem.Sub.galoisConnectionSub f) A ⊥).symm

theorem relLeCard (f : mvPolynomialMatrix M) (A B : M.Sub Unit) :
    RealValuedLattice.rel (L := M.Sub Unit) (A.subInProof_3 f) (B.subInProof_3 f) ≤ RealValuedLattice.rel A B := by
  rw [RealValuedLattice.relEqSub_2, RealValuedLattice.relEqSub_2, ← SubmoduleSystem.Sub.lSupEq]
  exact FiniteMassSubmoduleSystem.infLeInfRightSub f le_sup_right

theorem subLeCard (f : mvPolynomialMatrix M) (A B : M.Sub Unit) :
    RealValuedLattice.rankDistance (L := M.Sub Unit) (A.subInProof_3 f) (B.subInProof_3 f) ≤ RealValuedLattice.rankDistance A B := by
  rw [RealValuedLattice.relIdentity_2, RealValuedLattice.relIdentity_2]
  exact add_le_add (relLeCard f A B) (relLeCard f B A)

theorem relBound_10 (A B : M.Sub Unit) : RealValuedLattice.rel A B ≤ RealValuedLattice.rankDistance A B := by
  rw [RealValuedLattice.relIdentity_2]
  exact le_add_of_nonneg_right (RealValuedLattice.relNonneg B A)

theorem relKer (h : B.subInProof_3 g = ⊥) (A : M.Sub Unit) : FiniteMassSubmoduleSystem.rank (M := M) (A.subInProof_3 g) ≤ RealValuedLattice.rel A B := by
  have ker := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (inf_le_inf_left A (evalIffRingHom.2 h))
  rw [RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
  linarith [FiniteMassSubmoduleSystem.subIdentity_6 g A]

theorem subLeRel_2 (he : e * e = e) (f : mvPolynomialMatrix M) :
    FiniteMassSubmoduleSystem.finrankLeMinpoly (f - e) ≤ RealValuedLattice.rel (integrableGtNorm f) (integrableGtNorm e) + RealValuedLattice.rel (integrableGtNorm (1 - f)) (integrableGtNorm (1 - e)) := by
  have heImpl : IsIdempotentElem e := he
  have split : f - e = (1 - e) * f + -(e * (1 - f)) := by noncomm_ring
  rw [split]
  refine (FiniteMassSubmoduleSystem.addLeS _ _).trans (add_le_add ?_ ?_)
  · rw [← stabEq, mulIdentity_48]
    exact relKer (by rw [← mulIdentity_48, heImpl.one_sub_mul_self, botIff]) _
  · rw [FiniteMassSubmoduleSystem.subBoundSubmoduleSystemEq, ← stabEq, mulIdentity_48]
    exact relKer (by rw [← mulIdentity_48, heImpl.mul_one_sub_self, botIff]) _

theorem leadBound_2 (f g h : mvPolynomialMatrix M) : FiniteMassSubmoduleSystem.finrankLeMinpoly (f - h) ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly (f - g) + FiniteMassSubmoduleSystem.finrankLeMinpoly (g - h) := by
  simpa only [sub_add_sub_cancel] using FiniteMassSubmoduleSystem.addLeS (f - g) (g - h)

theorem subIdentity_74 (f g : mvPolynomialMatrix M) : FiniteMassSubmoduleSystem.finrankLeMinpoly (f - g) = FiniteMassSubmoduleSystem.finrankLeMinpoly (g - f) := by rw [← neg_sub, FiniteMassSubmoduleSystem.subBoundSubmoduleSystemEq]

theorem submoduleSystemSubLe_5 (c : K) (f : mvPolynomialMatrix M) : FiniteMassSubmoduleSystem.finrankLeMinpoly (c • f) ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly f :=
  FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (SubmoduleSystem.Sub.smulMemLe c f ⊤)
end General

variable (G : SubalgebraEndIdemSupportIdentityData_2 M) {φ ψ : mvPolynomialMatrix M} {S T : M.Sub Unit}

def stabInProof_16 (φ : mvPolynomialMatrix M) : mvPolynomialMatrix M := (G.existsSpanUniv fun i => G.π i * φ).choose

theorem stabEqMul (φ : mvPolynomialMatrix M) (i : ℤ) : stabInProof_16 G φ * G.π i = G.π i * φ * G.π i :=
  (G.existsSpanUniv fun i => G.π i * φ).choose_spec i

theorem oneIdentity_63 : stabInProof_16 G 1 = 1 := G.fEqG fun i => by rw [stabEqMul, mul_one, G.idem, one_mul]

theorem stabEqZero : stabInProof_16 G 0 = 0 := G.fEqG fun i => by simp [stabEqMul]

theorem addIdentity_198 (φ ψ : mvPolynomialMatrix M) : stabInProof_16 G (φ + ψ) = stabInProof_16 G φ + stabInProof_16 G ψ := G.fEqG fun i => by
  simp only [stabEqMul, add_mul, mul_add]

theorem subIdentity_81 (φ ψ : mvPolynomialMatrix M) : stabInProof_16 G (φ - ψ) = stabInProof_16 G φ - stabInProof_16 G ψ := G.fEqG fun i => by
  simp only [stabEqMul, sub_mul, mul_sub]

theorem smulMulAssocMulSmulCommEq (c : K) (φ : mvPolynomialMatrix M) : stabInProof_16 G (c • φ) = c • stabInProof_16 G φ := G.fEqG fun i => by
  simp only [stabEqMul, smul_mul_assoc, mul_smul_comm]

theorem iciEqZero (i : ℤ) : G.π i * G.degreeOfEqMinpoly (Set.Ici (i + 1)) = 0 := G.fEqG fun j => by
  rw [mul_assoc, G.mulIdentity_88, zero_mul]
  split_ifs with h
  exacts [G.supportIdentity i j (by simp only [Set.mem_Ici] at h; omega), mul_zero _]

variable {G} in
theorem iciIdentity_10 {i : ℤ} (h : Stab φ (G.oneLeFinrank i)) :
    G.degreeOfEqMinpoly (Set.Ici i) * (φ * G.degreeOfEqMinpoly (Set.Ici i)) = φ * G.degreeOfEqMinpoly (Set.Ici i) := by
  rw [← mulIff (G.mulIdentity_67 _), mulIdentity_48, ← G.iciIdentity]
  exact h

variable {G} in
theorem iciEqMul (h : ∀ i, Stab φ (G.oneLeFinrank i)) (i : ℤ) : G.π i * φ * G.degreeOfEqMinpoly (Set.Ici i) = G.π i * φ * G.π i := by
  have zero : G.π i * φ * G.degreeOfEqMinpoly (Set.Ici (i + 1)) = 0 := by
    rw [mul_assoc, ← iciIdentity_10 (h (i + 1)), ← mul_assoc, iciEqZero, zero_mul]
  rw [← sub_zero (G.π i * φ * G.degreeOfEqMinpoly (Set.Ici i)), ← zero, ← mul_sub, G.iciIdentity_2]

variable {G} in
theorem mulIdentity_320 (h : ∀ i, Stab φ (G.oneLeFinrank i)) (h' : ∀ i, Stab ψ (G.oneLeFinrank i)) :
    stabInProof_16 G (φ * ψ) = stabInProof_16 G φ * stabInProof_16 G ψ := G.fEqG fun i => by
  have up : G.degreeOfEqMinpoly (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
    rw [← mulIff (G.mulIdentity_67 _), mulIdentity_48, ← G.iciIdentity]
    exact (SubmoduleSystem.Sub.monotoneLLe ψ (G.leISupOfLeLe le_rfl)).trans (h' i)
  calc stabInProof_16 G (φ * ψ) * G.π i = G.π i * φ * (ψ * G.π i) := by simp only [stabEqMul, mul_assoc]
    _ = G.π i * φ * G.π i * (ψ * G.π i) := by rw [← iciEqMul       h, mul_assoc _ (G.degreeOfEqMinpoly _), up]
    _ = stabInProof_16 G φ * stabInProof_16 G ψ * G.π i := by rw [mul_assoc (stabInProof_16 G φ), stabEqMul, ← stabEqMul]; simp only [mul_assoc]

def iteratedPreimage (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.oneLeFinrank i).subInProof_3 (G.π i)
def subInProof_117 (S : M.Sub Unit) : M.Sub Unit := ⨆ i, iteratedPreimage G S i

theorem iSupMonoSubmoduleSystemLe_3 (h : S ≤ T) : subInProof_117 G S ≤ subInProof_117 G T :=
  iSup_mono fun _ => SubmoduleSystem.Sub.monotoneLLe _ (inf_le_inf_right _ h)

theorem iteratedPreimageBound_3 (S : M.Sub Unit) (i : ℤ) : iteratedPreimage G S i ≤ integrableGtNorm (G.π i) := submoduleSystemSubLe _ _

theorem submoduleSystemEqAdd (i : ℤ) : G.oneLeFinrank i ⊓ SubmoduleSystem.Sub.subInProof_18 (G.π i) ⊥ = G.oneLeFinrank (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.antitoneInProof_7 (by omega)) (evalIffRingHom.2 ?_))
  · set A := G.oneLeFinrank i ⊓ SubmoduleSystem.Sub.subInProof_18 (G.π i) ⊥
    have fix : A.subInProof_3 (G.degreeOfEqMinpoly (Set.Ici i)) = A := aIdentity_91 (G.mulIdentity_67 _) (inf_le_left.trans (G.iciIdentity i).le)
    rw [← fix, eq_add_of_sub_eq (G.iciIdentity_2 i), G.iciIdentity (i + 1)]
    refine (SubmoduleSystem.Sub.addBound_11 _ _ A).trans (sup_le ?_ (submoduleSystemSubLe _ _))
    exact (evalIffRingHom.1 inf_le_right).trans_le bot_le
  · rw [G.iciIdentity, ← mulIdentity_48, iciEqZero, botIff]

theorem iteratedPreimageEqAdd (S : M.Sub Unit) (i : ℤ) :
    FiniteMassSubmoduleSystem.rank (iteratedPreimage G S i) = FiniteMassSubmoduleSystem.rank (S ⊓ G.oneLeFinrank i) - FiniteMassSubmoduleSystem.rank (S ⊓ G.oneLeFinrank (i + 1)) := by
  rw [FiniteMassSubmoduleSystem.subIdentity_6 (G.π i) (S ⊓ G.oneLeFinrank i), inf_assoc, submoduleSystemEqAdd, add_sub_cancel_right, iteratedPreimage]

theorem icoEqSub (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    FiniteMassSubmoduleSystem.rank (⨆ i ∈ Set.Ico a b, iteratedPreimage G S i) = FiniteMassSubmoduleSystem.rank (S ⊓ G.oneLeFinrank a) - FiniteMassSubmoduleSystem.rank (S ⊓ G.oneLeFinrank b) := by
  induction b, h using Int.leInduction with
  | base => simp [FiniteMassSubmoduleSystem.rank_bot]
  | succ b hb ih =>
    have ins : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext i
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    have disjointSpan : iteratedPreimage G S b ⊓ ⨆ i ∈ Set.Ico a b, iteratedPreimage G S i = ⊥ :=
      ((G.isComplLinearMap b).disjoint.mono ((iteratedPreimageBound_3 G S b).trans (G.leISupOfLeLe le_rfl))
        (iSup₂_le fun i hi => (iteratedPreimageBound_3 G S i).trans (G.leISupOfLeLe_2 hi.2))).eq_bot
    have add := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (iteratedPreimage G S b) (⨆ i ∈ Set.Ico a b, iteratedPreimage G S i)
    rw [disjointSpan, FiniteMassSubmoduleSystem.rank_bot, add_zero, ih, iteratedPreimageEqAdd] at add
    rw [ins, iSup_insert, add]
    ring

theorem monoMonotoneEq (S : M.Sub Unit) : FiniteMassSubmoduleSystem.rank (subInProof_117 G S) = FiniteMassSubmoduleSystem.rank S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-n : ℤ) n, iteratedPreimage G S i := fun m n h =>
    biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have all : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-n : ℤ) n, iteratedPreimage G S i = subInProof_117 G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup _ i) (iSup_le fun i =>
      le_iSup_of_le (i.natAbs + 1) (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))
  have lim := CompleteRankLattice.tendstoGtAtTop_7 mono
  rw [all] at lim
  have anti : Antitone fun i => S ⊓ G.oneLeFinrank i := fun _ _ h => inf_le_inf_left S (G.antitoneInProof_7 h)
  have low : Tendsto (fun n : ℕ => val (S ⊓ G.oneLeFinrank (-n))) atTop (𝓝 (val S)) := by
    have mono' : Monotone fun n : ℕ => G.oneLeFinrank (-n) := fun _ _ h => G.antitoneInProof_7 (by omega)
    have top : ⨆ n : ℕ, G.oneLeFinrank (-n) = ⊤ := top_le_iff.1 (G.topIdentity_18.ge.trans (iSup_le fun i =>
      le_iSup_of_le i.natAbs (G.antitoneInProof_7 (by omega))))
    have := CompleteRankLattice.tendstoGtAtTop_7 (a := fun n : ℕ => S ⊓ G.oneLeFinrank (-n)) fun _ _ h => anti (by omega)
    rwa [← CompleteRankLattice.infLeInfLeftRelBoundEq mono'.directed_le, top, inf_top_eq] at this
  have high : Tendsto (fun n : ℕ => val (S ⊓ G.oneLeFinrank n)) atTop (𝓝 0) := by
    have := CompleteRankLattice.tendstoGtAtTop_6 anti
    rw [← inf_iInf, G.botIdentity_15, inf_bot_eq, CompleteRankLattice.val_bot] at this
    exact this.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique lim ?_
  simpa only [sub_zero, FiniteMassSubmoduleSystem.subCardEq, ← icoEqSub G S (neg_le_self (Int.natCast_nonneg _))] using low.sub high

variable {G} in
theorem sIdentity_36 (h : ∀ i, Stab (G.π i) S) : subInProof_117 G S = S :=
  FiniteMassSubmoduleSystem.aEqB_4 (iSup_le fun i => (SubmoduleSystem.Sub.monotoneLLe _ inf_le_left).trans (h i)) (monoMonotoneEq G S).ge

theorem topIdentity_80 : subInProof_117 G ⊤ = ⊤ := sIdentity_36 fun _ => le_top

variable {G} in
theorem subIdentityISupMonoLe (h : ∀ i, Stab φ (G.oneLeFinrank i)) (S : M.Sub Unit) :
    (subInProof_117 G S).subInProof_3 (stabInProof_16 G φ) ≤ subInProof_117 G (S.subInProof_3 φ) := by
  rw [subInProof_117, FiniteMassSubmoduleSystem.subIdentity_11]
  refine iSup_mono fun i => ?_
  have fix : (S ⊓ G.oneLeFinrank i).subInProof_3 (G.degreeOfEqMinpoly (Set.Ici i)) = S ⊓ G.oneLeFinrank i :=
    aIdentity_91 (G.mulIdentity_67 _) (inf_le_right.trans (G.iciIdentity i).le)
  rw [iteratedPreimage, ← SubmoduleSystem.Sub.mulIdentity_15, stabEqMul, ← iciEqMul h, SubmoduleSystem.Sub.mulIdentity_15, fix, SubmoduleSystem.Sub.mulIdentity_15]
  exact SubmoduleSystem.Sub.monotoneLLe _ (le_inf (SubmoduleSystem.Sub.monotoneLLe φ inf_le_left)
    ((SubmoduleSystem.Sub.monotoneLLe φ inf_le_right).trans (h i)))

variable {G} in
theorem topIdentityLe (h : ∀ i, Stab φ (G.oneLeFinrank i)) : integrableGtNorm (stabInProof_16 G φ) ≤ subInProof_117 G (integrableGtNorm φ) := by
  simpa only [topIdentity_80, integrableGtNorm] using subIdentityISupMonoLe h ⊤

variable {G} in
theorem transEqLe (h : ∀ i, Stab φ (G.oneLeFinrank i)) : FiniteMassSubmoduleSystem.finrankLeMinpoly (stabInProof_16 G φ) ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly φ :=
  (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (topIdentityLe h)).trans_eq (monoMonotoneEq G _)

variable {G} in
theorem mulIdentityUnitsEq {u : (mvPolynomialMatrix M)ˣ} (h : ∀ i, Stab u.1 (G.oneLeFinrank i)) (h' : ∀ i, Stab u⁻¹.1 (G.oneLeFinrank i))
    (S : M.Sub Unit) : (subInProof_117 G S).subInProof_3 (stabInProof_16 G u.1) = subInProof_117 G (S.subInProof_3 u.1) := by
  let v : (mvPolynomialMatrix M)ˣ := ⟨stabInProof_16 G u.1, stabInProof_16 G u⁻¹.1, by rw [← mulIdentity_320 h h', Units.mul_inv, oneIdentity_63],
    by rw [← mulIdentity_320 h' h, Units.inv_mul, oneIdentity_63]⟩
  refine FiniteMassSubmoduleSystem.aEqB_4 (subIdentityISupMonoLe h S) ?_
  rw [monoMonotoneEq, appIdentitySubalgebraEnd u, ← monoMonotoneEq G S]
  exact (appIdentitySubalgebraEnd v _).ge

end ArithmeticProofFramework.PrimePowerModules.IciIciInterIioTheory
