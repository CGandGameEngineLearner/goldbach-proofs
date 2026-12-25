module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.LimConstAddLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.AntitoneIoiTheory
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false

section IsCMCondition
variable {N : Type} [CoordinateAlphabet N] {Q : PartitionPath N → Prop} {f : ColumnFunctional N} {x x' : PartitionPath N}

theorem isAdmissibleInProof_5 (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩

theorem addIdentity_245 (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + f (FilteredColumnSystem.twoColumnTest x' x (-ϑ)) := by
  have le : ∀ {x x' : PartitionPath N}, Q x → Q x' → ∀ ϑ, f (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ ϑ + f (FilteredColumnSystem.twoColumnTest x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have hvImpl := isAdmissibleInProof_5 hx' hx (-ϑ)
      have raise := h.raise _ ϑ hvImpl
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨hvImpl.1, hvImpl.2⟩ (isAdmissibleInProof_5 hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.withShifts]
      · rintro (_ | _) (_ | _) <;> simp [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.withShifts]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def completionIdentity (ϑ : ℝ) : ℝ := (f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (f (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)

theorem completionIdentityIdentity_13 : completionIdentity f x x' = completionIdentity f x' x := funext fun _ => add_comm _ _

theorem completionIdentityIdentity_9 (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) :
    completionIdentity f (x.move g) (x'.move g) = completionIdentity f x x' := by
  have e : ∀ {x x' : PartitionPath N}, Q x → Q x' → ∀ ϑ, f (FilteredColumnSystem.twoColumnTest (x.move g) (x'.move g) ϑ) = f (FilteredColumnSystem.twoColumnTest x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (isAdmissibleInProof_5 hx hx' ϑ) hg]
      simp only [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.mapLabels, apply_ite (PartitionPath.move g)]
  funext ϑ
  rw [completionIdentity, e hx hx', e hx' hx, completionIdentity]

theorem completionIdentityIdentity_2 (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.IsFiltrationOn I) (hI' : x'.IsFiltrationOn I)
    {w : PartitionPath N} (hw : Q w) (hw' : w.IsFiltrationOn I') (hd : Disjoint I I') : completionIdentity f (x.add w) (x'.add w) = completionIdentity f x x' := by
  have e : ∀ {x x' : PartitionPath N}, Q x → Q x' → x.IsFiltrationOn I → x'.IsFiltrationOn I → ∀ ϑ,
      f (FilteredColumnSystem.twoColumnTest (x.add w) (x'.add w) ϑ) = f (FilteredColumnSystem.twoColumnTest x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (isAdmissibleInProof_5 hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.mapLabels, apply_ite fun y : PartitionPath N => y.add w]
  funext ϑ
  rw [completionIdentity, e hx hx' hI hI', e hx' hx hI' hI, completionIdentity]

variable [DecidableEq N]

theorem maxIdentity_2 (R : ClosedSubUZeroData Q f) (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : L2Point.shiftedRelativeRank n n' ϑ = f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ := by
  have shift : (ShiftLattice.shift ϑ n'.pt).1 = R.T.scale (-ϑ) n'.pt.1 := by
    rw [R.T.scale_eq_shift_neg, neg_neg]
    rfl
  have idx := ClosedSubmoduleSystem.comapDistinctEqIntegralIdentity n.pt.2 (n.pt ⊓ ShiftLattice.shift ϑ n'.pt).2
  rw [ClosedSubmoduleSystem.comapDistinct, Sublattice.coe_inf, R.T.rel_inf, R.T.rel_eq_zero_of_le inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.relEqENNReal_9 hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem completionIdentityEqAdd (R : ClosedSubUZeroData Q f) (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : completionIdentity f x x' = fun ϑ => L2Point.shiftedRelativeRank n n' ϑ + L2Point.shiftedRelativeRank n' n ϑ :=
  funext fun ϑ => by rw [maxIdentity_2 R h hx hx' hn hn', maxIdentity_2 R h hx' hx hn' hn, completionIdentity]
end IsCMCondition

section MonotoneColIsModularLatticeData
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G : L2Point L)
theorem valueNonneg_34 (r : ℝ) : 0 ≤ L2Point.shiftedRelativeRank F G r := RealValuedLattice.relNonneg _ _
theorem antitoneInProof_3 : Antitone (L2Point.shiftedRelativeRank F G) := fun _ _ h => RealValuedLattice.relBound _ (G.monotoneGtShift h)
theorem distEqIoi_4 : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (L2Point.shiftedRelativeRank F G r + L2Point.shiftedRelativeRank G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (valueNonneg_34 F G r) (valueNonneg_34 G F r)))
end MonotoneColIsModularLatticeData

section Cube
variable {q : ℕ} {I : Finset MixedAlphabetIndex} {x : Bool → PartitionPath MixedAlphabetIndex}

variable (x) in
def expIdentity (A : Finset (Fin q)) (s : Fin q → Bool) : PartitionPath MixedAlphabetIndex := PartitionPath.mprInProof A fun i => (x (s i)).mvPolynomialIffAeval_2 i

variable (I) in
def detGtFromBlocks (A : Finset (Fin q)) : Finset MixedAlphabetIndex := A.biUnion fun i => I.image (MixedAlphabetIndex.supIdentity i)

private theorem disjointImage_2 {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (MixedAlphabetIndex.supIdentity i)) (I.image (MixedAlphabetIndex.supIdentity j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (MixedAlphabetIndex.supIdentityIff e).1).symm

theorem disjointImage_3 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (MixedAlphabetIndex.supIdentity i)) (detGtFromBlocks I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => disjointImage_2 fun e => h (e ▸ hj)

theorem expIdentityIdentity_17 (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    expIdentity x (insert i A) s = ((x (s i)).mvPolynomialIffAeval_2 i).add (expIdentity x A s) := PartitionPath.insertIdentity A i _

theorem expIdentityIdentity_11 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    expIdentity x A (Function.update s i b) = expIdentity x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).mvPolynomialIffAeval_2 j t = (x (s j)).mvPolynomialIffAeval_2 j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [expIdentity, PartitionPath.mprInProof, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).IsFiltrationOn I)
include hx

theorem expIdentity_79 (A : Finset (Fin q)) (s : Fin q → Bool) : (expIdentity x A s).IsFiltrationOn (detGtFromBlocks I A) :=
  PartitionPath.biUnionInProof A _ _ (fun _ _ => (hx _).mvPolynomialIffAeval_2 _) fun _ _ _ _ => disjointImage_2

variable {f : ColumnFunctional MixedAlphabetIndex} (h : ColumnFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f)
include h

theorem completionIdentityIdentity_10 (c : ℕ) (b : Bool) : completionIdentity f ((x b).mvPolynomialIffAeval_2 c) ((x !b).mvPolynomialIffAeval_2 c) = completionIdentity f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := moveIdentity_5 c I
  rw [hg _ (hx _), hg _ (hx _), completionIdentityIdentity_9 h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [completionIdentityIdentity_13, rfl]

theorem completionIdentityIdentity_11 (s : Fin q → Bool) (i : Fin q) :
    completionIdentity f (expIdentity x Finset.univ s) (expIdentity x Finset.univ (Function.update s i !s i)) = completionIdentity f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), expIdentityIdentity_17, expIdentityIdentity_17, expIdentityIdentity_11 out, Function.update_self,
    completionIdentityIdentity_2 h ⟨_, (hx _).mvPolynomialIffAeval_2 _⟩ ⟨_, (hx _).mvPolynomialIffAeval_2 _⟩ ((hx _).mvPolynomialIffAeval_2 _) ((hx _).mvPolynomialIffAeval_2 _) ⟨_, expIdentity_79 hx _ s⟩
      (expIdentity_79 hx _ s) (disjointImage_3 out), completionIdentityIdentity_10 hx h]
end Cube

section Zero
variable (Z : PowerInvariantGaussianModel) {x x' : PartitionPath MixedAlphabetIndex}

theorem distIdentity_98 (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) :
    Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : L2Filtration.jointRankMeasure (Z.F x) (Z.F x') = measureInProof_5 p q r :=
    L2Filtration.measureIdentity _ _ fun a b => (realIdentity_2 p q r a b).trans (h a b).symm
  rw [Z.rep.withLpIdentity aevalIffImpMap Z.model hx hx', law, maxIdentity_6]
  rw [L2Filtration.dist_sq_eq_integral_sq_sub, law, integralEqPow]

theorem completionIdentityEqDist (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    completionIdentity Z.J x x' = fun ϑ => 2 * gaussianPositivePart (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [completionIdentity, distIdentity_98 Z hx hx', distIdentity_98 Z hx' hx, dist_comm (Z.F x')]
  ring

theorem distIdentity_86 {I I' : Finset MixedAlphabetIndex} {y y' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) (hy : y.IsFiltrationOn I')
    (hy' : y'.IsFiltrationOn I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset MixedAlphabetIndex} {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn A → ∀ a,
      SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact FiniteMassSubmoduleSystem.Indep.distIdentity_29 (Z.prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.addEqRange aevalIffImpMap Z.model ⟨I, hx⟩).1.trans
      (Z.rep.addEqRange aevalIffImpMap Z.model ⟨I, hx'⟩).1.symm)

theorem integrableOnEqIoi_3 (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) : IntegrableOn (completionIdentity Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, completionIdentity Z.J x x' ϑ := Z.rep.integrableOnEqIoi aevalIffImpMap Z.model hx hx'

theorem distEqCard {q : ℕ} {I : Finset MixedAlphabetIndex} {x : Bool → PartitionPath MixedAlphabetIndex} (hx : ∀ b, (x b).IsFiltrationOn I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (expIdentity x A s)) (Z.F (expIdentity x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [expIdentity, PartitionPath.emptyEqAevalIff]
  | insert i A hi ih =>
    rw [expIdentityIdentity_17, expIdentityIdentity_17, distIdentity_86 Z ((hx _).mvPolynomialIffAeval_2 _) ((hx _).mvPolynomialIffAeval_2 _) (expIdentity_79 hx _ _) (expIdentity_79 hx _ _)
      (disjointImage_3 hi), ih, (integrableOnEqIoi_3 Z ⟨_, (hx _).mvPolynomialIffAeval_2 _⟩ ⟨_, (hx _).mvPolynomialIffAeval_2 _⟩).2,
      completionIdentityIdentity_10 hx Z.model.columnFunctionalAxioms, ← (integrableOnEqIoi_3 Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : PowerInvariantGaussianModel) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : PartitionPath MixedAlphabetIndex}
include hℓ

theorem logLeC_2 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ}
    (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) {C : ℝ} (hC : ∀ sh w, IsRowAllocation s.v sh w → logWeightPlusEntropy s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.primeDefectAxioms.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem completionIdentityBound_2 (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) : completionIdentity Z.J x x' ϑ - 2 ≤ completionIdentity (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : PartitionPath MixedAlphabetIndex}, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) - Z.Δ ℓ (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (logLeC_2 Z hℓ (isAdmissibleInProof_5 hx hx' ϑ) fun _ _ => logBound_219).trans (Real.log_le_log two_pos two)
  rw [completionIdentity, completionIdentity]
  linarith [one hx hx', one hx' hx]

variable (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ))
include R

theorem integrableOnEqIoi_2 : ∃ n : {x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} → R.T.X, ∀ x x', IntegrableOn (completionIdentity (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (completionIdentity (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ completionIdentity (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, completionIdentity (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.letIBGt hℓ
  choose n hn _ using fun x : {x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} => R.cDistinct aevalIffImpMap Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [completionIdentityEqAdd R hf.bGt x.2 x'.2 (hn x) (hn x')]
  exact ⟨(L2Point.integrableOnIoi _ _).add (L2Point.integrableOnIoi _ _), (antitoneInProof_3 _ _).add (antitoneInProof_3 _ _),
    fun _ => add_nonneg (valueNonneg_34 _ _ _) (valueNonneg_34 _ _ _), distEqIoi_4 _ _⟩

theorem ioiBound_6 {I : Finset MixedAlphabetIndex} {x : Bool → PartitionPath MixedAlphabetIndex} (hx : ∀ b, (x b).IsFiltrationOn I) :
    ∫ ϑ in Ioi 0, completionIdentity Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, completionIdentity (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := integrableOnEqIoi_2 Z hℓ R
  have plus : ∀ b, (x b).IsFinitelySupportedFiltration := fun b => ⟨I, hx b⟩
  refine ioiLeA (integrableOnEqIoi_3 Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} :=
    fun s => ⟨expIdentity x Finset.univ s, _, expIdentity_79 hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, completionIdentity Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), distEqCard Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (integralLeIoi ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact completionIdentityEqDist Z (plus _) (plus _) ▸ (continuousInProof_20 _).const_mul 2
    · refine le_of_eq_of_le ?_ (completionIdentityBound_2 Z hℓ (y s).2 (y _).2 _)
      simp only [completionIdentityEqDist Z (plus _) (plus _), completionIdentityEqDist Z (y _).2 (y _).2, dist, mulIdentity_184 pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, completionIdentity (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, completionIdentityIdentity_11 hx (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ)]
  have expIdentity := (Finset.sum_le_sum fun s _ => diag s).trans (distBound_119 (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at expIdentity
  linarith [le_of_mul_le_mul_left expIdentity (Nat.cast_pos.2 Fintype.card_pos)]

theorem hxModelEq (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ) :
    Z.Δ ℓ (FilteredColumnSystem.twoColumnTest x x' ϑ) = Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) := by
  have le : ∀ {x x' : PartitionPath MixedAlphabetIndex}, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → ∀ ϑ, Z.Δ ℓ (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) :=
    fun hx hx' ϑ => Z.model.primeDefectAxioms.le ℓ hℓ _ (isAdmissibleInProof_5 hx hx' ϑ)
  obtain ⟨I, hI⟩ := PartitionPath.polynomialNeNum (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := integrableOnEqIoi_2 Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := volumeRestrictEq int (integrableOnEqIoi_3 Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (ioiBound_6 Z hℓ R hI) anti (completionIdentityEqDist Z hx hx' ▸ (continuousInProof_20 _).const_mul 2) hValuePos_4
  rw [completionIdentity, completionIdentity] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end ArithmeticProofFramework.AntitoneIoiTheory
