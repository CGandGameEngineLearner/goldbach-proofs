module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.EqvEvalIff
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.RbCat

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def cMFieldProperties_8 (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m) (ω : UniformDyadicSample (I ∪ I') j) :
    UniformDyadicSample I j × UniformDyadicSample I' j :=
  ((g c).1 • ω.restrict subset_union_left, (g c).2 • ω.restrict subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem injectiveCMFieldProperties_2 (c : Fin m) : Function.Injective (cMFieldProperties_8 g c : UniformDyadicSample (I ∪ I') j → _) := fun _ _ h =>
  UniformDyadicSample.injectiveInProof_25 subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))

private theorem labIff_2 (σ : Equiv.Perm (Fin (2 ^ j))) (Y : SamplePartition BinaryIndex) (ω ω' : UniformDyadicSample I j) :
    (σ • ω).lab Y = (σ • ω').lab Y ↔ ω.lab Y = ω'.lab Y := by
  rw [UniformDyadicSample.labIdentity_9, UniformDyadicSample.labIdentity_9]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩

theorem labIff_4 (hx : TagCondition I x) (hx' : TagCondition I' x') {e : ℝ} (he : 0 < e) (c : Fin m) (ω ω' : UniformDyadicSample (I ∪ I') j) :
    ω.lab (x.add x' e) = ω'.lab (x.add x' e) ↔ (cMFieldProperties_8 g c ω).1.lab (x e) = (cMFieldProperties_8 g c ω').1.lab (x e) ∧
      (cMFieldProperties_8 g c ω).2.lab (x' e) = (cMFieldProperties_8 g c ω').2.lab (x' e) := by
  rw [iteEqRightNotGeEq_2 he, UniformDyadicSample.labIffFinrankBound subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (labIff_2 _ _ _ _).symm (labIff_2 _ _ _ _).symm

def weierstrassPIdentity (E : Finset ℝ) (j : ℕ) (e : E) : EuclideanPlane := !₂[e * derivMemW j, 0]

structure SignIdentityWittVectorCondition (I I' : Finset BinaryIndex) (E : Finset ℝ) (x x' : PartitionPath BinaryIndex) : Prop where
  on : TagCondition I x
  hcovInProof : TagCondition I' x'
  sub : singleIdentity_5 x ⊆ E
  sub' : singleIdentity_5 x' ⊆ E
  sub_add : singleIdentity_5 (x.add x') ⊆ E

private theorem mulLeMulOfNonnegRightValuePos (hx : x.IsFinitelySupportedFiltration) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    CondSuccCondition (R * derivMemW j) (cMFieldProperties_3 I j x E) (cMFieldProperties_2 I j x) :=
  existsLabCMFieldProperties hx (singleIdentity_16 hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (valuePos_10 j).le

private theorem idealMembershipLeMul_2 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) : (cMFieldProperties_3 I j x E).idealMembership ≤ R * derivMemW j :=
  mulBoundInProof_110 hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2

private theorem idealMembershipLeMul (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((cMFieldProperties_3 I j x E).mul (cMFieldProperties_3 I' j x' E)).idealMembership ≤ R * derivMemW j :=
  (mvPolynomialMatrix.maxIdentity_4 _ _).trans_le (max_le (idealMembershipLeMul_2 hR hE) (idealMembershipLeMul_2 hR hE))

private theorem subLeRfl (h : SignIdentityWittVectorCondition I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (UniformDyadicSample I j × UniformDyadicSample I' j) × Fin n → UniformDyadicSample (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, cMFieldProperties_8 g (φ β).2 (φ β).1 = β.1)
    (hδ : |ioiLogUniv (x.add x') (I ∪ I') j - (ioiLogUniv x I j + ioiLogUniv x' I' j)| ≤ δ) (c : ℝ) :
    ElimConditionIdealMembership φ (Fin m) (weierstrassPIdentity E j) δ (R * derivMemW j) (((cMFieldProperties_2 I j x).mul (cMFieldProperties_2 I' j x')).up c)
      ((cMFieldProperties_2 (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((detLogEvalDistinct h.sub).mul (detLogEvalDistinct h.sub')).up le_rfl, ?_,
    (mulLeMulOfNonnegRightValuePos (h.on.add h.hcovInProof).1.1 hE).up c, idealMembershipLeMul hR hE, idealMembershipLeMul_2 (x := x.add x') (I := I ∪ I') hR hE⟩
  refine elimCondition_7 hφ (fun β => (φ β).2) _ (((recGt_2 _ _ _ _).mul (recGt_2 _ _ _ _)).up c)
    ((recGt_2 _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key : ∀ (e : E) β β', (φ β).2 = (φ β').2 → (φ β).1.lab (x.add x' e) = (φ β').1.lab (x.add x' e) →
        β.1.1.lab (x e) = β'.1.1.lab (x e) ∧ β.1.2.lab (x' e) = β'.1.2.lab (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (labIff_4 h.on h.hcovInProof (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -ioiLogUniv x I j + -ioiLogUniv x' I' j + c ≤ -ioiLogUniv (x.add x') (I ∪ I') j + c + δ
    linarith [(abs_le.1 hδ).2]

private theorem subAddLeRfl (h : SignIdentityWittVectorCondition I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : UniformDyadicSample (I ∪ I') j × Fin m → (UniformDyadicSample I j × UniformDyadicSample I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = cMFieldProperties_8 g β.2 β.1)
    (hδ : |ioiLogUniv (x.add x') (I ∪ I') j - (ioiLogUniv x I j + ioiLogUniv x' I' j)| ≤ δ) (c : ℝ) :
    ElimConditionIdealMembership φ (Fin m) (weierstrassPIdentity E j) δ (R * derivMemW j) ((cMFieldProperties_2 (I ∪ I') j (x.add x')).up c)
      (((cMFieldProperties_2 I j x).mul (cMFieldProperties_2 I' j x')).up c) := by
  refine ⟨_, _, (detLogEvalDistinct h.sub_add).up le_rfl, ?_,
    ((mulLeMulOfNonnegRightValuePos h.on.1.1 hE).mul (mulLeMulOfNonnegRightValuePos h.hcovInProof.1.1 hE)).up c, idealMembershipLeMul_2 (x := x.add x') (I := I ∪ I') hR hE,
    idealMembershipLeMul hR hE⟩
  refine elimCondition_7 hφ (fun β => β.2) _ ((recGt_2 _ _ _ _).up c)
    (((recGt_2 _ _ _ _).mul (recGt_2 _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (labIff_4 (g := g) h.on h.hcovInProof (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -ioiLogUniv (x.add x') (I ∪ I') j + c ≤ -ioiLogUniv x I j + -ioiLogUniv x' I' j + c + δ
    linarith [(abs_le.1 hδ).1]

private theorem addBound_368 (hd : Disjoint I I') {ι : Type} [Fintype ι] (z : ι → PartitionPath BinaryIndex × PartitionPath BinaryIndex)
    (hz : ∀ i, TagCondition I (z i).1 ∧ TagCondition I' (z i).2) : ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, SignIdentityWittVectorCondition I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |ioiLogUniv ((z i).1.add (z i).2) (I ∪ I') j -
        (ioiLogUniv (z i).1 I j + ioiLogUniv (z i).2 I' j)| ≤ C * (derivMemW j * (j + 1)) := by
  choose C hC using fun i => unionBound hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => singleIdentity_5 (z i).1 ∪ singleIdentity_5 (z i).2 ∪ singleIdentity_5 ((z i).1.add (z i).2)
  have sub : ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => singleIdentity_5 (z i).1 ∪ singleIdentity_5 (z i).2 ∪ singleIdentity_5 ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact ePosInProof hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := valuePos_10 j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)

private theorem logBound_45 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem logLeAdd_7 {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h₁ : Real.log m ≤ Real.log ((2 ^ j) ^ C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]

private theorem supportBound_4 {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (derivMemW j * (j + 1))) +
      2 * Real.pi * (R * derivMemW j) * (C' * (j + 1)) + 14 * (R * derivMemW j) * L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (tendstoGtAtTop_48.const_mul (2 * C))).add
    (tendstoGtAtTop_48.const_mul (2 * Real.pi * R * C'))).add (tendstoAtTop_2.const_mul (14 * R * L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj

theorem atTopInProof_2 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2) (ha : ∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (adjoinIdentity 1 (fun k => (cMFieldProperties_2 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (cMFieldProperties_2 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (adjoinIdentity 1 (fun k => ((cMFieldProperties_2 I j (b k).c.1).mul (cMFieldProperties_2 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((cMFieldProperties_2 I j (a i).c.1).mul (cMFieldProperties_2 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, elimSym_2⟩ := addBound_368 hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := equivLtCard (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have mulMemOfReal : Tendsto (fun j : ℕ => (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have f₁ : Tendsto (fun j : ℕ => (1 + 1 / 2 ^ j : ℝ)) atTop (𝓝 1) := by simpa using mulMemOfReal.const_add 1
  have f₂ : Tendsto (fun j : ℕ => (1 - 1 / 2 ^ j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (mulMemOfReal.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I') + 1), supportBound_4 hη f₁ C R C' L,
    supportBound_4 hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj' : #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := UniformDyadicSample.nonempty_of_isPushforward hj'
  have := UniformDyadicSample.nonempty_of_isPushforward ((card_le_card subset_union_left).trans hj')
  have := UniformDyadicSample.nonempty_of_isPushforward ((card_le_card subset_union_right).trans hj')
  let S : UniformDyadicSample I j × UniformDyadicSample I' j → Finset (Fin n) := fun y => {c | ∃ ω, cMFieldProperties_8 g c ω = y}
  have hS : ∀ y c, c ∈ S y ↔ ∃ ω, cMFieldProperties_8 g c ω = y := fun y c => by simp [S]
  have hcov' : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀ : UniformDyadicSample I j × UniformDyadicSample I' j := Classical.arbitrary _
  have hi0Impl : 0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have hn0Impl : 0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 hi0Impl
  have := Fin.pos_iff_nonempty.1 hn0Impl
  have hIsWeightedHomogeneousGtOne : 0 ≤ R * derivMemW j := mul_nonneg hR (valuePos_10 j).le
  have hq : ∀ e, ‖weierstrassPIdentity E j e‖ ≤ R * derivMemW j := fun e => (normIdentity_14 _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (valuePos_10 j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (valuePos_10 j).le)
  have hμ : Real.log (Fintype.card (Fin n)) ≤ C' * (j + 1) := by
    rw [Fintype.card_fin]
    exact logLeAdd_7 hn0Impl hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := injectiveIdentity_5 (cMFieldProperties_8 g) injectiveCMFieldProperties_2 S hS fun y => (hcov' y).2
    refine (adjoinIdentityLeExp F hφ hIsWeightedHomogeneousGtOne hq
      (fun k => subAddLeRfl (elimSym_2 (.inl k)).1 hR hE hφ hg ((elimSym_2 (.inl k)).2 j hj') _)
      (fun i => subAddLeRfl (elimSym_2 (.inr i)).1 hR hE hφ hg ((elimSym_2 (.inr i)).2 j hj') _) m
      (logBound_45 (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (kroneckerMapTraceEnd.valueNonneg_16 _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := injectiveIdentity_6 (cMFieldProperties_8 g) S hS fun y => (hcov' y).1
    refine (adjoinIdentityLeExp F hφ hIsWeightedHomogeneousGtOne hq
      (fun k => subLeRfl (elimSym_2 (.inl k)).1 hR hE hφ hg ((elimSym_2 (.inl k)).2 j hj') _)
      (fun i => subLeRfl (elimSym_2 (.inr i)).1 hR hE hφ hg ((elimSym_2 (.inr i)).2 j hj') _) m
      (logBound_45 (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (kroneckerMapTraceEnd.valueNonneg_16 _ _ _))
    have hpos : (0 : ℝ) < 1 - 1 / 2 ^ j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
