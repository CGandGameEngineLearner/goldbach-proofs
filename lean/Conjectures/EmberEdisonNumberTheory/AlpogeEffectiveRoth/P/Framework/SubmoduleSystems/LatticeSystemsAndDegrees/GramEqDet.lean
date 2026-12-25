module

public import Mathlib
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.AddSubmonoidMaximal

@[expose] public section

namespace ArithmeticProofFramework.AddSubmonoidNsmulMemTheory

variable {A B : Type*}

noncomputable def gramEqDet (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def mvPolynomialInProof_4 (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem addIdentity_7 (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) : gramEqDet c (n + n') = gramEqDet c n + gramEqDet c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem finsuppIdentity_3 (c : A → B →₀ ℤ) (a : A) (k : ℕ) : gramEqDet c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem mvPolynomialIdentity_49 (γ : A → ℝ) (n n' : A →₀ ℕ) : mvPolynomialInProof_4 γ (n + n') = mvPolynomialInProof_4 γ n + mvPolynomialInProof_4 γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private theorem mvPolynomialEqMul_12 (γ : A → ℝ) (a : A) (k : ℕ) : mvPolynomialInProof_4 γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def toFunMapZero_5 (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := gramEqDet c
  map_zero' := Finsupp.sum_zero_index
  map_add' := addIdentity_7 c

private noncomputable def toFunMvPolynomial (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ where
  toFun := mvPolynomialInProof_4 γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := mvPolynomialIdentity_49 γ

private theorem vIdentity_44 {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, gramEqDet c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, gramEqDet c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, gramEqDet c n = v := by
  change v ∈ AddMonoidHom.mrange (toFunMapZero_5 c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w hvImpl hw => exact add_mem hvImpl hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (toFunMapZero_5 c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (toFunMapZero_5 c) from neg b) m

private theorem sumIdentity_335 (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem moveEqFinsupp {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X) (r : R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

private noncomputable def trace {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h : H, move (h : G)

private theorem traceEqMove {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H]
    (v : X →₀ R) : trace H v = ∑ h : H, move (h : G) v :=
  AddMonoidHom.finsetSum_apply _ _ _

variable [MulAction G B]

private noncomputable def addSubgroupInProof_22 (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem addSubgroupBound_7 {s t : Set G} (hst : s ⊆ t) : addSubgroupInProof_22 B s ≤ addSubgroupInProof_22 B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩

private theorem traceEqZero_25 {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {v : B →₀ ℤ}
    (hvImpl : v ∈ addSubgroupInProof_22 B s) : trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ hvImpl
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift : trace H (Finsupp.single (g • b) (1 : ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [traceEqMove, moveEqFinsupp]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩ : H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]

variable [MulAction G A]

private theorem moveIdentity_28 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G) (a : A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem moveIdentity_33 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G)
    (n : A →₀ ℕ) : gramEqDet c (move g n) = move g (gramEqDet c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [gramEqDet]
  | add n n' hn hn' => simp only [map_add, addIdentity_7, hn, hn']
  | single a k => rw [moveEqFinsupp, finsuppIdentity_3, finsuppIdentity_3, map_nsmul, moveIdentity_28 hc]

omit [MulAction G B] in
private theorem mvPolynomialIdentity_199 {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G) (n : A →₀ ℕ) :
    mvPolynomialInProof_4 γ (move g n) = mvPolynomialInProof_4 γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, mvPolynomialIdentity_49, hn, hn']
  | single a k => rw [moveEqFinsupp, mvPolynomialEqMul_12, mvPolynomialEqMul_12, hγ]

private theorem mvPolynomialNonpos_3 {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (algebraMapIdentity_130 : ∀ n : A →₀ ℕ, gramEqDet c n = 0 → mvPolynomialInProof_4 γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ} (hn : gramEqDet c n ∈ addSubgroupInProof_22 B s) :
    mvPolynomialInProof_4 γ n ≤ 0 := by
  have hCombIdentity : gramEqDet c (trace H n) = 0 := by
    rw [← traceEqZero_25 hs hn, traceEqMove, traceEqMove]
    exact (map_sum (toFunMapZero_5 c) _ _).trans (Finset.sum_congr rfl fun h _ => moveIdentity_33 hc h n)
  have hSphereMembership : mvPolynomialInProof_4 γ (trace H n) = Fintype.card H * mvPolynomialInProof_4 γ n := by
    rw [traceEqMove, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (toFunMvPolynomial γ) _ _).trans (Finset.sum_congr rfl fun h _ => mvPolynomialIdentity_199 hγ h n)
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (hSphereMembership ▸ algebraMapIdentity_130 _ hCombIdentity) hcard

omit [MulAction G A] in
private noncomputable def addSubmonoidInProof_3 (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ) (γ : A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), gramEqDet c n - x.1 ∈ addSubgroupInProof_22 B (s : Set G) ∧ mvPolynomialInProof_4 γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [gramEqDet], by simp [mvPolynomialInProof_4]⟩
  add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n + m, ?_, by rw [mvPolynomialIdentity_49, hn', hm', Prod.snd_add]⟩
    rw [addIdentity_7, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (addSubgroupBound_7 Set.subset_union_left hn) (addSubgroupBound_7 Set.subset_union_right hm)

omit [MulAction G A] in
private theorem mvPolynomialMemAddSubmonoid_2 (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (gramEqDet c n, mvPolynomialInProof_4 γ n) ∈ addSubmonoidInProof_3 G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem finsuppMemAddSubmonoid (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ addSubmonoidInProof_3 G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [gramEqDet]⟩, by simp [mvPolynomialInProof_4]⟩

end Symmetry

theorem sumIdentity_166 {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (algebraMapIdentity_130 : ∀ n : A →₀ ℕ, gramEqDet c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, gramEqDet c n = Finsupp.single b 1) (neg : ∀ b, ∃ n, gramEqDet c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧ ∀ (g : G) b, f (g • b) = f b := by
  have hSphereMembership : AddSubmonoidCondition_3 (addSubmonoidInProof_3 G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s : Set G))
    exact mvPolynomialNonpos_3 hc hγ algebraMapIdentity_130 Subgroup.subset_closure (by simpa using hn)
  have hallImpl : ∀ v, ∃ t, (v, t) ∈ addSubmonoidInProof_3 G c γ := fun v => by
    obtain ⟨n, rfl⟩ := vIdentity_44 pos neg v
    exact ⟨_, mvPolynomialMemAddSubmonoid_2 c γ n⟩
  obtain ⟨F, hF⟩ := hSphereMembership.existsLogLogPos hallImpl
  have hdrop : ∀ (g : G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (finsuppMemAddSubmonoid c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (hdrop g b) ?_⟩
  · rw [← sumIdentity_335]
    simpa [finsuppIdentity_3, mvPolynomialEqMul_12] using hF _ _ (mvPolynomialMemAddSubmonoid_2 c γ (Finsupp.single a 1))
  · simpa using hdrop g⁻¹ (g • b)

end ArithmeticProofFramework.AddSubmonoidNsmulMemTheory
