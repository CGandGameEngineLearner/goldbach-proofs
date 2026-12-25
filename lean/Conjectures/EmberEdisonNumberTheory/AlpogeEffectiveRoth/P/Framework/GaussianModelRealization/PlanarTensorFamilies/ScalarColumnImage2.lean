module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.RpowSumBoolTheory
variable {S C R ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {𝒜 : S → Type}
  [∀ σ, Fintype (𝒜 σ)] (F : Flat) {𝒰 : Filter S} {s : ℝ}

omit [∀ σ, Fintype (𝒜 σ)] in
theorem expBound_14 {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} (hu : TendstoIdealMembershipCondition 𝒰 u) (c : ι → C) :
    ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧ ∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ := by
  have h0 (σ i) : 0 ≤ (u (c i) σ).idealMembership := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨fun σ => ∑ i, (u (c i) σ).idealMembership, by simpa using tendsto_finsetSum univ fun i _ => hu (c i),
    fun σ => sum_nonneg fun i _ => h0 σ i, fun σ i l => ?_⟩
  exact (le_ciSup (f := fun l => ‖(u (c i) σ).d l‖) (Finite.bddAbove_range _) l).trans
    (single_le_sum (fun i _ => h0 σ i) (mem_univ i))

omit [∀ σ, Fintype (𝒜 σ)] in
theorem tendstoBound_14 {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t)
    (c : ι → C) (r : κ → R) : ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧
      (∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ) ∧ ∀ σ k l, ‖(t (r k) σ).d l‖ ≤ ρ σ := by
  obtain ⟨ρ, h, h0, hρ⟩ := expBound_14 hu c
  obtain ⟨ρ', h', h0Impl, hLamBound_4⟩ := expBound_14 ht r
  exact ⟨fun σ => ρ σ + ρ' σ, by simpa using h.add h', fun σ => add_nonneg (h0 σ) (h0Impl σ),
    fun σ i l => (hρ σ i l).trans (le_add_of_nonneg_right (h0Impl σ)),
    fun σ k l => (hLamBound_4 σ k l).trans (le_add_of_nonneg_left (h0 σ))⟩

theorem tendstoGtExp {f ρ : S → ℝ} {x : ℝ} (hf : Tendsto f 𝒰 (𝓝 x)) (h : Tendsto ρ 𝒰 (𝓝 0)) (c : ℝ) :
    Tendsto (fun σ => f σ * Real.exp (Real.pi * ρ σ * c / s)) 𝒰 (𝓝 x) := by
  simpa using hf.mul (((h.const_mul Real.pi).mul_const c).div_const s).rexp

theorem tendstoGtAdd_2 (hs : 0 < s) {P : S → kroneckerMapTraceEnd} {x : ℝ} (hP : Tendsto (fun σ => (P σ).ex F s) 𝒰 (𝓝 x))
    {ρ : S → ℝ} (h : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) :
    Tendsto (fun σ => (P σ).ex F (s + 4 * ρ σ)) 𝒰 (𝓝 x) := by
  have hG : Tendsto (fun σ => s / (s + 4 * ρ σ)) 𝒰 (𝓝 1) := by
    simpa [hs.ne', Pi.div_def] using
      (tendsto_const_nhds (x := s)).div ((h.const_mul 4).const_add s) (by simpa using hs.ne')
  have := hP.rpow hG (Or.inr one_pos)
  rw [Real.rpow_one] at this
  exact this.congr fun σ => (kroneckerMapTraceEnd.powIdentity_34 F hs (by linarith [h0 σ]) _).symm

variable (s) (u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) (t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ))

def dataAt (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (σ : S) : kroneckerMapTraceEnd :=
  adjoinIdentity s (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h)) m

variable (𝒰) in
def subfieldInProof_3 (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (x : ℝ) : Prop :=
  Tendsto (fun σ => (dataAt s u t b a m σ).ex F s) 𝒰 (𝓝 x)

variable {F s u t} {b : κ → Tag R} {a : ι → Tag C} {m m' : Matrix κ ι ℚ} {x y z : ℝ}

theorem dataAtLeB (hs : 0 < s) (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in 𝒰, (evalEqZero s (t r σ) (u c σ)).ex F s ≤ B) (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : ∃ B : ℝ, ∀ᶠ σ in 𝒰, |(dataAt s u t b a m σ).ex F s| ≤ B := by
  choose B hB using hb
  obtain ⟨ρ, h, h0, hρ, hLamBound_4⟩ := tendstoBound_14 hu ht (fun i => (a i).c) fun k => (b k).c
  have h2 : 0 < 2 * s := by linarith
  refine ⟨(∑ k, ∑ i, Real.exp ((-(s * (b k).h) + s * (a i).h) / (2 * s)) * B (a i).c (b k).c ^ (s / (2 * s))) ^
    (2 * s / s), ?_⟩
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < s / 4 by linarith),
    eventually_all.2 fun k => eventually_all.2 fun i => hB (a i).c (b k).c] with σ hσ hσ'
  have hle := adjoinIdentityLeSum F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
    (fun i => (u (a i).c σ).up (s * (a i).h)) hs.le m (h0 σ) (hLamBound_4 σ) (hρ σ) (by linarith) h2
  rw [abs_of_nonneg (kroneckerMapTraceEnd.valueNonneg_16 ..), kroneckerMapTraceEnd.powIdentity_34 F h2 hs]
  refine Real.rpow_le_rpow (kroneckerMapTraceEnd.valueNonneg_16 ..) (hle.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_))
    (div_pos h2 hs).le
  rw [expIdentity_42, kroneckerMapTraceEnd.powIdentity_34 F hs h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (kroneckerMapTraceEnd.valueNonneg_16 ..) (hσ' k i) (div_pos hs h2).le)
    (Real.exp_pos _).le

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem zXCondition_13 (e : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) (σ : S) {c c' : C} (h : c = c') {x x' : ℝ} (hx : x ≤ x') :
    ((e c σ).up x).ZXCondition ((e c' σ).up x') :=
  h ▸ ((mvPolynomialMatrix.Loc.reflImpl _).up hx).evalDistinct (mvPolynomialMatrix.CramerGeneratesSolutionsGlobalData.reflImpl (e c σ))

variable [𝒰.NeBot]

theorem subfieldInProof_3.scalarColumnImage (hs : 0 < s) (hu : TendstoIdealMembershipCondition 𝒰 u) {a' : ι' → Tag C} {q : Matrix ι ι' ℚ}
    (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h : subfieldInProof_3 F 𝒰 s u t b a m x) (h' : subfieldInProof_3 F 𝒰 s u t b a' (m * q) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := expBound_14 hu fun i => (a i).c
  exact le_of_tendsto_of_tendsto' h' (tendstoGtExp h hρ _) fun σ => adjoinIdentityBound_2 F _ _ _ m q
    (fun i i' e => zXCondition_13 u σ (hq i i' e).1 (mul_le_mul_of_nonneg_left (hq i i' e).2 hs.le)) (h0 σ) (hd σ) hs

theorem subfieldInProof_3.row (hs : 0 < s) (ht : TendstoIdealMembershipCondition 𝒰 t) {b' : κ' → Tag R} {p : Matrix κ' κ ℚ}
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (h : subfieldInProof_3 F 𝒰 s u t b a m x) (h' : subfieldInProof_3 F 𝒰 s u t b' a (p * m) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := expBound_14 ht fun k => (b k).c
  exact le_of_tendsto_of_tendsto' h' (tendstoGtExp h hρ _) fun σ => adjoinIdentityBound_6 F _ _ _ m p
    (fun k' k e => zXCondition_13 t σ (hp k' k e).1.symm (neg_le_neg (mul_le_mul_of_nonneg_left (hp k' k e).2 hs.le)))
    (h0 σ) (hd σ) hs

theorem subfieldInProof_3.add (hs : 0 < s) (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t) (h : subfieldInProof_3 F 𝒰 s u t b a m x)
    (h' : subfieldInProof_3 F 𝒰 s u t b a m' y) (h'' : subfieldInProof_3 F 𝒰 s u t b a (m + m') z) : z ≤ x + y := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := tendstoBound_14 hu ht (fun i => (a i).c) fun k => (b k).c
  refine le_of_tendsto_of_tendsto' (tendstoGtAdd_2 F hs h'' hρ h0)
    ((tendstoGtAdd_2 F hs h hρ h0).add (tendstoGtAdd_2 F hs h' hρ h0)) fun σ => ?_
  have := adjoinIdentityBound_3 F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    hs.le (fun j : Bool => cond j m m') (h0 σ) (hd' σ) (hd σ) le_rfl (by linarith [h0 σ])
  rwa [Fintype.sum_bool, Fintype.sum_bool] at this

theorem subfieldInProof_3.differentialEqAevalAeval (hs : 0 < s) (ρ : κ → Bool) (γ : ι → Bool) (hm : ∀ k i, m k i ≠ 0 → ρ k = γ i)
    (h : subfieldInProof_3 F 𝒰 s u t b a (fun k i => if ρ k = true then m k i else 0) x)
    (h' : subfieldInProof_3 F 𝒰 s u t b a (fun k i => if ρ k = false then m k i else 0) y) (h'' : subfieldInProof_3 F 𝒰 s u t b a m z) :
    x + y ≤ z := by
  refine le_of_tendsto_of_tendsto' (Tendsto.add h h') h'' fun σ => ?_
  have := adjoinIdentityBound_8 F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    m ρ γ hm hs
  rwa [Fintype.sum_bool] at this

theorem subfieldInProof_3.addLeSubmodule (hs : 0 < s) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (hm : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (h : subfieldInProof_3 F 𝒰 s u t b a (fun k i => if ρ k + γ i = e then m k i else 0) x) (h' : subfieldInProof_3 F 𝒰 s u t b a m y) :
    x ≤ y :=
  le_of_tendsto_of_tendsto' h h' fun _ => adjoinIdentityBound_7 F _ _ m ρ γ e hm hs

theorem subfieldInProof_3.shift (hs : 0 < s) (c d : ℝ) (h : subfieldInProof_3 F 𝒰 s u t b a m x)
    (h' : subfieldInProof_3 F 𝒰 s u t (Tag.up d ∘ b) (Tag.up c ∘ a) m y) : y = Real.exp (c - d) * x := by
  refine tendsto_nhds_unique h' ((h.const_mul _).congr fun σ => ?_)
  have e : (-(s * d) + s * c) / s = c - d := by field_simp; ring
  rw [dataAt, ← e, ← adjoinIdentityEqExp]
  simp only [dataAt, mvPolynomialMatrix.up, Function.comp, Tag.up, mul_add, neg_add, add_assoc]

open Classical in
private def selImpl (f : ι → ι') : Matrix ι ι' ℚ := fun i i' => if f i = i' then 1 else 0

omit [Fintype ι] [Fintype ι'] in
private theorem notNotIteEqRightEq {f : ι → ι'} {i i'} (h : selImpl f i i' ≠ 0) : f i = i' := not_not.1 fun e => h (ite_eq_right e)

theorem existsTagMatrix (hs : 0 < s) (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t)
    (N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → Tag R) → (ι → Tag C) → Matrix κ ι ℚ → ℝ≥0)
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      subfieldInProof_3 F 𝒰 s u t b a m (N b a m)) : ∃ r : CardMonoCondition C R, TagMatrixCondition_3 F 𝒰 s u t r ∧ r.LocSubmoduleCondition_2 := by
  have sub {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ' ι' ℚ) (f : κ → κ') (e : ι → ι') : (N (b ∘ f) (a ∘ e) (m.submatrix f e) : ℝ) ≤ N b a m := by
    have h : m.submatrix f e = selImpl f * m * (selImpl e).transpose := by
      classical
      ext k i
      simp [Matrix.mul_apply, selImpl]
    rw [h]
    exact (subfieldInProof_3.scalarColumnImage hs hu (fun _ _ h => (congrArg a (notNotIteEqRightEq h)).le) (hN ..) (hN ..)).trans
      (subfieldInProof_3.row hs ht (fun _ _ h => (congrArg b (notNotIteEqRightEq h)).ge) (hN ..) (hN ..))
  have ext {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ ι ℚ) (f : κ → κ') (e : ι → ι') :
      (N b a ((selImpl f).transpose * m * selImpl e) : ℝ) ≤ N (b ∘ f) (a ∘ e) m :=
    (subfieldInProof_3.scalarColumnImage hs hu (fun _ _ h => (congrArg a (notNotIteEqRightEq h)).ge) (hN ..) (hN ..)).trans
      (subfieldInProof_3.row hs ht (fun _ _ h => (congrArg b (notNotIteEqRightEq h)).le) (hN ..) (hN ..))
  refine ⟨⟨N, fun b a => ?_, fun b a a' m q h => subfieldInProof_3.scalarColumnImage hs hu h (hN ..) (hN ..),
    fun b b' a m p h => subfieldInProof_3.row hs ht h (hN ..) (hN ..), @fun ι ι' κ κ' _ _ _ _ b b' a a' m m' w => ?_⟩, hN,
    fun b a m c => ?_, fun b a m c => ?_⟩
  · exact NNReal.coe_injective (tendsto_nhds_unique (hN b a 0)
      (tendsto_const_nhds.congr fun _ => (adjoinIdentityEqZero F _ _).symm))
  · have lower : (N b a m : ℝ) + N b' a' m' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') := by
      refine le_trans (add_le_add ?_ ?_) (subfieldInProof_3.differentialEqAevalAeval hs Sum.isLeft Sum.isLeft ?_ (hN ..) (hN ..) (hN ..))
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = true then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inl Sum.inl
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = false then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inr Sum.inr
      · rintro (k | k) (i | i) <;> simp
    have upper : (N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') : ℝ) ≤ N b a m + N b' a' m' := by
      have e : Matrix.fromBlocks m 0 0 m' =
          (selImpl (ι' := κ ⊕ κ') Sum.inl).transpose * m * selImpl (ι' := ι ⊕ ι') Sum.inl +
          (selImpl (ι' := κ ⊕ κ') Sum.inr).transpose * m' * selImpl (ι' := ι ⊕ ι') Sum.inr := by
        classical
        ext (k | k) (i | i) <;> simp [Matrix.mul_apply, selImpl]
      rw [e]
      exact (subfieldInProof_3.add hs hu ht (hN ..) (hN ..) (hN ..)).trans (add_le_add (ext ..) (ext ..))
    refine ⟨NNReal.coe_injective (le_antisymm upper lower), lower.trans (subfieldInProof_3.addLeSubmodule hs
      (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1) 1 ?_ ?_ (hN ..))⟩
    · rintro (k | k) (i | i) <;> simp
    · refine (congrArg (subfieldInProof_3 F 𝒰 s u t _ _ · _) ?_).mp (hN _ _ (Matrix.fromBlocks m 0 0 m'))
      ext (k | k) (i | i) <;> simp
  · have e : Tag.up 0 ∘ b = b := funext fun k => Tag.ext rfl (add_zero _)
    simpa using subfieldInProof_3.shift hs c 0 (hN b a m) (e.symm ▸ hN b (Tag.up c ∘ a) m)
  · have e : Tag.up 0 ∘ a = a := funext fun k => Tag.ext rfl (add_zero _)
    simpa using subfieldInProof_3.shift hs 0 c (hN b a m) (e.symm ▸ hN (Tag.up c ∘ b) a m)

end ArithmeticProofFramework.FlatRealization.RpowSumBoolTheory
